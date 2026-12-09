/* CS0502 Map · 浏览器本地寻路引擎
 *
 * 与第一部分 Python 实现逐结果对拍（距离 / 跳数 / 访问节点 / 扩展顺序）：
 *   - 指标口径与 src/campus_map/algorithms/base.py 一致；
 *   - BFS / Dijkstra / A* 的堆序、扩展时机与 Python 版一一对应；
 *   - 骑行加权系数与 web/server.py 的 BIKE_WEIGHT_FACTOR 相同（全部 >=1，
 *     保证 A* 的 Haversine 启发式可采纳且一致）。
 *
 * 浏览器暴露 window.CampusEngine；Node 下暴露 module.exports（用于对拍测试）。
 */
(function (global) {
  "use strict";

  var ALGORITHM_IDS = ["bfs", "dijkstra", "astar"];
  var BIKE_WEIGHT_FACTOR = {
    steps: 8.0,
    footway: 1.15,
    path: 1.15,
    pedestrian: 1.15,
    primary: 1.05,
    secondary: 1.05,
    tertiary: 1.03,
  };
  var EARTH_RADIUS_M = 6371000.0;

  function haversine(lat1, lon1, lat2, lon2) {
    var p1 = (lat1 * Math.PI) / 180;
    var p2 = (lat2 * Math.PI) / 180;
    var dp = p2 - p1;
    var dl = ((lon2 - lon1) * Math.PI) / 180;
    var a =
      Math.sin(dp / 2) * Math.sin(dp / 2) +
      Math.cos(p1) * Math.cos(p2) * Math.sin(dl / 2) * Math.sin(dl / 2);
    return 2 * EARTH_RADIUS_M * Math.asin(Math.sqrt(a));
  }

  function roundTo(v, digits) {
    var m = Math.pow(10, digits);
    return Math.round((v + Number.EPSILON) * m) / m;
  }

  function nowMs() {
    if (typeof performance !== "undefined" && performance.now) return performance.now();
    return Date.now();
  }

  // ---------- 最小堆（与 Python heapq 的元组字典序一致：先比第一键，再比节点 id） ----------
  function MinHeap(less) {
    this.a = [];
    this.less = less;
  }
  MinHeap.prototype.size = function () {
    return this.a.length;
  };
  MinHeap.prototype.push = function (item) {
    var a = this.a;
    a.push(item);
    var i = a.length - 1;
    while (i > 0) {
      var p = (i - 1) >> 1;
      if (this.less(a[i], a[p])) {
        var tmp = a[i];
        a[i] = a[p];
        a[p] = tmp;
        i = p;
      } else break;
    }
  };
  MinHeap.prototype.pop = function () {
    var a = this.a;
    var top = a[0];
    var last = a.pop();
    if (a.length) {
      a[0] = last;
      var i = 0;
      for (;;) {
        var l = 2 * i + 1;
        var r = l + 1;
        var m = i;
        if (l < a.length && this.less(a[l], a[m])) m = l;
        if (r < a.length && this.less(a[r], a[m])) m = r;
        if (m === i) break;
        var tmp = a[i];
        a[i] = a[m];
        a[m] = tmp;
        i = m;
      }
    }
    return top;
  };

  var less2 = function (x, y) {
    return x[0] < y[0] || (x[0] === y[0] && x[1] < y[1]);
  };
  var less3 = function (x, y) {
    if (x[0] !== y[0]) return x[0] < y[0];
    if (x[1] !== y[1]) return x[1] < y[1];
    return x[2] < y[2];
  };

  // ---------- 图构建（按 payload 对象缓存，walk / bike 两份） ----------
  var graphCache = new WeakMap();

  function buildGraph(payload, profile) {
    var cached = graphCache.get(payload);
    if (!cached) {
      cached = {};
      graphCache.set(payload, cached);
    }
    if (cached[profile]) return cached[profile];

    var coords = new Map();
    var adj = new Map();
    var weights = new Map();
    var i;
    for (i = 0; i < payload.nodes.length; i++) {
      var n = payload.nodes[i];
      coords.set(n.id, [n.lat, n.lon]);
      adj.set(n.id, []);
    }
    for (i = 0; i < payload.edges.length; i++) {
      var e = payload.edges[i];
      var factor = profile === "bike" ? BIKE_WEIGHT_FACTOR[e.highway] || 1.0 : 1.0;
      var w = roundTo(e.distance_m * factor, 6);
      adj.get(e.u).push([e.v, w]);
      adj.get(e.v).push([e.u, w]);
      weights.set(e.u < e.v ? e.u + "-" + e.v : e.v + "-" + e.u, w);
    }
    cached[profile] = { coords: coords, adj: adj, weights: weights };
    return cached[profile];
  }

  function edgeWeight(graph, u, v) {
    return graph.weights.get(u < v ? u + "-" + v : v + "-" + u);
  }

  function reconstruct(parent, start, goal) {
    var path = [goal];
    var cur = goal;
    while (cur !== start) {
      cur = parent.get(cur);
      path.push(cur);
    }
    path.reverse();
    return path;
  }

  function pathDistance(graph, path) {
    var total = 0;
    for (var i = 1; i < path.length; i++) total += edgeWeight(graph, path[i - 1], path[i]);
    return total;
  }

  function physicalDistance(graph, path) {
    var total = 0;
    for (var i = 1; i < path.length; i++) {
      var a = graph.coords.get(path[i - 1]);
      var b = graph.coords.get(path[i]);
      total += haversine(a[0], a[1], b[0], b[1]);
    }
    return total;
  }

  // ---------- 三种算法（扩展顺序与 Python 版严格一致） ----------
  function search(graph, start, goal, algo) {
    if (!graph.coords.has(start)) {
      return { found: false, error: "起点节点 " + start + " 不存在", visited_nodes: 0, expansions: [] };
    }
    if (!graph.coords.has(goal)) {
      return { found: false, error: "终点节点 " + goal + " 不存在", visited_nodes: 0, expansions: [] };
    }
    if (start === goal) {
      return {
        found: true, path: [start], total_distance_m: 0, hops: 0,
        visited_nodes: 1, expansions: [start],
      };
    }

    if (algo === "bfs") return bfs(graph, start, goal);
    if (algo === "dijkstra") return dijkstra(graph, start, goal);
    if (algo === "astar") return astar(graph, start, goal);
    throw new Error("未知算法 '" + algo + "'，可选: bfs, dijkstra, astar");
  }

  function bfs(graph, start, goal) {
    var parent = new Map([[start, null]]);
    var queue = [start];
    var head = 0;
    var expanded = 0;
    var expansions = [];

    while (head < queue.length) {
      var cur = queue[head++];
      expanded += 1;
      if (cur === goal) {
        var path = reconstruct(parent, start, goal);
        return {
          found: true, path: path, total_distance_m: pathDistance(graph, path),
          hops: path.length - 1, visited_nodes: expanded, expansions: expansions.concat([goal]),
        };
      }
      expansions.push(cur);
      var nbrs = graph.adj.get(cur);
      for (var i = 0; i < nbrs.length; i++) {
        var nxt = nbrs[i][0];
        if (!parent.has(nxt)) {
          parent.set(nxt, cur);
          queue.push(nxt);
        }
      }
    }
    return { found: false, error: "起终点不连通", visited_nodes: expanded, expansions: expansions };
  }

  function dijkstra(graph, start, goal) {
    var dist = new Map([[start, 0]]);
    var parent = new Map([[start, null]]);
    var settled = new Set();
    var heap = new MinHeap(less2);
    heap.push([0, start]);
    var expanded = 0;
    var expansions = [];

    while (heap.size()) {
      var item = heap.pop();
      var d = item[0];
      var cur = item[1];
      if (settled.has(cur)) continue;
      settled.add(cur);
      expanded += 1;
      if (cur === goal) {
        var path = reconstruct(parent, start, goal);
        return {
          found: true, path: path, total_distance_m: d,
          hops: path.length - 1, visited_nodes: expanded, expansions: expansions.concat([goal]),
        };
      }
      expansions.push(cur);
      var nbrs = graph.adj.get(cur);
      for (var i = 0; i < nbrs.length; i++) {
        var nxt = nbrs[i][0];
        var w = nbrs[i][1];
        var nd = d + w;
        var known = dist.has(nxt) ? dist.get(nxt) : Infinity;
        if (nd < known) {
          dist.set(nxt, nd);
          parent.set(nxt, cur);
          heap.push([nd, nxt]);
        }
      }
    }
    return { found: false, error: "起终点不连通", visited_nodes: expanded, expansions: expansions };
  }

  function astar(graph, start, goal) {
    var gc = graph.coords.get(goal);
    var heuristic = function (nid) {
      var c = graph.coords.get(nid);
      return haversine(c[0], c[1], gc[0], gc[1]);
    };

    var gScore = new Map([[start, 0]]);
    var parent = new Map([[start, null]]);
    var settled = new Set();
    var heap = new MinHeap(less3);
    heap.push([heuristic(start), start, 0]);
    var expanded = 0;
    var expansions = [];

    while (heap.size()) {
      var item = heap.pop();
      var cur = item[1];
      var g = item[2];
      if (settled.has(cur)) continue;
      settled.add(cur);
      expanded += 1;
      if (cur === goal) {
        var path = reconstruct(parent, start, goal);
        return {
          found: true, path: path, total_distance_m: g,
          hops: path.length - 1, visited_nodes: expanded, expansions: expansions.concat([goal]),
        };
      }
      expansions.push(cur);
      var nbrs = graph.adj.get(cur);
      for (var i = 0; i < nbrs.length; i++) {
        var nxt = nbrs[i][0];
        var w = nbrs[i][1];
        var ng = g + w;
        var known = gScore.has(nxt) ? gScore.get(nxt) : Infinity;
        if (ng < known) {
          gScore.set(nxt, ng);
          parent.set(nxt, cur);
          heap.push([ng + heuristic(nxt), nxt, ng]);
        }
      }
    }
    return { found: false, error: "起终点不连通", visited_nodes: expanded, expansions: expansions };
  }

  // ---------- 对外接口（与 web/server.py 的响应字段一致） ----------

  function route(payload, start, goal, algo, profile) {
    profile = profile || "walk";
    var graph = buildGraph(payload, profile);
    var t0 = nowMs();
    var r = search(graph, start, goal, algo);
    var elapsed = nowMs() - t0;
    if (!r.found) {
      var err = new Error(r.error || "未找到路径");
      err.code = "NOT_FOUND";
      throw err;
    }
    var coords = r.path.map(function (nid) {
      var c = graph.coords.get(nid);
      return [c[0], c[1]];
    });
    return {
      algorithm: algo,
      found: true,
      path_nodes: r.path,
      path_coords: coords,
      total_distance_m: roundTo(r.total_distance_m, 2),
      hops: r.hops,
      visited_nodes: r.visited_nodes,
      elapsed_ms: roundTo(elapsed, 4),
      expansions: r.expansions,
      physical_distance_m: roundTo(physicalDistance(graph, r.path), 1),
      profile: profile,
    };
  }

  function compare(payload, start, goal, profile) {
    profile = profile || "walk";
    var graph = buildGraph(payload, profile);
    var rows = [];
    for (var i = 0; i < ALGORITHM_IDS.length; i++) {
      var algo = ALGORITHM_IDS[i];
      var t0 = nowMs();
      var r = search(graph, start, goal, algo);
      var elapsed = nowMs() - t0;
      if (!r.found) {
        rows.push({
          algorithm: algo, found: false, error: r.error,
          distance_m: 0, hops: 0, visited_nodes: 0, elapsed_ms: roundTo(elapsed, 4),
        });
      } else {
        rows.push({
          algorithm: algo, found: true,
          distance_m: roundTo(r.total_distance_m, 2),
          hops: r.hops,
          visited_nodes: r.visited_nodes,
          elapsed_ms: roundTo(elapsed, 4),
          physical_distance_m: roundTo(physicalDistance(graph, r.path), 1),
        });
      }
    }
    return { profile: profile, rows: rows };
  }

  var api = {
    ALGORITHM_IDS: ALGORITHM_IDS,
    BIKE_WEIGHT_FACTOR: BIKE_WEIGHT_FACTOR,
    haversine: haversine,
    buildGraph: buildGraph,
    route: route,
    compare: compare,
  };

  if (typeof module !== "undefined" && module.exports) module.exports = api;
  global.CampusEngine = api;
})(typeof window !== "undefined" ? window : globalThis);
