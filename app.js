/* CS0502 Map · 第二部分前端逻辑
 *
 * 数据与算法全部来自第一部分（经 /api 访问）：
 *   - /api/map       渲染用地图负载（schema v1）
 *   - /api/route     寻路结果 + 搜索轨迹 expansions（用于算法可视化）
 *   - /api/compare   同一对起终点的三算法对比
 * 本文件不重新实现寻路，只负责渲染与交互。
 */
"use strict";

(() => {
  // ---------- 基础工具 ----------
  const $ = (id) => document.getElementById(id);
  const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
  const easeOutCubic = (p) => 1 - Math.pow(1 - p, 3);
  const easeInOut = (p) => (p < 0.5 ? 4 * p * p * p : 1 - Math.pow(-2 * p + 2, 3) / 2);

  async function fetchJSON(url) {
    const resp = await fetch(url);
    let data;
    try {
      data = await resp.json();
    } catch {
      throw new Error(`服务响应异常（HTTP ${resp.status}）`);
    }
    if (!resp.ok) throw new Error(data.error || `HTTP ${resp.status}`);
    return data;
  }

  // ---------- 常量 ----------
  const ALGO_LABEL = { bfs: "BFS", dijkstra: "Dijkstra", astar: "A*" };
  const ALGO_HINT = {
    bfs: "BFS：按最少跳数搜索，作为对照算法，路径距离可能更长",
    dijkstra: "Dijkstra：按累计距离扩展，保证地理距离最短",
    astar: "A*：Dijkstra + 直线距离启发，最优且访问节点更少",
  };
  const CAT_LABEL = {
    library: "图书馆", building: "建筑", bus_stop: "公交站", restaurant: "餐厅",
    cafe: "咖啡", sports_centre: "体育中心", artwork: "雕塑", convenience: "便利店",
    supermarket: "超市", bank: "银行", atm: "ATM", hotel: "酒店",
    bicycle: "自行车点", other: "其他", shelter: "遮雨棚", research: "研究院",
    university: "校园", dormitory: "宿舍", parking: "停车场", fast_food: "快餐",
  };
  const KEY_LABELS = [
    "包玉刚图书馆", "东大门", "新工程馆", "霍英东体育中心", "饮水思源碑",
    "学生服务中心", "文选医学楼", "李政道图书馆", "南大门", "上院", "中院", "东中院",
  ];
  const EDGE_STYLES = {
    major: { color: "#AC9F8C", width: 2.4 },
    minor: { color: "#C4BAAA", width: 1.5 },
    slow: { color: "#D4CCBD", width: 1.0, dash: [3, 3] },
    cycle: { color: "#C2CDBF", width: 1.2 },
    steps: { color: "#BFB5A2", width: 1.4, dash: [1, 3] },
  };
  const POI_GROUPS = {
    culture: { color: "#7B5EA7", r: 2.7 },
    transit: { color: "#2F6D8F", r: 2.3 },
    food: { color: "#C07830", r: 2.3 },
    sport: { color: "#4F7D4F", r: 2.5 },
    building: { color: "#9A9387", r: 1.7 },
    other: { color: "#ADA69A", r: 2.0 },
  };
  const M_PER_DEG_LAT = 110574;
  const ACCENT = "#A6192E";
  const GREEN = "#2E7D46";

  // ---------- 状态 ----------
  const state = {
    nodes: [], nodeById: new Map(), edges: [], pois: [], keyPois: [], polygon: [],
    bounds: { minX: 0, maxX: 0, minY: 0, maxY: 0 },
    view: { k: 0.25, x: 0, y: 0 },
    W: 0, H: 0, dpr: 1,
    start: null, goal: null,
    algo: "astar", profile: "walk",
    picking: null, hoverPoi: null,
    route: null, compare: null, anim: null, animToken: 0,
    busy: false, drag: null, drawPending: false,
  };

  const canvas = $("map");
  const ctx = canvas.getContext("2d");
  const wrap = $("mapWrap");

  // ---------- 坐标投影 ----------
  let lat0 = 0, lon0 = 0, mPerLon = 1;
  function proj(lat, lon) {
    return [(lon - lon0) * mPerLon, (lat - lat0) * M_PER_DEG_LAT];
  }
  const w2s = (x, y) => [state.view.x + state.view.k * x, state.view.y - state.view.k * y];
  const s2w = (px, py) => [(px - state.view.x) / state.view.k, (state.view.y - py) / state.view.k];

  // ---------- 数据准备 ----------
  function prepareMap(map) {
    const [s, w, n, e] = map.meta.graph_bbox;
    lat0 = (s + n) / 2;
    lon0 = (w + e) / 2;
    mPerLon = 111320 * Math.cos((lat0 * Math.PI) / 180);

    state.polygon = map.campus_polygon.map(([la, lo]) => proj(la, lo));

    let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
    state.nodes = map.nodes.map((nd) => {
      const [x, y] = proj(nd.lat, nd.lon);
      minX = Math.min(minX, x); maxX = Math.max(maxX, x);
      minY = Math.min(minY, y); maxY = Math.max(maxY, y);
      return { id: nd.id, lat: nd.lat, lon: nd.lon, x, y };
    });
    state.bounds = { minX, maxX, minY, maxY };
    state.nodeById = new Map(state.nodes.map((nd) => [nd.id, nd]));

    const styleOf = (hw) => {
      if (hw === "steps") return "steps";
      if (hw === "cycleway") return "cycle";
      if (["footway", "path", "pedestrian", "track"].includes(hw)) return "slow";
      if (["residential", "service", "living_street", "unclassified"].includes(hw)) return "minor";
      return "major";
    };
    state.edges = map.edges.map((ed) => {
      const u = state.nodeById.get(ed.u);
      const v = state.nodeById.get(ed.v);
      return u && v ? { u, v, style: styleOf(ed.highway) } : null;
    }).filter(Boolean);

    const groupOf = (cat) => {
      if (["library", "artwork", "museum", "attraction", "tourism"].includes(cat)) return "culture";
      if (["bus_stop", "bicycle", "parking", "taxi"].includes(cat)) return "transit";
      if (["restaurant", "cafe", "fast_food", "convenience", "supermarket", "bank", "atm"].includes(cat)) return "food";
      if (["sports_centre", "pitch", "fitness_centre", "swimming_pool", "stadium"].includes(cat)) return "sport";
      if (cat === "building") return "building";
      return "other";
    };
    state.pois = map.pois.map((p) => {
      const [x, y] = proj(p.lat, p.lon);
      return { ...p, x, y, group: groupOf(p.category) };
    });
    const nameIndex = new Map();
    for (const p of state.pois) if (!nameIndex.has(p.name)) nameIndex.set(p.name, p);
    state.keyPois = KEY_LABELS.map((nm) => nameIndex.get(nm)).filter(Boolean);
    state.poisByName = [...state.pois].sort((a, b) => a.name.localeCompare(b.name, "zh"));

    $("topStats").textContent =
      `${map.stats.nodes_kept} 节点 · ${map.stats.edges_kept} 边 · ${map.stats.pois_kept} POI`;
  }

  // ---------- 画布与视图 ----------
  function setupCanvas() {
    const resize = () => {
      const rect = wrap.getBoundingClientRect();
      state.dpr = window.devicePixelRatio || 1;
      state.W = Math.max(50, rect.width);
      state.H = Math.max(50, rect.height);
      canvas.width = Math.round(state.W * state.dpr);
      canvas.height = Math.round(state.H * state.dpr);
      canvas.style.width = state.W + "px";
      canvas.style.height = state.H + "px";
      draw();
    };
    new ResizeObserver(resize).observe(wrap);
    resize();
    if (state.nodes.length) fitView();
    draw();
  }

  function fitView() {
    // 以校区多边形为准适配视图（道路网向外延伸的边界道路可通过缩小查看）
    let { minX, maxX, minY, maxY } = state.bounds;
    if (state.polygon.length) {
      minX = Infinity; maxX = -Infinity; minY = Infinity; maxY = -Infinity;
      for (const [x, y] of state.polygon) {
        minX = Math.min(minX, x); maxX = Math.max(maxX, x);
        minY = Math.min(minY, y); maxY = Math.max(maxY, y);
      }
    }
    const pad = 56;
    const w = Math.max(1, maxX - minX);
    const h = Math.max(1, maxY - minY);
    const k = Math.min((state.W - pad * 2) / w, (state.H - pad * 2) / h);
    state.view.k = clamp(k, 0.02, 6);
    state.view.x = state.W / 2 - state.view.k * (minX + maxX) / 2;
    state.view.y = state.H / 2 + state.view.k * (minY + maxY) / 2;
  }

  function zoomAt(px, py, factor) {
    const [wx, wy] = s2w(px, py);
    state.view.k = clamp(state.view.k * factor, 0.02, 8);
    state.view.x = px - state.view.k * wx;
    state.view.y = py + state.view.k * wy;
    draw();
  }

  // ---------- 绘制 ----------
  function scheduleDraw() {
    if (state.drawPending) return;
    state.drawPending = true;
    requestAnimationFrame(() => {
      state.drawPending = false;
      draw();
    });
  }

  function draw() {
    const { W, H, dpr } = state;
    if (!W || !H) return;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, W, H);

    drawPolygon();
    drawEdges();
    drawTrace();
    drawRoute();
    drawPois();
    drawLabels();
    drawMarkers();
    updateScalebar();
  }

  function drawPolygon() {
    if (!state.polygon.length) return;
    ctx.beginPath();
    state.polygon.forEach(([x, y], i) => {
      const [sx, sy] = w2s(x, y);
      if (i === 0) ctx.moveTo(sx, sy); else ctx.lineTo(sx, sy);
    });
    ctx.closePath();
    ctx.fillStyle = "#F2EFE8";
    ctx.fill();
    ctx.strokeStyle = "#8A8172";
    ctx.lineWidth = 1.8;
    ctx.stroke();
  }

  function drawEdges() {
    const groups = {};
    for (const ed of state.edges) {
      (groups[ed.style] ||= []).push(ed);
    }
    for (const [styleName, list] of Object.entries(groups)) {
      const st = EDGE_STYLES[styleName];
      ctx.beginPath();
      for (const ed of list) {
        const [x1, y1] = w2s(ed.u.x, ed.u.y);
        const [x2, y2] = w2s(ed.v.x, ed.v.y);
        if (Math.max(x1, x2) < -20 || Math.min(x1, x2) > state.W + 20) continue;
        if (Math.max(y1, y2) < -20 || Math.min(y1, y2) > state.H + 20) continue;
        ctx.moveTo(x1, y1);
        ctx.lineTo(x2, y2);
      }
      ctx.strokeStyle = st.color;
      ctx.lineWidth = st.width;
      ctx.setLineDash(st.dash || []);
      ctx.stroke();
    }
    ctx.setLineDash([]);
  }

  function drawTrace() {
    const r = state.route;
    if (!r || !r.expansions || !r.expansions.length) return;
    const anim = state.anim;
    let n = r.expansions.length;
    if (anim && anim.phase === "trace") n = Math.min(n, anim.traceN);
    if (n <= 0) return;

    const baseAlpha = anim && anim.phase === "trace" ? 0.5 : 0.17;
    ctx.beginPath();
    for (let i = 0; i < n; i++) {
      const nd = state.nodeById.get(r.expansions[i]);
      if (!nd) continue;
      const [sx, sy] = w2s(nd.x, nd.y);
      ctx.moveTo(sx + 2.1, sy);
      ctx.arc(sx, sy, 2.1, 0, Math.PI * 2);
    }
    ctx.fillStyle = `rgba(166, 25, 46, ${baseAlpha})`;
    ctx.fill();

    // 最近访问的节点更亮，形成"搜索波前"观感
    if (anim && anim.phase === "trace") {
      const start = Math.max(0, n - 26);
      ctx.beginPath();
      for (let i = start; i < n; i++) {
        const nd = state.nodeById.get(r.expansions[i]);
        if (!nd) continue;
        const [sx, sy] = w2s(nd.x, nd.y);
        ctx.moveTo(sx + 3, sy);
        ctx.arc(sx, sy, 3, 0, Math.PI * 2);
      }
      ctx.fillStyle = "rgba(166, 25, 46, .85)";
      ctx.fill();
    }
  }

  function drawRoute() {
    const r = state.route;
    if (!r || r.path_nodes.length < 2) return;
    const anim = state.anim;
    let p = 1;
    if (anim) {
      if (anim.phase === "trace") return;
      if (anim.phase === "path") p = anim.pathP || 0;
    }
    if (p <= 0) return;

    const pts = r.path_nodes.map((nid) => {
      const nd = state.nodeById.get(nid);
      return nd ? w2s(nd.x, nd.y) : null;
    }).filter(Boolean);
    if (pts.length < 2) return;

    const cum = [0];
    for (let i = 1; i < pts.length; i++) {
      const dx = pts[i][0] - pts[i - 1][0];
      const dy = pts[i][1] - pts[i - 1][1];
      cum.push(cum[i - 1] + Math.hypot(dx, dy));
    }
    const target = cum[cum.length - 1] * p;

    const tracePath = () => {
      ctx.beginPath();
      ctx.moveTo(pts[0][0], pts[0][1]);
      for (let i = 1; i < pts.length; i++) {
        if (cum[i] <= target) {
          ctx.lineTo(pts[i][0], pts[i][1]);
        } else {
          const seg = cum[i] - cum[i - 1];
          const f = seg > 0 ? (target - cum[i - 1]) / seg : 0;
          ctx.lineTo(
            pts[i - 1][0] + (pts[i][0] - pts[i - 1][0]) * f,
            pts[i - 1][1] + (pts[i][1] - pts[i - 1][1]) * f,
          );
          break;
        }
      }
    };

    tracePath();
    ctx.strokeStyle = "rgba(255, 255, 255, .92)";
    ctx.lineWidth = 6.5;
    ctx.lineJoin = "round";
    ctx.lineCap = "round";
    ctx.stroke();

    tracePath();
    ctx.strokeStyle = ACCENT;
    ctx.lineWidth = 3.2;
    ctx.stroke();
  }

  function drawMarkers() {
    const drawPin = (ep, color, text) => {
      if (!ep) return;
      const nd = state.nodeById.get(ep.node);
      if (!nd) return;
      const [sx, sy] = w2s(nd.x, nd.y);
      ctx.beginPath();
      ctx.arc(sx, sy, 8.5, 0, Math.PI * 2);
      ctx.fillStyle = color;
      ctx.fill();
      ctx.lineWidth = 2.4;
      ctx.strokeStyle = "#fff";
      ctx.stroke();
      ctx.fillStyle = "#fff";
      ctx.font = "600 9px 'Microsoft YaHei', sans-serif";
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText(text, sx, sy + 0.5);
    };
    drawPin(state.start, GREEN, "起");
    drawPin(state.goal, ACCENT, "终");
    ctx.textAlign = "start";
    ctx.textBaseline = "alphabetic";
  }

  function drawPois() {
    const k = state.view.k;
    const zoomR = clamp(0.85 + k * 1.3, 0.85, 1.9);
    const byGroup = {};
    for (const p of state.pois) {
      (byGroup[p.group] ||= []).push(p);
    }
    for (const [group, list] of Object.entries(byGroup)) {
      const g = POI_GROUPS[group];
      ctx.beginPath();
      for (const p of list) {
        const [sx, sy] = w2s(p.x, p.y);
        if (sx < -10 || sx > state.W + 10 || sy < -10 || sy > state.H + 10) continue;
        const r = g.r * zoomR;
        ctx.moveTo(sx + r, sy);
        ctx.arc(sx, sy, r, 0, Math.PI * 2);
      }
      ctx.fillStyle = g.color;
      ctx.globalAlpha = 0.9;
      ctx.fill();
      ctx.globalAlpha = 1;
    }
    if (state.hoverPoi) {
      const [sx, sy] = w2s(state.hoverPoi.x, state.hoverPoi.y);
      ctx.beginPath();
      ctx.arc(sx, sy, 6, 0, Math.PI * 2);
      ctx.strokeStyle = "#1D1C1A";
      ctx.lineWidth = 1.6;
      ctx.stroke();
    }
  }

  function drawLabels() {
    if (!state.keyPois.length) return;
    ctx.font = "600 11px 'Segoe UI', 'Microsoft YaHei', sans-serif";
    ctx.textBaseline = "alphabetic";
    const placed = [];
    for (const p of state.keyPois) {
      const [sx, sy] = w2s(p.x, p.y);
      if (sx < -60 || sx > state.W + 60 || sy < -30 || sy > state.H + 30) continue;
      const textW = ctx.measureText(p.name).width;
      const box = [sx - textW / 2 - 5, sy - 26, textW + 10, 14];
      const hit = placed.some((b) =>
        box[0] < b[0] + b[2] && box[0] + box[2] > b[0] &&
        box[1] < b[1] + b[3] && box[1] + box[3] > b[1]);
      if (hit) continue;
      placed.push(box);
      ctx.lineWidth = 3.2;
      ctx.strokeStyle = "rgba(251, 250, 246, .94)";
      ctx.strokeText(p.name, sx - textW / 2, sy - 14);
      ctx.fillStyle = "#4C473F";
      ctx.fillText(p.name, sx - textW / 2, sy - 14);
    }
  }

  function updateScalebar() {
    const k = state.view.k;
    const candidates = [50, 100, 200, 500, 1000, 2000];
    let best = candidates[0];
    for (const m of candidates) {
      if (m * k <= 150) best = m;
    }
    const px = best * k;
    const bar = $("scalebar").querySelector("i");
    bar.style.width = `${px.toFixed(0)}px`;
    $("scaleText").textContent = best >= 1000 ? `${best / 1000} km` : `${best} m`;
  }

  // ---------- 交互 ----------
  function localPos(e) {
    const rect = canvas.getBoundingClientRect();
    return [e.clientX - rect.left, e.clientY - rect.top];
  }

  function nearestNode(px, py, maxDist = 38) {
    let best = null;
    let bestD = maxDist * maxDist;
    for (const nd of state.nodes) {
      const [sx, sy] = w2s(nd.x, nd.y);
      const dx = sx - px, dy = sy - py;
      const d = dx * dx + dy * dy;
      if (d < bestD) {
        bestD = d;
        best = nd;
      }
    }
    return best;
  }

  function nearestPoi(px, py, maxDist = 9) {
    let best = null;
    let bestD = maxDist * maxDist;
    for (const p of state.pois) {
      const [sx, sy] = w2s(p.x, p.y);
      const dx = sx - px, dy = sy - py;
      const d = dx * dx + dy * dy;
      if (d < bestD) {
        bestD = d;
        best = p;
      }
    }
    return best;
  }

  function bindCanvas() {
    canvas.addEventListener("pointerdown", (e) => {
      if (e.button !== 0) return;
      const [px, py] = localPos(e);
      state.drag = {
        px, py,
        vx: state.view.x, vy: state.view.y,
        moved: false,
        id: e.pointerId,
      };
      canvas.setPointerCapture(e.pointerId);
    });

    canvas.addEventListener("pointermove", (e) => {
      const [px, py] = localPos(e);
      const drag = state.drag;
      if (drag) {
        const dx = px - drag.px;
        const dy = py - drag.py;
        if (!drag.moved && Math.hypot(dx, dy) > 4) {
          drag.moved = true;
          canvas.classList.add("dragging");
        }
        if (drag.moved) {
          state.view.x = drag.vx + dx;
          state.view.y = drag.vy + dy;
          scheduleDraw();
        }
        return;
      }
      // 悬停：POI 提示
      const poi = nearestPoi(px, py);
      if (poi !== state.hoverPoi) {
        state.hoverPoi = poi;
        updateTooltip(poi, px, py);
        scheduleDraw();
      } else if (poi) {
        positionTooltip(px, py);
      }
      canvas.style.cursor = poi ? "pointer" : (state.picking ? "crosshair" : "");
    });

    canvas.addEventListener("pointerup", (e) => {
      const drag = state.drag;
      state.drag = null;
      canvas.classList.remove("dragging");
      if (!drag || drag.moved || e.button !== 0) return;
      const [px, py] = localPos(e);
      handleMapClick(px, py);
    });

    canvas.addEventListener("pointerleave", () => {
      if (state.hoverPoi) {
        state.hoverPoi = null;
        updateTooltip(null);
        scheduleDraw();
      }
    });

    canvas.addEventListener("wheel", (e) => {
      e.preventDefault();
      const [px, py] = localPos(e);
      const factor = Math.exp(-e.deltaY * 0.0014);
      zoomAt(px, py, factor);
      hideHint();
    }, { passive: false });

    $("zoomIn").addEventListener("click", () => zoomAt(state.W / 2, state.H / 2, 1.4));
    $("zoomOut").addEventListener("click", () => zoomAt(state.W / 2, state.H / 2, 1 / 1.4));
    $("fitBtn").addEventListener("click", () => { fitView(); draw(); });

    window.addEventListener("keydown", (e) => {
      if (e.key === "Escape") {
        closeMenus();
        setPicking(null);
      }
    });
  }

  function updateTooltip(poi, px, py) {
    let tip = document.querySelector(".poi-tip");
    if (!poi) {
      if (tip) tip.remove();
      return;
    }
    if (!tip) {
      tip = document.createElement("div");
      tip.className = "poi-tip";
      wrap.appendChild(tip);
    }
    const cat = CAT_LABEL[poi.category] || poi.category;
    tip.innerHTML = `${escapeHTML(poi.name)}<small>${escapeHTML(cat)}</small>`;
    positionTooltip(px, py);
  }

  function positionTooltip(px, py) {
    const tip = document.querySelector(".poi-tip");
    if (!tip) return;
    tip.style.left = `${px}px`;
    tip.style.top = `${py}px`;
  }

  function handleMapClick(px, py) {
    hideHint();
    const poi = nearestPoi(px, py, 10);
    if (poi) {
      commitEndpoint(state.picking || (state.start && !state.goal ? "goal" : state.start ? "goal" : "start"), {
        node: poi.nearest_node,
        label: poi.name,
        lat: poi.lat,
        lon: poi.lon,
        poiId: poi.osm_id,
      });
      setPicking(null);
      return;
    }
    const nd = nearestNode(px, py, 42);
    if (!nd) {
      showToast("附近没有道路节点，请更靠近路网点选", "err");
      return;
    }
    commitEndpoint(state.picking || (!state.start ? "start" : "goal"), {
      node: nd.id,
      label: "地图选点",
      lat: nd.lat,
      lon: nd.lon,
    });
    setPicking(null);
  }

  // ---------- 端点管理 ----------
  function commitEndpoint(which, ep) {
    state[which] = ep;
    const input = $(which === "start" ? "startInput" : "goalInput");
    const sub = $(which === "start" ? "startSub" : "goalSub");
    input.value = ep.label;
    sub.hidden = false;
    sub.textContent = `节点 ${ep.node} · ${ep.lat.toFixed(5)}, ${ep.lon.toFixed(5)}`;
    if (ep.poiId) {
      const p = state.pois.find((x) => x.osm_id === ep.poiId);
      if (p) sub.textContent += ` · ${CAT_LABEL[p.category] || p.category}`;
    }
    clearRoute();
    updateRunState();
  }

  function resetEndpoint(which) {
    state[which] = null;
    const input = $(which === "start" ? "startInput" : "goalInput");
    const sub = $(which === "start" ? "startSub" : "goalSub");
    input.value = "";
    sub.hidden = true;
    clearRoute();
    updateRunState();
  }

  function setPicking(which) {
    state.picking = which;
    canvas.classList.toggle("picking", Boolean(which));
    $("startPick").classList.toggle("active", which === "start");
    $("goalPick").classList.toggle("active", which === "goal");
    if (which) {
      showToast(`点击地图选择${which === "start" ? "起点" : "终点"}`);
      hideHint();
    }
  }

  // ---------- POI 搜索下拉 ----------
  function setupCombos() {
    const combos = [
      { which: "start", input: $("startInput"), menu: $("startMenu") },
      { which: "goal", input: $("goalInput"), menu: $("goalMenu") },
    ];
    for (const c of combos) {
      let matches = [];
      let active = -1;

      const close = () => {
        c.menu.hidden = true;
        c.menu.innerHTML = "";
        active = -1;
      };
      c.close = close;

      const choose = (poi) => {
        commitEndpoint(c.which, {
          node: poi.nearest_node,
          label: poi.name,
          lat: poi.lat,
          lon: poi.lon,
          poiId: poi.osm_id,
        });
        close();
        c.input.blur();
      };

      const render = (queryOverride) => {
        const q = (queryOverride !== undefined ? queryOverride : c.input.value).trim();
        const pool = state.poisByName.filter((p) => !q || p.name.toLowerCase().includes(q.toLowerCase()));
        matches = pool.slice(0, 12);
        c.menu.innerHTML = "";
        if (!matches.length) {
          const li = document.createElement("li");
          li.className = "m-empty";
          li.textContent = "没有匹配的地点";
          c.menu.appendChild(li);
        } else {
          matches.forEach((p, i) => {
            const li = document.createElement("li");
            li.dataset.index = i;
            li.innerHTML = `<span class="m-name">${escapeHTML(p.name)}</span><span class="m-cat">${CAT_LABEL[p.category] || p.category}</span>`;
            li.addEventListener("mousedown", (ev) => {
              ev.preventDefault();
              choose(p);
            });
            c.menu.appendChild(li);
          });
        }
        c.menu.hidden = false;
      };

      const highlight = () => {
        [...c.menu.querySelectorAll("li")].forEach((li, i) => {
          li.classList.toggle("active", i === active);
          if (i === active) li.scrollIntoView({ block: "nearest" });
        });
      };

      c.input.addEventListener("focus", () => {
        c.input.select();
        render("");   // 聚焦时列出全部，便于直接换选
        active = -1;
      });

      c.input.addEventListener("input", () => {
        // 用户改写了输入：已选端点作废，等待重新选择（同时清掉过期路线）
        if (state[c.which] && c.input.value !== state[c.which].label) {
          state[c.which] = null;
          $(c.which === "start" ? "startSub" : "goalSub").hidden = true;
          clearRoute();
          updateRunState();
        }
        render();
        active = matches.length ? 0 : -1;
        highlight();
      });

      c.input.addEventListener("keydown", (e) => {
        if (c.menu.hidden) return;
        if (e.key === "ArrowDown") {
          e.preventDefault();
          if (matches.length) { active = (active + 1) % matches.length; highlight(); }
        } else if (e.key === "ArrowUp") {
          e.preventDefault();
          if (matches.length) { active = (active - 1 + matches.length) % matches.length; highlight(); }
        } else if (e.key === "Enter") {
          e.preventDefault();
          const pick = matches[active >= 0 ? active : 0];
          if (pick) choose(pick);
        } else if (e.key === "Escape") {
          close();
        }
      });

      c.input.addEventListener("blur", () => {
        setTimeout(close, 120);
        // 失焦且内容为空时，如果此前有已选点，清掉
        if (!c.input.value.trim() && state[c.which]) {
          state[c.which] = null;
          $(c.which === "start" ? "startSub" : "goalSub").hidden = true;
          clearRoute();
          updateRunState();
        }
      });

      document.addEventListener("pointerdown", (e) => {
        if (!c.menu.contains(e.target) && e.target !== c.input) close();
      });
    }

    $("clearBtn").addEventListener("click", () => {
      resetEndpoint("start");
      resetEndpoint("goal");
      closeMenus();
      showToast("已清空起终点");
    });

    $("swapBtn").addEventListener("click", () => {
      const had = Boolean(state.route);
      [state.start, state.goal] = [state.goal, state.start];
      for (const which of ["start", "goal"]) {
        const ep = state[which];
        const input = $(which === "start" ? "startInput" : "goalInput");
        const sub = $(which === "start" ? "startSub" : "goalSub");
        if (ep) {
          input.value = ep.label;
          sub.hidden = false;
          sub.textContent = `节点 ${ep.node} · ${ep.lat.toFixed(5)}, ${ep.lon.toFixed(5)}`;
        } else {
          input.value = "";
          sub.hidden = true;
        }
      }
      clearRoute();
      updateRunState();
      if (had && state.start && state.goal) runRoute();
    });

    $("startPick").addEventListener("click", () => setPicking(state.picking === "start" ? null : "start"));
    $("goalPick").addEventListener("click", () => setPicking(state.picking === "goal" ? null : "goal"));
  }

  function closeMenus() {
    $("startMenu").hidden = true;
    $("goalMenu").hidden = true;
  }

  function escapeHTML(s) {
    return s.replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  }

  // ---------- 寻路 ----------
  function updateRunState() {
    $("runBtn").disabled = state.busy || !state.start || !state.goal;
  }

  function setAlgo(algo, rerun) {
    state.algo = algo;
    document.querySelectorAll("#algoSeg button").forEach((b) => {
      b.classList.toggle("on", b.dataset.algo === algo);
    });
    $("algoHint").textContent = ALGO_HINT[algo];
    if (rerun && state.start && state.goal) runRoute();
  }

  function setProfile(profile, rerun) {
    state.profile = profile;
    document.querySelectorAll("#profileSeg button").forEach((b) => {
      b.classList.toggle("on", b.dataset.profile === profile);
    });
    if (rerun && state.start && state.goal) runRoute();
  }

  function bindControls() {
    document.querySelectorAll("#algoSeg button").forEach((b) => {
      b.addEventListener("click", () => setAlgo(b.dataset.algo, true));
    });
    document.querySelectorAll("#profileSeg button").forEach((b) => {
      b.addEventListener("click", () => setProfile(b.dataset.profile, true));
    });
    $("runBtn").addEventListener("click", () => runRoute());
    $("replayBtn").addEventListener("click", () => {
      if (state.route) startAnimation(state.route);
    });
  }

  async function runRoute() {
    if (state.busy || !state.start || !state.goal) return;
    state.busy = true;
    updateRunState();
    const btn = $("runBtn");
    btn.classList.add("loading");
    const oldText = btn.querySelector(".btn-text").textContent;
    btn.querySelector(".btn-text").textContent = "寻路中";

    const params = {
      start: state.start.node,
      goal: state.goal.node,
      algo: state.algo,
      profile: state.profile,
    };
    try {
      const [route, compare] = await Promise.all([
        backend.route(params),
        backend.compare(params),
      ]);
      state.route = route;
      state.compare = compare;
      renderResult(route);
      renderCompare(compare);
      startAnimation(route);
      hideHint();
      requestAnimationFrame(() => {
        $("resultCard").scrollIntoView({ block: "nearest", behavior: "smooth" });
      });
    } catch (err) {
      showToast(err.message || "寻路失败", "err");
    } finally {
      state.busy = false;
      btn.classList.remove("loading");
      btn.querySelector(".btn-text").textContent = oldText;
      updateRunState();
    }
  }

  function clearRoute() {
    state.route = null;
    state.compare = null;
    state.anim = null;
    state.animToken++;
    $("resultCard").hidden = true;
    $("playbar").hidden = true;
    scheduleDraw();
  }

  function renderResult(r) {
    $("resultCard").hidden = false;
    $("resAlgo").textContent = ALGO_LABEL[r.algorithm];
    $("resEnds").textContent = `${state.start.label} → ${state.goal.label}`;
    const dist = r.total_distance_m;
    $("stDist").textContent = fmtNum(dist, 1);
    $("stDistLabel").textContent = state.profile === "bike" ? "加权里程 (m)" : "里程 (m)";
    $("stHops").textContent = r.hops;
    $("stVisited").textContent = r.visited_nodes;
    $("stMs").textContent = fmtNum(r.elapsed_ms, 2);
    $("resNote").textContent = state.profile === "bike"
      ? `骑行加权：台阶 ×8、步道 ×1.15、主干道 ×1.05；实际物理里程 ${fmtNum(r.physical_distance_m, 1)} m。`
      : (r.algorithm === "bfs"
        ? "BFS 按最少跳数搜索，不保证距离最短；耗时为本机实测。"
        : "按实际行走距离最优；耗时为本机实测，仅供参考。");

    $("playbar").hidden = false;
    $("pbAlgo").textContent = ALGO_LABEL[r.algorithm];
    $("pbText").textContent = `搜索过程 · 访问 ${r.visited_nodes} 个节点 · ${r.hops} 跳`;
  }

  function renderCompare(cmp) {
    $("cmpDistHead").textContent = state.profile === "bike" ? "加权里程" : "里程 (m)";
    const tbody = $("cmpTable").querySelector("tbody");
    tbody.innerHTML = "";
    for (const row of cmp.rows) {
      const tr = document.createElement("tr");
      if (row.algorithm === state.algo) tr.classList.add("current");
      tr.innerHTML = row.found
        ? `<td>${ALGO_LABEL[row.algorithm]}</td><td>${fmtNum(row.distance_m, 1)}</td><td>${row.hops}</td><td>${row.visited_nodes}</td><td>${fmtNum(row.elapsed_ms, 2)}</td>`
        : `<td>${ALGO_LABEL[row.algorithm]}</td><td colspan="4">${escapeHTML(row.error || "不连通")}</td>`;
      tr.addEventListener("click", () => {
        if (row.found && row.algorithm !== state.algo) {
          setAlgo(row.algorithm, false);
          runRoute();
        }
      });
      tbody.appendChild(tr);
    }
    $("cmpNote").textContent = state.profile === "bike"
      ? "骑行图按偏好加权（系数均 ≥1，A* 启发式仍可采纳）；点击行可切换算法。"
      : "三种算法在同一张图上运行；A* 与 Dijkstra 应得到相同距离，BFS 可能更长。";
  }

  function fmtNum(v, digits) {
    if (v === null || v === undefined || Number.isNaN(v)) return "—";
    return Number(v).toLocaleString("zh-CN", {
      minimumFractionDigits: digits, maximumFractionDigits: digits,
    });
  }

  // ---------- 动画 ----------
  function startAnimation(route) {
    const token = ++state.animToken;
    const n = (route.expansions || []).length;
    if (route.hops === 0 || n <= 1) {
      state.anim = { phase: "done", pathP: 1 };
      draw();
      return;
    }
    state.anim = {
      phase: "trace",
      t0: performance.now(),
      total: n,
      traceN: 0,
      dur: clamp(n * 0.9, 900, 2100),
    };
    const tick = (now) => {
      if (token !== state.animToken) return;
      const a = state.anim;
      if (!a) return;
      if (a.phase === "trace") {
        const p = Math.min(1, (now - a.t0) / a.dur);
        a.traceN = Math.floor(easeOutCubic(p) * a.total);
        if (p >= 1) {
          a.phase = "path";
          a.t0 = now;
          a.pathP = 0;
        }
        draw();
        if (a.phase === "trace" || a.phase === "path") requestAnimationFrame(tick);
      } else if (a.phase === "path") {
        const part = Math.min(1, (now - a.t0) / 720);
        a.pathP = easeInOut(part);
        draw();
        if (part < 1) {
          requestAnimationFrame(tick);
        } else {
          a.phase = "done";
          a.pathP = 1;
          draw();
        }
      }
    };
    requestAnimationFrame(tick);
  }

  // ---------- 提示与杂项 ----------
  let toastTimer = null;
  function showToast(msg, kind) {
    const el = $("toast");
    el.textContent = msg;
    el.className = "toast" + (kind ? ` ${kind}` : "");
    el.hidden = false;
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => { el.hidden = true; }, 2600);
  }

  let hintHidden = false;
  function hideHint() {
    if (hintHidden) return;
    hintHidden = true;
    $("hintPill").classList.add("hide");
  }

  // ---------- 数据后端：优先使用第一部分 Python 服务，缺失时退到内置 JS 引擎 ----------

  function loadLocalData() {
    return new Promise((resolve, reject) => {
      if (window.CAMPUS_MAP_DATA) {
        resolve(window.CAMPUS_MAP_DATA);
        return;
      }
      const script = document.createElement("script");
      script.src = "data.js";
      script.onload = () => {
        if (window.CAMPUS_MAP_DATA) resolve(window.CAMPUS_MAP_DATA);
        else reject(new Error("data.js 内容异常"));
      };
      script.onerror = () => reject(new Error("找不到 data.js（应与 index.html 同目录）"));
      document.head.appendChild(script);
    });
  }

  const backend = {
    mode: "http",
    payload: null,

    async init() {
      // 仅在本机（127.0.0.1 / localhost）尝试第一部分 Python 服务；
      // 公网静态托管直接使用内置引擎，避免无谓的 /api 404 请求。
      // 可用 ?backend=http 强制走服务，?backend=local 强制走内置引擎。
      const forced = new URLSearchParams(location.search).get("backend");
      const loopback = ["127.0.0.1", "localhost", "::1", ""].includes(location.hostname);
      const allowHttp = location.protocol !== "file:" &&
        (forced === "http" || (loopback && forced !== "local"));

      if (allowHttp) {
        try {
          this.payload = await fetchJSON("/api/map");
          this.mode = "http";
          updateModeBadge();
          return this.payload;
        } catch (err) {
          // 本地服务未启动：继续走内置引擎
        }
      }
      this.mode = "local";
      this.payload = await loadLocalData();
      updateModeBadge();
      return this.payload;
    },

    async route(params) {
      if (this.mode === "local") {
        return window.CampusEngine.route(
          this.payload, params.start, params.goal, params.algo, params.profile,
        );
      }
      const qs = `start=${params.start}&goal=${params.goal}&algo=${params.algo}&profile=${params.profile}`;
      return fetchJSON(`/api/route?${qs}`);
    },

    async compare(params) {
      if (this.mode === "local") {
        return window.CampusEngine.compare(this.payload, params.start, params.goal, params.profile);
      }
      return fetchJSON(
        `/api/compare?start=${params.start}&goal=${params.goal}&profile=${params.profile}`,
      );
    },
  };

  function updateModeBadge() {
    const badge = $("modeBadge");
    if (!badge) return;
    badge.hidden = false;
    if (backend.mode === "local") {
      badge.textContent = "内置 JS 引擎 · 与 Python 对拍一致";
      badge.className = "mode-badge mode-local";
    } else {
      badge.textContent = "第一部分 Python 算法服务";
      badge.className = "mode-badge mode-http";
    }
  }

  // ---------- 启动 ----------
  function showBootError(title, detail) {
    let box = document.querySelector(".boot-error");
    if (!box) {
      box = document.createElement("div");
      box.className = "boot-error";
      wrap.appendChild(box);
    }
    box.innerHTML = `
      <div class="boot-card">
        <h2>${escapeHTML(title)}</h2>
        <p>${escapeHTML(detail)}</p>
        <ol>
          <li>直接双击 <b>web/static/index.html</b>（需与 <b>data.js</b> 在同一文件夹）</li>
          <li>或双击 <b>web/启动.bat</b>，再访问 <code>http://127.0.0.1:8765/</code></li>
          <li>发布到网站后，直接使用站点地址即可</li>
        </ol>
        <p class="boot-sub">如果仍然失败，把当前页面显示的文字发给我。</p>
      </div>`;
  }

  async function boot() {
    bindCanvas();
    setupCombos();
    bindControls();
    setAlgo("astar", false);
    setProfile("walk", false);
    try {
      const map = await backend.init();
      prepareMap(map);
      setupCanvas();
      fitView();
      draw();
    } catch (err) {
      showBootError("地图数据加载失败", `${err.message}。请按下面的方式之一打开：`);
    }
    setTimeout(hideHint, 9000);
  }

  boot();
})();
