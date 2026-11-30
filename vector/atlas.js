// The Classical Age — atlas engine. Base image + live political layer (4096x2048, coloured per pixel from a cell-index
// map and per-year ownership grids) + canvas labels with level of detail. Scale s = screen px per 8192-map px.
(() => {
"use strict";
const $ = id => document.getElementById(id);
const W = 8192, H = 4096, PW = 4096, PH = 2048, SMAX = 2.4;
const cl = (v, a, b) => Math.max(a, Math.min(b, v));
const fmt = (n, d = 0) => Number(n).toLocaleString(LANG === "zh" ? "zh-CN" : "en-US", {maximumFractionDigits: d, minimumFractionDigits: d});
let LANG = "en";
const viewer = $("viewer"), stage = $("stage"), baseImg = $("base"), pol = $("pol"), cv = $("lab"), tip = $("tip");
const ctx = cv.getContext("2d"), pctx = pol.getContext("2d");
let s = 0.14, tx = 0, ty = 0;
const vw = () => viewer.clientWidth, vh = () => viewer.clientHeight;
const fitS = () => Math.min(vw() / W, vh() / H);
const ix = lon => ((lon % 360) + 360) % 360 / 360 * W, iy = lat => (90 - lat) / 180 * H;
const toScr = (lon, lat) => [tx + s * ix(lon), ty + s * iy(lat)];
const FR = '"IM Fell English", Georgia, "Noto Serif SC", serif', FSC = '"IM Fell English SC", "IM Fell English", Georgia, "Noto Serif SC", serif';
const fontPx = font => parseFloat(font.match(/([\d.]+)px/)[1]);
const ZOOM_G = () => cl(Math.pow(s / 0.14, 0.24), 0.82, 1.6);
const ICON_G = () => cl(Math.pow(s / 0.14, 0.26), 0.8, 1.65);
// ---------------- text helpers (manual letter spacing works in every browser)
const wcache = new Map();
function cw(font, ch) { const k = font + "\u0001" + ch; let w = wcache.get(k); if (w === undefined) { ctx.font = font; w = ctx.measureText(ch).width; wcache.set(k, w); } return w; }
function layout(txt, font, spEm) { const sp = spEm * fontPx(font), chars = [...txt], ws = chars.map(c => cw(font, c));
  return {chars, ws, sp, tot: ws.reduce((a, b) => a + b, 0) + sp * Math.max(0, chars.length - 1)}; }
function drawText(L, font, x, y, ang, fill, halo, hw, alpha = 1) {
  ctx.save(); ctx.globalAlpha = alpha; ctx.translate(x, y); if (ang) ctx.rotate(ang);
  ctx.font = font; ctx.textBaseline = "middle"; ctx.textAlign = "left"; ctx.lineJoin = "round"; ctx.miterLimit = 2;
  for (const pass of [0, 1]) {
    if (pass === 0 && !halo) continue;
    let cx = -L.tot / 2;
    if (L.sp === 0) { if (pass === 0) { ctx.strokeStyle = halo; ctx.lineWidth = hw; ctx.strokeText(L.chars.join(""), cx, 0); } else { ctx.fillStyle = fill; ctx.fillText(L.chars.join(""), cx, 0); } continue; }
    L.chars.forEach((c, i) => { if (pass === 0) { ctx.strokeStyle = halo; ctx.lineWidth = hw; ctx.strokeText(c, cx, 0); } else { ctx.fillStyle = fill; ctx.fillText(c, cx, 0); } cx += L.ws[i] + L.sp; });
  }
  ctx.restore();
}
function rotBox(x, y, w, h, ang) { const c = Math.abs(Math.cos(ang)), sn = Math.abs(Math.sin(ang)), hw = (w * c + h * sn) / 2, hh = (w * sn + h * c) / 2; return [x - hw, y - hh, x + hw, y + hh]; }

// ---------------- collision grid
const CELL = 64; let grid = new Map(), hits = [];
function gkeys(b) { const out = []; for (let gx = Math.floor(b[0] / CELL); gx <= Math.floor(b[2] / CELL); gx++) for (let gy = Math.floor(b[1] / CELL); gy <= Math.floor(b[3] / CELL); gy++) out.push(gx * 100003 + gy); return out; }
function free(b, pad = 3) { for (const k of gkeys(b)) { const arr = grid.get(k); if (arr) for (const o of arr) if (!(b[2] + pad < o[0] || b[0] - pad > o[2] || b[3] + pad < o[1] || b[1] - pad > o[3])) return false; } return true; }
function occupy(b) { for (const k of gkeys(b)) { let arr = grid.get(k); if (!arr) grid.set(k, arr = []); arr.push(b); } }

// ---------------- icons
const P2D = {};
function icon(name, x, y, size, fill, halo) {
  const p = P2D[name]; if (!p) return; const k = size / 512;
  ctx.save(); ctx.translate(x - size / 2, y - size / 2); ctx.scale(k, k);
  if (halo) { ctx.strokeStyle = halo; ctx.lineWidth = 3.2 / k; ctx.lineJoin = "round"; ctx.stroke(p); }
  ctx.fillStyle = fill; ctx.fill(p); ctx.restore();
}
function iconSize(f) { const g = ICON_G(); return (f.kind === "city" ? (f.capital ? 25 : f.rank <= 24 ? 18 : 16) : f.kind === "town" ? 13 : f.kind === "realm" ? 18 : 15) * g; }

// ---------------- river geometry (image px, unwrapped, smoothed, with arc length)
function prepRiver(f) {
  let px = [], py = [], prev = null;
  f.path.forEach(([la, lo]) => { let x = ix(lo); if (prev !== null) { while (x - prev > W / 2) x -= W; while (prev - x > W / 2) x += W; } px.push(x); py.push(iy(la)); prev = x; });
  for (let it = 0; it < 2; it++) { const qx = px.slice(), qy = py.slice(); for (let i = 1; i < px.length - 1; i++) { qx[i] = (px[i - 1] + 2 * px[i] + px[i + 1]) / 4; qy[i] = (py[i - 1] + 2 * py[i] + py[i + 1]) / 4; } px = qx; py = qy; }
  const arc = [0]; for (let i = 1; i < px.length; i++) arc.push(arc[i - 1] + Math.hypot(px[i] - px[i - 1], py[i] - py[i - 1]));
  // prefix count of 'ok' (visibly drawn, outside lakes) for O(1) range checks
  const okc = [0]; f.ok.forEach(v => okc.push(okc[okc.length - 1] + (v ? 1 : 0)));
  Object.assign(f, {px, py, arc, okc});
}
function idxAt(f, t) { let lo = 0, hi = f.arc.length - 1; while (hi - lo > 1) { const m = (lo + hi) >> 1; if (f.arc[m] <= t) lo = m; else hi = m; } return lo; }
function ptAt(f, t) { t = cl(t, 0, f.arc[f.arc.length - 1]); const i = idxAt(f, t), j = Math.min(i + 1, f.arc.length - 1), seg = (f.arc[j] - f.arc[i]) || 1, u = (t - f.arc[i]) / seg;
  return [tx + s * (f.px[i] + (f.px[j] - f.px[i]) * u), ty + s * (f.py[i] + (f.py[j] - f.py[i]) * u)]; }
function placeRiver(f, sp, st) {
  const L = layout(f.name, sp.font, sp.sp), need = (L.tot + 10) / s, total = f.arc[f.arc.length - 1], fs = fontPx(sp.font);
  if (total < need * 1.15) return;
  const reps = Math.max(1, Math.min(4, Math.floor(total * s / 950))), seg = total / reps; let placedAny = false;
  for (let r = 0; r < reps; r++) {
    const base = (r + 0.5) * seg, stepA = Math.max(need / 4, 6 / s), cands = [];
    for (let c = r * seg + need / 2; c <= (r + 1) * seg - need / 2 + 1e-6; c += stepA) cands.push(c);
    if (!cands.length && reps === 1) cands.push(total / 2);
    cands.sort((u, v) => Math.abs(u - base) - Math.abs(v - base));
    for (const c of cands.slice(0, 60)) {
      const a = c - need / 2, b = c + need / 2; if (a < 0 || b > total) continue;
      const ia = idxAt(f, a), ib = Math.min(idxAt(f, b) + 1, f.arc.length - 1), n = ib - ia + 1;
      if (f.okc[ib + 1] - f.okc[ia] < n - Math.floor(n / 6)) continue;            // only where the river is drawn, never across a lake
      const A = ptAt(f, a), B = ptAt(f, b);
      if (A[0] < 0 || B[0] < 0 || A[0] > vw() || B[0] > vw() || A[1] < 0 || B[1] < 0 || A[1] > vh() || B[1] > vh()) continue;
      if (Math.hypot(B[0] - A[0], B[1] - A[1]) < 0.72 * need * s) continue;          // too curly for a legible label
      const rev = B[0] < A[0]; let x0 = 0; const glyphs = []; let okc = true, prevAng = null;
      for (let i = 0; i < L.chars.length; i++) {
        const mid = x0 + L.ws[i] / 2, t = rev ? b - 5 / s - mid / s : a + 5 / s + mid / s, d = Math.max(L.ws[i], fs * 1.1) / s;
        const p = ptAt(f, t), p1 = ptAt(f, t - d), p2 = ptAt(f, t + d); let ang = Math.atan2(p2[1] - p1[1], p2[0] - p1[0]); if (rev) ang += Math.PI;
        if (prevAng !== null) { let dd = Math.abs(ang - prevAng); dd = Math.min(dd, 2 * Math.PI - dd); if (dd > 0.7) { okc = false; break; } }
        prevAng = ang; glyphs.push({c: L.chars[i], p, ang, w: L.ws[i]}); x0 += L.ws[i] + L.sp;
      }
      if (!okc) continue;
      const boxes = glyphs.map(g => [g.p[0] - fs * 0.5, g.p[1] - fs * 0.55, g.p[0] + fs * 0.5, g.p[1] + fs * 0.55]);
      if (!boxes.every(bx => bx[0] > 2 && bx[1] > 2 && bx[2] < vw() - 2 && bx[3] < vh() - 2 && free(bx, 1))) continue;
      ctx.save(); ctx.font = sp.font; ctx.textBaseline = "middle"; ctx.textAlign = "center"; ctx.lineJoin = "round";
      for (const pass of [0, 1]) for (const g of glyphs) { ctx.save(); ctx.translate(g.p[0], g.p[1]); ctx.rotate(g.ang);
        if (pass === 0) { ctx.strokeStyle = sp.halo; ctx.lineWidth = sp.hw; ctx.strokeText(g.c, 0, 0); } else { ctx.fillStyle = sp.fill; ctx.fillText(g.c, 0, 0); } ctx.restore(); }
      ctx.restore();
      boxes.forEach(occupy); const u = boxes.reduce((m, bx) => [Math.min(m[0], bx[0]), Math.min(m[1], bx[1]), Math.max(m[2], bx[2]), Math.max(m[3], bx[3])], [1e9, 1e9, -1e9, -1e9]);
      hits.push({b: u, f}); placedAny = true; break;
    }
  }
  return placedAny;
}

// ---------------- main draw

// ======================================================================= strings
const T = {en: {
  play: "▶ Play", pause: "❚❚ Pause", year: "Year", loading: "Loading the atlas…", stateless: "Stateless land", petty: "Petty states and chiefdoms",
  realms_now: "Named realms", largest: "Largest realm", in_states: "State land held by great realms", this_year: "The world in this year",
  by_type_share: "Land held, by civilization", top_realms: "Greatest realms this year", search: "Find a realm or place…", back: "← All realms",
  founded: "Founded", fell: "Last seen", standing: "still standing", peak: "Peak", capital: "Capital", great: "Years as a great power",
  parent: "Broke away from", heirs: "Later realms of its line", heartland: "Heartland geography (vs world farmland)", jump_peak: "Show it at its peak",
  life: "Play its whole life", km2: "km²", mkm2: "M km²", yrs: "years", none: "—", stateless_tip: "No state rules here this year.",
  petty_tip: "Many small polities too short-lived or small to name.", geo_steppe: "Steppe", geo_coast: "Coast", geo_irr: "Irrigated",
  geo_high: "Rugged uplands", geo_rain: "Rainforest", geo_overseas: "Overseas", era_formative: "Age of the first states", era_classical: "Classical Age",
  era_voyages: "Age of voyages", era_pre: "Before the states", fig_years: "Years of statehood", fig_pristine: "Pristine states", fig_named: "Named realms",
  fig_largest: "Largest empire", fig_colonies: "Overseas landings", fig_kaldfell: "First ships at Kaldfell", ex: "Largest", realms_of_type: "named realms",
  click: "click to show", never: "never", median: "median", baseline: "Baseline",
  abl: {baseline: "Full model", circ: "− circumscription", hyd: "− irrigation", asab: "− cohesion (asabiya)", steppe: "− steppe & cavalry",
        terrain: "− mountain refuges", reach: "− distance decay", sea: "− seafaring", shuffle: "geography shuffled", climate: "− climate shocks (states)", const: "no climate change at all"},
  cl_temp: "Global temperature over the whole history", cl_temp_u: "anomaly in °C; orange bars are the great droughts", cl_first_state: "first state",
  cl_timing: "Do events cluster in hard times?", cl_timing_u: "share falling in the worst 20% of decades ÷ 0.2 (1 = no link); gold: with climate, grey: placebo; 16 runs, 95% intervals",
  ev_steppe_revolt: "Steppe revolts (dry steppe)", ev_nomads: "New nomad confederacies", ev_breakup: "Great break-ups (famine)", ev_secession: "Secessions (famine)", ev_city_razed: "Cities razed (famine)",
  ch_maxA: "Largest realm, years 8000–8800", ch_maxA_u: "million km² (median over time)", ch_life: "How long great powers last",
  ch_life_u: "years above 30% of their peak (mean)", ch_rug: "Highland farmland outside any state", ch_rug_u: "% of rugged farmland, year 7000",
  ch_kf: "First landing on Kaldfell", ch_kf_u: "year of the plough", ch_kf_never: "never (in 16 of 16 runs)",
  kf_title: "Year of the first landing on Kaldfell in 16 runs", kf_this: "this history",
  era_zero: "Before farming", pre_tip: "No states yet: farming villages and foragers.", pre_panel: "No states yet. The gold tint shows land already farmed; it spreads from the four hearths.",
  farmed: "farmed", click: "Click for its introduction", now: "this year", more: "Full profile", lies_in: "it lies in", no_states_yet: "no state yet",
  close: "Close", results: "Matching realms, cities and places", hearth_k: "Farming hearth", hearth_since: "Farming since year",
  drought: "Great drought", drought_h: "A great drought", climate: "Climate", city: "City", ruins: "Ruins", unnamed_town: "A town",
  pop_now: "People now:", million: "million", thousand: "thousand", not_yet: "not yet founded", still_stands: "still standing at the end",
  capital_turns: "capital", sacked: "sacked", tribe: "Tribe", farming_from: "farming from", never_farmed: "never farmed", free_now: "outside any state this year:",
  first_conquered: "first conquered", never_conquered: "never conquered", founded_realms: "Founded", top_cities: "Largest cities this year",
  tribal_tip: "Tribal land outside any state. Click for the tribe."
}};
const t = k => (T[LANG] && T[LANG][k] !== undefined ? T[LANG][k] : T.en[k]);
const fy = y => LANG === "zh" ? String(Math.round(y)) : fmt(y);                 // years: no thousands separator in Chinese
const yearStr = y => LANG === "zh" ? `第 ${fy(y)} 年` : `Year ${fmt(y)}`;
const KIND_EN = {continent: "Continent", sea: "Sea", gulf: "Gulf", island: "Island", river: "River", mountains: "Mountain range", peak: "Peak", plain: "Plain",
  plateau: "Plateau", desert: "Desert", lake: "Lake", forest: "Rainforest", ice: "Ice sheet"};
const NAMEZH = {};                                          // filled by the Chinese edition (proper-name transliterations)
const nm = s_ => (LANG === "zh" && s_ && NAMEZH[s_]) ? NAMEZH[s_] : s_;

// ======================================================================= colours
const TYPE_RGB = {agrarian: [0xe3, 0x49, 0x48], hydraulic: [0xed, 0xa1, 0x00], maritime: [0x2a, 0x78, 0xd6], steppe: [0xe8, 0x7b, 0xa4], highland: [0x1b, 0xaf, 0x7a], forest: [0x00, 0x83, 0x00]};
const TYPES = ["agrarian", "hydraulic", "maritime", "steppe", "highland", "forest"];
const PETTY_RGB = [205, 190, 160];
let S, A, F = [], OBS = {}, R = {}, NPOL = 1, idx = null, landPix = null, OWN = [], CELLA = null, frameStats = [];
let plate = "parch", cmode = "type", sel = null, playing = null;
function shade(p) { return 0.80 + 0.34 * (((p * 2654435761) % 1000) / 1000); }
let RGB = null;                                             // realm colour table, rebuilt per colour mode

function buildColours() {
  RGB = new Uint8ClampedArray((NPOL + 2) * 3);
  for (let p = 1; p < NPOL; p++) {
    const r = R[p]; let c;
    if (cmode === "realm") { const h = (p * 137.508) % 360; c = hsl(h, 0.55, 0.58); }
    else if (r) { const f = shade(p), b = TYPE_RGB[r.type]; c = b.map(v => Math.min(255, v * f + Math.max(0, f - 1) * (255 - v))); }
    else c = PETTY_RGB;
    RGB.set(c, p * 3);
  }
  RGB.set(PETTY_RGB, (NPOL) * 3);
}
function hsl(h, s_, l) { const a = s_ * Math.min(l, 1 - l), f = n => { const k_ = (n + h / 30) % 12; return 255 * (l - a * Math.max(-1, Math.min(k_ - 3, 9 - k_, 1))); }; return [f(0), f(8), f(4)]; }


// ======================================================================= history v2: tribes, towns, climate
let TOWNS = [], TW0 = 0, TWDT = 50, TRIBES = [], TRIBEBY = {}, TRIBE = null, TRIBEC = null, CLIM = null;
const TRIBE_FREE = new Map();
function townPop(tw, y) {                                     // thousands of people at year y (0 if not yet founded or gone)
  if (y < tw.born || (tw.died !== null && y >= tw.died)) return 0;
  const f = (y - TW0) / TWDT - tw.f0; if (f < 0) return tw.pop[0] * cl((y - tw.born) / 50, 0.2, 1);
  const i = Math.min(Math.floor(f), tw.pop.length - 1), w = f - i; return tw.pop[i] * (1 - w) + tw.pop[Math.min(i + 1, tw.pop.length - 1)] * w;
}
function tribeFree(fk) {                                      // share of each tribe's land outside any state, this frame
  if (TRIBE_FREE.has(fk)) return TRIBE_FREE.get(fk);
  const nT = TRIBEC.length / 3, tot = new Float32Array(nT), fr = new Float32Array(nT), o = fk >= 0 ? OWN[fk] : null;
  for (let c = 0; c < TRIBE.length; c++) { const tb = TRIBE[c]; if (tb < 0) continue; tot[tb]++; if (!o || !o[c]) fr[tb]++; }
  for (let i = 0; i < nT; i++) fr[i] = tot[i] ? fr[i] / tot[i] : 0;
  TRIBE_FREE.set(fk, fr); return fr;
}
function tribeKind(tb, y) { return tb.steppe ? "herders" : (tb.farming_from !== null && y >= tb.farming_from) ? "farmers" : "foragers"; }
function tribeLabel(tb, y) {
  const kd = tribeKind(tb, y);
  return LANG === "zh" ? nm(tb.name) + (kd === "herders" ? "游牧部" : kd === "farmers" ? "部" : "游群") : nm(tb.name) + (kd === "herders" ? " riders" : kd === "farmers" ? " tribes" : " folk");
}
function buildTribeColours() {
  const n = TRIBES.reduce((m, x) => Math.max(m, x.id + 1), 0); TRIBEC = new Uint8Array(n * 3);
  for (let i = 0; i < n; i++) { const h = (i * 137.508) % 360, [r, g, b] = hsl(h, 0.32, 0.55); TRIBEC.set([r, g, b], i * 3); }
}
const droughtsAt = y => CLIM ? CLIM.events.filter(e => e.kind === "megadrought" && e.start <= y && y <= e.end && e.cont !== "the sea") : [];

// drawn by draw(): droughts (under everything), tribes, towns
function drawDroughts(st) {
  for (const e of droughtsAt(YEAR)) {
    const [x, y] = toScr(e.lon, e.lat), rr = e.radius_km / (40000 / W) * s, a = cl(Math.min(YEAR - e.start, e.end - YEAR) / 20, 0.25, 1);
    const g = ctx.createRadialGradient(x, y, 0, x, y, rr); g.addColorStop(0, `rgba(205,110,30,${0.30 * a})`); g.addColorStop(1, "rgba(205,110,30,0)");
    ctx.fillStyle = g; ctx.beginPath(); ctx.arc(x, y, rr, 0, 2 * Math.PI); ctx.fill();
    const L = layout(t("drought"), `italic ${(12 * ZOOM_G()).toFixed(1)}px ${FR}`, 0.04), b = [x - L.tot / 2, y - 9, x + L.tot / 2, y + 9];
    if (free(b)) { drawText(L, `italic ${(12 * ZOOM_G()).toFixed(1)}px ${FR}`, x, y, 0, "#9a4a10", st.halo, 3); occupy(b); hits.push({b, drought: e}); }
  }
}
function drawTribes(st) {
  if (!TRIBE || s < 0.15) return;
  const fr = tribeFree(k), font = `italic ${(10.5 * ZOOM_G()).toFixed(1)}px ${FR}`, W_ = vw(), H_ = vh();
  for (const tb of TRIBES) {
    if (fr[tb.id] < 0.5 || tb.cells < 25) continue;
    const [x, y] = toScr(tb.lon, tb.lat); if (x < 0 || y < 0 || x > W_ || y > H_) continue;
    if (k >= 0) { const c = (Math.floor(iy(tb.lat) / 16)) * S.grid[1] + Math.floor(ix(tb.lon) / 16); if (OWN[k][c]) continue; }
    const L = layout(tribeLabel(tb, YEAR), font, 0.02), b = [x - L.tot / 2, y - 7, x + L.tot / 2, y + 7];
    if (!free(b, 2)) continue;
    drawText(L, font, x, y, 0, plate === "parch" ? "#6b4b2a" : "#efe2c4", st.halo, 2.5, 0.92); occupy(b); hits.push({b, tribe: tb});
  }
}
function drawTowns(st) {
  if (!TOWNS.length) return;
  const W_ = vw(), H_ = vh(), gI = ICON_G(), list = [];
  for (const tw of TOWNS) { const p = townPop(tw, YEAR); if (p > 0) list.push([tw, p]); }
  list.sort((a, b) => b[1] - a[1]);
  const dotMin = s >= 0.5 ? 15 : s >= 0.3 ? 40 : s >= 0.16 ? 100 : 300, labMin = s >= 0.5 ? 30 : s >= 0.3 ? 60 : s >= 0.2 ? 120 : 300;
  for (const [tw, p] of list) {
    if (p < dotMin) continue;
    const [x, y] = toScr(tw.lon, tw.lat); if (x < -20 || y < -20 || x > W_ + 20 || y > H_ + 20) continue;
    const rr = cl((1.2 + 1.1 * Math.sqrt(p / 25)) * gI, 1.8, 10), bb = [x - rr, y - rr, x + rr, y + rr];
    if (!free(bb, 0)) continue;
    ctx.beginPath(); ctx.arc(x, y, rr + 1.6, 0, 2 * Math.PI); ctx.fillStyle = st.halo; ctx.fill();
    ctx.beginPath(); ctx.arc(x, y, rr, 0, 2 * Math.PI); ctx.fillStyle = plate === "parch" ? "#7a2e1c" : "#ffe9b8"; ctx.fill();
    occupy(bb); hits.push({b: bb, town: tw});
    if (!tw.name || p < labMin) continue;
    const font = `${(p >= 300 ? 12.5 : 11) * ZOOM_G()}px ${FR}`, L = layout(nm(tw.name), font, 0), h = fontPx(font) * 1.15;
    for (const [dx, dy] of [[rr + 3 + L.tot / 2, 0], [-(rr + 3 + L.tot / 2), 0], [0, -rr - h / 2 - 1], [0, rr + h / 2 + 1]]) {
      const b = [x + dx - L.tot / 2, y + dy - h / 2, x + dx + L.tot / 2, y + dy + h / 2];
      if (b[0] < 2 || b[1] < 2 || b[2] > W_ - 2 || b[3] > H_ - 2 || !free(b, 1)) continue;
      drawText(L, font, x + dx, y + dy, 0, st.realm, st.halo, 3); occupy(b); hits.push({b, town: tw}); break;
    }
  }
  if (s < 0.22) return;                                       // ruins of named towns, closer in
  for (const tw of TOWNS) {
    if (!tw.name || tw.died === null || tw.died > YEAR) continue;
    const [x, y] = toScr(tw.lon, tw.lat); if (x < 0 || y < 0 || x > W_ || y > H_) continue;
    const sz = 11 * gI, bb = [x - sz / 2, y - sz / 2, x + sz / 2, y + sz / 2]; if (!free(bb, 1)) continue;
    icon("ruins", x, y, sz, plate === "parch" ? "#8a6a4a" : "#d9c8a8", st.iconHalo); occupy(bb); hits.push({b: bb, town: tw, ruin: true});
  }
}

// cards and tips
function townLine(tw) {
  const p = townPop(tw, YEAR);
  return p > 0 ? `${t("pop_now")} ${popStr(p * 1000)}`
    : tw.died !== null && YEAR >= tw.died ? t("ruins") : t("not_yet");
}
function townFate(tw) {
  if (tw.died === null) return t("still_stands");
  if (tw.cause === "razed") return LANG === "zh" ? `${fy(tw.died)} 年${tw.razed_by ? `被<b>${esc(nm(tw.razed_by))}</b>` : ""}攻破并夷为平地` : `razed${tw.razed_by ? ` by the <b>${esc(nm(tw.razed_by))}</b>` : ""} in ${fy(tw.died)}`;
  return LANG === "zh" ? `${fy(tw.died)} 年${tw.cause === "famine" ? "因饥荒" : ""}被废弃` : `abandoned in ${fy(tw.died)}${tw.cause === "famine" ? " after famine" : ""}`;
}
function popStr(n) {
  if (LANG === "zh") return n >= 1e4 ? `${fmt(n / 1e4, n >= 1e5 ? 0 : 1)} 万` : `${fmt(n)} 人`;
  return n >= 1e6 ? `${fmt(n / 1e6, 2)} ${t("million")}` : `${fmt(n / 1000)} ${t("thousand")}`;
}
function cardV2() {
  if (card.kind === "town") {
    const tw = card.tw;
    return `<span class="badge">${t(townPop(tw, YEAR) > 0 ? "city" : "ruins")}</span><h3>${esc(nm(tw.name) || t("unnamed_town"))}</h3>
      <p>${t("founded")} ${fy(tw.born)} · ${t("peak")} ${popStr(tw.peak)} (${fy(tw.peak_t)})</p>
      <p>${townLine(tw)}${tw.capital_turns ? ` · ${LANG === "zh" ? `做过 ${tw.capital_turns} 次首都` : `capital ${tw.capital_turns}×`}` : ""}${tw.sacks ? ` · ${LANG === "zh" ? `被攻破 ${tw.sacks} 次` : `sacked ${tw.sacks}×`}` : ""}</p>
      <p>${townFate(tw)}</p><div class="cbtn"><button class="back" data-a="tpeak">${t("jump_peak")}</button></div>`;
  }
  if (card.kind === "tribe") {
    const tb = card.tb, fr = tribeFree(k)[tb.id], fn = tb.founded_names || [];
    return `<span class="badge">${t("tribe")}</span><h3>${esc(tribeLabel(tb, YEAR))}</h3>
      <p>${LANG === "zh" ? `${fmt(tb.km2 / 1e4)} 万平方公里` : `${fmt(tb.km2 / 1e3)} thousand km²`} · ${tb.farming_from !== null ? `${t("farming_from")} ${fy(tb.farming_from)}` : t("never_farmed")}</p>
      <p>${t("free_now")} ${fmt(100 * fr)}%${tb.first_state !== null ? ` · ${t("first_conquered")} ${fy(tb.first_state)}` : ` · ${t("never_conquered")}`}</p>
      ${fn.length ? `<p>${t("founded_realms")}: ${fn.map(x => `<b>${esc(nm(x))}</b>`).join(", ")}</p>` : ""}`;
  }
  if (card.kind === "drought") {
    const e = card.e;
    return `<span class="badge">${t("climate")}</span><h3>${t("drought_h")}</h3>
      <p>${fy(e.start)}–${fy(e.end)} · ${LANG === "zh" ? `${esc(nm(e.cont))}，${esc(nm(e.near))}一带` : `${esc(nm(e.cont))}, around ${esc(nm(e.near))}`}</p>
      <p>${LANG === "zh" ? `降水最多减少 ${fmt(100 * e.depth)}%，影响半径约 ${fmt(e.radius_km)} 公里` : `rainfall down by up to ${fmt(100 * e.depth)}% over some ${fmt(e.radius_km)} km`}</p>`;
  }
  return "";
}
function tipV2(h) {
  if (h.town) { const tw = h.town; return `<div class="k">${t(h.ruin ? "ruins" : "city")}</div><div class="n">${esc(nm(tw.name) || t("unnamed_town"))}</div><div>${townLine(tw)}</div>`; }
  if (h.tribe) return `<div class="k">${t("tribe")}</div><div class="n">${esc(tribeLabel(h.tribe, YEAR))}</div><div>${t("click")}</div>`;
  if (h.drought) return `<div class="k">${t("climate")}</div><div class="n">${t("drought_h")}</div><div>${fy(h.drought.start)}–${fy(h.drought.end)}</div>`;
  return null;
}
// timeline: global temperature strip under the realm curve, droughts as orange ticks
function drawClimateStrip(g, X, w, h, n) {
  if (!CLIM) return;
  const y0 = h - 20, hh = 12, t0 = TL[0], t1 = TL[n - 1], pad = 9, Xt = yr => pad + (w - 2 * pad) * (yr - t0) / (t1 - t0);
  for (let i = 0; i < CLIM.years.length - 1; i++) { const v = CLIM.dT[i], x0 = Xt(CLIM.years[i]), x1 = Xt(CLIM.years[i + 1]);
    g.fillStyle = v >= 0 ? `rgba(196,84,52,${Math.min(0.85, 0.15 + Math.abs(v))})` : `rgba(52,104,170,${Math.min(0.85, 0.15 + Math.abs(v))})`; g.fillRect(x0, y0, Math.max(1, x1 - x0 + 0.5), hh); }
  for (const e of CLIM.events) if (e.kind === "megadrought" && e.cont !== "the sea") { g.fillStyle = "rgba(205,110,30,0.9)"; g.fillRect(Xt(e.start), y0 + hh, Math.max(2, Xt(e.end) - Xt(e.start)), 3); }
}
function topTowns(n) { const l = []; for (const tw of TOWNS) { const p = townPop(tw, YEAR); if (p > 0 && tw.name) l.push([tw, p]); } return l.sort((a, b) => b[1] - a[1]).slice(0, n); }

// ======================================================================= data (vector edition)
function loadImg(src) { return new Promise((ok, no) => { const im = new Image(); im.onload = () => ok(im); im.onerror = no; im.src = src; }); }
function decode(im) { const c = document.createElement("canvas"); c.width = im.naturalWidth; c.height = im.naturalHeight; const g = c.getContext("2d", {willReadFrequently: true});
  g.drawImage(im, 0, 0); const d = g.getImageData(0, 0, c.width, c.height).data; c.width = c.height = 0; return d; }
let TL = [], ti = 0, k = -1, YEAR = 0, FARM = [], FSN = [], farmNow = null, farmYear = -1;
const EMPTY = () => ({area: new Float64Array(NPOL + 2), show: new Uint8Array(NPOL + 2), named: 0, big: 0, bigp: 0, byType: Object.fromEntries(TYPES.concat(["petty", "stateless"]).map(x => [x, 0]))});
let EMPTYFD = null;
function ownIndex(y) { if (!S || y < S.times[0]) return -1; let b = -1; for (let i = 0; i < S.times.length; i++) if (S.times[i] <= y + 1e-6) b = i; return b; }
function frameData(fk) {
  if (fk < 0) return EMPTYFD || (EMPTYFD = EMPTY());
  if (frameStats[fk]) return frameStats[fk];
  const o = OWN[fk], fd = EMPTY(), area = fd.area;
  for (let c = 0; c < o.length; c++) if (CELLA[c] > 0) area[o[c]] += CELLA[c];
  area[0] = 0;
  for (let p = 1; p < NPOL; p++) { const r = R[p]; if ((r && r.name && area[p] >= 1e5) || area[p] >= 4e5) fd.show[p] = 1; }
  for (let p = 1; p < NPOL; p++) if (area[p] > 0) {
    const r = R[p]; if (r && r.name && fd.show[p]) fd.named++;
    if (area[p] > fd.big) { fd.big = area[p]; fd.bigp = p; }
    if (fd.show[p] && r) fd.byType[r.type] += area[p]; else fd.byType.petty += area[p];
  }
  return (frameStats[fk] = fd);
}
function farmAt(y) {
  if (farmYear === y && farmNow) return farmNow;
  const n = CELLA.length; farmNow = farmNow || new Float32Array(n); farmYear = y;
  if (!FARM.length || y <= 0) { farmNow.fill(0); return farmNow; }
  let i1 = FSN.findIndex(t_ => t_ >= y); if (i1 < 0) i1 = FSN.length - 1;
  const t0 = i1 ? FSN[i1 - 1] : 0, t1 = FSN[i1], a = cl((y - t0) / Math.max(1, t1 - t0), 0, 1), A0 = i1 ? FARM[i1 - 1] : null, A1 = FARM[i1];
  for (let c = 0; c < n; c++) farmNow[c] = ((A0 ? A0[c] : 0) * (1 - a) + A1[c] * a) / 255;
  return farmNow;
}
function farmShare() { const f = farmAt(YEAR); let a = 0, b = 0; for (let c = 0; c < f.length; c++) if (CELLA[c] > 0) { b += CELLA[c]; a += CELLA[c] * (f[c] > 0.5); } return b ? a / b : 0; }

// ======================================================================= vector layers
// Geometry in map px of the 8192x4096 frame; every layer is a cached Path2D at two levels of detail.
let V = null, VP = {}, CELLPOLY = [], CELLID = null, SEEDS = null, EDGES = null, SEEDGRID = new Map(), pickCtx = null;
function ringsToPath(rings) {
  const p = new Path2D();
  for (const r of rings) { let x = 0, y = 0; for (let i = 0; i < r.length; i += 2) { x += r[i]; y += r[i + 1]; const X = x * 0.5, Y = y * 0.5; i ? p.lineTo(X, Y) : p.moveTo(X, Y); } p.closePath(); }
  return p;
}
function buildVector(v) {
  V = v; const both = o => ({hi: ringsToPath(o.hi), lo: ringsToPath(o.lo)});
  VP.land = both(v.land); VP.lakes = both(v.lakes); VP.desert = both(v.desert); VP.ice = both(v.ice); VP.rain = both(v.rain);
  VP.ocean = v.ocean.map(both); VP.elev = v.elev.map(both);
  const c = v.cells; CELLID = Int32Array.from(c.ids); SEEDS = Float32Array.from(c.seed, q => q * 0.5); EDGES = Int32Array.from(c.edges);
  CELLPOLY = c.poly.map(a => Float32Array.from(a, q => q * 0.5));
  for (let i = 0; i < CELLID.length; i++) { const key = ((SEEDS[2 * i] / 32) | 0) + "," + ((SEEDS[2 * i + 1] / 32) | 0); let b = SEEDGRID.get(key); if (!b) SEEDGRID.set(key, b = []); b.push(i); }
  const pc = document.createElement("canvas"); pc.width = pc.height = 1; pickCtx = pc.getContext("2d");
}
function cellAt(mx, my) {                                        // Voronoi property: the cell of a point is its nearest seed
  if (!pickCtx.isPointInPath(VP.land.lo, mx, my, "evenodd") || pickCtx.isPointInPath(VP.lakes.lo, mx, my, "evenodd")) return -1;
  const gx = (mx / 32) | 0, gy = (my / 32) | 0; let best = -1, bd = 1e18;
  for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++) { const b = SEEDGRID.get(((gx + dx + 256) % 256) + "," + (gy + dy)); if (!b) continue;
    for (const i of b) { const ddx = ((SEEDS[2 * i] - mx + 12288) % 8192) - 4096, ddy = SEEDS[2 * i + 1] - my, d = ddx * ddx + ddy * ddy; if (d < bd) { bd = d; best = i; } } }
  return best;
}
const PCACHE = new Map();                                        // per (frame, colour mode, year) realm fills + borders
function politics() {
  const key = `${k}|${cmode}|${Math.round(YEAR / 50)}|${sel || 0}`;
  if (PCACHE.has(key)) return PCACHE.get(key);
  if (PCACHE.size > 24) PCACHE.delete(PCACHE.keys().next().value);
  const fd = frameData(k), o = k >= 0 ? OWN[k] : null, show = fd.show, PET = NPOL, farm = farmAt(YEAR);
  const fills = new Map(), tfills = new Map(), farmP = [new Path2D(), new Path2D(), new Path2D()], disp = new Int32Array(CELLID.length);
  for (let i = 0; i < CELLID.length; i++) {
    const c = CELLID[i], p = o ? o[c] : 0, d = p ? (show[p] ? p : PET) : 0; disp[i] = d;
    const poly = CELLPOLY[i]; if (poly.length < 6) continue;
    let path = null;
    const add = pa => { pa.moveTo(poly[0], poly[1]); for (let j = 2; j < poly.length; j += 2) pa.lineTo(poly[j], poly[j + 1]); pa.closePath(); };
    if (d === 0 && TRIBE && TRIBE[c] >= 0) { let tp = tfills.get(TRIBE[c]); if (!tp) tfills.set(TRIBE[c], tp = new Path2D()); add(tp); }
    if (d > 0) { path = fills.get(d); if (!path) fills.set(d, path = new Path2D()); }
    else if (farm[c] > 0.03) path = farmP[farm[c] > 0.5 ? 2 : farm[c] > 0.2 ? 1 : 0];
    if (!path) continue;
    add(path);
  }
  const borders = new Path2D(), selB = new Path2D(), norm = d => (d === PET ? 0 : d);
  for (let e = 0; e < EDGES.length; e += 6) {
    const a = norm(disp[EDGES[e]]), b = norm(disp[EDGES[e + 1]]);
    if (a === b || !(a || b)) continue;
    const tgt = sel && (a === sel || b === sel) ? selB : borders;
    tgt.moveTo(EDGES[e + 2] * 0.5, EDGES[e + 3] * 0.5); tgt.lineTo(EDGES[e + 4] * 0.5, EDGES[e + 5] * 0.5);
  }
  const res = {fills, tfills, farmP, borders, selB}; PCACHE.set(key, res); return res;
}
const VSTYLE = {
  parch: {sea: "#c9dbe6", ocean: ["#a9c3d4", "#b6cddb", "#c1d5e1", "#cbdde7", "#d6e5ec"], land: "#f1ece0", elev: ["#efe9da", "#e6dcc5", "#d9caa9", "#c6b28c", "#b49d7c", "#efeae2"],
          desert: "rgba(226,196,130,0.55)", ice: "#fbfcfd", rain: "rgba(120,160,90,0.22)", lake: "#b4cede", lakeEdge: "#7f9fb6", coast: "#6c879c", river: "#6f98bd",
          border: "rgba(58,37,22,0.85)", farm: ["rgba(196,160,64,0.20)", "rgba(196,160,64,0.33)", "rgba(196,160,64,0.48)"], aF: 0.42, aP: 0.22, petty: "#cdbea0"},
  terr: {sea: "#0d1a29", ocean: ["#091421", "#0c1928", "#0f1e2f", "#132436", "#182b3e"], land: "#28323b", elev: ["#28323b", "#2f3942", "#37414a", "#414a52", "#4d555c", "#d6dde4"],
         desert: "rgba(150,120,70,0.35)", ice: "#d6dde4", rain: "rgba(70,120,70,0.25)", lake: "#16283b", lakeEdge: "#3a5873", coast: "#6b8aa6", river: "#4f7ea8",
         border: "rgba(245,238,222,0.85)", farm: ["rgba(214,176,80,0.18)", "rgba(214,176,80,0.30)", "rgba(214,176,80,0.45)"], aF: 0.5, aP: 0.25, petty: "#6f6552"}};
function renderLayer() {
  if (!V) return;
  const r = Math.min(window.devicePixelRatio || 1, 2), Wd = Math.max(1, Math.round(vw() * r)), Hd = Math.max(1, Math.round(vh() * r));
  if (pol.width !== Wd || pol.height !== Hd) { pol.width = Wd; pol.height = Hd; }
  const g = pctx, st = VSTYLE[plate], lod = s < 0.32 ? "lo" : "hi", px = 1 / s;   // px = one screen px in map units
  g.setTransform(1, 0, 0, 1, 0, 0); g.fillStyle = st.sea; g.fillRect(0, 0, Wd, Hd);
  g.setTransform(r * s, 0, 0, r * s, r * tx, r * ty);
  VP.ocean.forEach((b, i) => { g.fillStyle = st.ocean[i] || st.ocean[st.ocean.length - 1]; g.fill(b[lod], "evenodd"); });
  g.fillStyle = st.land; g.fill(VP.land[lod], "evenodd");
  VP.elev.forEach((b, i) => { g.fillStyle = st.elev[i]; g.fill(b[lod], "evenodd"); });
  g.fillStyle = st.rain; g.fill(VP.rain[lod], "evenodd"); g.fillStyle = st.desert; g.fill(VP.desert[lod], "evenodd"); g.fillStyle = st.ice; g.fill(VP.ice[lod], "evenodd");
  // politics and farmland, clipped to the land
  const P = politics();
  g.save(); g.clip(VP.land[lod], "evenodd");
  for (const [tb, pth] of P.tfills) { const c3 = tb * 3; g.fillStyle = `rgba(${TRIBEC[c3]},${TRIBEC[c3 + 1]},${TRIBEC[c3 + 2]},0.18)`; g.fill(pth); }
  P.farmP.forEach((p, i) => { g.fillStyle = st.farm[i]; g.fill(p); });
  if (cmode !== "none") for (const [d, path] of P.fills) {
    if (d === NPOL) { g.globalAlpha = st.aP; g.fillStyle = st.petty; }
    else { const c = d * 3; g.globalAlpha = sel && d !== sel ? st.aF * 0.4 : sel === d ? Math.max(st.aF, 0.6) : st.aF; g.fillStyle = `rgb(${RGB[c]},${RGB[c + 1]},${RGB[c + 2]})`;
      if (R[d] && R[d].type === "forest" && cmode === "type") { g.fill(path); g.globalAlpha *= 0.35; g.fillStyle = forestPattern(g); } }
    g.fill(path);
  }
  g.globalAlpha = 1;
  g.lineJoin = g.lineCap = "round";
  g.strokeStyle = st.border; g.lineWidth = 1.15 * px; g.globalAlpha = sel ? 0.5 : 1; g.stroke(P.borders); g.globalAlpha = 1;
  if (sel) { g.strokeStyle = "#d6a028"; g.lineWidth = 2.6 * px; g.stroke(P.selB); }
  g.restore();
  g.fillStyle = st.lake; g.fill(VP.lakes[lod], "evenodd"); g.strokeStyle = st.lakeEdge; g.lineWidth = 0.7 * px; g.stroke(VP.lakes[lod]);
  // rivers from the gazetteer: wider for the great ones
  g.strokeStyle = st.river; g.lineJoin = g.lineCap = "round";
  for (const f of F) if (f.kind === "river" && f.px && s >= f.s0 * 0.55) {
    g.lineWidth = (f.s0 <= 0.24 ? 1.6 : f.s0 <= 0.4 ? 1.15 : 0.8) * px * cl(Math.pow(s / 0.3, 0.3), 0.7, 1.6); g.beginPath();
    f.px.forEach((x, i) => { const y = f.py[i]; i ? g.lineTo(x, y) : g.moveTo(x, y); }); g.stroke(); }
  g.strokeStyle = st.coast; g.lineWidth = 0.9 * px; g.stroke(VP.land[lod]);
  g.setTransform(1, 0, 0, 1, 0, 0);
}
let FPAT = null;
function forestPattern(g) { if (FPAT) return FPAT; const c = document.createElement("canvas"); c.width = c.height = 8; const x = c.getContext("2d");
  x.fillStyle = "#0b3d0b"; x.beginPath(); x.arc(2, 2, 1.1, 0, 7); x.fill(); x.beginPath(); x.arc(6, 6, 1.1, 0, 7); x.fill(); return (FPAT = g.createPattern(c, "repeat")); }

// ======================================================================= view
function clampView() { s = cl(s, fitS() * 0.95, SMAX); const Wd = W * s, Hd = H * s;
  tx = Wd < vw() ? (vw() - Wd) / 2 : Math.min(0, Math.max(vw() - Wd, tx)); ty = Hd < vh() ? (vh() - Hd) / 2 : Math.min(0, Math.max(vh() - Hd, ty)); }
let raf = 0;
function apply() { clampView(); if (!raf) raf = requestAnimationFrame(() => { raf = 0; renderLayer(); draw(); placeCard(); }); }
function zoomAt(f, cx, cy) { const ns = cl(s * f, fitS() * 0.95, SMAX), kk = ns / s; tx = cx - (cx - tx) * kk; ty = cy - (cy - ty) * kk; s = ns; apply(); }
function fit() { s = fitS(); tx = (vw() - W * s) / 2; ty = (vh() - H * s) / 2; apply(); }
function flyTo(lon, lat, ts) {
  ts = cl(ts, fitS(), SMAX); const x1 = ix(lon), y1 = iy(lat), s0 = s, x0 = (vw() / 2 - tx) / s, y0 = (vh() / 2 - ty) / s;
  const reduce = matchMedia("(prefers-reduced-motion: reduce)").matches, t0 = performance.now(), dur = reduce ? 0 : 700;
  const step = now => { const u = dur ? Math.min(1, (now - t0) / dur) : 1, e = u < .5 ? 2 * u * u : 1 - (-2 * u + 2) ** 2 / 2;
    s = Math.exp(Math.log(s0) + (Math.log(ts) - Math.log(s0)) * e); tx = vw() / 2 - s * (x0 + (x1 - x0) * e); ty = vh() / 2 - s * (y0 + (y1 - y0) * e);
    apply(); if (u < 1) requestAnimationFrame(step); };
  requestAnimationFrame(step);
}
function realmAtMap(mx, my) {
  const i = cellAt(mx, my); if (i < 0) return null;
  if (k < 0) return 0; const p = OWN[k][CELLID[i]]; if (!p) return 0; return frameData(k).show[p] ? p : -1;
}

// ======================================================================= labels
const ST = {
  parch: {ink: "#3a2516", blue: "#284462", halo: "rgba(240,227,194,0.94)", cont: "rgba(58,37,22,0.34)", sea: "#284462", icon: "#3a2516", iconHalo: "rgba(240,227,194,0.96)", scale: "#3a2516", realm: "#2b170c"},
  terr: {ink: "#fffaf0", blue: "#d8ebff", halo: "rgba(18,14,10,0.82)", cont: "rgba(255,248,230,0.5)", sea: "#cfe1f3", icon: "#fffaf0", iconHalo: "rgba(18,14,10,0.85)", scale: "#fffaf0", realm: "#fff8e8"}};
const NATURAL = new Set(["continent", "sea", "gulf", "island", "river", "mountains", "peak", "plain", "plateau", "desert", "lake", "forest", "ice"]);
function natSpec(f) {
  const g = ZOOM_G(), st = ST[plate];
  switch (f.kind) {
    case "continent": return {font: `${Math.min(60, 24 * Math.pow(s / 0.14, 0.55)).toFixed(1)}px ${FSC}`, sp: 0.5, upper: true, fill: st.cont};
    case "sea": return {font: `italic ${((f.s0 === 0 ? 14.5 : 13) * g).toFixed(1)}px ${FR}`, sp: 0.2, fill: st.sea, halo: st.halo, hw: 3};
    case "gulf": return {font: `italic ${(11.5 * g).toFixed(1)}px ${FR}`, sp: 0.06, fill: st.sea, halo: st.halo, hw: 3};
    case "river": return {font: `italic ${(11.5 * g).toFixed(1)}px ${FR}`, sp: 0.04, fill: st.blue, halo: st.halo, hw: 3};
    case "lake": return {font: `italic ${(11.5 * g).toFixed(1)}px ${FR}`, sp: 0.05, fill: st.blue, halo: st.halo, hw: 3};
    case "peak": return {font: `${(10.5 * g).toFixed(1)}px ${FR}`, sp: 0, fill: st.ink, halo: st.halo, hw: 3};
    case "island": return {font: `${(11 * g).toFixed(1)}px ${FR}`, sp: 0.04, fill: st.ink, halo: st.halo, hw: 3};
    default: return {font: `${(11 * g).toFixed(1)}px ${FSC}`, sp: 0.22, upper: true, fill: st.ink, halo: st.halo, hw: 3};
  }
}
function realmLabelScale(area) { return area >= 1.5e6 ? 0 : area >= 6e5 ? 0.17 : area >= 2.5e5 ? 0.28 : 0.42; }
function draw() {
  const dpr = window.devicePixelRatio || 1, W_ = vw(), H_ = vh();
  if (cv.width !== Math.round(W_ * dpr) || cv.height !== Math.round(H_ * dpr)) { cv.width = Math.round(W_ * dpr); cv.height = Math.round(H_ * dpr); }
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.clearRect(0, 0, W_, H_); grid = new Map(); hits = [];
  if (!S) return;
  const st = ST[plate], g = ZOOM_G();
  occupy([8, H_ - 40, 190, H_ - 4]); occupy([W_ - 52, 0, W_, 130]);
  if (plate === "parch") (OBS.parchment || []).forEach(b => { const cx = (b[0] + b[2]) / 2, cy = (b[1] + b[3]) / 2, hw = (b[2] - b[0]) * 0.36, hh = (b[3] - b[1]) * 0.36;
    occupy([tx + s * (cx - hw), ty + s * (cy - hh), tx + s * (cx + hw), ty + s * (cy + hh)]); });
  // continents, faint and non-blocking
  for (const f of F) if (f.kind === "continent" && s < f.s1) {
    const sp = natSpec(f), a = cl((f.s1 - s) / (f.s1 * 0.45), 0, 1); if (a <= 0) continue;
    let [x, y] = toScr(f.lon, f.lat); const L = layout(nm(f.name).toUpperCase(), sp.font, LANG === "zh" ? 0.3 : sp.sp); x = cl(x, tx + L.tot / 2 + 10, tx + W * s - L.tot / 2 - 10);
    drawText(L, sp.font, x, y, 0, sp.fill, null, 0, a * 0.85);
  }
  drawDroughts(st);
  // the farming hearths, once farming has begun there
  for (const e of A.chronicle) if (e.kind === "hearth" && YEAR >= e.t && YEAR < A.first_state) {
    const [x, y] = toScr(e.lon, e.lat), r_ = 6 * ICON_G();
    ctx.beginPath(); ctx.arc(x, y, r_ + 3, 0, 2 * Math.PI); ctx.fillStyle = st.halo; ctx.fill();
    ctx.beginPath(); ctx.arc(x, y, r_, 0, 2 * Math.PI); ctx.fillStyle = "#c8901f"; ctx.fill(); ctx.lineWidth = 1.5; ctx.strokeStyle = st.realm; ctx.stroke();
    const b = [x - r_ - 3, y - r_ - 3, x + r_ + 3, y + r_ + 3]; occupy(b); hits.push({b, hearth: e});
  }
  // realms of this year: capitals then names, biggest first
  const fd = frameData(k), items = (S.labels[k] || []).slice().sort((a, b) => b[1] - a[1]);
  for (const [pid, area, la, lo] of items) {
    const r = R[pid]; if (!r || !r.name || !fd.show[pid]) continue;
    const isSel = sel === pid; if (!isSel && s < realmLabelScale(area)) continue;
    const big = area >= 1e6, size = cl((big ? 12.5 : 11) * g * (0.85 + 0.3 * Math.sqrt(area / 1e6)), 10, 30);
    const font = big ? `${size.toFixed(1)}px ${FSC}` : `italic ${size.toFixed(1)}px ${FR}`;
    const txt = big ? nm(r.name).toUpperCase() : nm(r.name), L = layout(txt, font, big ? (LANG === "zh" ? 0.25 : 0.14) : 0);
    const [x, y] = toScr(lo, la), h = size * 1.2;
    for (const dy of [0, -h, h, -2 * h, 2 * h]) {
      const b = [x - L.tot / 2, y + dy - h / 2, x + L.tot / 2, y + dy + h / 2];
      if (b[0] < 4 || b[2] > W_ - 4 || b[1] < 4 || b[3] > H_ - 4) continue;
      if (!isSel && !free(b, 2)) continue;
      drawText(L, font, x, y + dy, 0, isSel ? "#b8860b" : st.realm, st.halo, isSel ? 4.5 : 3.5); occupy(b); hits.push({b, realm: pid}); break;
    }
  }
  // capitals of shown realms (castle), from mid zoom
  if (s >= 0.2) for (const [pid] of items) { const r = R[pid]; if (!r || !r.name || !fd.show[pid] || fd.area[pid] < 3e5) continue;
    const [x, y] = toScr(r.cap_lon, r.cap_lat), sz = 13 * ICON_G(), bb = [x - sz / 2, y - sz / 2, x + sz / 2, y + sz / 2];
    if (x < 0 || y < 0 || x > W_ || y > H_ || !free(bb, 1)) continue;
    icon("castle", x, y, sz, st.icon, st.iconHalo); occupy(bb); hits.push({b: bb, realm: pid, cap: true}); }
  drawTowns(st);
  // natural features (level of detail from the year-8000 gazetteer)
  for (const f of F) {
    if (f.kind === "continent") continue;
    const showLab = s >= f.s0 && (!f.s1 || s < f.s1), showIcon = f.kind === "peak" && s >= f.s0;
    if (!showLab) continue;
    const sp = natSpec(f);
    if (f.kind === "river") { placeRiver({...f, name: nm(f.name)}, sp, st); continue; }
    const [x, y] = toScr(f.lon, f.lat); if (x < -80 || y < -80 || x > W_ + 80 || y > H_ + 80) continue;
    let r_ = 0, ib = null;
    if (showIcon) { const sz = 12 * ICON_G(); r_ = sz / 2; ib = [x - r_, y - r_, x + r_, y + r_]; if (!free(ib, 1)) continue; }
    const txt = sp.upper ? nm(f.name).toUpperCase() : nm(f.name), L = layout(txt, sp.font, LANG === "zh" ? Math.min(sp.sp, 0.1) : sp.sp), h = fontPx(sp.font) * 1.15;
    let ang = 0;
    if (!ib && f.angle !== undefined && f.span_km && f.minor_km && f.span_km > 1.8 * f.minor_km && L.tot < f.span_km / (40000 / W) * s * 1.6) ang = cl(f.angle, -50, 50) * Math.PI / 180;
    const tries = ib ? [[r_ + L.tot / 2 + 3, 0], [0, -r_ - h / 2], [-r_ - L.tot / 2 - 3, 0], [0, r_ + h / 2]] : [[0, 0], [0, -h * 1.2], [0, h * 1.2]];
    for (const [dx, dy] of tries) {
      const cx = x + dx, cy = y + dy, b = ang ? rotBox(cx, cy, L.tot, h, ang) : [cx - L.tot / 2, cy - h / 2, cx + L.tot / 2, cy + h / 2];
      if (b[0] < 2 || b[1] < 2 || b[2] > W_ - 2 || b[3] > H_ - 2 || !free(b)) continue;
      if (ib) { icon("peaks", x, y, r_ * 2, st.icon, st.iconHalo); occupy(ib); }
      drawText(L, sp.font, cx, cy, ang, sp.fill, sp.halo, sp.hw); occupy(b); hits.push({b, f}); break;
    }
  }
  drawTribes(st);
  drawScale(st);
}
function drawScale(st) {
  const kmpp = 40000 / (W * s), nice = [10, 20, 50, 100, 200, 300, 500, 1000, 2000, 3000, 5000], target = 120 * kmpp;
  const km = nice.reduce((a, b) => (b <= target ? b : a), nice[0]), px = km / kmpp, x0 = 14, y0 = vh() - 16;
  ctx.save(); ctx.lineCap = "round";
  for (const pass of [0, 1]) { ctx.strokeStyle = pass ? st.scale : st.halo; ctx.lineWidth = pass ? 2 : 5; ctx.beginPath(); ctx.moveTo(x0, y0 - 5); ctx.lineTo(x0, y0); ctx.lineTo(x0 + px, y0); ctx.lineTo(x0 + px, y0 - 5); ctx.stroke(); }
  ctx.font = `12px ${FR}`; ctx.textBaseline = "bottom"; ctx.lineJoin = "round"; ctx.strokeStyle = st.halo; ctx.lineWidth = 3; const txt = `${fmt(km)} km`;
  ctx.strokeText(txt, x0 + 2, y0 - 6); ctx.fillStyle = st.scale; ctx.fillText(txt, x0 + 2, y0 - 6); ctx.restore();
}

// ======================================================================= picking
function realmAtScreen(x, y) {
  const mx = (x - tx) / s, my = (y - ty) / s; if (mx < 0 || my < 0 || mx >= W || my >= H) return null;
  return realmAtMap(mx, my);
}
function tribeAtScreen(x, y) {
  const mx = (x - tx) / s, my = (y - ty) / s; if (!TRIBE || !V || mx < 0 || my < 0 || mx >= W || my >= H) return null;
  const i = cellAt(mx, my); if (i < 0) return null; const tb = TRIBE[CELLID[i]]; return tb >= 0 ? TRIBEBY[tb] : null;
}
function hitAt(x, y) { for (let i = hits.length - 1; i >= 0; i--) { const h = hits[i]; if (x >= h.b[0] - 2 && x <= h.b[2] + 2 && y >= h.b[1] - 2 && y <= h.b[3] + 2) return h; } return null; }
function showTip(html, x, y) { tip.innerHTML = html; tip.hidden = false; const tw = tip.offsetWidth, th = tip.offsetHeight;
  tip.style.left = cl(x + 14, 8, vw() - tw - 8) + "px"; tip.style.top = cl(y - th - 12, 8, vh() - th - 8) + "px"; }
const esc = s_ => String(s_).replace(/[&<>"]/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;"}[c]));
function typeName(ty) { return LANG === "zh" ? S.types[ty][1] : S.types[ty][0]; }
function kindName(f) { return LANG === "zh" ? f.kind_zh : (KIND_EN[f.kind] || f.kind); }
function tipFor(x, y) {
  const h = hitAt(x, y);
  if (h && h.hearth) return `<div class="k">${t("hearth_k")}</div><div class="n">${esc(nm(h.hearth.near))}</div><div>${t("hearth_since")} ${fy(Math.round(h.hearth.t))}</div>`;
  if (h && (h.town || h.tribe || h.drought)) return tipV2(h);
  if (h && h.f) return `<div class="k">${esc(kindName(h.f))}</div><div class="n">${esc(nm(h.f.name))}</div><div>${t("click")}</div>`;
  const p = h && h.realm ? h.realm : realmAtScreen(x, y);
  if (p === null) return null;
  if (p === 0) { const tb = tribeAtScreen(x, y); if (tb) return `<div class="k">${t("tribe")}</div><div class="n">${esc(tribeLabel(tb, YEAR))}</div><div>${t("tribal_tip")}</div>`;
    return `<div class="n">${t("stateless")}</div><div>${t(k < 0 ? "pre_tip" : "stateless_tip")}</div>`; }
  if (p === -1) return `<div class="n">${t("petty")}</div><div>${t("petty_tip")}</div>`;
  const r = R[p], a = frameData(k).area[p];
  return `<div class="k">${esc(typeName(r.type))}</div><div class="n">${esc(nm(r.name) || t("petty"))}</div><div>${fy(r.born)}–${r.ended ? fy(r.end) : t("standing")} · ${fmt(a / 1e6, 2)} ${t("mkm2")}</div><div>${t("click")}</div>`;
}

// ======================================================================= introduction card (on the map, so it is seen at any page width)
let card = null;                                              // {kind:"realm", p} | {kind:"place", f}
function featurePoint(f) { const p = f.kind === "river" && f.path ? f.path[Math.floor(f.path.length / 2)] : [f.lat, f.lon]; return {lat: p[0], lon: p[1]}; }
function openCard(c) { card = c; renderCard(); }
function closeCard() { card = null; $("card").hidden = true; }
function factsEN(f) {
  const out = [];
  if (f.length_km) out.push(`${fmt(f.length_km)} km long` + (f.rtype === "tributary" ? ", a tributary" : ", flowing to the sea"));
  if (f.area_km2) out.push(`${fmt(f.area_km2 >= 1e5 ? f.area_km2 / 1e6 : f.area_km2, f.area_km2 >= 1e5 ? 2 : 0)} ${f.area_km2 >= 1e5 ? "million km²" : "km²"}`);
  if (f.elev_m) out.push(`${fmt(f.elev_m)} m high`);
  if (f.span_km && f.kind !== "island") out.push(`about ${fmt(f.span_km)} km across`);
  return out.join(" · ");
}
function renderCard() {
  const el = $("card"); if (!card) { el.hidden = true; return; }
  let html = "";
  if (["town", "tribe", "drought"].includes(card.kind)) html = cardV2();
  else if (card.kind === "realm") {
    const r = R[card.p], a = frameData(k).area[card.p] || 0;
    html = `<span class="badge">${swatch(r.type)}${esc(typeName(r.type))}</span><h3>${esc(nm(r.name))}</h3>
      <p>${fy(r.born)}–${r.ended ? fy(r.end) : t("standing")} · ${t("peak")} ${fmt(r.peak_km2 / 1e6, 2)} ${t("mkm2")} (${fy(r.peak_t)})${a > 0 ? ` · ${t("now")} ${fmt(a / 1e6, 2)}` : ""}</p>
      <p>${t("capital")}: ${esc(nm(r.capital) || t("none"))}</p><div class="cbtn"><button class="back" data-a="more">${t("more")}</button><button class="back" data-a="peak">${t("jump_peak")}</button></div>`;
  } else {
    const f = card.f, pt = featurePoint(f), p = realmAtMap(ix(pt.lon), iy(pt.lat));
    const owner = p > 0 ? `<button class="linkish" data-p="${p}">${esc(nm(R[p].name))}</button>` : p === -1 ? t("petty") : t(k < 0 ? "no_states_yet" : "stateless");
    const water = ["lake", "sea", "gulf"].includes(f.kind) || p === null;
    html = `<span class="badge">${esc(kindName(f))}</span><h3>${esc(nm(f.name))}</h3><p>${esc(LANG === "zh" ? (f.info || "") : factsEN(f))}</p>
      ${water ? "" : `<p>${yearStr(YEAR)}${LANG === "zh" ? "，" : ": "}${t("lies_in")} ${owner}</p>`}`;
  }
  el.innerHTML = `<button class="x" aria-label="${t("close")}">×</button>` + html; el.hidden = false;
  el.querySelector(".x").onclick = closeCard;
  el.querySelectorAll("[data-p]").forEach(b => b.onclick = () => select(+b.dataset.p, false, true));
  const more = el.querySelector('[data-a="more"]'); if (more) more.onclick = () => $("panel").scrollIntoView({behavior: "smooth", block: "start"});
  const tp = el.querySelector('[data-a="tpeak"]'); if (tp) tp.onclick = () => { stopPlay(); setFrame(nearestFrame(card.tw.peak_t)); flyTo(card.tw.lon, card.tw.lat, Math.max(s, 0.3)); };
  const pk = el.querySelector('[data-a="peak"]'); if (pk) pk.onclick = () => { const r = R[card.p]; stopPlay(); setFrame(nearestFrame(r.peak_t)); flyTo(r.cap_lon, r.cap_lat, Math.max(s, 0.2)); };
}
function placeCard() { if (card && card.kind === "place") renderCard(); }

// ======================================================================= year
const eraOf = y => y < A.first_state ? (y < (A.chronicle.find(e => e.kind === "hearth") || {t: 0}).t ? t("era_zero") : t("era_pre")) : y < A.first_state + 1500 ? t("era_formative")
  : y < (A.chronicle.find(e => e.kind === "colony" && e.where !== "the outer islands") || {t: 1e9}).t ? t("era_classical") : t("era_voyages");
function setFrame(i) {
  ti = cl(i, 0, TL.length - 1); YEAR = TL[ti]; k = ownIndex(YEAR); $("slider").value = ti;
  $("year").firstChild.nodeValue = yearStr(YEAR); $("era").textContent = eraOf(YEAR);
  drawTrack(); panel(); if (card) renderCard(); apply();
}
function stopPlay() { if (playing) { clearInterval(playing); playing = null; $("play").textContent = t("play"); } }
$("play").onclick = () => { if (playing) return stopPlay(); if (ti >= TL.length - 1) setFrame(0); $("play").textContent = t("pause");
  playing = setInterval(() => { if (ti >= TL.length - 1) return stopPlay(); setFrame(ti + 1); }, 220); };
$("slider").addEventListener("input", e => { stopPlay(); setFrame(+e.target.value); });
let trackVals = null;
function drawTrack() {
  const c = $("tlc"), dpr = window.devicePixelRatio || 1, w = c.clientWidth, h = c.clientHeight; c.width = w * dpr; c.height = h * dpr;
  const g = c.getContext("2d"); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, w, h);
  const css = getComputedStyle(document.documentElement), ink = css.getPropertyValue("--ink-2").trim(), gold = css.getPropertyValue("--gold").trim(), rule = css.getPropertyValue("--rule").trim(), seal = css.getPropertyValue("--seal").trim();
  const n = TL.length, pad = 9, X = i => pad + (w - 2 * pad) * i / (n - 1), base = h - 24, top = 14;
  drawClimateStrip(g, X, w, h, n);
  if (!trackVals) trackVals = TL.map(y => frameData(ownIndex(y)).named);
  const vals = trackVals, mx = Math.max(...vals, 1);
  g.beginPath(); g.moveTo(X(0), base); vals.forEach((v, i) => g.lineTo(X(i), base - (base - top) * v / mx)); g.lineTo(X(n - 1), base); g.closePath();
  g.fillStyle = rule; g.fill(); g.strokeStyle = ink; g.lineWidth = 1.5; g.beginPath(); vals.forEach((v, i) => (i ? g.lineTo : g.moveTo).call(g, X(i), base - (base - top) * v / mx)); g.stroke();
  const t0 = TL[0], t1 = TL[n - 1];
  for (const e of A.chronicle) { const x = pad + (w - 2 * pad) * (e.t - t0) / (t1 - t0); if (x < pad - 1 || x > w - pad + 1) continue;
    g.fillStyle = e.kind === "colony" ? css.getPropertyValue("--t-maritime").trim() : e.kind === "hearth" ? css.getPropertyValue("--t-forest").trim() : gold; g.fillRect(x - 1, 0, 2, 8); }
  g.strokeStyle = seal; g.lineWidth = 2; g.beginPath(); g.moveTo(X(ti), 0); g.lineTo(X(ti), base); g.stroke();
  g.fillStyle = ink; g.font = `11px "IBM Plex Mono", monospace`; g.textBaseline = "top";
  const lab = k < 0 ? `${fmt(100 * farmShare())}% ${t("farmed")}` : `${vals[ti]} ${t("realms_now").toLowerCase()}`;
  g.fillText(lab, Math.min(X(ti) + 4, w - 130), top - 12);
}

// ======================================================================= inspector panel
function swatch(ty) { return `<span class="sw" style="background:var(--t-${ty})"></span>`; }
function panel() {
  const P = $("panel"), fd = frameData(k);
  if (sel && R[sel]) return realmCard(P, R[sel], fd);
  const tot = Object.values(fd.byType).reduce((a, b) => a + b, 0) || 1;
  const items = [];
  for (let p = 1; p < NPOL; p++) if (fd.show[p] && R[p] && R[p].name && fd.area[p] > 0) items.push(p);
  items.sort((a, b) => fd.area[b] - fd.area[a]);
  const q = (P.querySelector("#q") || {}).value || "";
  P.innerHTML = `<div><span class="eyebrow">${t("this_year")}</span><h2>${yearStr(YEAR)}</h2></div>
    <div class="stats"><div><b>${fd.named}</b><span>${t("realms_now")}</span></div><div><b>${fmt(fd.big / 1e6, 2)}</b><span>${t("largest")} (${t("mkm2")})</span></div><div><b>${fmt(100 * farmShare())}%</b><span>${t("farmed")}</span></div></div>
    ${k >= 0 ? `<div><div class="eyebrow" style="color:var(--muted);margin-bottom:6px">${t("by_type_share")}</div><div class="bar">${TYPES.concat(["petty"]).map(ty => fd.byType[ty] > 0 ? `<span style="width:${(100 * fd.byType[ty] / tot).toFixed(2)}%;background:var(--t-${ty})"></span>` : "").join("")}</div></div>` : `<p class="pre">${t("pre_panel")}</p>`}
    ${topTowns(5).length ? `<div><div class="eyebrow" style="color:var(--muted)">${t("top_cities")}</div><div class="list" id="tlist"></div></div>` : ""}
    <input class="search" id="q" type="search" placeholder="${t("search")}" value="${esc(q)}" aria-label="${t("search")}">
    <div><div class="eyebrow" style="color:var(--muted)">${q.trim() ? t("results") : t("top_realms")}</div><div class="list" id="rlist"></div></div>`;
  const tl_ = P.querySelector("#tlist");
  if (tl_) for (const [tw, p] of topTowns(5)) { const b = document.createElement("button"); b.className = "row";
    b.innerHTML = `<span class="sw" style="background:${plate === "parch" ? "#7a2e1c" : "#c9a24a"};border-radius:50%"></span><span class="nm">${esc(nm(tw.name))}</span><span class="ar">${popStr(p * 1000)}</span>`;
    b.onclick = () => { flyTo(tw.lon, tw.lat, Math.max(s, 0.3)); openCard({kind: "town", tw}); }; tl_.append(b); }
  const list = P.querySelector("#rlist"), ql = q.trim().toLowerCase();
  const matchN = n_ => n_ && (n_.toLowerCase().includes(ql) || (NAMEZH[n_] || "").includes(q.trim()));
  if (ql) {
    Object.values(R).filter(r => r.name && matchN(r.name)).sort((a, b) => b.peak_km2 - a.peak_km2).slice(0, 30).forEach(r => {
      const b = document.createElement("button"); b.className = "row"; b.innerHTML = `${swatch(r.type)}<span class="nm">${esc(nm(r.name))}</span><span class="ar">${fy(r.born)}–${fy(r.end)}</span>`;
      b.onclick = () => select(r.id, true, true); list.append(b); });
    TOWNS.filter(tw => tw.name && matchN(tw.name)).sort((a, b) => b.peak - a.peak).slice(0, 12).forEach(tw => {
      const b = document.createElement("button"); b.className = "row"; b.innerHTML = `<span></span><span class="nm">${esc(nm(tw.name))}</span><span class="ar">${t("city")} · ${fy(tw.born)}</span>`;
      b.onclick = () => { if (townPop(tw, YEAR) <= 0) setFrame(nearestFrame(tw.peak_t)); flyTo(tw.lon, tw.lat, Math.max(s, 0.3)); openCard({kind: "town", tw}); }; list.append(b); });
    F.filter(f => matchN(f.name)).slice(0, 20).forEach(f => {
      const b = document.createElement("button"); b.className = "row"; b.innerHTML = `<span></span><span class="nm">${esc(nm(f.name))}</span><span class="ar">${esc(kindName(f))}</span>`;
      b.onclick = () => { const pt = featurePoint(f); flyTo(pt.lon, pt.lat, Math.max(s, Math.min(0.6, (f.s0 || 0.2) * 1.4 + 0.05))); openCard({kind: "place", f}); }; list.append(b); });
  } else for (const p of items.slice(0, 18)) { const r = R[p], b = document.createElement("button"); b.className = "row";
    b.innerHTML = `${swatch(r.type)}<span class="nm">${esc(nm(r.name))}</span><span class="ar">${fmt(fd.area[p] / 1e6, 2)} ${t("mkm2")}</span>`;
    b.onclick = () => select(p, true, true); list.append(b); }
  const qi = P.querySelector("#q"); qi.oninput = () => { panel(); const n_ = $("panel").querySelector("#q"); n_.focus(); n_.setSelectionRange(n_.value.length, n_.value.length); };
}
function realmCard(P, r, fd) {
  const kids = Object.values(R).filter(x => x.parent === r.id && x.name).sort((a, b) => a.born - b.born).slice(0, 6), par = R[r.parent];
  const B = A.base_shares || {}, geo = [["steppe", "geo_steppe"], ["coast", "geo_coast"], ["irr", "geo_irr"], ["high", "geo_high"], ["rain", "geo_rain"]];
  P.innerHTML = `<button class="back" id="back">${t("back")}</button>
    <div class="card"><span class="badge">${swatch(r.type)}${esc(typeName(r.type))}</span><h2>${esc(nm(r.name))}</h2>
    <dl class="kv"><dt>${t("founded")}</dt><dd class="num">${fy(r.born)}</dd><dt>${t("fell")}</dt><dd class="num">${r.ended ? fy(r.end) : t("standing")}</dd>
    <dt>${t("peak")}</dt><dd class="num">${fmt(r.peak_km2 / 1e6, 2)} ${t("mkm2")} · ${fy(r.peak_t)}</dd><dt>${t("capital")}</dt><dd>${esc(nm(r.capital) || t("none"))}</dd>
    <dt>${t("great")}</dt><dd class="num">${fmt(r.years_great)}</dd>
    ${par && par.name ? `<dt>${t("parent")}</dt><dd><button class="linkish" data-p="${par.id}">${esc(nm(par.name))}</button></dd>` : ""}
    ${kids.length ? `<dt>${t("heirs")}</dt><dd>${kids.map(x => `<button class="linkish" data-p="${x.id}">${esc(nm(x.name))}</button>`).join(", ")}</dd>` : ""}</dl>
    <div><div class="eyebrow" style="color:var(--muted);margin-bottom:6px">${t("heartland")}</div><div class="geo">${geo.map(([g_, lab]) => `<div><span>${t(lab)}</span><span class="g"><i style="width:${(100 * r.shares[g_]).toFixed(0)}%"></i>${B[g_] !== undefined ? `<b style="left:${(100 * B[g_]).toFixed(0)}%"></b>` : ""}</span><span class="num">${fmt(100 * r.shares[g_])}%</span></div>`).join("")}
      ${r.shares.overseas > 0.01 ? `<div><span>${t("geo_overseas")}</span><span class="g"><i style="width:${(100 * r.shares.overseas).toFixed(0)}%"></i></span><span class="num">${fmt(100 * r.shares.overseas)}%</span></div>` : ""}</div></div>
    <div style="display:flex;gap:8px;flex-wrap:wrap"><button class="back" id="jpeak">${t("jump_peak")}</button><button class="back" id="jlife">${t("life")}</button></div></div>`;
  P.querySelector("#back").onclick = () => { sel = null; closeCard(); panel(); apply(); };
  P.querySelectorAll("[data-p]").forEach(b => b.onclick = () => select(+b.dataset.p, true, true));
  P.querySelector("#jpeak").onclick = () => { stopPlay(); setFrame(nearestFrame(r.peak_t)); flyTo(r.cap_lon, r.cap_lat, Math.max(s, 0.2)); };
  P.querySelector("#jlife").onclick = () => { stopPlay(); const end = nearestFrame(r.end); setFrame(nearestFrame(r.born)); $("play").textContent = t("pause");
    playing = setInterval(() => { if (ti >= end) return stopPlay(); setFrame(ti + 1); }, 300); };
}
function nearestFrame(tq) { let b = 0; TL.forEach((x, i) => { if (Math.abs(x - tq) < Math.abs(TL[b] - tq)) b = i; }); return b; }
function select(p, jump, withCard) {
  sel = p; const r = R[p];
  if (jump && r) { if (!(frameData(k).area[p] > 0)) setFrame(nearestFrame(r.peak_t)); flyTo(r.cap_lon, r.cap_lat, Math.max(s, 0.18)); }
  if (withCard !== false) openCard({kind: "realm", p});
  panel(); apply();
}

// ======================================================================= pan / zoom / pick
const ptrs = new Map(); let last = null, pinch0 = null, down = null;
viewer.addEventListener("pointerdown", e => { if (e.target.closest(".ctrl,#card")) return; viewer.setPointerCapture(e.pointerId); const r = viewer.getBoundingClientRect();
  ptrs.set(e.pointerId, [e.clientX - r.left, e.clientY - r.top]); viewer.classList.add("dragging"); last = [e.clientX, e.clientY]; down = [e.clientX, e.clientY];
  if (ptrs.size === 2) { const [a, b] = [...ptrs.values()]; pinch0 = {d: Math.hypot(a[0] - b[0], a[1] - b[1]), s}; } });
viewer.addEventListener("pointermove", e => { const r = viewer.getBoundingClientRect(), x = e.clientX - r.left, y = e.clientY - r.top;
  if (!ptrs.has(e.pointerId)) { if (e.pointerType === "mouse" && V && !e.target.closest("#card")) { const h = tipFor(x, y); viewer.style.cursor = h ? "pointer" : ""; if (h) showTip(h, x, y); else tip.hidden = true; } return; }
  ptrs.set(e.pointerId, [x, y]);
  if (ptrs.size === 2 && pinch0) { const [a, b] = [...ptrs.values()], d = Math.hypot(a[0] - b[0], a[1] - b[1]); zoomAt(pinch0.s * d / pinch0.d / s, (a[0] + b[0]) / 2, (a[1] + b[1]) / 2); return; }
  if (Math.hypot(e.clientX - down[0], e.clientY - down[1]) > 4) tip.hidden = true;
  tx += e.clientX - last[0]; ty += e.clientY - last[1]; last = [e.clientX, e.clientY]; apply(); });
const up = e => {
  if (down && ptrs.size === 1 && e.type === "pointerup" && Math.hypot(e.clientX - down[0], e.clientY - down[1]) < 5 && V) {
    const r = viewer.getBoundingClientRect(), x = e.clientX - r.left, y = e.clientY - r.top, h = hitAt(x, y);
    tip.hidden = true;
    if (h && h.f) { openCard({kind: "place", f: h.f}); }                      // a place name: its introduction
    else if (h && h.town) openCard({kind: "town", tw: h.town});
    else if (h && h.tribe) openCard({kind: "tribe", tb: h.tribe});
    else if (h && h.drought) openCard({kind: "drought", e: h.drought});
    else { const p = h && h.realm ? h.realm : realmAtScreen(x, y);
      if (p > 0) select(p, false, true); else { const tb = p === 0 ? tribeAtScreen(x, y) : null; sel = null; if (tb) openCard({kind: "tribe", tb}); else closeCard(); panel(); apply(); } }
  }
  ptrs.delete(e.pointerId); if (ptrs.size < 2) pinch0 = null; if (!ptrs.size) { viewer.classList.remove("dragging"); down = null; } };
viewer.addEventListener("pointerup", up); viewer.addEventListener("pointercancel", up);
viewer.addEventListener("pointerleave", () => { if (!ptrs.size) tip.hidden = true; });
viewer.addEventListener("wheel", e => { if (e.target.closest("#card")) return; e.preventDefault(); tip.hidden = true; const r = viewer.getBoundingClientRect(); zoomAt(Math.exp(-e.deltaY * 0.0015), e.clientX - r.left, e.clientY - r.top); }, {passive: false});
viewer.addEventListener("dblclick", e => { if (e.target.closest("#card")) return; const r = viewer.getBoundingClientRect(); zoomAt(2, e.clientX - r.left, e.clientY - r.top); });
$("zin").onclick = () => zoomAt(1.6, vw() / 2, vh() / 2); $("zout").onclick = () => zoomAt(1 / 1.6, vw() / 2, vh() / 2); $("zfit").onclick = fit;
addEventListener("resize", () => { apply(); drawTrack(); });
function seg(ids, cb) { ids.forEach(id => $(id).onclick = () => { ids.forEach(j => $(j).setAttribute("aria-pressed", String(j === id))); cb(id); }); }
seg(["b-parch", "b-terr"], id => { plate = id === "b-parch" ? "parch" : "terr"; viewer.style.background = VSTYLE[plate].sea; apply(); });
seg(["c-type", "c-realm", "c-none"], id => { cmode = id === "c-type" ? "type" : id === "c-realm" ? "realm" : "none"; buildColours(); apply(); });

// ======================================================================= essays (built from data)
const TYPE_INFO = {en: {
  agrarian: ["Rain-fed farming", "Fields watered by the sky. Most realms, here as on Earth, were kingdoms of villages and lords; they grew largest where plains were wide and rivers carried armies and grain."],
  hydraulic: ["Wittfogel 1957", "Where farming depends on canals in dry valleys, whoever controls the water controls the people. These realms hold irrigated land in arid country, where the model makes states form more readily."],
  maritime: ["Thalassocracy", "Realms of harbours and ships, whose heartland hugs the coast or lies overseas. Seafaring knowledge builds up on settled coasts and outlives the realms that gathered it."],
  steppe: ["Barfield 1989 · Turchin et al. 2013", "Horse peoples of the grassland. Their strength comes from tribute and plunder of the farming realms they border; when they conquer farmland they settle and rule it."],
  highland: ["Scott 2009", "Realms behind mountain walls. Rugged land defends itself: states take the valleys first, and upland peoples keep their independence longest."],
  forest: ["Rainforest belt", "Realms of the equatorial forest, typed by geography alone: the model has no special rule for them, so they show where rainforest happens to carry dense farming peoples."]}};
const ABL_ORDER = ["baseline", "circ", "hyd", "asab", "steppe", "terrain", "reach", "sea", "shuffle", "climate", "const"];
const median = v => { const a = v.filter(x => x !== null && x !== undefined && !Number.isNaN(x)).sort((p, q) => p - q); return a.length ? (a.length % 2 ? a[(a.length - 1) / 2] : (a[a.length / 2 - 1] + a[a.length / 2]) / 2) : null; };
function figures() {
  const big = Object.values(R).filter(r => r.name).sort((a, b) => b.peak_km2 - a.peak_km2)[0];
  const items = [[fy(A.first_state) + "–" + fy(A.t_end), t("fig_years")], [A.n_pristine, t("fig_pristine")], [fmt(A.n_named), t("fig_named")],
    [fmt(big.peak_km2 / 1e6, 1) + " " + t("mkm2"), t("fig_largest")], [fmt(A.n_colonies), t("fig_colonies")], [fy(A.t_end), t("fig_kaldfell")]];
  $("figures").innerHTML = items.map(([v, l]) => `<div><b>${v}</b><span>${l}</span></div>`).join("");
}
function legend() {
  $("legend").innerHTML = TYPES.map(ty => `<span><i style="background:var(--t-${ty})"></i>${esc(typeName(ty))}</span>`).join("") + `<span><i style="background:var(--t-petty)"></i>${t("petty")}</span>`;
}
function typeCards() {
  const info = (TYPE_INFO[LANG] || TYPE_INFO.en);
  $("typecards").innerHTML = TYPES.map(ty => {
    const rs = Object.values(R).filter(r => r.name && r.type === ty).sort((a, b) => b.peak_km2 - a.peak_km2);
    const ex = rs[0];
    return `<article class="type"><span class="theory">${esc(info[ty][0])}</span><h3>${swatch(ty)}${esc(typeName(ty))}</h3><p>${esc(info[ty][1])}</p>
      <span class="count">${fmt(rs.length)} ${t("realms_of_type")}${ex ? ` · ${t("ex")}: <button class="linkish" data-p="${ex.id}">${esc(nm(ex.name))}</button> (${fmt(ex.peak_km2 / 1e6, 1)} ${t("mkm2")})` : ""}</span></article>`;
  }).join("");
  $("typecards").querySelectorAll("[data-p]").forEach(b => b.onclick = () => { select(+b.dataset.p, true); $("viewer").scrollIntoView({behavior: "smooth", block: "center"}); });
}
function dotChart(title, unit, key, xf, opt = {}) {
  const css = getComputedStyle(document.documentElement), ink = css.getPropertyValue("--ink").trim(), mut = css.getPropertyValue("--muted").trim(),
    rule = css.getPropertyValue("--rule").trim(), seal = css.getPropertyValue("--seal").trim(), gold = css.getPropertyValue("--gold").trim(), chip = css.getPropertyValue("--chip").trim();
  const rows = ABL_ORDER.map(a => ({a, v: (A.ablation[a] || []).map(xf)}));
  const all = rows.flatMap(r => r.v).filter(v => v !== null && Number.isFinite(v));
  let lo = Math.min(...all), hi = Math.max(...all); if (opt.zero) lo = 0;
  const raw = (hi - lo) / 4 || 1, mag = 10 ** Math.floor(Math.log10(raw)), step = [1, 2, 2.5, 5, 10].map(m => m * mag).find(v => v >= raw);
  lo = Math.floor(lo / step) * step; hi = Math.ceil(hi / step) * step; if (hi === lo) hi = lo + step;
  const Wc = 360, LW = 132, rh = 22, Hc = rows.length * rh + 30, X = v => LW + (Wc - LW - 12) * (v - lo) / (hi - lo);
  let g = `<svg viewBox="0 0 ${Wc} ${Hc}" role="img" aria-label="${esc(title)}">`;
  rows.forEach((r, i) => {
    const y = 10 + i * rh + rh / 2;
    if (r.a === "baseline") g += `<rect x="0" y="${y - rh / 2}" width="${Wc}" height="${rh}" fill="${chip}"/>`;
    g += `<text x="${LW - 8}" y="${y + 4}" text-anchor="end" font-size="11.5" fill="${r.a === "baseline" ? ink : mut}" font-family="IBM Plex Sans Condensed, sans-serif">${esc(T[LANG] && T[LANG].abl ? T[LANG].abl[r.a] : T.en.abl[r.a])}</text>`;
    const vals = r.v.filter(v => v !== null && Number.isFinite(v));
    if (!vals.length) { g += `<text x="${LW + 4}" y="${y + 4}" font-size="11.5" fill="${seal}" font-family="IBM Plex Sans Condensed, sans-serif">${esc(opt.never || t("never"))}</text>`; return; }
    vals.forEach((v, j) => { g += `<circle cx="${X(v).toFixed(1)}" cy="${(y + ((j % 5) - 2) * 1.6).toFixed(1)}" r="3.2" fill="${r.a === "baseline" ? gold : ink}" fill-opacity="${r.a === "baseline" ? 0.9 : 0.45}"/>`; });
    const m = median(vals); g += `<rect x="${(X(m) - 1.5).toFixed(1)}" y="${y - 8}" width="3" height="16" rx="1.5" fill="${seal}"/>`;
  });
  for (let v = lo; v <= hi + step / 2; v += step) { const x = X(v);
    g += `<line x1="${x}" x2="${x}" y1="8" y2="${Hc - 20}" stroke="${rule}" stroke-width="1"/><text x="${x}" y="${Hc - 6}" text-anchor="middle" font-size="10.5" fill="${mut}" font-family="IBM Plex Mono, monospace">${fmt(v, Number.isInteger(step) ? 0 : 1)}</text>`; }
  g += "</svg>";
  return `<div class="chart"><h3>${esc(title)}</h3><p>${esc(unit)}</p>${g}</div>`;
}
function charts() {
  $("charts").innerHTML = dotChart(t("ch_maxA"), t("ch_maxA_u"), "maxA", x => x.maxA ? x.maxA / 1e6 : null, {dec: 1, zero: true}) +
    dotChart(t("ch_life"), t("ch_life_u"), "life", x => x.life, {zero: true}) +
    dotChart(t("ch_rug"), t("ch_rug_u"), "rug", x => x.sl_rug === null ? null : 100 * x.sl_rug, {zero: true}) +
    dotChart(t("ch_kf"), t("ch_kf_u"), "kf", x => x.kaldfell, {never: t("ch_kf_never")});
  const M_ = (a, f) => median((A.ablation[a] || []).map(f));
  const maxA = a => M_(a, x => x.maxA ? x.maxA / 1e6 : null), life = a => M_(a, x => x.life), rug = a => M_(a, x => x.sl_rug), flat = a => M_(a, x => x.sl_flat);
  const F_ = LANG === "zh" ? FINDINGS_ZH : FINDINGS_EN;
  $("findings").innerHTML = F_({maxA, life, rug, flat, circ1: a => M_(a, x => x.circ1), circF: a => M_(a, x => x.circF), lag: a => M_(a, x => x.lag),
    nomad: a => M_(a, x => x.nomad), effN: a => M_(a, x => x.effN)}).map(s_ => `<li>${s_}</li>`).join("");
  climateEssay();
}
function FINDINGS_EN(m) {
  const f1 = v => fmt(v, 1), f0 = v => fmt(v), p = v => fmt(100 * v);
  return [
    `<b>Horses set the rhythm of empire.</b> Without steppe peoples and cavalry, great powers last ${f0(m.life("steppe"))} years instead of ${f0(m.life("baseline"))}, and the largest realm is ${f1(m.maxA("steppe"))} against ${f1(m.maxA("baseline"))} million km². Turchin and colleagues tie the largest Old World empires to the warhorse; here the horse above all shortens their lives.`,
    `<b>Distance is what keeps empires in check.</b> When power no longer fades with distance from the capital, one realm swallows almost everything: the largest reaches ${f1(m.maxA("reach"))} million km², the world holds the equivalent of ${f0(m.effN("reach"))} equal realms instead of ${f0(m.effN("baseline"))}, and great powers fall within ${f0(m.life("reach"))} years.`,
    `<b>Geography matters, through the steppe frontier.</b> With hills, steppe, irrigation and surroundings shuffled among the farmland (same people and coasts), the first states appear about ${f0(m.lag("baseline") - m.lag("shuffle"))} years sooner after farming, great powers last ${f0(m.life("shuffle"))} instead of ${f0(m.life("baseline"))} years, and steppe peoples found ${p(m.nomad("shuffle"))}% of great powers instead of ${p(m.nomad("baseline"))}%. Where the grassland meets the fields decides where nomads rise, revolt and push in; scrambling it scrambles that frontier. An earlier version of this model, without steppe revolts or drought, found geography almost irrelevant: the answer depends on which mechanisms connect place to power.`,
    `<b>Circumscription and irrigation leave little trace.</b> Switching off either rule moves the largest realm by a few percent and lifespans by about ten years. The first states sit in less hemmed-in country than the average farm (index ${fmt(m.circ1("baseline"), 2)} against ${fmt(m.circF("baseline"), 2)}), because they need dense populations first: in this world Carneiro's and Wittfogel's mechanisms are real but small.`,
    `<b>Mountain refuges are a small effect here.</b> At year 7000, ${p(m.rug("baseline"))}% of rugged farmland is outside any state against ${p(m.flat("baseline"))}% of flat farmland; without the defensive bonus of rough terrain both fall to ${p(m.rug("terrain"))}%. Once realms consolidate their territory, few pockets of the stateless survive anywhere.`,
    `<b>No seafaring knowledge, no Kaldfell.</b> With knowledge of the sea switched off, not one of sixteen runs reaches Kaldfell; with it, every run does.`];
}
let FINDINGS_ZH = FINDINGS_EN;
// ---- climate essay: temperature history and the timing test (full model vs a placebo history without climate shocks)
function climateEssay() {
  if (!CLIM || !CLIM.experiment) { $("climate").hidden = true; return; }
  const css = getComputedStyle(document.documentElement), ink = css.getPropertyValue("--ink").trim(), mut = css.getPropertyValue("--muted").trim(),
    rule = css.getPropertyValue("--rule").trim(), seal = css.getPropertyValue("--seal").trim(), gold = css.getPropertyValue("--gold").trim();
  const yrs = CLIM.years, dT = CLIM.dT, Wc = 640, Hc = 170, X = y => 40 + (Wc - 52) * y / yrs[yrs.length - 1], Y = v => 20 + (Hc - 50) * (1 - (v + 1) / 2);
  let g = `<svg viewBox="0 0 ${Wc} ${Hc}" style="max-width:760px" role="img" aria-label="${esc(t("cl_temp"))}">`;
  for (const e of CLIM.events) if (e.kind === "megadrought" && e.cont !== "the sea") g += `<rect x="${X(e.start).toFixed(1)}" y="${Hc - 28}" width="${Math.max(2, X(e.end) - X(e.start)).toFixed(1)}" height="6" fill="#cd6e1e" fill-opacity="0.85"/>`;
  for (const v of [-1, -0.5, 0, 0.5, 1]) g += `<line x1="40" x2="${Wc - 12}" y1="${Y(v)}" y2="${Y(v)}" stroke="${rule}"/><text x="34" y="${Y(v) + 4}" text-anchor="end" font-size="10.5" fill="${mut}" font-family="IBM Plex Mono, monospace">${v > 0 ? "+" : ""}${fmt(v, 1)}</text>`;
  g += `<path d="${yrs.map((y, i) => `${i ? "L" : "M"}${X(y).toFixed(1)},${Y(dT[i]).toFixed(1)}`).join("")}" fill="none" stroke="${ink}" stroke-width="1.2"/>`;
  for (let y = 0; y <= yrs[yrs.length - 1]; y += 2000) g += `<text x="${X(y)}" y="${Hc - 8}" text-anchor="middle" font-size="10.5" fill="${mut}" font-family="IBM Plex Mono, monospace">${fy(y)}</text>`;
  g += `<line x1="${X(A.first_state)}" x2="${X(A.first_state)}" y1="14" y2="${Hc - 30}" stroke="${seal}" stroke-dasharray="3 3"/><text x="${X(A.first_state) + 4}" y="22" font-size="10.5" fill="${seal}" font-family="IBM Plex Sans Condensed, sans-serif">${esc(t("cl_first_state"))}</text></svg>`;
  const E = CLIM.experiment, full = E.final || E.full, pl = E.const, kinds = ["steppe_revolt", "nomads", "breakup", "secession", "city_razed"];
  const xs = kinds.flatMap(kk => [full[kk], pl[kk]]).flatMap(q => q && q.enrich_ci95 ? q.enrich_ci95 : q && q.enrich_mean ? [q.enrich_mean] : []);
  const lo = Math.min(0.5, ...xs), hi = Math.max(1.6, ...xs), Wd = 420, LW = 150, rh = 24, Hd = kinds.length * rh + 34, XX = v => LW + (Wd - LW - 14) * (v - lo) / (hi - lo);
  let h2 = `<svg viewBox="0 0 ${Wd} ${Hd}" style="max-width:560px" role="img" aria-label="${esc(t("cl_timing"))}"><line x1="${XX(1)}" x2="${XX(1)}" y1="6" y2="${Hd - 22}" stroke="${mut}" stroke-dasharray="3 3"/>`;
  kinds.forEach((kk, i) => { const y = 14 + i * rh;
    h2 += `<text x="${LW - 8}" y="${y + 4}" text-anchor="end" font-size="11.5" fill="${ink}" font-family="IBM Plex Sans Condensed, sans-serif">${esc(t("ev_" + kk))}</text>`;
    [[pl[kk], ink, 0.45, -4], [full[kk], gold, 1, 4]].forEach(([q, c_, op, dy]) => { if (!q || q.enrich_mean === null) return;
      if (q.enrich_ci95) h2 += `<line x1="${XX(q.enrich_ci95[0]).toFixed(1)}" x2="${XX(q.enrich_ci95[1]).toFixed(1)}" y1="${y + dy}" y2="${y + dy}" stroke="${c_}" stroke-opacity="${op}" stroke-width="2"/>`;
      h2 += `<circle cx="${XX(q.enrich_mean).toFixed(1)}" cy="${y + dy}" r="4" fill="${c_}" fill-opacity="${op}"/>`; }); });
  for (const v of [0.5, 1, 1.5, 2]) if (v >= lo && v <= hi) h2 += `<text x="${XX(v)}" y="${Hd - 8}" text-anchor="middle" font-size="10.5" fill="${mut}" font-family="IBM Plex Mono, monospace">${fmt(v, 1)}×</text>`;
  h2 += "</svg>";
  $("climcharts").innerHTML = `<div class="chart" style="grid-column:1/-1"><h3>${esc(t("cl_temp"))}</h3><p>${esc(t("cl_temp_u"))}</p>${g}</div>
    <div class="chart" style="grid-column:1/-1"><h3>${esc(t("cl_timing"))}</h3><p>${esc(t("cl_timing_u"))}</p>${h2}</div>`;
  const M_ = (a, f) => median((A.ablation[a] || []).map(f));
  const m = {life: a => M_(a, x => x.life), full, pl, nT: A.n_towns, nR: A.n_razed};
  $("climtext").innerHTML = (LANG === "zh" && typeof CLIM_ZH === "function" ? CLIM_ZH(m) : CLIM_EN(m)).map(p => `<p>${p}</p>`).join("");
}
function CLIM_EN(m) {
  const e = q => q && q.enrich_mean !== null ? fmt(q.enrich_mean, 2) : "–", ci = q => q && q.enrich_ci95 ? `${fmt(q.enrich_ci95[0], 2)}–${fmt(q.enrich_ci95[1], 2)}` : "";
  const sh = 100 * (1 - m.life("baseline") / m.life("const"));
  return [`<b>Globally the swings are small; locally they are not.</b> A change of one degree in the world's mean temperature moves the number of people the planet can feed by about one percent, much as on Earth. But a great drought can cut the people of a region by up to two fifths for a few generations, and these blows fall unevenly, on one valley or steppe at a time.`,
    `<b>Drought drives the nomads.</b> When the grassland dries, its peoples raid and rise against the farming empires that rule them: steppe revolts are ${e(m.full.steppe_revolt)} times as common in dry decades as chance would have it (95% interval ${ci(m.full.steppe_revolt)}), against ${e(m.pl.steppe_revolt)} in a placebo history where the same decades brought no drought. This is the push Bai and Kung found in two thousand years of Chinese records.`,
    `<b>Hunger shortens empires, but does not time their fall.</b> Great powers last ${fmt(m.life("baseline"))} years with the climate history against ${fmt(m.life("const"))} without it, about ${fmt(sh)}% shorter. Yet great break-ups are not clearly concentrated in famine decades (${e(m.full.breakup)} against ${e(m.pl.breakup)} in the placebo): in this model cohesion and conquest bring empires down, and hard times only add weight. Climate is one push among several, as in most of the historical literature.`,
    `<b>Cities die by the sword.</b> Of ${fmt(m.nT)} towns that grew past fifteen thousand people, ${fmt(m.nR)} were taken and razed at least once; none was abandoned for hunger alone, because even the worst droughts never emptied a city's hinterland. Sackings are, if anything, rarer in famine decades (${e(m.full.city_razed)}×): hungry armies attack less.`];
}
let CLIM_ZH = null;
function chronicle() {
  const box = $("chron"); box.innerHTML = "";
  for (const e of A.chronicle) {
    const b = document.createElement("button"); b.className = "ev kind-" + e.kind;
    b.innerHTML = `<span class="y">${fy(Math.round(e.t))}</span><span class="d">${chronText(e)}</span>`;
    b.onclick = ev_ => { const lp = ev_.target.closest("[data-p]"); stopPlay(); setFrame(nearestFrame(e.t));
      const p = lp ? +lp.dataset.p : [e.realm, e.heir].find(x => x && R[x] && R[x].name);
      if (p) select(p, false, true); flyTo(e.lon, e.lat, e.kind === "nav" ? fitS() : 0.22); $("viewer").scrollIntoView({behavior: "smooth", block: "center"}); };
    box.append(b);
  }
}
function chronText(e) {
  if (LANG === "zh" && typeof CHRON_ZH === "function") return CHRON_ZH(e);
  const rn = (x, id) => x ? `<b class="linkish" data-p="${id || ""}">${esc(nm(x))}</b>` : "";
  switch (e.kind) {
    case "hearth": return `Farming begins in ${esc(nm(e.cont))}, near ${esc(nm(e.near))}: one of the four hearths of this world.`;
    case "nav": return `People learn to sail along the coasts; straits of up to about 300 km can now be crossed.`;
    case "pristine": return `A first state arises in ${esc(nm(e.cont))}, near ${esc(nm(e.near))}${e.tribe ? `, among the ${esc(nm(e.tribe))} tribes` : ""}.` + (e.heir_name ? ` Its line leads to the ${rn(e.heir_name, e.heir)}.` : "");
    case "nomads": return `Horse peoples of the steppe near ${esc(nm(e.near))} unite into a confederacy.` + (e.heir_name ? ` Their heirs include the ${rn(e.heir_name, e.heir)}.` : "");
    case "colony": return e.where === "Kaldfell" ? `First ships reach <b>Kaldfell</b>, landing near ${esc(nm(e.near))}.${e.realm_name ? ` They sail for the ${rn(e.realm_name, e.realm)}.` : ""}` : `First settlers reach ${esc(nm(e.where))}${e.realm_name ? `, sailing for the ${rn(e.realm_name, e.realm)}` : ""}.`;
    case "peak": return `The ${rn(e.realm_name, e.realm)} stands at its height: ${fmt(e.km2 / 1e6, 1)} million km².`;
    case "drought": return `A great drought settles on ${esc(nm(e.cont))} around ${esc(nm(e.near))}, cutting the rains by up to ${fmt(100 * e.depth)}% for ${fmt(e.years)} years.`;
    case "volcano": return `Great eruptions darken the sky: the world cools by about ${fmt(-e.dT, 1)} °C for a generation.`;
    case "razed": return `<b>${esc(nm(e.town))}</b>, once a city of ${popStr(e.peak)}, is taken and razed${e.by ? ` by the ${rn(e.by)}` : ""}.`;
    case "metropolis": return `<b>${esc(nm(e.town))}</b> becomes the greatest city of its age, with ${popStr(e.peak)} people.`;
  }
  return "";
}
let CHRON_ZH = null;
function voyage() {
  const kf = A.kaldfell_seeds, lo = Math.min(...kf) - 150, hi = Math.max(...kf) + 150, Wc = 420, Hc = 92, X = v => 16 + (Wc - 32) * (v - lo) / (hi - lo);
  const css = getComputedStyle(document.documentElement), ink = css.getPropertyValue("--ink").trim(), mut = css.getPropertyValue("--muted").trim(), seal = css.getPropertyValue("--seal").trim(), rule = css.getPropertyValue("--rule").trim(), gold = css.getPropertyValue("--gold").trim();
  let g = `<svg viewBox="0 0 ${Wc} ${Hc}" role="img" aria-label="${t("kf_title")}"><line x1="16" x2="${Wc - 16}" y1="50" y2="50" stroke="${rule}"/>`;
  const seen = {}; kf.forEach(v => { const n_ = seen[v] = (seen[v] || 0) + 1; g += `<circle cx="${X(v)}" cy="${50 - (n_ - 1) * 9}" r="4" fill="${v === A.t_end && !g.includes("data-this") ? gold : ink}" fill-opacity="${v === A.t_end ? 1 : 0.5}" ${v === A.t_end ? 'data-this="1"' : ""}/>`; });
  g += `<text x="${X(A.t_end)}" y="${16}" text-anchor="middle" font-size="11" fill="${seal}" font-family="IBM Plex Sans Condensed, sans-serif">${t("kf_this")} · ${fy(A.t_end)}</text>`;
  for (let i = 0; i <= 4; i++) { const v = Math.round((lo + (hi - lo) * i / 4) / 50) * 50; g += `<text x="${X(v)}" y="${Hc - 8}" text-anchor="middle" font-size="10.5" fill="${mut}" font-family="IBM Plex Mono, monospace">${fy(v)}</text>`; }
  g += "</svg>";
  $("kfchart").innerHTML = `<h3>${t("kf_title")}</h3><p>${t("median")} ${fy(median(kf))}</p>${g}`;
  $("voytext").innerHTML = (LANG === "zh" && typeof VOY_ZH === "function" ? VOY_ZH() : VOY_EN()).map(p => `<p>${p}</p>`).join("");
}
let VOY_ZH = null;
function VOY_EN() {
  const v = A.voyage, rat = v.by_home.Ratagalael || 0;
  return [`Kaldfell lies far from both farming continents. From the eastern coast of Eastburgland the open sea runs for more than three thousand kilometres. The road that worked lay on the other side of the world: from the northern shores of Ratagalael through an arc of small islands to the cold continent of Gragard, with the longest leap about ${fmt(v.hop_main)} km of open water, and then some ${fmt(v.hop_last)} km across the sea beyond the left edge of the map. The world is round, so that sea joins the map's left edge to its right, where Kaldfell lies.`,
    `Coastal sailing began in year ${fmt(A.nav_year)}, with a reach of about 300 km. In the model, knowledge of the sea builds up wherever people live on settled coasts, spreads along shores, and survives the fall of the realms that gathered it; the reach grows as 300 km × (1 + knowledge). The pace is set by analogy with Earth, where the first long open-sea crossings (the Lapita voyages into Remote Oceania, the Norse reaching Iceland) came several thousand years after people began to farm and sail along their coasts.`,
    `${fmt(rat)} of the ${fmt(v.n)} landings were made by realms of Ratagalael. Settlers took the outer islands from year ${fmt(v.first.islands)}, the northwestern arc in the centuries before 8400, the shores of Gragard in ${fmt(v.first.Gragard)}, and the coast of Kaldfell in ${fmt(v.first.Kaldfell)}, landing at the far right edge of the map. Across sixteen runs of the same world the first landing falls between ${fmt(Math.min(...A.kaldfell_seeds))} and ${fmt(Math.max(...A.kaldfell_seeds))}. The pace of seafaring is a choice of the model, not fitted to data, so read the year as one plausible history, not a prediction.`];
}
function method() {
  const M = LANG === "zh" && typeof METHOD_ZH === "function" ? METHOD_ZH() : METHOD_EN();
  $("methodcols").innerHTML = M.map(([h, body]) => `<div><h3>${h}</h3>${body}</div>`).join("");
  $("credits").innerHTML = LANG === "zh" && typeof CREDITS_ZH === "string" ? CREDITS_ZH : CREDITS_EN;
}
let METHOD_ZH = null, CREDITS_ZH = null;
function METHOD_EN() {
  return [["Climate, people and farming", `<p>A climate history modelled on Earth's Holocene (warm optimum, slow cooling, volcanic winters, regional droughts) shifts the climate model of this world between its present state and its ice-age and greenhouse runs; carrying capacity is recomputed in twenty climate states with the same Earth-calibrated model (about 500 million people around 1500 CE). Farming spreads from four hearths as a travelling wave calibrated on the European Neolithic; people grow toward what the land feeds that decade and starve or flee when it feeds fewer.</p>`],
    ["Tribes, towns and states", `<p>From the start both old continents are peopled: the land is divided among some four hundred tribes, foragers until farming arrives. On a grid of 78 km cells, every ten years: dense farmland may become a state, most readily around big towns; realms fight with power that fades with distance from the capital; cohesion grows on contested frontiers; large realms with low cohesion break apart, more easily when the land feeds fewer than it used to; nomads rise beside rich farmland and in revolt against farming empires, pushed by drought; a realm's land must stay in one piece; seafaring knowledge builds on coasts. Towns are founded where the hinterland is dense, grow toward a share of it (capitals toward a share of their realm), are sacked when taken and sometimes razed.</p>`],
    ["Calibration", `<p>Soft targets, as rough Earth analogues:</p><ul><li>first state 4,000–6,000 years after farming begins</li><li>largest realm 2–8 million km² late in the history</li><li>great powers last 200–350 years on average (Arbesman 2011; Ciliberti 2025)</li><li>steppe peoples found 8–35% of great powers</li><li>15–30 equivalent realms, the ten largest holding half to three quarters of state land</li><li>largest city 0.3–1.2 million, ten to forty cities over 100,000, 5–15% of people in towns, rank-size slope near 1</li></ul><p>384 random parameter sets, a refined search of 384 more around the best, then the best twelve with eight seeds each. The chosen set meets nearly all targets in a typical run (great powers live a little long, at about 380 years, and steppe peoples found about 40% of them); the history shown is the run of sixteen closest to their medians.</p>`],
    ["Limits", `<ul><li>Areas are approximate (78 km cells); the climate model sees the world at about 600 km.</li><li>No languages, religions, trade or diplomacy; war is the only way realms grow.</li><li>Population responds to climate but not to states: wars do not kill farmers, and no city is ever emptied by hunger alone.</li><li>Tribes are drawn from population alone, about 400 km apart; their names are invented.</li><li>A few empires stay great for very long (the longest over two thousand years): the average is calibrated, the tail is not.</li></ul>`],
    ["Sources", `<p>Carneiro 1970; Wittfogel 1957; Ibn Khaldun and Turchin 2003; Barfield 1989; Turchin, Currie, Turner & Gavrilets 2013 (PNAS); Turchin & Nefedov 2009 (Secular Cycles); Zhang et al. 2007 (PNAS, climate and war in China); Bai & Kung 2011 (Review of Economics and Statistics, rainfall and nomad incursions); Pederson et al. 2014 (PNAS, pluvials and the Mongols); Scott 2009; Boulding 1962; Arbesman 2011; Ciliberti 2025; Chandler 1987 and Modelski 2003 (historical city sizes).</p>`]];
}
const CREDITS_EN = `Simulated on the Fir cluster (Digital Research Alliance of Canada). Map icons from game-icons.net by Delapouite, Lorc and Caro Asercion, CC BY 3.0. Fonts: IM Fell English (SIL Open Font License), Source Serif 4, IBM Plex, Noto Serif SC, ZCOOL XiaoWei. All names are invented.`;

// ======================================================================= language
const HTML_EN = {}, HTML_ZH = {};
function applyLang(l) {
  LANG = l; document.documentElement.lang = l === "zh" ? "zh" : "en";
  const WORD = ["No", "One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "Nine", "Ten", "Eleven", "Twelve"];
  document.querySelectorAll("[data-i18n]").forEach(el => { const kk = el.dataset.i18n; if (!(kk in HTML_EN)) HTML_EN[kk] = el.textContent;
    let txt = (l === "zh" && HTML_ZH[kk]) ? HTML_ZH[kk] : HTML_EN[kk];
    if (A && txt.includes("{N}")) txt = txt.replace("{N}", l === "zh" ? String(A.n_pristine) : (WORD[A.n_pristine] || String(A.n_pristine)));
    el.textContent = txt; });
  $("lang-en").setAttribute("aria-pressed", String(l === "en")); $("lang-zh").setAttribute("aria-pressed", String(l === "zh"));
  document.title = l === "zh" ? "古典时代 · 矢量地图集" : "Classical Age Vector Atlas";
  wcache.clear(); if (!S) return;
  if (l === "zh") document.fonts.load('16px "Noto Serif SC"', "国家山河湖海王帝联盟").then(() => { wcache.clear(); apply(); }).catch(() => {});
  $("play").textContent = playing ? t("pause") : t("play");
  trackVals = null; figures(); legend(); typeCards(); charts(); chronicle(); voyage(); method(); setFrame(ti);
  try { history.replaceState(null, "", l === "zh" ? "#zh" : "#en"); } catch (e) {}
}
$("lang-en").onclick = () => applyLang("en"); $("lang-zh").onclick = () => applyLang("zh");
// charts and the year track read colours from the theme tokens: redraw them when the theme changes
const rethemed = () => { if (S) { charts(); voyage(); drawTrack(); } };
new MutationObserver(rethemed).observe(document.documentElement, {attributes: true, attributeFilter: ["data-theme"]});
try { matchMedia("(prefers-color-scheme: dark)").addEventListener("change", rethemed); } catch (e) {}

// ======================================================================= boot
const fontsReady = Promise.all(['16px "IM Fell English"', 'italic 16px "IM Fell English"', '16px "IM Fell English SC"'].map(f => document.fonts.load(f))).catch(() => {});
(async () => {
  try {
    const J = u => fetch(u).then(r => { if (!r.ok) throw new Error(u + " " + r.status); return r.json(); });
    const [s_, a_, lod, ic, zh, tw_, tr_, cl_] = await Promise.all([J("data/states.json"), J("data/atlas.json"), J("data/lod.json"), J("data/icons.json"), J("data/zh.json").catch(() => null),
      J("data/towns.json").catch(() => null), J("data/tribes.json").catch(() => null), J("data/climate.json").catch(() => null)]);
    if (tw_) { TOWNS = tw_.towns; TW0 = tw_.t0; TWDT = tw_.dt; }
    if (tr_) { TRIBES = tr_.tribes; TRIBES.forEach(x => TRIBEBY[x.id] = x); buildTribeColours(); }
    CLIM = cl_;
    S = s_; A = a_; F = lod.features.filter(f => NATURAL.has(f.kind)); OBS = lod.obstacles || {};
    for (const [kk, d] of Object.entries(ic)) P2D[kk] = new Path2D(d);
    S.realms.forEach(r => { R[r.id] = r; NPOL = Math.max(NPOL, r.id + 1); });
    F.forEach(f => { if (f.kind === "river") prepRiver(f); });
    if (zh) { Object.assign(NAMEZH, zh.names || {}); Object.assign(HTML_ZH, zh.html || {}); T.zh = zh.ui || {}; if (zh.ui && zh.ui.abl) T.zh.abl = zh.ui.abl; TYPE_INFO.zh = zh.types; }
    if (TRIBES.length) { const tim = await loadImg("data/tribe.png"), td = decode(tim); TRIBE = new Int32Array(tim.naturalWidth * tim.naturalHeight);
      for (let q = 0; q < TRIBE.length; q++) TRIBE[q] = ((td[q * 4] << 16) | (td[q * 4 + 1] << 8) | td[q * 4 + 2]) - 1; }
    const nAt = Math.ceil(S.times.length / S.atlas_frames);
    const [vec, fm, fj, ...atl] = await Promise.all([J("data/vector.json"), loadImg("data/farm.png"), J("data/farm.json"),
      ...Array.from({length: nAt}, (_, i) => loadImg(`data/own_${String(i).padStart(2, "0")}.png`).catch(() => null))]);
    buildVector(vec); OBS = {};
    { const fd_ = decode(fm), [fh, fw] = fj.grid; FSN = fj.snaps;
      for (let f = 0; f < FSN.length; f++) { const a = new Uint8Array(fh * fw); for (let c = 0; c < fh * fw; c++) a[c] = fd_[(f * fh * fw + c) * 4]; FARM.push(a); } }
    const [gh, gw] = S.grid, per = S.atlas_frames;
    atl.forEach((im, ai) => { if (!im) return; const dd = decode(im), nfr = im.naturalHeight / gh;
      for (let f = 0; f < nfr && ai * per + f < S.times.length; f++) { const o = new Uint16Array(gh * gw);
        for (let c = 0; c < gh * gw; c++) { const j = (f * gh * gw + c) * 4; o[c] = (dd[j] << 16) | (dd[j + 1] << 8) | dd[j + 2]; }
        OWN[ai * per + f] = o; } });
    CELLA = new Float64Array(gh * gw);
    for (const c of CELLID) { const y = (c / gw) | 0; CELLA[c] = (40000 / gw) ** 2 * Math.cos(((90 - (y + 0.5) * 180 / gh) * Math.PI) / 180); }
    buildColours();
    for (let y = 0; y <= A.t_end + 1e-6; y += 50) TL.push(y);
    if (TL[TL.length - 1] < A.t_end) TL.push(A.t_end);
    $("busy").hidden = true; fit();
    await fontsReady; wcache.clear();
    $("slider").max = TL.length - 1; ti = TL.length - 1;
    applyLang(location.hash === "#zh" ? "zh" : "en");
    setFrame(TL.length - 1);
  } catch (err) { console.error(err); $("busy").textContent = "The atlas could not load. Reload the page to try again."; }
})();
window.__atlas = {get s() { return s; }, get k() { return k; }, setS(v) { const c = [(vw() / 2 - tx) / s, (vh() / 2 - ty) / s]; s = v; tx = vw() / 2 - s * c[0]; ty = vh() / 2 - s * c[1]; apply(); },
  center(lon, lat) { tx = vw() / 2 - s * ix(lon); ty = vh() / 2 - s * iy(lat); apply(); }, setFrame, get hits() { return hits; }, R: () => R};

// ======================================================================= Chinese edition: sentences built from data
FINDINGS_ZH = m => {
  const f1 = v => fmt(v, 1), f0 = v => fmt(v), p = v => fmt(100 * v);
  return [
    `<b>马匹决定了帝国的节奏。</b>去掉草原民族和骑兵后，大国的寿命从 ${f0(m.life("baseline"))} 年变成 ${f0(m.life("steppe"))} 年，最大国家是 ${f1(m.maxA("steppe"))} 对 ${f1(m.maxA("baseline"))} 百万平方公里。图尔钦等人把旧大陆最大的帝国与战马联系起来；在这里，马匹首先缩短了帝国的寿命。`,
    `<b>距离限制了帝国。</b>如果权力不再随离首都的距离衰减，一个国家会吞掉几乎一切：最大的国家达到 ${f1(m.maxA("reach"))} 百万平方公里，世界相当于只剩 ${f0(m.effN("reach"))} 个同样大的国家（完整模型是 ${f0(m.effN("baseline"))} 个），大国在 ${f0(m.life("reach"))} 年内瓦解。`,
    `<b>地理确实有作用，而且是通过草原边疆起作用。</b>把农耕区的山地、草原、灌溉和周边环境随机打乱（人口和海岸不变）后，农业出现到第一个国家诞生提前了约 ${f0(m.lag("baseline") - m.lag("shuffle"))} 年，大国寿命从 ${f0(m.life("baseline"))} 年变成 ${f0(m.life("shuffle"))} 年，草原民族建立的大国从 ${p(m.nomad("baseline"))}% 降到 ${p(m.nomad("shuffle"))}%。草原和农田在哪里相接，决定了游牧民在哪里兴起、反叛、南下；打乱地理就打乱了这条边疆。这个模型的早期版本没有草原反叛和旱灾，当时得出的结论是"地理几乎无关紧要"：答案取决于是哪些机制把地方和权力连在一起。`,
    `<b>环境限定和灌溉的痕迹很浅。</b>关掉其中任一条规则，最大国家的面积只变化几个百分点，寿命变化约十年。最早的国家所在地被包围的程度反而低于一般农田（指数 ${fmt(m.circ1("baseline"), 2)} 对 ${fmt(m.circF("baseline"), 2)}），因为国家首先需要稠密的人口；而且没有一个建立在依赖灌溉的土地上。在这个世界，卡内罗和魏特夫的机制存在，但作用很小。`,
    `<b>山地庇护在这里是小效应。</b>第 7000 年，崎岖农田中有 ${p(m.rug("baseline"))}% 不属于任何国家，平坦农田为 ${p(m.flat("baseline"))}%；去掉地形的防御加成后，两者都降到 ${p(m.rug("terrain"))}%。国家整合领土之后，无论在哪里，无国家的人群都所剩无几。`,
    `<b>没有航海知识，就没有卡尔德费尔。</b>关掉航海知识后，16 次模拟没有一次抵达卡尔德费尔；保留它，每一次都能抵达。`];
};
CHRON_ZH = e => {
  const rn = (x, id) => x ? `<b class="linkish" data-p="${id || ""}">${esc(nm(x))}</b>` : "";
  switch (e.kind) {
    case "hearth": return `${esc(nm(e.cont))}在${esc(nm(e.near))}附近开始务农：这个世界的四个农业起源地之一。`;
    case "nav": return `人们学会沿海岸航行，约 300 公里以内的海峡从此可以跨越。`;
    case "drought": return `${esc(nm(e.cont))}${esc(nm(e.near))}一带遭遇大旱，降水最多减少 ${fmt(100 * e.depth)}%，持续 ${fmt(e.years)} 年。`;
    case "volcano": return `接连的大火山喷发遮天蔽日：全球降温约 ${fmt(-e.dT, 1)} °C，持续一代人。`;
    case "razed": return `<b>${esc(nm(e.town))}</b>，这座人口曾达 ${popStr(e.peak)}的城市，${e.by ? `被${rn(e.by)}` : ""}攻破并夷为平地。`;
    case "metropolis": return `<b>${esc(nm(e.town))}</b>成为当时世界最大的城市，人口 ${popStr(e.peak)}。`;
    case "pristine": return `${esc(nm(e.cont))}在${esc(nm(e.near))}附近${e.tribe ? `的${esc(nm(e.tribe))}诸部中` : ""}出现了一个最早的国家。` + (e.heir_name ? `它的谱系后来发展为${rn(e.heir_name, e.heir)}。` : "");
    case "nomads": return `${esc(nm(e.near))}附近草原上的马背民族结成部落联盟。` + (e.heir_name ? `其后继者包括${rn(e.heir_name, e.heir)}。` : "");
    case "colony": return e.where === "Kaldfell" ? `第一批船抵达<b>${esc(nm("Kaldfell"))}</b>，在${esc(nm(e.near))}附近登陆。${e.realm_name ? `他们为${rn(e.realm_name, e.realm)}出航。` : ""}`
      : `第一批移民抵达${e.where === "the outer islands" ? "外海诸岛" : esc(nm(e.where))}${e.realm_name ? `，他们为${rn(e.realm_name, e.realm)}出航` : ""}。`;
    case "peak": return `${rn(e.realm_name, e.realm)}达到鼎盛：${fmt(e.km2 / 1e6, 1)} 百万平方公里。`;
  }
  return "";
};
VOY_ZH = () => { const v = A.voyage, rat = v.by_home.Ratagalael || 0; return [
  `卡尔德费尔离两块农耕大陆都很远。从${esc(nm("Eastburgland"))}东岸出发，开阔的大海一连三千多公里。真正走通的路在世界的另一侧：从${esc(nm("Ratagalael"))}北岸出发，经过一串弧形小岛到达寒冷的${esc(nm("Gragard"))}，最长的一段约 ${fmt(v.hop_main)} 公里开阔海面；再向西越过地图左边缘外约 ${fmt(v.hop_last)} 公里的海。世界是圆的，地图左边缘和右边缘相连，卡尔德费尔就在右边。`,
  `近岸航海始于第 ${fy(A.nav_year)} 年，航程约 300 公里。在模型里，航海知识在有人定居的海岸上不断积累，沿着海岸线传播，并且在积累它的国家灭亡之后依然留存；航程按 300 公里 ×（1 + 知识）增长。积累的速度参照地球：最早的长距离远洋航行（拉皮塔人进入远大洋洲、北欧人抵达冰岛）都发生在人们开始农耕和近岸航行几千年之后。`,
  `${fmt(v.n)} 次登陆中有 ${fmt(rat)} 次来自${esc(nm("Ratagalael"))}的国家。移民从第 ${fy(v.first.islands)} 年起占据外海诸岛，第 8400 年之前的几个世纪推进到西北岛弧，第 ${fy(v.first.Gragard)} 年到达${esc(nm("Gragard"))}海岸，第 ${fy(v.first.Kaldfell)} 年登上卡尔德费尔，登陆点在地图最右边。同一个世界的 16 次模拟中，首次登陆落在第 ${fy(Math.min(...A.kaldfell_seeds))} 年到第 ${fy(Math.max(...A.kaldfell_seeds))} 年之间。航海知识的积累速度是模型设定的参数，不是用数据拟合的，所以这个年份应当看作一种合理的历史，而不是预测。`]; };
METHOD_ZH = () => [
  ["人口与农业", `<p>人口和农田来自这个世界的基准历史：农业从四个起源地以行波形式扩散，扩散速度用欧洲新石器时代校准；人口向承载力增长，承载力用地球约公元 1500 年的人口校准。第 8000 年之前，国家从不改变这些数字。</p>`],
  ["国家", `<p>在 78 公里的网格上，每 10 年：稠密的农田可能形成国家（被环境包围、依赖灌溉或有城市的地方更容易）；国家与邻国交战，力量随离首都的距离衰减；凝聚力在争夺激烈的边疆增长、在安全的腹地衰减；凝聚力低的大国会分裂；被敌国包围的飞地会并入周围的国家；游牧民族在富庶农田旁兴起并收取贡赋；航海知识在海岸积累，打开通往海岛和新大陆的航路。</p>`],
  ["校准", `<p>软目标，作为与地球的粗略类比：</p><ul><li>农业出现后 4000–6000 年出现第一个国家</li><li>历史后期（第 8000 年以后）最大国家 200–600 万平方公里；整段历史中最大的科尔德利大汗国约在第 5650 年达到 640 万平方公里</li><li>大国平均维持 200–350 年（Arbesman 2011：约 220 年；Ciliberti 2025：约 300 年）</li><li>8%–35% 的大国由草原民族建立</li></ul><p>核心参数来自对早期版本模型的 384 组随机搜索。之后加入的三条规则（游牧贡赋、跳岛、领土整合）只做了调整和检验，没有重新搜索。最终参数在一次典型模拟中满足大部分目标；这里展示的历史，是 16 次模拟中最接近中位数的一次。</p>`],
  ["局限", `<ul><li>页面上的面积是近似值（78 公里网格）。</li><li>没有语言、宗教、贸易和外交；战争是国家扩张的唯一途径。</li><li>小邦合并显示，没有逐个画出。</li><li>国家按地理归类，而规则本身也用到了地理；地理的作用要看上面的对照实验。</li></ul>`],
  ["参考文献", `<p>Carneiro 1970（环境限定论）；Wittfogel 1957（水利社会）；伊本·赫勒敦与 Turchin 2003（凝聚力 asabiya）；Barfield 1989（影子帝国）；Turchin, Currie, Turner & Gavrilets 2013, PNAS（战争与骑兵）；Scott 2009（佐米亚）；Boulding 1962（力量随距离衰减）；Arbesman 2011 与 Ciliberti 2025（帝国寿命）。</p>`]];
CREDITS_ZH = `在加拿大数字研究联盟的 Fir 集群上模拟。地图图标来自 game-icons.net，作者 Delapouite、Lorc、Caro Asercion，CC BY 3.0 授权。字体：IM Fell English（SIL 开源字体许可）、Source Serif 4、IBM Plex、思源宋体、站酷小薇体。所有地名均为虚构。`;
CLIM_ZH = m => {
  const e = q => q && q.enrich_mean !== null ? fmt(q.enrich_mean, 2) : "–", ci = q => q && q.enrich_ci95 ? `${fmt(q.enrich_ci95[0], 2)}–${fmt(q.enrich_ci95[1], 2)}` : "";
  const sh = 100 * (1 - m.life("baseline") / m.life("const"));
  return [`<b>全球的波动很小，局地的打击不小。</b>全球平均气温变化 1 °C，这颗星球能养活的总人口只变化约 1%，和地球的情况相近。但一场大旱能让一个地区的人口在几代人之内减少多达四成，而且打击是不均匀的，一次只落在一片河谷或一片草原上。`,
    `<b>旱灾驱动游牧民。</b>草原变干时，牧民会劫掠、并起来反抗统治他们的农耕帝国：旱年里的草原反叛是随机情况下的 ${e(m.full.steppe_revolt)} 倍（95% 区间 ${ci(m.full.steppe_revolt)}），而在同样年代没有旱灾的安慰剂历史里是 ${e(m.pl.steppe_revolt)} 倍。这正是白营与龚启圣在两千年中国史料中发现的"推力"。`,
    `<b>饥荒缩短了帝国的寿命，但并不决定它们何时倒下。</b>有气候史时，大国平均维持 ${fmt(m.life("baseline"))} 年，没有时为 ${fmt(m.life("const"))} 年，缩短约 ${fmt(sh)}%。但大国崩溃并没有明显集中在饥荒年代（${e(m.full.breakup)} 倍，安慰剂为 ${e(m.pl.breakup)} 倍）：在这个模型里，让帝国倒下的是凝聚力和征服，艰难的年景只是加重负担。气候是诸多推手之一，这也是多数历史研究的结论。`,
    `<b>城市死于刀兵。</b>在人口曾超过一万五千的 ${fmt(m.nT)} 座城镇中，${fmt(m.nR)} 座至少一次被攻破并夷为平地；没有一座单纯因饥荒而被废弃，因为即使最严重的大旱也没有让城市的腹地人去楼空。饥荒年代的屠城反而略少（${e(m.full.city_razed)} 倍）：饥饿的军队出征更少。`];
};
METHOD_ZH = () => [["气候、人口与农业", `<p>以地球全新世为蓝本的气候史（早期温暖期、缓慢转冷、火山冷夏、区域大旱），让这个世界的气候在现状与冰期、温室两套模拟之间移动；承载力在 20 种气候状态下用同一套以地球校准的模型重算（约公元 1500 年时的 5 亿人）。农业从四个起源地以行波扩散，扩散速度按欧洲新石器时代校准；人口向当时土地能养活的数量增长，土地养活的人变少时就会饥荒或外逃。</p>`],
  ["部落、城镇与国家", `<p>两块旧大陆从一开始就有人居住：土地分属约四百个部落，农业到来之前是采集游群。在 78 公里的网格上每十年：稠密的农田可能形成国家，大城镇周围最容易；国家用随离首都距离衰减的力量互相征战；凝聚力在争夺激烈的边疆上升；凝聚力低的大国会分裂，土地养活的人比往常少时更容易分裂；游牧民在富庶农田旁兴起，也会在干旱推动下反抗农耕帝国；国家领土必须连成一片；航海知识在海岸积累。城镇在腹地稠密处建立，规模趋向腹地人口的一定比例（首都趋向全国人口的一定比例），被攻破时遭洗劫，有时被夷平。</p>`],
  ["校准", `<p>以地球为参照的软目标：</p><ul><li>农业出现后 4000–6000 年出现第一个国家</li><li>历史后期最大的国家 200–800 万平方公里</li><li>大国平均维持 200–350 年（Arbesman 2011；Ciliberti 2025）</li><li>草原民族建立的大国占 8–35%</li><li>相当于 15–30 个同样大的国家，最大的十国占国土的一半到四分之三</li><li>最大城市 30–120 万人，十万以上的城市 10–40 座，城镇人口占 5–15%，位序—规模斜率接近 1</li></ul><p>先随机试 384 组参数，再在最好的几组周围细搜 384 组，然后把最好的 12 组各跑 8 个随机种子。选定的参数在典型的一次模拟中几乎满足所有目标（大国寿命略长，约 380 年；草原民族建立的大国约占 40%）；这里展示的历史是 16 次模拟中最接近中位数的一次。</p>`],
  ["局限", `<ul><li>面积是近似值（78 公里网格）；气候模型的分辨率约 600 公里。</li><li>没有语言、宗教、贸易和外交；战争是国家扩张的唯一途径。</li><li>人口受气候影响，但不受国家影响：战争不杀死农民，也没有城市单纯因饥荒而被废弃。</li><li>部落只根据人口分布划分，间距约 400 公里，名字是虚构的。</li><li>少数帝国鼎盛期极长（最长超过两千年）：平均值经过校准，长尾没有。</li></ul>`],
  ["来源", `<p>Carneiro 1970；Wittfogel 1957；伊本·赫勒敦与 Turchin 2003；Barfield 1989；Turchin、Currie、Turner 与 Gavrilets 2013（PNAS）；Turchin 与 Nefedov 2009（《长期循环》）；章典等 2007（PNAS，气候与中国的战争）；白营与龚启圣 2011（Review of Economics and Statistics，降水与游牧入侵）；Pederson 等 2014（PNAS，湿润期与蒙古兴起）；Scott 2009；Boulding 1962；Arbesman 2011；Ciliberti 2025；Chandler 1987 与 Modelski 2003（历史城市规模）。</p>`]];
})();
