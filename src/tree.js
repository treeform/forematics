// The large limbs are drawn by hand. The twigs, leaves and proof constellations
// grow from this edition's catalogue. Only highlighted links denote citations.
(() => {
  "use strict";
  const {sections, labels, kinds, uses, axioms} = treeData;
  const aiIds = new Set(treeData.aiProofs);
  const $ = id => document.getElementById(id);
  const canvas = $("tree"), ctx = canvas.getContext("2d");
  const landing = !!$("browse");
  const aiToggle = $("ai-only");
  let aiOnly = false;
  const {sin, cos, PI, sqrt, min, max, abs, hypot} = Math;
  const tau = 2 * PI;
  const clamp = (x, a, b) => min(b, max(a, x));
  const count = n => n.toLocaleString("en-US");
  const names = {A:"Axiom", T:"Theorem", S:"Syntax", D:"Definition"};
  const landmarks = new Map(Object.entries({
    exmid:"Excluded middle", syl:"Syllogism", canth:"Cantor’s theorem",
    php:"Pigeonhole principle", zorn2:"Zorn’s lemma", "1p1e2":"1 + 1 = 2",
    sqrt2irr:"Irrationality of √2", "1arith":"Unique prime factorization",
    yoneda:"Yoneda lemma", lagsubg:"Lagrange’s theorem", cayleyhamilton:"Cayley–Hamilton",
    ipcau:"Cauchy–Schwarz", ivth:"Intermediate value theorem", eulerid:"Euler’s identity",
    pythag:"Pythagorean theorem", tgsas:"Side–angle–side", fusgr1th:"Handshaking lemma",
    minkowski:"Minkowski’s convex body theorem", morleyConnes:"Morley’s trisector theorem",
    descartesg:"Descartes’ rule of signs",
    "2bornot2b":"Hamlet’s excluded middle"
  }));
  const byFirst = new Map(), byId = [null], roots = [], stars = [];
  const sapling = sections.length<100;
  const bundled = sections[0].part === "CLASSICAL FIRST-ORDER LOGIC WITH EQUALITY";
  // Each bough has a name, part numbers, an ink palette, a label position,
  // and a series of elliptical clusters (centre and radii).
  const boughs = [
    ["Logic", [1], ["#1c5754","#328277","#588a6a","#7c9b67"], [273,606], [
      [321,515,76,52],[425,527,65,41],[450,472,62,43],[533,500,48,47]]],
    ["Set theory", [2,3,4], ["#184c57","#276969","#438884","#779d88"], [129,422], [
      [236,414,57,51],[276,354,73,57],[344,406,65,51],[394,350,59,44],[198,362,43,34]]],
    ["Real & complex numbers", [5], ["#204d3c","#386b4c","#779050","#98a668"], null, [
      [378,280,73,49],[461,244,58,43],[467,298,70,41],[320,305,44,32]]],
    ["Number theory", [6], ["#506d32","#849336","#af9b38","#637f42"], [488,64], [
      [529,166,68,49],[600,137,46,39],[575,209,54,39]]],
    ["Algebra", [10], ["#276044","#366c49","#649247","#95a756"], [737,38], [
      [696,123,66,53],[771,118,60,47],[758,186,65,46],[662,197,52,37]]],
    ["Linear algebra", [11], ["#476134","#76853d","#9fa348","#ae8b32"], [976,65], [
      [883,155,64,46],[948,177,55,44],[867,218,57,36]]],
    ["Geometry", [16], ["#936226","#b17620","#cd9732","#d5a640"], [1138,149], [
      [1024,218,63,44],[1071,266,61,42],[991,283,55,39]]],
    ["Topology", [12], ["#963e23","#b9562a","#c97f33","#d69c4c"], [1285,288], [
      [1171,294,64,52],[1214,362,59,52],[1121,360,57,50],[1057,346,37,30]]],
    ["Analysis", [13,14], ["#83432a","#a34b24","#c27136","#cca04c"], [1294,474], [
      [1200,466,62,46],[1106,444,67,55],[1032,422,44,39]]],
    ["Graph theory", [17], ["#685628","#95752f","#b08839","#b59d4b"], [1122,617], [
      [1096,536,74,45],[1008,541,64,39],[950,492,57,44]]],
    ["Structures & categories", [7,8,9], ["#2b5440","#568060","#719458","#9dae71"], null, [
      [527,393,55,65],[595,430,41,57],[615,335,45,51]]],
    ["Hilbert spaces", [19,20], ["#4d6139","#68773e","#8b893f","#989456"], null, [
      [917,327,63,69],[999,361,45,52],[857,374,51,61]]],
    ["Surreal numbers", [15], ["#30614c","#608268","#91a16b","#a8973e"], null, [
      [850,480,43,47],[883,430,43,38]]],
    ["Mathboxes & miscellanea", [18,21], ["#2a523e","#557c4e","#729351","#abb36a"], null, [
      [701,292,56,76],[783,276,65,62],[814,347,47,59],[579,279,60,54],
      [694,391,42,62],[784,422,44,47],[927,253,54,41],[476,389,43,51]]]
  ].map(([name, parts, palette, tag, clusters]) =>
    ({name, parts, palette, tag, clusters, items:[], aiCount:0}));

  for (const [i, s] of sections.entries()) {
    s.last = (sections[i + 1]?.first || labels.length + 1) - 1;
    s.size = s.last + 1 - s.first;
    s.proofs = 0;
    s.aiCount = 0;
    s.group = bundled && boughs.find(b => b.parts.includes(parseInt(s.number, 10)));
    if (!s.group) s.group = boughs[Math.floor(i / sections.length * boughs.length)];
    s.group.items.push(s);
    s.stars = [];
    byFirst.set(s.first, s);
    for (let id = s.first; id <= s.last; id++) {
      byId.push(s);
      if (kinds[id-1] === "T") {
        s.proofs++;
        if (aiIds.has(id)) s.aiCount++;
        if (bundled && landmarks.has(labels[id-1])) {
          const star = {id, name:landmarks.get(labels[id-1]), section:s};
          stars.push(star);
          s.stars.push(star);
        }
      }
      if (kinds[id-1] === "A") roots.push({id, section:s});
    }
    s.group.aiCount += s.aiCount;
  }
  const nProofs = sections.reduce((n,s) => n + s.proofs, 0);
  const aiSections = sections.filter(s=>s.aiCount).sort((a,b)=>b.aiCount-a.aiCount);
  const aiCount = n => count(n) + (n===1 ? " AI proof" : " AI proofs");
  const matchesAI = node => node.id ? aiIds.has(node.id) : node.aiCount>0;
  const faded = .17;
  function updateCounts() {
    const total=aiOnly ? aiSections.length : sections.length;
    const proofs=aiOnly ? aiCount(aiIds.size) : count(nProofs)+(nProofs===1 ? " theorem" : " theorems");
    $("counts").textContent=proofs+" · "+count(total)+(total===1 ? " section" : " sections");
  }
  $("ai-filter").hidden=$("ai-help").hidden=!aiIds.size;
  updateCounts();

  // Seeded variation keeps locations stable across redraws and repeated visits.
  let seed = 714839;
  function random() {
    seed = Math.imul(1664525, seed) + 1013904223 >>> 0;
    return seed / 4294967296;
  }
  const between = (a,b) => a + random() * (b-a);
  const dist = (a,b) => hypot(a.x-b.x, a.y-b.y);
  const point = (x,y) => ({x,y});
  const shift = (p,t,r) => point(p.x+r*cos(t), p.y+r*sin(t));
  const angle = (a,b) => Math.atan2(b.y-a.y,b.x-a.x);
  const mix = (a,b,t) => point(a.x+(b.x-a.x)*t,a.y+(b.y-a.y)*t);
  const placed = [];
  function scatter(group) {
    const areas = group.clusters.map(c => c[2]*c[3]);
    const area = areas.reduce((a,b) => a+b);
    let i = 0, acc = 0;
    for (const [j,c] of group.clusters.entries()) {
      c.items = [];
      const [x,y,w,h] = c;
      acc += areas[j];
      // Best-candidate sampling gives each section some breathing room.
      while (i < Math.round(acc / area * group.items.length)) {
        const s = group.items[i++];
        let best = -1;
        for (let n=0; n<32; n++) {
          const t = random()*tau, r = sqrt(random());
          const px = x + cos(t)*r*w, py = y + sin(t)*r*h;
          let near = 1e6;
          for (const a of placed) near = min(near, (a.x-px)**2+(a.y-py)**2);
          if (near > best) {
            best = near;
            s.x = px; s.y = py;
          }
        }
        s.ink = group.palette[Math.floor(random()*4)];
        c.items.push(s);
        placed.push(s);
      }
    }
    if (group.items.length) {
      const xs = group.items.map(s=>s.x), ys = group.items.map(s=>s.y);
      group.x = (min(...xs)+max(...xs))/2;
      group.y = (min(...ys)+max(...ys))/2;
      group.span = max(135, max(...xs)-min(...xs), max(...ys)-min(...ys));
    }
  }
  // A small database or a truncated preview gets a single crown.
  if (sapling) {
    scatter({items:sections,clusters:[[720,321,388,221]],palette:boughs[0].palette});
  } else {
    for (const g of boughs) scatter(g);
  }
  for (const s of sections) {
    let gap = sapling ? 150 : 50;
    for (const a of sections) if (a !== s) gap = min(gap, dist(s,a));
    s.radius = gap*.47;
    for (const [i,star] of s.stars.entries()) {
      star.x = s.x+(i-(s.stars.length-1)/2)*19;
      star.y = s.y-5;
    }
  }

  // Group ink paths by height for the growth animation and by colour to
  // keep the static illustration inexpensive to paint.
  // A layer's grain follows its parent wood. Foliage follows its twigs.
  const layers = new Map(), growthStages = new Map();
  function stage(layer, anchor, start, duration) {
    growthStages.set(layer,{anchor,start,duration});
  }
  function ink(layer, color, width=0) {
    if (!layers.has(layer)) layers.set(layer, new Map());
    const batch = layers.get(layer), key = color + "/" + width;
    if (!batch.has(key)) batch.set(key,{color,width,path:new Path2D()});
    return batch.get(key).path;
  }
  function line(path,points) {
    path.moveTo(points[0].x,points[0].y);
    for (let i=1; i<points.length; i++) path.lineTo(points[i].x,points[i].y);
  }
  function curve(a,b,c,d,t) {
    const m = mix(b,c,t);
    return mix(mix(mix(a,b,t),m,t),mix(m,mix(c,d,t),t),t);
  }
  // A tapered ribbon with fine, slightly wandering cuts along the grain.
  function limb(layer,a,b,c,d,w,end,base="#513b27") {
    const N = w > 4 ? 42 : 18;
    const pts = [], edges = [[],[]], phase = between(0,tau);
    for (let i=0; i<=N; i++) {
      const t = i/N;
      const p = curve(a,b,c,d,t);
      const dir = angle(curve(a,b,c,d,t-.002),curve(a,b,c,d,t+.002)) + PI/2;
      const swell = sin(t*13+phase)*.05 + sin(t*21)*.02;
      const r = (.5+swell)*(w*(1-t) + end*t);
      const mid = shift(p,dir, sin(t*PI)*sin(t*13+phase)*min(2,w*.15));
      pts.push({mid,dir,r});
      edges[0].push(shift(mid,dir,r));
      edges[1].push(shift(mid,dir,-r));
    }
    const path = ink(layer,base);
    line(path,edges[0].concat(edges[1].reverse()));
    path.closePath();
    if (w < 3) return;
    const strokes = Math.ceil(w*.85);
    for (let i=0; i<strokes; i++) {
      let k = (i+random())/strokes*1.92-.96;
      const grain = ink(layer+300,random()<.34?"#271d1680":"#f3d49974",random()<.45 ? .4 : .85);
      const start = Math.floor(between(0, N*.18)), stop = Math.ceil(between(N*.73,N));
      line(grain,pts.slice(start,stop+1).map(({mid,dir,r},j) =>
        shift(mid,dir,r*(k+sin(j*.27+i)*.035+between(-.012,.012)))));
    }
  }

  // Cubic paths for trunk and major forks. The last two widths are the
  // diameters at the fork and tip. The numbered forks support the boughs.
  const trunk = [
    [718,680, 676,592, 771,532, 715,417, 66,26],
    [733,539, 689,445, 709,367, 744,287, 35,12],
    [708,614, 644,501, 474,598, 332,510, 38,4],
    [713,566, 636,465, 521,471, 455,391, 32,10],
    [722,589, 792,491, 912,601, 1089,511, 37,4],
    [726,543, 832,443, 903,509, 1010,373, 29,8],
    [731,495, 698,391, 604,400, 554,310, 24,9],
    [719,437, 722,398, 832,343, 869,254, 23,9]
  ];
  const forks = [
    [562,551, 507,552, 479,505, 443,492, 12,4],
    [512,434, 424,375, 359,459, 246,394, 18,4],
    [477,411, 421,364, 447,295, 380,274, 15,5],
    [617,369, 530,317, 612,233, 539,172, 17,5],
    [714,385, 755,311, 696,214, 737,116, 17,4],
    [798,351, 888,280, 795,242, 907,154, 16,4],
    [853,282, 920,186, 997,279, 1065,230, 12,4],
    [960,424, 1062,331, 1089,402, 1188,325, 16,5],
    [897,541, 979,510, 1056,407, 1199,458, 15,4],
    [891,545, 991,528, 1034,563, 1102,528, 12,4],
    [666,507, 596,470, 589,373, 529,367, 16,4],
    [788,496, 887,452, 852,328, 945,299, 16,4],
    [767,568, 845,535, 813,484, 872,435, 12,4],
    [722,466, 762,393, 773,337, 716,271, 16,5]
  ];
  function branch(row,index) {
    const [x,y,bx,by,cx,cy,dx,dy,w,e] = row;
    const a=point(x,y), b=point(bx,by), c=point(cx,cy), d=point(dx,dy);
    limb(index,a,b,c,d,w,e);
    stage(index,a,index===20 ? .18 : index<30 ? .33 : .47,.16);
    return t => curve(a,b,c,d,t);
  }
  // Join every fork to the heartwood even where the parent curves.
  const stems = [];
  function join(row) {
    const p = point(row[0],row[1]);
    let near = p, best = 50;
    for (const stem of stems) {
      for (let step=0; step<=80; step++) {
        const q = stem(step/80);
        if (dist(p,q)<best) { near=q; best=dist(p,q); }
      }
    }
    row[0]=near.x; row[1]=near.y;
  }
  if (sapling) {
    trunk.splice(1);
    trunk[0][7]=519;
    forks.length=0;
  }
  for (const row of trunk) {
    join(row);
    stems.push(branch(row,20+stems.length));
  }
  forks.forEach(join);
  const paths = forks.map((row,i)=>branch(row, 30+i));
  // A flared foot and the roots are drawn underneath the trunk.
  function drawRoots() {
    const primary = ["ax-ext","ax-1","ax-2","ax-mp","ax-3","ax-gen","ax-inf","ax-ac"];
    const tips = [[347,752],[450,793],[555,824],[665,850],
                  [776,850],[890,824],[994,793],[1098,752]];
    const featured = primary.map(label=>roots.find(r=>labels[r.id-1]===label));
    const others = roots.filter(r=>!featured.includes(r));
    for (let i=0; i<tips.length; i++) {
      const side = i<4 ? -1 : 1;
      const a = point(707+(i-3.5)*3.2, between(626,659));
      const d = point(...tips[i]), k = abs(i-3.5)/3.5;
      const b = point(a.x+side*between(5,57),739-49*k);
      const c = point(d.x-side*between(20,114),d.y-between(40,91));
      const at = t=>curve(a,b,c,d,t);
      limb(10+i,a,b,c,d,18+6*k,1.6);
      stage(10+i,d,.04,.16);
      if (featured[i]) Object.assign(featured[i], d, {primary:true});
      const n = Math.ceil((others.length-i)/tips.length);
      for (let j=0; j<max(15,n); j++) {
        const t = .23+.73*(j+random()*.5)/max(15,n);
        const p = at(t), dir = angle(p,at(t+.03));
        const sign = j%2 ? 1 : -1;
        const q = shift(p,dir+sign*between(.1,.6),between(16,45));
        const end = shift(q,dir+sign*between(.6,1.45),between(20,65));
        end.y = min(end.y, 849-abs(end.x-720)*.18+sin(j)*14);
        for (const [tx,ty] of tips) {
          if (abs(end.x-tx)<30 && abs(end.y-ty-8)<22) end.y=ty-17;
        }
        const mid = shift(end,dir+sign*between(.1,1.2),-21);
        limb(8,p,q,mid,end,between(1.7,4.6),.45,"#64492e");
        if (j<n) Object.assign(others[j*tips.length+i],end);
        for (let m=0; m<4; m++) {
          const r = curve(p,q,mid,end,between(.18,.92));
          const f = shift(r,dir+between(-1.55,1.55),between(12,42));
          const twig = ink(7,"#755932",.63);
          twig.moveTo(r.x,r.y);
          twig.quadraticCurveTo((r.x+f.x)/2+between(-9,9), (f.y+r.y)/2,f.x,f.y);
        }
      }
    }
  }
  stage(7,null,.06,.15);
  stage(8,null,.07,.15);
  drawRoots();

  function leaf(p,dir,len,w,inkColor,layer) {
    const end = shift(p,dir,len), mid = shift(p,dir,len*.48);
    const left = shift(mid,dir+PI/2,w), right = shift(mid,dir-PI/2,w*.88);
    const path = ink(layer,inkColor);
    path.moveTo(p.x,p.y);
    path.quadraticCurveTo(left.x,left.y,end.x,end.y);
    path.quadraticCurveTo(right.x,right.y,p.x,p.y);
    if (len>7) line(ink(layer,"#fff6c58c",.44),[p,shift(p,dir,len*.76)]);
  }
  function foliage(s,dir,layer) {
    const len = sapling ? s.radius*.61 : clamp(s.radius*1.45,4,13);
    const palette = s.group.palette;
    const leaves = (sapling ? 19 : 4)+Math.min(6,Math.floor(Math.log2(s.size)));
    for (let i=0; i<leaves; i++) {
      const t = dir+between(-1.9,1.9), r = len*between(.54,1.35);
      const p = shift(s,t,between(0, r*.72));
      line(ink(layer,"#584823",.43),[s,p]);
      leaf(p,t+between(-.35,.35),r,r*between(.31,.61),
        palette[Math.floor(random()*4)]+(i%3?"df":"aa"),layer);
    }
    const bud = ink(layer,"#fbebbc");
    bud.moveTo(s.x+1.7,s.y);
    bud.arc(s.x,s.y,1.7,0,tau);
    const dot = ink(layer,s.ink);
    dot.moveTo(s.x+1,s.y);
    dot.arc(s.x,s.y,1,0,tau);
  }
  // Partition a cloud of section tips across the long axis, recursively
  // splitting branches towards the two new centres.
  function sprout(base,items,layer,w) {
    const n = items.length;
    const center = point(items.reduce((v,s)=>v+s.x,0)/n, items.reduce((v,s)=>v+s.y,0)/n);
    const dir = angle(base,center);
    const end = mix(base,center,n===1 ? 1 : .47);
    const control = shift(mix(base,end,.5),dir+PI/2,dist(base,end)*between(-.32,.32));
    limb(layer,base,control,control,end,w,n===1 ? .28 : w*.61,"#5c492c");
    if (n===1) {
      foliage(items[0],dir,layer+100);
      return;
    }
    const axis = dir+PI/2;
    items.sort((a,b)=>(a.x-b.x)*cos(axis)+(a.y-b.y)*sin(axis));
    const half = Math.floor(n/2);
    sprout(end,items.slice(0,half),layer,w*.71);
    sprout(end,items.slice(half),layer,w*.71);
  }
  let nextCluster=50;
  if (sapling) {
    const start=stems[0](1);
    stage(50,start,.34,.31);
    stage(150,start,.61,.31);
    sprout(start,sections.slice(),50,24);
  } else for (const [i,g] of boughs.entries()) {
    for (const cluster of g.clusters) {
      const [x,y,w,h] = cluster;
      if (!cluster.items.length) continue;
      const middle = point(x,y);
      const candidates = [.32,.5,.67,.82,1].map(paths[i]);
      const start = candidates.sort((a,b)=>dist(middle,a)-dist(middle,b))[0];
      const layer = nextCluster++;
      const delay = .58+(600-y)/3000;
      stage(layer,start,delay,.12);
      stage(layer+100,start,delay+.04,.15);
      const lower = shift(middle,angle(middle,point(720,613)),min(w,h)*.85);
      const mid = shift(mix(start,lower,.5),angle(start,lower)+PI/2,between(-16,16));
      limb(layer,start,mid,mid,lower,6,3.25);
      sprout(lower,cluster.items,layer,3.5);
    }
  }

  const origin = point(720,455);
  let stretch = 1, centerY;
  let focus = origin, zoom = 1, fit, width, height, dpr, scale;
  let hover, pinned, animation, growth, frame, dirty = true;
  const screen = p => point(width/2+(p.x-focus.x)*scale,centerY+(p.y-focus.y)*scale*stretch);
  const world = p => point(focus.x+(p.x-width/2)/scale,focus.y+(p.y-centerY)/(scale*stretch));
  const visible = (p,r=0) => p.x+r>=0 && p.x-r<=width && p.y+r>=0 && p.y-r<=height;
  const scene = document.createElement("canvas");
  const pen = scene.getContext("2d");
  // Paint grain after the overlapping strokes of wood, before foliage.
  const order = layer => layer>=300 ? 145 : layer;
  const art = [...layers].sort((a,b)=>order(a[0])-order(b[0]));
  function updateView() {
    // On narrow screens leave room for the title above the crown and
    // the legend below the roots. Zoomed diagrams use the whole canvas.
    const overview=clamp(2-zoom,0,1);
    let ratio=1+clamp(height/width-.85,0,.6);
    centerY=height/2;
    if (width<=680 && height>460) {
      centerY+=overview*57;
      ratio=min(ratio,(height-294)/(fit*910));
    }
    scale=zoom*fit;
    stretch=1+overview*(ratio-1);
  }
  function resize() {
    width = canvas.clientWidth;
    height = canvas.clientHeight;
    dpr = min(2,window.devicePixelRatio || 1);
    scene.width = canvas.width = Math.round(width*dpr);
    scene.height = canvas.height = Math.round(height*dpr);
    fit = min(width/1410,height/940);
    updateView();
    ctx.setTransform(dpr,0,0,dpr,0,0);
    invalidate();
  }
  function paintScene() {
    pen.resetTransform();
    pen.clearRect(0,0,scene.width,scene.height);
    if (zoom>2 && scale>=6.6) { dirty = false; return; }
    pen.setTransform(dpr*scale,0,0,dpr*scale*stretch,dpr*(width/2-focus.x*scale),dpr*(centerY-focus.y*scale*stretch));
    pen.lineCap = "round";
    if (scale<4 && stretch<1.2) {
      pen.strokeStyle="#92794d44";
      pen.lineWidth=.72;
      for (const r of [385,410,545]) {
        pen.beginPath();
        pen.setLineDash(r===410 ? [] : [1.3,5]);
        pen.arc(720,455,r,0,tau);
        pen.stroke();
      }
      pen.setLineDash([]);
      pen.beginPath();
      for (let i=0; i<180; i++) {
        const t = i*tau/180;
        pen.moveTo(720+410*cos(t),455+410*sin(t));
        const r = i%5 ? 413 : 418;
        pen.lineTo(720+r*cos(t),455+r*sin(t));
      }
      pen.stroke();
    }
    pen.globalAlpha = zoom<=1.3 ? 1 : clamp(1.25-scale*.19,0,1);
    for (const [layer,batch] of art) {
      if (growth) {
        const {anchor,start,duration}=growthStages.get(layer%300);
        const t=clamp((growth.progress-start)/duration,0,1);
        if (t===0) continue;
        pen.save();
        pen.globalAlpha=min(1,t*2);
        if (anchor) {
          const k=1-(1-t)**3;
          pen.translate(anchor.x*(1-k),anchor.y*(1-k));
          pen.scale(k,k);
        }
      }
      for (const {color,width:w,path} of batch.values()) {
        if (w) {
          pen.lineWidth=w;
          pen.strokeStyle=color;
          pen.stroke(path);
        } else {
          pen.fillStyle=color;
          pen.fill(path);
        }
      }
      if (growth) pen.restore();
    }
    pen.globalAlpha=1;
    dirty=false;
  }
  function disk(p,r,fill,stroke,w=1) {
    ctx.beginPath();
    ctx.arc(p.x,p.y,r,0,tau);
    if (fill) { ctx.fillStyle=fill; ctx.fill(); }
    if (stroke) { ctx.lineWidth=w; ctx.strokeStyle=stroke; ctx.stroke(); }
  }
  const paper = "#faf7ed";
  const petals = "#a6364b";
  function blossom(p,r) {
    // Use the same section centre as its leaves and expanded proof spiral.
    ctx.beginPath();
    for (let i=0; i<5; i++) {
      const q=shift(p,tau*i/5-PI/2,r*.53);
      ctx.moveTo(q.x+r*.46,q.y);
      ctx.arc(q.x,q.y,r*.46,0,tau);
    }
    ctx.strokeStyle=paper;
    ctx.lineWidth=2.4;
    ctx.stroke();
    ctx.fillStyle=petals;
    ctx.fill();
    disk(p,r*.28,"#ffdc7c");
  }
  function seedMark(p,r) {
    disk(p,r,paper,"#9b4025",1.2);
    disk(p,r*.65,"#b34a27");
  }
  function starMark(p,r) {
    disk(p,r*.86,paper,"#885319",1);
    ctx.beginPath();
    for (let i=0; i<8; i++) {
      const q = shift(p,i*PI/4,i%2 ? r*.41 : r);
      ctx.lineTo(q.x,q.y);
    }
    ctx.closePath();
    ctx.lineWidth=1;
    ctx.fillStyle="#e9a32c";
    ctx.fill();
    ctx.strokeStyle="#7f470d";
    ctx.stroke();
  }
  const serif = 'px Book, Georgia, serif';
  const hits = [];
  const boxes = [];
  function label(text,p,size,align="center",color="#313c2e",italic=false,avoid=false) {
    ctx.font = (italic?"italic ":"")+size+serif;
    ctx.textAlign = align;
    ctx.textBaseline="middle";
    const w = ctx.measureText(text).width;
    const x = p.x - (align==="left" ? 0 : align==="right" ? w : w/2);
    const box = [x-4,p.y-size*.6,x+w+4,p.y+size*.6];
    if (avoid && boxes.some(a=>a[0]<box[2] && a[1]<box[3] && box[0]<a[2] && box[1]<a[3])) return;
    boxes.push(box);
    ctx.strokeStyle=paper;
    ctx.lineWidth=4;
    ctx.strokeText(text,p.x,p.y);
    ctx.fillStyle=color;
    ctx.fillText(text,p.x,p.y);
    return box;
  }
  function drawOverview() {
    const alpha=ctx.globalAlpha;
    for (const s of aiOnly ? aiSections : sections) {
      if (!aiOnly && scale>=5 && showDetails()) break;
      const p=screen(s);
      if (!visible(p,40) || (showDetails() && s.radius*scale>=42)) continue;
      if (aiOnly) {
        const r=clamp((4+sqrt(s.aiCount)*.65)*sqrt(scale),3.3,20);
        blossom(p,r);
        hits.push({node:s,p,r:max(10,r+3)});
      } else hits.push({node:s,p,r:clamp(s.radius*scale*1.6,9,42)});
    }
    for (const star of stars) {
      if (showDetails() && star.section.radius*scale>=42) continue;
      const p=screen(star);
      if (!visible(p,60)) continue;
      ctx.globalAlpha=alpha*(aiOnly && !matchesAI(star) ? faded : 1);
      starMark(p,clamp(11*scale,4,14));
      const box=zoom>1.7 ? label(star.name,point(p.x,p.y+27),19,"center","#713b13",true,true):null;
      hits.push({node:star,p,r:14,box});
    }
    if (sapling) {
      for (const s of sections) {
        if (showDetails() && s.radius*scale>=42) continue;
        ctx.globalAlpha=alpha*(aiOnly && !s.aiCount ? faded : 1);
        const p=screen(s);
        const box=label(shorten(s.title,28),point(p.x,p.y+20),clamp(20*scale,13,22),
          "center",s.ink,false,true);
        if (box) hits.push({node:s,p,r:10,box});
      }
    } else if (zoom<1.65) for (const g of boughs) {
      if (!g.tag || !g.items.length) continue;
      ctx.globalAlpha=alpha*(aiOnly && !g.aiCount ? faded : 1);
      let [x,y]=g.tag;
      if (width<780 && zoom<=1.25) {
        if (![1,2,6,10,11,12,17].includes(g.parts[0])) continue;
        if (g.parts[0]===2) { x=173; y=509; }
        if (g.parts[0]===12) { x=1200; y=174; }
        if (g.parts[0]===6) { x=378; y=68; }
        if (g.parts[0]===11) { x=997; y=63; }
        if (g.parts[0]===10) { y=1; }
      }
      const tag=screen(point(x,y));
      const items=aiOnly && g.aiCount ? g.items.filter(s=>s.aiCount) : g.items;
      const anchor=items.reduce((a,b)=>dist(a,{x,y})<dist(b,{x,y})?a:b);
      const target=screen(anchor);
      const t=angle(tag,target);
      const align = width<780 || y<205 || y>575 ? "center" : x<720 ? "right" : "left";
      const size=clamp(22*scale,width<680?13:16,32);
      if (align==="right") tag.x+=7;
      const start=shift(tag,t,size*.74);
      ctx.beginPath();
      ctx.moveTo(start.x,start.y);
      ctx.lineTo(target.x,target.y);
      ctx.strokeStyle="#68593b";
      ctx.lineWidth=.8;
      ctx.stroke();
      disk(target,2.6,paper,"#68593b");
      const text=bundled?g.name:shorten(g.items[0].title,22);
      const box=label(text,tag,size,align);
      hits.push({node:g,p:tag,r:9,box});
    }
    ctx.globalAlpha=alpha;
  }
  function drawRootsOverlay() {
    for (const node of roots) {
      const p=screen(node);
      if (!visible(p,50)) continue;
      const size=node.primary?clamp(7.2*scale,4,12):clamp(3.2*scale,1.5,8);
      seedMark(p,size);
      let box;
      if (node.primary || scale>2) {
        box=label(labels[node.id-1],point(p.x,p.y+size+13),node.primary?clamp(19*scale,13,23):15,
          "center","#843c25",true,true);
      }
      hits.push({node,p,r:max(7,size+4),box});
    }
  }

  // A section opens into a sunflower spiral. Most cited statements take
  // the central places, and each proof still has a stable page number.
  function layout(s) {
    if (s.nodes) return;
    s.nodes = Array.from({length:s.size},(_,i)=>({id:s.first+i,section:s}));
    s.ranked = s.nodes.slice().sort((a,b)=>uses[b.id-1]-uses[a.id-1]);
    for (const [i,node] of s.ranked.entries()) {
      const r = s.radius*.91*sqrt(i/s.size);
      Object.assign(node,shift(s,i*PI*(3-sqrt(5)),r));
      node.name = s.stars.find(a=>a.id===node.id)?.name;
    }
  }
  function statement(id) {
    const s = byId[id];
    layout(s);
    return s.nodes[id-s.first];
  }
  function loadSection(s) {
    if (s.loading || s.rows || s.failed) return;
    s.loading=true;
    const script=document.createElement("script");
    script.src="tree-"+s.first+".js";
    script.onload=()=>script.remove();
    script.onerror=()=>{script.remove(); s.failed=true; refreshTip(s)};
    document.head.append(script);
  }
  window.treeSection = (first,rows) => {
    const s=byFirst.get(first);
    s.rows=rows;
    refreshTip(s);
    if (pinned?.section===s) showLocation(pinned);
    redraw();
  };
  function row(node) {
    return node.section?.rows?.[node.id-node.section.first];
  }
  const shorten = (str,n) => str.length>n ? str.slice(0,n-1).trimEnd()+"…" : str;
  function drawSections() {
    const titles=[];
    for (const s of sections) {
      const p=screen(s), r=s.radius*scale;
      if (!visible(p,r+20)) continue;
      if (r < 42) {
        if (aiOnly && s.aiCount) {
          if (r>13) titles.push(s);
          continue;
        }
        ctx.globalAlpha=aiOnly ? faded : 1;
        if (scale>=5) {
          disk(p,r*.6,s.ink+"38",s.ink,.8);
          disk(p,max(2,r*.16),s.ink);
          hits.push({node:s,p,r});
        }
        if (!aiOnly && scale>1.6 && r>10 && !s.stars.length) titles.push(s);
        continue;
      }
      layout(s);
      const active=!aiOnly || s.aiCount>0;
      ctx.globalAlpha=active ? 1 : faded;
      disk(p,r,paper,s.ink,1.2);
      disk(p,r*.958,null,s.ink+"60",.7);
      const step = r/sqrt(s.size);
      const detailed = r>=83 && step>5;
      if (!detailed) hits.push({node:s,p,r});
      if (active && detailed && !animation) loadSection(s);
      if (s.rows && detailed) {
        if (aiOnly) ctx.globalAlpha=faded;
        // One local source per proof prevents dense diagrams becoming opaque.
        // Inspecting a node brings all its direct references to the foreground.
        ctx.beginPath();
        for (const node of s.nodes) {
          const ref=row(node)[1].find(id=>byId[id]===s);
          if (!ref) continue;
          const a=screen(statement(ref)), b=screen(node);
          ctx.moveTo(a.x,a.y); ctx.lineTo(b.x,b.y);
        }
        ctx.strokeStyle=s.ink+"48";
        ctx.lineWidth=.85;
        ctx.stroke();
      }
      for (const node of s.ranked) {
        const q=screen(node);
        if (!visible(q,12)) continue;
        const match=!aiOnly || matchesAI(node);
        ctx.globalAlpha=match ? 1 : faded;
        const size=clamp(step*.25,1,4.5)*(1+Math.log1p(uses[node.id-1])*.065);
        const kind=kinds[node.id-1];
        if (aiOnly && match) disk(q,max(2.3,size*1.25),petals,paper,.8);
        else if (kind==="A") seedMark(q,max(size,3));
        else if (node.name) starMark(q,clamp(step*.45,5,11));
        else disk(q,size,kind==="T"?s.ink:kind==="D"?"#b67b39":"#877961",paper,.7);
        if (detailed && match) {
          const box = step>17 ? label(labels[node.id-1],point(q.x,q.y+size+10),
            clamp(step*.55,12,17),"center","#243d31",false,true):null;
          hits.push({node,p:q,r:clamp(step*.65,6,16),box});
        }
      }
      if (!active) continue;
      ctx.globalAlpha=1;
      const title=point(p.x,p.y-r-14);
      if (visible(title,20)) {
        const box=label(shorten(s.title,clamp(Math.floor(r/4),12,48)),title,
          r>100?20:16,"center","#273c30",false,true);
        if (box) hits.push({node:s,p:title,box,r:4});
      }
    }
    ctx.globalAlpha=1;
    titles.sort((a,b)=>aiOnly ? b.aiCount-a.aiCount : b.proofs-a.proofs);
    for (const s of titles) {
      const p=screen(s);
      if (!visible(p,-30)) continue;
      if (boxes.some(([x,y,right,bottom])=>p.x>x-96 && p.x<right+96 && p.y>y-71 && p.y<bottom+62)) continue;
      if (!aiOnly) disk(p,4,s.ink,paper,1.5);
      const box=label(shorten(s.title,26),point(p.x,p.y+(aiOnly?30:18)),17,"center","#243d31");
      hits.push({node:s,p,r:8,box});
    }
  }
  function getHit(p) {
    let best=Infinity, result, caption;
    for (const {node,p:q,r,box} of hits) {
      if (aiOnly && !matchesAI(node)) continue;
      if (box && p.x>=box[0] && p.x<=box[2] && p.y>=box[1] && p.y<=box[3]) caption=node;
      const d=dist(p,q);
      if (d>r) continue;
      const score=d-(node.id?5:0);
      if (score<best) {result=node;best=score}
    }
    return best<1 ? result : caption || result;
  }
  function highlight(node) {
    if (!node) return;
    const p=screen(node);
    if (!visible(p,30)) return;
    if (node.items) {
      for (const s of node.items) {
        if (!aiOnly || s.aiCount) disk(screen(s),3,paper,s.ink,1.2);
      }
      return;
    }
    const sources = node.id ? (row(node)?.[1]||[]).map(id=>{
      const s=byId[id];
      return showDetails() && s.radius*scale>=42 ? statement(id) : s;
    }) : node.sources.map(([id])=>byFirst.get(id));
    for (const a of new Set(sources)) {
      if (aiOnly && !matchesAI(a)) continue;
      const q=screen(a), d=dist(p,q);
      if (d<8 || !visible(q)) continue;
      const mid=shift(mix(p,q,.5),angle(p,q)+PI/2,min(d*.15,90));
      ctx.beginPath();
      ctx.moveTo(q.x,q.y);
      ctx.quadraticCurveTo(mid.x,mid.y,p.x,p.y);
      ctx.strokeStyle=paper;
      ctx.lineWidth=3;
      ctx.stroke();
      ctx.lineWidth=1.3;
      ctx.strokeStyle="#9e4b22";
      ctx.stroke();
      if (d>52) {
        // Arrow follows the tangent of the reference curve, source to proof.
        const a=mix(q,mid,.64), b=mix(mid,p,.64), tip=mix(a,b,.64);
        const t=angle(a,b);
        ctx.beginPath();
        line(ctx,[shift(tip,t-2.68,8),tip,shift(tip,t+2.68,8)]);
        ctx.fillStyle="#9e4b22";
        ctx.fill();
      }
      disk(q,4.5,paper,"#9e4b22",1.7);
    }
    if (node.first && showDetails() && node.radius*scale>42) return;
    disk(p,13,null,paper,4);
    disk(p,13,null,"#a04424",2);
  }
  function draw() {
    hits.length=boxes.length=0;
    if (dirty) paintScene();
    ctx.clearRect(0,0,width,height);
    ctx.globalAlpha=aiOnly ? .22 : 1;
    ctx.drawImage(scene,0,0,width,height);
    ctx.lineJoin="round";
    ctx.globalAlpha=growth ? clamp((growth.progress-.87)/.13,0,1) : 1;
    drawOverview();
    if (showDetails()) drawSections();
    ctx.globalAlpha=(aiOnly ? faded : 1)*(growth ? clamp(growth.progress/.05,0,1) : 1);
    drawRootsOverlay();
    ctx.globalAlpha=1;
    if (!growth) highlight(hover || pinned);
  }
  function showDetails() {
    return zoom>1.4 && scale>=1.5;
  }
  function redraw() {
    if (!frame) frame=requestAnimationFrame(()=>{frame=null;draw()});
  }
  function invalidate() {
    dirty=true;
    redraw();
  }

  function add(parent,tag,text) {
    const el=document.createElement(tag);
    el.textContent=text;
    parent.append(el);
    return el;
  }
  const tip=$("tip");
  let pointer;
  function refreshTip(s) {
    if (hover?.section===s) inspect(hover,pointer,true);
  }
  function inspect(node,p,refresh=false) {
    pointer=p;
    if (node!==hover || refresh) {
      hover=node;
      redraw();
      canvas.style.cursor=node?"pointer":"grab";
      tip.hidden=!node;
      if (!node) return;
      tip.replaceChildren();
      if (node.id) {
        const id=node.id, kind=kinds[id-1];
        const ax=axioms[id];
        if (!ax) loadSection(node.section);
        add(tip,"small",(aiIds.has(id)?"AI submitted":node.name?"Landmark proof":names[kind])+" · "+labels[id-1]);
        add(tip,"h2",node.name || (ax && ax[1] ? shorten(ax[1],92) : node.section.title));
        const math=ax?.[0] || row(node)?.[0];
        if (!math && node.section.failed) add(tip,"p","Open the statement to see its formula.");
        if (math) {
          // Only the generator's escaped inference markup goes through innerHTML.
          const formula=add(tip,"div","");
          formula.className="math";
          formula.innerHTML=math;
        }
        const refs=row(node)?.[1];
        if (refs?.length) add(tip,"small","Uses "+refs.slice(0,4).map(id=>labels[id-1]).join(", ")+
          (refs.length>4?" + "+(refs.length-4)+" more":""));
        add(tip,"small",count(uses[id-1])+(uses[id-1]===1?" direct use":" direct uses")+" · Open "+(kind==="T"?"proof":"statement")+" ↗");
      } else if (node.items) {
        add(tip,"h2",bundled?node.name:node.items[0].title);
        add(tip,"small",(aiOnly ? aiCount(node.aiCount) : node.items.length+" sections")+" · Zoom in");
      } else {
        add(tip,"small","Section "+node.number);
        add(tip,"h2",node.title);
        if (aiOnly) add(tip,"small",aiCount(node.aiCount)+" · Explore proofs");
        else {
          if (node.sources.length) add(tip,"p","Draws most from "+byFirst.get(node.sources[0][0]).title);
          add(tip,"small",count(node.proofs)+(node.proofs===1?" theorem":" theorems")+" · Explore "+count(node.size)+(node.size===1?" statement":" statements"));
        }
      }
    }
    if (!node) return;
    const w=tip.offsetWidth,h=tip.offsetHeight;
    tip.style.left=clamp(p.x+w+24>width?p.x-w-20:p.x+19,8,width-w-8)+"px";
    tip.style.top=clamp(p.y-h-16<8?p.y+18:p.y-h-16,8,height-h-8)+"px";
  }
  const page = node => node.id ? "th"+node.id+".html" : "section"+node.first+".html";
  function showLocation(node) {
    const s=node?.section || node;
    $("masthead").hidden=!!node || zoom>1.22;
    $("location").hidden=!$("masthead").hidden || !!growth;
    const host=$("masthead").hidden ? $("location") : $("actions");
    if ($("ai-filter").parentNode!==host) host.append($("ai-filter"));
    $("key").hidden=zoom>1.22;
    $("hint").hidden=zoom>1.22;
    $("open-page").hidden=$("where").hidden=!node;
    const links=$("related");
    links.replaceChildren();
    if (!node) return;
    const id=node.id;
    $("where").textContent=id?(aiIds.has(id)?"AI submitted":names[kinds[id-1]])+" · "+labels[id-1]:
      "Section "+s.number+" · "+(aiOnly?aiCount(s.aiCount):count(s.size)+" statements");
    $("open-page").textContent=(node.name || (id && axioms[id]?.[1]) || (id?labels[id-1]:s.title))+"\u00a0↗";
    $("open-page").href=page(node);
    let refs=id ? row(node)?.[1] : s.sources.map(([first])=>first);
    if (aiOnly) refs=refs?.filter(ref=>id ? aiIds.has(ref) : byFirst.get(ref).aiCount);
    if (refs?.length) {
      add(links,"span",id?"Uses":"Sources");
      for (const ref of refs.slice(0,5)) {
        const source=id ? statement(ref) : byFirst.get(ref);
        const button=add(links,"button",id?labels[ref-1]:source.number || shorten(source.title,16));
        button.title=byId[ref].title;
        button.onclick=()=>visit(source);
      }
    }
  }

  const reduced=matchMedia("(prefers-reduced-motion: reduce)");
  function move(center,z) {
    zoom=clamp(z,1,1600);
    updateView();
    focus=zoom===1?origin:point(clamp(center.x,110,1330),clamp(center.y,10,900));
    canvas.classList.toggle("magnified",zoom>1.22);
    $("zoom").textContent=Math.round(zoom*100)+"%";
    invalidate();
  }
  function stop() {
    cancelAnimationFrame(animation);
    animation=null;
    if (growth) {
      growth=null;
      $("grow").lastElementChild.textContent="Watch it grow";
      invalidate();
    }
  }
  function travel(center,z,node) {
    stop();
    inspect();
    closeSearch();
    query.value="";
    const start=focus, from=zoom, time=performance.now();
    pinned=node;
    showLocation(node);
    // Interpolate the inverse magnification to keep the destination on
    // screen as the camera approaches it.
    function tick(now) {
      const t=reduced.matches?1:clamp((now-time)/720,0,1);
      const u=t*t*(3-2*t);
      const next=from*(z/from)**u;
      const ratio=abs(z-from)<.01 ? u : (1/from-1/next)/(1/from-1/z);
      move(mix(start,center,ratio),next);
      if (t<1) animation=requestAnimationFrame(tick);
      else {
        animation=null;
        showLocation(node);
        if (node?.id) inspect(node,screen(node));
      }
    }
    animation=requestAnimationFrame(tick);
  }
  function visit(node) {
    if (node.items) {
      travel(node, clamp(min(width,height)*.83/(node.span*fit),2,7));
      return;
    }
    if (node.id && kinds[node.id-1]==="A") {
      const root=roots.find(r=>r.id===node.id);
      travel(root,5/fit,root);
      return;
    }
    const s=node.section || node;
    const r=max(120, min(width*.39,height*.35),sqrt(s.size)*8);
    loadSection(s);
    travel(node,r/(s.radius*fit),node);
  }
  function home() {travel(origin,1)}
  aiToggle.onchange=()=>{
    aiOnly=aiToggle.checked;
    inspect();
    closeSearch();
    updateCounts();
    if (aiOnly && pinned && !matchesAI(pinned)) {
      if (pinned.section?.aiCount) visit(pinned.section);
      else home();
    } else {
      showLocation(pinned);
      redraw();
    }
  };
  function manual() {
    stop();
    inspect();
    pinned=null;
    closeSearch();
  }
  function zoomAt(p,by) {
    manual();
    const a=world(p);
    move(focus,zoom*by);
    const b=world(p);
    move(point(focus.x+a.x-b.x,focus.y+a.y-b.y),zoom);
    showLocation();
  }
  function pan(dx,dy) {
    manual();
    if (zoom===1) move(focus,1.01);
    move(point(focus.x-dx/scale,focus.y-dy/(scale*stretch)),zoom);
    showLocation();
  }
  $("in").onclick=()=>zoomAt(point(width/2,height/2),1.6);
  $("out").onclick=()=>zoomAt(point(width/2,height/2),1/1.6);
  $("back").onclick=$("fit").onclick=$("zoom").onclick=home;
  $("help").onclick=()=>$("guide").showModal();
  $("grow").onclick=()=>{
    if (growth) {stop(); return}
    manual();
    move(origin,1);
    showLocation();
    $("grow").lastElementChild.textContent="Show full tree";
    growth={progress:0};
    const time=performance.now();
    function tick(now) {
      growth.progress=(now-time)/6000;
      invalidate();
      if (growth.progress>=1) stop();
      else animation=requestAnimationFrame(tick);
    }
    animation=requestAnimationFrame(tick);
  };
  if (landing) {
    $("hint").firstChild.textContent="Ctrl + scroll to zoom ";
    $("zoom-help").textContent="Pinch or hold Ctrl while scrolling to zoom. Scroll down for the Proof Explorer.";
    $("guide-contents").onclick=()=>$("guide").close();
    window.addEventListener("scroll",()=>{
      if (hover) inspect();
    },{passive:true});
  }
  // The homepage scrolls normally. The standalone viewer owns the wheel.
  canvas.addEventListener("wheel",e=>{
    if (landing && !e.ctrlKey && !e.metaKey) return;
    e.preventDefault();
    const speed=e.ctrlKey ? .012 : e.deltaMode ? .06 : .002;
    zoomAt(xy(e),Math.exp(clamp(-e.deltaY*speed,-.65,.65)));
  },{passive:false});
  const pointers=new Map();
  let anchor, dragged;
  function xy(e) {
    const bounds=canvas.getBoundingClientRect();
    return point(e.clientX-bounds.left,e.clientY-bounds.top);
  }
  canvas.onpointerdown=e=>{
    if (e.button!==0) return;
    canvas.setPointerCapture(e.pointerId);
    pointers.set(e.pointerId,xy(e));
    anchor=xy(e);
    dragged=pointers.size>1;
    closeSearch();
  };
  canvas.onpointermove=e=>{
    const p=xy(e), prev=pointers.get(e.pointerId);
    // Let the browser handle vertical swipes on the full tree.
    if (prev && landing && pointers.size===1 && e.pointerType==="touch" && zoom<=1.22) {
      if (dist(p,anchor)>6) dragged=true;
      return;
    }
    if (!prev) {
      if (!animation && results.hidden && e.pointerType!=="touch") inspect(getHit(p),p);
      return;
    }
    if (!dragged && dist(p,anchor)<4) return;
    dragged=true;
    if (pointers.size===2) {
      const other=[...pointers.values()].find(q=>q!==prev);
      zoomAt(mix(p,other,.5),dist(other,p)/max(1,dist(other,prev)));
    } else {
      pan(p.x-prev.x,p.y-prev.y);
      canvas.style.cursor="grabbing";
    }
    pointers.set(e.pointerId,p);
  };
  canvas.onpointerup=e=>{
    pointers.delete(e.pointerId);
    canvas.style.cursor="grab";
    if (dragged || animation || e.button!==0) return;
    const p=xy(e),node=getHit(p);
    if (!node) {inspect();return}
    if (node.id) {
      if (e.pointerType==="touch" && hover!==node) {
        inspect(node,p);
      } else location.href=page(node);
    } else visit(node);
  };
  canvas.onpointercancel=e=>pointers.delete(e.pointerId);
  canvas.onpointerleave=e=>{if (!pointers.size && e.pointerType!=="touch") inspect()};

  // Searching uses the compact catalogue and works on file:// without fetch.
  const finder=$("finder"), query=$("query"), results=$("results");
  let selected;
  function closeSearch() {
    finder.classList.remove("expanded");
    results.hidden=true;
    query.blur();
  }
  function search() {
    const q=query.value.trim().toLowerCase();
    const matches=[];
    if (q) {
      const words=q.split(/\s+/);
      for (const s of aiOnly ? aiSections : sections) {
        const name=(s.number+" "+s.title+" "+s.chapter).toLowerCase();
        if (words.every(w=>name.includes(w))) matches.push([s,s.number===q || s.title.toLowerCase()===q ? 0 : 3]);
      }
      for (let i=0;i<labels.length;i++) {
        if (aiOnly && !aiIds.has(i+1)) continue;
        const name=labels[i].toLowerCase();
        const title=landmarks.get(labels[i]) || axioms[i+1]?.[1] || "";
        const rank=name===q?0:name.startsWith(q)?1:words.every(w=>title.toLowerCase().includes(w))?2:
          name.includes(q)?4:-1;
        if (rank!==-1) matches.push([i+1,rank]);
      }
      matches.sort((a,b)=>a[1]-b[1]);
    } else if (aiOnly) {
      for (const s of aiSections) matches.push([s]);
    } else {
      for (const node of [...roots.filter(r=>r.primary).slice(2,4), ...stars]) matches.push([node.id]);
      if (!matches.length) matches.push([sections[0]]);
    }
    results.replaceChildren();
    results.hidden=false;
    if (!q) add(results,"p",aiOnly ? "Sections with the most AI proofs" : "Explore the tree");
    if (!matches.length) add(results,"p",aiOnly ? "No matching AI proof or section" : "No matching label or section");
    for (const [match] of matches.slice(0,40)) {
      const node=typeof match==="number" ? statement(match) : match;
      const id=node.id;
      const title=id ? node.name || shorten(axioms[id]?.[1] || labels[id-1],60) : node.title;
      const button=add(results,"button",title);
      add(button,"small",id ? (aiIds.has(id)?"AI submitted":names[kinds[id-1]])+" · "+labels[id-1]+" · "+node.section.number :
        "Section "+node.number+" · "+(aiOnly?aiCount(node.aiCount):count(node.size)+" statements"));
      button.onclick=()=>visit(node);
    }
    selected=results.querySelector("button");
    selected?.classList.add("active");
    results.scrollTop=0;
  }
  function openSearch() {
    inspect();
    finder.classList.add("expanded");
    query.focus();
    query.select();
    search();
  }
  finder.querySelector("label").onclick=()=>{if (results.hidden) openSearch()};
  query.onfocus=query.oninput=search;
  document.addEventListener("pointerdown",e=>{
    if (!finder.contains(e.target)) closeSearch();
  });
  document.addEventListener("keydown",e=>{
    if ($("guide").open || e.metaKey || e.ctrlKey || e.altKey) return;
    if (landing && (e.target.closest("main") ||
        (e.target!==query && (window.scrollY>8 || (e.key.startsWith("Arrow") && e.target!==canvas))))) return;
    if (e.key==="Escape") {
      if (!results.hidden) closeSearch();
      else home();
      return;
    }
    if (e.target===query) {
      if (e.key==="Enter") {e.preventDefault();selected?.click()}
      if (selected && ["ArrowDown","ArrowUp"].includes(e.key)) {
        e.preventDefault();
        selected.classList.remove("active");
        const entries=[...results.querySelectorAll("button")];
        selected=entries[clamp(entries.indexOf(selected)+(e.key==="ArrowDown"?1:-1),0,entries.length-1)];
        selected.classList.add("active");
        selected.scrollIntoView({block:"nearest"});
      }
      return;
    }
    switch (e.key) {
      case "/": openSearch();break;
      case "Home": home();break;
      case "=":case "+": $("in").click();break;
      case "-": $("out").click();break;
      case "ArrowLeft": pan(85,0);break;
      case "ArrowRight": pan(-85,0);break;
      case "ArrowUp": pan(0,85);break;
      case "ArrowDown": pan(0,-85);break;
      default:return;
    }
    e.preventDefault();
  });
  window.addEventListener("resize",resize);
  document.fonts.load("20px Book").then(redraw);
  resize();
})();
