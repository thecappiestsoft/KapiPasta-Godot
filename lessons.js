/* Lekcje, świat rezerwatu i testy behawioralne kursu „KapiPasta - Godot”.
   Test ocenia zachowanie kapibary w symulacji (cel, sygnał, trasa) albo wynik funkcji,
   a nie tekst kodu — każde działające rozwiązanie jest dobre. */
(function (root) {
  'use strict';
  const GD = root.GD || (typeof require !== 'undefined' ? require('./gdscript.js') : null);
  const { Vec2, Dict, Interp, parse, GDError, Signal, NOTFOUND, SELF } = GD;

  const W = 640, H = 400, R = 14, RAY = 50;
  const ACTIONS = ['move_left', 'move_right', 'move_up', 'move_down'];
  const inEll = (p, g) => ((p.x - g.x) / g.rx) ** 2 + ((p.y - g.y) / g.ry) ** 2 <= 1;
  const inRect = (p, z) => p.x >= z.x && p.x <= z.x + z.w && p.y >= z.y && p.y <= z.y + z.h;
  function segDist(a, b, c) {
    const abx = b.x - a.x, aby = b.y - a.y;
    const t = Math.max(0, Math.min(1, ((c.x - a.x) * abx + (c.y - a.y) * aby) / (abx * abx + aby * aby)));
    return Math.hypot(a.x + abx * t - c.x, a.y + aby * t - c.y);
  }
  const typeErr = (what, want, v, line) => new GDError(what + ' musi być typu ' + want + ', a otrzymał ' + GD.typeOf(v) + '.' + (want === 'String' && typeof v === 'number' ? ' Użyj str(), np. "Liście: " + str(eaten).' : ''), line);

  class Sim {
    constructor(lesson, code, opts = {}) {
      const lv = this.lv = lesson.level; this.L = lesson;
      this.t = 0; this.frame = 0; this.dt = 1 / 60;
      this.pos = new Vec2(lv.start[0], lv.start[1]); this.vel = new Vec2(0, 0);
      this.facing = 1; this.moving = false; this.logs = []; this.err = null; this.actions = opts.actions || {};
      this.goal = false; this.goalT = null; this.inGoal = false; this.visits = []; this.near = new Set(); this.inZone = false;
      this.zoneCalls = 0; this.out = false; this.hitWall = false; this.bubble = null;
      this.maxStep = 0; this.turns = 0; this.minX = this.pos.x; this.maxX = this.pos.x; this.patchT = 0;
      this.spawned = []; this.collected = []; this.timeouts = 0;
      const sim = this;
      this.zoneSig = new Signal('body_entered');
      this.nodes = {};
      if (lv.ray) {
        this.nodes.RayCast2D = {
          gdClass: 'RayCast2D', gdName: 'RayCast2D',
          gdGet(n) { if (n === 'target_position') return new Vec2(RAY, 0); if (n === 'enabled') return true; return undefined; },
          gdCall(n) { if (n === 'is_colliding') return sim.rayHit(); if (n === 'force_raycast_update') return null; return NOTFOUND; }
        };
      }
      if (lv.zone) {
        const z = lv.zone;
        const zone = {
          gdClass: 'Area2D', gdName: 'FeedingZone',
          gdGet(n) {
            if (n === 'body_entered') return sim.zoneSig;
            if (n === 'position' || n === 'global_position') return new Vec2(z.x + z.w / 2, z.y + z.h / 2);
            return undefined;
          },
          gdCall(n) { if (n === 'has_overlapping_bodies') return sim.inZone; return NOTFOUND; }
        };
        this.nodes.FeedingZone = zone; this.nodes['../FeedingZone'] = zone;
      }
      if (lv.timer) {
        const tm = this.timer = { wait: 1, running: false, acc: 0, one: false, sig: new Signal('timeout') };
        this.nodes.Timer = {
          gdClass: 'Timer', gdName: 'Timer',
          gdGet(n) {
            if (n === 'timeout') return tm.sig;
            if (n === 'wait_time') return tm.wait;
            if (n === 'one_shot') return tm.one;
            if (n === 'time_left') return tm.running ? tm.wait - tm.acc : 0;
            return undefined;
          },
          gdSet(n, v, l) {
            if (n === 'wait_time') { if (typeof v !== 'number' || v <= 0) throw new GDError('wait_time musi być liczbą większą od 0.', l); tm.wait = v; return true; }
            if (n === 'one_shot') { if (typeof v !== 'boolean') throw typeErr('one_shot', 'bool', v, l); tm.one = v; return true; }
            return false;
          },
          gdCall(n, a) {
            if (n === 'start') { if (typeof a[0] === 'number' && a[0] > 0) tm.wait = a[0]; tm.running = true; tm.acc = 0; return null; }
            if (n === 'stop') { tm.running = false; return null; }
            if (n === 'is_stopped') return !tm.running;
            return NOTFOUND;
          }
        };
      }
      if (lv.label) {
        const lb = this.label = { text: '' };
        const node = {
          gdClass: 'Label', gdName: 'Label',
          gdGet(n) { if (n === 'text') return lb.text; return undefined; },
          gdSet(n, v, l) { if (n === 'text') { if (typeof v !== 'string') throw typeErr('Label.text', 'String', v, l); lb.text = v; return true; } return false; },
          gdCall() { return NOTFOUND; }
        };
        this.nodes.Label = node; this.nodes['UI/Label'] = node; this.nodes['CanvasLayer/Label'] = node;
      }
      if (lv.sprite) {
        const sp = this.sprite = { flip_h: false, visible: true };
        this.nodes.Sprite2D = {
          gdClass: 'Sprite2D', gdName: 'Sprite2D',
          gdGet(n) { if (n in sp) return sp[n]; return undefined; },
          gdSet(n, v, l) { if (n in sp) { if (typeof v !== 'boolean') throw typeErr(n, 'bool', v, l); sp[n] = v; return true; } return false; },
          gdCall() { return NOTFOUND; }
        };
      }
      if (lv.global) {
        const gv = this.globals = Object.assign({}, lv.global);
        this.globalNode = {
          gdClass: 'Node', gdName: 'Global',
          gdGet(n) { if (n in gv) return gv[n]; throw new GDError('Global nie ma pola „' + n + '”. Dostępne: ' + Object.keys(gv).join(', ') + '.', 0); },
          gdSet(n, v, l) {
            if (!(n in gv)) throw new GDError('Global nie ma pola „' + n + '”. Dostępne: ' + Object.keys(gv).join(', ') + '.', l);
            const want = typeof lv.global[n];
            if (typeof v !== want) throw typeErr('Global.' + n, want === 'number' ? 'int' : 'String', v, l);
            gv[n] = v; return true;
          },
          gdCall() { return NOTFOUND; }
        };
      }
      this.leafNodes = (lv.leaves || []).map((p, i) => ({
        gdClass: 'Area2D', gdName: 'Leaf' + (i + 1), idx: i, alive: true, pos: new Vec2(p[0], p[1]),
        gdGet(n) { if (n === 'position' || n === 'global_position') return this.pos; if (n === 'name') return this.gdName; return undefined; },
        gdCall(n) { if (n === 'is_in_group') return true; return NOTFOUND; }
      }));
      try {
        this.prog = parse(code);
        this.it = new Interp(this.prog, this);
        this.it.init();
        if (this.prog.funcs._ready) this.it.invoke('_ready', []);
      } catch (e) { this.fail(e); }
    }
    fail(e) {
      if (this.err) return;
      this.err = e instanceof GDError ? { msg: e.message, line: e.gdLine } : { msg: 'Błąd wewnętrzny runtime: ' + e.message, line: 0 };
    }
    /* protokół hosta dla interpretera */
    getProp(n) {
      if (n === 'position' || n === 'global_position') return this.pos;
      if (n === 'velocity') return this.vel;
      if (n === 'name') return 'Kapibara';
      if (n === 'Global' && this.globalNode) return this.globalNode;
      return undefined;
    }
    setProp(n, v, line) {
      if (n === 'position' || n === 'global_position' || n === 'velocity') {
        if (!(v instanceof Vec2)) throw typeErr(n, 'Vector2', v, line);
        if (!Number.isFinite(v.x) || !Number.isFinite(v.y)) throw new GDError(n + ' ma nieskończoną lub nieokreśloną wartość (np. po dzieleniu przez zero).', line);
        if (n === 'velocity') this.vel = v; else this.pos = v;
        return true;
      }
      return false;
    }
    callMethod(n, a, line) {
      const sim = this;
      if (n === 'move_and_slide') { this.moveAndSlide(); return this.hitWall; }
      if (n === 'is_on_wall') return this.hitWall;
      if (n === 'get_node') { const node = this.getNode(String(a[0])); if (!node) throw new GDError('W scenie nie ma węzła „' + a[0] + '”.', line); return node; }
      if (n === 'preload' || n === 'load') {
        if (!this.lv.scene || a[0] !== this.lv.scene) throw new GDError('Nie ma pliku „' + a[0] + '”. W tym projekcie jest ' + (this.lv.scene || 'brak scen do wczytania') + '.', line);
        return {
          gdClass: 'PackedScene', gdName: String(a[0]),
          gdCall(m) {
            if (m !== 'instantiate') return NOTFOUND;
            return {
              gdClass: 'Area2D', gdName: 'Leaf', pos: new Vec2(0, 0), added: false, alive: true,
              gdGet(k) { if (k === 'position' || k === 'global_position') return this.pos; return undefined; },
              gdSet(k, v, l) { if (k === 'position' || k === 'global_position') { if (!(v instanceof Vec2)) throw typeErr('position', 'Vector2', v, l); this.pos = v; return true; } return false; },
              gdCall(k) { if (k === 'queue_free') { this.alive = false; return null; } return NOTFOUND; }
            };
          }
        };
      }
      if (n === 'add_child') {
        const c = a[0];
        if (!c || c.gdClass !== 'Area2D' || !('added' in c)) throw new GDError('add_child() oczekuje nowego węzła, np. z LEAF.instantiate().', line);
        if (c.added) throw new GDError('Ten węzeł już jest w scenie. Każdy liść potrzebuje własnego instantiate().', line);
        if (this.spawned.length >= 100) throw new GDError('Za dużo węzłów — limit to 100.', line);
        c.added = true; this.spawned.push(c); return null;
      }
      if (n === 'get_parent') {
        return { gdClass: 'Node2D', gdName: 'Rezerwat', gdCall(m, b, l) { if (m === 'add_child') return sim.callMethod('add_child', b, l); return NOTFOUND; } };
      }
      if (n === 'get_tree') {
        return {
          gdClass: 'SceneTree',
          gdCall(m, b) {
            const g = () => (String(b[0]) === 'food' ? sim.leafNodes.filter(x => x.alive) : []);
            if (m === 'get_nodes_in_group') return g();
            if (m === 'get_first_node_in_group') return g()[0] || null;
            return NOTFOUND;
          }
        };
      }
      return NOTFOUND;
    }
    getNode(p) { return this.nodes[p] || null; }
    isAction(n, line) {
      if (!ACTIONS.includes(n)) throw new GDError('Akcja „' + n + '” nie istnieje w Input Map. Dostępne: ' + ACTIONS.join(', ') + '.', line);
      return !!this.actions[n];
    }
    print(s) {
      if (this.logs.length < 400) this.logs.push({ t: this.t, s });
      this.bubble = { s, t: this.t };
    }
    blocked(q) {
      if (q.x < R || q.x > W - R || q.y < R || q.y > H - R) return true;
      return (this.lv.rocks || []).some(r => Math.hypot(q.x - r.x, q.y - r.y) < r.r + R);
    }
    moveAndSlide() {
      const d = this.vel.mul(this.dt), p = this.pos; this.hitWall = false;
      let a = new Vec2(p.x + d.x, p.y); if (d.x && this.blocked(a)) { a = p; this.hitWall = true; }
      let b = new Vec2(a.x, a.y + d.y); if (d.y && this.blocked(b)) { b = a; this.hitWall = true; }
      this.pos = b;
    }
    rayHit() {
      const end = new Vec2(this.pos.x + RAY, this.pos.y);
      return (this.lv.rocks || []).some(r => segDist(this.pos, end, r) < r.r + R + 1);
    }
    call(name, args) {
      if (!this.it || !this.it.has(name)) return;
      try { this.it.invoke(name, args); } catch (e) { this.fail(e); }
    }
    step(dt) {
      if (this.err) return;
      this.dt = dt; const prev = this.pos;
      try {
        if (this.prog.funcs._process) this.it.invoke('_process', [dt]);
        if (this.prog.funcs._physics_process) this.it.invoke('_physics_process', [dt]);
      } catch (e) { this.fail(e); return; }
      const dx = this.pos.x - prev.x, stepLen = prev.distance_to(this.pos);
      if (Math.abs(dx) > 0.05) { const f = Math.sign(dx); if (f !== this.facing) this.turns++; this.facing = f; }
      this.moving = stepLen > 0.05;
      this.maxStep = Math.max(this.maxStep, stepLen);
      this.minX = Math.min(this.minX, this.pos.x); this.maxX = Math.max(this.maxX, this.pos.x);
      this.t += dt; this.frame++;
      const lv = this.lv;
      if (lv.goal) {
        const inside = inEll(this.pos, lv.goal);
        if (inside && !this.goal) { this.goal = true; this.goalT = this.t; }
        if (inside && !this.inGoal) { this.inGoal = true; this.call('_on_pond_body_entered', [SELF]); }
        else if (!inside) this.inGoal = false;
      }
      if (lv.patch && inEll(this.pos, lv.patch)) { this.patchT += dt; this.patchOut = null; }
      else if (lv.patch && this.patchT > 0 && this.patchOut == null) this.patchOut = this.t;
      (lv.markers || []).forEach((m, i) => {
        const inside = Math.hypot(this.pos.x - m.x, this.pos.y - m.y) < (m.type === 'ants' ? 24 : 16);
        if (inside && !this.near.has(i)) { this.near.add(i); this.visits.push(i); }
        else if (!inside) this.near.delete(i);
      });
      for (const lf of this.leafNodes) {
        if (lf.alive && lf.pos.distance_to(this.pos) < 18) {
          lf.alive = false; this.collected.push(lf.idx);
          this.call('_on_leaf_collected', []);
        }
      }
      if (lv.zone) {
        const inside = inRect(this.pos, lv.zone);
        if (inside && !this.inZone) {
          this.inZone = true;
          if (this.zoneSig.conns.length) { this.zoneCalls++; try { this.it.emit(this.zoneSig, [SELF]); } catch (e) { this.fail(e); } }
        } else if (!inside) this.inZone = false;
      }
      const tm = this.timer;
      if (tm && tm.running) {
        tm.acc += dt;
        while (tm.running && tm.acc >= tm.wait - 1e-9) {
          tm.acc -= tm.wait; this.timeouts++;
          if (tm.one) tm.running = false;
          try { this.it.emit(tm.sig, []); } catch (e) { this.fail(e); break; }
        }
      }
      if (this.pos.x < 0 || this.pos.x > W || this.pos.y < 0 || this.pos.y > H) this.out = true;
    }
  }

  /* ---------- pomocnicze testy ---------- */
  function headless(lesson, code, o = {}) {
    const dt = o.dt || 1 / 60, s = new Sim(lesson, code, { actions: o.actions });
    const n = Math.ceil((o.maxT || lesson.maxT) / dt);
    for (let i = 0; i < n && !s.err; i++) { s.step(dt); if (o.until && o.until(s)) break; }
    return s;
  }
  const errItem = (s) => ({ ok: false, text: 'Kod zatrzymał się na błędzie w linii ' + s.err.line + ': ' + s.err.msg, line: s.err.line });
  const res = (items, bonus) => ({ ok: items.length > 0 && items.every(i => i.ok), items, bonus: bonus || [] });
  const fmt = (n) => (Math.round(n * 10) / 10).toString().replace('.', ',');
  function toGD(v) {
    if (Array.isArray(v)) return v.map(toGD);
    if (v && typeof v === 'object' && !(v instanceof Vec2)) { const d = new Dict(); Object.entries(v).forEach(([k, x]) => d.set(k, toGD(x))); return d; }
    return v;
  }
  function same(a, b) {
    if (typeof b === 'number') return typeof a === 'number' && Math.abs(a - b) < 1e-6;
    if (b instanceof Vec2) return a instanceof Vec2 && Math.abs(a.x - b.x) < 1e-3 && Math.abs(a.y - b.y) < 1e-3;
    if (Array.isArray(b)) return Array.isArray(a) && a.length === b.length && a.every((x, i) => same(x, b[i]));
    return a === b;
  }
  /* Wywołuje funkcję ucznia dla przypadków [argumenty, oczekiwany wynik]. */
  function fnCheck(lesson, code, specs) {
    const s = new Sim(lesson, code);
    if (s.err) return res([errItem(s)]);
    const items = [];
    for (const [fname, cases, show] of specs) {
      if (!s.it.has(fname)) { items.push({ ok: false, text: 'Nie ma funkcji ' + fname + '().' }); continue; }
      for (const [args, exp] of cases) {
        let got;
        try { got = s.it.invoke(fname, args.map(toGD)); } catch (e) { s.fail(e); return res([errItem(s)]); }
        const ok = same(got, exp), sh = show || ((v) => GD.repr(toGD(v), true));
        items.push({ ok, text: fname + '(' + args.map(a => GD.repr(toGD(a), true)).join(', ') + ') → ' + sh(got) + (ok ? '' : ', a powinno być ' + sh(exp)) });
      }
    }
    return res(items);
  }

  /* ---------- poziomy ---------- */
  const POND = { x: 548, y: 250, rx: 72, ry: 58, kind: 'pond' };
  const MEADOW = { start: [210, 250], goal: POND };

  const CATS = [
    { id: 'start', title: 'Start: Godot i sceny', badge: 'Pierwsze kroki', text: 'Sceny, węzły, skrypty i cykl życia węzła.' },
    { id: 'dane', title: 'GDScript: dane i operatory', badge: 'Strażnik zmiennych', text: 'Zmienne, typy, liczby i teksty.' },
    { id: 'logika', title: 'Warunki i pętle', badge: 'Logiczna kapibara', text: 'if, operatory logiczne, match, enum, for i while.' },
    { id: 'kolekcje', title: 'Funkcje i kolekcje', badge: 'Kolekcjoner', text: 'Własne funkcje, tablice i słowniki.' },
    { id: 'ruch', title: 'Ruch i wektory', badge: 'Odkrywca stawu', text: 'Vector2, velocity, delta, sterowanie i kolizje ze ścianą.' },
    { id: 'sygnaly', title: 'Kolizje, sygnały i czas', badge: 'Mistrz sygnałów', text: 'Area2D, własne sygnały i Timer.' },
    { id: 'sceny', title: 'Sceny i węzły', badge: 'Architekt rezerwatu', text: 'Węzły-dzieci, instancje scen i grupy.' },
    { id: 'ui', title: 'Interfejs i stan gry', badge: 'Strażnik rezerwatu', text: 'Label, autoload i maszyna stanów — projekt końcowy.' }
  ];

  const lessons = [
    /* ===== START ===== */
    {
      id: 'witaj', cat: 'start', title: 'Witaj w Godot', topics: 'Sceny, węzły, interfejs gry',
      goal: 'Uruchom scenę i przeczytaj, co mówi kapibara. Zajrzyj do zakładki „Scena”: skrypt jest przypięty do węzła Kapibara.',
      concepts: [
        ['Scena', 'Zapisany fragment gry: poziom, postać albo przycisk. Gra to drzewo scen.'],
        ['Węzeł (Node)', 'Klocek sceny o jednym zadaniu, np. CharacterBody2D porusza postacią, Sprite2D ją rysuje.'],
        ['Skrypt', 'Plik .gd przypięty do węzła. Opisuje, co węzeł robi.']
      ],
      example: 'func _ready() -> void:\n\tprint("Węzeł jest gotowy!")',
      editable: ['_ready'], maxT: 3, level: { start: [150, 250], goal: POND },
      starter: 'extends CharacterBody2D\n\n# Skrypt jest przypięty do węzła Kapibara.\n# _ready() działa raz, gdy węzeł trafi do sceny.\nfunc _ready() -> void:\n\tprint("Cześć! Jestem kapibara.")\n',
      hints: ['Kliknij „Uruchom”. Komunikat z print() pojawi się w konsoli i w dymku nad kapibarą.', 'Nie musisz nic zmieniać. Uruchom scenę, a potem kliknij „Sprawdź”.'],
      solution: 'extends CharacterBody2D\n\nfunc _ready() -> void:\n\tprint("Cześć! Jestem kapibara.")\n',
      check(code) {
        const s = headless(this, code, { maxT: 0.2 });
        if (s.err) return res([errItem(s)]);
        return res([
          { ok: true, text: 'Scena uruchomiła się bez błędów.' },
          { ok: s.logs.length > 0, text: s.logs.length ? 'Kapibara się przywitała: „' + s.logs[0].s + '”.' : 'Kapibara nic nie powiedziała — w _ready() potrzebne jest print().' }
        ]);
      }
    },
    {
      id: 'skrypt', cat: 'start', title: 'Pierwszy skrypt', topics: 'extends, _ready(), print()',
      goal: 'Zmień powitanie kapibary na własne i dodaj drugą linię print(), w której kapibara poda swoje imię.',
      concepts: [
        ['extends', 'Pierwsza linia mówi, jakim węzłem jest skrypt. Kapibara to CharacterBody2D.'],
        ['func _ready()', 'Funkcja wywoływana automatycznie raz, na starcie.'],
        ['print()', 'Wypisuje tekst w konsoli. Tekst piszemy w cudzysłowie.']
      ],
      example: 'print("Linia pierwsza")\nprint("Linia druga")',
      editable: ['_ready'], maxT: 3, level: { start: [150, 250], goal: POND },
      starter: 'extends CharacterBody2D\n\nfunc _ready() -> void:\n\tprint("Cześć! Jestem kapibara.")\n\t# Dodaj tu drugi print() z imieniem.\n',
      hints: ['Każda instrukcja w funkcji ma jedno wcięcie (Tab), tak jak pierwszy print().', 'Zmień tekst w cudzysłowie, a pod spodem dodaj: print("Mam na imię ...")'],
      solution: 'extends CharacterBody2D\n\nfunc _ready() -> void:\n\tprint("Dzień dobry, programisto!")\n\tprint("Mam na imię Kapi.")\n',
      check(code) {
        const s = headless(this, code, { maxT: 0.2 });
        if (s.err) return res([errItem(s)]);
        const first = s.logs[0] ? s.logs[0].s : '';
        return res([
          { ok: s.logs.length > 0 && first !== 'Cześć! Jestem kapibara.', text: s.logs.length === 0 ? 'Kapibara nic nie powiedziała.' : first === 'Cześć! Jestem kapibara.' ? 'Pierwsze powitanie jest jeszcze takie jak na starcie — zmień je.' : 'Nowe powitanie: „' + first + '”.' },
          { ok: s.logs.length >= 2, text: s.logs.length >= 2 ? 'Druga linia: „' + s.logs[1].s + '”.' : 'Brakuje drugiego print() z imieniem.' }
        ]);
      }
    },
    {
      id: 'cykl', cat: 'start', title: 'Cykl życia węzła', topics: '_ready(), _process(delta), klatki',
      goal: '_process() wykonuje się w każdej klatce, 60 razy na sekundę. Zwiększaj w nim ticks o 1, a gdy ticks osiągnie 60, wypisz jeden raz „Minęła sekunda”.',
      concepts: [
        ['_ready()', 'Raz, gdy węzeł pojawi się w scenie. Dobre miejsce na przygotowanie.'],
        ['_process(delta)', 'W każdej klatce obrazu. Tu dzieje się wszystko, co trwa.'],
        ['+=', 'Skrót: ticks += 1 znaczy ticks = ticks + 1.']
      ],
      example: 'func _process(delta: float) -> void:\n\tcounter += 1',
      editable: ['_process'], maxT: 3, level: { start: [210, 250], goal: POND },
      starter: 'extends CharacterBody2D\n\nvar ticks := 0\n\nfunc _ready() -> void:\n\tprint("Start! ticks = ", ticks)\n\n# Ta funkcja działa w każdej klatce.\nfunc _process(delta: float) -> void:\n\tpass\n',
      hints: ['Zamień pass na ticks += 1. Potem dopisz warunek if ticks == 60: z print() w środku.', 'func _process(delta):\n    zwiększ ticks o 1\n    jeśli ticks == 60:\n        wypisz "Minęła sekunda"'],
      solution: 'extends CharacterBody2D\n\nvar ticks := 0\n\nfunc _ready() -> void:\n\tprint("Start! ticks = ", ticks)\n\nfunc _process(delta: float) -> void:\n\tticks += 1\n\tif ticks == 60:\n\t\tprint("Minęła sekunda")\n',
      check(code) {
        const s = headless(this, code, { maxT: 1.5 });
        if (s.err) return res([errItem(s)]);
        const tk = s.it.member('ticks'), n = s.logs.filter(l => /sekund/i.test(l.s)).length;
        return res([
          { ok: typeof tk === 'number' && Math.abs(tk - 90) <= 1, text: 'Po 1,5 s (90 klatkach) ticks = ' + GD.repr(tk) + '.' },
          { ok: n === 1, text: n === 1 ? 'Komunikat o sekundzie pojawił się dokładnie raz.' : n === 0 ? 'Brakuje komunikatu „Minęła sekunda”.' : 'Komunikat pojawił się ' + n + ' razy — powinien raz.' }
        ]);
      }
    },
    /* ===== DANE ===== */
    {
      id: 'zmienne', cat: 'dane', title: 'Zmienne i typy', topics: 'var, const, @export, typowanie',
      goal: 'Kapibara stoi, bo jej prędkość wynosi 0. Ustaw speed tak, żeby spokojnie doszła do liści (nie szybciej niż 160).',
      concepts: [
        ['var', 'Zmienna: pudełko z nazwą, którego zawartość może się zmieniać.'],
        ['const', 'Stała: wartość, której program nie zmienia.'],
        ['Typ i @export', 'speed: float przyjmuje tylko liczby. @export pokazuje zmienną w Inspektorze Godota.']
      ],
      example: '@export var speed: float = 100.0\nconst NAME := "Kapi"',
      editable: ['speed'], maxT: 14, level: { start: [90, 230], goal: { x: 530, y: 230, rx: 46, ry: 40, kind: 'leaves' } },
      starter: 'extends CharacterBody2D\n\nconst NAME := "Kapi"\n# Prędkość w pikselach na sekundę. Zmień ją!\n@export var speed: float = 0.0\n\nfunc _ready() -> void:\n\tprint(NAME, " idzie z prędkością ", speed)\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      hints: ['Wartość zmiennej ustawiasz po znaku =. Kapibary chodzą spokojnie: wystarczy kilkadziesiąt pikseli na sekundę.', 'Zmień linię na: @export var speed: float = 100.0'],
      solution: 'extends CharacterBody2D\n\nconst NAME := "Kapi"\n@export var speed: float = 100.0\n\nfunc _ready() -> void:\n\tprint(NAME, " idzie z prędkością ", speed)\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      check(code) {
        const s = headless(this, code, { until: x => x.goal });
        if (s.err) return res([errItem(s)]);
        const sp = s.it.member('speed');
        return res([
          { ok: typeof sp === 'number' && sp > 0, text: typeof sp !== 'number' ? 'Brakuje zmiennej speed.' : sp > 0 ? 'speed = ' + fmt(sp) + ' — kapibara rusza.' : 'speed = ' + fmt(sp) + ' — kapibara stoi w miejscu.' },
          { ok: typeof sp === 'number' && sp <= 160, text: sp > 160 ? 'Za szybko! Kapibara to spokojne zwierzę: ustaw najwyżej 160.' : 'Tempo spaceru jest spokojne.' },
          { ok: s.goal, text: s.goal ? 'Kapibara dotarła do liści po ' + fmt(s.goalT) + ' s.' : 'Kapibara nie dotarła do liści w ' + this.maxT + ' s.' }
        ]);
      }
    },
    {
      id: 'operatory', cat: 'dane', title: 'Operatory arytmetyczne', topics: '+ − * /, reszta %, int()',
      goal: 'Kapibara dzieli liście po równo między przyjaciół. Uzupełnij funkcje: per_friend() zwraca, ile liści dostanie każdy, a leftover() — ile zostanie.',
      concepts: [
        ['/ i int()', 'Dzielenie. int() odcina część ułamkową: int(17 / 5) to 3.'],
        ['%', 'Reszta z dzielenia: 17 % 5 to 2.'],
        ['return', 'Funkcja oddaje wynik wyrażenia stojącego po return.']
      ],
      example: 'var cale := int(7 / 2)   # 3\nvar reszta := 7 % 2       # 1',
      editable: ['per_friend', 'leftover'], maxT: 2, level: MEADOW,
      starter: 'extends CharacterBody2D\n\n# Ile liści dostanie każdy przyjaciel?\nfunc per_friend(leaves: int, friends: int) -> int:\n\treturn 0\n\n# Ile liści zostanie po podziale?\nfunc leftover(leaves: int, friends: int) -> int:\n\treturn 0\n\nfunc _ready() -> void:\n\tprint("Każdy dostaje: ", per_friend(17, 5))\n\tprint("Zostaje: ", leftover(17, 5))\n',
      hints: ['Każdy dostaje część całkowitą z dzielenia, a zostaje reszta z dzielenia.', 'return int(leaves / friends)\nreturn leaves % friends'],
      solution: 'extends CharacterBody2D\n\nfunc per_friend(leaves: int, friends: int) -> int:\n\treturn int(leaves / friends)\n\nfunc leftover(leaves: int, friends: int) -> int:\n\treturn leaves % friends\n\nfunc _ready() -> void:\n\tprint("Każdy dostaje: ", per_friend(17, 5))\n\tprint("Zostaje: ", leftover(17, 5))\n',
      check(code) {
        return fnCheck(this, code, [
          ['per_friend', [[[17, 5], 3], [[10, 2], 5], [[3, 4], 0]]],
          ['leftover', [[[17, 5], 2], [[10, 2], 0], [[3, 4], 3]]]
        ]);
      }
    },
    {
      id: 'teksty', cat: 'dane', title: 'Teksty (String)', topics: 'łączenie, str(), formatowanie %, metody',
      goal: 'Uzupełnij score_text(), żeby zwracała napis w formacie „Kapi: 5 pkt”, oraz shout(), która zwraca tekst wielkimi literami z wykrzyknikiem.',
      concepts: [
        ['+ dla tekstów', '"Ka" + "pi" daje "Kapi". Liczbę zamień najpierw na tekst: str(5).'],
        ['Formatowanie %', '"%s: %d pkt" % [name, points] wstawia wartości w miejsca %s (tekst) i %d (liczba).'],
        ['Metody', 'Tekst ma własne funkcje, np. "abc".to_upper() daje "ABC".']
      ],
      example: 'var t := "Mam " + str(3) + " liście"\nvar u := "%s ma %d lat" % ["Kapi", 2]',
      editable: ['score_text', 'shout'], maxT: 2, level: MEADOW,
      starter: 'extends CharacterBody2D\n\n# Zwróć napis w formacie: "Kapi: 5 pkt"\nfunc score_text(name: String, points: int) -> String:\n\treturn ""\n\n# Zwróć tekst wielkimi literami z "!" na końcu.\nfunc shout(text: String) -> String:\n\treturn text\n\nfunc _ready() -> void:\n\tprint(score_text("Kapi", 5))\n\tprint(shout("mniam"))\n',
      hints: ['Połącz name, ": ", liczbę zamienioną przez str() i " pkt". Dla shout() użyj metody to_upper().', 'return name + ": " + str(points) + " pkt"\nreturn text.to_upper() + "!"'],
      solution: 'extends CharacterBody2D\n\nfunc score_text(name: String, points: int) -> String:\n\treturn "%s: %d pkt" % [name, points]\n\nfunc shout(text: String) -> String:\n\treturn text.to_upper() + "!"\n\nfunc _ready() -> void:\n\tprint(score_text("Kapi", 5))\n\tprint(shout("mniam"))\n',
      check(code) {
        return fnCheck(this, code, [
          ['score_text', [[['Kapi', 5], 'Kapi: 5 pkt'], [['Bara', 12], 'Bara: 12 pkt']]],
          ['shout', [[['mniam'], 'MNIAM!'], [['ziew'], 'ZIEW!']]]
        ]);
      }
    },
    /* ===== LOGIKA ===== */
    {
      id: 'if-else', cat: 'logika', title: 'if, elif, else', topics: 'porównania, gałęzie warunku',
      goal: 'Uzupełnij weather_mood(): poniżej 10°C zwróć "zimno", od 10 do 25°C — "przyjemnie", powyżej 25°C — "gorąco".',
      concepts: [
        ['Porównania', '<, >, <=, >=, == (równe), != (różne). Wynik to true albo false.'],
        ['if / elif / else', 'Sprawdzane po kolei. Wykona się tylko pierwsza gałąź, której warunek jest prawdziwy.'],
        ['Granice', 'Uważaj na 10 i 25: która gałąź je obejmuje?']
      ],
      example: 'if hunger > 50:\n\treturn "głodna"\nelif hunger > 20:\n\treturn "w sam raz"\nelse:\n\treturn "najedzona"',
      editable: ['weather_mood'], maxT: 2, level: MEADOW,
      starter: 'extends CharacterBody2D\n\n# poniżej 10: "zimno"\n# od 10 do 25: "przyjemnie"\n# powyżej 25: "gorąco"\nfunc weather_mood(temp: float) -> String:\n\treturn "przyjemnie"\n\nfunc _ready() -> void:\n\tprint("5 stopni: ", weather_mood(5))\n\tprint("18 stopni: ", weather_mood(18))\n\tprint("30 stopni: ", weather_mood(30))\n',
      hints: ['Najpierw sprawdź temp < 10, potem temp <= 25. Wszystko inne to gorąco.', 'if temp < 10:\n    return "zimno"\nelif temp <= 25:\n    return "przyjemnie"\nelse:\n    return "gorąco"'],
      solution: 'extends CharacterBody2D\n\nfunc weather_mood(temp: float) -> String:\n\tif temp < 10:\n\t\treturn "zimno"\n\telif temp <= 25:\n\t\treturn "przyjemnie"\n\telse:\n\t\treturn "gorąco"\n\nfunc _ready() -> void:\n\tprint("5 stopni: ", weather_mood(5))\n\tprint("18 stopni: ", weather_mood(18))\n\tprint("30 stopni: ", weather_mood(30))\n',
      check(code) {
        return fnCheck(this, code, [['weather_mood', [[[5], 'zimno'], [[9.9], 'zimno'], [[10], 'przyjemnie'], [[25], 'przyjemnie'], [[25.5], 'gorąco'], [[31], 'gorąco']]]]);
      }
    },
    {
      id: 'logika', cat: 'logika', title: 'Operatory logiczne', topics: 'and, or, not, bool',
      goal: 'Kapibara pływa, gdy jest co najmniej 18°C i nie pada. Odpoczywa, gdy ma mniej niż 20 energii albo jest noc. Uzupełnij obie funkcje.',
      concepts: [
        ['and', 'Prawda, gdy oba warunki są prawdziwe.'],
        ['or', 'Prawda, gdy choć jeden warunek jest prawdziwy.'],
        ['not', 'Odwraca wartość: not true to false.']
      ],
      example: 'return is_day and not is_hungry',
      editable: ['can_swim', 'should_rest'], maxT: 2, level: MEADOW,
      starter: 'extends CharacterBody2D\n\n# co najmniej 18 stopni i nie pada\nfunc can_swim(temp: float, raining: bool) -> bool:\n\treturn false\n\n# mniej niż 20 energii albo noc\nfunc should_rest(energy: int, night: bool) -> bool:\n\treturn false\n\nfunc _ready() -> void:\n\tprint("Pływamy? ", can_swim(22, false))\n\tprint("Odpoczynek? ", should_rest(50, true))\n',
      hints: ['Każda funkcja może zwrócić od razu wynik wyrażenia logicznego, bez if.', 'return temp >= 18 and not raining\nreturn energy < 20 or night'],
      solution: 'extends CharacterBody2D\n\nfunc can_swim(temp: float, raining: bool) -> bool:\n\treturn temp >= 18 and not raining\n\nfunc should_rest(energy: int, night: bool) -> bool:\n\treturn energy < 20 or night\n\nfunc _ready() -> void:\n\tprint("Pływamy? ", can_swim(22, false))\n\tprint("Odpoczynek? ", should_rest(50, true))\n',
      check(code) {
        return fnCheck(this, code, [
          ['can_swim', [[[20, false], true], [[20, true], false], [[15, false], false], [[18, false], true]]],
          ['should_rest', [[[10, false], true], [[50, true], true], [[50, false], false], [[20, false], false]]]
        ]);
      }
    },
    {
      id: 'warunki', cat: 'logika', title: 'Warunki w grze', topics: 'if / else, $RayCast2D',
      goal: 'Na drodze leżą kamienie. Gdy $RayCast2D widzi przeszkodę, kapibara ma iść w górę, a gdy droga jest wolna — w prawo.',
      concepts: [
        ['bool', 'is_colliding() zwraca true, gdy promień trafia w przeszkodę.'],
        ['if / else', 'Jeśli warunek jest prawdziwy, wykonaj pierwszy blok, w przeciwnym razie drugi.'],
        ['$RayCast2D', 'Węzeł-dziecko kapibary: niewidzialny promień 50 px w prawo.']
      ],
      example: 'if hungry:\n\tprint("Szukam trawy")\nelse:\n\tprint("Odpoczywam")',
      editable: ['_physics_process'], maxT: 20,
      level: { start: [80, 300], goal: { x: 572, y: 200, rx: 56, ry: 110, kind: 'pond' }, ray: true, rocks: [{ x: 250, y: 300, r: 36 }, { x: 420, y: 238, r: 32 }] },
      starter: 'extends CharacterBody2D\n\n@export var speed: float = 100.0\n\nfunc _physics_process(delta: float) -> void:\n\t# is_colliding() == true: kamień przed nosem\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      hints: ['Potrzebujesz dwóch prędkości: Vector2.UP * speed i Vector2.RIGHT * speed. Wybierz jedną zależnie od $RayCast2D.is_colliding().', 'if promień trafia:\n    velocity = w górę\nelse:\n    velocity = w prawo\nmove_and_slide()'],
      solution: 'extends CharacterBody2D\n\n@export var speed: float = 100.0\n\nfunc _physics_process(delta: float) -> void:\n\tif $RayCast2D.is_colliding():\n\t\tvelocity = Vector2.UP * speed\n\telse:\n\t\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      check(code) {
        const s = headless(this, code, { until: x => x.goal });
        if (s.err) return res([errItem(s)]);
        return res([
          { ok: s.goal, text: s.goal ? 'Kapibara ominęła kamienie i dotarła do stawu po ' + fmt(s.goalT) + ' s.' : 'Kapibara utknęła przy kamieniu w punkcie ' + s.pos + '.' },
          { ok: !s.out, text: s.out ? 'Kapibara wyszła poza rezerwat.' : 'Kapibara została w granicach rezerwatu.' }
        ], [{ ok: s.goal && s.goalT < 9, text: 'Dodatkowo: dojście w mniej niż 9 s.' }]);
      }
    },
    {
      id: 'match', cat: 'logika', title: 'Instrukcja match', topics: 'match, wzorce, _',
      goal: 'Dopisz gałęzie match: "trawa" daje 1 punkt, "melon" i "dynia" po 3, "pomarańcza" 5, a wszystko inne 0.',
      concepts: [
        ['match', 'Porównuje wartość z kolejnymi wzorcami i wykonuje pierwszy pasujący.'],
        ['Kilka wzorców', '"melon", "dynia": — jedna gałąź dla kilku wartości.'],
        ['_', 'Wzorzec „wszystko inne”. Umieszczaj go na końcu.']
      ],
      example: 'match day:\n\t"sobota", "niedziela":\n\t\tprint("Weekend")\n\t_:\n\t\tprint("Szkoła")',
      editable: ['food_points'], maxT: 2, level: MEADOW,
      starter: 'extends CharacterBody2D\n\n# "trawa" 1, "melon"/"dynia" 3, "pomarańcza" 5\nfunc food_points(food: String) -> int:\n\tmatch food:\n\t\t"trawa":\n\t\t\treturn 1\n\t\t_:\n\t\t\treturn 0\n\nfunc _ready() -> void:\n\tprint("melon: ", food_points("melon"))\n',
      hints: ['Każda gałąź to wzorzec, dwukropek i wcięty blok. Dopisz je przed gałęzią _.', '\t\t"melon", "dynia":\n\t\t\treturn 3\n\t\t"pomarańcza":\n\t\t\treturn 5'],
      solution: 'extends CharacterBody2D\n\nfunc food_points(food: String) -> int:\n\tmatch food:\n\t\t"trawa":\n\t\t\treturn 1\n\t\t"melon", "dynia":\n\t\t\treturn 3\n\t\t"pomarańcza":\n\t\t\treturn 5\n\t\t_:\n\t\t\treturn 0\n\nfunc _ready() -> void:\n\tprint("melon: ", food_points("melon"))\n',
      check(code) {
        return fnCheck(this, code, [['food_points', [[['trawa'], 1], [['melon'], 3], [['dynia'], 3], [['pomarańcza'], 5], [['kamień'], 0]]]]);
      }
    },
    {
      id: 'enum', cat: 'logika', title: 'Typ wyliczeniowy enum', topics: 'enum, nazwane stałe',
      goal: 'Uzupełnij mood_for(): przy energii poniżej 30 zwróć Mood.SLEEPY, przy jedzeniu poniżej 2 — Mood.HUNGRY, w pozostałych przypadkach — Mood.HAPPY.',
      concepts: [
        ['enum', 'Zestaw nazwanych stałych. Mood.SLEEPY to 0, Mood.HUNGRY to 1, Mood.HAPPY to 2.'],
        ['Czytelność', 'return Mood.HUNGRY mówi więcej niż return 1.'],
        ['Kolejność warunków', 'Senność sprawdzamy przed głodem.']
      ],
      example: 'enum Weather { SUN, RAIN }\nvar now := Weather.RAIN',
      editable: ['mood_for'], maxT: 2, level: MEADOW,
      starter: 'extends CharacterBody2D\n\nenum Mood { SLEEPY, HUNGRY, HAPPY }\n\n# energia < 30: SLEEPY, jedzenie < 2: HUNGRY\n# inaczej: HAPPY\nfunc mood_for(energy: int, food: int) -> Mood:\n\treturn Mood.HAPPY\n\nfunc _ready() -> void:\n\tvar m := mood_for(20, 5)\n\tprint("Nastrój: ", Mood.keys()[m])\n',
      hints: ['To dwa warunki if/elif i domyślny return na końcu.', 'if energy < 30:\n    return Mood.SLEEPY\nif food < 2:\n    return Mood.HUNGRY\nreturn Mood.HAPPY'],
      solution: 'extends CharacterBody2D\n\nenum Mood { SLEEPY, HUNGRY, HAPPY }\n\nfunc mood_for(energy: int, food: int) -> Mood:\n\tif energy < 30:\n\t\treturn Mood.SLEEPY\n\telif food < 2:\n\t\treturn Mood.HUNGRY\n\treturn Mood.HAPPY\n\nfunc _ready() -> void:\n\tvar m := mood_for(20, 5)\n\tprint("Nastrój: ", Mood.keys()[m])\n',
      check(code) {
        const names = ['Mood.SLEEPY', 'Mood.HUNGRY', 'Mood.HAPPY'];
        return fnCheck(this, code, [['mood_for', [[[20, 5], 0], [[20, 0], 0], [[50, 1], 1], [[50, 5], 2], [[30, 2], 2]], (v) => names[v] || GD.repr(v)]]);
      }
    },
    {
      id: 'for', cat: 'logika', title: 'Pętla for i range()', topics: 'for, range(), sumowanie',
      goal: 'Pierwszego dnia kapibara zjada 1 liść, drugiego 2, trzeciego 3 i tak dalej. Uzupełnij total_leaves(), która liczy, ile liści zje łącznie przez days dni.',
      concepts: [
        ['for', 'Powtarza blok dla każdego elementu.'],
        ['range()', 'range(5) to 0, 1, 2, 3, 4. range(1, 4) to 1, 2, 3 — bez końca przedziału.'],
        ['Akumulator', 'Zmienna, do której w pętli dodajemy kolejne wartości.']
      ],
      example: 'for i in range(1, 4):\n\tprint(i)   # 1, 2, 3',
      editable: ['total_leaves'], maxT: 2, level: MEADOW,
      starter: 'extends CharacterBody2D\n\n# dzień 1: 1 liść, dzień 2: 2 liście...\nfunc total_leaves(days: int) -> int:\n\tvar total := 0\n\treturn total\n\nfunc _ready() -> void:\n\tprint("Przez 3 dni: ", total_leaves(3))\n',
      hints: ['Przejdź pętlą przez dni od 1 do days włącznie i dodawaj numer dnia do total.', 'for day in range(1, days + 1):\n    total += day'],
      solution: 'extends CharacterBody2D\n\nfunc total_leaves(days: int) -> int:\n\tvar total := 0\n\tfor day in range(1, days + 1):\n\t\ttotal += day\n\treturn total\n\nfunc _ready() -> void:\n\tprint("Przez 3 dni: ", total_leaves(3))\n',
      check(code) {
        return fnCheck(this, code, [['total_leaves', [[[1], 1], [[3], 6], [[10], 55], [[0], 0]]]]);
      }
    },
    {
      id: 'while', cat: 'logika', title: 'Pętla while', topics: 'while, warunek końca',
      goal: 'Kapibara ma food liści i zjada eat_per_day dziennie. Uzupełnij days_of_food() pętlą while: zwróć, na ile pełnych dni starczy jedzenia.',
      concepts: [
        ['while', 'Powtarza blok, dopóki warunek jest prawdziwy.'],
        ['Warunek końca', 'W pętli coś musi się zmieniać, inaczej będzie trwać bez końca.'],
        ['Limit kroków', 'Kurs zatrzyma pętlę, która się nie kończy, i pokaże linię.']
      ],
      example: 'while energy > 0:\n\tenergy -= 10\n\tsteps += 1',
      editable: ['days_of_food'], maxT: 2, level: MEADOW,
      starter: 'extends CharacterBody2D\n\n# Na ile pełnych dni starczy jedzenia?\nfunc days_of_food(food: int, eat_per_day: int) -> int:\n\tvar days := 0\n\treturn days\n\nfunc _ready() -> void:\n\tprint("Dni: ", days_of_food(10, 3))\n',
      hints: ['Dopóki starcza jedzenia na cały dzień, odejmij dzienną porcję i dolicz dzień.', 'while food >= eat_per_day:\n    food -= eat_per_day\n    days += 1'],
      solution: 'extends CharacterBody2D\n\nfunc days_of_food(food: int, eat_per_day: int) -> int:\n\tvar days := 0\n\twhile food >= eat_per_day:\n\t\tfood -= eat_per_day\n\t\tdays += 1\n\treturn days\n\nfunc _ready() -> void:\n\tprint("Dni: ", days_of_food(10, 3))\n',
      check(code) {
        return fnCheck(this, code, [['days_of_food', [[[10, 3], 3], [[9, 3], 3], [[2, 3], 0], [[12, 4], 3]]]]);
      }
    },
    /* ===== KOLEKCJE ===== */
    {
      id: 'funkcje', cat: 'kolekcje', title: 'Własne funkcje', topics: 'func, parametry, return',
      goal: 'Uzupełnij funkcję direction_to_point(): ma zwrócić kierunek (wektor o długości 1) od kapibary do celu. Wtedy kapibara dojdzie do stawu.',
      concepts: [
        ['Parametr', 'Wartość przekazana do funkcji, tu: target, czyli punkt celu.'],
        ['return', 'Kończy funkcję i oddaje wynik temu, kto ją wywołał.'],
        ['normalized()', 'Skraca wektor do długości 1, zachowując jego kierunek.']
      ],
      example: 'func double(x: float) -> float:\n\treturn x * 2',
      editable: ['direction_to_point'], maxT: 12, level: { start: [100, 90], goal: POND },
      starter: 'extends CharacterBody2D\n\n@export var speed: float = 120.0\nconst POND := Vector2(548, 250)\n\n# Zwróć kierunek od position do target.\nfunc direction_to_point(target: Vector2) -> Vector2:\n\treturn Vector2.ZERO\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = direction_to_point(POND) * speed\n\tmove_and_slide()\n',
      hints: ['Wektor od A do B to B - A. Kapibara jest w position, cel w target.', 'return (cel - pozycja) skrócone do długości 1, czyli .normalized()'],
      solution: 'extends CharacterBody2D\n\n@export var speed: float = 120.0\nconst POND := Vector2(548, 250)\n\nfunc direction_to_point(target: Vector2) -> Vector2:\n\treturn (target - position).normalized()\n\nfunc _physics_process(delta: float) -> void:\n\tif position.distance_to(POND) < 4:\n\t\tvelocity = Vector2.ZERO\n\telse:\n\t\tvelocity = direction_to_point(POND) * speed\n\tmove_and_slide()\n',
      check(code) {
        const probe = new Sim(this, code);
        if (probe.err) return res([errItem(probe)]);
        if (!probe.it.has('direction_to_point')) return res([{ ok: false, text: 'Nie ma funkcji direction_to_point().' }]);
        const p = probe.pos; let unit = true, msg = '';
        try {
          for (const [dx, dy] of [[100, 0], [0, -50], [30, 40]]) {
            const v = probe.it.invoke('direction_to_point', [new Vec2(p.x + dx, p.y + dy)]);
            const l = Math.hypot(dx, dy);
            if (!(v instanceof Vec2) || Math.abs(v.x - dx / l) > 0.02 || Math.abs(v.y - dy / l) > 0.02) {
              unit = false; msg = 'Dla celu przesuniętego o (' + dx + ', ' + dy + ') funkcja zwróciła ' + GD.repr(v) + ', a powinna ' + new Vec2(dx / l, dy / l) + '.' + (v instanceof Vec2 && Math.abs(v.length() - 1) > 0.02 ? ' Wynik ma długość ' + fmt(v.length()) + ', a kierunek powinien mieć długość 1. Uwaga na nawiasy: (target - position).normalized() skraca całą różnicę, a target - position.normalized() tylko position.' : ''); break;
            }
          }
        } catch (e) { probe.fail(e); return res([errItem(probe)]); }
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        return res([
          { ok: unit, text: unit ? 'Funkcja zwraca poprawny kierunek o długości 1.' : msg },
          { ok: s.goal, text: s.goal ? 'Kapibara dotarła do stawu po ' + fmt(s.goalT) + ' s.' : 'Kapibara nie dotarła do stawu.' }
        ], [{ ok: s.goal && s.vel.length() < 1, text: 'Dodatkowo: kapibara zatrzymuje się w stawie, zamiast drżeć w miejscu.' }]);
      }
    },
    {
      id: 'tablice', cat: 'kolekcje', title: 'Tablice (Array)', topics: 'Array, indeksy, pętla po tablicy',
      goal: 'weights to tablica wag melonów w kilogramach. Uzupełnij total_weight() (suma wag) i heaviest() (największa waga) — spróbuj pętlą, bez gotowego max().',
      concepts: [
        ['Array', 'Lista wartości w kolejności: [1.5, 2.0, 0.5]. Pierwszy element ma indeks 0.'],
        ['for x in tablica', 'Pętla dostaje po kolei każdy element.'],
        ['Szukanie maksimum', 'Zapamiętaj pierwszy element i podmieniaj go, gdy trafisz na większy.']
      ],
      example: 'var fruits := ["jabłko", "melon"]\nprint(fruits[0], fruits.size())',
      editable: ['total_weight', 'heaviest'], maxT: 2, level: MEADOW,
      starter: 'extends CharacterBody2D\n\n# Suma wszystkich wag.\nfunc total_weight(weights: Array) -> float:\n\treturn 0.0\n\n# Największa waga w tablicy.\nfunc heaviest(weights: Array) -> float:\n\treturn 0.0\n\nfunc _ready() -> void:\n\tvar melons := [1.5, 2.0, 0.5]\n\tprint("Razem: ", total_weight(melons))\n\tprint("Najcięższy: ", heaviest(melons))\n',
      hints: ['Suma: zmienna total, pętla for i +=. Maksimum: var best = weights[0], potem porównuj w pętli.', 'var best = weights[0]\nfor w in weights:\n    if w > best:\n        best = w\nreturn best'],
      solution: 'extends CharacterBody2D\n\nfunc total_weight(weights: Array) -> float:\n\tvar total := 0.0\n\tfor w in weights:\n\t\ttotal += w\n\treturn total\n\nfunc heaviest(weights: Array) -> float:\n\tvar best = weights[0]\n\tfor w in weights:\n\t\tif w > best:\n\t\t\tbest = w\n\treturn best\n\nfunc _ready() -> void:\n\tvar melons := [1.5, 2.0, 0.5]\n\tprint("Razem: ", total_weight(melons))\n\tprint("Najcięższy: ", heaviest(melons))\n',
      check(code) {
        return fnCheck(this, code, [
          ['total_weight', [[[[1.5, 2, 0.5]], 4], [[[]], 0], [[[3]], 3]]],
          ['heaviest', [[[[1.5, 2, 0.5]], 2], [[[3]], 3], [[[0.2, 0.9, 0.4]], 0.9]]]
        ]);
      }
    },
    {
      id: 'slowniki', cat: 'kolekcje', title: 'Słowniki (Dictionary)', topics: 'Dictionary, klucze, get()',
      goal: 'MENU podaje kalorie jedzenia. Uzupełnij calories(): zsumuj kalorie wszystkich pozycji z tablicy meal. Nieznane jedzenie liczy się jako 0.',
      concepts: [
        ['Dictionary', 'Pary klucz: wartość. MENU["melon"] to 30.'],
        ['get(klucz, domyślna)', 'Zwraca wartość albo domyślną, gdy klucza nie ma — bez błędu.'],
        ['has()', 'Sprawdza, czy klucz istnieje.']
      ],
      example: 'var ages := {"Kapi": 2, "Bara": 4}\nprint(ages.get("Kapi", 0))',
      editable: ['calories'], maxT: 2, level: MEADOW,
      starter: 'extends CharacterBody2D\n\nconst MENU := {"trawa": 2, "melon": 30, "dynia": 25}\n\n# Suma kalorii; nieznane jedzenie = 0.\nfunc calories(meal: Array) -> int:\n\treturn 0\n\nfunc _ready() -> void:\n\tprint(calories(["trawa", "melon"]))\n',
      hints: ['Pętla po meal, a dla każdej pozycji dodaj MENU.get(pozycja, 0).', 'var sum := 0\nfor item in meal:\n    sum += MENU.get(item, 0)\nreturn sum'],
      solution: 'extends CharacterBody2D\n\nconst MENU := {"trawa": 2, "melon": 30, "dynia": 25}\n\nfunc calories(meal: Array) -> int:\n\tvar sum := 0\n\tfor item in meal:\n\t\tsum += MENU.get(item, 0)\n\treturn sum\n\nfunc _ready() -> void:\n\tprint(calories(["trawa", "melon"]))\n',
      check(code) {
        return fnCheck(this, code, [['calories', [[[['trawa', 'melon']], 32], [[['dynia', 'dynia']], 50], [[['kamień', 'trawa']], 2], [[[]], 0]]]]);
      }
    },
    {
      id: 'petle', cat: 'kolekcje', title: 'Trasa z tablicy', topics: 'for, Array, Dictionary w scenie',
      goal: 'W _ready() przejdź pętlą for po MARKERS i dodaj do route pozycje tylko tych miejsc, których type to "rest". Kapibara odwiedzi je po kolei i ominie mrowiska.',
      concepts: [
        ['Tablica słowników', 'Każdy znacznik to słownik z kluczami name, type i pos.'],
        ['append()', 'Dodaje element na koniec tablicy.'],
        ['Filtrowanie', 'if wewnątrz for pozwala wybrać tylko część elementów.']
      ],
      example: 'for fruit in ["jabłko", "gruszka"]:\n\tprint(fruit)',
      editable: ['_ready'], maxT: 20,
      level: {
        start: [70, 230],
        markers: [
          { x: 180, y: 110, type: 'rest', name: 'Płaski kamień' }, { x: 330, y: 110, type: 'ants', name: 'Mrowisko' },
          { x: 330, y: 300, type: 'rest', name: 'Cień wierzby' }, { x: 470, y: 300, type: 'ants', name: 'Mrowisko' },
          { x: 530, y: 140, type: 'rest', name: 'Ciepły piasek' }
        ]
      },
      starter: 'extends CharacterBody2D\n\nconst MARKERS := [\n\t{"name": "Płaski kamień", "type": "rest", "pos": Vector2(180, 110)},\n\t{"name": "Mrowisko", "type": "ants", "pos": Vector2(330, 110)},\n\t{"name": "Cień wierzby", "type": "rest", "pos": Vector2(330, 300)},\n\t{"name": "Mrowisko", "type": "ants", "pos": Vector2(470, 300)},\n\t{"name": "Ciepły piasek", "type": "rest", "pos": Vector2(530, 140)},\n]\n@export var speed: float = 120.0\nvar route: Array = []\nvar index := 0\n\nfunc _ready() -> void:\n\tfor marker in MARKERS:\n\t\tprint(marker["name"], " — ", marker["type"])\n\t\t# Jeśli type to "rest", dodaj marker["pos"] do route.\n\tprint("Trasa: ", route)\n\nfunc _physics_process(delta: float) -> void:\n\tif index >= route.size():\n\t\tvelocity = Vector2.ZERO\n\t\treturn\n\tvar target: Vector2 = route[index]\n\tvelocity = position.direction_to(target) * speed\n\tmove_and_slide()\n\tif position.distance_to(target) < 4:\n\t\tindex += 1\n',
      hints: ['Pętla: for marker in MARKERS:  — w środku sprawdź marker["type"] i dodaj marker["pos"] do route.', 'for każdy marker w MARKERS:\n    if typ markera == "rest":\n        route.append(pozycja markera)'],
      solution: 'extends CharacterBody2D\n\nconst MARKERS := [\n\t{"name": "Płaski kamień", "type": "rest", "pos": Vector2(180, 110)},\n\t{"name": "Mrowisko", "type": "ants", "pos": Vector2(330, 110)},\n\t{"name": "Cień wierzby", "type": "rest", "pos": Vector2(330, 300)},\n\t{"name": "Mrowisko", "type": "ants", "pos": Vector2(470, 300)},\n\t{"name": "Ciepły piasek", "type": "rest", "pos": Vector2(530, 140)},\n]\n@export var speed: float = 120.0\nvar route: Array = []\nvar index := 0\n\nfunc _ready() -> void:\n\tfor marker in MARKERS:\n\t\tif marker["type"] == "rest":\n\t\t\troute.append(marker["pos"])\n\tprint("Trasa: ", route)\n\nfunc _physics_process(delta: float) -> void:\n\tif index >= route.size():\n\t\tvelocity = Vector2.ZERO\n\t\treturn\n\tvar target: Vector2 = route[index]\n\tvelocity = position.direction_to(target) * speed\n\tmove_and_slide()\n\tif position.distance_to(target) < 4:\n\t\tindex += 1\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        const mk = this.level.markers, rest = mk.map((m, i) => (m.type === 'rest' ? i : -1)).filter(i => i >= 0);
        const seenRest = s.visits.filter(i => mk[i].type === 'rest');
        const ants = s.visits.filter(i => mk[i].type === 'ants');
        const route = s.it.member('route');
        return res([
          { ok: Array.isArray(route) && route.length === rest.length, text: !Array.isArray(route) ? 'Brakuje tablicy route.' : 'Trasa ma ' + route.length + ' punkt(y); miejsc odpoczynku jest ' + rest.length + '.' },
          { ok: seenRest.slice(0, rest.length).join() === rest.join(), text: 'Odwiedzone miejsca odpoczynku: ' + (seenRest.length ? seenRest.map(i => mk[i].name).join(' → ') : 'żadne') + '.' },
          { ok: ants.length === 0, text: ants.length ? 'Kapibara weszła na mrowisko! Pomiń miejsca typu "ants".' : 'Kapibara ominęła mrowiska.' }
        ]);
      }
    },
    /* ===== RUCH ===== */
    {
      id: 'wektory', cat: 'ruch', title: 'Wektory Vector2', topics: 'Vector2, oś Y, dodawanie wektorów',
      goal: 'Staw jest 400 px w prawo i 50 px w górę od kapibary. Przesuń ją tam w _ready() jednym działaniem: position += Vector2(x, y).',
      concepts: [
        ['Vector2(x, y)', 'Para liczb: położenie albo przesunięcie w 2D.'],
        ['Oś Y w dół', 'W Godot y rośnie w dół ekranu. „W górę” to ujemne y.'],
        ['Dodawanie', 'Vector2(1, 2) + Vector2(3, 4) daje Vector2(4, 6).']
      ],
      example: 'position += Vector2(10, -20)  # w prawo i w górę',
      editable: ['_ready'], maxT: 1, level: { start: [148, 300], goal: POND },
      starter: 'extends CharacterBody2D\n\nfunc _ready() -> void:\n\tprint("Start: ", position)\n\t# Przesuń kapibarę do stawu:\n\t# position += Vector2(?, ?)\n\tprint("Teraz: ", position)\n',
      hints: ['W prawo to dodatnie x. W górę to ujemne y.', 'position += Vector2(400, -50)'],
      solution: 'extends CharacterBody2D\n\nfunc _ready() -> void:\n\tprint("Start: ", position)\n\tposition += Vector2(400, -50)\n\tprint("Teraz: ", position)\n',
      check(code) {
        const s = headless(this, code, { maxT: 0.1 });
        if (s.err) return res([errItem(s)]);
        const ok = inEll(s.pos, POND);
        return res([{ ok, text: ok ? 'Kapibara jest w stawie: ' + s.pos + '.' : 'Kapibara jest w punkcie ' + s.pos + ', a staw ma środek w (548, 250).' }]);
      }
    },
    {
      id: 'ruch', cat: 'ruch', title: 'Ruch 2D i delta', topics: 'velocity, delta, move_and_slide()',
      goal: 'Ten kod przesuwa kapibarę o 3 px w każdej klatce, więc na szybkim komputerze biegnie szybciej. Zmień go tak, żeby czas dojścia do stawu nie zależał od liczby klatek.',
      concepts: [
        ['Klatka', 'Gra rysuje obraz wiele razy na sekundę: 30, 60 albo 144 razy.'],
        ['delta', 'Czas w sekundach od poprzedniej klatki. prędkość × delta = droga w tej klatce.'],
        ['velocity', 'Prędkość ciała. move_and_slide() sam mnoży ją przez delta i obsługuje kolizje.']
      ],
      example: 'position.x += speed * delta',
      editable: ['_physics_process'], maxT: 10, level: { start: [90, 250], goal: POND },
      starter: 'extends CharacterBody2D\n\n@export var speed: float = 150.0\n\nfunc _physics_process(delta: float) -> void:\n\t# 3 px na klatkę: przy 144 FPS za szybko!\n\tposition.x += 3\n',
      hints: ['Droga w jednej klatce = prędkość × czas klatki. Czas klatki to parametr delta.', 'position.x += speed * delta  — albo: velocity = Vector2.RIGHT * speed i move_and_slide()'],
      solution: 'extends CharacterBody2D\n\n@export var speed: float = 150.0\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      check(code) {
        const a = headless(this, code, { dt: 1 / 30, until: x => x.goal });
        if (a.err) return res([errItem(a)]);
        const b = headless(this, code, { dt: 1 / 144, until: x => x.goal });
        if (b.err) return res([errItem(b)]);
        const both = a.goal && b.goal;
        const sameT = both && Math.abs(a.goalT - b.goalT) / Math.max(a.goalT, b.goalT) < 0.1;
        return res([
          { ok: both, text: 'Dojście do stawu: ' + (a.goal ? fmt(a.goalT) + ' s' : 'brak') + ' przy 30 FPS, ' + (b.goal ? fmt(b.goalT) + ' s' : 'brak') + ' przy 144 FPS.' },
          { ok: sameT, text: sameT ? 'Czas nie zależy od liczby klatek.' : 'Czasy różnią się o więcej niż 10% — ruch zależy od liczby klatek.' },
          { ok: both && a.goalT >= 1.5, text: both && a.goalT < 1.5 ? 'Za szybko — kapibara powinna iść spokojnie (co najmniej 1,5 s).' : 'Tempo jest spokojne.' }
        ]);
      }
    },
    {
      id: 'wejscie', cat: 'ruch', title: 'Sterowanie z klawiatury', topics: 'Input Map, is_action_pressed()',
      goal: 'Teraz to Ty sterujesz. Na start działa tylko ruch w prawo. Dodaj move_left, move_up i move_down, a potem doprowadź kapibarę do stawu klawiszami.',
      concepts: [
        ['Input Map', 'Akcje mają nazwy, np. move_up. Do akcji przypisano strzałki i WASD.'],
        ['is_action_pressed()', 'Zwraca true, dopóki klawisz akcji jest wciśnięty.'],
        ['Normalizacja', 'Bez normalized() ruch po skosie byłby szybszy niż prosto.']
      ],
      example: 'if Input.is_action_pressed("move_up"):\n\tdirection.y -= 1.0',
      editable: ['_physics_process'], maxT: 60, input: true,
      level: { start: [150, 120], goal: POND, rocks: [{ x: 360, y: 200, r: 30 }] },
      starter: 'extends CharacterBody2D\n\n@export var speed: float = 140.0\n\nfunc _physics_process(delta: float) -> void:\n\tvar direction := Vector2.ZERO\n\tif Input.is_action_pressed("move_right"):\n\t\tdirection.x += 1.0\n\t# Dodaj: move_left, move_up, move_down.\n\t# Oś Y rośnie w dół.\n\n\tvelocity = direction.normalized() * speed\n\tmove_and_slide()\n',
      hints: ['Skopiuj blok if dla move_right i zmień nazwę akcji oraz oś. W lewo: x maleje, w górę: y maleje.', 'if Input.is_action_pressed("move_left"):\n\t\tdirection.x -= 1.0\n(i tak samo dla move_up i move_down na osi y)'],
      solution: 'extends CharacterBody2D\n\n@export var speed: float = 140.0\n\nfunc _physics_process(delta: float) -> void:\n\tvar direction := Vector2.ZERO\n\tif Input.is_action_pressed("move_right"):\n\t\tdirection.x += 1.0\n\tif Input.is_action_pressed("move_left"):\n\t\tdirection.x -= 1.0\n\tif Input.is_action_pressed("move_down"):\n\t\tdirection.y += 1.0\n\tif Input.is_action_pressed("move_up"):\n\t\tdirection.y -= 1.0\n\n\tvelocity = direction.normalized() * speed\n\tmove_and_slide()\n',
      check(code) {
        const items = [];
        const names = { move_right: 'w prawo', move_left: 'w lewo', move_up: 'w górę', move_down: 'w dół' };
        const dirs = { move_right: [1, 0], move_left: [-1, 0], move_up: [0, -1], move_down: [0, 1] };
        const st = new Vec2(...this.level.start);
        for (const a of ACTIONS) {
          const s = headless(this, code, { maxT: 0.5, actions: { [a]: true } });
          if (s.err) return res([errItem(s)]);
          const d = s.pos.sub(st), [ux, uy] = dirs[a];
          const along = d.x * ux + d.y * uy, side = Math.abs(d.x * uy - d.y * ux), ok = along > 25 && side < 3;
          items.push({ ok, text: 'Klawisz ' + names[a] + ': ' + (ok ? 'kapibara idzie ' + names[a] + '.' : along < -5 ? 'kapibara idzie w przeciwną stronę.' : 'kapibara nie idzie ' + names[a] + '.') });
        }
        const still = headless(this, code, { maxT: 0.5, actions: {} });
        items.push({ ok: still.pos.distance_to(st) < 1, text: 'Bez klawiszy kapibara stoi w miejscu.' });
        const sp = still.it ? still.it.member('speed') : undefined;
        const diag = headless(this, code, { maxT: 0.5, actions: { move_right: true, move_down: true } });
        const dist = diag.pos.distance_to(st);
        if (typeof sp === 'number' && sp > 0) items.push({ ok: dist <= sp * 0.5 * 1.05 + 1, text: dist <= sp * 0.5 * 1.05 + 1 ? 'Po skosie kapibara nie przyspiesza.' : 'Po skosie kapibara jest szybsza niż prosto — użyj normalized().' });
        return res(items);
      }
    },
    {
      id: 'move-toward', cat: 'ruch', title: 'Płynne dojście do celu', topics: 'move_toward(), zatrzymanie w punkcie',
      goal: 'Kapibara skacze o 7 px w stronę flagi i drży, bo ją przeskakuje. Zmień ruch tak, żeby szła z prędkością speed i zatrzymała się dokładnie na fladze.',
      concepts: [
        ['move_toward(cel, krok)', 'Przesuwa wektor w stronę celu o najwyżej krok — nigdy za cel.'],
        ['speed * delta', 'Krok w tej klatce, niezależny od liczby klatek.'],
        ['Przeskakiwanie', 'Stały krok większy niż reszta drogi powoduje drżenie wokół celu.']
      ],
      example: 'position = position.move_toward(target, speed * delta)',
      editable: ['_physics_process'], maxT: 7, level: { start: [120, 300], flag: [470, 160], goal: POND },
      starter: 'extends CharacterBody2D\n\n@export var speed: float = 120.0\nconst FLAG := Vector2(470, 160)\n\nfunc _physics_process(delta: float) -> void:\n\t# Skoki o 7 px: kapibara drży przy fladze.\n\tposition += position.direction_to(FLAG) * 7\n',
      hints: ['Ustaw position na wynik position.move_toward(FLAG, ...). Jako krok podaj prędkość razy delta.', 'position = position.move_toward(FLAG, speed * delta)'],
      solution: 'extends CharacterBody2D\n\n@export var speed: float = 120.0\nconst FLAG := Vector2(470, 160)\n\nfunc _physics_process(delta: float) -> void:\n\tposition = position.move_toward(FLAG, speed * delta)\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        const sp = s.it.member('speed') || 120, d = s.pos.distance_to(new Vec2(470, 160)), lim = sp / 60 * 1.05 + 0.01;
        return res([
          { ok: d < 0.5, text: d < 0.5 ? 'Kapibara stoi dokładnie na fladze.' : 'Kapibara jest ' + fmt(d) + ' px od flagi.' },
          { ok: s.maxStep <= lim, text: s.maxStep <= lim ? 'Krok na klatkę nie przekracza speed × delta.' : 'Największy krok to ' + fmt(s.maxStep) + ' px na klatkę, a powinien być najwyżej ' + fmt(sp / 60) + ' px.' }
        ]);
      }
    },
    {
      id: 'odbijanie', cat: 'ruch', title: 'Odbijanie od płotu', topics: 'is_on_wall(), zmiana kierunku',
      goal: 'Kapibara idzie w prawo i zatrzymuje się na płocie. Gdy uderzy w płot, niech zawróci — ma chodzić tam i z powrotem między płotami.',
      concepts: [
        ['is_on_wall()', 'Po move_and_slide() mówi, czy ciało właśnie uderzyło w ścianę.'],
        ['Mnożenie przez −1', 'direction *= -1 odwraca kierunek: 1 staje się −1 i odwrotnie.'],
        ['Kolejność', 'Najpierw ruch, potem sprawdzenie, czy było zderzenie.']
      ],
      example: 'if is_on_wall():\n\tdirection *= -1',
      editable: ['_physics_process'], maxT: 12, level: { start: [320, 200] },
      starter: 'extends CharacterBody2D\n\n@export var speed: float = 160.0\nvar direction := 1.0\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2(direction * speed, 0)\n\tmove_and_slide()\n\t# Po uderzeniu w płot zawróć.\n',
      hints: ['Po move_and_slide() dopisz if is_on_wall(): i zmień znak direction.', 'if is_on_wall():\n    direction *= -1'],
      solution: 'extends CharacterBody2D\n\n@export var speed: float = 160.0\nvar direction := 1.0\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2(direction * speed, 0)\n\tmove_and_slide()\n\tif is_on_wall():\n\t\tdirection *= -1\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        return res([
          { ok: s.maxX > W - 24, text: s.maxX > W - 24 ? 'Kapibara doszła do prawego płotu.' : 'Kapibara nie doszła do prawego płotu.' },
          { ok: s.minX < 24, text: s.minX < 24 ? 'Kapibara zawróciła i doszła do lewego płotu.' : 'Kapibara nie zawróciła do lewego płotu.' },
          { ok: s.turns >= 2, text: 'Liczba zawróceń: ' + s.turns + ' (potrzeba co najmniej 2).' }
        ]);
      }
    },
    /* ===== SYGNAŁY ===== */
    {
      id: 'sygnaly', cat: 'sygnaly', title: 'Area2D i sygnały', topics: 'signal, connect(), body_entered',
      goal: 'Strefa karmienia (Area2D) wysyła sygnał body_entered, gdy ktoś do niej wejdzie. Podłącz go w _ready() do gotowej funkcji, żeby kapibara zatrzymała się na jedzenie.',
      concepts: [
        ['Sygnał', 'Wiadomość „coś się stało”, którą węzeł wysyła do chętnych.'],
        ['connect()', 'Zapisuje funkcję, która ma się wykonać po sygnale. Nazwę funkcji podajemy bez nawiasów.'],
        ['Area2D', 'Niewidzialny obszar, który wykrywa wejście i wyjście innych ciał.']
      ],
      example: '$Button.pressed.connect(_on_button_pressed)',
      editable: ['_ready'], maxT: 10,
      level: { start: [80, 220], zone: { x: 300, y: 150, w: 120, h: 140 } },
      starter: 'extends CharacterBody2D\n\n@export var speed: float = 90.0\nvar eating := false\n\nfunc _ready() -> void:\n\t# Podłącz body_entered z $FeedingZone\n\t# do funkcji poniżej.\n\tpass\n\nfunc _on_feeding_zone_body_entered(body: Node2D) -> void:\n\tprint("Mniam! Świeża koniczyna.")\n\teating = true\n\nfunc _physics_process(delta: float) -> void:\n\tif eating:\n\t\tvelocity = Vector2.ZERO\n\telse:\n\t\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      hints: ['Sygnał to właściwość węzła: $FeedingZone.body_entered. Ma metodę connect().', '$FeedingZone.body_entered.connect(_on_feeding_zone_body_entered)  — bez () po nazwie funkcji.'],
      solution: 'extends CharacterBody2D\n\n@export var speed: float = 90.0\nvar eating := false\n\nfunc _ready() -> void:\n\t$FeedingZone.body_entered.connect(_on_feeding_zone_body_entered)\n\nfunc _on_feeding_zone_body_entered(body: Node2D) -> void:\n\tprint("Mniam! Świeża koniczyna.")\n\teating = true\n\nfunc _physics_process(delta: float) -> void:\n\tif eating:\n\t\tvelocity = Vector2.ZERO\n\telse:\n\t\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        const z = this.level.zone;
        return res([
          { ok: s.zoneSig.conns.length > 0, text: s.zoneSig.conns.length ? 'Sygnał body_entered jest podłączony do ' + s.zoneSig.conns.map(c => c.name).join(', ') + '().' : 'Sygnał body_entered nie jest podłączony.' },
          { ok: s.zoneCalls > 0, text: s.zoneCalls ? 'Funkcja zareagowała na wejście do strefy.' : 'Funkcja nie została wywołana.' },
          { ok: inRect(s.pos, z) && s.vel.length() < 1, text: inRect(s.pos, z) ? 'Kapibara je w strefie karmienia.' : 'Kapibara przeszła przez strefę i się nie zatrzymała.' }
        ]);
      }
    },
    {
      id: 'wlasny-sygnal', cat: 'sygnaly', title: 'Własny sygnał', topics: 'signal, emit(), parametry sygnału',
      goal: 'Zadeklaruj sygnał leaf_eaten(count) i wyemituj go po każdym zjedzonym liściu z aktualną liczbą eaten. Gotowa funkcja _on_leaf_eaten() zapisze, co usłyszała.',
      concepts: [
        ['signal nazwa(arg)', 'Deklaracja własnego sygnału na górze skryptu.'],
        ['emit()', 'leaf_eaten.emit(3) wysyła sygnał z wartością 3 do podłączonych funkcji.'],
        ['Luźne powiązania', 'Nadawca nie musi wiedzieć, kto słucha — to zaleta sygnałów.']
      ],
      example: 'signal health_changed(value)\n...\nhealth_changed.emit(hp)',
      editable: ['_on_leaf_collected'], maxT: 8, level: { start: [80, 230], leaves: [[200, 230], [320, 230], [440, 230]] },
      starter: 'extends CharacterBody2D\n\n@export var speed: float = 100.0\nvar eaten := 0\nvar heard: Array = []\n# 1. Zadeklaruj: signal leaf_eaten(count)\n\nfunc _ready() -> void:\n\tleaf_eaten.connect(_on_leaf_eaten)\n\n# Godot wywołuje to po zjedzeniu liścia.\nfunc _on_leaf_collected() -> void:\n\teaten += 1\n\t# 2. Wyemituj leaf_eaten z wartością eaten.\n\nfunc _on_leaf_eaten(count: int) -> void:\n\theard.append(count)\n\tprint("Zjedzone liście: ", count)\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      hints: ['Deklaracja sygnału idzie na najwyższy poziom skryptu (bez wcięcia). Emisja — w _on_leaf_collected().', 'signal leaf_eaten(count)\n...\nleaf_eaten.emit(eaten)'],
      solution: 'extends CharacterBody2D\n\n@export var speed: float = 100.0\nvar eaten := 0\nvar heard: Array = []\nsignal leaf_eaten(count)\n\nfunc _ready() -> void:\n\tleaf_eaten.connect(_on_leaf_eaten)\n\nfunc _on_leaf_collected() -> void:\n\teaten += 1\n\tleaf_eaten.emit(eaten)\n\nfunc _on_leaf_eaten(count: int) -> void:\n\theard.append(count)\n\tprint("Zjedzone liście: ", count)\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        const h = s.it.member('heard');
        const ok = Array.isArray(h) && same(h, [1, 2, 3]);
        return res([
          { ok: s.collected.length === 3, text: 'Zjedzone liście: ' + s.collected.length + ' z 3.' },
          { ok, text: ok ? 'Sygnał dotarł 3 razy z wartościami 1, 2, 3.' : 'Odebrane wartości sygnału: ' + GD.repr(h) + ' — oczekiwano [1, 2, 3].' }
        ]);
      }
    },
    {
      id: 'timer', cat: 'sygnaly', title: 'Timer i czas', topics: 'Timer, wait_time, timeout, start()',
      goal: 'Kapibara ma ucinać drzemkę co pół sekundy. Ustaw $Timer.wait_time na 0.5, podłącz sygnał timeout do _on_timer_timeout() i uruchom zegar.',
      concepts: [
        ['Timer', 'Węzeł, który odlicza wait_time sekund i wysyła sygnał timeout.'],
        ['start()', 'Uruchamia odliczanie. Bez one_shot zegar powtarza się w kółko.'],
        ['@onready', '@onready var t := $Timer pobiera węzeł, gdy scena jest gotowa.']
      ],
      example: '@onready var timer := $Timer\ntimer.timeout.connect(_on_tick)\ntimer.start()',
      editable: ['_ready'], maxT: 3.2, level: { start: [210, 250], goal: POND, timer: true },
      starter: 'extends CharacterBody2D\n\nvar naps := 0\n\nfunc _ready() -> void:\n\t# 1. wait_time = 0.5\n\t# 2. podłącz timeout\n\t# 3. start()\n\tpass\n\nfunc _on_timer_timeout() -> void:\n\tnaps += 1\n\tprint("Drzemka nr ", naps)\n',
      hints: ['Wszystkie trzy kroki dotyczą węzła $Timer: właściwość wait_time, sygnał timeout i metoda start().', '$Timer.wait_time = 0.5\n$Timer.timeout.connect(_on_timer_timeout)\n$Timer.start()'],
      solution: 'extends CharacterBody2D\n\nvar naps := 0\n@onready var timer := $Timer\n\nfunc _ready() -> void:\n\ttimer.wait_time = 0.5\n\ttimer.timeout.connect(_on_timer_timeout)\n\ttimer.start()\n\nfunc _on_timer_timeout() -> void:\n\tnaps += 1\n\tprint("Drzemka nr ", naps)\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        const n = s.it.member('naps');
        return res([
          { ok: s.timer.running || s.timeouts > 0, text: s.timer.running || s.timeouts ? 'Zegar został uruchomiony.' : 'Zegar nie działa — brakuje start().' },
          { ok: s.timer.sig.conns.length > 0, text: s.timer.sig.conns.length ? 'Sygnał timeout jest podłączony.' : 'Sygnał timeout nie jest podłączony.' },
          { ok: n >= 6 && n <= 7, text: 'Drzemki w 3,2 s: ' + GD.repr(n) + ' (co pół sekundy to 6).' }
        ]);
      }
    },
    /* ===== SCENY ===== */
    {
      id: 'sprite', cat: 'sceny', title: 'Węzły-dzieci', topics: '$Węzeł, właściwości, Sprite2D.flip_h',
      goal: 'Kapibara idzie w lewo, ale patrzy w prawo. Ustaw właściwość flip_h węzła-dziecka $Sprite2D, żeby patrzyła tam, dokąd idzie.',
      concepts: [
        ['Węzeł-dziecko', 'Kapibara składa się z kilku węzłów: Sprite2D ją rysuje, CollisionShape2D zderza.'],
        ['$Nazwa', 'Skrót do get_node("Nazwa"): sięga do dziecka po nazwie z drzewa sceny.'],
        ['flip_h', 'Odbija obrazek w poziomie, gdy ma wartość true.']
      ],
      example: '$Sprite2D.visible = false\nget_node("Sprite2D").flip_h = true',
      editable: ['_physics_process'], maxT: 2, level: { start: [560, 230], goal: POND, sprite: true },
      starter: 'extends CharacterBody2D\n\n@export var speed: float = 90.0\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.LEFT * speed\n\tmove_and_slide()\n\t# Idzie w lewo, a patrzy w prawo!\n',
      hints: ['flip_h przyjmuje true albo false. Najlepiej uzależnij je od kierunku ruchu: velocity.x < 0.', '$Sprite2D.flip_h = velocity.x < 0'],
      solution: 'extends CharacterBody2D\n\n@export var speed: float = 90.0\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.LEFT * speed\n\tmove_and_slide()\n\t$Sprite2D.flip_h = velocity.x < 0\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        return res([
          { ok: s.pos.x < 560 - 50, text: s.pos.x < 510 ? 'Kapibara idzie w lewo.' : 'Kapibara nie idzie w lewo.' },
          { ok: s.sprite.flip_h === true, text: s.sprite.flip_h ? 'Sprite2D jest odbity — kapibara patrzy w lewo.' : 'flip_h ma wartość false — kapibara patrzy w prawo.' }
        ]);
      }
    },
    {
      id: 'instancje', cat: 'sceny', title: 'Instancje scen', topics: 'preload(), instantiate(), get_parent().add_child()',
      goal: 'Scena leaf.tscn to jeden liść. Utwórz pętlą 5 liści w rzędzie: y = 120, x = 150, 230, 310, 390, 470 (co 80 px).',
      concepts: [
        ['PackedScene', 'Zapisana scena, którą można powielać — jak foremka do ciastek.'],
        ['instantiate()', 'Tworzy nową kopię (instancję) sceny.'],
        ['get_parent().add_child()', 'Dodaje liść do rezerwatu (rodzica kapibary). Zwykłe add_child() przyczepiłoby liście do kapibary i chodziłyby razem z nią.']
      ],
      example: 'var enemy = ENEMY.instantiate()\nenemy.position = Vector2(100, 50)\nget_parent().add_child(enemy)',
      editable: ['_ready'], maxT: 0.5, level: { start: [100, 280], goal: POND, scene: 'res://leaf.tscn' },
      starter: 'extends CharacterBody2D\n\nconst LEAF := preload("res://leaf.tscn")\n\nfunc _ready() -> void:\n\t# 5 liści: x = 150, 230, 310... y = 120\n\tvar leaf = LEAF.instantiate()\n\tleaf.position = Vector2(150, 120)\n\tget_parent().add_child(leaf)\n',
      hints: ['Umieść trzy linie tworzenia liścia w pętli for i in range(5). x zależy od i.', 'for i in range(5):\n    var leaf = LEAF.instantiate()\n    leaf.position = Vector2(150 + i * 80, 120)\n    get_parent().add_child(leaf)'],
      solution: 'extends CharacterBody2D\n\nconst LEAF := preload("res://leaf.tscn")\n\nfunc _ready() -> void:\n\tfor i in range(5):\n\t\tvar leaf = LEAF.instantiate()\n\t\tleaf.position = Vector2(150 + i * 80, 120)\n\t\tget_parent().add_child(leaf)\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        const xs = s.spawned.map(n => n.pos.x).sort((a, b) => a - b);
        const posOk = s.spawned.length === 5 && xs.every((x, i) => Math.abs(x - (150 + i * 80)) < 1) && s.spawned.every(n => Math.abs(n.pos.y - 120) < 1);
        return res([
          { ok: s.spawned.length === 5, text: 'W scenie jest ' + s.spawned.length + ' nowych liści (potrzeba 5).' },
          { ok: posOk, text: posOk ? 'Liście stoją w rzędzie co 80 px.' : 'Pozycje liści: ' + (s.spawned.map(n => n.pos.toString()).join(', ') || 'brak') + '.' }
        ]);
      }
    },
    {
      id: 'grupy', cat: 'sceny', title: 'Grupy węzłów', topics: 'get_tree(), get_nodes_in_group()',
      goal: 'Wszystkie liście należą do grupy "food". Znajdź liść najbliżej kapibary i zapisz jego pozycję w target — kapibara ma podejść najpierw do niego.',
      concepts: [
        ['Grupa', 'Etykieta dla wielu węzłów, np. wszystkich wrogów albo jedzenia.'],
        ['get_tree()', 'Drzewo całej gry. get_nodes_in_group("food") zwraca tablicę węzłów z grupy.'],
        ['Najbliższy element', 'Porównuj distance_to() i zapamiętuj najlepszy.']
      ],
      example: 'for enemy in get_tree().get_nodes_in_group("enemies"):\n\tprint(enemy.position)',
      editable: ['_ready'], maxT: 8, level: { start: [320, 220], leaves: [[80, 80], [600, 60], [400, 280], [250, 120], [560, 340]] },
      starter: 'extends CharacterBody2D\n\n@export var speed: float = 110.0\nvar target := Vector2.ZERO\n\nfunc _ready() -> void:\n\tvar leaves := get_tree().get_nodes_in_group("food")\n\tprint("Liści w grupie: ", leaves.size())\n\t# Wybierz liść najbliżej kapibary.\n\ttarget = leaves[0].position\n\nfunc _physics_process(delta: float) -> void:\n\tif position.distance_to(target) > 3:\n\t\tvelocity = position.direction_to(target) * speed\n\t\tmove_and_slide()\n',
      hints: ['Zapamiętaj pierwszy liść jako best, a w pętli podmieniaj go, gdy inny jest bliżej (distance_to).', 'var best = leaves[0]\nfor leaf in leaves:\n    if position.distance_to(leaf.position) < position.distance_to(best.position):\n        best = leaf\ntarget = best.position'],
      solution: 'extends CharacterBody2D\n\n@export var speed: float = 110.0\nvar target := Vector2.ZERO\n\nfunc _ready() -> void:\n\tvar leaves := get_tree().get_nodes_in_group("food")\n\tprint("Liści w grupie: ", leaves.size())\n\tvar best = leaves[0]\n\tfor leaf in leaves:\n\t\tif position.distance_to(leaf.position) < position.distance_to(best.position):\n\t\t\tbest = leaf\n\ttarget = best.position\n\nfunc _physics_process(delta: float) -> void:\n\tif position.distance_to(target) > 3:\n\t\tvelocity = position.direction_to(target) * speed\n\t\tmove_and_slide()\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        const lv = this.level.leaves, st = new Vec2(...this.level.start);
        let best = 0; lv.forEach((p, i) => { if (st.distance_to(new Vec2(...p)) < st.distance_to(new Vec2(...lv[best]))) best = i; });
        const first = s.collected[0];
        return res([{ ok: first === best, text: first === undefined ? 'Kapibara nie zjadła żadnego liścia.' : first === best ? 'Kapibara podeszła najpierw do najbliższego liścia (' + lv[best].join(', ') + ').' : 'Kapibara poszła do liścia (' + lv[first].join(', ') + '), a najbliższy jest w (' + lv[best].join(', ') + ').' }]);
      }
    },
    /* ===== UI ===== */
    {
      id: 'label', cat: 'ui', title: 'Etykieta z wynikiem', topics: 'Label, text, aktualizacja UI',
      goal: 'Na ekranie jest etykieta $Label. Po każdym zjedzonym liściu pokaż na niej aktualny wynik w formacie „Liście: 3”.',
      concepts: [
        ['Label', 'Węzeł interfejsu, który wyświetla tekst.'],
        ['text', 'Właściwość typu String. Liczbę zamień przez str() albo formatowanie %.'],
        ['UI na bieżąco', 'Zmieniaj tekst wtedy, gdy zmienia się wynik.']
      ],
      example: '$Label.text = "Punkty: %d" % score',
      editable: ['_on_leaf_collected'], maxT: 6, level: { start: [80, 230], label: true, leaves: [[180, 230], [280, 230], [380, 230], [480, 230]] },
      starter: 'extends CharacterBody2D\n\n@export var speed: float = 100.0\nvar eaten := 0\n\nfunc _ready() -> void:\n\t$Label.text = "Liście: 0"\n\n# Godot wywołuje to po zjedzeniu liścia.\nfunc _on_leaf_collected() -> void:\n\teaten += 1\n\t# Pokaż nowy wynik na $Label.\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      hints: ['Ustaw $Label.text tak samo jak w _ready(), ale z wartością eaten.', '$Label.text = "Liście: " + str(eaten)'],
      solution: 'extends CharacterBody2D\n\n@export var speed: float = 100.0\nvar eaten := 0\n\nfunc _ready() -> void:\n\t$Label.text = "Liście: 0"\n\nfunc _on_leaf_collected() -> void:\n\teaten += 1\n\t$Label.text = "Liście: %d" % eaten\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        return res([
          { ok: s.collected.length === 4, text: 'Zjedzone liście: ' + s.collected.length + ' z 4.' },
          { ok: s.label.text === 'Liście: 4', text: 'Etykieta pokazuje „' + s.label.text + '”' + (s.label.text === 'Liście: 4' ? '.' : ', a powinna „Liście: 4”.') }
        ]);
      }
    },
    {
      id: 'autoload', cat: 'ui', title: 'Autoload (singleton)', topics: 'Global, dane wspólne dla scen',
      goal: 'Global to autoload — skrypt dostępny z każdej sceny. Gdy kapibara wejdzie do stawu, zwiększ Global.visits o 1 i zapisz NAME w Global.last_visitor.',
      concepts: [
        ['Autoload', 'Skrypt ładowany raz na start gry, dostępny pod nazwą z każdego miejsca.'],
        ['Stan gry', 'Wynik, ustawienia, postęp — to, co ma przetrwać zmianę sceny.'],
        ['Sygnał z edytora', '_on_pond_body_entered() podłączono w edytorze Godota (zakładka Węzeł).']
      ],
      example: 'Global.score += 10\nprint(Global.player_name)',
      editable: ['_on_pond_body_entered'], maxT: 6, level: { start: [90, 250], goal: POND, global: { visits: 0, last_visitor: '' } },
      starter: 'extends CharacterBody2D\n\nconst NAME := "Kapi"\n@export var speed: float = 110.0\n\n# Wywoływana, gdy kapibara wejdzie do stawu.\nfunc _on_pond_body_entered(body: Node2D) -> void:\n\tprint("Plusk!")\n\t# Zwiększ Global.visits o 1,\n\t# zapisz NAME w Global.last_visitor.\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      hints: ['Do pól autoloadu sięgasz przez kropkę: Global.visits.', 'Global.visits += 1\nGlobal.last_visitor = NAME'],
      solution: 'extends CharacterBody2D\n\nconst NAME := "Kapi"\n@export var speed: float = 110.0\n\nfunc _on_pond_body_entered(body: Node2D) -> void:\n\tprint("Plusk!")\n\tGlobal.visits += 1\n\tGlobal.last_visitor = NAME\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        return res([
          { ok: s.goal, text: s.goal ? 'Kapibara weszła do stawu.' : 'Kapibara nie doszła do stawu.' },
          { ok: s.globals.visits === 1, text: 'Global.visits = ' + GD.repr(s.globals.visits) + (s.globals.visits === 1 ? '.' : ' — powinno być 1.') },
          { ok: s.globals.last_visitor === 'Kapi', text: 'Global.last_visitor = "' + s.globals.last_visitor + '"' + (s.globals.last_visitor === 'Kapi' ? '.' : ' — powinno być "Kapi".') }
        ]);
      }
    },
    {
      id: 'projekt', cat: 'ui', title: 'Projekt: maszyna stanów', topics: 'enum, match, stan gry — wszystko razem',
      goal: 'Kapibara ma trzy stany: WALK (idzie do liści), EAT (je przez 2 sekundy) i SWIM (idzie do stawu i tam zostaje). Dokończ stany EAT i SWIM.',
      concepts: [
        ['Maszyna stanów', 'Postać jest zawsze w jednym stanie; każdy stan ma własne zachowanie.'],
        ['Przejścia', 'Warunek zmienia stan: state = State.SWIM.'],
        ['Licznik czasu', 'eat_time += delta odmierza sekundy spędzone w stanie.']
      ],
      example: 'match state:\n\tState.IDLE:\n\t\tif see_player:\n\t\t\tstate = State.CHASE',
      editable: ['_physics_process'], maxT: 15, level: { start: [90, 320], goal: POND, patch: { x: 300, y: 140, rx: 34, ry: 28 } },
      starter: 'extends CharacterBody2D\n\nenum State { WALK, EAT, SWIM }\nconst LEAVES := Vector2(300, 140)\nconst POND := Vector2(548, 250)\n@export var speed: float = 110.0\nvar state := State.WALK\nvar eat_time := 0.0\n\nfunc _physics_process(delta: float) -> void:\n\tmatch state:\n\t\tState.WALK:\n\t\t\tgo_to(LEAVES)\n\t\t\tif position.distance_to(LEAVES) < 4:\n\t\t\t\tstate = State.EAT\n\t\tState.EAT:\n\t\t\t# Jedz 2 s (licz eat_time), potem SWIM.\n\t\t\tvelocity = Vector2.ZERO\n\t\tState.SWIM:\n\t\t\t# Idź do stawu i zostań w nim.\n\t\t\tpass\n\nfunc go_to(target: Vector2) -> void:\n\tvelocity = position.direction_to(target) * speed\n\tmove_and_slide()\n',
      hints: ['W EAT dodawaj delta do eat_time i zmień stan, gdy przekroczy 2. W SWIM użyj go_to(POND), dopóki kapibara nie jest blisko środka stawu.', 'State.EAT:\n    eat_time += delta\n    if eat_time >= 2.0:\n        state = State.SWIM\nState.SWIM:\n    if position.distance_to(POND) > 4:\n        go_to(POND)'],
      solution: 'extends CharacterBody2D\n\nenum State { WALK, EAT, SWIM }\nconst LEAVES := Vector2(300, 140)\nconst POND := Vector2(548, 250)\n@export var speed: float = 110.0\nvar state := State.WALK\nvar eat_time := 0.0\n\nfunc _physics_process(delta: float) -> void:\n\tmatch state:\n\t\tState.WALK:\n\t\t\tgo_to(LEAVES)\n\t\t\tif position.distance_to(LEAVES) < 4:\n\t\t\t\tstate = State.EAT\n\t\tState.EAT:\n\t\t\tvelocity = Vector2.ZERO\n\t\t\teat_time += delta\n\t\t\tif eat_time >= 2.0:\n\t\t\t\tstate = State.SWIM\n\t\tState.SWIM:\n\t\t\tif position.distance_to(POND) > 4:\n\t\t\t\tgo_to(POND)\n\nfunc go_to(target: Vector2) -> void:\n\tvelocity = position.direction_to(target) * speed\n\tmove_and_slide()\n',
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        return res([
          { ok: s.patchT > 0, text: s.patchT > 0 ? 'Kapibara doszła do liści.' : 'Kapibara nie doszła do liści.' },
          { ok: s.patchT >= 1.8, text: 'Czas przy liściach: ' + fmt(s.patchT) + ' s (potrzeba około 2 s).' },
          { ok: s.goal && s.patchT >= 1.8, text: s.goal ? 'Po jedzeniu kapibara poszła do stawu.' : 'Kapibara nie dotarła do stawu.' }
        ], [{ ok: s.goal && inEll(s.pos, POND) && s.vel.length() < 1, text: 'Dodatkowo: kapibara zostaje w stawie i się nie rusza.' }]);
      }
    }
  ];

  /* ===== PRAKTYKA: MECHANIKI GIER ===== */
  const g = (s) => s.replace(/^\n/, '').replace(/^( {4})+/gm, (m) => '\t'.repeat(m.length / 4));
  CATS.push({ id: 'gry', title: 'Praktyka: mechaniki gier', badge: 'Twórca gier', text: 'Życie, cooldown, przyspieszenie, granice, AI wroga, spawner, łupy i punkty — kod, który trafia do prawdziwych gier.' });
  const ARENA = { x: 120, y: 80, w: 400, h: 240 };
  function track(lesson, code, maxT) {
    const s = new Sim(lesson, code), dt = 1 / 60, n = Math.ceil(maxT / dt);
    const tr = { minY: s.pos.y, maxY: s.pos.y, speeds: [], legs: [], reachedB: false, backToA: false };
    let prev = s.pos;
    for (let i = 0; i < n && !s.err; i++) {
      s.step(dt);
      tr.speeds.push(prev.distance_to(s.pos) / dt); prev = s.pos;
      tr.minY = Math.min(tr.minY, s.pos.y); tr.maxY = Math.max(tr.maxY, s.pos.y);
    }
    return [s, tr];
  }
  lessons.push(
    {
      id: 'hp', cat: 'gry', tasks: ["Dodaj zmienną shield: obrażenia najpierw zbijają tarczę, dopiero potem hp.", "Dodaj invincible_time: przez 1 s po trafieniu take_damage() nic nie robi.", "Wypisz „Krytycznie!”, gdy hp spadnie poniżej 20% MAX_HP."], title: 'Życie i obrażenia', topics: 'hp, max(), min(), stan postaci',
      goal: 'Prawie każda gra ma punkty życia. Popraw take_damage(), żeby hp nie spadało poniżej 0, heal(), żeby nie przekraczało MAX_HP, i is_dead(), które mówi, czy postać przegrała.',
      concepts: [['MAX_HP', 'Stała z największą liczbą punktów życia. Łatwo ją potem zmienić w jednym miejscu.'], ['max(a, b)', 'Większa z dwóch liczb. max(hp - 30, 0) nigdy nie da wyniku poniżej zera.'], ['min(a, b)', 'Mniejsza z dwóch liczb. min(hp + 50, MAX_HP) pilnuje górnej granicy.']],
      example: 'hp = max(hp - amount, 0)',
      examples: [['Obrażenia z dolną granicą', 'hp = max(hp - amount, 0)'], ['To samo przez clamp()', 'hp = clamp(hp - amount, 0, MAX_HP)'], ['Reakcja na śmierć', g('\nif is_dead():\n    print("Koniec gry")\n    set_physics_process(false)')]],
      editable: ['take_damage', 'heal', 'is_dead'], maxT: 2, level: { start: [210, 250], goal: POND },
      starter: g(`
extends CharacterBody2D

const MAX_HP := 100
var hp := MAX_HP

# hp nie może spaść poniżej 0.
func take_damage(amount: int) -> int:
    hp -= amount
    return hp

# hp nie może przekroczyć MAX_HP.
func heal(amount: int) -> int:
    hp += amount
    return hp

# true, gdy hp spadło do zera.
func is_dead() -> bool:
    return false

func _ready() -> void:
    print("Start: ", hp, "/", MAX_HP, " HP")
`),
      hints: ['Po odjęciu obrażeń przytnij wynik do zera funkcją max(). Przy leczeniu przytnij go do MAX_HP funkcją min(). is_dead() to porównanie hp <= 0.', 'hp = max(hp - amount, 0)\nhp = min(hp + amount, MAX_HP)\nreturn hp <= 0'],
      solution: g(`
extends CharacterBody2D

const MAX_HP := 100
var hp := MAX_HP

func take_damage(amount: int) -> int:
    hp = max(hp - amount, 0)
    return hp

func heal(amount: int) -> int:
    hp = min(hp + amount, MAX_HP)
    return hp

func is_dead() -> bool:
    return hp <= 0

func _ready() -> void:
    print("Start: ", hp, "/", MAX_HP, " HP")
`),
      check(code) { return fnCheck(this, code, [['take_damage', [[[30], 70], [[100], 0]]], ['is_dead', [[[], true]]], ['heal', [[[50], 50]]], ['is_dead', [[[], false]]], ['heal', [[[80], 100]]]]); }
    },
    {
      id: 'pasek-zycia', cat: 'gry', tasks: ["Zrób pasek z kwadratów: \"■■■□□\".", "Dodaj kolor w tekście: poniżej 30% zwróć \"UWAGA \" + pasek.", "Napisz bar(value, max, width), który rysuje pasek o stałej szerokości 10 znaków dla dowolnego max."], title: 'Pasek życia w interfejsie', topics: 'String.repeat(), procenty, dzielenie float',
      goal: 'Gracz musi widzieć, ile ma życia. health_bar() ma zwrócić serduszka, np. 3 z 5 → „♥♥♥♡♡” (więcej niż max nie rysuj). hp_percent() ma zwrócić procent jako liczbę całkowitą, np. 3 z 5 → 60.',
      concepts: [['"ab".repeat(3)', 'Powtarza tekst: "ababab". Świetne do pasków i ikon.'], ['Dzielenie liczb całkowitych', 'W GDScript 3 / 5 daje 0, bo obie liczby są int. 100.0 * 3 / 5 daje 60.0.'], ['int()', 'Zamienia liczbę z kropką na całkowitą, obcinając ułamek: int(33.3) to 33.']],
      example: '$Label.text = "♥".repeat(hp)',
      examples: [['Serduszka w etykiecie', '$Label.text = "♥".repeat(hp)'], ['Pułapka dzielenia', g('\nprint(3 / 5)          # 0  — dwie liczby int\nprint(3.0 / 5)        # 0.6\nprint(100.0 * 3 / 5)  # 60.0')], ['Prawdziwy pasek w Godot', g('\n# Węzeł ProgressBar sam rysuje pasek:\n$ProgressBar.max_value = MAX_HP\n$ProgressBar.value = hp')]],
      editable: ['health_bar', 'hp_percent'], maxT: 2, level: { start: [210, 250], goal: POND },
      starter: g(`
extends CharacterBody2D

# 3 z 5 -> "♥♥♥♡♡"
func health_bar(hp: int, max_hp: int) -> String:
    return "♥".repeat(hp)

# 3 z 5 -> 60
func hp_percent(hp: int, max_hp: int) -> int:
    return hp / max_hp * 100

func _ready() -> void:
    print(health_bar(3, 5), "  ", hp_percent(3, 5), "%")
`),
      hints: ['Pełne serduszka to "♥".repeat(hp), puste to "♡".repeat(max_hp - hp). Najpierw przytnij hp do max_hp. W procentach zacznij od 100.0, żeby dzielenie nie było całkowite.', 'var h = min(hp, max_hp)\nreturn "♥".repeat(h) + "♡".repeat(max_hp - h)\n\nreturn int(100.0 * hp / max_hp)'],
      solution: g(`
extends CharacterBody2D

func health_bar(hp: int, max_hp: int) -> String:
    var h: int = clamp(hp, 0, max_hp)
    return "♥".repeat(h) + "♡".repeat(max_hp - h)

func hp_percent(hp: int, max_hp: int) -> int:
    return int(100.0 * hp / max_hp)

func _ready() -> void:
    print(health_bar(3, 5), "  ", hp_percent(3, 5), "%")
`),
      check(code) { return fnCheck(this, code, [['health_bar', [[[3, 5], '♥♥♥♡♡'], [[0, 3], '♡♡♡'], [[5, 5], '♥♥♥♥♥'], [[7, 5], '♥♥♥♥♥']]], ['hp_percent', [[[3, 5], 60], [[1, 3], 33], [[4, 4], 100]]]]); }
    },
    {
      id: 'cooldown', cat: 'gry', tasks: ["Wypisz, ile sekund zostało do kolejnego zrywu (z jednym miejscem po przecinku).", "Dodaj drugą umiejętność z innym cooldownem (np. skok co 0.8 s).", "Zrób ładunki: zryw można użyć 2 razy z rzędu, potem trzeba czekać."], title: 'Cooldown umiejętności', topics: 'odliczanie czasu, delta, blokada akcji',
      goal: 'Kapibara ma zryw (dash), ale teraz używa go w każdej klatce i wystrzeliwuje w płot. Dodaj cooldown: try_dash() zwraca true i ustawia cooldown na DASH_COOLDOWN tylko wtedy, gdy cooldown doszedł do zera. update(delta) odlicza czas.',
      concepts: [['Cooldown', 'Czas odnowienia: po użyciu akcji trzeba odczekać, zanim znowu zadziała. Tak działają strzały, skoki, czary.'], ['Odliczanie z delta', 'cooldown -= delta zmniejsza licznik o czas, który minął — tak samo przy 30 i 144 FPS.'], ['Strażnik na początku', 'if cooldown > 0: return false — kończy funkcję od razu, gdy akcja jest zablokowana.']],
      example: 'if cooldown > 0:\n\treturn false',
      examples: [['Odliczanie do zera', 'cooldown = max(cooldown - delta, 0.0)'], ['Blokada akcji', g('\nfunc try_shoot() -> bool:\n    if cooldown > 0:\n        return false\n    cooldown = 0.3\n    return true')], ['Z Timerem zamiast liczby', g('\n# $Cooldown to węzeł Timer z one_shot = true\nif $Cooldown.is_stopped():\n    shoot()\n    $Cooldown.start()')]],
      editable: ['update', 'try_dash'], maxT: 8, level: { start: [110, 250], goal: POND },
      starter: g(`
extends CharacterBody2D

const DASH_COOLDOWN := 1.5
const DASH_DISTANCE := 50.0
var cooldown := 0.0

# Odliczaj cooldown do zera.
func update(delta: float) -> void:
    pass

# true, gdy wolno użyć zrywu (i zablokuj go na DASH_COOLDOWN).
func try_dash() -> bool:
    return true

func _physics_process(delta: float) -> void:
    update(delta)
    velocity = Vector2.RIGHT * 40
    if try_dash():
        position.x += DASH_DISTANCE
        print("Zryw!")
    move_and_slide()
`),
      hints: ['update(): odejmij delta i przytnij do zera (max). try_dash(): jeśli cooldown > 0, zwróć false. W przeciwnym razie ustaw cooldown = DASH_COOLDOWN i zwróć true.', 'func update(delta):\n    cooldown = max(cooldown - delta, 0.0)\n\nfunc try_dash():\n    if cooldown > 0:\n        return false\n    cooldown = DASH_COOLDOWN\n    return true'],
      solution: g(`
extends CharacterBody2D

const DASH_COOLDOWN := 1.5
const DASH_DISTANCE := 50.0
var cooldown := 0.0

func update(delta: float) -> void:
    cooldown = max(cooldown - delta, 0.0)

func try_dash() -> bool:
    if cooldown > 0:
        return false
    cooldown = DASH_COOLDOWN
    return true

func _physics_process(delta: float) -> void:
    update(delta)
    velocity = Vector2.RIGHT * 40
    if try_dash():
        position.x += DASH_DISTANCE
        print("Zryw!")
    move_and_slide()
`),
      check(code) {
        return fnCheck(this, code, [['try_dash', [[[], true], [[], false]]], ['update', [[[1.0], null]]], ['try_dash', [[[], false]]], ['update', [[[0.6], null]]], ['try_dash', [[[], true]]]]);
      }
    },
    {
      id: 'przyspieszenie', cat: 'gry', tasks: ["Zmień ACCEL na 80 i na 2000. Jak zmienia się odczucie ruchu?", "Dodaj podłoże „lód”: przy x > 400 FRICTION spada do 60.", "Dodaj ruch w pionie z tym samym przyspieszeniem."], title: 'Przyspieszenie i hamowanie', topics: 'move_toward() na liczbach, bezwładność, game feel',
      goal: 'Kapibara rusza i staje w miejscu natychmiast, jak robot. Dodaj bezwładność: prędkość velocity.x ma rosnąć o ACCEL na sekundę przy ruszaniu i maleć o FRICTION przy hamowaniu przed stawem.',
      concepts: [['Game feel', 'Płynne ruszanie i hamowanie sprawia, że postać „czuje się” lepiej. To jedna z pierwszych rzeczy, które poprawia się w grach.'], ['move_toward(od, do, krok)', 'Zbliża liczbę do celu o najwyżej krok i nigdy go nie przeskakuje.'], ['ACCEL * delta', 'Zmiana prędkości w tej klatce. ACCEL = 300 znaczy: +300 px/s w ciągu sekundy.']],
      example: 'velocity.x = move_toward(velocity.x, MAX_SPEED, ACCEL * delta)',
      examples: [['Rozpędzanie', 'velocity.x = move_toward(velocity.x, MAX_SPEED, ACCEL * delta)'], ['Hamowanie po puszczeniu klawisza', g('\nif direction == 0:\n    velocity.x = move_toward(velocity.x, 0, FRICTION * delta)')], ['Lód i błoto', g('\n# Mniejsze tarcie = ślisko, większe = lepko\nconst ICE_FRICTION := 80.0\nconst MUD_FRICTION := 1200.0')]],
      editable: ['_physics_process'], maxT: 6, level: { start: [210, 250], goal: POND },
      starter: g(`
extends CharacterBody2D

const MAX_SPEED := 160.0
const ACCEL := 300.0
const FRICTION := 400.0
const POND := Vector2(548, 250)

func _physics_process(delta: float) -> void:
    var target_speed := MAX_SPEED
    if position.distance_to(POND) < 40:
        target_speed = 0.0
    # Teraz prędkość zmienia się skokowo:
    velocity.x = target_speed
    move_and_slide()
`),
      hints: ['Zamiast przypisywać target_speed od razu, zbliżaj do niego velocity.x funkcją move_toward(). Krok to ACCEL * delta przy rozpędzaniu, a FRICTION * delta przy hamowaniu.', 'var rate := ACCEL if target_speed > velocity.x else FRICTION\nvelocity.x = move_toward(velocity.x, target_speed, rate * delta)'],
      solution: g(`
extends CharacterBody2D

const MAX_SPEED := 160.0
const ACCEL := 300.0
const FRICTION := 400.0
const POND := Vector2(548, 250)

func _physics_process(delta: float) -> void:
    var target_speed := MAX_SPEED
    if position.distance_to(POND) < 40:
        target_speed = 0.0
    var rate := ACCEL if target_speed > velocity.x else FRICTION
    velocity.x = move_toward(velocity.x, target_speed, rate * delta)
    move_and_slide()
`),
      check(code) {
        const [s, tr] = track(this, code, this.maxT);
        if (s.err) return res([errItem(s)]);
        const early = tr.speeds.slice(0, 18).reduce((a, b) => a + b, 0) / 60;
        let jump = 0; for (let i = 1; i < tr.speeds.length; i++) jump = Math.max(jump, Math.abs(tr.speeds[i] - tr.speeds[i - 1]));
        const still = s.vel.length() < 1;
        return res([
          { ok: early < 30, text: 'Droga w pierwszych 0,3 s: ' + fmt(early) + ' px' + (early < 30 ? ' — kapibara rusza płynnie.' : ' — rusza od razu z pełną prędkością (powinno być mniej niż 30 px).') },
          { ok: jump < 30, text: 'Największa zmiana prędkości między klatkami: ' + fmt(jump) + ' px/s' + (jump < 30 ? '.' : ' — to skok. Prędkość powinna zmieniać się stopniowo.') },
          { ok: s.goal && still && inEll(s.pos, POND), text: s.goal ? (still ? 'Kapibara wyhamowała w stawie.' : 'Kapibara jest w stawie, ale się nie zatrzymała.') : 'Kapibara nie dotarła do stawu.' }
        ]);
      }
    },
    {
      id: 'granice', cat: 'gry', tasks: ["Zamiast zatrzymywania odbijaj kapibarę od krawędzi areny (zmień znak direction).", "Zrób zawijanie: wyjście z prawej strony = wejście z lewej.", "Zmniejsz arenę o 20 px z każdej strony tak, żeby postać nie wchodziła na krawędź (uwzględnij promień)."], title: 'Granice areny', topics: 'clamp(), ograniczanie pozycji, obszar gry',
      goal: 'Postać nie może wyjść poza arenę (przerywany prostokąt). Po każdym ruchu przytnij position.x do zakresu LEFT–RIGHT, a position.y do TOP–BOTTOM. Kapibara powinna dojść do rogu areny i tam zostać.',
      concepts: [['clamp(x, min, max)', 'Zwraca x, ale nie mniej niż min i nie więcej niż max.'], ['Arena', 'Obszar gry. Tak samo pilnuje się, żeby statek nie wyleciał poza ekran.'], ['position.x = ...', 'Można zmienić tylko jedną współrzędną wektora.']],
      example: 'position.x = clamp(position.x, LEFT, RIGHT)',
      examples: [['Przycinanie jednej osi', 'position.x = clamp(position.x, LEFT, RIGHT)'], ['Granice ekranu', g('\nvar screen := get_viewport_rect().size\nposition.x = clamp(position.x, 0, screen.x)')], ['Zawijanie jak w grach retro', g('\n# Wyjście z prawej = wejście z lewej\nif position.x > RIGHT:\n    position.x = LEFT')]],
      editable: ['_physics_process'], maxT: 5, level: { start: [320, 200], arena: ARENA },
      starter: g(`
extends CharacterBody2D

const LEFT := 120.0
const RIGHT := 520.0
const TOP := 80.0
const BOTTOM := 320.0
@export var speed: float = 150.0
var direction := Vector2(1, 0.5)

func _physics_process(delta: float) -> void:
    position += direction * speed * delta
    # Przytnij position.x i position.y do areny.
`),
      hints: ['Po linii z ruchem dopisz dwie linie: jedną dla x (LEFT, RIGHT) i jedną dla y (TOP, BOTTOM), obie z clamp().', 'position.x = clamp(position.x, LEFT, RIGHT)\nposition.y = clamp(position.y, TOP, BOTTOM)'],
      solution: g(`
extends CharacterBody2D

const LEFT := 120.0
const RIGHT := 520.0
const TOP := 80.0
const BOTTOM := 320.0
@export var speed: float = 150.0
var direction := Vector2(1, 0.5)

func _physics_process(delta: float) -> void:
    position += direction * speed * delta
    position.x = clamp(position.x, LEFT, RIGHT)
    position.y = clamp(position.y, TOP, BOTTOM)
`),
      check(code) {
        const [s, tr] = track(this, code, this.maxT);
        if (s.err) return res([errItem(s)]);
        const A = ARENA, inX = s.minX >= A.x - 0.5 && s.maxX <= A.x + A.w + 0.5, inY = tr.minY >= A.y - 0.5 && tr.maxY <= A.y + A.h + 0.5;
        return res([
          { ok: inX, text: inX ? 'W poziomie kapibara została w arenie.' : 'Kapibara wyszła w poziomie do x = ' + fmt(s.maxX) + ' (granica 520).' },
          { ok: inY, text: inY ? 'W pionie kapibara została w arenie.' : 'Kapibara wyszła w pionie do y = ' + fmt(tr.maxY) + ' (granica 320).' },
          { ok: s.maxX >= A.x + A.w - 1 && tr.maxY >= A.y + A.h - 1, text: 'Kapibara dotarła do rogu areny (520, 320).' }
        ]);
      }
    },
    {
      id: 'patrol', cat: 'gry', tasks: ["Dodaj trzeci punkt trasy i użyj tablicy ROUTE z indeksem.", "Niech strażnik stoi 1 s w każdym punkcie.", "Wypisz nazwę punktu, do którego strażnik właśnie doszedł."], title: 'Patrol strażnika', topics: 'AI wroga, punkty trasy, move_toward()',
      goal: 'Tak chodzą strażnicy i wrogowie w grach. Kapibara idzie do punktu B i staje. Gdy dojdzie do celu, zmień target na drugi punkt, żeby chodziła tam i z powrotem bez końca.',
      concepts: [['Punkt trasy (waypoint)', 'Miejsce, do którego postać idzie. Po dojściu wybiera następne.'], ['Porównanie wektorów', 'position == target działa, bo move_toward() ustawia pozycję dokładnie na celu.'], ['Wyrażenie warunkowe', 'target = A if target == B else B — przełącza między dwoma wartościami.']],
      example: 'if position == target:\n\ttarget = POINT_A if target == POINT_B else POINT_B',
      examples: [['Przełączanie celu', g('\nif position == target:\n    target = POINT_A if target == POINT_B else POINT_B')], ['Trasa z wielu punktów', g('\nconst ROUTE := [Vector2(100, 100), Vector2(400, 100), Vector2(400, 300)]\nvar i := 0\n...\nif position == ROUTE[i]:\n    i = (i + 1) % ROUTE.size()   # po ostatnim wraca do 0')], ['Postój w punkcie', g('\n# Strażnik rozgląda się 1 s, zanim ruszy dalej\nwait -= delta\nif wait > 0:\n    return')]],
      editable: ['_physics_process'], maxT: 12, level: { start: [150, 200], markers: [{ name: 'Punkt A', type: 'rest', x: 150, y: 200 }, { name: 'Punkt B', type: 'rest', x: 490, y: 200 }] },
      starter: g(`
extends CharacterBody2D

const POINT_A := Vector2(150, 200)
const POINT_B := Vector2(490, 200)
@export var speed: float = 120.0
var target := POINT_B

func _physics_process(delta: float) -> void:
    position = position.move_toward(target, speed * delta)
    # Po dojściu do celu zamień target na drugi punkt.
`),
      hints: ['Po ruchu sprawdź, czy position == target. Jeśli tak, ustaw target na ten punkt, którym target teraz nie jest.', 'if position == target:\n    if target == POINT_B:\n        target = POINT_A\n    else:\n        target = POINT_B'],
      solution: g(`
extends CharacterBody2D

const POINT_A := Vector2(150, 200)
const POINT_B := Vector2(490, 200)
@export var speed: float = 120.0
var target := POINT_B

func _physics_process(delta: float) -> void:
    position = position.move_toward(target, speed * delta)
    if position == target:
        target = POINT_A if target == POINT_B else POINT_B
`),
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        return res([
          { ok: s.maxX >= 489, text: s.maxX >= 489 ? 'Strażnik doszedł do punktu B.' : 'Strażnik nie doszedł do punktu B.' },
          { ok: s.turns >= 1, text: s.turns >= 1 ? 'Strażnik zawrócił w stronę punktu A.' : 'Strażnik nie zawrócił.' },
          { ok: s.turns >= 3, text: 'Liczba zawrotów w 12 s: ' + s.turns + ' (potrzeba co najmniej 3).' }
        ]);
      }
    },
    {
      id: 'ai-wroga', cat: 'gry', tasks: ["Dodaj stan \"flee\": wróg ucieka, gdy ma mniej niż 20% życia.", "Napisz enemy_velocity(state, from, to, speed), które dla \"patrol\" zwraca Vector2.ZERO, a dla \"chase\" prędkość pościgu.", "Zmień zasięg wykrycia na stałą DETECT_RANGE i przetestuj różne wartości."], title: 'AI wroga: patrol, pościg, atak', topics: 'decyzje zależne od odległości, direction_to()',
      goal: 'Wróg decyduje, co robić, po odległości od gracza: dalej niż 150 px — „patrol”, od 30 do 150 px — „chase”, bliżej niż 30 px — „attack”. Uzupełnij choose_state() i chase_velocity(), która zwraca prędkość w stronę gracza.',
      concepts: [['Zasięg wykrycia', 'Odległość, z której wróg „widzi” gracza. Zwykle mierzy się ją distance_to().'], ['Kolejność warunków', 'Sprawdzaj od najbliższego zasięgu albo od najdalszego, ale konsekwentnie — inaczej gałęzie się nakładają.'], ['direction_to()', 'from.direction_to(to) to wektor długości 1 w stronę celu. Pomnożony przez speed daje prędkość.']],
      example: 'var dist := position.distance_to(player.position)',
      examples: [['Odległość do gracza', 'var dist := position.distance_to(player.position)'], ['Pościg', 'velocity = position.direction_to(player.position) * speed'], ['Ucieczka', g('\n# Odwrócony kierunek = ucieczka (np. tchórzliwy wróg)\nvelocity = -position.direction_to(player.position) * speed')]],
      editable: ['choose_state', 'chase_velocity'], maxT: 2, level: { start: [210, 250], goal: POND },
      starter: g(`
extends CharacterBody2D

# > 150: "patrol", 30..150: "chase", < 30: "attack"
func choose_state(distance: float) -> String:
    if distance > 150:
        return "patrol"
    return "chase"

# Prędkość w stronę gracza o długości speed.
func chase_velocity(from: Vector2, to: Vector2, speed: float) -> Vector2:
    return Vector2.ZERO

func _ready() -> void:
    print("Gracz 20 px dalej: ", choose_state(20))
`),
      hints: ['Dodaj elif dla distance >= 30 (chase), a w else zwróć "attack". W chase_velocity() użyj from.direction_to(to) i pomnóż przez speed.', 'if distance > 150:\n    return "patrol"\nelif distance >= 30:\n    return "chase"\nreturn "attack"\n\nreturn from.direction_to(to) * speed'],
      solution: g(`
extends CharacterBody2D

func choose_state(distance: float) -> String:
    if distance > 150:
        return "patrol"
    elif distance >= 30:
        return "chase"
    return "attack"

func chase_velocity(from: Vector2, to: Vector2, speed: float) -> Vector2:
    return from.direction_to(to) * speed

func _ready() -> void:
    print("Gracz 20 px dalej: ", choose_state(20))
`),
      check(code) {
        return fnCheck(this, code, [['choose_state', [[[200], 'patrol'], [[150], 'chase'], [[30], 'chase'], [[29], 'attack'], [[5], 'attack']]], ['chase_velocity', [[[new Vec2(0, 0), new Vec2(10, 0), 50], new Vec2(50, 0)], [[new Vec2(100, 100), new Vec2(100, 40), 80], new Vec2(0, -80)]]]]);
      }
    },
    {
      id: 'spawner', cat: 'gry', tasks: ["Twórz liście w losowych miejscach (randf_range).", "Skracaj wait_time o 0.1 s po każdym liściu, ale nie poniżej 0.3 s.", "Twórz liście w dwóch rzędach: najpierw 5 na górze, potem 5 na dole."], title: 'Spawner: nowy obiekt co sekundę', topics: 'Timer + instantiate(), limit obiektów, stop()',
      goal: 'Tak pojawiają się monety, wrogowie i fale przeciwników. W _on_timer_timeout() twórz liść w punkcie x = 120 + spawned * 100, y = 120. Po 5 liściach zatrzymaj Timer.',
      concepts: [['Spawner', 'Obiekt, który co jakiś czas tworzy nowe instancje sceny.'], ['Limit', 'Bez limitu spawner tworzyłby obiekty w nieskończoność i gra by zwolniła.'], ['timer.stop()', 'Zatrzymuje zegar — timeout przestaje przychodzić.']],
      example: 'var leaf = LEAF.instantiate()\nget_parent().add_child(leaf)',
      examples: [['Tworzenie w miejscu', g('\nvar leaf = LEAF.instantiate()\nleaf.position = Vector2(120 + spawned * 100, 120)\nget_parent().add_child(leaf)')], ['Losowe miejsce', 'leaf.position = Vector2(randf_range(50, 590), randf_range(50, 350))'], ['Fale coraz szybciej', g('\nwave += 1\ntimer.wait_time = max(0.3, 2.0 - wave * 0.2)')]],
      editable: ['_on_timer_timeout'], maxT: 8, level: { start: [320, 320], timer: true, scene: 'res://leaf.tscn' },
      starter: g(`
extends CharacterBody2D

const LEAF := preload("res://leaf.tscn")
const MAX_LEAVES := 5
var spawned := 0
@onready var timer := $Timer

func _ready() -> void:
    timer.wait_time = 1.0
    timer.timeout.connect(_on_timer_timeout)
    timer.start()

func _on_timer_timeout() -> void:
    # 1. Utwórz liść w x = 120 + spawned * 100, y = 120.
    # 2. Zwiększ spawned.
    # 3. Po MAX_LEAVES zatrzymaj timer.
    print("tik, liści: ", spawned)
`),
      hints: ['Utwórz liść przez LEAF.instantiate(), ustaw position i dodaj go przez get_parent().add_child(). Potem spawned += 1 i jeśli spawned >= MAX_LEAVES, wywołaj timer.stop().', 'var leaf = LEAF.instantiate()\nleaf.position = Vector2(120 + spawned * 100, 120)\nget_parent().add_child(leaf)\nspawned += 1\nif spawned >= MAX_LEAVES:\n    timer.stop()'],
      solution: g(`
extends CharacterBody2D

const LEAF := preload("res://leaf.tscn")
const MAX_LEAVES := 5
var spawned := 0
@onready var timer := $Timer

func _ready() -> void:
    timer.wait_time = 1.0
    timer.timeout.connect(_on_timer_timeout)
    timer.start()

func _on_timer_timeout() -> void:
    var leaf = LEAF.instantiate()
    leaf.position = Vector2(120 + spawned * 100, 120)
    get_parent().add_child(leaf)
    spawned += 1
    if spawned >= MAX_LEAVES:
        timer.stop()
`),
      check(code) {
        const s = headless(this, code);
        if (s.err) return res([errItem(s)]);
        const n = s.spawned.length, xs = s.spawned.map(l => Math.round(l.pos.x)).join(', ');
        const pos = n === 5 && s.spawned.every((l, i) => Math.abs(l.pos.x - (120 + i * 100)) < 1 && Math.abs(l.pos.y - 120) < 1);
        return res([
          { ok: n > 0, text: n > 0 ? 'Spawner tworzy liście.' : 'Nie powstał żaden liść.' },
          { ok: n === 5, text: 'Po 8 s jest liści: ' + n + ' (powinno być dokładnie 5).' },
          { ok: pos, text: pos ? 'Liście stoją w rzędzie co 100 px.' : 'Pozycje x liści: ' + (xs || 'brak') + ' (powinno być 120, 220, 320, 420, 520 przy y = 120).' }
        ], [{ ok: !s.timer.running, text: 'Dodatkowo: Timer został zatrzymany.' }]);
      }
    },
    {
      id: 'lup', cat: 'gry', tasks: ["Dodaj rzadki łup „diament” z szansą 1% (przesuń pozostałe progi).", "Wylosuj 100 łupów w pętli i policz, ile wypadło każdego rodzaju.", "Przenieś szanse do słownika {\"trawa\": 60, \"melon\": 30, ...} i licz progi w pętli."], title: 'Losowanie łupów', topics: 'randf(), szanse procentowe, tabela łupów',
      goal: 'Gry losują nagrody z różnymi szansami. roll to losowa liczba od 0.0 do 1.0. pick_loot() ma zwrócić „trawa” z szansą 60%, „melon” 30% i „złota dynia” 10%. chance() zwraca true z szansą percent procent.',
      concepts: [['randf()', 'Losowa liczba od 0.0 do 1.0. Każda wartość jest równie prawdopodobna.'], ['Progi', 'roll < 0.6 zdarza się w 60% przypadków, 0.6 ≤ roll < 0.9 w 30%, reszta w 10%.'], ['Testowalność', 'Funkcja dostaje roll jako parametr, więc można ją sprawdzić bez losowania.']],
      example: 'if randf() < 0.25:\n\tprint("Trafienie krytyczne!")',
      examples: [['Szansa 25%', g('\nif randf() < 0.25:\n    print("Trafienie krytyczne!")')], ['Losowa liczba całkowita', 'var dmg := randi_range(5, 10)   # 5, 6, ..., 10'], ['Losowy element tablicy', 'var item = ["trawa", "melon", "dynia"].pick_random()']],
      editable: ['pick_loot', 'chance'], maxT: 2, level: { start: [210, 250], goal: POND },
      starter: g(`
extends CharacterBody2D

# 60%: "trawa", 30%: "melon", 10%: "złota dynia"
func pick_loot(roll: float) -> String:
    if roll < 0.6:
        return "trawa"
    return "melon"

# true z szansą percent (0-100) procent
func chance(roll: float, percent: float) -> bool:
    return false

func _ready() -> void:
    for i in range(5):
        print("Łup: ", pick_loot(randf()))
`),
      hints: ['Progi się sumują: trawa do 0.6, melon do 0.6 + 0.3 = 0.9, reszta to złota dynia. W chance() porównaj roll z percent / 100.0.', 'if roll < 0.6:\n    return "trawa"\nelif roll < 0.9:\n    return "melon"\nreturn "złota dynia"\n\nreturn roll < percent / 100.0'],
      solution: g(`
extends CharacterBody2D

func pick_loot(roll: float) -> String:
    if roll < 0.6:
        return "trawa"
    elif roll < 0.9:
        return "melon"
    return "złota dynia"

func chance(roll: float, percent: float) -> bool:
    return roll < percent / 100.0

func _ready() -> void:
    for i in range(5):
        print("Łup: ", pick_loot(randf()))
`),
      check(code) { return fnCheck(this, code, [['pick_loot', [[[0.0], 'trawa'], [[0.59], 'trawa'], [[0.6], 'melon'], [[0.89], 'melon'], [[0.9], 'złota dynia'], [[0.99], 'złota dynia']]], ['chance', [[[0.05, 10], true], [[0.1, 10], false], [[0.49, 50], true], [[0.5, 50], false]]]]); }
    },
    {
      id: 'combo', cat: 'gry', tasks: ["Ogranicz mnożnik do ×5.", "Dodaj combo_time: combo wygasa po 2 s bez trafienia.", "Wypisz „Nowy rekord!”, gdy submit_score() zwróci true."], title: 'Punkty, combo i rekord', topics: 'stan między wywołaniami, mnożnik, najlepszy wynik',
      goal: 'Każde trafienie z rzędu jest warte więcej: hit() zwiększa combo o 1 i dodaje 10 × combo punktów, a miss() zeruje combo. submit_score() zwraca true i zapamiętuje wynik tylko wtedy, gdy pobija rekord.',
      concepts: [['Combo', 'Licznik trafień z rzędu. Nagradza grę bez pomyłek.'], ['Stan w zmiennych', 'score, combo i best zostają między wywołaniami funkcji, bo są zmiennymi skryptu.'], ['Rekord', 'Porównaj z dotychczasowym najlepszym wynikiem i zapamiętaj tylko większy.']],
      example: 'combo += 1\nscore += 10 * combo',
      examples: [['Mnożnik combo', g('\ncombo += 1\nscore += 10 * combo')], ['Limit mnożnika', 'var multiplier: int = min(combo, 5)   # najwyżej ×5'], ['Rekord na zawsze', g('\n# W prawdziwej grze rekord zapisuje się do pliku:\nvar f := FileAccess.open("user://best.txt", FileAccess.WRITE)\nf.store_string(str(best))')]],
      editable: ['hit', 'miss', 'submit_score'], maxT: 2, level: { start: [210, 250], goal: POND },
      starter: g(`
extends CharacterBody2D

var score := 0
var combo := 0
var best := 0

# combo += 1, punkty += 10 * combo
func hit() -> int:
    score += 10
    return score

# Pudło zeruje combo.
func miss() -> void:
    pass

# true i zapamiętaj, gdy value > best.
func submit_score(value: int) -> bool:
    return false

func _ready() -> void:
    print("Gotowe do gry! Rekord: ", best)
`),
      hints: ['W hit() najpierw zwiększ combo, potem dodaj 10 * combo. W miss() ustaw combo = 0. W submit_score() porównaj value z best.', 'combo += 1\nscore += 10 * combo\nreturn score\n\ncombo = 0\n\nif value > best:\n    best = value\n    return true\nreturn false'],
      solution: g(`
extends CharacterBody2D

var score := 0
var combo := 0
var best := 0

func hit() -> int:
    combo += 1
    score += 10 * combo
    return score

func miss() -> void:
    combo = 0

func submit_score(value: int) -> bool:
    if value > best:
        best = value
        return true
    return false

func _ready() -> void:
    print("Gotowe do gry! Rekord: ", best)
`),
      check(code) {
        return fnCheck(this, code, [['hit', [[[], 10], [[], 30], [[], 60]]], ['miss', [[[], null]]], ['hit', [[[], 70]]], ['submit_score', [[[50], true], [[30], false], [[80], true], [[80], false]]]]);
      }
    }
  );

  // Kod startowy pokazuje temat lekcji, a przykłady są rozbudowane.
  const STARTERS = {
 "cykl": "extends CharacterBody2D\n\nvar ticks := 0\n\nfunc _ready() -> void:\n\tprint(\"Start! ticks = \", ticks)\n\n# Ta funkcja działa w każdej klatce, ok. 60 razy na sekundę.\n# delta to czas od poprzedniej klatki (ok. 0.016 s).\nfunc _process(delta: float) -> void:\n\t# Brakuje: zwiększ ticks o 1.\n\tif ticks == 60:\n\t\tprint(\"Minęła sekunda\")\n",
 "zmienne": "extends CharacterBody2D\n\nconst NAME := \"Kapi\"          # stała: nie zmienia się\nvar age: int = 2              # int: liczba całkowita\nvar is_hungry: bool = true    # bool: true albo false\n# float: liczba z kropką. @export pokazuje ją w Inspektorze.\n@export var speed: float = 0.0\n\nfunc _ready() -> void:\n\tprint(NAME, \" ma \", age, \" lata. Głodna? \", is_hungry)\n\tprint(NAME, \" idzie z prędkością \", speed)\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n",
 "operatory": "extends CharacterBody2D\n\n# Ile liści dostanie każdy przyjaciel?\n# Podpowiedź: / dzieli, int() odcina część po kropce.\nfunc per_friend(leaves: int, friends: int) -> int:\n\treturn 0\n\n# Ile liści zostanie po podziale?\n# Podpowiedź: % to reszta z dzielenia, 7 % 2 == 1.\nfunc leftover(leaves: int, friends: int) -> int:\n\treturn 0\n\nfunc _ready() -> void:\n\tprint(\"2 + 3 * 4 = \", 2 + 3 * 4)\n\tprint(\"(2 + 3) * 4 = \", (2 + 3) * 4)\n\tprint(\"Każdy dostaje: \", per_friend(17, 5))\n\tprint(\"Zostaje: \", leftover(17, 5))\n",
 "teksty": "extends CharacterBody2D\n\n# Zwróć napis w formacie: \"Kapi: 5 pkt\"\n# Sposób 1: name + \": \" + str(points) + \" pkt\"\n# Sposób 2: \"%s: %d pkt\" % [name, points]\nfunc score_text(name: String, points: int) -> String:\n\treturn name + \": \"\n\n# Zwróć tekst wielkimi literami z \"!\" na końcu.\n# Metody tekstu: to_upper(), to_lower(), length()\nfunc shout(text: String) -> String:\n\treturn text\n\nfunc _ready() -> void:\n\tprint(\"Słowo mniam ma liter: \", \"mniam\".length())\n\tprint(score_text(\"Kapi\", 5))\n\tprint(shout(\"mniam\"))\n",
 "if-else": "extends CharacterBody2D\n\n# poniżej 10: \"zimno\"\n# od 10 do 25: \"przyjemnie\"\n# powyżej 25: \"gorąco\"\nfunc weather_mood(temp: float) -> String:\n\tif temp < 10:\n\t\treturn \"zimno\"\n\t# Dopisz elif dla 10–25 i else dla upału.\n\treturn \"przyjemnie\"\n\nfunc _ready() -> void:\n\tprint(\"5 stopni: \", weather_mood(5))\n\tprint(\"18 stopni: \", weather_mood(18))\n\tprint(\"30 stopni: \", weather_mood(30))\n",
 "logika": "extends CharacterBody2D\n\n# co najmniej 18 stopni i nie pada\n# and: muszą być spełnione oba warunki\n# not: odwraca true na false\nfunc can_swim(temp: float, raining: bool) -> bool:\n\treturn temp >= 18\n\n# mniej niż 20 energii albo noc\n# or: wystarczy jeden z warunków\nfunc should_rest(energy: int, night: bool) -> bool:\n\treturn energy < 20\n\nfunc _ready() -> void:\n\tprint(\"Pływamy w deszczu? \", can_swim(22, true))\n\tprint(\"Odpoczynek w nocy? \", should_rest(50, true))\n",
 "warunki": "extends CharacterBody2D\n\n@export var speed: float = 100.0\n\nfunc _physics_process(delta: float) -> void:\n\t# true, gdy promień trafia w kamień\n\tvar blocked: bool = $RayCast2D.is_colliding()\n\t# if blocked: idź w górę (Vector2.UP)\n\t# else: idź w prawo\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n",
 "enum": "extends CharacterBody2D\n\nenum Mood { SLEEPY, HUNGRY, HAPPY }\n\n# energia < 30: SLEEPY, jedzenie < 2: HUNGRY\n# inaczej: HAPPY\nfunc mood_for(energy: int, food: int) -> Mood:\n\t# Dopisz warunek dla SLEEPY.\n\tif food < 2:\n\t\treturn Mood.HUNGRY\n\treturn Mood.HAPPY\n\nfunc _ready() -> void:\n\tprint(\"Wszystkie nastroje: \", Mood.keys())\n\tvar m := mood_for(20, 5)\n\tprint(\"Nastrój: \", Mood.keys()[m])\n",
 "for": "extends CharacterBody2D\n\n# dzień 1: 1 liść, dzień 2: 2 liście...\nfunc total_leaves(days: int) -> int:\n\tvar total := 0\n\tfor day in range(1, days + 1):\n\t\tprint(\"dzień \", day)\n\t\t# Dodaj day do total.\n\treturn total\n\nfunc _ready() -> void:\n\tprint(\"Przez 3 dni: \", total_leaves(3))\n",
 "while": "extends CharacterBody2D\n\n# Na ile pełnych dni starczy jedzenia?\nfunc days_of_food(food: int, eat_per_day: int) -> int:\n\tvar days := 0\n\twhile food >= eat_per_day:\n\t\tfood -= eat_per_day\n\t\t# Brakuje: policz ten dzień.\n\treturn days\n\nfunc _ready() -> void:\n\tprint(\"Dni: \", days_of_food(10, 3))\n",
 "funkcje": "extends CharacterBody2D\n\n@export var speed: float = 120.0\nconst POND := Vector2(548, 250)\n\n# Funkcja z parametrem i typem wyniku.\nfunc double(x: float) -> float:\n\treturn x * 2\n\n# Zwróć kierunek od position do target.\n# (target - position) daje strzałkę do celu,\n# normalized() skraca ją do długości 1.\nfunc direction_to_point(target: Vector2) -> Vector2:\n\treturn Vector2.ZERO\n\nfunc _ready() -> void:\n\tprint(\"double(21) = \", double(21))\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = direction_to_point(POND) * speed\n\tmove_and_slide()\n",
 "tablice": "extends CharacterBody2D\n\n# Suma wszystkich wag.\nfunc total_weight(weights: Array) -> float:\n\tvar total := 0.0\n\tfor w in weights:\n\t\tpass  # Dodaj w do total.\n\treturn total\n\n# Największa waga w tablicy.\nfunc heaviest(weights: Array) -> float:\n\tvar best = weights[0]\n\t# Porównaj każdy element z best.\n\treturn best\n\nfunc _ready() -> void:\n\tvar melons := [1.5, 2.0, 0.5]\n\tprint(\"Pierwszy: \", melons[0], \", liczba: \", melons.size())\n\tprint(\"Razem: \", total_weight(melons))\n\tprint(\"Najcięższy: \", heaviest(melons))\n",
 "slowniki": "extends CharacterBody2D\n\nconst MENU := {\"trawa\": 2, \"melon\": 30, \"dynia\": 25}\n\n# Suma kalorii; nieznane jedzenie = 0.\nfunc calories(meal: Array) -> int:\n\tvar sum := 0\n\tfor item in meal:\n\t\t# MENU[item] — błąd przy nieznanym kluczu,\n\t\t# MENU.get(item, 0) — zwróci 0.\n\t\tpass\n\treturn sum\n\nfunc _ready() -> void:\n\tprint(\"Melon: \", MENU[\"melon\"], \" kcal\")\n\tprint(\"Jest marchew? \", MENU.has(\"marchew\"))\n\tprint(calories([\"trawa\", \"melon\"]))\n",
 "ruch": "extends CharacterBody2D\n\n@export var speed: float = 150.0\n\nfunc _physics_process(delta: float) -> void:\n\t# 3 px na klatkę: przy 144 FPS za szybko!\n\t# Sposób z delta: position.x += speed * delta\n\t# Sposób z fizyką: velocity + move_and_slide()\n\tposition.x += 3\n",
 "odbijanie": "extends CharacterBody2D\n\n@export var speed: float = 160.0\nvar direction := 1.0   # 1 = w prawo, -1 = w lewo\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2(direction * speed, 0)\n\tmove_and_slide()\n\tif is_on_wall():\n\t\tpass  # Zawróć: zmień znak direction.\n",
 "sygnaly": "extends CharacterBody2D\n\n@export var speed: float = 90.0\nvar eating := false\n\nfunc _ready() -> void:\n\tvar zone = $FeedingZone\n\t# Wzór: węzeł.sygnał.connect(funkcja)\n\t# Podłącz zone.body_entered do funkcji poniżej.\n\nfunc _on_feeding_zone_body_entered(body: Node2D) -> void:\n\tprint(\"Mniam! Świeża koniczyna.\")\n\teating = true\n\nfunc _physics_process(delta: float) -> void:\n\tif eating:\n\t\tvelocity = Vector2.ZERO\n\telse:\n\t\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n",
 "wlasny-sygnal": "extends CharacterBody2D\n\nsignal leaf_eaten(count)\n\n@export var speed: float = 100.0\nvar eaten := 0\nvar heard: Array = []\n\nfunc _ready() -> void:\n\tleaf_eaten.connect(_on_leaf_eaten)\n\n# Godot wywołuje to po zjedzeniu liścia.\nfunc _on_leaf_collected() -> void:\n\teaten += 1\n\t# Wyemituj: leaf_eaten.emit(...)\n\nfunc _on_leaf_eaten(count: int) -> void:\n\theard.append(count)\n\tprint(\"Zjedzone liście: \", count)\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n",
 "timer": "extends CharacterBody2D\n\nvar naps := 0\n@onready var timer := $Timer\n\nfunc _ready() -> void:\n\ttimer.wait_time = 2.0   # Za rzadko! Ma być 0.5 s.\n\ttimer.timeout.connect(_on_timer_timeout)\n\t# Brakuje: uruchom zegar.\n\nfunc _on_timer_timeout() -> void:\n\tnaps += 1\n\tprint(\"Drzemka nr \", naps)\n",
 "sprite": "extends CharacterBody2D\n\n@export var speed: float = 90.0\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.LEFT * speed\n\tmove_and_slide()\n\t# Idzie w lewo, a patrzy w prawo!\n\t# flip_h = true odbija obrazek w poziomie.\n\t$Sprite2D.flip_h = false\n",
 "autoload": "extends CharacterBody2D\n\nconst NAME := \"Kapi\"\n@export var speed: float = 110.0\n\n# Wywoływana, gdy kapibara wejdzie do stawu.\nfunc _on_pond_body_entered(body: Node2D) -> void:\n\tprint(\"Plusk! Wizyt do tej pory: \", Global.visits)\n\t# Zwiększ Global.visits o 1,\n\t# zapisz NAME w Global.last_visitor.\n\nfunc _physics_process(delta: float) -> void:\n\tvelocity = Vector2.RIGHT * speed\n\tmove_and_slide()\n"
};
  const EXAMPLES = {
 "witaj": [
  [
   "Węzeł gotowy w scenie",
   "func _ready() -> void:\n\tprint(\"Węzeł jest gotowy!\")\n"
  ],
  [
   "Skrypt rozszerza typ węzła",
   "extends CharacterBody2D\n# Ten skrypt dostaje wszystko, co umie\n# CharacterBody2D: velocity, move_and_slide()...\n"
  ]
 ],
 "skrypt": [
  [
   "Kilka linii po kolei",
   "print(\"Linia pierwsza\")\nprint(\"Linia druga\")\n"
  ],
  [
   "print() łączy wartości",
   "print(\"Mam \", 3, \" liście i \", 2.5, \" kg\")\n"
  ],
  [
   "Komentarz",
   "# Wszystko po # Godot pomija.\nprint(\"To się wykona\")  # a to nie\n"
  ]
 ],
 "cykl": [
  [
   "Licznik klatek",
   "func _process(delta: float) -> void:\n\tcounter += 1\n"
  ],
  [
   "Sumowanie czasu",
   "var time := 0.0\n\nfunc _process(delta: float) -> void:\n\ttime += delta   # po sekundzie time ≈ 1.0\n"
  ],
  [
   "Kolejność wywołań",
   "# 1. _ready()            — raz, na starcie\n# 2. _process(delta)     — co klatkę obrazu\n# 3. _physics_process()  — co krok fizyki\n"
  ]
 ],
 "zmienne": [
  [
   "Eksport i stała",
   "@export var speed: float = 100.0\nconst NAME := \"Kapi\"\n"
  ],
  [
   "Cztery podstawowe typy",
   "var lives: int = 3\nvar speed: float = 2.5\nvar alive: bool = true\nvar name: String = \"Kapi\"\n"
  ],
  [
   "Wnioskowanie typu :=",
   "var score := 0      # Godot sam wie, że to int\nscore = \"dużo\"      # błąd! int nie przyjmie tekstu\n"
  ]
 ],
 "operatory": [
  [
   "Dzielenie całkowite i reszta",
   "var cale := int(7 / 2)   # 3\nvar reszta := 7 % 2      # 1\n"
  ],
  [
   "Skróty przypisania",
   "hp -= 10    # hp = hp - 10\nscore *= 2  # score = score * 2\n"
  ],
  [
   "Czy liczba jest parzysta?",
   "if n % 2 == 0:\n\tprint(n, \" jest parzysta\")\n"
  ]
 ],
 "teksty": [
  [
   "Łączenie i formatowanie",
   "var t := \"Mam \" + str(3) + \" liście\"\nvar u := \"%s ma %d lat\" % [\"Kapi\", 2]\n"
  ],
  [
   "Liczba z miejscami po przecinku",
   "print(\"Waga: %.1f kg\" % 2.345)   # Waga: 2.3 kg\n"
  ],
  [
   "Metody tekstu",
   "var s := \"Kapibara\"\nprint(s.length())      # 8\nprint(s.to_upper())    # KAPIBARA\nprint(s.left(4))       # Kapi\n"
  ]
 ],
 "if-else": [
  [
   "Trzy gałęzie",
   "if hunger > 50:\n\treturn \"głodna\"\nelif hunger > 20:\n\treturn \"w sam raz\"\nelse:\n\treturn \"najedzona\"\n"
  ],
  [
   "Porównania",
   "print(5 > 3)      # true\nprint(5 == 5.0)   # true\nprint(\"a\" != \"b\") # true\n"
  ],
  [
   "Wyrażenie warunkowe w jednej linii",
   "var label := \"dzień\" if hour < 20 else \"noc\"\n"
  ]
 ],
 "logika": [
  [
   "and + not",
   "return is_day and not is_hungry\n"
  ],
  [
   "or",
   "if hp <= 0 or fell_into_water:\n\tprint(\"Koniec gry\")\n"
  ],
  [
   "Tabela and",
   "# true  and true  -> true\n# true  and false -> false\n# false or  true  -> true\n# not true        -> false\n"
  ]
 ],
 "warunki": [
  [
   "if / else w grze",
   "if hungry:\n\tprint(\"Szukam trawy\")\nelse:\n\tprint(\"Odpoczywam\")\n"
  ],
  [
   "Pytanie węzła-czujnika",
   "if $RayCast2D.is_colliding():\n\tprint(\"Coś jest przede mną\")\n"
  ],
  [
   "Kierunek zależny od warunku",
   "var dir := Vector2.UP if blocked else Vector2.RIGHT\nvelocity = dir * speed\n"
  ]
 ],
 "match": [
  [
   "Kilka wzorców w jednej gałęzi",
   "match day:\n\t\"sobota\", \"niedziela\":\n\t\tprint(\"Weekend\")\n\t_:\n\t\tprint(\"Szkoła\")\n"
  ],
  [
   "match na liczbach",
   "match lives:\n\t0:\n\t\tprint(\"Koniec gry\")\n\t1:\n\t\tprint(\"Ostatnie życie!\")\n\t_:\n\t\tprint(\"Grasz dalej\")\n"
  ]
 ],
 "enum": [
  [
   "Nazwane stałe",
   "enum Weather { SUN, RAIN }\nvar now := Weather.RAIN\n"
  ],
  [
   "enum + match",
   "match now:\n\tWeather.SUN:\n\t\tprint(\"Do stawu!\")\n\tWeather.RAIN:\n\t\tprint(\"Pod wierzbę\")\n"
  ],
  [
   "Pod spodem to liczby",
   "print(Weather.SUN)    # 0\nprint(Weather.RAIN)   # 1\nprint(Weather.keys()) # [\"SUN\", \"RAIN\"]\n"
  ]
 ],
 "for": [
  [
   "range(od, do)",
   "for i in range(1, 4):\n\tprint(i)   # 1, 2, 3\n"
  ],
  [
   "range(n) zaczyna od 0",
   "for i in range(3):\n\tprint(i)   # 0, 1, 2\n"
  ],
  [
   "Co drugi krok",
   "for x in range(0, 10, 2):\n\tprint(x)   # 0, 2, 4, 6, 8\n"
  ]
 ],
 "while": [
  [
   "Pętla z warunkiem",
   "while energy > 0:\n\tenergy -= 10\n\tsteps += 1\n"
  ],
  [
   "break kończy pętlę",
   "while true:\n\tn += 1\n\tif n * n > 50:\n\t\tbreak\n"
  ],
  [
   "Uwaga na pętlę bez końca",
   "# Gdy warunek nigdy nie stanie się false,\n# gra się zawiesi. Zawsze coś zmieniaj w pętli!\n"
  ]
 ],
 "funkcje": [
  [
   "Parametr i wynik",
   "func double(x: float) -> float:\n\treturn x * 2\n"
  ],
  [
   "Kilka parametrów",
   "func area(w: float, h: float) -> float:\n\treturn w * h\n\nprint(area(3, 4))   # 12\n"
  ],
  [
   "Funkcja bez wyniku",
   "func say(text: String) -> void:\n\tprint(\"Kapi mówi: \", text)\n"
  ]
 ],
 "tablice": [
  [
   "Indeksy i rozmiar",
   "var fruits := [\"jabłko\", \"melon\"]\nprint(fruits[0], fruits.size())\n"
  ],
  [
   "Dodawanie i sprawdzanie",
   "fruits.append(\"dynia\")\nprint(fruits.has(\"melon\"))   # true\nprint(fruits[-1])            # dynia\n"
  ],
  [
   "Pętla po tablicy",
   "for f in fruits:\n\tprint(\"Lubię: \", f)\n"
  ]
 ],
 "slowniki": [
  [
   "Klucz → wartość",
   "var ages := {\"Kapi\": 2, \"Bara\": 4}\nprint(ages.get(\"Kapi\", 0))\n"
  ],
  [
   "Zmiana i dodanie",
   "ages[\"Kapi\"] = 3\nages[\"Nowa\"] = 1\nprint(ages.size())   # 3\n"
  ],
  [
   "Pętla po kluczach",
   "for name in ages:\n\tprint(name, \" ma \", ages[name], \" lat\")\n"
  ]
 ],
 "petle": [
  [
   "Pętla po tablicy",
   "for fruit in [\"jabłko\", \"gruszka\"]:\n\tprint(fruit)\n"
  ],
  [
   "Filtrowanie",
   "for m in MARKERS:\n\tif m[\"type\"] == \"ants\":\n\t\tprint(\"Omijam: \", m[\"name\"])\n"
  ]
 ],
 "wektory": [
  [
   "Przesunięcie",
   "position += Vector2(10, -20)  # w prawo i w górę\n"
  ],
  [
   "Gotowe kierunki",
   "Vector2.RIGHT   # (1, 0)\nVector2.LEFT    # (-1, 0)\nVector2.UP      # (0, -1)\nVector2.DOWN    # (0, 1)\n"
  ],
  [
   "Długość i odległość",
   "var v := Vector2(3, 4)\nprint(v.length())                 # 5\nprint(position.distance_to(target))\n"
  ]
 ],
 "ruch": [
  [
   "Ruch z delta",
   "position.x += speed * delta\n"
  ],
  [
   "Ruch z fizyką",
   "velocity = Vector2.RIGHT * speed\nmove_and_slide()   # delta jest liczona za Ciebie\n"
  ],
  [
   "Dlaczego delta?",
   "# 60 FPS:  delta ≈ 0.016 → 150 * 0.016 = 2.5 px\n# 144 FPS: delta ≈ 0.007 → 150 * 0.007 = 1.0 px\n# Po sekundzie zawsze 150 px.\n"
  ]
 ],
 "wejscie": [
  [
   "Jedna akcja",
   "if Input.is_action_pressed(\"move_up\"):\n\tdirection.y -= 1.0\n"
  ],
  [
   "Wszystko w jednej linii",
   "var dir := Input.get_vector(\"move_left\", \"move_right\", \"move_up\", \"move_down\")\nvelocity = dir * speed\n"
  ],
  [
   "Po co normalized()?",
   "# Ukos (1, 1) ma długość 1.41 — kapibara\n# szłaby po skosie szybciej. normalized() to naprawia.\n"
  ]
 ],
 "move-toward": [
  [
   "Krok o najwyżej N pikseli",
   "position = position.move_toward(target, speed * delta)\n"
  ],
  [
   "Czy już na miejscu?",
   "if position.distance_to(target) < 1:\n\tprint(\"Jestem!\")\n"
  ],
  [
   "Płynna liczba",
   "hp = move_toward(hp, 100, 5)   # działa też na liczbach\n"
  ]
 ],
 "odbijanie": [
  [
   "Zmiana kierunku",
   "if is_on_wall():\n\tdirection *= -1\n"
  ],
  [
   "Inne sprawdzenia",
   "is_on_floor()     # stoi na ziemi?\nis_on_ceiling()   # uderzył w sufit?\n"
  ],
  [
   "Odbicie wektora",
   "velocity.x = -velocity.x\n"
  ]
 ],
 "sygnaly": [
  [
   "Podłączenie w kodzie",
   "$Button.pressed.connect(_on_button_pressed)\n"
  ],
  [
   "Sygnał z argumentem",
   "$Area2D.body_entered.connect(_on_body_entered)\n\nfunc _on_body_entered(body: Node2D) -> void:\n\tprint(body.name, \" wszedł do strefy\")\n"
  ],
  [
   "Sygnały Area2D",
   "# body_entered(body)  — ktoś wszedł\n# body_exited(body)   — ktoś wyszedł\n"
  ]
 ],
 "wlasny-sygnal": [
  [
   "Deklaracja i emisja",
   "signal health_changed(value)\n...\nhealth_changed.emit(hp)\n"
  ],
  [
   "Kto słucha?",
   "func _ready() -> void:\n\thealth_changed.connect(_on_health_changed)\n\nfunc _on_health_changed(value) -> void:\n\t$Label.text = \"HP: %d\" % value\n"
  ]
 ],
 "timer": [
  [
   "Podłączenie i start",
   "@onready var timer := $Timer\ntimer.timeout.connect(_on_tick)\ntimer.start()\n"
  ],
  [
   "Jednorazowo",
   "timer.one_shot = true   # timeout tylko raz\ntimer.start(3.0)        # za 3 sekundy\n"
  ],
  [
   "Zatrzymanie",
   "if naps >= 5:\n\ttimer.stop()\n"
  ]
 ],
 "sprite": [
  [
   "Dostęp do dziecka",
   "$Sprite2D.visible = false\nget_node(\"Sprite2D\").flip_h = true\n"
  ],
  [
   "Kierunek patrzenia",
   "$Sprite2D.flip_h = velocity.x < 0\n"
  ],
  [
   "Inne właściwości",
   "$Sprite2D.modulate = Color.RED   # zabarwienie\n$Sprite2D.scale = Vector2(2, 2)  # powiększenie\n"
  ]
 ],
 "instancje": [
  [
   "Wczytaj, utwórz, dodaj",
   "var enemy = ENEMY.instantiate()\nenemy.position = Vector2(100, 50)\nget_parent().add_child(enemy)\n"
  ],
  [
   "Pozycje w pętli",
   "for i in range(3):\n\tprint(Vector2(100 + i * 50, 200))\n# (100, 200), (150, 200), (200, 200)\n"
  ],
  [
   "Usuwanie węzła",
   "leaf.queue_free()   # zniknie po tej klatce\n"
  ]
 ],
 "grupy": [
  [
   "Wszystkie węzły z grupy",
   "for enemy in get_tree().get_nodes_in_group(\"enemies\"):\n\tprint(enemy.position)\n"
  ],
  [
   "Szukanie minimum",
   "var best = items[0]\nfor it in items:\n\tif it.price < best.price:\n\t\tbest = it\n"
  ],
  [
   "Dodawanie do grupy w kodzie",
   "add_to_group(\"food\")\nprint(is_in_group(\"food\"))   # true\n"
  ]
 ],
 "label": [
  [
   "Tekst z liczbą",
   "$Label.text = \"Punkty: %d\" % score\n"
  ],
  [
   "Albo przez str()",
   "$Label.text = \"Życia: \" + str(lives)\n"
  ],
  [
   "Aktualizuj, gdy coś się zmieni",
   "func add_point() -> void:\n\tscore += 1\n\t$Label.text = \"Punkty: %d\" % score\n"
  ]
 ],
 "autoload": [
  [
   "Wspólne dane",
   "Global.score += 10\nprint(Global.player_name)\n"
  ],
  [
   "Plik global.gd",
   "# Project Settings → Autoload → global.gd jako \"Global\"\nextends Node\nvar score := 0\nvar player_name := \"Kapi\"\n"
  ]
 ],
 "projekt": [
  [
   "Przejście między stanami",
   "match state:\n\tState.IDLE:\n\t\tif see_player:\n\t\t\tstate = State.CHASE\n"
  ],
  [
   "Licznik czasu w stanie",
   "State.REST:\n\trest_time += delta\n\tif rest_time > 3.0:\n\t\tstate = State.WALK\n"
  ],
  [
   "Diagram stanów",
   "# WALK --(przy liściach)--> EAT\n# EAT  --(po 2 s)--------> SWIM\n# SWIM --(w stawie)-------> zostaje\n"
  ]
 ]
};
  const TASKS = {
 "witaj": [
  "Zmień tekst w print() na zdanie o sobie i uruchom scenę.",
  "Dodaj drugi print() i sprawdź w panelu Wyjście, w jakiej kolejności się pojawiają.",
  "Otwórz zakładkę Scena i wypisz w print() nazwy dwóch węzłów-dzieci Kapibary."
 ],
 "skrypt": [
  "Niech kapibara przedstawi się w trzech liniach: imię, wiek, ulubione jedzenie.",
  "Wypisz w jednym print() tekst i liczbę, np. print(\"Mam \", 2, \" lata\").",
  "Dopisz komentarz # nad każdą linią, wyjaśniający, co ona robi."
 ],
 "cykl": [
  "Wypisz „Minęły 2 sekundy”, gdy ticks dojdzie do 120.",
  "Dodaj zmienną time := 0.0 i zwiększaj ją o delta. Wypisz ją, gdy ticks == 60.",
  "Wypisz co 30 klatek słowo „tik” (podpowiedź: ticks % 30 == 0)."
 ],
 "zmienne": [
  "Dodaj stałą FAVORITE := \"melon\" i wypisz ją w _ready().",
  "Ustaw speed na 60, potem na 150. Porównaj czas dojścia na pasku statusu.",
  "Spróbuj przypisać tekst do speed i przeczytaj komunikat błędu."
 ],
 "operatory": [
  "Napisz funkcję area(w, h), która zwraca pole prostokąta.",
  "Sprawdź w print(), ile to 17 / 5, a ile 17.0 / 5. Czym się różnią?",
  "Napisz is_even(n), która zwraca true dla liczb parzystych."
 ],
 "teksty": [
  "Napisz greet(name), która zwraca „Cześć, Kapi!” dla name = \"Kapi\".",
  "Wypisz wagę 2.345 kg z jednym miejscem po przecinku (%.1f).",
  "Napisz initials(\"Kapi Bara\"), która zwraca „KB”."
 ],
 "if-else": [
  "Dodaj czwarty przedział: poniżej 0°C zwróć „mróz”.",
  "Napisz grade(points): 90+ to „celujący”, 75+ „dobry”, reszta „ćwicz dalej”.",
  "Zapisz weather_mood() wyrażeniem warunkowym w jednej linii dla dwóch przypadków."
 ],
 "logika": [
  "Napisz can_play(day, raining): zabawa w weekend albo gdy nie pada.",
  "Wypisz tabelę: wszystkie 4 kombinacje true/false dla and.",
  "Napisz is_teen(age): wiek od 13 do 19 włącznie."
 ],
 "warunki": [
  "Gdy droga jest zablokowana, wypisz raz „Kamień!” (użyj zmiennej-flagi).",
  "Zamiast w górę omijaj kamienie w dół. Czy kapibara dalej dochodzi do stawu?",
  "Zmniejsz speed, gdy przed kapibarą jest kamień."
 ],
 "match": [
  "Dodaj „marchew” za 2 punkty.",
  "Napisz day_type(n) z match: 6 i 7 to „weekend”, reszta „szkoła”.",
  "Zlicz punkty za tablicę [\"trawa\", \"melon\", \"kamień\"] używając food_points()."
 ],
 "enum": [
  "Dodaj nastrój PLAYFUL dla energii powyżej 90.",
  "Napisz mood_text(m) z match, które zwraca opis po polsku.",
  "Wypisz w pętli wszystkie nazwy z Mood.keys()."
 ],
 "for": [
  "Policz liście przez 10 dni. Ile wyszło?",
  "Wypisz tabliczkę mnożenia przez 7 (od 7 do 70).",
  "Policz sumę tylko parzystych dni od 1 do 10."
 ],
 "while": [
  "Policz, po ilu dniach zostanie mniej niż 5 liści, jeśli codziennie znika połowa.",
  "Napisz pętlę, która szuka pierwszej liczby, której kwadrat przekracza 200.",
  "Celowo zrób pętlę bez końca i przeczytaj komunikat o limicie."
 ],
 "funkcje": [
  "Napisz triple(x) i wypisz triple(7).",
  "Napisz distance(a, b), która zwraca odległość między dwoma punktami Vector2.",
  "Zatrzymaj kapibarę 4 px przed stawem, korzystając z własnej funkcji is_close()."
 ],
 "tablice": [
  "Napisz lightest(weights), która zwraca najmniejszą wagę.",
  "Napisz average(weights) — średnią wagę melonów.",
  "Policz, ile melonów waży więcej niż 1 kg."
 ],
 "slowniki": [
  "Dodaj do MENU „marchew”: 4 i policz kalorie posiłku z marchwią.",
  "Wypisz wszystkie pozycje MENU w formacie „trawa: 2 kcal”.",
  "Znajdź jedzenie z największą liczbą kalorii."
 ],
 "petle": [
  "Wypisz, ile jest miejsc typu \"rest\", a ile \"ants\".",
  "Odwiedź miejsca odpoczynku w odwrotnej kolejności (reverse()).",
  "Wypisz nazwę miejsca, do którego kapibara właśnie dotarła."
 ],
 "wektory": [
  "Przesuń kapibarę w dwóch krokach zamiast jednego. Czy wynik jest ten sam?",
  "Wypisz długość wektora Vector2(400, -50) metodą length().",
  "Przesuń kapibarę o 3 * Vector2.RIGHT * 100 i sprawdź, gdzie stanęła."
 ],
 "ruch": [
  "Niech kapibara idzie po skosie w dół i w prawo.",
  "Przyspieszaj: zwiększaj speed o 20 * delta w każdej klatce.",
  "Zatrzymaj kapibarę, gdy position.x przekroczy 400."
 ],
 "wejscie": [
  "Dodaj „sprint”: gdy jednocześnie wciśnięte są move_right i move_up, speed rośnie o 50%.",
  "Przepisz sterowanie na Input.get_vector().",
  "Wypisz kierunek tylko wtedy, gdy się zmienił."
 ],
 "move-toward": [
  "Zmień flagę na inny punkt (np. Vector2(200, 300)) i sprawdź ruch.",
  "Wypisz „Jestem przy fladze!” jeden raz, gdy kapibara dojdzie.",
  "Po dojściu do flagi niech kapibara wróci na start."
 ],
 "odbijanie": [
  "Policz odbicia i wypisz liczbę po każdym uderzeniu.",
  "Przy każdym odbiciu zwiększ speed o 10%.",
  "Zatrzymaj kapibarę po 5 odbiciach."
 ],
 "sygnaly": [
  "Policz, ile razy funkcja sygnału została wywołana.",
  "Dodaj body_exited i wypisz „Do zobaczenia!”.",
  "Zamiast zatrzymania niech kapibara zwolni do połowy prędkości."
 ],
 "wlasny-sygnal": [
  "Dodaj drugi sygnał full, emitowany po zjedzeniu 3 liści.",
  "Podłącz do leaf_eaten drugą funkcję, która wypisuje „Brawo!”.",
  "Przekaż w sygnale dwie wartości: liczbę liści i czas sim."
 ],
 "timer": [
  "Zatrzymaj zegar po 5 drzemkach (timer.stop()).",
  "Co trzecią drzemkę wypisz „Długi sen”.",
  "Ustaw one_shot = true i sprawdź, ile razy przyjdzie timeout."
 ],
 "sprite": [
  "Niech kapibara idzie w prawo i dalej patrzy dobrze.",
  "Ukryj sprite na chwilę: visible = false, a po 1 s znów true.",
  "Ustaw flip_h jednym wyrażeniem dla obu kierunków ruchu."
 ],
 "instancje": [
  "Utwórz 10 liści w dwóch rzędach po 5.",
  "Ustaw liście po przekątnej: x i y rosną razem.",
  "Utwórz liście w losowych miejscach (randi_range)."
 ],
 "grupy": [
  "Wypisz pozycje wszystkich liści z grupy \"food\".",
  "Znajdź liść najdalej od kapibary.",
  "Po dojściu do liścia idź do następnego najbliższego."
 ],
 "label": [
  "Pokaż na etykiecie także czas: „Liście: 2 | 3.4 s”.",
  "Po zjedzeniu wszystkich liści pokaż „Najedzona!”.",
  "Dodaj licznik punktów: każdy liść to 10 pkt."
 ],
 "autoload": [
  "Zapisz w Global czas, kiedy kapibara weszła do stawu.",
  "Wypisz w _ready() wartość Global.visits.",
  "Dodaj do Global listę odwiedzających i dopisuj do niej imię."
 ],
 "projekt": [
  "Dodaj stan SLEEP: po wyjściu ze stawu kapibara śpi 3 s.",
  "Wypisz nazwę stanu przy każdej zmianie (State.keys()[state]).",
  "Pokaż aktualny stan na $Label, jeśli dodasz go do sceny."
 ]
};
  lessons.forEach(l => {
    l.tasks = TASKS[l.id] || l.tasks || [];
    if (STARTERS[l.id]) l.starter = STARTERS[l.id];
    l.examples = EXAMPLES[l.id] || l.examples || [['Przykład', l.example]];
  });

  const api = { W, H, R, RAY, ACTIONS, Sim, lessons, CATS, headless, inEll, inRect };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  root.KAPI = api;
})(typeof globalThis !== 'undefined' ? globalThis : this);
