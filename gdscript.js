/* Interpreter edukacyjnego podzbioru GDScript (Godot 4) — działa w przeglądarce, bez serwera.
   Obsługuje: extends, var/const (typy, :=), @export, func (parametry, wartości domyślne, return),
   if/elif/else, for, while, break/continue, Vector2, Array, Dictionary, String, sygnały i Callable,
   $Węzeł, Input.is_action_pressed, print. Kod ucznia ma limit kroków na klatkę. */
(function (root) {
  'use strict';

  class GDError extends Error {
    constructor(msg, line) { super(msg); this.gdLine = line || 0; }
  }

  const fmtNum = (n) => {
    if (Number.isNaN(n)) return 'nan';
    if (!Number.isFinite(n)) return n > 0 ? 'inf' : '-inf';
    const r = Math.round(n * 1e5) / 1e5;
    return String(Object.is(r, -0) ? 0 : r);
  };

  class Vec2 {
    constructor(x = 0, y = 0) { this.x = x; this.y = y; Object.freeze(this); }
    add(o) { return new Vec2(this.x + o.x, this.y + o.y); }
    sub(o) { return new Vec2(this.x - o.x, this.y - o.y); }
    mul(k) { return new Vec2(this.x * k, this.y * k); }
    length() { return Math.hypot(this.x, this.y); }
    normalized() { const l = this.length(); return l < 1e-9 ? new Vec2(0, 0) : new Vec2(this.x / l, this.y / l); }
    distance_to(o) { return Math.hypot(o.x - this.x, o.y - this.y); }
    direction_to(o) { return o.sub(this).normalized(); }
    toString() { return '(' + fmtNum(this.x) + ', ' + fmtNum(this.y) + ')'; }
  }
  const VCONST = {
    ZERO: new Vec2(0, 0), ONE: new Vec2(1, 1), UP: new Vec2(0, -1),
    DOWN: new Vec2(0, 1), LEFT: new Vec2(-1, 0), RIGHT: new Vec2(1, 0)
  };
  const VEC2_CLASS = { gdClass: 'Vector2' };

  class Dict {
    constructor() { this.m = new Map(); }
    k(key) { return key instanceof Vec2 ? 'v:' + key.x + ',' + key.y : typeof key + ':' + String(key); }
    has(key) { return this.m.has(this.k(key)); }
    get(key) { const e = this.m.get(this.k(key)); return e ? e[1] : undefined; }
    set(key, v) { this.m.set(this.k(key), [key, v]); }
    del(key) { return this.m.delete(this.k(key)); }
    keys() { return [...this.m.values()].map(e => e[0]); }
    values() { return [...this.m.values()].map(e => e[1]); }
    get size() { return this.m.size; }
  }
  class Signal { constructor(name) { this.name = name; this.conns = []; } }
  class Callable { constructor(name) { this.name = name; } }
  const SELF = { gdSelf: true };
  const NOTFOUND = Symbol('notfound');

  function typeOf(v) {
    if (v === null || v === undefined) return 'null';
    if (typeof v === 'boolean') return 'bool';
    if (typeof v === 'number') return Number.isInteger(v) ? 'int' : 'float';
    if (typeof v === 'string') return 'String';
    if (v instanceof Vec2) return 'Vector2';
    if (Array.isArray(v)) return 'Array';
    if (v instanceof Dict) return 'Dictionary';
    if (v instanceof Callable) return 'Callable';
    if (v instanceof Signal) return 'Signal';
    if (v === SELF) return 'CharacterBody2D';
    if (v.gdClass) return v.gdClass;
    return 'Object';
  }
  function typeAccepts(t, v) {
    if (!t) return true;
    switch (t.replace(/\[.*$/, '')) {
      case 'float': case 'int': return typeof v === 'number';
      case 'bool': return typeof v === 'boolean';
      case 'String': return typeof v === 'string';
      case 'Vector2': return v instanceof Vec2;
      case 'Array': return Array.isArray(v);
      case 'Dictionary': return v instanceof Dict;
      case 'Callable': return v instanceof Callable;
      case 'Node': case 'Node2D': case 'CharacterBody2D': case 'Area2D': case 'Object':
        return v === null || typeof v === 'object';
      default: return true;
    }
  }
  function defaultFor(t) {
    switch ((t || '').replace(/\[.*$/, '')) {
      case 'float': case 'int': return 0;
      case 'bool': return false;
      case 'String': return '';
      case 'Vector2': return VCONST.ZERO;
      case 'Array': return [];
      case 'Dictionary': return new Dict();
      default: return null;
    }
  }
  const coerce = (t, v) => (t === 'int' && typeof v === 'number' ? Math.trunc(v) : v);
  function inferType(v) {
    const t = typeOf(v);
    return t === 'int' ? 'float' : (['float', 'bool', 'String', 'Vector2', 'Array', 'Dictionary'].includes(t) ? t : null);
  }

  function repr(v, nested) {
    if (v === null || v === undefined) return '<null>';
    if (typeof v === 'number') return fmtNum(v);
    if (typeof v === 'boolean') return v ? 'true' : 'false';
    if (typeof v === 'string') return nested ? '"' + v + '"' : v;
    if (v instanceof Vec2) return v.toString();
    if (Array.isArray(v)) return '[' + v.map(x => repr(x, true)).join(', ') + ']';
    if (v instanceof Dict) return '{ ' + v.keys().map(k => repr(k, true) + ': ' + repr(v.get(k), true)).join(', ') + ' }';
    if (v instanceof Callable) return v.name;
    if (v instanceof Signal) return 'Signal(' + v.name + ')';
    if (v === SELF) return 'Kapibara:<CharacterBody2D>';
    if (v.gdClass) return (v.gdName || v.gdClass) + ':<' + v.gdClass + '>';
    return String(v);
  }

  /* ---------- Tokenizer ---------- */
  const KEYWORDS = new Set(['extends', 'var', 'const', 'func', 'if', 'elif', 'else', 'for', 'in', 'while',
    'return', 'pass', 'break', 'continue', 'and', 'or', 'not', 'true', 'false', 'null', 'signal', 'class_name', 'self', 'match', 'enum']);
  const OPS2 = [':=', '->', '==', '!=', '<=', '>=', '+=', '-=', '*=', '/=', '%=', '&&', '||', '**'];
  const OPS1 = '+-*/%<>=()[]{},:.!';

  function tokenize(src) {
    const lines = String(src).replace(/\r\n?/g, '\n').split('\n');
    const out = []; const indents = [0]; let depth = 0; let cont = false;
    const push = (t, v, line) => out.push({ t, v, line });
    for (let li = 0; li < lines.length; li++) {
      const raw = lines[li]; const ln = li + 1; let i = 0;
      if (depth === 0 && !cont) {
        let col = 0;
        while (i < raw.length && (raw[i] === ' ' || raw[i] === '\t')) { col += raw[i] === '\t' ? 4 : 1; i++; }
        if (i >= raw.length || raw[i] === '#') continue;
        if (col > indents[indents.length - 1]) { indents.push(col); push('INDENT', null, ln); }
        else {
          while (col < indents[indents.length - 1]) { indents.pop(); push('DEDENT', null, ln); }
          if (col !== indents[indents.length - 1]) throw new GDError('Wcięcie tej linii nie pasuje do żadnego poziomu powyżej. Używaj tabulatorów konsekwentnie.', ln);
        }
      }
      cont = false;
      while (i < raw.length) {
        const c = raw[i];
        if (c === ' ' || c === '\t') { i++; continue; }
        if (c === '#') break;
        if (c === '\\' && raw.slice(i + 1).trim() === '') { cont = true; break; }
        const rest = raw.slice(i); let m;
        if ((m = /^(?:\d[\d_]*(?:\.\d*)?(?:e[+-]?\d+)?|\.\d+(?:e[+-]?\d+)?)/i.exec(rest))) {
          push('NUM', parseFloat(m[0].replace(/_/g, '')), ln); i += m[0].length; continue;
        }
        if (c === '"' || c === "'") {
          let j = i + 1, s = '';
          while (j < raw.length && raw[j] !== c) {
            if (raw[j] === '\\' && j + 1 < raw.length) { const e = raw[j + 1]; s += e === 'n' ? '\n' : e === 't' ? '\t' : e; j += 2; }
            else s += raw[j++];
          }
          if (j >= raw.length) throw new GDError('Napis nie został zamknięty znakiem ' + c + '.', ln);
          push('STR', s, ln); i = j + 1; continue;
        }
        if ((m = /^[A-Za-z_À-ſ][A-Za-z0-9_À-ſ]*/.exec(rest))) {
          push(KEYWORDS.has(m[0]) ? 'KW' : 'ID', m[0], ln); i += m[0].length; continue;
        }
        if (c === '@') {
          m = /^@([A-Za-z_]\w*)/.exec(rest);
          if (!m) throw new GDError('Po znaku @ powinna być nazwa adnotacji, np. @export.', ln);
          push('ANNOT', m[1], ln); i += m[0].length; continue;
        }
        if (c === '$') {
          const q = raw[i + 1];
          if (q === '"' || q === "'") {
            const j = raw.indexOf(q, i + 2);
            if (j < 0) throw new GDError('Ścieżka węzła po $ nie została zamknięta cudzysłowem.', ln);
            push('NODE', raw.slice(i + 2, j), ln); i = j + 1; continue;
          }
          m = /^\$([A-Za-z0-9_/]+)/.exec(rest);
          if (!m) throw new GDError('Po $ podaj nazwę węzła, np. $RayCast2D.', ln);
          push('NODE', m[1], ln); i += m[0].length; continue;
        }
        const two = rest.slice(0, 2);
        if (OPS2.includes(two)) { push('OP', two, ln); i += 2; continue; }
        if (OPS1.includes(c)) {
          if ('([{'.includes(c)) depth++;
          else if (')]}'.includes(c)) { depth--; if (depth < 0) throw new GDError('Nadmiarowy nawias zamykający „' + c + '”.', ln); }
          push('OP', c, ln); i++; continue;
        }
        throw new GDError('Nieznany znak „' + c + '”.', ln);
      }
      if (depth === 0 && !cont) push('NL', null, ln);
    }
    if (depth > 0) throw new GDError('Brakuje nawiasu zamykającego.', lines.length);
    while (indents.length > 1) { indents.pop(); push('DEDENT', null, lines.length); }
    push('EOF', null, lines.length);
    return out;
  }

  /* ---------- Parser ---------- */
  const desc = (t) => t.t === 'NL' ? 'koniec linii' : t.t === 'EOF' ? 'koniec pliku' : t.t === 'INDENT' ? 'wcięcie' :
    t.t === 'DEDENT' ? 'koniec bloku' : '„' + t.v + '”';
  const ASSIGN_OPS = ['=', '+=', '-=', '*=', '/=', '%='];

  class Parser {
    constructor(toks) { this.toks = toks; this.p = 0; this.loops = 0; }
    peek(o = 0) { return this.toks[Math.min(this.p + o, this.toks.length - 1)]; }
    next() { return this.toks[this.p++]; }
    is(t, v) { const k = this.peek(); return k.t === t && (v === undefined || k.v === v); }
    accept(t, v) { return this.is(t, v) ? this.next() : null; }
    expect(t, v, msg) {
      if (this.is(t, v)) return this.next();
      const k = this.peek();
      throw new GDError((msg || 'Oczekiwano ' + (v ? '„' + v + '”' : t)) + ', a jest ' + desc(k) + '.', k.line);
    }
    endStmt() {
      if (this.accept('NL') || this.is('EOF') || this.is('DEDENT')) return;
      const k = this.peek();
      throw new GDError('Nieoczekiwane ' + desc(k) + ' — tu powinien kończyć się wiersz.', k.line);
    }
    program() {
      const prog = { ext: null, members: [], funcs: {}, signals: [] };
      while (!this.is('EOF')) {
        if (this.accept('NL')) continue;
        const k = this.peek();
        if (k.t === 'INDENT') throw new GDError('Nieoczekiwane wcięcie. Na najwyższym poziomie skryptu linie zaczynają się bez tabulatora.', k.line);
        if (this.accept('KW', 'extends')) { prog.ext = this.expect('ID', undefined, 'Po extends podaj typ węzła').v; this.endStmt(); continue; }
        if (this.accept('KW', 'class_name')) { this.expect('ID'); this.endStmt(); continue; }
        if (k.t === 'ANNOT') {
          this.next();
          if (!['export', 'onready'].includes(k.v)) throw new GDError('Ten kurs obsługuje adnotacje @export i @onready.', k.line);
          if (!this.is('KW', 'var')) throw new GDError('Po @' + k.v + ' powinno być słowo var.', k.line);
        }
        if (this.accept('KW', 'var')) { prog.members.push(this.varDecl(false, k.line)); continue; }
        if (this.accept('KW', 'const')) { prog.members.push(this.varDecl(true, k.line)); continue; }
        if (this.accept('KW', 'enum')) { prog.members.push(this.enumDecl(k.line)); continue; }
        if (this.accept('KW', 'signal')) {
          prog.signals.push(this.expect('ID').v);
          if (this.accept('OP', '(')) { while (!this.accept('OP', ')')) this.next(); }
          this.endStmt(); continue;
        }
        if (this.accept('KW', 'func')) {
          const f = this.func(k.line);
          if (prog.funcs[f.name]) throw new GDError('Funkcja ' + f.name + '() jest zdefiniowana dwa razy.', k.line);
          prog.funcs[f.name] = f; continue;
        }
        throw new GDError('Na najwyższym poziomie skryptu mogą być tylko extends, var, const, signal i func. Instrukcje umieść w funkcji, np. w _ready().', k.line);
      }
      return prog;
    }
    enumDecl(line) {
      let name = null;
      if (this.is('ID')) name = this.next().v;
      this.expect('OP', '{', 'Po enum potrzebny jest nawias {');
      const entries = []; let val = 0;
      while (!this.accept('OP', '}')) {
        const n = this.expect('ID', undefined, 'Oczekiwano nazwy w enum').v;
        if (this.accept('OP', '=')) val = this.expect('NUM', undefined, 'Wartość w enum musi być liczbą').v;
        entries.push([n, val++]);
        if (!this.is('OP', '}')) this.expect('OP', ',', 'Elementy enum rozdziel przecinkiem');
      }
      this.endStmt();
      return { k: 'enum', name, entries, line };
    }
    type() {
      let t = this.expect('ID', undefined, 'Oczekiwano nazwy typu').v;
      if (this.accept('OP', '[')) { t += '[' + this.type() + ']'; this.expect('OP', ']'); }
      return t;
    }
    varDecl(isConst, line) {
      const name = this.expect('ID', undefined, 'Po ' + (isConst ? 'const' : 'var') + ' podaj nazwę').v;
      let type = null, init = null, infer = false;
      if (this.accept('OP', ':=')) { init = this.expr(); infer = true; }
      else {
        if (this.accept('OP', ':')) type = this.type();
        if (this.accept('OP', '=')) init = this.expr();
      }
      if (isConst && !init) throw new GDError('Stała ' + name + ' musi mieć wartość, np. const ' + name + ' = 10.', line);
      this.endStmt();
      return { k: 'var', kind: isConst ? 'const' : 'var', name, type, init, infer, line };
    }
    func(line) {
      const name = this.expect('ID', undefined, 'Po func podaj nazwę funkcji').v;
      this.expect('OP', '(', 'Po nazwie funkcji potrzebny jest nawias (');
      const params = [];
      while (!this.accept('OP', ')')) {
        const pn = this.expect('ID', undefined, 'Oczekiwano nazwy parametru').v;
        let type = null, def = null;
        if (this.accept('OP', ':')) type = this.type();
        if (this.accept('OP', '=')) def = this.expr();
        params.push({ name: pn, type, def });
        if (!this.is('OP', ')')) this.expect('OP', ',', 'Parametry rozdziel przecinkiem');
      }
      if (this.accept('OP', '->')) { if (!this.accept('KW', 'null')) this.type(); }
      this.expect('OP', ':', 'Na końcu nagłówka funkcji potrzebny jest dwukropek');
      return { name, params, body: this.block(), line };
    }
    block() {
      if (this.accept('NL')) {
        this.expect('INDENT', undefined, 'Po dwukropku oczekiwano wciętego bloku (Tab)');
        const body = [];
        while (!this.is('DEDENT') && !this.is('EOF')) {
          if (this.accept('NL')) continue;
          body.push(this.stmt());
        }
        this.accept('DEDENT');
        return body;
      }
      return [this.simple()];
    }
    stmt() {
      const k = this.peek();
      if (k.t === 'INDENT') throw new GDError('Nieoczekiwane wcięcie — ta linia ma więcej tabulatorów niż poprzednia.', k.line);
      if (this.accept('KW', 'if')) {
        const branches = [{ cond: this.expr(), body: (this.expect('OP', ':', 'Na końcu warunku if potrzebny jest dwukropek'), this.block()) }];
        let els = null;
        for (;;) {
          if (this.accept('KW', 'elif')) { const c = this.expr(); this.expect('OP', ':', 'Na końcu elif potrzebny jest dwukropek'); branches.push({ cond: c, body: this.block() }); }
          else if (this.accept('KW', 'else')) { this.expect('OP', ':', 'Po else potrzebny jest dwukropek'); els = this.block(); break; }
          else break;
        }
        return { k: 'if', branches, els, line: k.line };
      }
      if (this.accept('KW', 'elif') || this.accept('KW', 'else')) throw new GDError(k.v + ' musi występować bezpośrednio po bloku if (z tym samym wcięciem co if).', k.line);
      if (this.accept('KW', 'for')) {
        const name = this.expect('ID', undefined, 'Po for podaj nazwę zmiennej').v;
        if (this.accept('OP', ':')) this.type();
        this.expect('KW', 'in', 'W pętli for brakuje słowa in');
        const iter = this.expr();
        this.expect('OP', ':', 'Na końcu nagłówka pętli for potrzebny jest dwukropek');
        this.loops++; const body = this.block(); this.loops--;
        return { k: 'for', name, iter, body, line: k.line };
      }
      if (this.accept('KW', 'match')) {
        const e = this.expr();
        this.expect('OP', ':', 'Na końcu match potrzebny jest dwukropek');
        this.expect('NL', undefined, 'Po match: przejdź do nowej linii');
        this.expect('INDENT', undefined, 'Gałęzie match muszą mieć wcięcie');
        const arms = [];
        while (!this.is('DEDENT') && !this.is('EOF')) {
          if (this.accept('NL')) continue;
          const pats = []; let wild = false;
          do { const p = this.expr(); if (p.k === 'name' && p.n === '_') wild = true; else pats.push(p); } while (this.accept('OP', ','));
          this.expect('OP', ':', 'Po wzorcu w match potrzebny jest dwukropek');
          arms.push({ pats, wild, body: this.block() });
        }
        this.accept('DEDENT');
        return { k: 'match', e, arms, line: k.line };
      }
      if (this.accept('KW', 'while')) {
        const cond = this.expr();
        this.expect('OP', ':', 'Na końcu warunku while potrzebny jest dwukropek');
        this.loops++; const body = this.block(); this.loops--;
        return { k: 'while', cond, body, line: k.line };
      }
      if (this.accept('KW', 'var')) return this.varDecl(false, k.line);
      if (this.accept('KW', 'const')) return this.varDecl(true, k.line);
      if (this.accept('KW', 'func')) throw new GDError('Funkcji nie można definiować wewnątrz innej funkcji. Przenieś ją na najwyższy poziom (bez wcięcia).', k.line);
      return this.simple();
    }
    simple() {
      const k = this.peek(); let s;
      if (this.accept('KW', 'pass')) s = { k: 'pass', line: k.line };
      else if (this.accept('KW', 'break') || this.accept('KW', 'continue')) {
        if (!this.loops) throw new GDError(k.v + ' może wystąpić tylko wewnątrz pętli for lub while.', k.line);
        s = { k: k.v === 'break' ? 'brk' : 'cnt', line: k.line };
      } else if (this.accept('KW', 'return')) {
        s = { k: 'ret', e: (this.is('NL') || this.is('EOF') || this.is('DEDENT')) ? null : this.expr(), line: k.line };
      } else {
        const e = this.expr();
        const op = this.peek();
        if (op.t === 'OP' && ASSIGN_OPS.includes(op.v)) {
          this.next();
          if (!['name', 'attr', 'idx'].includes(e.k)) throw new GDError('Po lewej stronie „' + op.v + '” musi być zmienna, właściwość albo element tablicy.', op.line);
          s = { k: 'assign', target: e, op: op.v, v: this.expr(), line: k.line };
        } else if (op.t === 'OP' && op.v === ':=') {
          throw new GDError('„:=” działa tylko przy deklaracji: var ' + (e.n || 'nazwa') + ' := ...', op.line);
        } else s = { k: 'expr', e, line: k.line };
      }
      this.endStmt();
      return s;
    }
    expr() {
      const a = this.or();
      if (this.is('KW', 'if')) {
        const line = this.next().line; const c = this.or();
        this.expect('KW', 'else', 'W wyrażeniu warunkowym brakuje else');
        return { k: 'tern', a, c, b: this.expr(), line };
      }
      return a;
    }
    or() { let a = this.and(); for (let t; (t = this.accept('KW', 'or') || this.accept('OP', '||'));) a = { k: 'or', a, b: this.and(), line: t.line }; return a; }
    and() { let a = this.not(); for (let t; (t = this.accept('KW', 'and') || this.accept('OP', '&&'));) a = { k: 'and', a, b: this.not(), line: t.line }; return a; }
    not() { const t = this.accept('KW', 'not') || this.accept('OP', '!'); return t ? { k: 'not', a: this.not(), line: t.line } : this.cmp(); }
    cmp() {
      let a = this.add();
      for (;;) {
        const t = this.peek();
        if ((t.t === 'OP' && ['==', '!=', '<', '>', '<=', '>='].includes(t.v)) || (t.t === 'KW' && t.v === 'in')) {
          this.next(); a = { k: 'bin', op: t.v, a, b: this.add(), line: t.line };
        } else return a;
      }
    }
    add() { let a = this.mul(); for (let t; (t = this.accept('OP', '+') || this.accept('OP', '-'));) a = { k: 'bin', op: t.v, a, b: this.mul(), line: t.line }; return a; }
    mul() { let a = this.unary(); for (let t; (t = this.accept('OP', '*') || this.accept('OP', '/') || this.accept('OP', '%'));) a = { k: 'bin', op: t.v, a, b: this.unary(), line: t.line }; return a; }
    unary() {
      const t = this.accept('OP', '-') || this.accept('OP', '+');
      if (t) { const a = this.unary(); return t.v === '-' ? { k: 'neg', a, line: t.line } : a; }
      return this.power();
    }
    power() { const a = this.postfix(); const t = this.accept('OP', '**'); return t ? { k: 'bin', op: '**', a, b: this.unary(), line: t.line } : a; }
    postfix() {
      let e = this.primary();
      for (;;) {
        const t = this.peek();
        if (t.t === 'OP' && t.v === '(') {
          this.next(); const args = [];
          while (!this.accept('OP', ')')) { args.push(this.expr()); if (!this.is('OP', ')')) this.expect('OP', ',', 'Argumenty rozdziel przecinkiem'); }
          e = { k: 'call', f: e, args, line: t.line };
        } else if (t.t === 'OP' && t.v === '.') {
          this.next(); e = { k: 'attr', o: e, n: this.expect('ID', undefined, 'Po kropce podaj nazwę właściwości lub metody').v, line: t.line };
        } else if (t.t === 'OP' && t.v === '[') {
          this.next(); const i = this.expr(); this.expect('OP', ']'); e = { k: 'idx', o: e, i, line: t.line };
        } else return e;
      }
    }
    primary() {
      const t = this.next();
      switch (t.t) {
        case 'NUM': return { k: 'lit', v: t.v, line: t.line };
        case 'STR': return { k: 'lit', v: t.v, line: t.line };
        case 'ID': return { k: 'name', n: t.v, line: t.line };
        case 'NODE': return { k: 'node', path: t.v, line: t.line };
        case 'KW':
          if (t.v === 'true' || t.v === 'false') return { k: 'lit', v: t.v === 'true', line: t.line };
          if (t.v === 'null') return { k: 'lit', v: null, line: t.line };
          if (t.v === 'self') return { k: 'self', line: t.line };
          break;
        case 'OP':
          if (t.v === '(') { const e = this.expr(); this.expect('OP', ')', 'Brakuje nawiasu )'); return e; }
          if (t.v === '[') {
            const items = [];
            while (!this.accept('OP', ']')) { items.push(this.expr()); if (!this.is('OP', ']')) this.expect('OP', ',', 'Elementy tablicy rozdziel przecinkiem'); }
            return { k: 'arr', items, line: t.line };
          }
          if (t.v === '{') {
            const pairs = [];
            while (!this.accept('OP', '}')) {
              const key = this.expr(); this.expect('OP', ':', 'W słowniku po kluczu potrzebny jest dwukropek');
              pairs.push([key, this.expr()]);
              if (!this.is('OP', '}')) this.expect('OP', ',', 'Pary w słowniku rozdziel przecinkiem');
            }
            return { k: 'dict', pairs, line: t.line };
          }
      }
      throw new GDError('Nieoczekiwane ' + desc(t) + ' w wyrażeniu.', t.line);
    }
  }
  const parse = (src) => new Parser(tokenize(src)).program();

  /* ---------- Interpreter ---------- */
  const BRK = { s: 'brk' }, CNT = { s: 'cnt' };
  class Ret { constructor(v) { this.v = v; } }
  const isNum = (v) => typeof v === 'number';
  const needNum = (v, what, line) => { if (!isNum(v)) throw new GDError(what + ' oczekuje liczby, a otrzymał ' + typeOf(v) + '.', line); return v; };
  const needVec = (v, what, line) => { if (!(v instanceof Vec2)) throw new GDError(what + ' oczekuje Vector2, a otrzymał ' + typeOf(v) + '.', line); return v; };
  const eq = (a, b) => (a instanceof Vec2 && b instanceof Vec2) ? a.x === b.x && a.y === b.y : a === b;

  const BUILTINS = {
    print(a) { this.host.print(a.map(x => repr(x)).join('')); return null; },
    print_debug(a) { return BUILTINS.print.call(this, a); },
    str(a) { return a.map(x => repr(x)).join(''); },
    int(a, l) { const v = a[0]; if (isNum(v)) return Math.trunc(v); if (typeof v === 'boolean') return v ? 1 : 0; if (typeof v === 'string') return parseInt(v, 10) || 0; throw new GDError('int() nie zamieni typu ' + typeOf(v) + '.', l); },
    float(a, l) { const v = a[0]; if (isNum(v)) return v; if (typeof v === 'boolean') return v ? 1 : 0; if (typeof v === 'string') return parseFloat(v) || 0; throw new GDError('float() nie zamieni typu ' + typeOf(v) + '.', l); },
    abs(a, l) { return Math.abs(needNum(a[0], 'abs()', l)); },
    sign(a, l) { return Math.sign(needNum(a[0], 'sign()', l)); },
    sqrt(a, l) { return Math.sqrt(needNum(a[0], 'sqrt()', l)); },
    pow(a, l) { return Math.pow(needNum(a[0], 'pow()', l), needNum(a[1], 'pow()', l)); },
    round(a, l) { return Math.round(needNum(a[0], 'round()', l)); },
    floor(a, l) { return Math.floor(needNum(a[0], 'floor()', l)); },
    ceil(a, l) { return Math.ceil(needNum(a[0], 'ceil()', l)); },
    min(a, l) { a.forEach(x => needNum(x, 'min()', l)); return Math.min(...a); },
    max(a, l) { a.forEach(x => needNum(x, 'max()', l)); return Math.max(...a); },
    clamp(a, l) { a.forEach(x => needNum(x, 'clamp()', l)); return Math.min(Math.max(a[0], a[1]), a[2]); },
    lerp(a, l) { a.forEach(x => needNum(x, 'lerp()', l)); return a[0] + (a[1] - a[0]) * a[2]; },
    deg_to_rad(a, l) { return needNum(a[0], 'deg_to_rad()', l) * Math.PI / 180; },
    rad_to_deg(a, l) { return needNum(a[0], 'rad_to_deg()', l) * 180 / Math.PI; },
    is_equal_approx(a, l) { return Math.abs(needNum(a[0], 'is_equal_approx()', l) - needNum(a[1], 'is_equal_approx()', l)) < 1e-5; },
    len(a, l) { const v = a[0]; if (typeof v === 'string' || Array.isArray(v)) return v.length; if (v instanceof Dict) return v.size; throw new GDError('len() działa dla String, Array i Dictionary.', l); },
    range(a, l) {
      a.forEach(x => needNum(x, 'range()', l));
      let [s, e, st] = a.length === 1 ? [0, a[0], 1] : [a[0], a[1], a.length > 2 ? a[2] : 1];
      if (st === 0) throw new GDError('Krok w range() nie może być zerem.', l);
      const out = [];
      for (let i = s; st > 0 ? i < e : i > e; i += st) { out.push(i); if (out.length > 100000) throw new GDError('range() jest zbyt duże.', l); }
      return out;
    },
    randf() { this.seed = (this.seed * 16807) % 2147483647; return (this.seed - 1) / 2147483646; },
    randf_range(a, l) { return needNum(a[0], 'randf_range()', l) + BUILTINS.randf.call(this) * (needNum(a[1], 'randf_range()', l) - a[0]); },
    randi_range(a, l) { return Math.floor(BUILTINS.randf_range.call(this, [a[0], a[1] + 1], l)); },
    move_toward(a, l) { a.forEach(x => needNum(x, 'move_toward()', l)); const [f, t, d] = a; return Math.abs(t - f) <= d ? t : f + Math.sign(t - f) * d; },
    clampf(a, l) { return BUILTINS.clamp.call(this, a, l); },
    clampi(a, l) { return Math.round(BUILTINS.clamp.call(this, a, l)); },
    lerpf(a, l) { return BUILTINS.lerp.call(this, a, l); },
    maxf(a, l) { return BUILTINS.max.call(this, a, l); },
    minf(a, l) { return BUILTINS.min.call(this, a, l); },
    maxi(a, l) { return BUILTINS.max.call(this, a, l); },
    mini(a, l) { return BUILTINS.min.call(this, a, l); },
    absf(a, l) { return BUILTINS.abs.call(this, a, l); },
    exp(a, l) { return Math.exp(needNum(a[0], 'exp()', l)); },
    randi(a, l) { return Math.floor(BUILTINS.randf.call(this, [], l) * 4294967296); }
  };

  class Interp {
    constructor(prog, host, opts = {}) {
      this.prog = prog; this.host = host; this.limit = opts.limit || 250000;
      this.ops = 0; this.depth = 0; this.frames = []; this.members = new Map(); this.seed = 12345;
      this.signals = new Map((prog.signals || []).map(n => [n, new Signal(n)]));
      this.Input = {
        gdClass: 'Input',
        gdCall: (n, a, l) => {
          if (n === 'is_action_pressed' || n === 'is_action_just_pressed') return !!host.isAction(String(a[0]), l);
          if (n === 'get_vector') {
            const f = (s) => (host.isAction(String(s), l) ? 1 : 0);
            return new Vec2(f(a[1]) - f(a[0]), f(a[3]) - f(a[2])).normalized();
          }
          if (n === 'get_axis') return (host.isAction(String(a[1]), l) ? 1 : 0) - (host.isAction(String(a[0]), l) ? 1 : 0);
          return NOTFOUND;
        }
      };
    }
    init() {
      this.ops = 0;
      for (const m of this.prog.members) {
        if (m.k === 'enum') {
          if (m.name) { const d = new Dict(); m.entries.forEach(([n, v]) => d.set(n, v)); this.members.set(m.name, { v: d, t: null, c: true }); }
          else m.entries.forEach(([n, v]) => this.members.set(n, { v, t: null, c: true }));
          continue;
        }
        if (this.members.has(m.name)) throw new GDError('Nazwa „' + m.name + '” jest już zajęta w tym skrypcie.', m.line);
        const v = m.init ? this.eval(m.init) : defaultFor(m.type);
        const t = m.type || (m.infer ? inferType(v) : null);
        this.checkType(t, v, m.name, m.line);
        this.members.set(m.name, { v: coerce(t, v), t, c: m.kind === 'const' });
      }
    }
    has(name) { return !!this.prog.funcs[name]; }
    member(name) { const m = this.members.get(name); return m ? m.v : undefined; }
    invoke(name, args) { this.ops = 0; this.frames = []; this.depth = 0; return this.callFunc(name, args, this.prog.funcs[name] ? this.prog.funcs[name].line : 0); }
    emit(sig, args) { for (const c of sig.conns.slice()) this.invoke(c.name, args); }
    checkType(t, v, name, line) {
      if (t && !typeAccepts(t, v)) throw new GDError('„' + name + '” ma typ ' + t + ', a próbujesz zapisać w niej wartość typu ' + typeOf(v) + '.', line);
    }
    truthy(v) {
      if (v === null || v === undefined) return false;
      if (typeof v === 'boolean') return v;
      if (isNum(v)) return v !== 0;
      if (typeof v === 'string' || Array.isArray(v)) return v.length > 0;
      if (v instanceof Vec2) return v.x !== 0 || v.y !== 0;
      if (v instanceof Dict) return v.size > 0;
      return true;
    }
    callFunc(name, args, line) {
      const f = this.prog.funcs[name];
      if (!f) throw new GDError('Nie ma funkcji ' + name + '().', line);
      const req = f.params.filter(p => !p.def).length;
      if (args.length < req || args.length > f.params.length) {
        const n = req === f.params.length ? String(req) : req + '–' + f.params.length;
        throw new GDError('Funkcja ' + name + '() przyjmuje ' + n + ' argument(y), a podano ' + args.length + '.', line);
      }
      if (++this.depth > 120) throw new GDError('Zbyt głęboka rekurencja — czy funkcja wywołuje samą siebie bez końca?', line);
      const saved = this.frames; this.frames = [new Map()];
      try {
        f.params.forEach((p, i) => {
          const v = i < args.length ? args[i] : this.eval(p.def);
          this.checkType(p.type, v, p.name, line);
          this.frames[0].set(p.name, { v: coerce(p.type, v), t: p.type });
        });
        const r = this.block(f.body, false);
        return r instanceof Ret ? r.v : null;
      } finally { this.frames = saved; this.depth--; }
    }
    block(stmts, scope = true) {
      if (scope) this.frames.push(new Map());
      try {
        for (const s of stmts) { const r = this.exec(s); if (r) return r; }
        return undefined;
      } finally { if (scope) this.frames.pop(); }
    }
    tick(line) {
      if (++this.ops > this.limit) throw new GDError('Kod wykonał zbyt wiele kroków w jednej klatce. Czy pętla na pewno się kończy?', line);
    }
    exec(s) {
      this.tick(s.line);
      switch (s.k) {
        case 'expr': this.eval(s.e); return undefined;
        case 'pass': return undefined;
        case 'brk': return BRK;
        case 'cnt': return CNT;
        case 'ret': return new Ret(s.e ? this.eval(s.e) : null);
        case 'var': {
          const top = this.frames[this.frames.length - 1];
          if (top.has(s.name)) throw new GDError('Zmienna „' + s.name + '” jest już zadeklarowana w tym bloku.', s.line);
          const v = s.init ? this.eval(s.init) : defaultFor(s.type);
          const t = s.type || (s.infer ? inferType(v) : null);
          this.checkType(t, v, s.name, s.line);
          top.set(s.name, { v: coerce(t, v), t, c: s.kind === 'const' });
          return undefined;
        }
        case 'assign': {
          let v = this.eval(s.v);
          if (s.op !== '=') v = this.binop(s.op[0], this.eval(s.target), v, s.line);
          this.assign(s.target, v, s.line);
          return undefined;
        }
        case 'if': {
          for (const b of s.branches) if (this.truthy(this.eval(b.cond))) return this.block(b.body);
          return s.els ? this.block(s.els) : undefined;
        }
        case 'match': {
          const v = this.eval(s.e);
          for (const a of s.arms) if (a.wild || a.pats.some(p => eq(this.eval(p), v))) return this.block(a.body);
          return undefined;
        }
        case 'while': {
          while (this.truthy(this.eval(s.cond))) {
            const r = this.block(s.body);
            if (r === BRK) break;
            if (r && r !== CNT) return r;
            this.tick(s.line);
          }
          return undefined;
        }
        case 'for': {
          for (const x of this.iterable(this.eval(s.iter), s.line)) {
            this.frames.push(new Map([[s.name, { v: x, t: null }]]));
            let r;
            try { r = this.block(s.body); } finally { this.frames.pop(); }
            if (r === BRK) break;
            if (r && r !== CNT) return r;
          }
          return undefined;
        }
      }
      throw new GDError('Nieznana instrukcja.', s.line);
    }
    iterable(v, line) {
      if (Array.isArray(v)) return v.slice();
      if (isNum(v)) return BUILTINS.range.call(this, [v], line);
      if (v instanceof Dict) return v.keys();
      if (typeof v === 'string') return [...v];
      throw new GDError('Pętla for nie może przejść po wartości typu ' + typeOf(v) + '.', line);
    }
    getVar(n, line) {
      for (let i = this.frames.length - 1; i >= 0; i--) { const e = this.frames[i].get(n); if (e) return e.v; }
      const m = this.members.get(n); if (m) return m.v;
      const sg = this.signals.get(n); if (sg) return sg;
      const hv = this.host.getProp(n); if (hv !== undefined) return hv;
      if (this.prog.funcs[n]) return new Callable(n);
      if (n === 'Input') return this.Input;
      if (n === 'Vector2') return VEC2_CLASS;
      if (n === 'PI') return Math.PI;
      if (n === 'INF') return Infinity;
      throw new GDError('Nie znam nazwy „' + n + '”. Sprawdź pisownię albo zadeklaruj ją przez var lub const.', line);
    }
    setVar(n, v, line) {
      for (let i = this.frames.length - 1; i >= 0; i--) {
        const e = this.frames[i].get(n);
        if (e) { if (e.c) throw new GDError('„' + n + '” to stała — nie można zmienić jej wartości.', line); this.checkType(e.t, v, n, line); e.v = coerce(e.t, v); return; }
      }
      this.setMember(n, v, line);
    }
    setMember(n, v, line) {
      const m = this.members.get(n);
      if (m) { if (m.c) throw new GDError('„' + n + '” to stała — nie można zmienić jej wartości.', line); this.checkType(m.t, v, n, line); m.v = coerce(m.t, v); return; }
      if (this.host.setProp(n, v, line)) return;
      throw new GDError('Nie można przypisać do „' + n + '”, bo taka zmienna nie istnieje. Zadeklaruj ją: var ' + n + ' = ...', line);
    }
    assign(t, v, line) {
      if (t.k === 'name') return this.setVar(t.n, v, line);
      if (t.k === 'attr') {
        if (t.o.k === 'self') return this.setMember(t.n, v, line);
        const o = this.eval(t.o);
        if (o instanceof Vec2) {
          if (t.n !== 'x' && t.n !== 'y') throw new GDError('Vector2 ma tylko składowe x i y.', line);
          if (!isNum(v)) throw new GDError('Składowe wektora muszą być liczbami, a otrzymano ' + typeOf(v) + '.', line);
          return this.assign(t.o, t.n === 'x' ? new Vec2(v, o.y) : new Vec2(o.x, v), line);
        }
        if (o instanceof Dict) { o.set(t.n, v); return undefined; }
        if (o === SELF) return this.setMember(t.n, v, line);
        if (o && o.gdSet && o.gdSet(t.n, v, line)) return undefined;
        throw new GDError('Nie można ustawić „' + t.n + '” dla wartości typu ' + typeOf(o) + '.', line);
      }
      const o = this.eval(t.o), i = this.eval(t.i);
      if (Array.isArray(o)) { o[this.arrIdx(o, i, line)] = v; return undefined; }
      if (o instanceof Dict) { o.set(i, v); return undefined; }
      if (o instanceof Vec2 && (i === 0 || i === 1)) return this.assign(t.o, i === 0 ? new Vec2(v, o.y) : new Vec2(o.x, v), line);
      throw new GDError('Nie można przypisać elementu w wartości typu ' + typeOf(o) + '.', line);
    }
    arrIdx(o, i, line) {
      if (!isNum(i) || !Number.isInteger(i)) throw new GDError('Indeks tablicy musi być liczbą całkowitą.', line);
      const j = i < 0 ? o.length + i : i;
      if (j < 0 || j >= o.length) throw new GDError('Indeks ' + i + ' jest poza tablicą o rozmiarze ' + o.length + '. Indeksy zaczynają się od 0.', line);
      return j;
    }
    eval(e) {
      switch (e.k) {
        case 'lit': return e.v;
        case 'name': return this.getVar(e.n, e.line);
        case 'self': return SELF;
        case 'node': {
          const n = this.host.getNode(e.path);
          if (!n) throw new GDError('W scenie nie ma węzła „' + e.path + '”. Zajrzyj do drzewa sceny.', e.line);
          return n;
        }
        case 'arr': return e.items.map(x => this.eval(x));
        case 'dict': { const d = new Dict(); for (const [k, v] of e.pairs) d.set(this.eval(k), this.eval(v)); return d; }
        case 'and': return this.truthy(this.eval(e.a)) && this.truthy(this.eval(e.b));
        case 'or': return this.truthy(this.eval(e.a)) || this.truthy(this.eval(e.b));
        case 'not': return !this.truthy(this.eval(e.a));
        case 'tern': return this.truthy(this.eval(e.c)) ? this.eval(e.a) : this.eval(e.b);
        case 'neg': {
          const v = this.eval(e.a);
          if (isNum(v)) return -v;
          if (v instanceof Vec2) return v.mul(-1);
          throw new GDError('Minus nie działa dla typu ' + typeOf(v) + '.', e.line);
        }
        case 'bin': return this.binop(e.op, this.eval(e.a), this.eval(e.b), e.line);
        case 'attr': return this.getAttr(this.eval(e.o), e.n, e.line);
        case 'idx': return this.index(this.eval(e.o), this.eval(e.i), e.line);
        case 'call': return this.call(e);
      }
      throw new GDError('Nieznane wyrażenie.', e.line);
    }
    index(o, i, line) {
      if (Array.isArray(o)) return o[this.arrIdx(o, i, line)];
      if (o instanceof Dict) { if (!o.has(i)) throw new GDError('Słownik nie ma klucza ' + repr(i, true) + '.', line); return o.get(i); }
      if (typeof o === 'string') return o[this.arrIdx([...o], i, line)];
      if (o instanceof Vec2 && (i === 0 || i === 1)) return i === 0 ? o.x : o.y;
      throw new GDError('Nie można użyć [ ] na wartości typu ' + typeOf(o) + '.', line);
    }
    getAttr(o, n, line) {
      if (o === SELF) {
        const m = this.members.get(n); if (m) return m.v;
        if (this.signals.get(n)) return this.signals.get(n);
        const hv = this.host.getProp(n); if (hv !== undefined) return hv;
        if (this.prog.funcs[n]) return new Callable(n);
      } else if (o instanceof Vec2) {
        if (n === 'x' || n === 'y') return o[n];
        if (['normalized', 'length', 'length_squared', 'angle', 'abs', 'distance_to', 'direction_to', 'move_toward', 'rotated', 'dot', 'limit_length'].includes(n)) throw new GDError(n + ' to metoda, więc potrzebuje nawiasów: .' + n + '()', line);
        throw new GDError('Vector2 nie ma właściwości „' + n + '”. Dostępne są x i y.', line);
      } else if (o === VEC2_CLASS) {
        if (VCONST[n]) return VCONST[n];
        throw new GDError('Vector2.' + n + ' nie istnieje. Dostępne: ZERO, ONE, UP, DOWN, LEFT, RIGHT.', line);
      } else if (o instanceof Dict) {
        if (o.has(n)) return o.get(n);
        throw new GDError('Słownik nie ma klucza "' + n + '".', line);
      } else if (o && o.gdGet) {
        const v = o.gdGet(n); if (v !== undefined) return v;
      }
      throw new GDError('Wartość typu ' + typeOf(o) + ' nie ma właściwości „' + n + '”.', line);
    }
    call(e) {
      const args = () => e.args.map(a => this.eval(a));
      if (e.f.k === 'attr') { const o = this.eval(e.f.o); return this.method(o, e.f.n, args(), e.line); }
      if (e.f.k === 'name') {
        const n = e.f.n;
        if (this.prog.funcs[n]) return this.callFunc(n, args(), e.line);
        const a = args();
        if (n === 'Vector2') {
          if (a.length === 0) return VCONST.ZERO;
          if (a.length === 2) return new Vec2(needNum(a[0], 'Vector2()', e.line), needNum(a[1], 'Vector2()', e.line));
          throw new GDError('Vector2() przyjmuje dwie liczby: Vector2(x, y).', e.line);
        }
        if (BUILTINS[n]) return BUILTINS[n].call(this, a, e.line);
        if (n === 'emit_signal') {
          const sg = this.signals.get(String(a[0]));
          if (!sg) throw new GDError('Nie ma sygnału „' + a[0] + '”. Zadeklaruj go: signal ' + a[0], e.line);
          for (const c of sg.conns.slice()) this.callFunc(c.name, a.slice(1), e.line);
          return null;
        }
        const r = this.host.callMethod(n, a, e.line);
        if (r !== NOTFOUND) return r;
        let local; try { local = this.getVar(n, e.line); } catch (x) { local = undefined; }
        if (local instanceof Callable) return this.callFunc(local.name, a, e.line);
        const MH = { normalized: '(target - position).normalized()', length: 'velocity.length()', length_squared: 'velocity.length_squared()', distance_to: 'position.distance_to(target)', direction_to: 'position.direction_to(target)', move_toward: 'position.move_toward(target, speed * delta)', rotated: 'Vector2.RIGHT.rotated(0.5)', dot: 'a.dot(b)', limit_length: 'velocity.limit_length(100)', angle: 'velocity.angle()', to_upper: 'text.to_upper()', to_lower: 'text.to_lower()', append: 'route.append(x)', size: 'route.size()', has: 'MENU.has("melon")', get: 'MENU.get(item, 0)', keys: 'MENU.keys()' };
        if (MH[n]) throw new GDError(n + '() to metoda — wywołuje się ją na wartości, po kropce. Przykład: ' + MH[n] + '. Sama ' + n + '() nie wie, czego dotyczy.', e.line);
        throw new GDError('Nie znam funkcji „' + n + '()”. Sprawdź pisownię — wielkość liter ma znaczenie.', e.line);
      }
      const c = this.eval(e.f);
      if (c instanceof Callable) return this.callFunc(c.name, args(), e.line);
      throw new GDError('Tej wartości nie można wywołać jak funkcji.', e.line);
    }
    method(o, n, a, line) {
      if (o === SELF) {
        if (this.prog.funcs[n]) return this.callFunc(n, a, line);
        const r = this.host.callMethod(n, a, line); if (r !== NOTFOUND) return r;
      } else if (o instanceof Vec2) {
        switch (n) {
          case 'normalized': return o.normalized();
          case 'length': return o.length();
          case 'length_squared': return o.x * o.x + o.y * o.y;
          case 'distance_to': return o.distance_to(needVec(a[0], 'distance_to()', line));
          case 'direction_to': return o.direction_to(needVec(a[0], 'direction_to()', line));
          case 'dot': { const b = needVec(a[0], 'dot()', line); return o.x * b.x + o.y * b.y; }
          case 'abs': return new Vec2(Math.abs(o.x), Math.abs(o.y));
          case 'angle': return Math.atan2(o.y, o.x);
          case 'rotated': { const r = needNum(a[0], 'rotated()', line); return new Vec2(o.x * Math.cos(r) - o.y * Math.sin(r), o.x * Math.sin(r) + o.y * Math.cos(r)); }
          case 'lerp': { const b = needVec(a[0], 'lerp()', line), t = needNum(a[1], 'lerp()', line); return o.add(b.sub(o).mul(t)); }
          case 'move_toward': {
            const b = needVec(a[0], 'move_toward()', line), d = needNum(a[1], 'move_toward()', line);
            const dist = o.distance_to(b); return dist <= d ? b : o.add(b.sub(o).mul(d / dist));
          }
          case 'limit_length': { const l = o.length(), m = a.length ? needNum(a[0], 'limit_length()', line) : 1; return l > m ? o.mul(m / l) : o; }
          case 'is_equal_approx': { const b = needVec(a[0], 'is_equal_approx()', line); return Math.abs(o.x - b.x) < 1e-5 && Math.abs(o.y - b.y) < 1e-5; }
          case 'is_zero_approx': return Math.abs(o.x) < 1e-5 && Math.abs(o.y) < 1e-5;
        }
      } else if (Array.isArray(o)) {
        switch (n) {
          case 'size': return o.length;
          case 'is_empty': return o.length === 0;
          case 'append': case 'push_back': o.push(a[0]); if (o.length > 100000) throw new GDError('Tablica urosła zbyt duża.', line); return null;
          case 'pop_back': return o.length ? o.pop() : null;
          case 'pop_front': return o.length ? o.shift() : null;
          case 'front': return o.length ? o[0] : null;
          case 'back': return o.length ? o[o.length - 1] : null;
          case 'has': return o.some(x => eq(x, a[0]));
          case 'find': return o.findIndex(x => eq(x, a[0]));
          case 'clear': o.length = 0; return null;
          case 'erase': { const i = o.findIndex(x => eq(x, a[0])); if (i >= 0) o.splice(i, 1); return null; }
          case 'insert': o.splice(needNum(a[0], 'insert()', line), 0, a[1]); return null;
          case 'reverse': o.reverse(); return null;
          case 'sort': o.sort((x, y) => (x < y ? -1 : x > y ? 1 : 0)); return null;
          case 'duplicate': return o.slice();
          case 'count': return o.filter(x => eq(x, a[0])).length;
          case 'slice': return o.slice(needNum(a[0], 'slice()', line), a.length > 1 ? needNum(a[1], 'slice()', line) : undefined);
          case 'min': return o.length ? Math.min(...o) : null;
          case 'max': return o.length ? Math.max(...o) : null;
        }
      } else if (o instanceof Dict) {
        switch (n) {
          case 'get': return o.has(a[0]) ? o.get(a[0]) : (a.length > 1 ? a[1] : null);
          case 'has': return o.has(a[0]);
          case 'keys': return o.keys();
          case 'values': return o.values();
          case 'size': return o.size;
          case 'is_empty': return o.size === 0;
          case 'erase': return o.del(a[0]);
        }
      } else if (typeof o === 'string') {
        switch (n) {
          case 'length': return o.length;
          case 'to_upper': return o.toUpperCase();
          case 'to_lower': return o.toLowerCase();
          case 'begins_with': return o.startsWith(String(a[0]));
          case 'ends_with': return o.endsWith(String(a[0]));
          case 'contains': return o.includes(String(a[0]));
          case 'split': return o.split(String(a[0]));
          case 'is_empty': return o.length === 0;
          case 'repeat': return o.repeat(Math.max(0, Math.min(1000, needNum(a[0], 'repeat()', line))));
          case 'capitalize': return o.split(/[ _]+/).map(w => w.charAt(0).toUpperCase() + w.slice(1).toLowerCase()).join(' ');
          case 'strip_edges': return o.trim();
          case 'replace': return o.split(String(a[0])).join(String(a[1]));
          case 'find': return o.indexOf(String(a[0]));
          case 'count': return String(a[0]) ? o.split(String(a[0])).length - 1 : 0;
          case 'substr': return a.length > 1 ? o.substr(needNum(a[0], 'substr()', line), needNum(a[1], 'substr()', line)) : o.substr(needNum(a[0], 'substr()', line));
          case 'left': return o.slice(0, needNum(a[0], 'left()', line));
          case 'right': return o.slice(Math.max(0, o.length - needNum(a[0], 'right()', line)));
          case 'to_int': return parseInt(o, 10) || 0;
          case 'to_float': return parseFloat(o) || 0;
        }
      } else if (o instanceof Signal) {
        if (n === 'connect') {
          if (!(a[0] instanceof Callable)) throw new GDError('connect() oczekuje nazwy funkcji bez nawiasów, np. connect(_on_feeding_zone_body_entered).', line);
          if (!o.conns.some(c => c.name === a[0].name)) o.conns.push(a[0]);
          return 0;
        }
        if (n === 'is_connected') return o.conns.some(c => a[0] instanceof Callable && c.name === a[0].name);
        if (n === 'emit') { for (const c of o.conns.slice()) this.callFunc(c.name, a, line); return null; }
      } else if (o instanceof Callable) {
        if (n === 'call') return this.callFunc(o.name, a, line);
      } else if (o && o.gdCall) {
        const r = o.gdCall(n, a, line, this); if (r !== NOTFOUND) return r;
      }
      throw new GDError('Typ ' + typeOf(o) + ' nie ma metody „' + n + '()”.', line);
    }
    format(f, b, line) {
      const args = Array.isArray(b) ? b.slice() : [b]; let i = 0;
      const out = f.replace(/%(-?\d*)(?:\.(\d+))?([sdif%])/g, (m, w, prec, c) => {
        if (c === '%') return '%';
        if (i >= args.length) throw new GDError('Za mało wartości do sformatowania napisu.', line);
        const v = args[i++]; let s;
        if (c === 's') s = repr(v);
        else {
          if (!isNum(v)) throw new GDError('%' + c + ' oczekuje liczby, a otrzymał ' + typeOf(v) + '.', line);
          s = c === 'f' ? v.toFixed(prec !== undefined ? +prec : 6) : String(Math.trunc(v));
        }
        const wd = parseInt(w || '0', 10);
        return wd > 0 ? s.padStart(wd) : wd < 0 ? s.padEnd(-wd) : s;
      });
      if (i < args.length) throw new GDError('Za dużo wartości do sformatowania napisu.', line);
      return out;
    }
    binop(op, a, b, line) {
      if (op === '%' && typeof a === 'string') return this.format(a, b, line);
      const nn = isNum(a) && isNum(b);
      switch (op) {
        case '+':
          if (nn) return a + b;
          if (typeof a === 'string' && typeof b === 'string') return a + b;
          if (a instanceof Vec2 && b instanceof Vec2) return a.add(b);
          if (Array.isArray(a) && Array.isArray(b)) return a.concat(b);
          break;
        case '-':
          if (nn) return a - b;
          if (a instanceof Vec2 && b instanceof Vec2) return a.sub(b);
          break;
        case '*':
          if (nn) return a * b;
          if (a instanceof Vec2 && isNum(b)) return a.mul(b);
          if (isNum(a) && b instanceof Vec2) return b.mul(a);
          if (a instanceof Vec2 && b instanceof Vec2) return new Vec2(a.x * b.x, a.y * b.y);
          break;
        case '/':
          if (nn || (a instanceof Vec2 && isNum(b))) {
            if (b === 0) throw new GDError('Dzielenie przez zero.', line);
            return nn ? a / b : a.mul(1 / b);
          }
          break;
        case '%':
          if (nn) { if (b === 0) throw new GDError('Reszta z dzielenia przez zero.', line); return a % b; }
          break;
        case '**': if (nn) return Math.pow(a, b); break;
        case '==': return eq(a, b);
        case '!=': return !eq(a, b);
        case '<': case '>': case '<=': case '>=':
          if (nn || (typeof a === 'string' && typeof b === 'string')) {
            return op === '<' ? a < b : op === '>' ? a > b : op === '<=' ? a <= b : a >= b;
          }
          break;
        case 'in':
          if (Array.isArray(b)) return b.some(x => eq(x, a));
          if (b instanceof Dict) return b.has(a);
          if (typeof b === 'string' && typeof a === 'string') return b.includes(a);
          break;
      }
      let hint = '';
      if (op === '+' && (typeof a === 'string') !== (typeof b === 'string')) hint = ' Aby połączyć tekst z liczbą, użyj str(), np. "Mam " + str(3) + " liście".';
      throw new GDError('Operator „' + op + '” nie działa dla typów ' + typeOf(a) + ' i ' + typeOf(b) + '.' + hint, line);
    }
  }

  const api = { GDError, Vec2, Dict, Signal, Callable, SELF, NOTFOUND, tokenize, parse, Interp, repr, typeOf };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  root.GD = api;
})(typeof globalThis !== 'undefined' ? globalThis : this);
