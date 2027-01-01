// SPDX-License-Identifier: LicenseRef-MITNC-1.0
// Certificates for the graph search of ContactProofs/Search.
//   g++ -std=c++17 -O2 -pthread -o gen gen.cpp ; ./gen outdir [last level]
// The output is not trusted. The checker in Lean mirrors the functions kills, less, fits.
#include "rl_core.hpp"
#include <atomic>
#include <map>
#include <random>
#include <thread>
typedef std::mt19937 Rng;
struct Named { Graph g; vector<int> pos; };                 // normal form, and new label of each vertex
struct Canon {
  const Graph *g; Graph best; vector<int> bp; bool have; int leaves;
  typedef vector<Set> Cells;
  void refine(Cells &p) {
    for (bool again = true; again;) {
      again = false;
      for (size_t i = 0; i < p.size() && !again; i++) {
        Set w = p[i]; Cells q;
        for (Set c : p) {
          if (!(c & (c - 1))) { q.push_back(c); continue; }
          Set part[N + 1] = {};
          for (Set t = c; t; t &= t - 1) part[size(g->a[first(t)] & w)] |= t & -t;
          for (Set x : part) if (x) q.push_back(x);
        }
        if (q.size() > p.size()) { p.swap(q); again = true; }
      }
    }
  }
  void go(Cells p) {
    if (leaves > 3000) return;
    refine(p);
    int at = -1;
    for (size_t i = 0; i < p.size(); i++) if (size(p[i]) > 1 && (at < 0 || size(p[i]) < size(p[at]))) at = i;
    if (at < 0) {
      vector<int> pos(g->n); Graph h; h.n = g->n; leaves++;
      for (int i = 0; i < h.n; i++) pos[first(p[i])] = i;
      for (int i = 0; i < h.n; i++) for (Set t = g->a[i]; t; t &= t - 1) h.a[pos[i]] |= 1u << pos[first(t)];
      if (!have || std::lexicographical_compare(best.a, best.a + h.n, h.a, h.a + h.n)) best = h, bp = pos;
      have = true; return;
    }
    for (Set t = p[at]; t; t &= t - 1) {
      Cells q(p); q[at] = t & -t; q.insert(q.begin() + at + 1, p[at] & ~(t & -t)); go(q);
    }
  }
  Named operator()(const Graph &x) {
    g = &x; have = false; leaves = 0; best = Graph(); best.n = x.n; bp.clear();
    if (x.n) go(Cells{all(x.n)});
    return {best, bp};
  }
};
string key(const Graph &g) { return string((const char *)g.a, 4 * g.n) + char(g.n); }

struct Cert { Set Y, W, Z; int s, a; vector<int> dig; };
struct Hit { Set S; Graph g; int k; vector<int> dig; };
struct Move { int id, k; vector<int> dig; };
struct Node { vector<Cert> cs; vector<Hit> hs; vector<Move> ms; long cost = 0, leaves = 0, hard = 0; };
struct Table { std::map<string, int> at; vector<Graph> g; int H = 0;
  int add(const Graph &x) { auto [i, fresh] = at.insert({key(x), (int)g.size()}); if (fresh) g.push_back(x); return i->second; } };

// ---- mirror of the checker. rows are closed, n labels, level r
struct Rows { int n; Set c[N]; };
Rows closedRows(const Graph &g) { Rows R; R.n = g.n; for (int i = 0; i < g.n; i++) R.c[i] = g.a[i] | 1u << i; return R; }
bool apart(const Rows &R, Set P) { return closure(*(Graph *)&R, P, 1u << (31 - __builtin_clz(P))) != P; }
bool refute(const Rows &R, int r, int n, Set P, Set cP, Set Q, Set cQ) {
  if (!P || !Q) return true;
  if ((cP ^ cQ) & (all(n) ^ (P | Q))) return true;
  if (!(cP & Q) ? size(cP) + 3 <= r + size(P) : size(cP) <= r || size(cQ) <= r) return true;
  return apart(R, P) || apart(R, Q);
}
bool split(const Rows &R, int r, const int *d, int a, Set P, Set cP, Set Q, Set cQ) {
  if (!a) return refute(R, r, R.n, P, cP, Q, cQ);
  Set b = 1u << d[0];
  return split(R, r, d + 1, a - 1, P, cP, Q, cQ) && split(R, r, d + 1, a - 1, P | b, cP | R.c[d[0]], Q, cQ) &&
         split(R, r, d + 1, a - 1, P, cP, Q | b, cQ | R.c[d[0]]);
}
bool kills(const Rows &R, int r, Set S, const Cert &c, bool filter = true) {
  if (filter && (S & c.Y) != c.W) return false;
  Set Z = c.Z;
  for (int i = 0; i < c.s; i++) {
    int x = c.dig[i]; Set t = R.c[x] & Z;
    if (!t || (t & (t - 1))) return false;
    if ((Z >> x & 1) && size(R.c[x]) + 2 > r) return false;
    Z ^= t;
  }
  if (!c.a) return Z && !(Z & (Z - 1));
  Set cov = 0; for (int i = 0; i < c.a; i++) cov |= 1u << c.dig[c.s + i];
  return !(Z & ~cov) && split(R, r, &c.dig[c.s], c.a, 0, 0, 0, 0);
}
// ---- search for certificates
void mask(const Rows &R, int r, Set S, Cert &c) {     // the part of S that the certificate looks at
  int v = R.n - 1; Set Y = 0, Z = c.Z;
  for (int i = 0; i < c.s; i++) {
    int x = c.dig[i]; Set t = R.c[x] & Z;
    if (x == v) Y |= Z & ~(1u << v); else if (Z >> v & 1) Y |= 1u << x;
    if ((Z >> x & 1) && x != v && size(R.c[x] & ~(1u << v)) + 3 > r) Y |= 1u << x;
    Z ^= t;
  }
  if (c.a) { for (int i = 0; i < c.a; i++) Y |= 1u << c.dig[c.s + i]; if (Y >> v & 1) Y = all(v); }
  Y &= all(v); c.Y = Y; c.W = S & Y;
}
bool candidate(const Rows &R, int r, Set S, Rng &rng, int noise, int start, Cert &c) {
  int n = R.n, need = n - r + 1; Set low = 0;
  for (int i = 0; i < n; i++) if (size(R.c[i]) + 2 <= r) low |= 1u << i;
  Set seen = 0, Z = 0; vector<int> rows; vector<Set> seens{0}; vector<int> ws;
  while ((int)rows.size() < need - 1) {
    int nx = -1, best = 1 << 30;
    if (rows.empty() && start >= 0) nx = start;
    else for (int j = 0; j < n; j++) {
      Set t = R.c[j] & ~seen; if (!(low >> j & 1)) t &= ~(1u << j);
      if (!t) continue;
      int cost = 64 * size(R.c[j] & ~seen) + (noise ? rng() % noise : 0) + (j == n - 1 ? 8 : 0);
      if (cost < best) best = cost, nx = j;
    }
    if (nx < 0) break;
    Set t = R.c[nx] & ~seen; if (!(low >> nx & 1)) t &= ~(1u << nx);
    if (!t) break;
    Set nv = t & ~(1u << (n - 1)), pickFrom = nv ? nv : t;
    int k = rng() % size(pickFrom); while (k--) pickFrom &= pickFrom - 1;
    ws.push_back(first(pickFrom)); rows.push_back(nx); seen |= R.c[nx]; seens.push_back(seen);
  }
  for (int a : {1, 2, 3}) {
    int s = need - a; if (s < 0 || s > (int)rows.size()) continue;
    Set U = all(n) & ~seens[s]; if (a > 1) U &= low;
    if (size(U) < a) continue;
    c.Z = 0; c.dig.clear(); for (int i = 0; i < s; i++) c.Z |= 1u << ws[i], c.dig.push_back(rows[i]);
    c.s = s; c.a = a == 1 ? 0 : a;
    for (int i = 0; i < a; i++) {
      Set V = U; if (V & ~(1u << (n - 1))) V &= ~(1u << (n - 1));
      int k = rng() % size(V); while (k--) V &= V - 1;
      int u = first(V); U &= ~(1u << u); c.Z |= 1u << u; if (a > 1) c.dig.push_back(u);
    }
    if (!kills(R, r, S, c, false)) continue;
    mask(R, r, S, c); return true;
  }
  return false;
}
struct Finder : Supports {                              // any set without a compatible pair
  bool find(const Graph &h, int level, Set &out) {
    g = h; m = level; positive = nonnegative = 0; found.clear();
    for (int i = 0; i < g.n; i++) { if (size(g.a[i]) < m - 2) positive |= 1u << i; if (size(g.a[i]) < m) nonnegative |= 1u << i; }
    for (Set t, u; choose(0, 0, g.n - m + 1, t);) {
      if (!some(t, u)) { out = t; return true; }
      found.push_back(u); if (found.size() > 3000) return false;
    }
    return false;
  }
};
int misses = 0;
bool general(const Graph &g, const Rows &R, int r, Set S, Finder &F, Cert &best) {
  Set Z0; if (!F.find(g, r, Z0)) return false;
  int n = g.n, need = n - r + 1, count = 0; best.a = 99;
  auto attempt = [&](Set Z) {
    Cert c; c.Z = Z; c.s = 0; Set u;
    for (bool more = true; more;) { more = false;
      for (int x = 0; x < R.n; x++) { Set t = R.c[x] & Z; if (!t || (t & (t - 1)) || ((Z >> x & 1) && size(R.c[x]) + 2 > r)) continue;
        if (Z == t) break; Z ^= t; c.dig.push_back(x); c.s++; more = true; } }
    if (!(Z & (Z - 1))) c.a = 0; else { c.a = size(Z); for (Set t = Z; t; t &= t - 1) c.dig.push_back(first(t)); }
    if (c.a < best.a && c.a < 9 && kills(R, r, S, c, false)) { mask(R, r, S, c); best = c; }
  };
  attempt(Z0);
  for (Set Z = all(need); Z < 1u << n && best.a > 2 && count < 4000; count++) {
    attempt(Z); Set c = Z & -Z, q = Z + c; Z = (((q ^ Z) >> 2) / c) | q; }
  if (best.a == 99) { misses++; return false; }
  return true;
}
int ahist[14][12];
// ---- one graph
struct Run { int r, delta, b, b4; bool moves; int B; };
int edges(const Graph &g) { return excess(g) + g.n; }
void attach(const Run &q, const Graph &k, Node &out, Rng &rng, Finder &F) {
  int n = k.n, s = 2 * edges(k); vector<Set> L;
  for (int D = 0; D <= n; D++) {
    int t = s + 2 * D; if (t > (D == 4 ? q.b4 : q.b) || t > D * (n + 1)) continue;
    Set need = 0; vector<int> fr; bool ok = true;
    for (int i = 0; i < n; i++) { int d = size(k.a[i]);
      if (d + 1 == q.delta) need |= 1u << i; else if (d < q.delta || d > D) { ok = false; break; } else if (d != D) fr.push_back(i); }
    int m = D - size(need); if (!ok || m < 0 || (int)fr.size() < m) continue;
    vector<int> id(m); for (int i = 0; i < m; i++) id[i] = i;
    while (1) {
      Set S = need; for (int i : id) S |= 1u << fr[i]; L.push_back(S);
      int i = m - 1; while (i >= 0 && id[i] == (int)fr.size() - m + i) i--; if (i < 0) break;
      for (id[i]++, i++; i < m; i++) id[i] = id[i - 1] + 1;
    }
  }
  out.leaves = L.size(); if (L.empty()) return;
  std::shuffle(L.begin(), L.end(), rng);
  auto graph = [&](Set S) { Graph g = k; g.n++; for (Set t = S; t; t &= t - 1) join(g, first(t), n); return g; };
  vector<char> done(L.size(), 0);
  for (size_t i = 0; i < L.size(); i++) if (!done[i]) {
    Graph g = graph(L[i]); Rows R = closedRows(g); Set S = L[i] | 1u << n;
    Cert best; long score = -1; bool live = q.r < 3;
    if (!live) {
      vector<size_t> sample; for (size_t j = i; j < L.size() && sample.size() < 200; j++) if (!done[j]) sample.push_back(j);
      int tries = L.size() > 2000 ? 200 : 40, got = 0;
      for (int t = 0; t < 400 && got < tries; t++) {
        Cert c; if (!candidate(R, q.r, S, rng, t < g.n ? 0 : t < 100 ? 65 : 200, t < g.n ? t : -1, c)) continue;
        got++; long w = 0;
        for (size_t j : sample) if (((L[j] | 1u << n) & c.Y) == c.W) { Rows Q = closedRows(graph(L[j])); if (kills(Q, q.r, L[j] | 1u << n, c)) w++; }
        w = w * 100 - (c.a == 0 ? 0 : c.a == 2 ? 15 : 40);
        if (w > score) score = w, best = c;
      }
      if (score < 0) { if (general(g, R, q.r, S, F, best)) score = 0, out.hard++, ahist[q.r][best.a]++; else live = true; }
    }
    if (live) { Hit h; h.S = S; h.g = g; out.hs.push_back(h); done[i] = 1; continue; }
    out.cs.push_back(best);
    for (size_t j = i; j < L.size(); j++) if (!done[j]) { Set S2 = L[j] | 1u << n; if ((S2 & best.Y) != best.W) continue;
      if (kills(closedRows(graph(L[j])), q.r, S2, best)) done[j] = 1; }
    assert(done[i]);
  }
  for (Set S0 : L) { Set S = S0 | 1u << n; for (auto &c : out.cs) { out.cost++; if ((S & c.Y) != c.W) continue; out.cost += 6 * c.s; int p = 1; for (int i = 0; i < c.a; i++) p *= 3; if (c.a) out.cost += 6 * p; if (kills(closedRows(graph(S0)), q.r, S, c)) break; } }
}
vector<int> codeFrom(const Named &x) { vector<int> inv(x.pos.size()); for (size_t i = 0; i < x.pos.size(); i++) inv[x.pos[i]] = i; std::reverse(inv.begin(), inv.end()); return inv; }
// digit of label n-1 comes first
template <class F> void allMoves(const Graph &g, int B, F f) {
  int n = g.n; if (2 * n + 3 >= B) return;
  auto test = [&](const Graph &k, int id) { int p = 0, q = 0; for (int i = 0; i < k.n; i++) { int d = size(k.a[i]); p += d + 2 * std::max(0, 3 - d); q += d + 2 * std::max(0, 4 - d); }
    if (p <= 2 * B - 10 && q <= 2 * B) f(k, id); };
  Graph k = g; k.n++; test(k, 0);
  for (int a = 0; a < n; a++) { Graph ka = k; join(ka, a, n); test(ka, a + 1);
    for (int b = 0; b < a; b++) if (g.a[a] >> b & 1) { Graph kb = ka; join(kb, b, n); int id = a + 1 + 32 * (b + 1);
      test(kb, id); { Graph x = kb; cut(x, a, b); test(x, id + 32768); }
      for (int c = 0; c < b; c++) if ((g.a[a] >> c & 1) && (g.a[b] >> c & 1)) { Graph kc = kb; join(kc, c, n); int id3 = id + 1024 * (c + 1);
        for (int m = 0; m < 8; m++) { Graph x = kc; if (m & 1) cut(x, a, b); if (m & 2) cut(x, a, c); if (m & 4) cut(x, b, c); test(x, id3 + 32768 * m); } } } }
}
// ---- output
string hexBits(const vector<bool> &b) { string s; for (size_t i = 0; i < b.size(); i += 4) { int x = 0; for (int j = 0; j < 4; j++) if (i + j < b.size() && b[i + j]) x |= 1 << j; s += "0123456789abcdef"[x]; }
  while (s.size() > 1 && s.back() == '0') s.pop_back(); if (s.empty()) s = "0"; std::reverse(s.begin(), s.end()); return s; }
string hexDigits(const vector<int> &d) { vector<bool> b; for (int x : d) for (int j = 0; j < 5; j++) b.push_back(x >> j & 1); return hexBits(b); }
string hexGraph(const Graph &g) { vector<bool> b; for (int i = 0; i < g.n; i++) for (int j = 0; j < 32; j++) b.push_back((g.a[i] | 1u << i) >> j & 1); return hexBits(b); }

std::map<int, std::map<int, Table>> T;
string dir;
void level(const Run &q, int n) {                                   // attach to all graphs in T[q.r-1][n]
  Table &src = T[q.r == 2 ? 2 : q.r - 1][n]; vector<Node> out(src.g.size());
  std::atomic<size_t> next{0}; vector<std::thread> th;
  for (int t = 0; t < 4; t++) th.emplace_back([&] { Finder F; for (size_t i; (i = next++) < src.g.size();) { Rng rng(i * 1000 + n); attach(q, src.g[i], out[i], rng, F); } });
  for (auto &t : th) t.join();
  Canon canon; Table &dst = T[q.r][n + 1];
  long L = 0, C = 0, H = 0, M = 0, X = 0, W = 0;
  for (size_t i = 0; i < out.size(); i++) {
    for (auto &h : out[i].hs) { Named x = canon(h.g); h.k = dst.add(x.g); h.dig = codeFrom(x); }
    if (q.moves) allMoves(src.g[i], q.B, [&](const Graph &k, int id) { Named x = canon(k); Table &nx = T[q.r - 1][n + 1]; auto it = nx.at.find(key(x.g)); assert(it != nx.at.end()); out[i].ms.push_back({id, it->second, codeFrom(x)}); });
    L += out[i].leaves; C += out[i].cs.size(); H += out[i].hs.size(); M += out[i].ms.size(); X += out[i].hard; W += out[i].cost;
  }
  dst.H = dst.g.size();
  std::ofstream f(dir + "/D_" + std::to_string(q.r) + "_" + std::to_string(n));
  char s[99];
  for (auto &d : out) { long cost = d.cost + 30 * (long)(d.hs.size() + d.ms.size()) + 60; f << cost << " ";
    sprintf(s, "%zx", d.cs.size()); f << s;
    for (auto &c : d.cs) { sprintf(s, " %x %x %x %x %x ", c.Y, c.W, c.Z, c.s, c.a); f << s << hexDigits(c.dig); }
    sprintf(s, " %zx", d.hs.size()); f << s; for (auto &h : d.hs) { sprintf(s, " %x %x ", h.S, h.k); f << s << hexDigits(h.dig); }
    sprintf(s, " %zx", d.ms.size()); f << s; for (auto &h : d.ms) { sprintf(s, " %x %x ", h.id, h.k); f << s << hexDigits(h.dig); }
    f << "\n"; }
  printf("r%d n%d graphs %zu leaves %ld certs %ld general %ld hits %ld moves %ld cost %ld -> %d\n", q.r, n, src.g.size(), L, C, X, H, M, W, dst.H); fflush(stdout);
}
int main(int c, char **v) {
  dir = v[1]; int last = c > 2 ? atoi(v[2]) : 13;
  Graph e; T[2][0].add(e); T[2][0].H = 1;
  for (int n = 0; n < 7; n++) level({2, 0, 14, 14, false, 0}, n);
  for (int n = 3; n <= 7; n++) level({3, 1, 20, 20, false, 0}, n);
  for (int n = 4; n <= 8; n++) level({4, 2, 28, 28, false, 0}, n);
  for (int n = 5; n <= 9; n++) level({5, 3, 36, 36, false, 0}, n);
  for (int n = 6; n <= 10; n++) level({6, 4, 46, 46, false, 0}, n);
  for (int r = 7; r <= last; r++) {
    int B = 5 * r - 7; Canon canon;
    for (int n = 1; 2 * n + 3 <= B + 1 && n < 30; n++) if (T[r - 1].count(n)) { auto src = T[r - 1][n].g; for (auto &g : src) allMoves(g, B, [&](const Graph &k, int) { T[r - 1][n + 1].add(canon(k).g); }); }
    for (int n = r; n < 30; n++) if (T[r - 1].count(n) && T[r - 1][n].g.size()) level({r, 4, 2 * B, 2 * B - 2, true, B}, n);
  }
  std::ofstream m(dir + "/meta");
  for (auto &[r, x] : T) for (auto &[n, t] : x) if (t.g.size()) { m << r << " " << n << " " << t.H << " " << t.g.size() << "\n"; std::ofstream f(dir + "/T_" + std::to_string(r) + "_" + std::to_string(n)); for (auto &g : t.g) f << hexGraph(g) << "\n"; }
  for (int r = 3; r < 14; r++) { printf("a%d", r); for (int x : ahist[r]) printf(" %d", x); puts(""); }
  printf("misses %d\n", misses);
}
