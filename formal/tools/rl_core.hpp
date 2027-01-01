// Reverse enumeration of reduced graphs, Section S14 of the supplement.
//   g++ -std=c++17 -O3 -o ranklift ranklift.cpp       (never with -DNDEBUG)
//   ranklift bounds                          print the envelope
//   ranklift base in.g6 out.g6               the tests at level 5
//   ranklift lift m prev.g6 i n out.g6       lift lines i, i+n, ... from level m-1 to level m
//   ranklift test                            delete and restore vertices of random graphs
// Graphs are in graph6 format. The program uses only the standard library.
// It may keep too many graphs. It rejects a graph only for a reason proved in the text.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <unordered_set>
#include <vector>
#ifdef NDEBUG
#error "assertions are part of the check"
#endif
using std::string;
using std::vector;
typedef uint32_t Set;                       // a set of vertices
typedef uint64_t Key;
const int N = 30;

struct Graph { int n = 0; Set a[N] = {}; };
int size(Set s) { return __builtin_popcount(s); }
int first(Set s) { return __builtin_ctz(s); }
Set all(int n) { return (Set(1) << n) - 1; }
void join(Graph &g, int i, int j) { g.a[i] |= 1u << j; g.a[j] |= 1u << i; }
void cut(Graph &g, int i, int j) { g.a[i] &= ~(1u << j); g.a[j] &= ~(1u << i); }
int excess(const Graph &g) {                // edges minus vertices
  int s = 0;
  for (int i = 0; i < g.n; i++) s += size(g.a[i]);
  return s / 2 - g.n;
}
Set closure(const Graph &g, Set inside, Set from) {   // component of inside which contains from
  Set seen = from, todo = from;
  while (todo) {
    int v = first(todo);
    todo &= todo - 1;
    Set t = g.a[v] & inside & ~seen;
    seen |= t; todo |= t;
  }
  return seen;
}

// ---------------------------------------------------------------- envelope
int maxExcess[13], maxOrder[13][64];
bool visited[13][64][32];
void enter(int m, int c, int b) {
  if (m < 5 || c < 1 || b < 4 || visited[m][c][b]) return;
  assert(c < 64 && b < 32);
  visited[m][c][b] = true;
  int order = std::min(b, 2 * c);
  maxOrder[m][c] = std::max(maxOrder[m][c], order);
  maxExcess[m] = std::max(maxExcess[m], c);
  enter(m, c - 1, b);
  enter(m, c, b - 1);
  int top = 2 + (2 * c + order - 1) / order;          // lower bound for the maximum degree
  enter(m - 1, c - top + 1, b - 1);
}
void envelope() {
  for (int d = 9; d <= 10; d++)
    for (int w = 0, n = 2 * d + 4; w <= d; w++)
      if ((n - w) * (2 * w - d) <= 2 * w * (d - w + 1)) enter(d + 2, 5 * d + 3 - (n - w), n - w);
}
bool inside(int m, int c, int b) { return c >= 1 && c <= maxExcess[m] && b <= maxOrder[m][c]; }

// ---------------------------------------------------------------- graph6, invariants, normal form
Graph parse(const string &s) {
  Graph g; g.n = s[0] - 63;
  assert(g.n >= 4 && g.n <= N && (int)s.size() == 1 + (g.n * (g.n - 1) / 2 + 5) / 6);
  int k = 0;
  for (int j = 1; j < g.n; j++) for (int i = 0; i < j; i++, k++)
    if ((s[1 + k / 6] - 63) >> (5 - k % 6) & 1) join(g, i, j);
  return g;
}
string print(const Graph &g) {
  string s(1, char(63 + g.n)); int x = 0, k = 0;
  for (int j = 1; j < g.n; j++) for (int i = 0; i < j; i++) {
    x = 2 * x + (g.a[j] >> i & 1);
    if (++k == 6) { s += char(63 + x); x = k = 0; }
  }
  if (k) s += char(63 + (x << (6 - k)));
  return s;
}
Key mix(Key x) {
  x ^= x >> 31; x *= 0x9e3779b97f4a7c15ULL; x ^= x >> 27; x *= 0x94d049bb133111ebULL;
  return x ^ (x >> 30);
}
// Isomorphic graphs have equal invariants. An accidental equality only keeps a graph.
Key invariant(const Graph &g, int root, int rounds) {
  Key c[N], z[N], sum = 0;
  for (int i = 0; i < g.n; i++) c[i] = mix(1 + size(g.a[i]) + 32 * (i == root));
  while (rounds--) {
    for (int i = 0; i < g.n; i++) {
      Key x = 31 * c[i];
      for (Set t = g.a[i]; t; t &= t - 1) x += c[first(t)];
      z[i] = mix(x);
    }
    std::copy(z, z + g.n, c);
  }
  for (int i = 0; i < g.n; i++) sum += mix(c[i]);
  return sum;
}
Key fine(const Graph &g) {
  Key x = 0;
  for (int i = 0; i < g.n; i++) x += mix(invariant(g, i, 5));
  return x;
}
// Refine an ordered partition and branch. The result is always the graph under a
// permutation. The bound on the leaves may leave duplicates, which do no harm.
struct Normal {
  const Graph *g; Graph best; bool have; int leaves;
  typedef vector<Set> Cells;
  void refine(Cells &p) {
    for (bool again = true; again;) {
      again = false;
      for (size_t i = 0; i < p.size() && !again; i++) {
        Set w = p[i];
        Cells q;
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
    for (size_t i = 0; i < p.size(); i++)
      if (size(p[i]) > 1 && (at < 0 || size(p[i]) < size(p[at]))) at = i;
    if (at < 0) {
      int pos[N]; Graph h; h.n = g->n; leaves++;
      for (int i = 0; i < h.n; i++) pos[first(p[i])] = i;
      for (int i = 0; i < h.n; i++) for (Set t = g->a[i]; t; t &= t - 1) h.a[pos[i]] |= 1u << pos[first(t)];
      if (!have || std::lexicographical_compare(best.a, best.a + h.n, h.a, h.a + h.n)) best = h;
      have = true;
      return;
    }
    for (Set t = p[at]; t; t &= t - 1) {
      Cells q(p);
      q[at] = t & -t;
      q.insert(q.begin() + at + 1, p[at] & ~(t & -t));
      go(q);
    }
  }
  string operator()(const Graph &x) {
    g = &x; have = false; leaves = 0;
    go(Cells{all(x.n)});
    return print(best);
  }
} normal;

// ---------------------------------------------------------------- the rank test
// Rows i_1, i_2, ... such that each has a nonzero entry outside the closed
// neighbourhoods of the previous ones. More than n-m of them contradict the nullity m.
bool rankTooLarge(const Graph &g, int m) {
  Set closed[N], nonzero[N];
  for (int i = 0; i < g.n; i++) {
    closed[i] = g.a[i] | 1u << i;
    nonzero[i] = size(g.a[i]) < m - 2 ? closed[i] : g.a[i];
  }
  for (int i = 0; i < g.n; i++) {
    Set seen = closed[i];
    for (int len = 1;; len++) {
      if (len > g.n - m) return true;
      int next = -1, least = 99;
      for (int j = 0; j < g.n; j++)
        if ((nonzero[j] & ~seen) && size(closed[j] & ~seen) < least) next = j, least = size(closed[j] & ~seen);
      if (next < 0) break;
      seen |= closed[next];
    }
  }
  return false;
}

// ---------------------------------------------------------------- level five
// Every set of n-m+1 columns must contain the supports P, Q of the two signs of a
// kernel vector of minimal support.
struct Supports {
  Graph g; int m; Set positive, nonnegative;
  struct Part { Set p, nb; bool negative, isolable; };
  bool compatible(const Part &x, const Part &y, Set &u) const {
    u = x.p | y.p;
    if ((x.p & y.p) || (x.nb & ~u) != (y.nb & ~u)) return false;
    bool meet = x.nb & y.p;
    if (meet) {
      if (!x.negative || !y.negative) return false;
      if (size(x.p) == 1 && (x.p & nonnegative)) return false;
      if (size(y.p) == 1 && (y.p & nonnegative)) return false;
      return true;
    }
    return x.isolable && y.isolable;
  }
  bool some(Set t, Set &u) const {           // a compatible pair inside t
    vector<Part> parts;
    for (Set p = t; p; p = (p - 1) & t) {
      if (size(p) == 1 && (p & positive)) continue;
      if (closure(g, p, p & -p) != p) continue;
      Part x{p, 0, false, false};
      for (Set s = p; s; s &= s - 1) x.nb |= g.a[first(s)];
      x.negative = size(p | x.nb) >= m + 1;
      x.isolable = size(x.nb & ~p) >= m - 2;
      if (!x.negative && !x.isolable) continue;
      for (const Part &y : parts) if (compatible(x, y, u)) return true;
      parts.push_back(x);
    }
    return false;
  }
  vector<Set> found;
  bool hit(Set t) const { for (Set u : found) if (!(u & ~t)) return true; return false; }
  bool choose(int v, Set t, int k, Set &out) const {   // a k-set without a known support
    if (k == 0) { out = t; return true; }
    if (g.n - v < k) return false;
    Set s = t | 1u << v;
    return (!hit(s) && choose(v + 1, s, k - 1, out)) || choose(v + 1, t, k, out);
  }
  bool possible(const Graph &h, int level) {
    g = h; m = level; positive = nonnegative = 0; found.clear();
    for (int i = 0; i < g.n; i++) {
      if (size(g.a[i]) < m - 2) positive |= 1u << i;
      if (size(g.a[i]) < m) nonnegative |= 1u << i;
    }
    for (Set t, u; choose(0, 0, g.n - m + 1, t);) {
      if (!some(t, u)) return false;
      found.push_back(u);
      if (found.size() > 3000) return true;            // give up and keep the graph
    }
    return true;
  }
} supports;

