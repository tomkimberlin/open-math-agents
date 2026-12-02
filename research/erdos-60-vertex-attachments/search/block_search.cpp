// Exhaustive fixed-edge replacement on a vertex block. C++17, GCC or Clang.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Graph = std::vector<Mask>;
using Block = std::vector<int>;

static Mask bit(int i) { return Mask{1} << i; }
static int count(Mask x) { return __builtin_popcountll(x); }
static int first(Mask x) { return __builtin_ctzll(x); }  // x must be nonzero
static int chooseTwo(int n) { return n * (n - 1) / 2; }

static void addEdge(Graph &g, int a, int b) {
    g[a] |= bit(b);
    g[b] |= bit(a);
}

static int edgeCount(const Graph &g) {
    int degreeSum = 0;
    for (Mask neighbors : g) degreeSum += count(neighbors);
    return degreeSum / 2;
}

static int squareCount(const Graph &g) {
    int twice = 0;
    for (int i = 0; i < int(g.size()); ++i) {
        for (int j = 0; j < i; ++j) twice += chooseTwo(count(g[i] & g[j]));
    }
    return twice / 2;  // Each square has two pairs of opposite vertices.
}

static Graph readGraph(const char *path) {
    std::ifstream in(path);
    int n, m;
    if (!(in >> n >> m) || n < 1 || n > 63 || m < 0 || m > chooseTwo(n))
        throw std::runtime_error("invalid graph header");
    Graph graph(n);
    for (int e = 0; e < m; ++e) {
        int a, b;
        if (!(in >> a >> b) || a < 0 || a >= b || b >= n || (graph[a] & bit(b)))
            throw std::runtime_error("invalid or repeated edge");
        addEdge(graph, a, b);
    }
    std::string extra;
    if (in >> extra) throw std::runtime_error("extra graph data");
    return graph;
}

static void writeGraph(const Graph &g, const char *path) {
    std::ofstream out(path);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    out << g.size() << ' ' << edgeCount(g) << '\n';
    for (int i = 0; i < int(g.size()); ++i) {
        for (int j = 0; j < i; ++j) {
            if (g[i] & bit(j)) out << j << ' ' << i << '\n';
        }
    }
}

static std::vector<Graph> internalShapes(int k) {
    // Permuting only the free vertices leaves the labeled complement fixed.
    std::vector<Graph> shapes;
    for (int code = 0; code < (1 << chooseTwo(k)); ++code) {
        Graph shape(k);
        int pos = 0;
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < i; ++j, ++pos) {
                if (code & (1 << pos)) addEdge(shape, i, j);
            }
        }
        Block perm(k);
        std::iota(perm.begin(), perm.end(), 0);
        bool least = true;
        do {
            pos = 0;
            int otherCode = 0;
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < i; ++j, ++pos) {
                    if (shape[perm[i]] & bit(perm[j])) otherCode |= 1 << pos;
                }
            }
            if (otherCode < code) { least = false; break; }
        } while (std::next_permutation(perm.begin(), perm.end()));
        if (least) shapes.push_back(shape);
    }
    return shapes;
}

// A possible neighborhood in the fixed complement for one free vertex.
struct Row {
    Mask members = 0;
    int unaryCost = 0;
    Mask adjacent = 0;       // adjacent to at least one member in the fixed graph
    Mask twiceAdjacent = 0;  // adjacent to at least two members
};

class BlockSearch {
    const Block &block;
    Graph fixed, shape;
    Mask outside = 0;
    const int seedEdges, target, k;
    int maxRowSize = 0;
    std::vector<std::vector<Row>> rowsBySize;
    std::vector<Row> chosen;

    void enumerateRows(Mask allowed, const Row &row, int degree, int budget) {
        rowsBySize[degree].push_back(row);
        maxRowSize = std::max(maxRowSize, degree);
        while (allowed) {
            const int vertex = first(allowed);
            allowed &= allowed - 1;
            int cost = row.unaryCost;
            for (Mask other = row.members; other; other &= other - 1)
                cost += count(fixed[vertex] & fixed[first(other)]);
            if (cost > budget) continue;
            Row next{row.members | bit(vertex), cost, row.adjacent | fixed[vertex],
                     row.twiceAdjacent | (row.adjacent & fixed[vertex])};
            enumerateRows(allowed, next, degree + 1, budget);
        }
    }

    // May return a lower bound instead of the exact count only if already over budget.
    int pairCost(int i, int j, const Row &a, const Row &b, int budget) const {
        const int common = count(a.members & b.members);
        int cost = chooseTwo(common) + common * count(shape[i] & shape[j]);
        if (cost > budget || !(shape[i] & bit(j))) return cost;
        const int lower = count(a.adjacent & b.members);
        if (cost + lower > budget || !(a.twiceAdjacent & b.members)) return cost + lower;
        for (Mask m = b.members; m; m &= m - 1) cost += count(fixed[first(m)] & a.members);
        return cost;
    }

    bool assignRows(int i, int edgesLeft, int budget) {
        if (i == k) return edgesLeft == 0;
        const int minSize = std::max(0, edgesLeft - (k - i - 1) * maxRowSize);
        const int maxSize = std::min(edgesLeft, maxRowSize);
        for (int degree = maxSize; degree >= minSize; --degree) {
            for (const Row &row : rowsBySize[degree]) {
                int cost = row.unaryCost;
                for (int j = 0; j < i && cost <= budget; ++j)
                    cost += pairCost(i, j, row, chosen[j], budget - cost);
                if (cost > budget) continue;
                chosen[i] = row;
                if (assignRows(i + 1, edgesLeft - degree, budget - cost)) return true;
            }
        }
        return false;
    }

public:
    BlockSearch(const Graph &seed, const Block &freeVertices, int targetCount)
        : block(freeVertices), fixed(seed), seedEdges(edgeCount(seed)), target(targetCount),
          k(int(block.size())), rowsBySize(seed.size() + 1), chosen(k) {
        outside = bit(int(seed.size())) - 1;
        for (int v : block) outside &= ~bit(v);
        for (int i = 0; i < int(seed.size()); ++i)
            fixed[i] = (outside & bit(i)) ? (fixed[i] & outside) : 0;
    }

    int fixedSquares() const { return squareCount(fixed); }

    bool find(const std::vector<Graph> &shapes, int budget) {
        enumerateRows(outside, {}, 0, budget);
        const int variableEdges = seedEdges - edgeCount(fixed);
        for (const Graph &candidate : shapes) {
            shape = candidate;
            const int edgesLeft = variableEdges - edgeCount(shape);
            const int remaining = budget - squareCount(shape);
            if (edgesLeft >= 0 && edgesLeft <= k * maxRowSize && remaining >= 0 &&
                assignRows(0, edgesLeft, remaining)) return true;
        }
        return false;
    }

    Graph witness() const {
        Graph result = fixed;
        for (int i = 0; i < k; ++i) {
            for (Mask m = chosen[i].members; m; m &= m - 1) addEdge(result, block[i], first(m));
            for (int j = 0; j < i; ++j) {
                if (shape[i] & bit(j)) addEdge(result, block[i], block[j]);
            }
        }
        if (edgeCount(result) != seedEdges || squareCount(result) > target)
            throw std::logic_error("invalid witness reconstruction");
        return result;
    }
};

static bool nextBlock(Block &block, int n) {
    const int k = int(block.size());
    for (int i = k - 1; i >= 0; --i) {
        if (block[i] == n - k + i) continue;
        ++block[i];
        for (int j = i + 1; j < k; ++j) block[j] = block[j - 1] + 1;
        return true;
    }
    return false;
}

int main(int argc, char **argv) {
    try {
        if (argc != 5) throw std::runtime_error("usage: block_search GRAPH BLOCK_SIZE MAX_SQUARES WITNESS");
        const Graph seed = readGraph(argv[1]);
        const int k = std::stoi(argv[2]), target = std::stoi(argv[3]);
        const int n = int(seed.size());
        if (k < 1 || k > 4 || k > n || target < 0) throw std::runtime_error("invalid search parameters");
        const auto shapes = internalShapes(k);
        Block block(k);
        std::iota(block.begin(), block.end(), 0);
        int fixedOverBudget = 0, exhausted = 0;
        do {
            BlockSearch search(seed, block, target);
            const int budget = target - search.fixedSquares();
            if (budget < 0) {
                ++fixedOverBudget;
            } else if (search.find(shapes, budget)) {
                writeGraph(search.witness(), argv[4]);
                std::cout << "FOUND block";
                for (int v : block) std::cout << ' ' << v;
                std::cout << '\n';
                return 0;
            } else {
                ++exhausted;
            }
        } while (nextBlock(block, n));
        std::cout << "EXHAUSTED n=" << n << " m=" << edgeCount(seed)
                  << " seed_squares=" << squareCount(seed) << " blocks=" << fixedOverBudget + exhausted
                  << " fixed_over_budget=" << fixedOverBudget << " searched=" << exhausted << '\n';
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
