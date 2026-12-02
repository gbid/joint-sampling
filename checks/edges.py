"""Small exact checks for the binary neighbor sampling bounds, using only Python."""
from fractions import Fraction
from itertools import permutations, product, combinations


def region_sample(edges, coins):
    """Output one endpoint immediately; edges come in a fixed order."""
    preferred = {}
    choices = []
    for u, v in edges:
        if u not in preferred and v not in preferred:
            preferred[u] = next(coins)
            preferred[v] = not preferred[u]
        elif u not in preferred:
            preferred[u] = not preferred[v]
        elif v not in preferred:
            preferred[v] = not preferred[u]
        choices.append(u if preferred[u] else v)
    return choices


def cycle_orders(n):
    edges = [(i, (i + 1) % n) for i in range(n)]
    tapes = list(product((False, True), repeat=n // 2))
    bounds = []
    for order in permutations(edges):
        outputs = [region_sample(order, iter(tape)) for tape in tapes]
        for (u, _), column in zip(order, zip(*outputs)):
            assert 2 * column.count(u) == len(tapes)
        cost = sum(len(set(row)) for row in outputs)
        bounds.append(Fraction(cost, len(tapes)))
    assert max(bounds) == Fraction(5 * n, 8)
    print(f"C{n}, all edge orders and birth coins: costs {min(bounds)} to {max(bounds)}")


def local_four_cycle():
    labels = range(4)
    pairs = list(combinations(labels, 2))
    labelings = list(permutations(labels))
    tournament_costs = []
    for bits in product(range(2), repeat=len(pairs)):
        choices = {pair: pair[bit] for pair, bit in zip(pairs, bits)}
        cost = 0
        for p in labelings:
            cost += len({choices[tuple(sorted((p[i], p[(i+1) % 4])))] for i in labels})
        tournament_costs.append(Fraction(cost, len(labelings)))
    assert min(tournament_costs) == Fraction(8, 3)
    print(f"C4, all 64 fixed local selectors and 24 labelings: best mean {min(tournament_costs)}")


def balanced_blocks(labels):
    """Enumerate the equally likely concealed matchings, for powers of two."""
    size = len(labels)
    if size == 2:
        yield [tuple(labels)], [[labels[0]], [labels[1]]]
        return
    half = size // 2
    for first, a in balanced_blocks(labels[:half]):
        for second, b in balanced_blocks(labels[half:]):
            for side in range(2):
                for targets0 in permutations(b[1-side]):
                    for targets1 in permutations(b[side]):
                        matching = list(zip(a[0], targets0)) + list(zip(a[1], targets1))
                        yield first + second + matching, [a[0]+b[side], a[1]+b[1-side]]


def regular_cubic():
    costs = []
    for edges, sides in balanced_blocks(list(range(8))):
        assert len(edges) == len({tuple(sorted(e)) for e in edges}) == 12
        used = set()
        for u, v in edges:
            assert (u in sides[0]) != (v in sides[0])
            if u not in used and v not in used:
                used.add(u)
        costs.append(len(used))
    mean = Fraction(sum(costs), len(costs))
    assert mean == Fraction(89, 16)
    print(f"8-key cubic hierarchy, {len(costs)} outcomes: unrestricted greedy mean {mean}")


if __name__ == "__main__":
    cycle_orders(4)
    cycle_orders(6)
    local_four_cycle()
    regular_cubic()
