"""Small exact checks for the tree coupling examples. Standard library only."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb


def powerset(items):
    for n in range(len(items) + 1):
        for each in combinations(items, n):
            yield frozenset(each)


def six_jobs():
    leaves = tuple(range(4))
    jobs = tuple(frozenset(pair) for pair in combinations(leaves, 2))
    candidates = list(powerset(leaves))
    profile = [F(0)] * 7
    for active in powerset(jobs):
        price = min(len(h) for h in candidates if all(h & k for k in active))
        m = len(active)
        profile[m] += F(price, comb(6, m))
    assert all(value >= F(2 * m, 5) for m, value in enumerate(profile))
    assert profile[5] == 2

    outcomes = defaultdict(F)
    expected_price = F(0)
    for skip in jobs:
        paid = set(leaves) - skip
        expected_price += F(3, 5) * F(len(paid), 6)
        for job in jobs:
            if skip != job:
                choices = paid & job
                for x in choices:
                    outcomes[job, x] += F(3, 5) * F(1, 6 * len(choices))
    assert all(outcomes[job, x] == F(1, 4) for job in jobs for x in job)
    assert expected_price == F(6, 5)
    print("Six jobs, mean minimum cover by active count:", *profile)
    print("All 12 positive leaf marginals are 1/4; minimax batch cost:", expected_price)


def next_proposal(rows, state):
    envelope = [max(col) for col in zip(*rows)]
    total = sum(envelope)
    for x, e in enumerate(envelope):
        if not e:
            continue
        thresholds = [row[x] / e for row in rows]
        marks = sorted({F(0), F(1), *thresholds})
        for lo, hi in zip(marks, marks[1:]):
            updated = tuple(x if pick is None and thresholds[i] >= hi else pick
                            for i, pick in enumerate(state))
            yield updated, (hi - lo) * e / total


def weighted_rejection():
    rows = ((F(1, 2), F(1, 3), F(1, 6)),
            (F(0), F(1, 4), F(3, 4)),
            (F(2, 5), F(0), F(3, 5)))
    fees = [1, 3, 7]

    @cache
    def finish(state):
        if None not in state:
            return {state: F(1)}
        stay = F(0)
        dest = defaultdict(F)
        for updated, prob in next_proposal(rows, state):
            if updated == state:
                stay += prob
            else:
                for output, tail in finish(updated).items():
                    dest[output] += prob * tail
        return {key: p / (1 - stay) for key, p in dest.items()}

    law = finish((None,) * len(rows))
    assert sum(law.values()) == 1
    for i, row in enumerate(rows):
        for x, q in enumerate(row):
            assert sum(p for out, p in law.items() if out[i] == x) == q
    union = sum(p * sum(fees[x] for x in set(out)) for out, p in law.items())
    envelope_fee = sum(w * max(col) for w, col in zip(fees, zip(*rows)))
    harmonic = sum(F(1, i + 1) for i in range(len(rows)))
    assert envelope_fee <= union <= harmonic * envelope_fee
    print("Weighted nonuniform branch:", len(law), "outputs, exact expected fee",
          union, "and edge lower bound", envelope_fee)


def branching_hierarchy():
    labels = tuple(range(4))
    pairs = tuple(frozenset(pair) for pair in combinations(labels, 2))
    jobs = tuple(product(pairs, repeat=2))
    words = tuple(product(labels, repeat=2))
    for first, second in jobs:
        allowed = {word for word in words if word[0] in first and word[1] in second}
        assert len(allowed) == 4
    assert all(any(a in left and b in right for left, right in jobs) for a, b in words)
    orderings = tuple(permutations(labels))
    positive = defaultdict(int)
    paid = 0
    for root, child in product(orderings, repeat=2):
        output = [(next(x for x in root if x in first),
                   next(x for x in child if x in second)) for first, second in jobs]
        paid += len(set(output))
        for job, leaf in zip(jobs, output):
            positive[job, leaf] += 1
    gate = F(1, 4)
    for (first, second), word in product(jobs, words):
        expected = F(1, 16) if word[0] in first and word[1] in second else F(0)
        assert gate * F(positive[(first, second), word], len(orderings)**2) == expected
    assert gate * F(paid, len(orderings)**2) == F(9, 4)
    print("Two hidden branching levels: 36 product supports, master cost 1,",
          "576 priority tapes, gate sampler cost 9/4; all 576 leaf marginals checked.")

    pair_list = tuple(combinations(labels, 2))
    for split in product(range(5), repeat=6):
        loads = [0] * 4
        for (u, v), n in zip(pair_list, split):
            loads[u] += n
            loads[v] += 4 - n
        assert sum(count >= 2 for count in loads) >= 3
    print("Heavy-child implication checked on all 15,625 ways of routing four jobs per pair.")


if __name__ == "__main__":
    six_jobs()
    weighted_rejection()
    branching_hierarchy()
