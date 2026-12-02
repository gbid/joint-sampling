"""Finite exact checks for the hidden-group construction, using only Python."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def master():
    # Two groups, two slots in each group, two jobs, four labels.
    labels = frozenset(range(4))
    cells = tuple(map(frozenset, combinations(labels, 2)))
    arrays = 0
    for first_cells in product(cells, repeat=4):
        rows = {(i, group, slot): cell if slot == 0 else labels - cell
                for (i, group), cell in zip(product(range(2), repeat=2), first_cells)
                for slot in range(2)}
        counts = Counter()
        for group, y in product(range(2), labels):
            paid = set()
            for i in range(2):
                slot, = (s for s in range(2) if y in rows[i, group, s])
                counts[i, group, slot, y] += 1
                paid.add((group, slot, y))
            assert 1 <= len(paid) <= 2
        for (i, group, slot), row in rows.items():
            for y in labels:
                assert counts[i, group, slot, y] == int(y in row)
        arrays += 1
    print(f"Master coupling: checked every path marginal on {arrays} equipartition arrays.")


def repeated_group():
    # The next fresh name depends on both the previous name and revealed slot.
    collisions = 0
    assignments = 0
    for name_to_slot in permutations(range(6)):
        groups = []
        fresh = list(range(6))
        choice_index = 2
        for _ in range(3):
            name = fresh.pop(choice_index)
            slot = name_to_slot[name]
            groups.append(slot // 2)
            choice_index = (2 * name + slot + 1) % len(fresh)
        collisions += len(set(groups)) < 3
        assignments += 1
    risk = Fraction(collisions, assignments)
    assert risk == 1 - Fraction(4, 5) * Fraction(2, 4)
    print(f"Adaptive three-name inspection: repeat probability {risk} on all {assignments} bijections.")


def grouped_coverage():
    # H uses two labels at one branch and one label at a different group's branch.
    cells = list(map(frozenset, combinations(range(6), 3)))
    hit = [bool(a & {0, 1} or b & {2}) for a, b in product(cells, repeat=2)]
    miss_one = Fraction(comb(4, 3), comb(6, 3)) * Fraction(1, 2)
    assert Fraction(hit.count(False), len(hit)) == miss_one
    hit_both = sum(first and second for first, second in product(hit, repeat=2))
    assert Fraction(hit_both, len(hit) ** 2) == (1 - miss_one) ** 2
    print(f"Three fixed paths: single-job miss {miss_one}, two-job cover {(1 - miss_one) ** 2}.")


if __name__ == "__main__":
    master()
    repeated_group()
    grouped_coverage()
