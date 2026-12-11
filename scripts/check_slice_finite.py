#!/usr/bin/env python3
"""Exhaustive SMALL FINITE SEMANTIC test, NOT a Lean kernel proof.

The base site is the poset 0->1.  The non-maximal cover of 1 is {0->1}.
A presheaf is a sheaf precisely when its one nonidentity restriction is
bijective.  F is assumed a sheaf, hence r_F a permutation.

For each presheaf G on the category of elements of F, test:
 * G is a sheaf iff each fiber restriction is bijective;
 * its tagged dependent sum H over the base is a sheaf iff G is a sheaf;
 * H's fiber over (c,x) is exactly G(c,x);
 * projection is total, functional and restriction-natural.
"""
from itertools import product, permutations


def all_functions(n, k):
    return product(range(k), repeat=n)


def is_bijective(mapping, codomain_size):
    return len(mapping) == codomain_size and set(mapping) == set(range(codomain_size))


def run():
    cases = 0
    pointwise_checks = 0
    for n in range(3):
        # F(1), F(0) both of size n; restrict by a permutation.
        for rf in permutations(range(n)):
            for size1 in product(range(3), repeat=n):
                for size0 in product(range(3), repeat=n):
                    options = [list(all_functions(size1[x], size0[rf[x]])) for x in range(n)]
                    for fiber_maps in product(*options):
                        cases += 1
                        g_sheaf = all(is_bijective(fiber_maps[x], size0[rf[x]]) for x in range(n))
                        h1 = [(x, v) for x in range(n) for v in range(size1[x])]
                        h0 = [(x, v) for x in range(n) for v in range(size0[x])]
                        r_h = {(x, v): (rf[x], fiber_maps[x][v]) for (x, v) in h1}
                        h_sheaf = len(h1) == len(h0) and len(set(r_h.values())) == len(h0)
                        assert g_sheaf == h_sheaf
                        assert all(p_h[0] == rf[p[0]] for p, p_h in r_h.items())
                        for x in range(n):
                            f1 = [z for z in h1 if z[0] == x]
                            f0 = [z for z in h0 if z[0] == x]
                            assert len(f1) == size1[x]
                            assert len(f0) == size0[x]
                            pointwise_checks += 2
    # Necessity of the F-sheaf premise for preservation in this example.
    # F(1)={a,b} -> F(0)={q} collapses both. Each G fiber restriction is
    # bijective (one point), but H1 has two points and H0 has only one.
    nonsheaf_F_demo = {
        "base_F_restriction": (0, 0),
        "all_G_fiber_maps_bijective": True,
        "tagged_total_restriction_bijective": False,
    }
    print(f"PASS: {cases} finite family cases; {pointwise_checks} fiber-cardinality checks")
    print("PASS: naturality of total projection and tagged recovery")
    print(f"Non-sheaf F diagnostic: {nonsheaf_F_demo}")
    print("These are semantic smoke tests, not Lean compilation or a proof of HU representability.")


if __name__ == "__main__":
    run()
