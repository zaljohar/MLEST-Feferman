#!/usr/bin/env python3
"""Finite semantic check of SHEAF matching-family transport, not Lean proof.

C is the diamond poset 0<a,b<t, with the extra nonmaximal top-cover
{0->t,a->t,b->t}.  A base sheaf F has F(t)=F(a)×_{F(0)}F(b).

The category of elements ∫F has the lifted nonmaximal cover above each
(t,x). For a presheaf G on ∫F, G is a sheaf exactly when all its local
maps G(t,x)->G(a,x_a)×_{G(0,x_0)}G(b,x_b) are bijections.
The total family H=Σ_F G is a sheaf exactly when the global map
H(t)->H(a)×_{H(0)}H(b) is bijective.

We test both directions for varied finite presheaves G, including overlapping
payload labels which require tags to prevent collisions.
"""
from itertools import product


def funcs(n, k):
    if k == 0 and n > 0:
        return ()
    return product(range(k), repeat=n)


def is_bijective(source, target):
    return len(source) == len(target) and len(set(source)) == len(target) and set(source) == set(target)


def run():
    count = 0
    checked_local = 0
    checked_nonempty = 0
    for n0 in (0, 1, 2):
        for na, nb in product(range(3), repeat=2):
            for fa in funcs(na, n0):
                for fb in funcs(nb, n0):
                    ftop = [(a,b) for a in range(na) for b in range(nb) if fa[a] == fb[b]]
                    # all possible sizes of the lower G-fibers (0 or 1).
                    for sz0 in product(range(2), repeat=n0):
                        for sza in product(range(2), repeat=na):
                            for szb in product(range(2), repeat=nb):
                                ga_opts = [list(funcs(sza[a], sz0[fa[a]])) for a in range(na)]
                                gb_opts = [list(funcs(szb[b], sz0[fb[b]])) for b in range(nb)]
                                for ga_tuple in product(*ga_opts):
                                    for gb_tuple in product(*gb_opts):
                                        comp = {t: [(v,w)
                                            for v in range(sza[t[0]])
                                            for w in range(szb[t[1]])
                                            if ga_tuple[t[0]][v] == gb_tuple[t[1]][w]]
                                            for t in ftop}
                                        # All possible upper G-fiber cardinalities up to two.
                                        for szt in product(range(3), repeat=len(ftop)):
                                            tg_opts = [list(funcs(szt[i], len(comp[t])))
                                                       for i, t in enumerate(ftop)]
                                            for tg_idx in product(*tg_opts):
                                                topmaps = {t: [comp[t][i] for i in tg_idx[j]]
                                                           for j, t in enumerate(ftop)}
                                                g_sheaf = all(
                                                    is_bijective(topmaps[t], comp[t]) for t in ftop)
                                                h_a = [(a,v) for a in range(na) for v in range(sza[a])]
                                                h_b = [(b,v) for b in range(nb) for v in range(szb[b])]
                                                compatible_h = [((a,v),(b,w))
                                                    for (a,v) in h_a for (b,w) in h_b
                                                    if fa[a] == fb[b] and ga_tuple[a][v] == gb_tuple[b][w]]
                                                h_image = [((t[0],v),(t[1],w))
                                                    for t in ftop for (v,w) in topmaps[t]]
                                                h_sheaf = is_bijective(h_image, compatible_h)
                                                assert g_sheaf == h_sheaf, (n0,na,nb,ftop,szt)
                                                # The displayed projection is natural on each leg.
                                                for t in ftop:
                                                    for v,w in topmaps[t]:
                                                        assert fa[t[0]] == fb[t[1]]
                                                        assert ga_tuple[t[0]][v] == gb_tuple[t[1]][w]
                                                count += 1
                                                checked_local += len(ftop)
                                                if compatible_h:
                                                    checked_nonempty += 1
    print(f'PASS: {count:,} diamond-site sheaf equivalence cases; '
          f'{checked_local:,} local fiber checks; '
          f'{checked_nonempty:,} cases with nonempty matching targets')
    print('PASS: tagged dependent sums preserve/reflect matching-family gluing '
          'when the base F is a sheaf')
    print('These are finite semantic checks, not a Lean kernel proof.')


if __name__ == '__main__':
    run()
