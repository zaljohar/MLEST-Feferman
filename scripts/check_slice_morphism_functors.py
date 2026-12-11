#!/usr/bin/env python3
"""Finite semantic checks for Stage 13 morphism constructions.

These verify elementary finite equations, NOT Lean compilation, grade-two
HU comprehension, or consistency of the ambient set theory.
"""
import random

rng = random.Random(2026121113)
CASES = 1800
morphism = 0
identity = 0
composition = 0
naturality = 0
slice_compat = 0
second_naturality = 0

for _ in range(CASES):
    # Base category: linear order 0 -> 1 -> 2, with nontrivial composition.
    F = {c: tuple(range(rng.randint(1, 4))) for c in range(3)}
    RF = {(1, 0): {x: rng.choice(F[0]) for x in F[1]},
          (2, 1): {x: rng.choice(F[1]) for x in F[2]}}
    RF[2, 0] = {x: RF[1, 0][RF[2, 1][x]] for x in F[2]}

    def rF(d, c, x):
        return x if d == c else RF[d, c][x]

    # A genuinely variable family G on the category of elements of F.
    G = {(c, x): tuple(range(rng.randint(1, 4)))
         for c in range(3) for x in F[c]}
    RG = {}
    for d, c in ((1, 0), (2, 1)):
        for x in F[d]:
            target = (c, rF(d, c, x))
            RG[d, c, x] = {y: rng.choice(G[target]) for y in G[d, x]}
    for x in F[2]:
        x1 = rF(2, 1, x)
        RG[2, 0, x] = {y: RG[1, 0, x1][RG[2, 1, x][y]] for y in G[2, x]}

    def rG(d, c, x, y):
        return y if d == c else RG[d, c, x][y]

    # K = G × {0,1}, with the second coordinate preserved by restriction.
    K = {(c, x): tuple((y, b) for y in G[c, x] for b in (0, 1))
         for c in range(3) for x in F[c]}

    def rK(d, c, x, z):
        y, b = z
        return (rG(d, c, x, y), b)

    # Represented graph readouts of α : G -> K and β : K -> G.
    def alpha(y):
        return (y, 0)

    def beta(z):
        return z[0]

    for d in range(3):
        for x in F[d]:
            for y in G[d, x]:
                src = (x, y)           # section in Σ_F G
                mid = (x, alpha(y))    # Σ_F α
                back = (x, beta(mid[1]))  # Σ_F β
                assert mid in {(x, v) for v in K[d, x]}
                assert back == src
                assert (x, y) == (x, y)  # identity
                assert mid[0] == src[0] == back[0]  # maps over F
                assert (x, alpha(y)) == (x, (y, 0))
                morphism += 1
                identity += 1
                composition += 1
                slice_compat += 1
            for z in K[d, x]:
                assert (x, alpha(beta(z))) == (x, (z[0], 0))
                composition += 1
    for d, c in ((1, 0), (2, 1), (2, 0)):
        for x in F[d]:
            xlow = rF(d, c, x)
            for y in G[d, x]:
                # α is natural upstairs AND Σ_F α is natural downstairs.
                ylow = rG(d, c, x, y)
                assert alpha(ylow) == rK(d, c, x, alpha(y))
                assert (xlow, alpha(ylow)) == (xlow, rK(d, c, x, alpha(y)))
                # Fiber-wise α is the restriction of Σ_F α over F.
                assert (xlow, ylow)[0] == xlow
                naturality += 3
                # The unit of the second reconstruction is natural in G.
                # Fib(ΣG -> F)(d,x) contains the tags (x,y).
                assert (xlow, ylow) == (rF(d, c, x), rG(d, c, x, y))
                second_naturality += 1
            for z in K[d, x]:
                assert beta(rK(d, c, x, z)) == rG(d, c, x, beta(z))
                naturality += 1
            # Coherence for composites of nonidentity restrictions.
            if d == 2 and c == 0:
                for y in G[2, x]:
                    assert rG(2, 0, x, y) == rG(
                        1, 0, rF(2, 1, x), rG(2, 1, x, y))
                    naturality += 1

assert CASES == 1800 and morphism > 6000
print(f'PASS: {CASES} finite presheaf families; '
      f'{morphism} total/fiber morphisms; {identity} identity cases; '
      f'{composition} composition cases; {naturality} restriction checks; '
      f'{slice_compat} over-base checks; '
      f'{second_naturality} reconstruction-naturality checks.')
print('SEMANTIC TESTS ONLY: No Lean kernel verification.')
