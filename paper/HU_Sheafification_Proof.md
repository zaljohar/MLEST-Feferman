# Sheafification on hereditary-uniform internal sites

## Theorem and verification scope

This chapter proves the following mathematical consequence of the existing
MLEST axioms. It does not add a Replacement principle or a new choice
principle.

**Theorem.** Let `m` satisfy `MLEST.Feferman.UnlimitedTheory`, and let
\(T=\mathbf{HU}_2\) be the category whose objects are hereditary-uniform
labels for the first two membership relations and whose morphisms are exact
grade-two represented maps. For every represented internal Grothendieck site
\((C,J)\) in \(T\), the inclusion

\[
i:\operatorname{Sh}_T(C,J)\longrightarrow\operatorname{PSh}_T(C)
\]

has a left adjoint \(a_J\), and \(a_J\) preserves finite limits. More
concretely, for every internal presheaf \(F\), the construction below gives
an internal presheaf \(F^+\), a natural map \(\eta_F:F\to F^+\), and a
sheaf

\[
a_JF=F^{++}.
\]

The total spaces and action graphs of these presheaves, their units, and
their natural transformations are HU objects represented at grade two.
Every construction is bounded by explicitly specified HU products and
power objects. Neither the natural numbers object nor a choice of
representatives is needed for this theorem.

Here, “internal presheaf” means a represented family over the internal
object set of \(C\), together with its represented contravariant action.
It does not mean an arbitrary external assignment of sets to objects of
\(C\). Likewise, the sheaf condition quantifies over the represented
matching families of the model.

The associated-sheaf existence theorem and its full represented universal
property are also kernel checked in Lean 4.36.0:

```lean
MLEST.HUInfinity.Sheafification.hu_has_sheafification
  (U : UnlimitedTheory m) : HasSheafification m
```

The complete Lean integration now also proves the bundled adjunction,
finite-limit preservation, and the elementary-topos structure of the
represented HU sheaf category:

```lean
import MLEST.HUInfinity.SheafTopos

-- In namespace MLEST.HUInfinity.Sheafification:
sheafificationAdjunction S :
  sheafificationFunctor S ⊣ sheafInclusion S

sheafification_preservesFiniteLimits S :
  PreservesFiniteLimits (sheafificationFunctor S)

hu_sheaf_topos S : IsElementaryTopos (HUSheaf S)

hu_sheafification_complete S : HUSheafificationComplete S
```

The only parameter of the combined result is `HUSite m`, which packages
the existing `UnlimitedTheory m` and ordinary represented-site data.
Section 10 gives the formal construction and exact interfaces. The status
document records the successful complete build and the expanded axiom
audit; every audited result depends only on `propext`, `Classical.choice`,
and `Quot.sound`.

## 1. The available HU constructions

Write \(x\in_i a\) for membership at grade \(i\), and use the project's
first-membership ordered-pair and triple codes. All assertions about
extensions below concern represented extensions in the model.

The following pre-existing lemmas in
`MLEST/HUInfinity/Hereditary.lean` are central:

- `hu_uniform`: if \(a\) is HU, then \(x\in_1a\) and \(x\in_2a\)
  agree for every \(x\).
- `hu_member1` and `hu_member2`: members of an HU object are HU.
- `hu_pair` and `hu_triple`: tuples of HU labels are HU.
- `hu_collection`: an already represented grade-two collection whose
  members are all HU is itself HU.
- `hu_first_collection`: the analogous closure for an already represented
  first extension.
- `hu_subset`: a represented grade-two subset of an HU object is HU.
- `hu_map`: a grade-two represented map between HU objects has an HU graph.
- `firstMap_iff_map` and `graph_first_iff`: the first- and second-membership
  readings of maps on HU objects agree.

The file `MLEST/HUInfinity/Operations.lean` supplies actual HU products,
powers, function objects, evaluation, currying, and equalizers, through
`hu_product`, `hu_power`, `hu_functions`, `hu_evaluation`, `hu_curry`, and
`hu_equalizer`. The required comprehension is the existing fixed-container
comprehension at grade two, used through `fixed_comprehend`.

### 1.1 Bounded comprehension with variable subobjects

We will repeatedly define a subobject of a fixed HU container. Some of its
variables will themselves be subset or graph codes. A test such as
\(x\in_2s\), with varying \(s\), must not be treated as an unrestricted
permitted grade-two comprehension atom.

The precise method is as follows. Restrict \(s\) to an appropriate HU power
object, or require its first extension to be a subset of a fixed HU object.
In the latter case `hu_first_collection` proves that \(s\) is HU. On
these candidates,

\[
x\in_2s\quad\Longleftrightarrow\quad x\in_1s.
\]

Use the first-membership expression in the defining formula. Similarly,
read a varying matching-family graph using `FirstGraph2`. All remaining
second-membership tests read fixed parameters: the site graphs, the
topology graph, or the given presheaf and transformation graphs.
The resulting expression is an instance of existing fixed-container
comprehension at grade two. Its output is a subset of a fixed HU container,
so it is HU.

All formulas used below are finite formulas obtained in this way. No
comprehension for arbitrary external predicates is assumed, and the
predicate “is HU” is not inserted as an unrestricted varying-container
test into the comprehension scheme.

### 1.2 Images, bounded unique outputs, and quotients

If \(R\) is a represented relation on HU objects \(A,B\), its image or
domain is obtained by a bounded existential projection of its fixed graph.
It is therefore represented and HU. If \(R\subseteq A\times B\) has one
and only one output for each element of \(A\), that same relation is an
exact represented map. This uses uniqueness, not an axiom of choice.

For later use, let \(R\subseteq A\times A\) be a represented equivalence
relation on an HU object \(A\). For \(x\in A\), define

\[
[x]_R=\{y\in A:R(y,x)\}.
\]

This class has a grade-two code and is HU. Form

\[
Q_R=\{b\in\mathcal P_T(A):
        \exists x\in A\;\forall y\in A\,
                    (y\in b\leftrightarrow R(y,x))\}.
\]

The membership test in the varying \(b\) is read at grade one as in
Section 1.1. Thus \(Q_R\) is a represented HU subset of
\(\mathcal P_T(A)\). The relation \(x\mapsto[x]_R\) is a represented
surjection, and

\[
[x]_R=[y]_R\quad\Longleftrightarrow\quad R(x,y).
\]

Indeed, equivalent elements have the same class by symmetry and
transitivity. Conversely, \(x\in[x]_R\), so equality of the classes
implies \(R(x,y)\). A represented map constant on classes descends by the
relation “some member of this class has the indicated output.” This
relation has unique outputs, and is represented by bounded comprehension.
Consequently this is the effective quotient needed below. There is no
choice of one member from each class.

## 2. Internal sites and represented presheaves

An internal category \(C\) has HU object and arrow containers \(C_0,C_1\),
represented source and target maps, identities, and composition satisfying
the existing `CatLaws`. All these structure graphs are HU: for source,
target, and identities use `hu_map`; for composition use its exact tuple
typing, `hu_triple`, and `hu_collection`.

If \(u:d\to c\) and \(v:e\to d\), write \(uv\) for \(u\circ v\).
A **sieve on \(c\)** is a represented subset \(S\subseteq C_1\) of arrows
with codomain \(c\), closed under precomposition. Its pullback along
\(u:d\to c\) is

\[
u^*S=\{v:e\to d:uv\in S\}.
\]

All sieves are HU subsets of \(C_1\). The maximum sieve \(M_c\) consists
of all arrows with codomain \(c\).

The topology is a represented relation

\[
J\subseteq C_0\times\mathcal P_T(C_1).
\]

Write \(S\in J(c)\) for its covering sieves. Its axioms are:

1. \(M_c\in J(c)\).
2. If \(S\in J(c)\) and \(u:d\to c\), then \(u^*S\in J(d)\).
3. If \(S\in J(c)\), \(R\) is a sieve on \(c\), and
   \(u^*R\in J(d)\) for every \(u:d\to c\) in \(S\), then
   \(R\in J(c)\).

The third axiom is local character. We do not require covering sieves to
be nonempty.

A represented presheaf uses the project's `PData` and `PshLaw` from
`MLEST/MRPPT/Presheaves.lean`. It has a fiber relation \(F(c,x)\) and an
action relation with a unique output

\[
F(u)(x)\in F(d)\qquad(u:d\to c,\;x\in F(c)),
\]

satisfying identity and composition. Its relations have exact grade-two
codes, as specified by `PRep m 2 F`.

For an internal presheaf, take an HU value container \(V_F\) containing
all its fiber elements, and an HU total space

\[
E_F=\{(c,x)\in C_0\times V_F:x\in F(c)\}.
\]

The projection \(E_F\to C_0\) and the action are represented HU maps.
The same value can belong to several fibers; tagging by \(c\) in \(E_F\)
accounts for this without assuming disjoint untagged fibers.

A **matching family** on a sieve \(S\) on \(c\) is a represented graph
\(a\subseteq C_1\times V_F\) with exactly one value \(a_u\in F(d)\)
for each \(u:d\to c\) in \(S\), and no other graph members, such that

\[
F(v)(a_u)=a_{uv}
\qquad(u\in S,\;v:e\to d).
\]

A section \(x\in F(c)\) **amalgamates** \(a\) when
\(F(u)(x)=a_u\) for all \(u\in S\). The presheaf is **separated** if
there is at most one amalgamation for each covering matching family; it is
a **sheaf** if there is exactly one.

Equivalently, separatedness says that sections equal after restriction
along a covering sieve are equal. The equivalence follows because the
restrictions of either section form a matching family.

## 3. Two elementary consequences of the topology axioms

**Lemma 3.1 (upward closure).** If \(S\in J(c)\), \(R\) is a sieve on
\(c\), and \(S\subseteq R\), then \(R\in J(c)\).

**Proof.** For \(u:d\to c\) in \(S\), we have \(u\in R\), so the
sieve property gives \(u^*R=M_d\). This is covering. Apply local character
with the covering sieve \(S\). ∎

**Lemma 3.2 (finite intersections).** If \(S,T\in J(c)\), then
\(S\cap T\in J(c)\).

**Proof.** For \(u:d\to c\) in \(S\),
\(u^*(S\cap T)=u^*T\), because \(u^*S=M_d\). Pullback stability makes
this covering, and local character with \(S\) gives the result. ∎

All intersections and pullbacks here are represented subsets of \(C_1\).
Neither lemma requires a choice of a cover for each arrow.

## 4. Construction of the plus object

For a presheaf \(F\), let \(D_F\) be the represented collection of triples

\[
(c,S,a),\qquad S\in J(c),\quad a\text{ a matching family for }F\text{ on }S.
\]

There is one fixed HU bound for this entire collection:

\[
D_F\subseteq
C_0\times\mathcal P_T(C_1)\times
                   \mathcal P_T(C_1\times V_F).
\tag{4.1}
\]

The matching-family and covering predicates are finite formulas of the
form described in Section 1.1. Thus \(D_F\) is represented at grade two
and is HU.

Define an equivalence relation on \(D_F\) by

\[
(c,S,a)\sim(c',T,b)
\]

if \(c=c'\) and there is a covering sieve \(R\in J(c)\) satisfying

\[
R\subseteq S\cap T,
\qquad a_u=b_u\quad\text{for every }u\in R.
\tag{4.2}
\]

This is a represented relation on \(D_F\times D_F\). Reflexivity uses
\(R=S\); symmetry is immediate. For transitivity, intersect the two
covering witnesses, use Lemma 3.2, and compose the pointwise equalities.

Use the quotient from Section 1.2 and write the class of \((c,S,a)\) as
\([c,S,a]\), or \([S,a]\) when \(c\) is understood. Since related triples
have the same first coordinate, every class has a unique base object.
Define

\[
F^+(c)=\{[c,S,a]:(c,S,a)\in D_F\}.
\]

The full value container \(Q_F=D_F/{\sim}\) is an HU subobject of
\(\mathcal P_T(D_F)\). The fiber graph of \(F^+\) is an HU subset of
\(C_0\times Q_F\). Classes are nonempty because they are actual classes
of elements of \(D_F\); no selection of a representative for each class
has been made.

### 4.1 Restriction maps

For \(u:d\to c\), put

\[
[c,S,a]|_u=[d,u^*S,a^u],
\qquad a^u_v=a_{uv}.
\tag{4.3}
\]

The pullback sieve covers \(d\). If \(v:e\to d\) is in it, the value
\(a_{uv}\) lies in \(F(e)\). For \(w:f\to e\),

\[
F(w)(a^u_v)=F(w)(a_{uv})=a_{uvw}=a^u_{vw},
\]

so \(a^u\) is matching. If \((c,S,a)\sim(c,T,b)\) via \(R\), then
\(u^*R\) covers \(d\), is contained in \(u^*S\cap u^*T\), and witnesses
equality of the two restricted classes. Thus (4.3) is well-defined.

The identities

\[
1_c^*S=S,
\qquad v^*(u^*S)=(uv)^*S
\]

and the corresponding pointwise identities for matching families give
the identity and composition laws for \(F^+\).

For representation, define the output of (4.3) by existence of an input
representative and the stated exact restricted matching family. This is a
bounded formula on \(C_1\times Q_F\times Q_F\); independence of the
representative gives uniqueness of its output. Section 1.2 therefore
supplies a represented action graph, and it is HU.

### 4.2 The unit and its basic restriction identity

For \(x\in F(c)\), define

\[
\eta_F(x)=[c,M_c,a^x],\qquad a^x_u=F(u)(x).
\tag{4.4}
\]

The presheaf laws make \(a^x\) matching. Equation (4.3) and composition
in \(F\) show that

\[
\eta_F(x)|_u=\eta_F(F(u)(x)),
\]

so \(\eta_F\) is natural. Its graph is bounded by the original total
space and \(Q_F\), and is represented and HU.

There is a useful exact identity. If \(q=[c,S,a]\) and \(u:d\to c\)
belongs to \(S\), then

\[
q|_u=\eta_F(a_u).
\tag{4.5}
\]

Indeed, \(u^*S=M_d\), and matching gives
\(a^u_v=a_{uv}=F(v)(a_u)\). Thus the two sides of (4.5) have identical
canonical representatives.

### 4.3 Functoriality

For a represented natural transformation \(\alpha:F\to G\), put

\[
\alpha^+([c,S,a])=[c,S,\alpha a],
\qquad (\alpha a)_u=\alpha_{\operatorname{dom}u}(a_u).
\]

Naturality of \(\alpha\) makes \(\alpha a\) matching. A local-agreement
witness for \(a,b\) is also one for \(\alpha a,\alpha b\), so the output
class is well-defined. Restriction commutes with this construction,
giving naturality of \(\alpha^+\). On representatives, applying an
identity transformation changes no value, and applying two successive
transformations agrees with their composite. Consequently \(F\mapsto
F^+\) is a functor, and (4.4) is a natural transformation from the identity
functor to it.

The same bounded graph construction gives \(\alpha^+\) at grade two. If
\(F,G\) are internal HU presheaves, its graph is HU.

## 5. The plus construction is always separated

**Proposition 5.1.** For every represented internal presheaf \(F\),
\(F^+\) is separated.

**Proof.** Let \(q,r\in F^+(c)\) have equal restrictions on a covering
sieve \(U\). Choose representatives for these two particular elements,
say \(q=[c,S,a]\) and \(r=[c,T,b]\). This is a finite use of existential
elimination, not a simultaneous choice for a family of elements.

Define the represented sieve

\[
R=\{h\in S\cap T:a_h=b_h\}.
\]

It is a sieve because both families respect restrictions. For each
\(u:d\to c\) in \(U\), the equality \(q|_u=r|_u\) says that some covering
sieve \(W\) on \(d\), contained in \(u^*S\cap u^*T\), satisfies
\(a_{uv}=b_{uv}\) for all \(v\in W\). Thus \(W\subseteq u^*R\).
Upward closure implies \(u^*R\in J(d)\).

This proves the required covering assertion separately for every \(u\);
there is no need to collect or choose the witnesses \(W\). Local
character with the cover \(U\) now gives \(R\in J(c)\). It witnesses
\((c,S,a)\sim(c,T,b)\), so \(q=r\). ∎

**Proposition 5.2.** The components of \(\eta_F\) are injective if and
only if \(F\) is separated.

**Proof.** By (4.2) and (4.4),

\[
\eta_F(x)=\eta_F(y)
\quad\Longleftrightarrow\quad
\exists R\in J(c)\;\forall u\in R\;F(u)(x)=F(u)(y).
\]

The right-hand side is exactly local equality of \(x,y\). Separatedness
is the assertion that local equality implies equality. ∎

## 6. The plus construction of a separated presheaf is a sheaf

**Proposition 6.1.** If \(F\) is separated, then \(F^+\) is a sheaf.

**Proof.** Let \(S\in J(c)\), and let \((q_u)_{u\in S}\) be a represented
matching family in \(F^+\). Thus for \(u:d\to c\) and \(v:e\to d\),

\[
q_{uv}=q_u|_v.
\]

We construct an amalgamation without choosing representatives of all
\(q_u\). Define

\[
R=\{h\in S:q_h\text{ belongs to the image of }
                 \eta_F:F(\operatorname{dom}h)\to
                 F^+(\operatorname{dom}h)\}.
\tag{6.1}
\]

This is a represented subset of \(C_1\): the matching-family and unit
graphs are fixed parameters, and the prospective section is bounded by
\(V_F\). It is a sieve. Indeed, if \(q_h=\eta_F(x)\), then for
\(v:e\to\operatorname{dom}h\),

\[
q_{hv}=q_h|_v=\eta_F(F(v)(x)).
\]

We claim that \(R\) covers \(c\). Fix \(u:d\to c\) in \(S\). The
individual element \(q_u\) has some representative \([d,T,a]\), with
\(T\in J(d)\). For \(v\in T\), (4.5) gives

\[
q_{uv}=q_u|_v=\eta_F(a_v),
\]

so \(T\subseteq u^*R\). By upward closure, \(u^*R\in J(d)\). Since
this holds for each \(u\in S\), local character gives \(R\in J(c)\).
Only pointwise existence of a representative was used; none was chosen
uniformly.

Because \(F\) is separated, Proposition 5.2 says that \(\eta_F\) is
injective. Thus for every \(h\in R\) there is a **unique** \(x_h\) with

\[
\eta_F(x_h)=q_h.
\]

The graph of these unique outputs is a represented subset of
\(C_1\times V_F\), by Section 1.2. Naturality of \(\eta_F\) and the
matching property of \(q\) give

\[
\eta_F(F(v)(x_h))=q_h|_v=q_{hv}=\eta_F(x_{hv}).
\]

Injectivity implies \(F(v)(x_h)=x_{hv}\). Hence \(x\) is a matching
family on \(R\), and we can set

\[
q=[c,R,x]\in F^+(c).
\]

For \(u:d\to c\) in \(S\), the sieve \(u^*R\) covers \(d\). For
\(v\in u^*R\), equation (4.5) gives

\[
(q|_u)|_v=q|_{uv}=\eta_F(x_{uv})=q_{uv}=q_u|_v.
\]

Since \(F^+\) is separated by Proposition 5.1, \(q|_u=q_u\). Thus
\(q\) amalgamates the given family. Two amalgamations agree on the
covering sieve \(S\), so Proposition 5.1 also gives uniqueness. ∎

**Corollary 6.2.** For every \(F\), \(F^{++}\) is a sheaf.

**Proof.** Apply Proposition 6.1 to the separated presheaf \(F^+\). ∎

The proof also handles an empty covering sieve: its matching family is
empty, local character is applied with its usual vacuous hypothesis, and
the relevant plus fiber has the required unique amalgamation. No
nonemptiness assumption was introduced.

## 7. The universal property

**Proposition 7.1.** If \(G\) is a sheaf, precomposition with
\(\eta_F\) gives a bijection

\[
\operatorname{Nat}(F^+,G)
\;\cong\;
\operatorname{Nat}(F,G).
\tag{7.1}
\]

**Proof of existence.** Given \(\alpha:F\to G\), define
\(\overline\alpha_c([c,S,a])\) to be the unique amalgamation in \(G(c)\)
of the matching family

\[
u\longmapsto\alpha_{\operatorname{dom}u}(a_u).
\tag{7.2}
\]

If \((c,S,a)\sim(c,T,b)\), choose a covering sieve \(R\subseteq S\cap T\)
on which their values agree. The two proposed amalgamations agree after
restriction along every arrow of \(R\), so separatedness of \(G\) makes
them equal. Thus the definition is independent of the representative.

For \(u:d\to c\), restriction of the amalgamation of (7.2) amalgamates
the pulled-back matching family on \(u^*S\). Uniqueness of amalgamation
therefore proves naturality of \(\overline\alpha\). On the canonical
representative of \(\eta_F(x)\), naturality of \(\alpha\) shows that
\(\alpha_c(x)\) is the required amalgamation. Hence

\[
\overline\alpha\,\eta_F=\alpha.
\]

**Proof of uniqueness.** If \(\beta:F^+\to G\) has
\(\beta\eta_F=\alpha\), then for \(q=[c,S,a]\) and \(u\in S\),

\[
G(u)(\beta_c(q))=\beta_{\operatorname{dom}u}(q|_u)
 =\beta_{\operatorname{dom}u}(\eta_F(a_u))
 =\alpha_{\operatorname{dom}u}(a_u).
\]

Thus \(\beta_c(q)\) amalgamates (7.2). The sheaf property forces
\(\beta_c(q)=\overline\alpha_c(q)\). ∎

The graph of \(\overline\alpha\) is represented: for a class and an
output, ask for a representative on which the output has the gluing
equations above. All potential inputs and outputs are bounded by the HU
value containers of \(F^+\) and \(G\), and existence and uniqueness were
proved. Hence the factorization is a morphism in the stated category,
not merely an external function.

Moreover, the uniqueness is uniqueness of the actual graph label. Two
exact ternary codes with the same values on all triples have the same
second extension, and grade-two extensionality identifies their labels.
This supplies the `ExistsUnique` form of the represented factorization,
not merely uniqueness up to an unspecified recoding.

Apply (7.1) first to \(F\) and then to \(F^+\). With

\[
\iota_F=\eta_{F^+}\eta_F:F\longrightarrow F^{++},
\]

we obtain

\[
\operatorname{Nat}(F^{++},G)
\;\cong\;
\operatorname{Nat}(F,G)
\tag{7.3}
\]

for every sheaf \(G\). Postcomposition with a sheaf map and
precomposition with a presheaf map commute with these bijections: both
routes are characterized by the same composite with \(\iota_F\), and
uniqueness in (7.3) identifies them. This proves the adjunction
\(a_J\dashv i\), with \(a_JF=F^{++}\).

If \(F\) is already a sheaf, every matching family has a unique
amalgamation, so \(\eta_F\) is both injective and surjective. Its inverse
has a represented graph by reversing the graph of the bijection. Thus
sheafification fixes sheaves up to canonical represented isomorphism.

## 8. Preservation of finite limits

We prove that the plus functor itself preserves terminal objects, binary
products, and equalizers. Its square therefore preserves finite limits.
All the comparison maps in this section are represented at grade two;
their inverses are obtained as the exact inverses of represented
bijections, rather than by arbitrary external choices.

### 8.1 Terminal object

For the singleton-valued terminal presheaf \(1\), every sieve has exactly
one matching family. Two covering matching families represent the same
plus element because their covering sieves have a covering intersection.
There is at least one representative, from the maximum sieve. Thus
\(1^+(c)\) is a singleton for every \(c\), and all restrictions are the
unique possible maps. The canonical comparison \(1^+\to1\) is an
isomorphism.

### 8.2 Binary products

Projection of matching-family values gives a natural comparison

\[
\chi:(F\times G)^+\longrightarrow F^+\times G^+.
\]

It is surjective on each fiber. Given \([c,S,a]\in F^+(c)\) and
\([c,T,b]\in G^+(c)\), their covering intersection \(S\cap T\)
supports the product matching family

\[
u\longmapsto(a_u,b_u).
\]

Its class has the prescribed projections. Selecting these two particular
representatives is finite existential elimination.

It is injective on each fiber. If two product matching-family classes
have equal first projections, a covering subsieve witnesses equality of
the first coordinates. Equality of the second projections has another
covering witness. Intersect these two witnesses. On the intersection both
coordinates agree, so the product matching families are locally equal
and their classes coincide.

Thus \(\chi\) is a represented natural bijection, and its inverse is
represented and natural. Hence plus preserves binary products.

### 8.3 Equalizers

Let \(\alpha,\beta:F\rightrightarrows G\), and let \(H\hookrightarrow F\)
be their fiberwise equalizer:

\[
H(c)=\{x\in F(c):\alpha_c(x)=\beta_c(x)\}.
\]

This is a represented internal presheaf; naturality preserves the
equalizer condition under restriction. Its inclusion induces

\[
H^+\longrightarrow F^+.
\]

This map is injective: equality of two matching-family classes after
viewing their values in \(F\) is witnessed by exactly the same local
equalities as before inclusion into \(F\).

Its image is the equalizer of \(\alpha^+,\beta^+\). One inclusion follows
by applying \(\alpha=\beta\) to each value of an \(H\)-matching family.
For the other, suppose \(q=[c,S,a]\in F^+(c)\) and
\(\alpha^+(q)=\beta^+(q)\). The definition of the quotient gives a
covering sieve \(R\subseteq S\) such that

\[
\alpha_{\operatorname{dom}u}(a_u)
  =\beta_{\operatorname{dom}u}(a_u)
\qquad(u\in R).
\]

The restricted matching family \(a|_R\) therefore has values in \(H\).
Its class in \(H^+(c)\) maps to \(q\), because restriction to the
covering subsieve \(R\) does not change a class. This proves the claimed
image description and gives a natural represented isomorphism

\[
H^+\;\cong\;
\operatorname{Eq}(\alpha^+,\beta^+).
\]

### 8.4 Conclusion

Finite products and equalizers construct all finite limits. Sections
8.1–8.3 therefore prove that \((-)^+\), and hence
\(a_J=(-)^{++}\), preserves finite limits. This completes the proof of
the theorem stated at the beginning.

## 9. Exact relation to the existing grade-two presheaf machinery

The assumptions needed to obtain HU total spaces can be checked directly
against `PData`, `PshLaw`, and `PRep`; a separate collection axiom is not
needed for an already grade-two represented family.

Assume \(C_0,C_1\) are HU, `PshLaw m C F` holds, and `PRep m 2 F`
provides exact codes \(p,q\). Suppose that for each \(c\in C_0\) the
fiber predicate has some HU representative \(b\):

\[
F(c,x)\quad\Longleftrightarrow\quad x\in_2b.
\tag{9.1}
\]

The witness \(b\) is allowed to depend existentially on \(c\); no
uniform function choosing it is assumed.

Every member of the binary code \(p\) is a pair \((c,x)\). The presheaf
typing law makes \(c\) a member of \(C_0\), so \(c\) is HU. Equation
(9.1) makes \(x\) a member of an HU object, so \(x\) is HU. Thus every
pair in \(p\) is HU; `hu_collection` makes \(p\) HU. It is precisely the
tagged total space \(E_F\).

Every member of the ternary action code \(q\) is a triple \((u,x,y)\)
with \(u\in C_1\) and \(x,y\) in the appropriate fibers. All three
coordinates are HU, so `hu_triple` and `hu_collection` make \(q\) HU.
Projecting \(p\) to its value coordinate gives the represented HU
container \(V_F\) used above.

For an exact grade-two natural-transformation code, `NatLaw.typed`
places every triple \((c,x,y)\) in these same HU containers. The
transformation code is HU by the identical argument. The checked
`PresheafHUBridge.lean` records these graph-closure arguments.
`presheaf_code_of_grade_two` and `natural_code_of_grade_two` in
`SheafMatching.lean` import those existing interfaces into the new
represented sheafification interface.

Conversely, from an internal HU presheaf total space and action, fixed
comprehension supplies the grade-two fiber and action codes. Each fiber
is a represented subset of its HU total value container. The two
descriptions differ only by the canonical tagging of the total space.

Every grade-two sieve on the HU arrow container is HU. Every grade-two
matching-family graph between that sieve and the HU value container is
HU. Consequently the grade-two represented sheaf condition and the
internal HU sheaf condition quantify over exactly the same covers and
matching families and are equivalent.

This comparison applies to actual grade-two representation. Pointwise
HU values for an arbitrary external family, or merely finite but
unbounded representation grades, would not supply the code \(p\) used
in the argument.

The concrete `PresheafOn` interface in
`MLEST/HUInfinity/SheafificationSpecification.lean` starts directly with
HU fiber and action codes. It also supplies (9.1), rather than needing
it as an additional assumption. Indeed, a pair code belonging to an HU
fiber graph is HU, and the two coordinates of a first-pair code are HU
whenever that pair is HU: descend through the singleton and doubleton in
its Kuratowski coding, using `hu_member1`. Thus every value in the fiber
graph is HU. Fixed-container comprehension forms each fiber and the
single value range \(V_F\); `hu_collection` makes both HU. The separate
pointwise hypothesis above is useful for importing presheaves supplied
by the older relational interface, while `PresheafOn` already contains
the information needed to derive it.

### 9.1 Comparison with an ambient grade-two sheafification

Suppose an ambient grade-two associated-sheaf functor has independently
been constructed for the same represented site. The bounded construction
above is compatible with it, rather than a separate competing gluing
process.

In fact Proposition 7.1 still yields a grade-two represented factor map
when the target \(G\) is any grade-two represented sheaf, even if its
fibers are not HU. In the definition of the factor map, a varying input
representative is an HU matching-family code from \(D_F\), so it can be
read at grade one. The tests involving \(G\), its action, and
\(\alpha\) read fixed grade-two graph parameters. Thus the gluing
equations remain an instance of fixed-container comprehension. The
factor map need not have an HU graph in this larger case, but it is
represented at the required grade.

Consequently the HU bounded construction has the same ambient universal
property on these inputs, and uniqueness of universal arrows gives a
natural represented isomorphism with any such ambient sheafification.
An arbitrary ambient choice of isomorphic output labels need not itself
be literally HU; the conclusion is that it has the explicitly
constructed HU representative. When the ambient construction uses the
bounded class labels of Section 4, its outputs are HU outright.

## 10. Formal completion: adjunction, left exactness, and the sheaf topos

This section records the completed formalization of the preceding
mathematical construction. The adjunction, left exactness, cartesian closed
structure, complete subobject classifier, final aggregate certificate,
and their dependency audits are now checked. Every declaration named below belongs to the namespace
`MLEST.HUInfinity.Sheafification`.

### 10.1. The exact categories and their ambient assumptions

`HUSite m` packages an instance of the existing `UnlimitedTheory m`, a
category code satisfying the original category laws, HU object and arrow
labels, and a represented Grothendieck topology. The original theory is
unchanged:

```lean
UnlimitedTheory m = ExpandedTheory m ∧ FCC m ∧ RC m
```

`HUPresheaf S` consists of a `PresheafCode` and its `PresheafOn`
certificate. A morphism is the subtype of labels satisfying
`NaturalCode`; it is an actual exact HU ternary graph. The category
instance `huPresheafCategory` proves the identity, composition, and
associativity laws by equality of these literal labels.

`HUSheaf S` is the full subcategory selected by the represented sheaf
condition. The functor `sheafInclusion S` is its fully faithful inclusion.
These are external categories of internal, represented objects. No
theorem asserts that all their objects form one HU label.

The auxiliary type `Fiber F c` is the external readout of one represented
fiber, and `homApp` reads an already represented total functional graph.
It does not enlarge the collection of morphisms. In particular,
`hu_iso_of_bijective` constructs an inverse by reversing the coordinates
of an existing graph and proves the inverse equations. It does not insert
an arbitrary external inverse function into the category.

### 10.2. The adjunction is now a bundled Lean construction

The original theorem `hu_has_sheafification` supplies an associated sheaf
and an actual unit graph with unique represented factorization into every
represented sheaf. `exists_hu_reflection` translates this exact statement
to the bundled categories without weakening its quantifiers.

The definitions `reflectedSheaf`, `reflectionUnit`, and `reflectionLift`
choose from those proved existence results. The action on a represented
morphism \(f:F\to G\) is the unique extension of

\[
F\xrightarrow{f}G\xrightarrow{\eta_G}a_JG
\]

along \(\eta_F\). The equation `reflectionMap_fac` records this
characterization. The theorem `reflection_hom_ext` proves that
precomposition with the unit detects equality of maps to a sheaf.
Identity and composition of the chosen action then follow from that
uniqueness.

The resulting checked declarations are:

```lean
sheafificationFunctor S : HUPresheaf S ⥤ HUSheaf S

sheafificationAdjunction S :
  sheafificationFunctor S ⊣ sheafInclusion S

sheafInclusion_reflective S : Reflective (sheafInclusion S)
```

The `Reflective` instance is a conclusion of the construction. It is not
an assumption supplied to obtain sheafification.

### 10.3. The plus construction is an actual functor

`PlusMap` relates a class of a source matching family to the class of
its image under a represented natural map. `matching_map_exists`
constructs that image graph. `local_refinement_map` proves that a local
equality of source families induces a local equality of their images,
so the relation is well defined on the literal quotient labels.

`hu_plus_map_code` constructs the corresponding exact HU natural-map
graph. `plus_map_identity` and `plus_map_comp_iff` prove its identity and
composition laws. `plus_map_on_unit` gives compatibility with the
previously constructed unit.

`PlusChoice` retains the matching object, equivalence graph, quotient
object, projection graph, output presheaf, and exact output readout.
The choices in `plusChoice` are made only from the proved construction
results. They support the checked declarations

```lean
huPlusFunctor S : HUPresheaf S ⥤ HUPresheaf S

huDoublePlusFunctor S : HUPresheaf S ⥤ HUPresheaf S
```

with `huDoublePlusFunctor S` defined as the composite of the plus functor
with itself. The unit maps are represented arrows, and
`huPlusUnit_naturality` and `huDoublePlusUnit_naturality` prove their
naturality.

`huDoublePlus_isSheaf` and `huDoublePlusUniversal` show that this precise
double-plus construction is a reflection. The chosen reflection used by
the bundled adjunction is therefore related to it by the checked
natural isomorphism

```lean
huDoublePlusReflectionIso S :
  huDoublePlusFunctor S ≅
    sheafificationFunctor S ⋙ sheafInclusion S
```

Both directions of each component are actual represented natural maps.
Their inverse equations and naturality follow from the two proved
universal properties.

### 10.4. Finite-limit preservation is now formally proved

#### 10.4.1 Actual finite limits in the represented categories

`SheafLimitData.lean` constructs the terminal, product, and equalizer
presheaves with exact readouts `OneP`, `ProdP`, and
`SubP ... (AgreeAt ...)`. It also constructs their maps as HU graphs.
`SheafFiniteLimits.lean` proves the respective categorical universal
properties and supplies

```lean
huPresheaf_hasFiniteLimits S : HasFiniteLimits (HUPresheaf S)

huSheaf_hasFiniteLimits S : HasFiniteLimits (HUSheaf S)
```

The second instance is obtained from the proved reflective inclusion
and the ambient finite limits. No arbitrary external family is used to
define a cone map.

#### 10.4.2 Terminal objects

`plus_terminal_fiber` proves that plus of a pointwise singleton
presheaf again has exactly one value in each object fiber. Existence
comes from the unit. Two representatives agree on the covering
intersection of their sieves because every value in the original fiber
is unique. This proves the terminal comparison is a bijection.

#### 10.4.3 Products

`matching_pair_exists` constructs a represented matching graph by
pairing the values of two matching families on a common subsieve.
`paired_matching_fst_read` and `paired_matching_snd_read` establish its
exact projection readouts.

`plus_product_fiber` proves the precise product comparison property:
for every pair of values in the two plus fibers, there is exactly one
value in the plus of the product whose two plus-projection values are
the given pair. Surjectivity uses the intersection of the two chosen
covering sieves. For uniqueness, equality under each projection gives
a covering local-equality witness; intersecting those witnesses makes
both coordinates equal. `plus_map_jointly_injective` formalizes this
last argument.

#### 10.4.4 Equalizers

`matching_subsieve_exists` constructs the restriction of a represented
matching graph to a represented subsieve. If a source plus value is
equalized by the two induced plus maps, equality of their quotient
classes supplies a covering refinement on which the images of every
matching value agree. `matching_equalizer_of_values` regards the
restricted graph as a matching family in the actual equalizer
presheaf.

`plus_equalizer_fiber` proves that each such equalized value has exactly
one preimage in the plus of the equalizer. The inclusion leaves the
literal values unchanged; `plus_map_injective` supplies uniqueness.
The original equalizer square remains commutative because `huPlusFunctor`
has already been proved to preserve composition and equality of maps.

#### 10.4.5 From comparisons to all finite limits

`SheafPointwiseLimits.lean` turns the preceding fiber comparisons into
actual limiting cones. Its comparison maps have represented inverses
by `hu_iso_of_bijective`. The theorem
`hu_preservesFiniteLimits_of_pointwise` then applies the standard
categorical reduction from finite limits to terminal objects, binary
products, and equalizers.

`SheafLeftExact.lean` discharges all three hypotheses of that criterion
with the constructed comparisons. Its checked instances are

```lean
huPlus_preservesFiniteLimits S :
  PreservesFiniteLimits (huPlusFunctor S)

huDoublePlus_preservesFiniteLimits S :
  PreservesFiniteLimits (huDoublePlusFunctor S)

sheafificationInclusion_preservesFiniteLimits S :
  PreservesFiniteLimits
    (sheafificationFunctor S ⋙ sheafInclusion S)

sheafification_preservesFiniteLimits S :
  PreservesFiniteLimits (sheafificationFunctor S)
```

The natural double-plus comparison transfers left exactness to the
composite with the inclusion. The fully faithful inclusion reflects
limits, giving left exactness of the actual bundled left adjoint.
No preservation-of-limits assumption is present in the final instance.

### 10.5. Cartesian closure and the classifier construction

#### 10.5.1 Checked ambient exponentials

`SheafExponentials.lean` constructs actual HU exponentials of represented
presheaves. A value of the exponential over \(c\) is an exact
first-membership quadruple graph coding a total natural transformation
from the represented product of the representable at \(c\) with the
source presheaf. Its coordinates consist of a site object, a site arrow,
a source value, and a target value. These coordinates are HU, and the
collection of the allowed graph labels is constructed using the original
fixed-container comprehension.

`hu_exponential_presheaf`, `huEvaluation`, and `huCurry` construct the
object, evaluation, and transpose graphs. The two inverse equations
`huUncurry_huCurry` and `huCurry_huUncurry` prove their full universal
property.

`SheafCartesianClosed.lean` packages this as
`huExponentialAdjunction` and the checked instance

```lean
huPresheaf_monoidalClosed S : MonoidalClosed (HUPresheaf S)
```

together with the already constructed cartesian monoidal structure.
Thus ambient cartesian closure is represented and proved.

#### 10.5.2 Checked truth-value object and characteristic maps

`SheafClosedSieves.lean` defines and constructs the topology closure of
a represented sieve and proves its stability under pullback.
`SheafOmega.lean` constructs the presheaf of represented closed sieves,
proves its sheaf condition in `omega_isSheaf`, and bundles the resulting
actual sheaf as `omegaSheaf S`.

For a monomorphism of represented sheaves,
`SheafCharacteristic.lean` constructs its characteristic sieve: an
arrow belongs exactly when the corresponding restriction has a preimage
under the supplied graph. `local_lift_matching` constructs the unique
local preimages as a represented matching graph, and
`characteristic_closed` glues them to establish the required closure.
`characteristicMap` is the resulting represented arrow to `omegaSheaf`.

The use of monomorphisms is justified internally to the represented
category: `mono_fiber_injective` derives fiberwise injectivity from the
actual represented kernel pair. The sheaf version follows through the
proved right-adjoint inclusion.

#### 10.5.3 The complete classifier universal property

`SheafClassifier.lean` constructs `sheafTruth S`, whose value is the
maximal sieve, and proves `characteristic_square` and
`characteristic_isPullback`. The latter supplies actual represented
lift graphs for the characteristic square of every sheaf monomorphism.

Uniqueness is also proved. `SheafEvaluation.lean` establishes that
evaluation at an actual site object preserves finite limits, using the
represented terminal, product, and equalizer constructions. Thus an
arbitrary categorical pullback square has its expected fiberwise
lifting property. `pullback_truth_maximal_iff` uses that fact to identify
the fiberwise image of a monomorphism from any proposed classifier
square. `pullback_truth_characteristic` then determines membership of
every arrow in its proposed truth-value sieve. Exact sieve extensionality
gives `characteristic_unique_map`.

These results fill every field of the actual Mathlib structure

```lean
huSheafClassifier S : Subobject.Classifier (HUSheaf S)
```

and produce the checked instance

```lean
huSheaf_hasSubobjectClassifier S :
  HasSubobjectClassifier (HUSheaf S)
```

The pullback and uniqueness fields are proved conclusions, not caller
supplied assumptions.

#### 10.5.4 Cartesian closure of the sheaf category

`SheafClosedStructure.lean` applies Mathlib's generic
`cartesianClosedOfReflective` construction to the proved reflective
inclusion. Its required preservation of binary products is discharged
by the already proved left exactness of `sheafificationFunctor`. Its
ambient exponentials are the actual represented HU constructions
described above. This gives the checked instance

```lean
huSheaf_monoidalClosed S : MonoidalClosed (HUSheaf S)
```

together with `huSheaf_cartesian`. Consequently the three structures
defining an elementary topos are all formally available for the actual
represented sheaf category: finite limits, cartesian closure, and a
subobject classifier.

#### 10.5.5 The final elementary-topos and sheafification endpoints

The pinned Mathlib version provides the individual categorical structure
classes. `SheafTopos.lean` transparently bundles them as
`IsElementaryTopos C`, with the existing cartesian monoidal structure as
an explicit typeclass parameter. Its fields are `HasFiniteLimits C`,
existence of `MonoidalClosed C`, and `HasSubobjectClassifier C`.
This bundle is not a new axiom: the instance
`huSheaf_elementaryTopos S` fills every field from the checked
constructions above.

The checked endpoint is

```lean
hu_sheaf_topos S : IsElementaryTopos (HUSheaf S)
```

The final theorem

```lean
hu_sheafification_complete S : HUSheafificationComplete S
```

simultaneously certifies the constructed sheaf topos, the nonempty
bundled adjunction `sheafificationFunctor S ⊣ sheafInclusion S`, and
`PreservesFiniteLimits (sheafificationFunctor S)`. Its only input is the
original represented site bundle `S`. It does not ask the caller to
provide any of these three conclusions.

The final endpoint module compiled successfully. Its axiom audit reports
exactly `[propext, Classical.choice, Quot.sound]` for both
`hu_sheaf_topos` and `hu_sheafification_complete`, and for the actual
classifier. Independent component audits give that same list for the
bundled adjunction, plus left exactness, sheafification left exactness,
and sheaf cartesian closure. No `sorryAx` or custom axiom occurs in these
dependencies.

### 10.6. Scope, representation audit, and preservation of the original base

The intended full HU model already contains its NNO, and the extension
retains that structure. These results do not require an additional NNO
premise. The ambient assumption is the existing `UnlimitedTheory`, with
ordinary site and presheaf laws carried by their bundles. No new
Replacement scheme, reflector, or sheaf-topos premise is added. The
original model-existence theorem and its premises are unchanged.

All natural maps remain literal labels satisfying `NaturalCode`.
Auxiliary fiber functions are readouts of those labels. Whenever a
function-like construction is introduced, its graph is explicitly
represented before it is admitted as a morphism. No equivalence with all
external `Type`-valued presheaves or sheaves is assumed.

There is no new object-level choice principle. `UnlimitedTheory` already
contains represented relational choice, and the Lean development uses
ordinary metatheoretic `Classical.choice` to select from proved
existence results when defining category operations and functors.
The local gluing and finite-limit constructions do not choose a
simultaneous family of covering refinements or class representatives.

The final base comparison examined all 964 regular files in the
extracted original project. The final comparison found **no
modified original files and no deleted original files**; the extension
consists of additional modules and documents. No original axiom or
theorem statement was altered. The new source scan found no axiom
declarations, admissions, unsafe proof declarations, `native_decide`, or
explicit proof bypasses.

### 10.7. Formal status ledger

| Component | Current formal status | Principal declarations |
| --- | --- | --- |
| Literal represented presheaf and sheaf categories | Checked | `huPresheafCategory`, `HUSheaf`, `sheafInclusion` |
| Bundled left adjoint and adjunction | Checked | `sheafificationFunctor`, `sheafificationAdjunction`, `sheafInclusion_reflective` |
| Actual plus endofunctor and natural unit | Checked | `huPlusFunctor`, `huPlusUnitNat` |
| Double-plus comparison to the chosen reflection | Checked | `huDoublePlusUniversal`, `huDoublePlusReflectionIso` |
| Represented finite limits | Checked | `huPresheaf_hasFiniteLimits`, `huSheaf_hasFiniteLimits` |
| Terminal/product/equalizer comparisons | Checked | `plus_terminal_fiber`, `plus_product_fiber`, `plus_equalizer_fiber` |
| Left exactness of the bundled sheafification functor | Checked | `sheafification_preservesFiniteLimits` |
| Ambient represented cartesian closure | Checked | `hu_exponential_presheaf`, `huExponentialAdjunction`, `huPresheaf_monoidalClosed` |
| Closed-sieve sheaf and represented characteristic maps | Checked | `omegaSheaf`, `characteristicMap` |
| Complete classifier universal property | Checked | `characteristic_isPullback`, `characteristic_unique_map`, `huSheafClassifier`, `huSheaf_hasSubobjectClassifier` |
| Cartesian closure of represented sheaves | Checked | `huSheaf_cartesian`, `huSheaf_monoidalClosed` |
| All elementary-topos component structures | Checked | Actual finite-limit, cartesian-closed, and classifier instances |
| Final elementary-topos instance | Checked | `huSheaf_elementaryTopos`, `hu_sheaf_topos` |
| Complete left-exact reflection into the sheaf topos | Checked | `hu_sheafification_complete` |
| Endpoint and component axiom audits | Checked | Exactly `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` or custom axiom |

## 11. What is internal, and what is not being collected into one HU set

For each internal site and each internal presheaf, this proof constructs
the actual total spaces, action graphs, sheafification, and universal
maps in HU. In the standard terminology, the category
\(\operatorname{Sh}_T(C,J)\) is the category of internal sheaves in
\(T\). The formal construction now supplies its actual finite limits,
cartesian exponentials, and complete subobject classifier, and packages
them as an elementary-topos instance. The associated-sheaf adjunction and
its left exactness are also bundled and kernel checked.

This assertion does not say that the collection of **all** these sheaves
is one HU object or that their entire category is an internal category
object of HU. For the one-point site with the trivial topology, internal
sheaves are simply the objects of HU. An HU container of all their
literal labels would give a universal HU set, which is impossible:
bounded comprehension forms its Russell subset, that subset is HU, and
its membership in the purported universal HU container gives the usual
diagonal contradiction.

The surrounding MLEST hierarchy is available for representing larger
categories. A particular code for the category of all HU sheaves and the
grade at which that code lives are separate representation questions;
no such grade is asserted by this proof.

## 12. Source and proof-status ledger

| Item | Source or status |
| --- | --- |
| HU inheritance, tuple closure, existing represented collection closure | `MLEST/HUInfinity/Hereditary.lean` |
| HU products, powers, function objects, evaluation, currying, equalizers | `MLEST/HUInfinity/Operations.lean` |
| Exact binary/ternary representation and finite-formula machinery | `MLEST/MRPPT/FirstOrder.lean` |
| Relational presheaves, actions, natural transformations, `PRep`, `NRep` | `MLEST/MRPPT/Presheaves.lean` |
| Concrete represented sites, sieves, matching families, sheaves, and universal-property specification | Checked `SheafificationSpecification.lean` |
| HU closure of actual grade-two presheaf and transformation codes | Checked `PresheafHUBridge.lean` and import bridges in `SheafMatching.lean` |
| HU matching-family object and effective quotient | Checked `SheafMatching.lean`, `SheafQuotients.lean`, and `SheafPlusQuotient.lean` |
| Actual restriction action, presheaf laws, and natural unit | Checked `SheafRestrictions.lean`, `SheafPlusPresheaf.lean`, and `SheafPlusUnit.lean` |
| Plus separatedness and double-plus sheaf property | Checked `SheafPlusSeparation.lean` and `SheafPlusGluing.lean` |
| Full exact represented universal factorization | Checked `SheafMorphisms.lean`, `SheafPlusUniversal.lean`, `SheafComposition.lean`, and final `Sheafification.lean` |
| Preservation of finite limits | Checked `SheafPlusLeftExact.lean`, `SheafPointwiseLimits.lean`, and `SheafLeftExact.lean`; mathematical argument in Section 8 |
| Bundled sheaf categories, reflector functor, and adjunction | Checked `SheafCategories.lean` and `SheafAdjunction.lean` |
| Actual represented finite limits | Checked `SheafLimitData.lean` and `SheafFiniteLimits.lean` |
| Cartesian exponentials | Checked `SheafExponentials.lean`, `SheafCartesianClosed.lean`, and `SheafClosedStructure.lean` |
| Closed-sieve sheaf and characteristic maps | Checked `SheafClosedSieves.lean`, `SheafOmega.lean`, and `SheafCharacteristic.lean` |
| Classifier pullback and uniqueness | Checked `SheafClassifier.lean`, with `SheafPullbackFibers.lean` and `SheafEvaluation.lean` |
| Complete elementary-topos and left-exact-reflection endpoint | Checked `SheafTopos.lean`: `hu_sheaf_topos` and `hu_sheafification_complete` |
| New Replacement or collection scheme | None used or proposed here |
| Choice of representatives for all equivalence classes | None used |
| Arbitrary external subsets or matching families | Not part of the theorem |
| One HU object containing all internal sheaves | Not asserted |

The ordinary logical use of an existential witness for one fixed input
does not create a global selection function. The only simultaneous
selection in Section 6 is selection of **unique** preimages, whose exact
graph is constructed by bounded comprehension. This is why neither the
sheaf proof nor its representation argument hides a new choice or
Replacement assumption.

## References

1. Nicola Gambino, **The associated sheaf functor theorem in algebraic set
   theory**, *Annals of Pure and Applied Logic* **156** (2008), 68–77.
   DOI: [10.1016/j.apal.2008.06.008](https://doi.org/10.1016/j.apal.2008.06.008).
   [Accepted manuscript](https://eprints.whiterose.ac.uk/id/eprint/113165/1/associated-sheaf.pdf).
   Its introduction states the elementary-topos internal-site setting and
   the left exact associated-sheaf adjunction. The present chapter uses
   the existing HU power-object setting, rather than adding the more
   general small-map axioms studied in that paper.

2. **The Stacks Project**, Section 7.10, *Sheafification*,
   [Tag 00W1](https://stacks.math.columbia.edu/tag/00W1).
   This is a standard source for the plus construction, separatedness,
   double-plus sheafification, the universal property, and preservation
   of finite limits. The HU bounds and grade-two representation checks
   in this chapter are the argument applying those constructions to the
   supplied MLEST system.

3. The supplied **MLEST–Feferman–HU** source archive, especially
   `HU_ER_CONSTRUCTION_CHECKED.md` and the Lean modules listed above.
   Its global HU existence endpoint retains the explicit
   `ERPartitionTheorem` premise described in that document. The
   sheafification result here is a consequence inside any model with the
   stated HU structures; it neither discharges that model-existence
   premise nor replaces the original endpoint by a stronger one.
