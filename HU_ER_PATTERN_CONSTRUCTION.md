# HU Infinity: Erdős–Rado finite-pattern shift

## Scope

This checkpoint develops the ordinary ZFC route only. The original HU/Feferman endpoint is unchanged. It supersedes the Skolem-hull portion of the mathematical ZFC argument in `HU_INFINITY_TWO_CONSTRUCTIONS.md`, not the measurable-cardinal route or the frozen verified MLEST development. The new Lean sources have **not been compiled**. The partition theorem and the large ground-array construction still need to be formalized before the final model-existence theorem can be proved in Lean. The following is the conventional mathematical construction, not a claim of new kernel verification.

## 1. Partition input (ordinary ZFC)

Let \(\delta=(\beth_\omega)^+\) and use the well-ordered set of ordinals below \(\delta\). The ordinary Erdős–Rado theorem, in its infinite-cardinal form, gives for each positive finite \(r\)

\[
(\beth_{r-1}(\aleph_0))^+\longrightarrow(\aleph_1)^r_{\aleph_0}.
\]

Thus every countably colored increasing \(r\)-tuple of indices from \(\delta\) has a homogeneous sequence of any prescribed finite length. The zero-arity case only requires that the index set have arbitrarily long finite increasing sequences. `SingleER` is the exact finite-target partition proposition in the new source. It is a *premise* of the Lean shift construction, not a new axiom, and is not yet proved for this index set in the repository.

For a finite family of countably colored tuples of possibly different finite arities, take their maximum arity \(r\). Color each increasing \(r\)-tuple by the finite vector of the colors of its initial segments of the respective arities. This is countably many colors. Find a homogeneous sequence of length \(N+r\). Any two subtuples of a given smaller arity in the first \(N\) positions can be completed to \(r\)-tuples using points of the tail. Their colors are equal. This gives simultaneous homogeneity of the first \(N\) positions. No infinite simultaneous homogeneity principle or large cardinal is used. This finite reduction is implemented in `finiteER_of_singleER`.

## 2. Finite-pattern ultrafilter

Let \(J=\delta^{\mathbb Z}\), and \(\tau_k(v)(i)=v(i+k)\). Consider the following subsets of \(J\):

* the sets enforcing \(v(i)<v(j)\) for every fixed pair \(i<j\);
* for every \(r\), every countably valued coloring \(h:\delta^r\to\omega\), and every integer \(i,j\), the set enforcing
\[
h(v(i),\ldots,v(i+r-1))=h(v(j),\ldots,v(j+r-1)).
\]

Every finite collection of these requirements mentions finitely many colors and an interval of finitely many coordinates. By Section 1, assign a sufficiently long common homogeneous increasing sequence to that interval, and arbitrary values elsewhere. Hence the generating sets have the finite intersection property. They are a set, so the ordinary ultrafilter lemma in ZFC gives an ultrafilter \(U\) containing them. This is NOT a countably complete ultrafilter.

Every finitely supported \(f:J\to\omega\) is determined by the coordinates in some finite interval (enlarge its finite support if necessary). Express it as a coloring of the corresponding consecutive tuple. The generating conditions imply
\[
\{v:f(v)=f(\tau_k v)\}\in U
\]
for every integer \(k\). Applying this to characteristic functions proves shift invariance of every finitely supported predicate. It is not necessary to assert shift invariance of arbitrary subsets of \(J\).

This is the content of `ERFilter.lean`: finite homogeneity, FIP, ultrafilter existence and finite-support color invariance. No assumption of an already existing elementary automorphism is made.

## 3. Finite-support elementary ultrapower and countable reduction

For any nonempty ground auxiliary structure \(G\) in the binary relational language of the existing repository, consider its ordinary ultrapower \(G^J/U\). Let \(H\) be the subset of classes having finitely supported representatives. It is elementary: given an existential formula with parameters represented by finitely supported functions \(f_1,\ldots,f_n\), use choice to select a witness for each possible tuple of ground parameter values when a witness exists, a default otherwise. Composing this witness selection with the parameter functions gives a finitely supported function. Łoś's theorem and Tarski–Vaught yield the elementary-substructure claim. The ground embeds by constant representatives.

Translation \([f]\mapsto[f\circ\tau_{-1}]\) is well-defined by finite-support invariance of equality tests. Its inverse uses \(\tau_1\). Finite-support invariance of relation tests, or of each first-order formula on finitely many parameter functions, proves it is an automorphism \(j\). If \(q:\delta\to G\) is the injection of index nodes, set \(c_i=[v\mapsto q(v(i))]\). These are strictly ordered in the auxiliary index relation and satisfy \(j(c_i)=c_{i-1}\).

Crucially, let \(S\subseteq G\) be any externally countable ground fiber. Choose an injective code from \(S\) into positive natural numbers, and assign code zero off \(S\). If \([f]\) lies in the ultrapower interpretation of that fiber, then \(f(v)\in S\) on a large set. The countably valued composite code is invariant under translation on a large set by Section 2. On the intersection, \(f(v)=f(\tau_{-1}v)\) by injectivity. So \(j([f])=[f]\). This proves pointwise fixedness of the *entire* interpreted fiber. It does not assert that every element is a constant representative, or that the natural numbers in the shifted structure are externally standard.

`ERHull.lean` implements these steps using the actual elementary ultrapower interfaces of the frozen core. `exists_ER_shift` constructs a shift from `SingleER`, rather than taking a shift as a premise. `ERCountable.lean` applies the existing countable elementary-substructure reduction in the language marked with the graph of the automorphism. The seed contains every \(c_i\) and all countably many named ground elements needed for the interpretation. Since the shift graph is functional and bijective, the countable substructure is closed under the shift and its inverse. All positive auxiliary sentences, including finite formulas with the retained names, transfer. The pointwise-fixed countable fiber property also restricts to this substructure. No Skolemization or EM-model existence theorem is required.

## 4. The large ground array and exact global table

Use Section 1 of `HU_INFINITY_TWO_CONSTRUCTIONS.md` with \(\kappa=2^\delta\). For every nonzero \(\lambda<\delta\), \(\kappa^\lambda=\kappa\). Choose \(\beta\) limit with cofinality greater than \(\kappa\), for example \(\kappa^+\). The first-membership domain is the rank hierarchy over the tagged atom \(v\), with \(v\)'s first extension interpreted as the entire domain. Ordinary bounded subsets have ordinary set labels. Every subset of size at most \(\kappa\) is bounded and has a label. Preserve the ordinary natural-number object \(N\), all its finite ordinals and its exact recursion/arithmetic graphs. The first-language ordinal predicate excludes the universal tag and its occurrence in a transitive ordinal, so the finite natural objects and first-language induction have their usual meaning.

Construct the elementary stages of size \(\kappa\), indexed by \(\delta\), with the two small-set closure properties and fresh-witness condition in that document. Regularity of \(\delta\) ensures closure of the union of \(\delta\) closure steps under every \(<\delta\)-sized subset. The cardinal exponent calculation bounds the total size of those steps. An unrepresented definable collection over one stage is unrepresented in the ambient structure by elementarity; its size is greater than \(\kappa\). Therefore one can choose \(\kappa\) fresh witnesses in subsequent stages. This gives the required neighbors in the matching.

Build each reservoir in the full two-sorted structure with the entire stage as the retained individual sort, using an elementary hull of size \(\kappa\). Include all first extensions, all definable subsets, \(\kappa\) nondefinable subsets, arithmetic and incoming mixed composition tables. The nondefinable subsets exist by Cantor and the bound on parametrically definable subsets. Full two-sorted separation and selection of a function from a binary relation are expressible first-order witness assertions, so the elementary reservoir gives fixed-container comprehension and represented Choice after the readout. The arithmetic witness laws likewise transfer from the full two-sorted arithmetic interpretation on the ground numeral fiber.

For \(i<k\), the cross-stage assignment \(b_{ik}:M_k\simeq R_i\) reserves all old labels for their first-extension traces. The unreserved definable subsets have \(\kappa\) eligible fresh members in \(M_k\); nondefinable subsets have all fresh labels as candidates, and each fresh label has \(\kappa\) eligible nondefinable subsets. Alternating the enumerations for \(\kappa\) steps supplies the bijection. At each step only fewer than \(\kappa\) nonreserved matches have been used. The mixed composition table from \(i\) to \(k\) is computed using the already constructed assignment and the two stage relations, and put in \(R_k\) before that reservoir is formed. Its definition does not depend on \(R_k\). This retains the exact table-reservation scheme, rather than adding a table-existence hypothesis to MLEST.

Mark a reservoir code small precisely when its incidence set has size less than \(\delta\). All marked subsets in a stage have a first representative with stable extension in subsequent stages by the closure conditions. For each unmarked code choose an injection of the entire index set \(\delta\) into its incidence set. Record its graph by the original auxiliary tuple relation. This verifies precisely `AuxLaw.finiteRep`, `finiteStable`, `enumTotal`, and `enumInjective` with the small marker substituted for the original finite marker. These formulas say nothing about actual finiteness in a shifted structure. This ground-array verification remains to be implemented in Lean.

## 5. Readout, Uniform Collection, and the natural numbers object

Apply Sections 1–3 to the large auxiliary array of Section 4, naming \(N\) and the arithmetic data. Let the upper and lower stages be those of \(c_0,c_{-1}\), let \(b\) be the assigned bijection, and define second membership by \(x\in_2 a\) iff \(j(x)\) lies in the incidence set of \(b(a)\). The original readout gives uniformity iff the label is fixed, fixed-container comprehension, represented Choice, first and second extensionality, Uniform Powerset, Uniform Universal Set, arithmetic, adjacent Uniformity, and the exact composition table. To see the table explicitly, the reserved mixed-composition subset at the upper stage shifts into the lower reservoir, so its unique assignment representative has precisely the required second extension. This uses the same mixed query as the original construction.

If all members of a second extension are uniform, the assigned code is pointwise fixed on its incidence set. Code extensionality and equivariance fix the code itself. If unmarked, its enumeration at \(c_0\) yields a member whose image at \(c_{-1}\) is the same member, violating injectivity. Therefore the code is marked small. Its stable first representative is fixed, by first extensionality applied after shifting; reservation and assignment injectivity then make the second representative uniform. `ERCollection.lean` supplies this part directly on a countable shifted diagram, using the existing first-order syntax and four UC laws rather than requiring external finiteness. Its `CollectionLaws` premise concerns only laws of the *ground* auxiliary structure; proof of that premise for Section 4 still needs Lean work.

The named natural-number label is fixed; its first-membership fiber consists entirely of fixed individuals by Section 3. The transferred first-language transitivity gives hereditary uniformity of \(N\) with a transitive witness. The designated recursion laws are retained. The graph-compression and NNO argument of the original HU extension then yields `HasHUNNO`, and the HU categorical operations yield the well-pointed Boolean elementary topos with Choice and NNO. The old higher-membership assembly preserves the two-level laws and the sentence asserting this NNO, giving one model with the Feferman and MRPPT properties as well. This last assembly requires a genuinely constructed two-level model.

The intended relative-consistency result remains, mathematically, \(\operatorname{Con}(\mathrm{ZFC})\Rightarrow\operatorname{Con}(\mathsf{MLEST}_{UC}+\mathsf{ETCS}(\mathbf{HU}_2))\). No measurable cardinal is needed. Replacement is used, so no claim about Zermelo set theory with Choice is made. The argument is conventional and has not received independent mathematical review or new kernel verification.

## 6. Exact remaining Lean work

* Prove the finite-target Erdős–Rado partition input `SingleER` for a sufficiently large well-ordered index type, or use a genuinely verified library theorem giving it. No new axiom is licensed.
* Implement the rank hierarchy, large elementary stages and reservoirs, matching, and the old auxiliary-table laws from Section 4; extract and certify the new two-level frame, including the named HU recursion data. The existing `GroundArrayData` is specifically tied to the old countable-stage, finite-subset seed, so its ground existence theorem cannot be reused unchanged. The new shift and collection readouts do not prove this large-array existence.
* Conclude the actual `HUTwoLevelExists`, then use the previous shared `hu_feferman_of_two_level`. Audit the ordinary categorical ETCS interpretation as well as its represented graph operations.
* Compile and repair every new module and replay the relevant endpoint. This environment lacks Lean and Lake. The provided command checks checksums before it attempts compilation; a passed checksum is not a proof check.

The two earlier model-existence obligations have NOT been replaced by new axioms or discharged by the conditional endpoint. The measurable route remains untouched. No extra internal formalization of ZFC deduction is requested.
