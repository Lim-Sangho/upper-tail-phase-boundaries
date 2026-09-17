# Formalization guide

This guide connects the definitions, proofs and numbered results of the
[paper](paper/paper.tex) to their Lean declarations. It covers Sections 2–7 and
Appendices A–D; what is left out is listed under *Scope*.

## Definitions and notation

The paper fixes a finite simple graph `H` with `N = |V(H)|` vertices, `m` edges
and maximum degree at least two, and studies the variational problem
`Φ_H(p,r) = inf { I_p(W) : t(H,W) ≥ r^m }` for `0 < p < r < 1`, and in
particular the value of `p` at which the constant graphon `W ≡ r` stops being a
minimizer.

| Paper notation or concept | Lean representation |
|---|---|
| A graphon on `[0,1]²` | `Graphon` is a symmetric measurable kernel on `ℝ²` with values in `[0,1]`; integration uses `unitμ` on `[0,1]` and `gμ` on its square. `UnitGraphon` uses the paper's domain directly, and the conversions in [UnitGraphon.lean](UpperTailBoundary/Preliminaries/Graphons/UnitGraphon.lean) preserve all densities. |
| A kernel `U : [0,1]² → [0,∞)` | [`Kernel`](UpperTailBoundary/Preliminaries/Kernel.lean#L27) is a bounded symmetric measurable function on `ℝ²`; nonnegativity is a hypothesis where it is needed. [`Kernel.ofGraphon`](UpperTailBoundary/Preliminaries/Kernel.lean#L43) embeds graphons, and `Kernel.tDensity` extends `Graphon.tDensity`. |
| `e(W)`, `t(H,W)`, `J_p`, `I_p` | `Graphon.edgeDensity`, `Graphon.tDensity`, `Jp`, `Graphon.Ip`. |
| `M_j(U)`, `d_{U,j}`, `d_W` | [`Kernel.moment`](UpperTailBoundary/Preliminaries/Kernel.lean#L87) (a real exponent, with `M_0 = 1`), [`Kernel.degreeMoment`](UpperTailBoundary/Preliminaries/Kernel.lean#L90), [`Graphon.degree`](UpperTailBoundary/Preliminaries/Kernel.lean#L95). |
| `ℓ(p) = log(p/(1-p))`, its inverse | [`logOdds`](UpperTailBoundary/Preliminaries/LogOdds.lean#L16) and [`sigmoid`](UpperTailBoundary/Preliminaries/LogOdds.lean#L19). |
| `Φ_H(p,r)`, feasibility, minimizers | [`phiVar`](UpperTailBoundary/Preliminaries/Graphons/Variational.lean#L40), [`Feasible`](UpperTailBoundary/Preliminaries/Graphons/Variational.lean#L36), [`IsMinimizer`](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L30); `constGraphon r` is `W ≡ r` and [`Graphon.IsConst`](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L34) says that a graphon equals `r` almost everywhere. |
| `κ_H(r)` and the phase boundary `p_H(r)` ([Definition 2.2][def:phase-boundary]) | [`kappaH`](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L80), an infimum in `ℝ≥0∞` so that the empty case is `∞`, and [`pH`](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L86), which is `0` when `κ_H(r) = ∞`. |
| `C_d(u,r)`, `D_{H,r}` ([Eq. (13)][eq:DH-definition]) | [`tangentRemainder`](UpperTailBoundary/LocalBoundary/Defs.lean#L23) and [`DHr`](UpperTailBoundary/LocalBoundary/Defs.lean#L27). |
| `κ*_H(r)`, `p*_H(r)` ([Eq. (14)][eq:kstar-definition]) | [`kappaStar`](UpperTailBoundary/LocalBoundary/Defs.lean#L32) and [`pStar`](UpperTailBoundary/LocalBoundary/Defs.lean#L36). |
| `κ^loc_H(r)` ([Eq. (15)][eq:kloc-definition]) | [`kappaLoc`](UpperTailBoundary/LocalBoundary/Defs.lean#L42), written as a supremum over `η > 0` of infima, which is the limit because the infima are monotone. |
| `W^{(u)}_{ε,s}` ([Eq. (16)][eq:small-block-graphon]) | [`smallBlockGraphon`](UpperTailBoundary/LocalBoundary/Defs.lean#L59), the bipodal graphon with first block `[0,ε]`. |
| The degree-moment inequality ([Definition 4.1][def:degree-moment]) | [`DegreeMomentInequality`](UpperTailBoundary/DegreeMoment/Defs.lean#L21). |
| [Eq. (28)][eq:degree-condition] `2 ≤ δ(H) ≤ Δ(H) ≤ 2δ(H)` | [`DegreeCondition`](UpperTailBoundary/DegreeMoment/Defs.lean#L26). |
| `π_{H,r}` ([Eq. (24)][eq:degree-polynomial]), `Z` ([Eq. (26)][eq:gap-function]) | [`degreePolynomial`](UpperTailBoundary/DegreeMoment/Defs.lean#L30) and [`boundaryZeroFunction`](UpperTailBoundary/DegreeMoment/Defs.lean#L34). |
| `I(Z₁;Z₂|ξ)` ([Lemma 2.9][lem:mutual-information-identity]) | [`condMutualInfo`](UpperTailBoundary/Preliminaries/AnalyticInequalities.lean#L51), written out as an explicit integral with the convention `0 log(·) = 0`. |
| [Eq. (33)][eq:path-strict-target], the strict bound on the target | [`StrictTarget`](UpperTailBoundary/Paths/Main.lean#L25). |
| `r_k = (k-1)/k`, `q_{k,r}` ([Eq. (47)][eq:star-partner]), `λ_{k,r}` ([Eq. (48)][eq:star-lambda]) | [`rk`](UpperTailBoundary/Stars/Main.lean#L39), [`starPartner`](UpperTailBoundary/Stars/Main.lean#L43), [`starLambda`](UpperTailBoundary/Stars/Main.lean#L49); `K_{1,k}` is [`starGraph`](UpperTailBoundary/Stars/Main.lean#L36). |
| The join `G₁ + G₂` | [`graphJoin`](UpperTailBoundary/Families/Main.lean#L46), the disjoint union joined by a complete bipartite graph. Cartesian products use Mathlib's `SimpleGraph.boxProd` (`□`) and `SimpleGraph.pathGraph`. |

"`W ≡ r` is the unique minimizer" is formalized as: every minimizer equals `r`
almost everywhere. Since graphons that agree almost everywhere are at cut
distance zero, this is uniqueness up to relabeling.

## Proof overview

Three quantities are compared: the phase boundary `κ_H(r)`, its local version
`κ^loc_H(r)`, obtained by restricting to graphons with edge density close to `r`,
and the explicit one-variable quantity `κ*_H(r)`, which depends on `H` only
through its degree sequence. Always `κ_H ≤ κ^loc` and `κ_H ≤ κ*_H`.

The first half of the paper proves `κ^loc_H = κ*_H`
([local_boundary](UpperTailBoundary/LocalBoundary/Main.lean#L506)). The upper
bound comes from the explicit bipodal family `W^{(u)}_{ε,s}`, whose cost and
`H`-density are expanded to first order in the block size `ε`
([small_block_expansion](UpperTailBoundary/LocalBoundary/Main.lean#L49)). The
lower bound is the harder direction: for a feasible graphon `W` with `e(W)`
close to `r`, the degree function `d_W` is close to `r` in `L²`, and the first
variation of `t(H,·)` at the constant graphon, together with the mutual
information identity, gives `I_r(W) ≥ (κ*_H(r) - o(1))(r - e(W))`
([first_order_expansion](UpperTailBoundary/LocalBoundary/Main.lean#L342)).
Whenever the two boundaries differ, compactness turns the gap into a second
minimizer at `p = p_H(r)` with edge density bounded away from `r`
([coexistence](UpperTailBoundary/LocalBoundary/Main.lean#L715)).

The second half looks for conditions under which the global and local boundaries
agree. The degree-moment inequality is such a condition: if it holds, then a
feasible graphon with `e(W) < r` costs at least `κ*_H(r)(r - e(W))`, because the
inequality is exactly what is needed to bound the degree polynomial `π_{H,r}`
along the segment from `r` to the degrees of `W`
([degree_moment_equality](UpperTailBoundary/DegreeMoment/Main.lean#L105)).
Under the extra degree condition, the gap function `Z` has at most two zeros in
`[0,1]`, which upgrades the bound to a strict one and gives uniqueness
([at_most_two_zeros](UpperTailBoundary/DegreeMoment/Main.lean#L236),
[degree_moment_uniqueness](UpperTailBoundary/DegreeMoment/Main.lean#L246)).

The last three sections verify or refute the hypothesis for concrete graphs.
Regular graphs satisfy it by the generalized Hölder inequality
([regular_degree_moment](UpperTailBoundary/DegreeMoment/Main.lean#L313)) and
recover the Lubetzky–Zhao boundary
([lz_agreement](UpperTailBoundary/DegreeMoment/Main.lean#L351)). Paths with at
least four vertices satisfy it through a spectral inequality for the transfer
operator ([path_degree_moment](UpperTailBoundary/Paths/Main.lean#L416)); `P₃`
does not, and needs a separate convexity argument
([P3_strict](UpperTailBoundary/Paths/Main.lean#L191)). Stars never satisfy it,
yet small stars still have `κ_H = κ*_H`, and large stars do not.

## Paper-to-Lean correspondence

Paper citations use the compiled numbers and link to the corresponding LaTeX
source. Lean links point to declaration lines. Names are relative to
`UpperTailBoundary`.

### Preliminaries (Section 2)

| Paper result | Lean declaration |
|---|---|
| [Lemma 2.1][lem:change-of-reference] — Change of reference density | [pointwise_change_of_reference](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L37) and [change_of_reference](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L49) |
| [Definition 2.2][def:phase-boundary] — The phase boundary | [kappaH](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L80), [pH](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L86) |
| [Proposition 2.3][prop:phase-characterization] — Characterization of `p_H(r)` | [phase_characterization](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L202), with the two directions isolated as [pH_lt_iff](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L90) and [lt_pH_iff](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L110) |
| [Lemma 2.4][lem:kappa-positive] — `κ_H(r) > 0` | [kappa_positive](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L326) |
| [Lemma 2.6][lem:limits-of-minimizers] — Limits of minimizers | [limits_of_minimizers](UpperTailBoundary/Preliminaries/PhaseBoundary.lean#L449) |
| [Lemma 2.7][lem:finner] — Finner's generalized Hölder inequality | Assumed: the axiom [finner](UpperTailBoundary/Preliminaries/Support/Finner.lean#L24); the consequence used in the paper is [finner_max_degree_bound](UpperTailBoundary/Preliminaries/AnalyticInequalities.lean#L27) |
| [Lemma 2.8][lem:moment-log-convexity] — Log-convexity of moments | [moment_log_convexity](UpperTailBoundary/Preliminaries/AnalyticInequalities.lean#L34) and [moment_rpow_mono](UpperTailBoundary/Preliminaries/AnalyticInequalities.lean#L40) |
| [Lemma 2.9][lem:mutual-information-identity] — Mutual information identity | [mutual_information_identity](UpperTailBoundary/Preliminaries/AnalyticInequalities.lean#L60), with the degree bound [degree_function_bound](UpperTailBoundary/Preliminaries/AnalyticInequalities.lean#L89) |

### The local boundary (Section 3)

| Paper result | Lean declaration |
|---|---|
| [Theorem 3.1][thm:local-boundary] — `κ^loc_H(r) = κ*_H(r)` | [local_boundary](UpperTailBoundary/LocalBoundary/Main.lean#L506) |
| [Lemma 3.2][lem:small-block-expansion] — Small-block expansion | [small_block_expansion](UpperTailBoundary/LocalBoundary/Main.lean#L49); the family itself is [small_block_family](UpperTailBoundary/LocalBoundary/Main.lean#L448) and its bipodality [isBipodal_smallBlockGraphon](UpperTailBoundary/LocalBoundary/Main.lean#L441) |
| [Lemma 3.4][lem:first-order-expansion] — First-order expansion | [first_order_expansion](UpperTailBoundary/LocalBoundary/Main.lean#L342) |
| [Corollary 3.5][cor:local-optimality] — Local optimality of `W ≡ r` | [local_optimality](UpperTailBoundary/LocalBoundary/Main.lean#L644), with the auxiliary [exists_eta_of_lt_kappaLoc](UpperTailBoundary/LocalBoundary/Main.lean#L494) and [kappaLoc_inf_le](UpperTailBoundary/LocalBoundary/Main.lean#L483) |
| [Theorem 3.6][thm:coexistence] — Coexistence when the boundaries differ | [coexistence](UpperTailBoundary/LocalBoundary/Main.lean#L715) |
| [Corollary 3.7][cor:uniqueness-implies-equality] — Uniqueness implies equality | [uniqueness_implies_equality](UpperTailBoundary/LocalBoundary/Main.lean#L865) |
| `κ*_H(r) > 0` (used throughout Section 3) | [kappaStar_pos](UpperTailBoundary/LocalBoundary/Main.lean#L23) |

### The degree-moment inequality (Section 4)

| Paper result | Lean declaration |
|---|---|
| [Definition 4.1][def:degree-moment] | [DegreeMomentInequality](UpperTailBoundary/DegreeMoment/Defs.lean#L21) |
| [Lemma 4.2][lem:scaling] — Scaling | [scaling](UpperTailBoundary/DegreeMoment/Main.lean#L23) |
| [Lemma 4.3][lem:degree-moment-density] — Densities of the degree functions | [degree_moment_density](UpperTailBoundary/DegreeMoment/Main.lean#L51) |
| [Lemma 4.4][lem:degree-polynomial-identity] — `π_{H,r}` and `D_{H,r}` | [degree_polynomial_identity](UpperTailBoundary/DegreeMoment/Main.lean#L85) |
| [Theorem 4.5][thm:degree-moment-equality] — `p_H = p*_H` | [degree_moment_equality](UpperTailBoundary/DegreeMoment/Main.lean#L105) |
| [Proposition 4.6][prop:one-sided-zeros] — One-sided zeros of `Z` | [one_sided_zeros](UpperTailBoundary/DegreeMoment/Main.lean#L135) |
| [Lemma 4.7][lem:at-most-two-zeros] — At most two zeros | [at_most_two_zeros](UpperTailBoundary/DegreeMoment/Main.lean#L236) |
| [Theorem 4.8][thm:degree-moment-uniqueness] — Uniqueness on the boundary | [degree_moment_uniqueness](UpperTailBoundary/DegreeMoment/Main.lean#L246) |
| [Proposition 4.9][prop:regular-degree-moment] — Regular graphs | [regular_degree_moment](UpperTailBoundary/DegreeMoment/Main.lean#L313) |
| [Proposition 4.10][prop:lz-agreement] — The Lubetzky–Zhao boundary | [lz_agreement](UpperTailBoundary/DegreeMoment/Main.lean#L351) |

### Paths (Section 5) and Appendix A

| Paper result | Lean declaration |
|---|---|
| [Theorem 5.1][thm:paths] — The phase boundary of `P_k` | [paths](UpperTailBoundary/Paths/Main.lean#L598) |
| [Lemma 5.2][lem:entropy-quadratic] — A quadratic lower bound for `J_r` | [entropy_quadratic](UpperTailBoundary/Paths/Main.lean#L33) |
| [Proposition 5.3][prop:path-local-boundary] — `κ*_{P_k}` in closed form | [path_local_boundary](UpperTailBoundary/Paths/Main.lean#L75) |
| [Lemma 5.4][lem:eta-convex] — Convexity of `ψ` | [Paths.convexOn_psi](UpperTailBoundary/Paths/Support/EtaConvex.lean#L301), [Paths.antitoneOn_psi](UpperTailBoundary/Paths/Support/EtaConvex.lean#L317) and the second-derivative bound [Paths.one_div_le_two_mul_psiSecond](UpperTailBoundary/Paths/Support/EtaConvex.lean#L268) |
| [Proposition 5.5][prop:P3-strict] — `P₃` | [P3_strict](UpperTailBoundary/Paths/Main.lean#L191) |
| [Lemma 5.6][lem:spectral-path] — Spectral inequality | [spectral_path](UpperTailBoundary/Paths/Main.lean#L297), stated with the iterated integral [kernelPower](UpperTailBoundary/Paths/Main.lean#L290) |
| [Proposition 5.7][prop:path-degree-moment] — `P_k` satisfies the inequality | [path_degree_moment](UpperTailBoundary/Paths/Main.lean#L416) |
| [Lemma 5.8][lem:path-L2] — An `L²` bound | [path_L2](UpperTailBoundary/Paths/Main.lean#L451) |
| [Proposition 5.9][prop:long-path-strict] — Strictness for `k ≥ 4` | [long_path_strict](UpperTailBoundary/Paths/Main.lean#L518) |
| [Lemma A.1][lem:finite-path] — The finite-dimensional inequality | [finite_path](UpperTailBoundary/Paths/Main.lean#L669) |
| [Lemma A.2][lem:two-point] — The two-point inequality | [two_point](UpperTailBoundary/Paths/Main.lean#L676) |

### Further families of graphs (Section 6) and Appendix B

[Theorem 6.1][thm:families] is the conjunction of five theorems, one per family, and each is a
separate Lean declaration. Its closing sentence — that every such graph has `p_H = p*_H` with
`W ≡ r` the unique minimizer on the boundary — is
[degree_moment_equality](UpperTailBoundary/DegreeMoment/Main.lean#L105) and
[degree_moment_uniqueness](UpperTailBoundary/DegreeMoment/Main.lean#L246) applied to their
conclusions.

Each family theorem follows the pattern of the paper: the degree bookkeeping gives
`eq:degree-condition` and rewrites the average of degree moments, [Lemma 4.2][lem:scaling] reduces
the degree-moment inequality to a bound `t(H,U) ≤ 1` for kernels whose averaged moments are at most
one, and that bound is a separate lemma.

| Paper result | Lean declaration |
|---|---|
| [Theorem 6.1][thm:families] (a)–(e) | [ladders](UpperTailBoundary/Families/Main.lean#L388), [grids](UpperTailBoundary/Families/Main.lean#L422), [identification](UpperTailBoundary/Families/Identification.lean#L538), [edgeJoining](UpperTailBoundary/Families/EdgeJoining.lean#L356), [joins](UpperTailBoundary/Families/Main.lean#L456) |
| [Lemma 6.2][lem:marginal] — Convexity inequality for degree functions | [Families.integral_degreeMoment_one_rpow_le](UpperTailBoundary/Families/Support/Marginal.lean#L409); for a power of the kernel, [Families.integral_degreeMoment_rpow_le](UpperTailBoundary/Families/Support/Marginal.lean#L587) |
| [Lemma 6.3][lem:rooted-regular] — Rooted bound for regular graphs | [Families.rootedDensity_le](UpperTailBoundary/Families/Support/Marginal.lean#L639), with [Families.rootedDensity](UpperTailBoundary/Families/Support/Marginal.lean#L607) |
| [Theorem 6.4][thm:ladders] — `P_n □ F` | [ladders](UpperTailBoundary/Families/Main.lean#L388); the kernel bound [Families.ladder_tDensity_le_one](UpperTailBoundary/Families/Main.lean#L211) is [Families.ladder_tDensity_le_one_aux](UpperTailBoundary/Families/Support/Ladders.lean#L1856) |
| [Lemma 6.5][lem:ladder-base], [Eq. (37)][eq:ladder-base-holder], [Eq. (38)][eq:ladder-transfer] | [Families.ladder_base_holder](UpperTailBoundary/Families/Support/Ladders.lean#L1162) and [Families.ladderPow_le_hs](UpperTailBoundary/Families/Support/Ladders.lean#L419) |
| [Theorem 6.6][thm:grids] — `P_n □ P_k` | [grids](UpperTailBoundary/Families/Main.lean#L422); the kernel bound [Families.grid_tDensity_le_one](UpperTailBoundary/Families/Main.lean#L223) is [Families.grid_tDensity_le_one_aux](UpperTailBoundary/Families/Support/Grids.lean#L37) |
| [Lemma 6.7][lem:grid-corner] — Corner bound | [Families.grid_corner_le](UpperTailBoundary/Families/Support/GridTransfer.lean#L482) |
| [Lemma 6.8][lem:grid-transfer] — Transfer bound | [Families.grid_hs_sq_le](UpperTailBoundary/Families/Support/GridTransfer.lean#L403) |
| [Definition 6.9][def:identification] — Identifying vertices | [Families.identGraph](UpperTailBoundary/Families/Identification.lean#L154) |
| [Theorem 6.10][thm:identification] — Identification | [identification](UpperTailBoundary/Families/Identification.lean#L538); the kernel bound is [Families.identification_tDensity_le](UpperTailBoundary/Families/Identification.lean#L385) |
| [Definition 6.11][def:edge-joining] — Joining by edges | [Families.edgeJoinGraph](UpperTailBoundary/Families/EdgeJoining.lean#L60) |
| [Theorem 6.12][thm:edge-joining] — Edge joining | [edgeJoining](UpperTailBoundary/Families/EdgeJoining.lean#L356); the kernel bound is [Families.edgeJoining_tDensity_le](UpperTailBoundary/Families/EdgeJoining.lean#L216) |
| [Theorem 6.13][thm:joins] — Joins of regular graphs | [joins](UpperTailBoundary/Families/Main.lean#L456); the kernel bound is [Families.join_tDensity_le_one](UpperTailBoundary/Families/Main.lean#L240), from [Families.tDensity_join_le](UpperTailBoundary/Families/Support/JoinFinner.lean#L533) |
| [Lemma B.1][lem:ladder-base-scalar], [Lemma B.2][lem:ladder-transfer-scalar] | [Families.ladder_base_scalar](UpperTailBoundary/Families/Support/Ladders.lean#L1472), [Families.ladder_transfer_scalar](UpperTailBoundary/Families/Support/Ladders.lean#L1691) |
| [Lemma B.3][lem:grid-scalar] | [Families.grid_scalar](UpperTailBoundary/Families/Support/GridScalar.lean#L1044) |
| [Lemma B.4][lem:identification-scalar], [Lemma B.5][lem:edge-joining-scalar] | [Families.identification_scalar](UpperTailBoundary/Families/Support/IdentifyScalar.lean#L81), [Families.edgeJoining_scalar](UpperTailBoundary/Families/Support/IdentifyScalar.lean#L350) |
| [Lemma B.6][lem:join-scalar] | [Families.join_scalar_le_one](UpperTailBoundary/Families/Support/JoinScalar.lean#L253) |

In the Lean statements of [Theorem 6.10][thm:identification] and
[Theorem 6.12][thm:edge-joining], the data of [Definition 6.9][def:identification] are an edge list
`ep : Fin b → Fin 2 → Fin s` of `Γ` and the attachment vertices `att`; the hypotheses are that the
blocks are `d`-regular, that `Γ` has no loops, that the `2b` attachment vertices are distinct and
independent in the disjoint union, and that `L = ∑ᵢ nᵢ - 2b`. Connectedness of `Γ` and of the blocks
is not needed.

### Stars (Section 7) and Appendices C, D

| Paper result | Lean declaration |
|---|---|
| [Theorem 7.1][thm:stars] — Stars | [stars](UpperTailBoundary/Stars/Theorem.lean#L27) |
| [Eq. (47)][eq:star-partner], [Eq. (48)][eq:star-lambda] | [starPartner](UpperTailBoundary/Stars/Main.lean#L43), [starLambda](UpperTailBoundary/Stars/Main.lean#L49), with [starPartner_spec](UpperTailBoundary/Stars/Main.lean#L64) and [starLambda_ne](UpperTailBoundary/Stars/Main.lean#L89) |
| [Lemma 7.2][lem:star-polynomial-bound] — `J_r ≥ λ_{k,r} C_k` | [star_polynomial_bound](UpperTailBoundary/Stars/Main.lean#L110) |
| [Proposition 7.3][prop:star-local] — `κ*_{K_{1,k}}` in closed form | [star_local](UpperTailBoundary/Stars/Main.lean#L136) |
| [Proposition 7.4][prop:stars-fail-degree-moment] — Stars fail the inequality | [stars_fail_degree_moment](UpperTailBoundary/Stars/Main.lean#L331) |
| [Proposition 7.5][prop:star-strict] — Strictness for `k ∈ {3,4}` | [star_strict](UpperTailBoundary/Stars/Main.lean#L591); the case `k = 2` is [Stars.star_two_strict](UpperTailBoundary/Stars/Main.lean#L321) |
| [Lemma 7.6][lem:star-active] — Reduction to an active constraint | [star_active](UpperTailBoundary/Stars/Main.lean#L436) |
| [Lemma 7.7][lem:mutual-information-variance] — Mutual information and variance | [mutual_information_variance](UpperTailBoundary/Stars/Main.lean#L505) |
| [Lemma 7.8][lem:large-star-expansion], [Lemma D.1][lem:large-star-eps] — Expansion for large `k` | [Stars.largeStar_expansion](UpperTailBoundary/Stars/Support/LargeStarExpansion.lean#L118) and the sign of `K_k(h)`, [Stars.largeStar_core](UpperTailBoundary/Stars/Support/LargeStarCore.lean#L123); part (d) of [Theorem 7.1][thm:stars] is [Stars.stars_large](UpperTailBoundary/Stars/Support/LargeStar.lean#L284) |
| [Section C.1][app:stars-reduction] — Reduction to one variable | [Stars.Ip_lower_bound](UpperTailBoundary/Stars/Support/StrictReduction.lean#L227) and [Stars.active_of_key](UpperTailBoundary/Stars/Support/StrictReduction.lean#L266) |
| [Lemmas C.2][lem:K13-B-bound], [C.3][lem:K13-C-curvature] — `K_{1,3}` | Assembled in [Stars.key_three](UpperTailBoundary/Stars/Support/Strict3.lean#L282) |
| [Lemmas C.4][lem:K14-B-bound]–[C.8][lem:K14-high] — `K_{1,4}` | [Stars.k14_low](UpperTailBoundary/Stars/Support/Strict4.lean#L107), [Stars.k14_high](UpperTailBoundary/Stars/Support/Strict4.lean#L316), assembled in [Stars.key_four](UpperTailBoundary/Stars/Support/Strict4.lean#L593) |

## Axioms and dependencies

Besides Lean's foundational axioms `propext`, `Classical.choice` and `Quot.sound`, the development
assumes five external results.

| Axiom | Exact assumed content |
|---|---|
| [finner](UpperTailBoundary/Preliminaries/Support/Finner.lean#L24) | Finner's generalized Hölder inequality for finitely many copies of `([0,1], unitμ)`: if each `f_α ≥ 0` is bounded, measurable, depends only on the coordinates in `S α`, `p_α ≥ 1`, and `∑_{α : i ∈ S α} 1/p_α ≤ 1` for every coordinate `i`, then `∫ ∏_α f_α ≤ ∏_α ‖f_α‖_{p_α}`. |
| [cut_seqCompact](UpperTailBoundary/Preliminaries/Graphons/CutContinuity.lean#L92) | Every graphon sequence has a subsequence converging in cut distance to a graphon. |
| [edgeDensity_cutContinuous](UpperTailBoundary/Preliminaries/Graphons/CutContinuity.lean#L97) | If a graphon sequence converges in cut distance, its edge densities converge. |
| [tDensity_cutContinuous](UpperTailBoundary/Preliminaries/Graphons/CutContinuity.lean#L102) | Under the same convergence, `t(H,W_n) → t(H,W)` for every finite simple graph `H`. |
| [Ip_cut_lowerSemicontinuous](UpperTailBoundary/Preliminaries/Graphons/CutContinuity.lean#L111) | For `0 < p < 1`, the sublevel sets of `I_p` are closed under cut convergence. |

`finner` is [Lemma 2.7][lem:finner], which the paper also quotes from the literature. The four cut
axioms are the standard compactness and continuity facts of dense graph-limit theory; they enter
only through the existence of a minimizer, exactly where the paper uses compactness. The table
records what each main result uses; a dash means that the proof needs none of them.

| Paper result | `finner` | Cut axioms |
|---|:---:|:---:|
| [Proposition 2.3][prop:phase-characterization] — Characterization of `p_H` | — | — |
| [Theorem 3.1][thm:local-boundary] — `κ^loc = κ*` | ✓ | — |
| [Corollary 3.5][cor:local-optimality] — Local optimality | ✓ | — |
| [Theorem 3.6][thm:coexistence] — Coexistence | ✓ | ✓ |
| [Theorem 4.5][thm:degree-moment-equality] — `p_H = p*_H` | ✓ | — |
| [Theorem 4.8][thm:degree-moment-uniqueness] — Uniqueness | ✓ | ✓ |
| [Proposition 4.9][prop:regular-degree-moment] — Regular graphs | ✓ | ✓ |
| [Theorem 5.1][thm:paths] — Paths | ✓ | — |
| [Proposition 5.7][prop:path-degree-moment] — Paths satisfy the inequality | — | — |
| [Theorems 6.4][thm:ladders], [6.10][thm:identification], [6.12][thm:edge-joining], [6.13][thm:joins] | ✓ | — |
| [Theorem 6.6][thm:grids] — Grids | — | — |
| [Proposition 7.5][prop:star-strict] — Strictness for small stars | — | — |
| [Theorem 7.1][thm:stars] — Stars | ✓ | ✓ |

The degree-moment inequality for a regular graph uses only `finner`
([regular_degreeMomentInequality](UpperTailBoundary/DegreeMoment/Main.lean#L286)); the cut axioms in
[Proposition 4.9][prop:regular-degree-moment] come from its statement about minimizers. The
development contains no `sorry` and no other axiom.

## Differences in proof methods

Several Lean proofs take a different route from the paper. The statements are unchanged.

- **[Lemma 5.6][lem:spectral-path], the spectral inequality.** The paper diagonalizes the
  Hilbert–Schmidt operator with kernel `U` on `L²[0,1]`. Mathlib has no Hilbert–Schmidt theory, and
  none is needed: the Lean proof compresses `T` onto the Krylov subspace
  `span{φ, Tφ, …, T^{L-1}φ}`. An orthonormal basis of this finite-dimensional space turns `T` into a
  symmetric matrix whose moments `∑ λᵢⁿ dᵢ²` reproduce `⟨φ, Tⁿφ⟩` exactly for `n ≤ L`, while
  Bessel's inequality gives `∑ λᵢ² ≤ M₂(U)`. `Matrix.IsHermitian.spectral_theorem` and
  [Lemma A.1][lem:finite-path] then finish.
- **[Lemma A.2][lem:two-point], the two-point inequality.** Instead of the paper's case analysis on
  `((L-1)/(L+1))`-powers, the constraint is multiplied by `U+V`. For `U ≤ V` the claim reduces, since
  `L` is even, to `4UV(U³+V³) ≤ (U+V)(U²+V²)²`, whose difference is `(U+V)(U-V)⁴`; this replaces the
  paper's constant `1/(2√2)` by `1/4`. For `V < U` it becomes a discriminant computation using the
  sharp bound `(L-1)U^{L+1} - (L+1)U^{L-1} + 2 ≥ (L²-1)(U-1)²`.
- **[Lemma 6.2][lem:marginal], the convexity inequality.** The paper convexifies the functional
  `E(f) = ∫f^q - (∫f)^q` and settles the general case "by approximation". The Lean proof uses the
  Bregman divergence `R_q(a,b) = a^q + (q-1)b^q - q a b^{q-1}` of `t ↦ t^q` instead. Its Taylor
  remainder `R_q(a,b) = q(q-1)∫₀¹(1-s)(a-b)²((1-s)b+sa)^{q-2} ds` is an integral of jointly convex
  functions, so `R_q` is jointly convex on `[0,∞)²` for `1 ≤ q ≤ 2`, and Jensen's inequality for
  `x ↦ (U(x,y), d_{U,1}(x))`, integrated in `y`, is the lemma. No approximation is needed.
- **The transfer bounds for ladders and grids ([Eq. (38)][eq:ladder-transfer],
  [Lemma 6.8][lem:grid-transfer]).** No spectral theory is used:
  `⟨φ, T^{k+2}φ⟩ = ⟨Tφ, T^k Tφ⟩ ≤ ‖T‖_HS^k ‖Tφ‖²` by Cauchy–Schwarz. For grids, the Hilbert–Schmidt
  norm of the transfer operator is itself written as an iterated integral of a second transfer
  operator along the rungs, which is bounded in the same way; two Hölder steps then give the
  paper's bound, so [Theorem 6.6][thm:grids] does not use `finner`. The ladder proof also treats
  `M_{a+1}(U) < 1` separately, because the Lean statement bounds `t(H,U)` instead of starting from
  `t(H,U) = 1`.
- **[Theorems 6.10][thm:identification] and [6.12][thm:edge-joining].** The graphs of
  [Definition 6.9][def:identification] and [Definition 6.11][def:edge-joining] are built concretely,
  not as quotients: the identified graph has one vertex per unattached block vertex and one per edge
  of `Γ`. The Fubini step conditions on all attachment vertices of the disjoint union at once, which
  is `d`-regular with an independent attachment set, so [Lemma 6.3][lem:rooted-regular] applies to it
  in one step. For edge joining, a single application of `finner`, with exponent `d+1` on the added
  edges and `(d+1)/d` on the degree factors, replaces the paper's Hölder step and the quantity `Q`.
- **[Proposition 7.5][prop:star-strict] for `K_{1,4}`.** The paper's lower bound for `𝒱₄''` jumps at
  `s = 1/2`, so it is not the second derivative of a comparison function. The Lean proof uses the
  continuous bound `64s³/(81(1-s)) · min(1, max(0, 6s-2))`, at the cost of two polynomial inequalities
  proved by explicit expansions. The paper's step `𝔠(s,α) ≥ 𝔠(s,s)` is used only for `s ≥ 1/2`,
  where it holds; it fails for small `s` (below about `0.16`), which is why the new bound vanishes for
  `s ≤ 1/3`.
- **Part (d) of [Theorem 7.1][thm:stars].** The function `K_k(h)` of [Eq. (53)][eq:Kk-taylor]
  simplifies after cancellation, and its sign is proved for all `k ≥ 15` at once in the variables
  `s = kh`, `ι = 1/k`, by replacing the exponentials and the logarithm with explicit Taylor bounds;
  this avoids a separate argument for `k = 15`. The degree of the large block is taken as a cubic in
  `ε` rather than an exact `k`-th root, and `η` is explicit but far from optimal.
- **[Theorem 6.1][thm:families].** Stated as its five constituent theorems rather than as one
  conjunction, since the five constructions have different data.

## Scope

Every numbered theorem, proposition, lemma and corollary of Sections 2–7 and Appendices A–D is
formalized — [Lemma 2.7][lem:finner] as the axiom `finner` — with two kinds of exceptions:

- [Theorem 1.1][thm:lz-informal] is the Lubetzky–Zhao theorem, quoted from the literature; its
  agreement with the phase boundary for regular graphs is [Proposition 4.10][prop:lz-agreement].
  Theorems 1.2–1.5 are restatements of results of later sections, listed in the
  [README](README.md).
- Remarks and examples are not formalized: [Remark 2.5][rmk:lz-sufficient],
  [Remark 3.3][rmk:krrs-limit], [Example 6.14][expl:multipartite] (complete tripartite graphs, an
  instance of [Theorem 6.13][thm:joins]), and [Remark 7.9][rmk:large-star-mechanism].

<!-- Paper citations link to the corresponding source labels. -->
[app:stars-reduction]: paper/sections/appendix_stars.tex#L8
[cor:local-optimality]: paper/sections/local_boundary.tex#L255
[cor:uniqueness-implies-equality]: paper/sections/local_boundary.tex#L335
[def:degree-moment]: paper/sections/degree_moment.tex#L12
[def:edge-joining]: paper/sections/products_and_joins.tex#L362
[def:identification]: paper/sections/products_and_joins.tex#L305
[def:phase-boundary]: paper/sections/preliminaries.tex#L129
[eq:DH-definition]: paper/sections/local_boundary.tex#L14
[eq:Kk-taylor]: paper/sections/stars.tex#L288
[eq:degree-condition]: paper/sections/degree_moment.tex#L204
[eq:degree-polynomial]: paper/sections/degree_moment.tex#L51
[eq:gap-function]: paper/sections/degree_moment.tex#L100
[eq:kloc-definition]: paper/sections/local_boundary.tex#L30
[eq:kstar-definition]: paper/sections/local_boundary.tex#L18
[eq:ladder-base-holder]: paper/sections/products_and_joins.tex#L149
[eq:ladder-transfer]: paper/sections/products_and_joins.tex#L175
[eq:path-strict-target]: paper/sections/paths.tex#L100
[eq:small-block-graphon]: paper/sections/local_boundary.tex#L59
[eq:star-lambda]: paper/sections/stars.tex#L49
[eq:star-partner]: paper/sections/stars.tex#L45
[expl:multipartite]: paper/sections/products_and_joins.tex#L461
[lem:K13-B-bound]: paper/sections/appendix_stars.tex#L127
[lem:K13-C-curvature]: paper/sections/appendix_stars.tex#L144
[lem:K14-B-bound]: paper/sections/appendix_stars.tex#L236
[lem:K14-high]: paper/sections/appendix_stars.tex#L387
[lem:at-most-two-zeros]: paper/sections/degree_moment.tex#L148
[lem:change-of-reference]: paper/sections/preliminaries.tex#L103
[lem:degree-moment-density]: paper/sections/degree_moment.tex#L59
[lem:degree-polynomial-identity]: paper/sections/degree_moment.tex#L74
[lem:edge-joining-scalar]: paper/sections/appendix_families.tex#L269
[lem:entropy-quadratic]: paper/sections/paths.tex#L42
[lem:eta-convex]: paper/sections/paths.tex#L118
[lem:finite-path]: paper/sections/appendix_paths.tex#L6
[lem:finner]: paper/sections/preliminaries.tex#L279
[lem:first-order-expansion]: paper/sections/local_boundary.tex#L158
[lem:grid-corner]: paper/sections/products_and_joins.tex#L231
[lem:grid-scalar]: paper/sections/appendix_families.tex#L74
[lem:grid-transfer]: paper/sections/products_and_joins.tex#L250
[lem:identification-scalar]: paper/sections/appendix_families.tex#L244
[lem:join-scalar]: paper/sections/appendix_families.tex#L310
[lem:kappa-positive]: paper/sections/preliminaries.tex#L204
[lem:ladder-base]: paper/sections/products_and_joins.tex#L133
[lem:ladder-base-scalar]: paper/sections/appendix_families.tex#L10
[lem:ladder-transfer-scalar]: paper/sections/appendix_families.tex#L47
[lem:large-star-eps]: paper/sections/appendix_large_stars.tex#L20
[lem:large-star-expansion]: paper/sections/stars.tex#L278
[lem:limits-of-minimizers]: paper/sections/preliminaries.tex#L249
[lem:marginal]: paper/sections/products_and_joins.tex#L52
[lem:moment-log-convexity]: paper/sections/preliminaries.tex#L302
[lem:mutual-information-identity]: paper/sections/preliminaries.tex#L323
[lem:mutual-information-variance]: paper/sections/stars.tex#L195
[lem:path-L2]: paper/sections/paths.tex#L203
[lem:rooted-regular]: paper/sections/products_and_joins.tex#L83
[lem:scaling]: paper/sections/degree_moment.tex#L37
[lem:small-block-expansion]: paper/sections/local_boundary.tex#L70
[lem:spectral-path]: paper/sections/paths.tex#L175
[lem:star-active]: paper/sections/stars.tex#L172
[lem:star-polynomial-bound]: paper/sections/stars.tex#L56
[lem:two-point]: paper/sections/appendix_paths.tex#L23
[prop:P3-strict]: paper/sections/paths.tex#L135
[prop:long-path-strict]: paper/sections/paths.tex#L221
[prop:lz-agreement]: paper/sections/degree_moment.tex#L247
[prop:one-sided-zeros]: paper/sections/degree_moment.tex#L126
[prop:path-degree-moment]: paper/sections/paths.tex#L185
[prop:path-local-boundary]: paper/sections/paths.tex#L75
[prop:phase-characterization]: paper/sections/preliminaries.tex#L151
[prop:regular-degree-moment]: paper/sections/degree_moment.tex#L223
[prop:star-local]: paper/sections/stars.tex#L107
[prop:star-strict]: paper/sections/stars.tex#L157
[prop:stars-fail-degree-moment]: paper/sections/stars.tex#L133
[rmk:krrs-limit]: paper/sections/local_boundary.tex#L128
[rmk:large-star-mechanism]: paper/sections/stars.tex#L314
[rmk:lz-sufficient]: paper/sections/preliminaries.tex#L231
[thm:coexistence]: paper/sections/local_boundary.tex#L284
[thm:degree-moment-equality]: paper/sections/degree_moment.tex#L91
[thm:degree-moment-uniqueness]: paper/sections/degree_moment.tex#L202
[thm:edge-joining]: paper/sections/products_and_joins.tex#L381
[thm:families]: paper/sections/products_and_joins.tex#L11
[thm:grids]: paper/sections/products_and_joins.tex#L211
[thm:identification]: paper/sections/products_and_joins.tex#L330
[thm:joins]: paper/sections/products_and_joins.tex#L431
[thm:ladders]: paper/sections/products_and_joins.tex#L126
[thm:local-boundary]: paper/sections/local_boundary.tex#L41
[thm:lz-informal]: paper/sections/intro.tex#L49
[thm:paths]: paper/sections/paths.tex#L12
[thm:stars]: paper/sections/stars.tex#L15
