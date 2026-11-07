# Formalization guide

This guide connects the definitions, proofs and numbered results of the
[paper](paper/paper.tex) to their Lean declarations. It covers Sections 2–8 and
Appendices A–D; what is left out is listed under *Scope*.

## Definitions and notation

The paper fixes a finite simple graph `H` with `N = |V(H)|` vertices, `m` edges
and maximum degree at least two, and studies the variational problem
`Φ_H(p,r) = inf { I_p(W) : t(H,W) ≥ r^m }` for `0 < p < r < 1`, and in
particular the value of `p` at which the constant graphon `W ≡ r` stops being a
minimizer.

| Paper notation or concept | Lean representation |
|---|---|
| A graphon on `[0,1]²` | `Graphon` is a symmetric measurable kernel on `ℝ²` with values in `[0,1]`; integration uses `unitμ` on `[0,1]` and `gμ` on its square. `UnitGraphon` uses the paper's domain directly, and the conversions in [UnitGraphon.lean](UpperTailPhaseBoundaries/Preliminaries/Graphons/UnitGraphon.lean) preserve all densities. |
| A kernel `U : [0,1]² → [0,∞)` | [`Kernel`](UpperTailPhaseBoundaries/Preliminaries/Kernel.lean#L27) is a bounded symmetric measurable function on `ℝ²`; nonnegativity is a hypothesis where it is needed. [`Kernel.ofGraphon`](UpperTailPhaseBoundaries/Preliminaries/Kernel.lean#L43) embeds graphons, and `Kernel.tDensity` extends `Graphon.tDensity`. |
| `e(W)`, `t(H,W)`, `J_p`, `I_p` | `Graphon.edgeDensity`, `Graphon.tDensity`, `Jp`, `Graphon.Ip`. |
| `M_j(U)`, `d_{U,j}`, `d_W` | [`Kernel.moment`](UpperTailPhaseBoundaries/Preliminaries/Kernel.lean#L87) (a real exponent, with `M_0 = 1`), [`Kernel.degreeMoment`](UpperTailPhaseBoundaries/Preliminaries/Kernel.lean#L90), [`Graphon.degree`](UpperTailPhaseBoundaries/Preliminaries/Kernel.lean#L95). |
| `ℓ(p) = log(p/(1-p))`, its inverse | [`logOdds`](UpperTailPhaseBoundaries/Preliminaries/LogOdds.lean#L16) and [`sigmoid`](UpperTailPhaseBoundaries/Preliminaries/LogOdds.lean#L19). |
| `Φ_H(p,r)`, feasibility, minimizers | [`phiVar`](UpperTailPhaseBoundaries/Preliminaries/Graphons/Variational.lean#L40), [`Feasible`](UpperTailPhaseBoundaries/Preliminaries/Graphons/Variational.lean#L36), [`IsMinimizer`](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L30); `constGraphon r` is `W ≡ r` and [`Graphon.IsConst`](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L34) says that a graphon equals `r` almost everywhere. |
| `κ_H(r)` and the phase boundary `p_H(r)` ([Definition 3.2][def:phase-boundary]) | [`kappaH`](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L80), an infimum in `ℝ≥0∞` so that the empty case is `∞`, and [`pH`](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L86), which is `0` when `κ_H(r) = ∞`. |
| `C_d(u,r)`, `D_{H,r}` ([Eq. (11)][eq:DH-definition]) | [`tangentRemainder`](UpperTailPhaseBoundaries/LocalBoundary/Defs.lean#L23) and [`DHr`](UpperTailPhaseBoundaries/LocalBoundary/Defs.lean#L27). |
| `κ*_H(r)`, `p*_H(r)` ([Eq. (12)][eq:kstar-definition]) | [`kappaStar`](UpperTailPhaseBoundaries/LocalBoundary/Defs.lean#L32) and [`pStar`](UpperTailPhaseBoundaries/LocalBoundary/Defs.lean#L36). |
| `κ^loc_H(r)` ([Eq. (13)][eq:kloc-definition]) | [`kappaLoc`](UpperTailPhaseBoundaries/LocalBoundary/Defs.lean#L42), written as a supremum over `η > 0` of infima, which is the limit because the infima are monotone. |
| `W^{(u)}_{ε,s}` ([Eq. (14)][eq:small-block-graphon]) | [`smallBlockGraphon`](UpperTailPhaseBoundaries/LocalBoundary/Defs.lean#L59), the bipodal graphon with first block `[0,ε]`. |
| The degree-moment inequality ([Definition 5.1][def:degree-moment]) | [`DegreeMomentInequality`](UpperTailPhaseBoundaries/DegreeMoment/Defs.lean#L22). |
| `d_♯(H) = min {d_v : d_v ≥ 2}`, and [Eq. (28)][eq:degree-condition] `Δ(H) ≥ 2`, `Δ(H) ≤ 2d_♯(H)` | [`dSharp`](UpperTailPhaseBoundaries/DegreeMoment/Defs.lean#L28) (with value `0` when no degree is at least two, a case never used) and [`DegreeCondition`](UpperTailPhaseBoundaries/DegreeMoment/Defs.lean#L33). Vertices of degree one are allowed. |
| `π_{H,r}` ([Eq. (24)][eq:degree-polynomial]), `Z` ([Eq. (26)][eq:gap-function]) | [`degreePolynomial`](UpperTailPhaseBoundaries/DegreeMoment/Defs.lean#L72) and [`boundaryZeroFunction`](UpperTailPhaseBoundaries/DegreeMoment/Defs.lean#L76). |
| `I(Z₁;Z₂|ξ)` ([Lemma 4.5][lem:mutual-information-identity]) | [`condMutualInfo`](UpperTailPhaseBoundaries/Preliminaries/AnalyticInequalities.lean#L51), written out as an explicit integral with the convention `0 log(·) = 0`. |
| [Eq. (33)][eq:path-strict-target], the strict bound on the target | [`StrictTarget`](UpperTailPhaseBoundaries/Paths/Main.lean#L26). |
| `r_k = (k-1)/k`, `q_{k,r}` ([Eq. (37)][eq:star-partner]), `λ_{k,r}` ([Eq. (38)][eq:star-lambda]) | [`rk`](UpperTailPhaseBoundaries/Stars/Main.lean#L39), [`starPartner`](UpperTailPhaseBoundaries/Stars/Main.lean#L43), [`starLambda`](UpperTailPhaseBoundaries/Stars/Main.lean#L49); `K_{1,k}` is [`starGraph`](UpperTailPhaseBoundaries/Stars/Main.lean#L36). |
| The join `G₁ + G₂` | [`graphJoin`](UpperTailPhaseBoundaries/Families/Main.lean#L46), the disjoint union joined by a complete bipartite graph. Cartesian products use Mathlib's `SimpleGraph.boxProd` (`□`) and `SimpleGraph.pathGraph`. |

"`W ≡ r` is the unique minimizer" is formalized as: every minimizer equals `r`
almost everywhere. Since graphons that agree almost everywhere are at cut
distance zero, this is uniqueness up to relabeling.

## Proof overview

Three quantities are compared: the phase boundary `κ_H(r)`, its local version
`κ^loc_H(r)`, obtained by restricting to graphons with edge density close to `r`,
and the explicit one-variable quantity `κ*_H(r)`, which depends on `H` only
through its degree sequence. Always `κ_H ≤ κ^loc` and `κ_H ≤ κ*_H`.

The first half of the paper proves `κ^loc_H = κ*_H`
([local_boundary](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L506)). The upper
bound comes from the explicit bipodal family `W^{(u)}_{ε,s}`, whose cost and
`H`-density are expanded to first order in the block size `ε`
([small_block_expansion](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L49)). The
lower bound is the harder direction: for a feasible graphon `W` with `e(W)`
close to `r`, the degree function `d_W` is close to `r` in `L²`, and the first
variation of `t(H,·)` at the constant graphon, together with the mutual
information identity, gives `I_r(W) ≥ (κ*_H(r) - o(1))(r - e(W))`
([first_order_expansion](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L342)).
Whenever the two boundaries differ, compactness turns the gap into a second
minimizer at `p = p_H(r)` with edge density bounded away from `r`
([coexistence](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L715)).

The second half looks for conditions under which the global and local boundaries
agree. The degree-moment inequality is such a condition: if it holds, then a
feasible graphon with `e(W) < r` costs at least `κ*_H(r)(r - e(W))`, because the
inequality is exactly what is needed to bound the degree polynomial `π_{H,r}`
along the segment from `r` to the degrees of `W`
([degree_moment_equality](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L105)).
Under the degree condition `Δ(H) ≤ 2d_♯(H)`, which constrains only the degrees
that are at least two, the gap function `Z` has at most two zeros in `[0,1]`,
which upgrades the bound to a strict one and gives uniqueness
([at_most_two_zeros](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L236),
[degree_moment_uniqueness](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L246)).

Sections 6–8 verify or refute the hypothesis for concrete graphs: paths, stars
and further families.
Regular graphs satisfy it by the generalized Hölder inequality
([regular_degree_moment](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L313)) and
recover the Lubetzky–Zhao boundary
([lz_agreement](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L354)). Paths with at
least four vertices satisfy it through a spectral inequality for the transfer
operator ([path_degree_moment](UpperTailPhaseBoundaries/Paths/Main.lean#L417)), and
they satisfy the degree condition since their leaves are allowed; `P₃`
does not satisfy the inequality, and needs a separate convexity argument
([P3_strict](UpperTailPhaseBoundaries/Paths/Main.lean#L192)). Stars never satisfy it,
yet small stars still have `κ_H = κ*_H`, and large stars do not.

## Paper-to-Lean correspondence

Paper citations use the compiled numbers and link to the corresponding LaTeX
source. Lean links point to declaration lines. Names are relative to
`UpperTailPhaseBoundaries`.

### Graphons, kernels, and moments (Section 2)

| Paper result | Lean declaration |
|---|---|
| [Lemma 2.1][lem:finner] — Finner's generalized Hölder inequality | Assumed: the axiom [finner](UpperTailPhaseBoundaries/Preliminaries/Support/Finner.lean#L24); the consequence used in the paper is [finner_max_degree_bound](UpperTailPhaseBoundaries/Preliminaries/AnalyticInequalities.lean#L27) |
| [Lemma 2.2][lem:moment-log-convexity] — Log-convexity of moments | [moment_log_convexity](UpperTailPhaseBoundaries/Preliminaries/AnalyticInequalities.lean#L34) and [moment_rpow_mono](UpperTailPhaseBoundaries/Preliminaries/AnalyticInequalities.lean#L40) |

### Cost ratios and the two phases (Section 3)

| Paper result | Lean declaration |
|---|---|
| [Lemma 3.1][lem:change-of-reference] — Change of reference density | [pointwise_change_of_reference](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L37) and [change_of_reference](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L49) |
| [Definition 3.2][def:phase-boundary] — The phase boundary | [kappaH](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L80), [pH](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L86) |
| [Proposition 3.3][prop:phase-characterization] — Characterization of `p_H(r)` | [phase_characterization](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L202), with the two directions isolated as [pH_lt_iff](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L90) and [lt_pH_iff](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L110) |
| [Lemma 3.4][lem:kappa-positive] — `κ_H(r) > 0` | [kappa_positive](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L326) |
| [Lemma 3.6][lem:limits-of-minimizers] — Limits of minimizers | [limits_of_minimizers](UpperTailPhaseBoundaries/Preliminaries/PhaseBoundary.lean#L449) |

### The local boundary (Section 4)

| Paper result | Lean declaration |
|---|---|
| [Theorem 4.1][thm:local-boundary] — `κ^loc_H(r) = κ*_H(r)` | [local_boundary](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L506) |
| [Lemma 4.2][lem:small-block-expansion] — Small-block expansion | [small_block_expansion](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L49); the family itself is [small_block_family](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L448) and its bipodality [isBipodal_smallBlockGraphon](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L441) |
| [Lemma 4.4][lem:first-order-expansion] — First-order expansion | [first_order_expansion](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L342) |
| [Lemma 4.5][lem:mutual-information-identity] — Mutual information identity | [mutual_information_identity](UpperTailPhaseBoundaries/Preliminaries/AnalyticInequalities.lean#L60), with the degree bound [degree_function_bound](UpperTailPhaseBoundaries/Preliminaries/AnalyticInequalities.lean#L89) |
| [Corollary 4.6][cor:local-optimality] — Local optimality of `W ≡ r` | [local_optimality](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L644), with the auxiliary [exists_eta_of_lt_kappaLoc](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L494) and [kappaLoc_inf_le](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L483) |
| [Theorem 4.7][thm:coexistence] — Coexistence when the boundaries differ | [coexistence](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L715) |
| [Corollary 4.8][cor:uniqueness-implies-equality] — Uniqueness implies equality | [uniqueness_implies_equality](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L865) |
| `κ*_H(r) > 0` (used throughout Section 4) | [kappaStar_pos](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L23) |

### The degree-moment inequality (Section 5)

| Paper result | Lean declaration |
|---|---|
| [Definition 5.1][def:degree-moment] | [DegreeMomentInequality](UpperTailPhaseBoundaries/DegreeMoment/Defs.lean#L22) |
| [Lemma 5.2][lem:scaling] — Scaling | [scaling](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L23) |
| [Lemma 5.3][lem:degree-moment-density] — Densities of the degree functions | [degree_moment_density](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L51) |
| [Lemma 5.4][lem:degree-polynomial-identity] — `π_{H,r}` and `D_{H,r}` | [degree_polynomial_identity](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L85) |
| [Theorem 5.5][thm:degree-moment-equality] — `p_H = p*_H` | [degree_moment_equality](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L105) |
| [Proposition 5.6][prop:one-sided-zeros] — One-sided zeros of `Z` | [one_sided_zeros](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L135) |
| [Lemma 5.7][lem:at-most-two-zeros] — At most two zeros | [at_most_two_zeros](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L236) |
| [Theorem 5.8][thm:degree-moment-uniqueness] — Uniqueness on the boundary | [degree_moment_uniqueness](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L246) |
| [Proposition 5.10][prop:regular-degree-moment] — Regular graphs | [regular_degree_moment](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L313) |
| [Proposition 5.11][prop:lz-agreement] — The Lubetzky–Zhao boundary | [lz_agreement](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L354) |

### Paths (Section 6) and Appendix A

| Paper result | Lean declaration |
|---|---|
| [Theorem 6.1][thm:paths] — The phase boundary of `P_k` | [paths](UpperTailPhaseBoundaries/Paths/Main.lean#L482) |
| [Lemma 6.2][lem:entropy-quadratic] — A quadratic lower bound for `J_r` | [entropy_quadratic](UpperTailPhaseBoundaries/Paths/Main.lean#L34) |
| [Proposition 6.3][prop:path-local-boundary] — `κ*_{P_k}` in closed form | [path_local_boundary](UpperTailPhaseBoundaries/Paths/Main.lean#L76) |
| [Lemma 6.4][lem:eta-convex] — Convexity of `ψ` | [Paths.convexOn_psi](UpperTailPhaseBoundaries/Paths/Support/EtaConvex.lean#L301), [Paths.antitoneOn_psi](UpperTailPhaseBoundaries/Paths/Support/EtaConvex.lean#L317) and the second-derivative bound [Paths.one_div_le_two_mul_psiSecond](UpperTailPhaseBoundaries/Paths/Support/EtaConvex.lean#L268) |
| [Proposition 6.5][prop:P3-strict] — `P₃` | [P3_strict](UpperTailPhaseBoundaries/Paths/Main.lean#L192) |
| [Lemma 6.6][lem:spectral-path] — Spectral inequality | [spectral_path](UpperTailPhaseBoundaries/Paths/Main.lean#L298), stated with the iterated integral [kernelPower](UpperTailPhaseBoundaries/Paths/Main.lean#L291) |
| Paths satisfy [Eq. (28)][eq:degree-condition] ([Section 6][sec:paths]) | [degreeCondition_pathGraph](UpperTailPhaseBoundaries/Paths/Main.lean#L452); the identity `Z_{P_k,r}(u) = J_r(u) - c_r(u-r)²` used for uniqueness is [boundaryZeroFunction_pathGraph](UpperTailPhaseBoundaries/Paths/Main.lean#L468) |
| [Proposition 6.7][prop:path-degree-moment] — `P_k` satisfies the inequality | [path_degree_moment](UpperTailPhaseBoundaries/Paths/Main.lean#L417) |
| [Lemma A.1][lem:finite-path] — The finite-dimensional inequality | [finite_path](UpperTailPhaseBoundaries/Paths/Main.lean#L578) |
| [Lemma A.2][lem:two-point] — The two-point inequality | [two_point](UpperTailPhaseBoundaries/Paths/Main.lean#L585) |

### Stars (Section 7) and Appendices B, C

| Paper result | Lean declaration |
|---|---|
| [Theorem 7.1][thm:stars] — Stars | [stars](UpperTailPhaseBoundaries/Stars/Theorem.lean#L27) |
| [Eq. (37)][eq:star-partner], [Eq. (38)][eq:star-lambda] | [starPartner](UpperTailPhaseBoundaries/Stars/Main.lean#L43), [starLambda](UpperTailPhaseBoundaries/Stars/Main.lean#L49), with [starPartner_spec](UpperTailPhaseBoundaries/Stars/Main.lean#L64) and [starLambda_ne](UpperTailPhaseBoundaries/Stars/Main.lean#L89) |
| [Lemma 7.2][lem:star-polynomial-bound] — `J_r ≥ λ_{k,r} C_k` | [star_polynomial_bound](UpperTailPhaseBoundaries/Stars/Main.lean#L110) |
| [Proposition 7.3][prop:star-local] — `κ*_{K_{1,k}}` in closed form | [star_local](UpperTailPhaseBoundaries/Stars/Main.lean#L136) |
| [Proposition 7.4][prop:stars-fail-degree-moment] — Stars fail the inequality | [stars_fail_degree_moment](UpperTailPhaseBoundaries/Stars/Main.lean#L331) |
| [Proposition 7.5][prop:star-strict] — Strictness for `k ∈ {3,4}` | [star_strict](UpperTailPhaseBoundaries/Stars/Main.lean#L591); the case `k = 2` is [Stars.star_two_strict](UpperTailPhaseBoundaries/Stars/Main.lean#L321) |
| [Lemma 7.6][lem:star-active] — Reduction to an active constraint | [star_active](UpperTailPhaseBoundaries/Stars/Main.lean#L436) |
| [Lemma 7.7][lem:mutual-information-variance] — Mutual information and variance | [mutual_information_variance](UpperTailPhaseBoundaries/Stars/Main.lean#L505) |
| [Lemma 7.8][lem:large-star-expansion], [Lemma C.1][lem:large-star-eps] — Expansion for large `k` | [Stars.largeStar_expansion](UpperTailPhaseBoundaries/Stars/Support/LargeStarExpansion.lean#L118) and the sign of `K_k(h)`, [Stars.largeStar_core](UpperTailPhaseBoundaries/Stars/Support/LargeStarCore.lean#L123); part (d) of [Theorem 7.1][thm:stars] is [Stars.stars_large](UpperTailPhaseBoundaries/Stars/Support/LargeStar.lean#L284) |
| [Section B.1][app:stars-reduction] — Reduction to one variable | [Stars.Ip_lower_bound](UpperTailPhaseBoundaries/Stars/Support/StrictReduction.lean#L227) and [Stars.active_of_key](UpperTailPhaseBoundaries/Stars/Support/StrictReduction.lean#L266) |
| [Lemmas B.2][lem:K13-B-bound], [B.3][lem:K13-C-curvature] — `K_{1,3}` | Assembled in [Stars.key_three](UpperTailPhaseBoundaries/Stars/Support/Strict3.lean#L282) |
| [Lemmas B.4][lem:K14-B-bound]–[B.8][lem:K14-high] — `K_{1,4}` | [Stars.k14_low](UpperTailPhaseBoundaries/Stars/Support/Strict4.lean#L107), [Stars.k14_high](UpperTailPhaseBoundaries/Stars/Support/Strict4.lean#L316), assembled in [Stars.key_four](UpperTailPhaseBoundaries/Stars/Support/Strict4.lean#L593) |

### Products, identifications, and joins (Section 8) and Appendix D

[Theorem 8.1][thm:families] is the conjunction of five theorems, one per family, and each is a
separate Lean declaration. Its closing sentence — that every such graph has `p_H = p*_H` with
`W ≡ r` the unique minimizer on the boundary — is
[degree_moment_equality](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L105) and
[degree_moment_uniqueness](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L246) applied to their
conclusions.

Each family theorem follows the pattern of the paper: the degree bookkeeping gives
`eq:degree-condition` and rewrites the average of degree moments, [Lemma 5.2][lem:scaling] reduces
the degree-moment inequality to a bound `t(H,U) ≤ 1` for kernels whose averaged moments are at most
one, and that bound is a separate lemma.

| Paper result | Lean declaration |
|---|---|
| [Theorem 8.1][thm:families] (a)–(e) | [ladders](UpperTailPhaseBoundaries/Families/Main.lean#L390), [grids](UpperTailPhaseBoundaries/Families/Main.lean#L424), [identification](UpperTailPhaseBoundaries/Families/Identification.lean#L538), [edgeJoining](UpperTailPhaseBoundaries/Families/EdgeJoining.lean#L356), [joins](UpperTailPhaseBoundaries/Families/Main.lean#L458) |
| [Lemma 8.2][lem:marginal] — Convexity inequality for degree functions | [Families.integral_degreeMoment_one_rpow_le](UpperTailPhaseBoundaries/Families/Support/Marginal.lean#L411); for a power of the kernel, [Families.integral_degreeMoment_rpow_le](UpperTailPhaseBoundaries/Families/Support/Marginal.lean#L589) |
| [Lemma 8.3][lem:rooted-regular] — Rooted bound for regular graphs | [Families.rootedDensity_le](UpperTailPhaseBoundaries/Families/Support/Marginal.lean#L641), with [Families.rootedDensity](UpperTailPhaseBoundaries/Families/Support/Marginal.lean#L609) |
| [Theorem 8.4][thm:ladders] — `P_n □ F` | [ladders](UpperTailPhaseBoundaries/Families/Main.lean#L390); the kernel bound [Families.ladder_tDensity_le_one](UpperTailPhaseBoundaries/Families/Main.lean#L213) is [Families.ladder_tDensity_le_one_aux](UpperTailPhaseBoundaries/Families/Support/Ladders.lean#L1856) |
| [Lemma 8.5][lem:ladder-base], [Eq. (45)][eq:ladder-base-holder], [Eq. (46)][eq:ladder-transfer] | [Families.ladder_base_holder](UpperTailPhaseBoundaries/Families/Support/Ladders.lean#L1162) and [Families.ladderPow_le_hs](UpperTailPhaseBoundaries/Families/Support/Ladders.lean#L419) |
| [Theorem 8.6][thm:grids] — `P_n □ P_k` | [grids](UpperTailPhaseBoundaries/Families/Main.lean#L424); the kernel bound [Families.grid_tDensity_le_one](UpperTailPhaseBoundaries/Families/Main.lean#L225) is [Families.grid_tDensity_le_one_aux](UpperTailPhaseBoundaries/Families/Support/Grids.lean#L37) |
| [Lemma 8.7][lem:grid-corner] — Corner bound | [Families.grid_corner_le](UpperTailPhaseBoundaries/Families/Support/GridTransfer.lean#L482) |
| [Lemma 8.8][lem:grid-transfer] — Transfer bound | [Families.grid_hs_sq_le](UpperTailPhaseBoundaries/Families/Support/GridTransfer.lean#L403) |
| [Definition 8.9][def:identification] — Identifying vertices | [Families.identGraph](UpperTailPhaseBoundaries/Families/Identification.lean#L154) |
| [Theorem 8.10][thm:identification] — Identification | [identification](UpperTailPhaseBoundaries/Families/Identification.lean#L538); the kernel bound is [Families.identification_tDensity_le](UpperTailPhaseBoundaries/Families/Identification.lean#L385) |
| [Definition 8.11][def:edge-joining] — Joining by edges | [Families.edgeJoinGraph](UpperTailPhaseBoundaries/Families/EdgeJoining.lean#L60) |
| [Theorem 8.12][thm:edge-joining] — Edge joining | [edgeJoining](UpperTailPhaseBoundaries/Families/EdgeJoining.lean#L356); the kernel bound is [Families.edgeJoining_tDensity_le](UpperTailPhaseBoundaries/Families/EdgeJoining.lean#L216) |
| [Theorem 8.13][thm:joins] — Joins of regular graphs | [joins](UpperTailPhaseBoundaries/Families/Main.lean#L458); the kernel bound is [Families.join_tDensity_le_one](UpperTailPhaseBoundaries/Families/Main.lean#L242), from [Families.tDensity_join_le](UpperTailPhaseBoundaries/Families/Support/JoinFinner.lean#L533) |
| [Lemma D.1][lem:ladder-base-scalar], [Lemma D.2][lem:ladder-transfer-scalar] | [Families.ladder_base_scalar](UpperTailPhaseBoundaries/Families/Support/Ladders.lean#L1472), [Families.ladder_transfer_scalar](UpperTailPhaseBoundaries/Families/Support/Ladders.lean#L1691) |
| [Lemma D.3][lem:grid-scalar] | [Families.grid_scalar](UpperTailPhaseBoundaries/Families/Support/GridScalar.lean#L1044) |
| [Lemma D.4][lem:identification-scalar], [Lemma D.5][lem:edge-joining-scalar] | [Families.identification_scalar](UpperTailPhaseBoundaries/Families/Support/IdentifyScalar.lean#L81), [Families.edgeJoining_scalar](UpperTailPhaseBoundaries/Families/Support/IdentifyScalar.lean#L350) |
| [Lemma D.6][lem:join-scalar] | [Families.join_scalar_le_one](UpperTailPhaseBoundaries/Families/Support/JoinScalar.lean#L253) |

In the Lean statements of [Theorem 8.10][thm:identification] and
[Theorem 8.12][thm:edge-joining], the data of [Definition 8.9][def:identification] are an edge list
`ep : Fin b → Fin 2 → Fin s` of `Γ` and the attachment vertices `att`; the hypotheses are that the
blocks are `d`-regular, that `Γ` has no loops, that the `2b` attachment vertices are distinct and
independent in the disjoint union, and that `L = ∑ᵢ nᵢ - 2b`. Connectedness of `Γ` and of the blocks
is not needed.

## Axioms and dependencies

Besides Lean's foundational axioms `propext`, `Classical.choice` and `Quot.sound`, the development
assumes five external results.

| Axiom | Exact assumed content |
|---|---|
| [finner](UpperTailPhaseBoundaries/Preliminaries/Support/Finner.lean#L24) | Finner's generalized Hölder inequality for finitely many copies of `([0,1], unitμ)`: if each `f_α ≥ 0` is bounded, measurable, depends only on the coordinates in `S α`, `p_α ≥ 1`, and `∑_{α : i ∈ S α} 1/p_α ≤ 1` for every coordinate `i`, then `∫ ∏_α f_α ≤ ∏_α ‖f_α‖_{p_α}`. |
| [cut_seqCompact](UpperTailPhaseBoundaries/Preliminaries/Graphons/CutContinuity.lean#L92) | Every graphon sequence has a subsequence converging in cut distance to a graphon. |
| [edgeDensity_cutContinuous](UpperTailPhaseBoundaries/Preliminaries/Graphons/CutContinuity.lean#L97) | If a graphon sequence converges in cut distance, its edge densities converge. |
| [tDensity_cutContinuous](UpperTailPhaseBoundaries/Preliminaries/Graphons/CutContinuity.lean#L102) | Under the same convergence, `t(H,W_n) → t(H,W)` for every finite simple graph `H`. |
| [Ip_cut_lowerSemicontinuous](UpperTailPhaseBoundaries/Preliminaries/Graphons/CutContinuity.lean#L111) | For `0 < p < 1`, the sublevel sets of `I_p` are closed under cut convergence. |

`finner` is [Lemma 2.1][lem:finner], which the paper also quotes from the literature. The four cut
axioms are the standard compactness and continuity facts of dense graph-limit theory; they enter
only through the existence of a minimizer, exactly where the paper uses compactness. The table
records what each main result uses; a dash means that the proof needs none of them.

| Paper result | `finner` | Cut axioms |
|---|:---:|:---:|
| [Proposition 3.3][prop:phase-characterization] — Characterization of `p_H` | — | — |
| [Theorem 4.1][thm:local-boundary] — `κ^loc = κ*` | ✓ | — |
| [Corollary 4.6][cor:local-optimality] — Local optimality | ✓ | — |
| [Theorem 4.7][thm:coexistence] — Coexistence | ✓ | ✓ |
| [Theorem 5.5][thm:degree-moment-equality] — `p_H = p*_H` | ✓ | — |
| [Theorem 5.8][thm:degree-moment-uniqueness] — Uniqueness | ✓ | ✓ |
| [Proposition 5.10][prop:regular-degree-moment] — Regular graphs | ✓ | ✓ |
| [Theorem 6.1][thm:paths] — Paths | ✓ | — |
| [Proposition 6.7][prop:path-degree-moment] — Paths satisfy the inequality | — | — |
| [Theorems 8.4][thm:ladders], [8.10][thm:identification], [8.12][thm:edge-joining], [8.13][thm:joins] | ✓ | — |
| [Theorem 8.6][thm:grids] — Grids | — | — |
| [Proposition 7.5][prop:star-strict] — Strictness for small stars | — | — |
| [Theorem 7.1][thm:stars] — Stars | ✓ | ✓ |

The degree-moment inequality for a regular graph uses only `finner`
([regular_degreeMomentInequality](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L286)); the cut axioms in
[Proposition 5.10][prop:regular-degree-moment] come from its statement about minimizers. The
development contains no `sorry` and no other axiom.

## Differences in proof methods

Several Lean proofs take a different route from the paper. The statements are unchanged.

- **[Lemma 6.6][lem:spectral-path], the spectral inequality.** The paper diagonalizes the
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
- **[Lemma 8.2][lem:marginal], the convexity inequality.** The paper shows that the tangent-line
  remainder `C_q(a,b) = a^q - b^q - q b^{q-1}(a-b)` is convex on `[0,∞)²` through its Hessian on
  `(0,∞)²` and continuity. The Lean proof (where `C_q` is `Families.bregman q`) obtains the same
  convexity from the Taylor remainder `C_q(a,b) = q(q-1)∫₀¹(1-s)(a-b)²((1-s)b+sa)^{q-2} ds`, whose
  integrand is jointly convex for each `s ∈ (0,1)`, so no second derivatives at the boundary are
  needed. With Lean's convention `(0:ℝ)^(negative) = 0` the integrand is not convex at `s = 0` or
  `s = 1`, so convexity is claimed only for `s` in the open interval. Jensen's inequality in `x`
  and integration in `y` then follow the paper.
- **Uniqueness for paths ([Theorem 6.1][thm:paths], `k ≥ 4`).** The paper deduces it from
  [Theorem 5.8][thm:degree-moment-uniqueness] and notes that
  [Proposition 5.6][prop:one-sided-zeros] also applies directly, because the zero set of
  `Z_{P_k,r}` is `{r, 1-r}`. The Lean proof takes the second route, which uses `finner` but not
  the cut axioms.
- **The transfer bounds for ladders and grids ([Eq. (46)][eq:ladder-transfer],
  [Lemma 8.8][lem:grid-transfer]).** No spectral theory is used:
  `⟨φ, T^{k+2}φ⟩ = ⟨Tφ, T^k Tφ⟩ ≤ ‖T‖_HS^k ‖Tφ‖²` by Cauchy–Schwarz. For grids, the Hilbert–Schmidt
  norm of the transfer operator is itself written as an iterated integral of a second transfer
  operator along the rungs, which is bounded in the same way; two Hölder steps then give the
  paper's bound, so [Theorem 8.6][thm:grids] does not use `finner`. The ladder proof also treats
  `M_{a+1}(U) < 1` separately, because the Lean statement bounds `t(H,U)` instead of starting from
  `t(H,U) = 1`.
- **[Theorems 8.10][thm:identification] and [8.12][thm:edge-joining].** The graphs of
  [Definition 8.9][def:identification] and [Definition 8.11][def:edge-joining] are built concretely,
  not as quotients: the identified graph has one vertex per unattached block vertex and one per edge
  of `Γ`. The Fubini step conditions on all attachment vertices of the disjoint union at once, which
  is `d`-regular with an independent attachment set, so [Lemma 8.3][lem:rooted-regular] applies to it
  in one step. For edge joining, a single application of `finner`, with exponent `d+1` on the added
  edges and `(d+1)/d` on the degree factors, replaces the paper's Hölder step and the quantity `Q`.
- **[Proposition 7.5][prop:star-strict] for `K_{1,4}`.** The paper's lower bound for `𝒱₄''` jumps at
  `s = 1/2`, so it is not the second derivative of a comparison function. The Lean proof uses the
  continuous bound `64s³/(81(1-s)) · min(1, max(0, 6s-2))`, at the cost of two polynomial inequalities
  proved by explicit expansions. The paper's step `𝔠(s,α) ≥ 𝔠(s,s)` is used only for `s ≥ 1/2`,
  where it holds; it fails for small `s` (below about `0.16`), which is why the new bound vanishes for
  `s ≤ 1/3`.
- **Part (d) of [Theorem 7.1][thm:stars].** The function `K_k(h)` of [Eq. (43)][eq:Kk-taylor]
  simplifies after cancellation, and its sign is proved for all `k ≥ 15` at once in the variables
  `s = kh`, `ι = 1/k`, by replacing the exponentials and the logarithm with explicit Taylor bounds;
  this avoids a separate argument for `k = 15`. The degree of the large block is taken as a cubic in
  `ε` rather than an exact `k`-th root, and `η` is explicit but far from optimal.
- **[Theorem 8.1][thm:families].** Stated as its five constituent theorems rather than as one
  conjunction, since the five constructions have different data.

## Scope

Every numbered theorem, proposition, lemma and corollary of Sections 2–8 and Appendices A–D is
formalized — [Lemma 2.1][lem:finner] as the axiom `finner` — with two kinds of exceptions:

- [Theorem 1.1][thm:lz-informal] is the Lubetzky–Zhao theorem, quoted from the literature; its
  agreement with the phase boundary for regular graphs is [Proposition 5.11][prop:lz-agreement].
  Theorems 1.2–1.5 are restatements of results of later sections, listed in the
  [README](README.md).
- Remarks, examples, the figure and the summary table are not formalized:
  [Remark 3.5][rmk:lz-sufficient], [Remark 4.3][rmk:krrs-limit],
  [Remark 5.9][rmk:wider-degree-range] (a wider range of degrees for
  [Theorem 5.8][thm:degree-moment-uniqueness]), [Remark 7.9][rmk:large-star-mechanism],
  [Example 8.14][expl:multipartite] (complete tripartite graphs, an instance of
  [Theorem 8.13][thm:joins]), Figure 1 and [Table 1][tab:boundary-summary].

<!-- Paper citations link to the corresponding source labels. -->
[app:stars-reduction]: paper/sections/appendix_stars.tex#L20
[cor:local-optimality]: paper/sections/local_boundary.tex#L309
[cor:uniqueness-implies-equality]: paper/sections/local_boundary.tex#L389
[def:degree-moment]: paper/sections/degree_moment.tex#L12
[def:edge-joining]: paper/sections/products_and_joins.tex#L377
[def:identification]: paper/sections/products_and_joins.tex#L320
[def:phase-boundary]: paper/sections/cost_ratio.tex#L59
[eq:DH-definition]: paper/sections/local_boundary.tex#L14
[eq:Kk-taylor]: paper/sections/stars.tex#L340
[eq:degree-condition]: paper/sections/degree_moment.tex#L213
[eq:degree-polynomial]: paper/sections/degree_moment.tex#L51
[eq:gap-function]: paper/sections/degree_moment.tex#L100
[eq:kloc-definition]: paper/sections/local_boundary.tex#L30
[eq:kstar-definition]: paper/sections/local_boundary.tex#L18
[eq:ladder-base-holder]: paper/sections/products_and_joins.tex#L164
[eq:ladder-transfer]: paper/sections/products_and_joins.tex#L190
[eq:path-strict-target]: paper/sections/paths.tex#L100
[eq:small-block-graphon]: paper/sections/local_boundary.tex#L59
[eq:star-lambda]: paper/sections/stars.tex#L49
[eq:star-partner]: paper/sections/stars.tex#L45
[expl:multipartite]: paper/sections/products_and_joins.tex#L476
[lem:K13-B-bound]: paper/sections/appendix_stars.tex#L183
[lem:K13-C-curvature]: paper/sections/appendix_stars.tex#L200
[lem:K14-B-bound]: paper/sections/appendix_stars.tex#L292
[lem:K14-high]: paper/sections/appendix_stars.tex#L456
[lem:at-most-two-zeros]: paper/sections/degree_moment.tex#L153
[lem:change-of-reference]: paper/sections/cost_ratio.tex#L33
[lem:degree-moment-density]: paper/sections/degree_moment.tex#L59
[lem:degree-polynomial-identity]: paper/sections/degree_moment.tex#L74
[lem:edge-joining-scalar]: paper/sections/appendix_families.tex#L274
[lem:entropy-quadratic]: paper/sections/paths.tex#L42
[lem:eta-convex]: paper/sections/paths.tex#L120
[lem:finite-path]: paper/sections/appendix_paths.tex#L6
[lem:finner]: paper/sections/graphons.tex#L77
[lem:first-order-expansion]: paper/sections/local_boundary.tex#L158
[lem:grid-corner]: paper/sections/products_and_joins.tex#L246
[lem:grid-scalar]: paper/sections/appendix_families.tex#L74
[lem:grid-transfer]: paper/sections/products_and_joins.tex#L265
[lem:identification-scalar]: paper/sections/appendix_families.tex#L249
[lem:join-scalar]: paper/sections/appendix_families.tex#L315
[lem:kappa-positive]: paper/sections/cost_ratio.tex#L134
[lem:ladder-base]: paper/sections/products_and_joins.tex#L148
[lem:ladder-base-scalar]: paper/sections/appendix_families.tex#L10
[lem:ladder-transfer-scalar]: paper/sections/appendix_families.tex#L47
[lem:large-star-eps]: paper/sections/appendix_large_stars.tex#L20
[lem:large-star-expansion]: paper/sections/stars.tex#L330
[lem:limits-of-minimizers]: paper/sections/cost_ratio.tex#L179
[lem:marginal]: paper/sections/products_and_joins.tex#L52
[lem:moment-log-convexity]: paper/sections/graphons.tex#L100
[lem:mutual-information-identity]: paper/sections/local_boundary.tex#L227
[lem:mutual-information-variance]: paper/sections/stars.tex#L195
[lem:rooted-regular]: paper/sections/products_and_joins.tex#L98
[lem:scaling]: paper/sections/degree_moment.tex#L37
[lem:small-block-expansion]: paper/sections/local_boundary.tex#L70
[lem:spectral-path]: paper/sections/paths.tex#L177
[lem:star-active]: paper/sections/stars.tex#L172
[lem:star-polynomial-bound]: paper/sections/stars.tex#L56
[lem:two-point]: paper/sections/appendix_paths.tex#L23
[prop:P3-strict]: paper/sections/paths.tex#L137
[prop:lz-agreement]: paper/sections/degree_moment.tex#L269
[prop:one-sided-zeros]: paper/sections/degree_moment.tex#L126
[prop:path-degree-moment]: paper/sections/paths.tex#L187
[prop:path-local-boundary]: paper/sections/paths.tex#L75
[prop:phase-characterization]: paper/sections/cost_ratio.tex#L81
[prop:regular-degree-moment]: paper/sections/degree_moment.tex#L245
[prop:star-local]: paper/sections/stars.tex#L107
[prop:star-strict]: paper/sections/stars.tex#L157
[prop:stars-fail-degree-moment]: paper/sections/stars.tex#L133
[rmk:krrs-limit]: paper/sections/local_boundary.tex#L128
[rmk:large-star-mechanism]: paper/sections/stars.tex#L366
[rmk:lz-sufficient]: paper/sections/cost_ratio.tex#L161
[thm:coexistence]: paper/sections/local_boundary.tex#L338
[thm:degree-moment-equality]: paper/sections/degree_moment.tex#L91
[thm:degree-moment-uniqueness]: paper/sections/degree_moment.tex#L211
[thm:edge-joining]: paper/sections/products_and_joins.tex#L396
[thm:families]: paper/sections/products_and_joins.tex#L11
[thm:grids]: paper/sections/products_and_joins.tex#L226
[thm:identification]: paper/sections/products_and_joins.tex#L345
[thm:joins]: paper/sections/products_and_joins.tex#L446
[thm:ladders]: paper/sections/products_and_joins.tex#L141
[thm:local-boundary]: paper/sections/local_boundary.tex#L41
[thm:lz-informal]: paper/sections/intro.tex#L49
[thm:paths]: paper/sections/paths.tex#L12
[thm:stars]: paper/sections/stars.tex#L15
[rmk:wider-degree-range]: paper/sections/degree_moment.tex#L229
[sec:paths]: paper/sections/paths.tex#L1
[tab:boundary-summary]: paper/sections/intro.tex#L312
