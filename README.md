# Lean formalization of *Local and global phase boundaries in the upper-tail variational problem*

This repository formalizes in Lean 4 and Mathlib the graphon results of
Sangho Lim, Seonghyuk Im, Taeyoung Kim, Kyeongsik Nam, and Hongseok Yang,
*Local and global phase boundaries in the upper-tail variational problem*.
Its LaTeX source is also included in this repository, as [paper/paper.tex](paper/paper.tex).

## Main results

Each row identifies the main Lean declarations for a result in the paper. Paper
citations and Lean declarations link directly to their source lines. Declaration
names are relative to the namespace `UpperTailPhaseBoundaries`.

| Paper result | Lean declaration |
|---|---|
| [Theorem 1.2][thm:intro-local] — The local boundary | Local optimality of `W ≡ r` above `p*_H`: [local_optimality](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L644); a second minimizer when the boundaries differ: [coexistence](UpperTailPhaseBoundaries/LocalBoundary/Main.lean#L715) |
| [Theorem 1.3][thm:intro-degree-moment] — The degree-moment inequality | `p_H = p*_H`: [degree_moment_equality](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L105); uniqueness: [degree_moment_uniqueness](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L246); the families: [regular_degree_moment](UpperTailPhaseBoundaries/DegreeMoment/Main.lean#L313), [path_degree_moment](UpperTailPhaseBoundaries/Paths/Main.lean#L417), [ladders](UpperTailPhaseBoundaries/Families/Main.lean#L390), [grids](UpperTailPhaseBoundaries/Families/Main.lean#L424), [identification](UpperTailPhaseBoundaries/Families/Identification.lean#L538), [edgeJoining](UpperTailPhaseBoundaries/Families/EdgeJoining.lean#L356), [joins](UpperTailPhaseBoundaries/Families/Main.lean#L458) |
| [Theorem 1.4][thm:intro-paths] — Paths | [paths](UpperTailPhaseBoundaries/Paths/Main.lean#L482) |
| [Theorem 1.5][thm:intro-stars] — Stars | [stars](UpperTailPhaseBoundaries/Stars/Theorem.lean#L27) |

## Assumptions

The proofs use five axioms, together with Lean's foundational axioms
`propext`, `Classical.choice` and `Quot.sound`.

| Axiom | Assumed result |
|---|---|
| `finner` | Finner's generalized Hölder inequality |
| `cut_seqCompact` | Sequential compactness in cut distance |
| `edgeDensity_cutContinuous` | Continuity of edge density under cut convergence |
| `tDensity_cutContinuous` | Continuity of homomorphism densities under cut convergence |
| `Ip_cut_lowerSemicontinuous` | Lower semicontinuity of relative entropy under cut convergence |

Finner's inequality is quoted from the literature in the paper as well. The four
cut axioms are standard facts of dense graph-limit theory, used only where the
paper uses them: to know that a minimizer exists. The degree-moment inequality
for every family of Section 8 uses at most `finner`; for paths and grids, and
the strict bound for stars with at most four leaves, it uses none of the five.
Some proofs use different arguments from the paper.

## Build

The project pins Lean to `v4.33.1` and Mathlib to commit
`0df444a360eaa60ab8c11dca51a86af692955474` (`v4.33.1`). With `~/.elan/bin`
on `PATH`, run these commands from the repository root:

```sh
lake exe cache get
lake build
```

The first command downloads compiled Mathlib files. Keep `lake-manifest.json`
unchanged to reproduce the pinned dependencies.

After building, inspect a theorem's assumptions with `#print axioms`:

```sh
lake env lean --stdin <<'EOF'
import UpperTailPhaseBoundaries
#print axioms UpperTailPhaseBoundaries.degree_moment_equality
#print axioms UpperTailPhaseBoundaries.paths
EOF
```

The output lists the theorem's project and foundational axioms; `sorryAx` would
indicate an unproved placeholder. There is none: the development contains no
`sorry`.

For definitions, the proof overview, detailed theorem correspondence and exact
assumptions, read [FORMALIZATION.md](FORMALIZATION.md).

<!-- Paper citations link to the corresponding source labels. -->
[thm:intro-local]: paper/sections/intro.tex#L175
[thm:intro-degree-moment]: paper/sections/intro.tex#L223
[thm:intro-paths]: paper/sections/intro.tex#L252
[thm:intro-stars]: paper/sections/intro.tex#L270
