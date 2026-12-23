# padic-hodge

p-adic Hodge theory in Lean 4 / Mathlib, as needed for Mochizuki's relative p-adic
Grothendieck conjecture ([LocAn] Theorem A), which feeds the formalisation of the multiradial
algorithm of IUT III, Theorem 3.11.

Mathlib pin: `v4.32.0` (commit 81a5d25), the same as `iut`. One further dependency:
`lana-agents/padic-log-volume` (pinned at `9a190da`, the same pin as `iut`), for the `p`-adic
logarithm `PadicLogVolume.padicLog`.

## Status

Phase PH0 (skeleton), PH1 (Tate's `H⁰` and `H¹` of `ℂ_p(j)`, including almost étaleness), and the core of PH2 (see `Blueprint.md`):

* `PadicHodge/Galois/Basic.lean`: the Galois group `G_L = PadicAlgCl p ≃ₐ[L] PadicAlgCl p`
  of an intermediate field `L` of `ℚ̄_p/ℚ_p` acts on `ℂ_[p]` by isometric continuous ring
  automorphisms (`PadicHodge.galCp`).
* `PadicHodge/AxSenTate/`: **Ax's lemma** (`PadicHodge.ax`: if all `G_L`-conjugates of
  `α ∈ ℚ̄_p` lie within `c` of `α`, then `α` lies within `p^{p/(p-1)²} c` of `L`), the
  **Ax–Sen–Tate theorem** `ℂ_[p]^{G_L} = closure L` (`galCp_eq_self_iff_mem_closure`), `= L` for
  `L/ℚ_p` finite (`galCp_eq_self_iff_mem`), and `H⁰_cont(G_L, ℂ_[p]) ≅ L` (`H0CpIso`, Mathlib's
  `continuousCohomology`).
* `PadicHodge/Cyclotomic/`, `PadicHodge/TateSen/`: **Tate's theorem** `ℂ_p(j)^{G_L} = 0` for
  `j ≠ 0` and `L/ℚ_p` finite (`cpTwistRep_invariants_eq_bot`, `H0CpTwistIso`), via the
  cyclotomic tower `ℚ_p(μ_{p^∞})` (`[ℚ_p(ζ_{p^n}) : ℚ_p] = φ(p^n)`), Tate's normalised traces with
  estimates uniform in the level, and the norm trick from `G_{ℚ_p}` to `G_L`.
* `PadicHodge/HodgeTate/`: Hodge–Tate representations: the Serre–Tate lemma, `D_q(V)`,
  `IsHodgeTate`, the Hodge–Tate decomposition criterion, stability under sub- and quotient
  representations, and `Hom_{G_L}(ℂ_p(a), ℂ_p(b)) = 0` for `a ≠ b`; duals and tensor products
  (`isHodgeTate_dual`, `isHodgeTate_tprod`); Hodge–Tate weights (`htWeights`); extensions with
  disjoint weights are Hodge–Tate (`isHodgeTate_of_exact_of_disjoint`, `HodgeTate/Splitting.lean`,
  the existence half of the splitting, via Tate's `H¹`).
* `PadicHodge/Cohomology/ContH1.lean`: continuous `H¹` via crossed homomorphisms, restriction,
  inflation, degree-one inflation–restriction, finite-index averaging.
* `PadicHodge/TateSen/H1Gamma*.lean`: `H¹(Γ, (ℂ_p(j))^{H}) = 0` for `j ≠ 0` over `ℚ_p`
  (`Γ = Gal(ℚ_p(μ_{p^∞})/ℚ_p)`), from the uniform solution of `χ(γ)^j γ m − m = z` on the
  completion of `ℚ_p(μ_{p^∞})` (`exists_twist_eq`); and `H¹(Γ, ℂ_p^{H}) ≅ ℚ_p`, spanned by
  `log χ` (`H1QuotientZeroEquiv`, `finrank_H1_quotient_zero`, `TateSen/H1GammaZero.lean`), via
  Tate's decomposition `\hat{ℚ_p(μ_{p^∞})} = (γ - 1)(…) + ℚ_p(μ_{p^n})` (`Cyclotomic/Decomp.lean`)
  and the logarithm of the cyclotomic character (`Cyclotomic/LogChi.lean`, reusing
  `padic-log-volume`). For finite `K / ℚ_p`: `H¹(Gal(K_∞/K), \hat K_∞(j)) = 0` (`j ≠ 0`) and
  `≅ K` (`j = 0`) (`TateSen/H1K.lean`, `TateSen/H1KZero.lean`, via coordinates on `\hat K_∞`
  over `\hat F_∞`, `TateSen/Coord.lean`).
* `PadicHodge/AlmostEtale/`: **Tate's almost-étaleness theorem** for `K_∞ = K(μ_{p^∞})` via
  Faltings' commutative-algebra route ([BC, Exercise 13.7.4], `d = 0`), with explicit monogenic
  generators instead of Kähler differentials: Euler's lemma for the trace dual of `O_F[z]`
  (`Euler.lean`), `O_L = ℤ_p[z]` for finite `L/ℚ_p` (`Mono.lean`), Faltings' inductive step
  `‖a‖² ≤ ‖b‖² max(‖a‖, ‖p‖)` (`Step.lean`), the cyclotomic input `O_{F_{n+1}} = O_{F_n}[ζ]`,
  `𝔇 = (p)` and transitivity of the different (`Cyclo.lean`), `δ_n → 0` and the trace estimate
  (`Tower.lean`, `exists_trace_large`), descent to finite layers (`TraceOne.lean`,
  `exists_trace_one`), and **`H¹(Gal(ℚ̄_p/K_∞), ℂ_p) = 0`** (`H1.lean`, `exists_coboundary`).
* `PadicHodge/TateSen/TateH1.lean`: **Tate's theorem** for finite `K/ℚ_p`:
  `H¹_cont(G_K, ℂ_p(j)) = 0` for `j ≠ 0` (`subsingleton_H1_twist`) and
  `H1ZeroEquiv : K ≃ₗ[ℚ_p] H¹_cont(G_K, ℂ_p)`, `s ↦ [s log χ]` (`finrank_H1_zero`).

* `PadicHodge/GroupScheme/`: finite flat group schemes (Hopf form), `p`-divisible groups, Tate
  modules, `μ_{p^∞}`, and `T_p μ_{p^∞} ≅ ℤ_p(1)` (`tateMuZpEquiv`, `tateMuZpEquiv_gal`).
  **Cartier duality** (`Cartier.lean`: the dual Hopf algebra `A^∨`, `FFGroupScheme.dual`;
  `CartierDouble.lean`: `G ≅ G^∨∨`; `CartierDiag.lean`: `D(M)^∨ ≅ M_R`); `ℚ_p(j)` is Hodge–Tate of
  weight `-j` (`HodgeTate/Character.lean`), hence `T_p μ_{p^∞} ⊗ ℂ_p ≅ ℂ_p(1)` (`TateMuHT.lean`).
  Connected component `G⁰` over a complete local ring (`Connected*.lean`), the étale quotient
  `G^{et}` and `|G| = |G⁰| · |G^{et}|` (`EtaleQuotient*.lean`); Cartier pairing over any
  `R`-algebra (`CartierPairingBase.lean`); quotient maps, morphisms and base change of
  `p`-divisible groups (`PDivisibleHom.lean`, `BaseChange.lean`); the Galois-equivariant pairing
  `T_p G × T_p G^∨ → ℤ_p(1)` (`TatePairing.lean`); étaleness of group schemes killed by an
  invertible integer and `#G_v(ℚ̄_p) = p^{hv}` (`EtaleInvertible.lean`, `EtalePoints.lean`,
  `PDivisiblePoints.lean`). Perfectness of the Cartier pairing over a field and
  `[n]_{G^∨} = ([n]_G)^∨` (`CartierPerfect.lean`); the **Cartier dual `p`-divisible group** over
  `ℚ_p` with `T_p(G^∨) = lim G_v^∨` (`CartierDualPDiv.lean`); **`T_p G(ℚ̄_p) ≅ ℤ_p^h`** and
  `T_p G → G_v` surjective (`TateFree.lean`); **`T_p(G^∨) ≅ Hom(T_p G, ℤ_p(1))`** (perfect
  Galois-equivariant pairing, `TatePerfect.lean`, `TateDual.lean`); the `ℤ_p`-module `T_p G` and the
  representation `V_p G` (`TateRep.lean`); inertia acts trivially on `T_p` of an étale
  `p`-divisible group over `ℤ_p` (`EtaleUnramified.lean`); representations with finite image are
  Hodge–Tate of weight `0` (`HodgeTate/FiniteImage.lean`).
* `PadicHodge/Hilbert90/`: **Hilbert 90 for the completed maximal unramified extension**
  (`exists_hilbert90`: a homomorphism `Gal(ℚ̄_p/ℚ_p) → GL_h(ℤ_p)`, `≡ 1 mod p^k` along a tower of
  unramified Galois-stable fields, is trivialised over `GL_h(ℂ_p)`), via trace one and Speiser
  descent over the residue fields and successive approximation; hence (`GroupScheme/EtaleHT.lean`,
  `HodgeTate/Trivialization.lean`) **`V_p G` is Hodge–Tate with all weights `0` for every
  `p`-divisible group over `ℤ_p` with étale layers** (`isHodgeTate_tateRep_of_etale`), the fields
  generated by points being unramified (Frobenius periodicity, `GroupScheme/EtaleFrobenius.lean`).
* `PadicHodge/GroupScheme/TateDualRep.lean`: **`V_p(G^∨) ≅ V_p(G)^∨ ⊗ ℚ_p(1)`** as Galois
  representations (`tateRepDualEquiv_gal`), Hodge–Tate data invariant under isomorphism, and
  `isHodgeTate_tateRep_dualPDiv`.
* `PadicHodge/FormalGroup/`: **formal group laws** ([Hong, §2.2, §3.3]): `FGL R d` (axioms via
  `MvPowerSeries.subst`), `Ĝ_m`; the group `F(m_{ℂ_p})` of points of the open polydisc
  (`Points.lean`, inverses by Banach's fixed point theorem, `Neg.lean`); **the logarithm**
  `log_F = lim p^{-n}[p^n]` (`Log.lean`) and [Hong, Prop. 3.3.6] (`LogProps.lean`): a
  homomorphism, a bijection of closed polydiscs of radius `r < |p|` (`logF_bijOn`),
  `ker log_F = F(m)_{tors} = ⋃_v F(m)[p^v]`, `F(m) ⊗ ℚ ≅ ℂ_p^d`; formal identities
  `[m+n] = Φ([m],[n])`, `[m]∘[n] = [mn]` (`Formal.lean`); Galois-equivariance of `log_F`
  (`GaloisAction.lean`); `p`-divisible formal groups have surjective `log_F`, and for `Ĝ_m` the
  exact sequence `0 → μ_{p^∞} → 1 + m_{ℂ_p} → ℂ_p → 0` (`Gm.lean`), `log_{Ĝ_m} = log(1 + ·)`
  (`GmLog.lean`); `F(m_{ℂ_p})^{G_L} = F(m_L)`, `⋂ p^n F(p ℤ_p) = 0` (`Invariants.lean`); the Tate
  module `T_p F` (`TateModule.lean`); the layers
  `A_v = R[[T]]/[p^v](I)` with `A_{v+1} ↠ A_v`, `A_v → A_{v+1}` and the injective,
  Galois-equivariant map `F(m)[p^v] → Hom_R(A_v, O_{ℂ_p})` (`Layers.lean`, `LayerPoints.lean`);
  **[Hong, Prop. 2.2.10]**: for a `p`-divisible formal group law of height `h` over a complete
  local ring (`PDivFGL`), `A_v` is free of rank `p^{hv}` (`LayerFree.lean`), a cocommutative Hopf
  algebra (`LayerHopf.lean`, via evaluation of power series in adically complete algebras,
  `AdicEval.lean`, `AdicPoints.lean`), and `F[p^∞]` is a connected `p`-divisible group
  (`LayerPDiv.lean`, `PDivFGL.pdivGroup`); `F[p^v](O_{ℂ_p}) = F(m)[p^v]` (`LayerSurj.lean`) and
  `T_p F ≅ T_p F[p^∞](O_{ℂ_p})` (`LayerTate.lean`); the formal inverse `ι(T)` (`FormalInv.lean`);
  `F(m_{ℂ_p})` is `p`-divisible and `log_F` surjective ([Hong, Prop. 3.2.7], `Divisible.lean`).

No `sorry`, no `axiom`. All builds use `lake build --wfail`.

## Reused Mathlib material

`PadicAlgCl`, `PadicComplex` (`ℂ_[p]`, algebraically closed), `spectralNorm_eq_of_equiv`
(Galois automorphisms are isometries), `continuousCohomology` and `TopRep`,
`cyclotomicCharacter`, Krasner's lemma (`Mathlib/Analysis/Normed/Field/Krasner.lean`),
`BDeRhamPlus`/`BDeRham` and Fontaine's `θ` (`Mathlib/RingTheory/Perfectoid/`), Witt vectors.

## References

See `references/README.md`.

## For agents: fast local builds

`lake exe cache get` only covers Mathlib; compiling the other dependencies (`padic-log-volume`)
from source is slow. After every successful build of `main`, CI publishes the remaining build
outputs (this repository and its non-Mathlib dependencies) as the public release
`lake-cache-<key>`, where the key hashes `lake-manifest.json` and `lean-toolchain`. Instead of
`lake exe cache get`, run

```bash
scripts/fetch-lake-cache.sh
```

It runs `lake exe cache get`, downloads and extracts the matching release with `curl` (no token;
needs `xz`), and then reports, via `lake build --no-build`, the modules that are not up to date:
normally only the modules changed on the current branch, which `lake build` then rebuilds. If
the branch changed `lake-manifest.json` or `lean-toolchain`, the newest release is used with a
warning, and dependencies at other revisions are rebuilt. See the comment at the top of the
script for options.
