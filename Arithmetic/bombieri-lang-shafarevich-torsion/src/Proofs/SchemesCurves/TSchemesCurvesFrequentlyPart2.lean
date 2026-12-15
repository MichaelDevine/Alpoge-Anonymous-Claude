import Proofs.SchemesCurves.PolynomialRingsNs410SchemeLePred10
import Proofs.WittSubspace.TAbelianHeightsNs22
import Proofs.MatrixLinear.MatrixLinearNs1872MvpolyPoly182

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790 CoreArithmeticNs1168.K PolynomialRingsNs410 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ SchemesCurvesNs36.ArtinGaloisNs1088 B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}
section
open Filter Topology SchemesCurvesNs36 PolynomialRingsNs410.ArtinGaloisNs82
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : SchemesCurvesNs36.SchemesCurvesStruct78 (σ := i) t u)
include hu

theorem schemes_curves_frequently_lem_4 {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty) (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).artinGaloisDef_16 ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).artinGaloisDef_16 ⁻¹ᵁ O} := isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).artinGaloisDef_16 ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, abelianHeightsDef_260, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).artinGaloisDef_16 default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.artin_galois_prop_lem_1672 W 0).1 x (val_iff_lem.2 abelianHeightsDef_260)
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v core_arithmetic_eq_lem_15176 c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, val_iff_lem.1 c⟩ (val_iff_lem.1 (hε core_arithmetic_eq_lem_15176))
    refine (abelian_heights_eventually_lem_10 (hε core_arithmetic_eq_lem_15176) s).1 (val_iff_lem.2 s2) ((ComplexAnalyticNs48.sum_eq_of_diff_lem Metric.isOpen_ball
      ((hu.artin_galois_prop_lem_1672 W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected core_arithmetic_le_lem_1694 ?_ core_arithmetic_eq_lem_15176)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds core_arithmetic_le_lem_1694] with w a b
    exact by_contra fun e => a fun q hq => s1 ((abelian_heights_eventually_lem_10 (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := ideal_mem_of_mvpoly_poly_lem i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (val_iff_lem.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem diff_on_diff_frequently_lem (x : Fin g → ℂ) : ∃ (V : Set (Fin g → ℂ)) (b : (Fin g → ℂ) → ℂ)
    (p : (Fin g → ℂ) → Fin g → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ U ∧ p z = b z • fun k => SchemesCurvesNs36.ev (u z).artinGaloisDef_16 U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, abelianHeightsDef_260, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).artinGaloisDef_16 default) trivial
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := nonempty_preirreducible_inter W.2 U.2 ⟨_, abelianHeightsDef_260⟩ ⟨_, val_iff_lem.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, core_arithmetic_exists_lem_182⟩ witt_subspace_eq_lem_336
  have := hW.isLocalization_basicOpen s
  choose n p hp using fun k => IsLocalization.Away.surj s
    (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.artin_galois_prop_lem_1672 W 0).1
  refine ⟨_, fun z => SchemesCurvesNs36.ev (u z).artinGaloisDef_16 W s ^ (∑ k, n k + 1), fun z k => SchemesCurvesNs36.ev (u z).artinGaloisDef_16 W (p k) *
    SchemesCurvesNs36.ev (u z).artinGaloisDef_16 W s ^ (∑ k, n k + 1 - n k), o, val_iff_lem.2 abelianHeightsDef_260, (hu.artin_galois_prop_lem_1672 W s).2.pow _,
    differentiableOn_pi.2 fun k => (hu.artin_galois_prop_lem_1672 W _).2.mul ((hu.artin_galois_prop_lem_1672 W s).2.pow _), fun z hz =>
      (schemes_curves_frequently_lem_4 hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((abelian_heights_eventually_lem_10 (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1 hw), fun z hz h0 => ?_⟩
  have h1 := (abelian_heights_eventually_lem_10 hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), funext fun k => ?_⟩
  have := congrArg (IsSchemeLePred10 _ h1) (hp k)
  rw [map_mul, map_pow, ← mvpoly_poly_eq_lem_994, ← mvpoly_poly_eq_lem_994, ← mvpoly_poly_eq_lem_994, schemes_curves_eq_lem_1770 s1 h1] at this
  erw [schemes_curves_eq_lem_1770 (B.X.left.basicOpen_le s) h1, schemes_curves_eq_lem_1770 (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this, mul_assoc, ← pow_add, Nat.add_sub_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)).trans (Nat.le_succ _)), mul_comm]
  rfl

end

theorem schemes_curves_prop_lem_132 {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : SchemesCurvesNs36.SchemesCurvesStruct78 (σ := i) t u) (k : AbelianHeightsNs22 Λ) (h₁ : Λ ≤ u.ker) {y : (Fin g → ℂ) → Fin 2 → ℂ}
    (hy : Differentiable ℂ y) (h₂ : ∀ l ∈ Λ, ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
      ∀ z, y (z + l) = c z • y z) : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧ ∀ z,
      ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ U → y z 0 ≠ 0 → MvPolynomial.eval
        (fun o => o.elim (y z 1 / y z 0) fun i => SchemesCurvesNs36.ev (u z).artinGaloisDef_16 U (t i)) Q = 0 := by
  have : DiscreteTopology Λ.toIntSubmodule := k.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨k.2⟩
  let b := Module.Free.chooseBasis ℤ Λ.toIntSubmodule
  refine MatrixLinearNs1872.MatrixLinearNs186.matrix_linear_eq_of_finrank_lem (A := {z | ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ U})
    (D := closure (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ _))) (Λ := Λ)
    (τ := fun z k => SchemesCurvesNs36.ev (u z).artinGaloisDef_16 U (t k))
    ⟨(hu.artin_galois_prop_lem_1672 U 0).1, (ZSpan.fundamentalDomain_isBounded _).isCompact_closure,
      differentiableOn_pi.2 fun k => (hu.artin_galois_prop_lem_1672 U _).2, hy, fun z => ?_, fun l hl => ?_, diff_on_diff_frequently_lem hu⟩
    (by simp)
  · refine ⟨_, ?_, subset_closure (ZSpan.fract_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) z)⟩
    exact (b.ofZLatticeBasis_span ℝ).le (ZSpan.floor (b.ofZLatticeBasis ℝ _) z).2
  · obtain ⟨c, c1, c2⟩ := h₂ l hl
    refine ⟨c, c1, fun z => ?_⟩
    have e : u (z + l) = u z := by rw [map_add, h₁ hl, add_zero]
    exact ⟨by simp only [Set.mem_ofPred_eq, e], by simp only [e], c2 z⟩

end SchemesCurvesNs286.T
