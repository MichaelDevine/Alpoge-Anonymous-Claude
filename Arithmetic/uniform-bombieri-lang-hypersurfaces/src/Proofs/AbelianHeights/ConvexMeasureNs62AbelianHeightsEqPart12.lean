module
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeights402
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearEqPart2
public import Proofs.AbelianHeights.ConvexMeasureNs62ZmodIff64
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart8
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart4
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart39
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private lemma abelian_heights_eq_lem_532 {W' : WeierstrassCurve ℂ} {Λ : PeriodPair}
    (hΛ : IsAbelianHeightsEqPred336 W' Λ) {u w : ℂ} (h : u - w ∈ Λ.lattice) :
    matrixMatrixDef_236 W' Λ u = matrixMatrixDef_236 W' Λ w := by
  have e := core_arithmetic_eq_of_matrix_lem_88 deriv_eq_lem_500 hΛ (u - w) w
  rwa [sub_add_cancel, (abelian_heights_iff_lem_158 deriv_eq_lem_500 hΛ _).2 h, zero_add] at e

private lemma abelian_heights_prop_of_matrix_zmod_lem_6 {τ₁ τ₂ : ℍ} {X : Matrix (Fin 2) (Fin 2) ℤ}
    (hX : CoreArithmeticNs3616 X τ₁ τ₂) {W₁ W₂ : WeierstrassCurve ℂ} {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ γ : ℂ}
    (h_step_hyp_48482 : IsAbelianHeightsEqPred336 W₂ Λ₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h_iff_hyp_6 : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (abelianHeightsDef_192 τ₂).lattice, z = c₂ * ω)
    (hγ : γ = c₂ * detMatrixDef_4 X τ₁ / c₁) {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (matrixMatrixDef_236 W₁ Λ₁ z) = matrixMatrixDef_236 W₂ Λ₂ (γ * z))
    {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}
    (he₁ : ∀ v, e₁ v = matrixMatrixDef_236 W₁ Λ₁ (c₁ * polynomialRingsDef_88 p v τ₁))
    (he₂ : ∀ v, e₂ v = matrixMatrixDef_236 W₂ Λ₂ (c₂ * polynomialRingsDef_88 p v τ₂)) (v : Fin 2 → ZMod p) :
    Ψ (e₁ v) = e₂ (X.map ((↑) : ℤ → ZMod p) *ᵥ v) := by
  rw [he₁, hΨ, he₂]
  refine abelian_heights_eq_lem_532 h_step_hyp_48482 ((h_iff_hyp_6 _).2 ⟨_, zmod_mem_of_prime_lem_6 hX p v, ?_⟩)
  rw [hγ]
  field_simp

omit [NumberField F] in
theorem zmod_eq_of_matrix_lem_20 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (hj : jInv W ≠ 0)
    (hj' : jInv W ≠ 1728) (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    {X X' : Matrix (Fin 2) (Fin 2) ℤ} (hX : CoreArithmeticNs3616 X (f.τ a) (f.τ b))
    (hgen : ∀ Z, CoreArithmeticNs3616 Z (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) → ∃ k : ℤ, Z = k • X') :
    ∃ k : ℤ, f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (k : ZMod p) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
  have hF := deriv_eq_lem_500
  obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_702 f.ι (f.ι.comp (s : L →+* L))
  have hτ' : ∀ x, τ (f.ι x) = f.ι (s x) := hτ
  have mvpoly_poly_coeff_eq_lem_106 : ∀ c : F →+* L, (W.map (f.ι.comp c)).map (τ : ℂ →+* ℂ) =
      W.map (f.ι.comp ((s : L →+* L).comp c)) := by
    intro c
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    simp [hτ']
  obtain ⟨h_step_hyp_34934, matrix_deriv_coeff_eq_lem, h_step_hyp_22346, hca, h_step_hyp_9012⟩ := abelian_heights_iff_lem_40 f hΔ a
  obtain ⟨h_step_hyp_6068, IsCoreArithmeticLtPred24, h_eq_hyp_6316, hcb, h_step_hyp_1940⟩ := abelian_heights_iff_lem_40 f hΔ b
  obtain ⟨h_step_hyp_57766, ca', h_step_hyp_60676, h_step_hyp_29766, h_step_hyp_29358⟩ := abelian_heights_iff_lem_40 f hΔ ((s : L →+* L).comp a)
  obtain ⟨h_step_hyp_11760, core_arithmetic_eq_lem_4388, h_step_hyp_57346, h_le_hyp_12374, h_step_hyp_55120⟩ := abelian_heights_iff_lem_40 f hΔ ((s : L →+* L).comp b)
  obtain ⟨matrix_linear_eq_lem_13958, -, h_dvd_hyp_70⟩ := zmod_eq_of_prime_lem_44 (f.τ a) p h_step_hyp_22346 hca h_step_hyp_9012
  obtain ⟨artin_galois_le_lem_2990, -, h_step_hyp_48370⟩ := zmod_eq_of_prime_lem_44 (f.τ b) p h_eq_hyp_6316 hcb h_step_hyp_1940
  obtain ⟨ea', -, h_eq_hyp_9464⟩ := zmod_eq_of_prime_lem_44 (f.τ ((s : L →+* L).comp a)) p h_step_hyp_60676 h_step_hyp_29766 h_step_hyp_29358
  obtain ⟨eb', hbb', h_eq_hyp_6228⟩ := zmod_eq_of_prime_lem_44 (f.τ ((s : L →+* L).comp b)) p h_step_hyp_57346 h_le_hyp_12374 h_step_hyp_55120
  obtain ⟨h_step_hyp_30292, h_eq_hyp_6022, h_sum_hyp_320⟩ := abelian_heights_prop_lem_736 f hj hj' hp s a τ hτ' h_step_hyp_22346 hca h_step_hyp_9012 h_step_hyp_60676 h_step_hyp_29766
    h_step_hyp_29358 (mvpoly_poly_coeff_eq_lem_106 a)
  obtain ⟨h_step_hyp_20680, h_norm_hyp_96, h_nat_deg_hyp_62⟩ := abelian_heights_prop_lem_736 f hj hj' hp s b τ hτ' h_eq_hyp_6316 hcb h_step_hyp_1940 h_step_hyp_57346 h_le_hyp_12374
    h_step_hyp_55120 (mvpoly_poly_coeff_eq_lem_106 b)
  have hμ : ∀ ω ∈ (abelianHeightsDef_192 (f.τ a)).lattice, detMatrixDef_4 X (f.τ a) * ω ∈
      (abelianHeightsDef_192 (f.τ b)).lattice := matrix_linear_mem_lem_2306 hX
  have h_ne_zero_hyp_1696 : IsCoreArithmeticLtPred24 * detMatrixDef_4 X (f.τ a) / matrix_deriv_coeff_eq_lem ≠ 0 :=
    div_ne_zero (mul_ne_zero hcb (matrix_linear_ne_zero_lem_400 hX)) hca
  have hβ : ∀ ω ∈ h_step_hyp_34934.lattice, IsCoreArithmeticLtPred24 * detMatrixDef_4 X (f.τ a) / matrix_deriv_coeff_eq_lem * ω ∈ h_step_hyp_6068.lattice := by
    intro ω hω
    obtain ⟨h_step_hyp_41136, h_ne_zero_hyp_1736, rfl⟩ := (h_step_hyp_9012 ω).1 hω
    refine (h_step_hyp_1940 _).2 ⟨_, hμ h_step_hyp_41136 h_ne_zero_hyp_1736, ?_⟩
    field_simp
  obtain ⟨Ψ, hΨ⟩ := abelian_heights_eq_lem_2616 hF h_step_hyp_22346 h_eq_hyp_6316 hβ
  obtain ⟨h_step_hyp_38728, hcomm⟩ :=
    abelian_heights_mem_lem_148 hF τ (mvpoly_poly_coeff_eq_lem_106 a) (mvpoly_poly_coeff_eq_lem_106 b) h_step_hyp_22346 h_eq_hyp_6316 h_step_hyp_60676 h_step_hyp_57346 h_ne_zero_hyp_1696 hβ
  obtain ⟨h_step_hyp_19362, h_le_hyp_12496⟩ := abelian_heights_eq_lem_2616 hF h_step_hyp_60676 h_step_hyp_57346 h_step_hyp_38728
  have h_ne_zero_hyp_484 : ca' * τ (IsCoreArithmeticLtPred24 * detMatrixDef_4 X (f.τ a) / matrix_deriv_coeff_eq_lem) / core_arithmetic_eq_lem_4388 ≠ 0 :=
    div_ne_zero (mul_ne_zero h_step_hyp_29766 ((map_ne_zero τ).2 h_ne_zero_hyp_1696)) h_le_hyp_12374
  have hμ' : ca' * τ (IsCoreArithmeticLtPred24 * detMatrixDef_4 X (f.τ a) / matrix_deriv_coeff_eq_lem) / core_arithmetic_eq_lem_4388 ∈
      convexMeasureDef_76 (abelianHeightsDef_192 (f.τ ((s : L →+* L).comp a))) (abelianHeightsDef_192 (f.τ ((s : L →+* L).comp b))) := by
    change ∀ ω ∈ (abelianHeightsDef_192 (f.τ ((s : L →+* L).comp a))).lattice, _ * ω ∈
      (abelianHeightsDef_192 (f.τ ((s : L →+* L).comp b))).lattice
    intro h_step_hyp_41136 h_ne_zero_hyp_1736
    obtain ⟨ω₁, hω₁, h1⟩ := (h_step_hyp_55120 _).1 (h_step_hyp_38728 _ ((h_step_hyp_29358 _).2 ⟨h_step_hyp_41136, h_ne_zero_hyp_1736, rfl⟩))
    convert hω₁ using 1
    rw [div_mul_eq_mul_div, div_eq_iff h_le_hyp_12374]
    linear_combination h1
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_2032⟩ := matrix_linear_exists_lem_540 hμ' h_ne_zero_hyp_484
  obtain ⟨k, rfl⟩ := hgen Z IsConvexMeasureExistsPred82
  have h_step_hyp_11838 := abelian_heights_prop_of_matrix_zmod_lem_6 hX h_eq_hyp_6316 hca hcb h_step_hyp_1940 rfl hΨ h_dvd_hyp_70 h_step_hyp_48370
  have hγ : τ (IsCoreArithmeticLtPred24 * detMatrixDef_4 X (f.τ a) / matrix_deriv_coeff_eq_lem) =
      core_arithmetic_eq_lem_4388 * detMatrixDef_4 (k • X') (f.τ ((s : L →+* L).comp a)) / ca' := by
    rw [h_step_hyp_2032]
    field_simp
  have h_eq_hyp_5278 := abelian_heights_prop_of_matrix_zmod_lem_6 IsConvexMeasureExistsPred82 h_step_hyp_57346 h_step_hyp_29766 h_le_hyp_12374 h_step_hyp_55120 hγ h_le_hyp_12496 h_eq_hyp_9464 h_eq_hyp_6228
  have key : ∀ v, eb' ((h_step_hyp_20680 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) =
      eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((h_step_hyp_30292 • f.S s a) *ᵥ v)) := by
    intro v
    calc eb' ((h_step_hyp_20680 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v))
        = IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) (mvpoly_poly_coeff_eq_lem_106 b) (artin_galois_le_lem_2990 (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) := by
          rw [h_eq_hyp_6228, h_step_hyp_48370, h_nat_deg_hyp_62]
      _ = IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) (mvpoly_poly_coeff_eq_lem_106 b) (Ψ (matrix_linear_eq_lem_13958 v)) := by rw [h_step_hyp_11838]
      _ = h_step_hyp_19362 (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) (mvpoly_poly_coeff_eq_lem_106 a) (matrix_linear_eq_lem_13958 v)) := hcomm Ψ h_step_hyp_19362 hΨ h_le_hyp_12496 _
      _ = h_step_hyp_19362 (ea' ((h_step_hyp_30292 • f.S s a) *ᵥ v)) := by rw [h_eq_hyp_9464, h_dvd_hyp_70, h_sum_hyp_320]
      _ = eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((h_step_hyp_30292 • f.S s a) *ᵥ v)) := h_eq_hyp_5278 _
  have h_eq_hyp_8270 : (h_step_hyp_20680 • f.S s b) * X.map ((↑) : ℤ → ZMod p) =
      (k • X').map ((↑) : ℤ → ZMod p) * (h_step_hyp_30292 • f.S s a) := by
    ext i j
    have h := hbb'.1 (key (Pi.single j 1))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact congrFun h i
  have h_zmod_eq_hyp_38 : (k • X').map ((↑) : ℤ → ZMod p) = (k : ZMod p) • X'.map ((↑) : ℤ → ZMod p) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have h_step_hyp_37812 : h_step_hyp_20680 * h_step_hyp_20680 = 1 := by rcases h_norm_hyp_96 with rfl | rfl <;> simp
  have h_step_hyp_41304 : f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (h_step_hyp_20680 * h_step_hyp_30292 * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
    calc f.S s b * X.map ((↑) : ℤ → ZMod p)
        = (h_step_hyp_20680 * h_step_hyp_20680) • (f.S s b * X.map ((↑) : ℤ → ZMod p)) := by rw [h_step_hyp_37812, one_smul]
      _ = h_step_hyp_20680 • ((h_step_hyp_20680 • f.S s b) * X.map ((↑) : ℤ → ZMod p)) := by rw [smul_mul_assoc, smul_smul]
      _ = h_step_hyp_20680 • ((k • X').map ((↑) : ℤ → ZMod p) * (h_step_hyp_30292 • f.S s a)) := by rw [h_eq_hyp_8270]
      _ = (h_step_hyp_20680 * h_step_hyp_30292 * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
          rw [h_zmod_eq_hyp_38, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, (k₀ : ZMod p) = h_step_hyp_20680 * h_step_hyp_30292 * k := by
    rcases h_eq_hyp_6022 with rfl | rfl <;> rcases h_norm_hyp_96 with rfl | rfl
    exacts [⟨k, by ring⟩, ⟨-k, by push_cast; ring⟩, ⟨-k, by push_cast; ring⟩, ⟨k, by ring⟩]
  exact ⟨k₀, by rw [hk₀]; exact h_step_hyp_41304⟩

end Corollaries.ConvexMeasureNs62
