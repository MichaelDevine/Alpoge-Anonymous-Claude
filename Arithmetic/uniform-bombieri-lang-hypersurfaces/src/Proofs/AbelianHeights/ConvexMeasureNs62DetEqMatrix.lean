module
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearEqPart2
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsNe
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearDvd
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticIff
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart24
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticExistsPart2
public import Proofs.AbelianHeights.CorollariesNonsingularComplexAnalyticEq
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem det_eq_of_matrix_lem_16 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_step_hyp_40824 : CoreArithmeticNs3616 X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, CoreArithmeticNs3616 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    ∃ P : (W.map (f.ι.comp a)).toAffine.Point, (addOrderOf P : ℤ) = X₀.det ∧
      ∀ (τ : ℂ ≃+* ℂ) (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)),
        (∀ y, τ (f.ι (a y)) = f.ι (a y)) → (∀ y, τ (f.ι (b y)) = f.ι (b y)) →
          IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P := by
  have hF := deriv_eq_lem_500
  obtain ⟨h_step_hyp_34934, matrix_deriv_coeff_eq_lem, h_step_hyp_22346, hca, h_step_hyp_60676⟩ := abelian_heights_iff_lem_40 f hΔ a
  obtain ⟨h_step_hyp_6068, IsCoreArithmeticLtPred24, h_eq_hyp_6316, hcb, h_step_hyp_57346⟩ := abelian_heights_iff_lem_40 f hΔ b
  have h_iff_hyp_24 := core_arithmetic_eq_lem_19062 h_step_hyp_60676
  have h_step_hyp_38104 := core_arithmetic_eq_lem_19062 h_step_hyp_57346
  set μ := detMatrixDef_4 X₀ (f.τ a) with h_step_hyp_50600
  have hμ0 : μ ≠ 0 := matrix_linear_ne_zero_lem_400 h_step_hyp_40824
  obtain ⟨hμ₁, hμ₂⟩ := core_arithmetic_eq_of_matrix_lem_572 h_step_hyp_40824
  have h_eq_hyp_322 : ∀ m k : ℤ, μ * (m + k * f.τ a) =
      ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) + ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
    intro m k
    push_cast
    linear_combination (m : ℂ) * hμ₁ + (k : ℂ) * hμ₂
  obtain ⟨β, h_step_hyp_31898⟩ : ∃ β, β = IsCoreArithmeticLtPred24 / matrix_deriv_coeff_eq_lem * μ := ⟨_, rfl⟩
  have h_ne_zero_hyp_1696 : β ≠ 0 := h_step_hyp_31898 ▸ mul_ne_zero (div_ne_zero hcb hca) hμ0
  have h_step_hyp_6248 : β ∈ convexMeasureDef_76 h_step_hyp_34934 h_step_hyp_6068 := by
    intro ω hω
    obtain ⟨m, k, rfl⟩ := (h_iff_hyp_24 ω).mp hω
    refine (h_step_hyp_38104 _).mpr ⟨m * X₀ 0 0 - k * X₀ 0 1, k * X₀ 1 1 - m * X₀ 1 0, ?_⟩
    rw [← h_eq_hyp_322 m k, h_step_hyp_31898]
    field_simp
  have h_eq_hyp_6908 : ∀ γ ∈ convexMeasureDef_76 h_step_hyp_34934 h_step_hyp_6068, ∃ k : ℤ, γ = k * β := by
    intro γ hγ
    rcases eq_or_ne γ 0 with rfl | h_le_hyp_8336
    · exact ⟨0, by simp⟩
    have hγ' : γ * matrix_deriv_coeff_eq_lem / IsCoreArithmeticLtPred24 ∈ convexMeasureDef_76 (abelianHeightsDef_192 (f.τ a)) (abelianHeightsDef_192 (f.τ b)) := by
      intro ω hω
      obtain ⟨m, k, rfl⟩ := core_arithmetic_eq_lem_23702.mp hω
      obtain ⟨u, v, huv⟩ := (h_step_hyp_38104 _).mp (hγ _ ((h_iff_hyp_24 _).mpr ⟨m, k, rfl⟩))
      refine core_arithmetic_eq_lem_23702.mpr ⟨u, v, ?_⟩
      field_simp
      linear_combination huv
    obtain ⟨X, hX, h_step_hyp_26674⟩ := matrix_linear_exists_lem_540 hγ' (div_ne_zero (mul_ne_zero h_le_hyp_8336 hca) hcb)
    obtain ⟨k, rfl⟩ := hgen X hX
    refine ⟨k, ?_⟩
    rw [core_arithmetic_eq_of_matrix_lem_598, ← h_step_hyp_50600, eq_div_iff hcb] at h_step_hyp_26674
    have hγ : γ = k * μ * IsCoreArithmeticLtPred24 / matrix_deriv_coeff_eq_lem := by
      rw [h_step_hyp_26674]
      field_simp
    rw [hγ, h_step_hyp_31898]
    ring
  let ℓ : (Fin 2 → ℤ) →+ ℂ := AddMonoidHom.mk' (fun w ↦ matrix_deriv_coeff_eq_lem * ((w 0 : ℂ) + w 1 * f.τ b) / μ)
    fun w w' ↦ by
      simp only [Pi.add_apply, Int.cast_add]
      ring
  have hℓ : ∀ w, ℓ w = matrix_deriv_coeff_eq_lem * ((w 0 : ℂ) + w 1 * f.τ b) / μ := fun _ ↦ rfl
  have hrange : ∀ z, β * z ∈ h_step_hyp_6068.lattice ↔ ∃ w, ℓ w = z := by
    intro z
    rw [h_step_hyp_38104]
    constructor
    · rintro ⟨u, v, huv⟩
      refine ⟨![u, v], ?_⟩
      rw [hℓ, div_eq_iff hμ0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc matrix_deriv_coeff_eq_lem * ((u : ℂ) + v * f.τ b) = matrix_deriv_coeff_eq_lem / IsCoreArithmeticLtPred24 * (IsCoreArithmeticLtPred24 * (u + v * f.τ b)) := by field_simp
        _ = matrix_deriv_coeff_eq_lem / IsCoreArithmeticLtPred24 * (β * z) := by rw [huv]
        _ = z * μ := by
          rw [h_step_hyp_31898]
          field_simp
    · rintro ⟨w, rfl⟩
      refine ⟨w 0, w 1, ?_⟩
      rw [hℓ, h_step_hyp_31898]
      field_simp
  let φ := (abelianHeightsDef_606 hF h_step_hyp_22346).comp ℓ
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![X₀ 0 0, -X₀ 0 1; -X₀ 1 0, X₀ 1 1]
  have h_det_ne_zero_hyp_20 : A.det = X₀.det := by
    rw [det_fin_two_of, det_fin_two]
    ring
  have hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d := by
    intro d hd
    refine core_arithmetic_prop_of_matrix_lem_108 h_step_hyp_40824 hgen d fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [A] using hd 0 0
    · simpa [A] using hd 0 1
    · simpa [A] using hd 1 0
    · simpa [A] using hd 1 1
  have det_exists_lem_30 : ∀ w, φ w = 0 ↔ ∃ m, A *ᵥ m = w := by
    intro w
    change matrixMatrixDef_236 _ h_step_hyp_34934 (ℓ w) = 0 ↔ _
    rw [abelian_heights_iff_lem_158 hF h_step_hyp_22346, h_iff_hyp_24]
    constructor
    · rintro ⟨m, k, artin_galois_eq_lem_782⟩
      rw [hℓ, div_eq_iff hμ0] at artin_galois_eq_lem_782
      have h : ((w 0 : ℤ) : ℂ) + (w 1 : ℤ) * f.τ b = ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) +
          ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
        rw [← h_eq_hyp_322 m k]
        exact mul_left_cancel₀ hca (artin_galois_eq_lem_782.trans (by ring))
      obtain ⟨h0, h1⟩ := (core_arithmetic_iff_lem_344 (f.τ b)).mp h
      refine ⟨![m, k], ?_⟩
      funext i
      fin_cases i
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h0]
        ring
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h1]
        ring
    · rintro ⟨v, rfl⟩
      refine ⟨v 0, v 1, ?_⟩
      rw [hℓ, div_eq_iff hμ0, mul_assoc, mul_comm (_ + _) μ, h_eq_hyp_322]
      congr 1
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  obtain ⟨w₀, h_step_hyp_30152, hcyc⟩ := det_exists_of_matrix_lem_6 (h_det_ne_zero_hyp_20 ▸ h_step_hyp_40824.1) hprim φ det_exists_lem_30
  refine ⟨φ w₀, h_step_hyp_30152.trans h_det_ne_zero_hyp_20, fun τ h _ h_eq_hyp_8288 ↦ ?_⟩
  have hτ₂ : (W.map (f.ι.comp b)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b) := by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext y
    exact h_eq_hyp_8288 y
  have hsymm : ∀ {V : WeierstrassCurve ℂ}, V.map (τ : ℂ →+* ℂ) = V →
      V.map (τ.symm : ℂ →+* ℂ) = V := by
    intro V hV
    conv_lhs => rw [← hV]
    rw [WeierstrassCurve.map_map]
    convert WeierstrassCurve.map_id V
    ext x
    simp
  obtain ⟨k, hk⟩ := h_eq_hyp_6908 _ (abelian_heights_mem_lem_140 τ hF h hτ₂ h_step_hyp_22346 h_eq_hyp_6316 h_step_hyp_6248)
  obtain ⟨m, hm⟩ := h_eq_hyp_6908 _ (abelian_heights_mem_lem_140 τ.symm hF (hsymm h) (hsymm hτ₂) h_step_hyp_22346 h_eq_hyp_6316 h_step_hyp_6248)
  have artin_galois_eq_lem_8704 : k * m = 1 := by
    have h1 : (k : ℂ) * m * β = 1 * β := by
      rw [mul_assoc, ← hm, ← map_intCast τ.symm k, ← map_mul, ← hk, RingEquiv.symm_apply_apply,
        one_mul]
    exact_mod_cast mul_right_cancel₀ h_ne_zero_hyp_1696 h1
  have matrix_linear_eq_lem_7668 : ∀ z, τ β * z ∈ h_step_hyp_6068.lattice ↔ β * z ∈ h_step_hyp_6068.lattice := by
    intro z
    rcases Int.eq_one_or_neg_one_of_mul_eq_one artin_galois_eq_lem_8704 with rfl | rfl
    · rw [hk, Int.cast_one, one_mul]
    · rw [hk, Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul, neg_mem_iff]
  obtain ⟨L', hL', -⟩ := deriv_iff_lem_18 h_step_hyp_6068 h_ne_zero_hyp_1696
  obtain ⟨s, hs⟩ := core_arithmetic_prop_lem_1794 (L := h_step_hyp_34934) (L' := L') fun ω hω ↦ (hL' ω).mpr (h_step_hyp_6248 ω hω)
  obtain ⟨L'', s'', h_step_hyp_24320, hs'', e, he⟩ := abelian_heights_eq_lem_1214 τ hF h hτ₂ h_step_hyp_22346 h_eq_hyp_6316 h_ne_zero_hyp_1696 hL' hs
  have hz : ℓ w₀ ∈ L'.lattice := (hL' _).mpr ((hrange _).mpr ⟨w₀, rfl⟩)
  rcases hs.2.2.2 _ hz with h0 | ⟨t, ht, hzt⟩
  · have hP : φ w₀ = 0 := (abelian_heights_iff_lem_158 hF h_step_hyp_22346 _).mpr h0
    rw [hP, map_zero]
    exact zero_mem _
  · have hP : φ w₀ = matrixMatrixDef_236 _ h_step_hyp_34934 t := by
      change matrixMatrixDef_236 _ h_step_hyp_34934 (ℓ w₀) = _
      rw [← sub_add_cancel (ℓ w₀) t, core_arithmetic_eq_of_matrix_lem_88 hF h_step_hyp_22346,
        (abelian_heights_iff_lem_158 hF h_step_hyp_22346 _).mpr hzt, zero_add]
    have het : (e ⟨t, ht⟩ : ℂ) ∈ L''.lattice := (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    obtain ⟨w', hw'⟩ := (hrange _).mp ((matrix_linear_eq_lem_7668 _).mp ((h_step_hyp_24320 _).mp het))
    rw [hP, ← he ⟨t, ht⟩, ← hw', ← hP]
    exact hcyc w'

end Corollaries.ConvexMeasureNs62
