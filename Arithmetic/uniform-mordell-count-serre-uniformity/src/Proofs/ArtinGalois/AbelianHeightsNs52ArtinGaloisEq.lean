module
public import Proofs.AbelianHeights.AbelianHeightsNs52DerivSurjIff
import Proofs.WittSubspace.CorollariesInfPlaceProd

public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52

open AbcStatement Module Matrix Polynomial

private lemma artin_galois_eq_zero_lem_570 {W : WeierstrassCurve Algebraic2} {u v : Algebraic2}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    2 * v + W.a₁ * u + W.a₃ = 0 := by
  rw [two_smul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some] at h2
  have hy := (WeierstrassCurve.Affine.Point.some.inj h2).2
  simp only [WeierstrassCurve.Affine.negY] at hy
  linear_combination hy

private lemma poly_prop_lem_22 {W : WeierstrassCurve Algebraic2} {u v : Algebraic2}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    W.twoTorsionPolynomial.toPoly.IsRoot u :=
  WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hT
    (by rwa [two_smul] at h2)

theorem artin_galois_eq_lem_8742 : IsAbelianHeightsEqPred172 := by
  intro hU h_step_hyp_21286 h_step_hyp_15110 h_step_hyp_12804 h_step_hyp_9902 h_step_hyp_31640 F _ _ W p _ hΔ h_step_hyp_39844 hp val_fld_6034
  have : IsAlgClosed Algebraic2 := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ι⟩ : Nonempty (F →+* Algebraic2) := inferInstance
  set h_step_hyp_62816 := W.map ι with h_analytic_hyp_30
  have h_ne_zero_hyp_1530 : h_step_hyp_62816.Δ ≠ 0 := by rw [h_analytic_hyp_30, WeierstrassCurve.map_Δ]; exact (map_ne_zero ι).2 hΔ
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq h_step_hyp_62816.Δ (n := 12) (by norm_num)
  have prop_fld_1244 : δ ≠ 0 := by rintro rfl; exact h_ne_zero_hyp_1530 (by rw [← hδ]; ring)
  have core_arithmetic_exists_lem_828 : (δ : ℂ) ≠ 0 := (map_ne_zero (algebraMap Algebraic2 ℂ)).2 prop_fld_1244
  set CoreArithmeticNs2090 := h_step_hyp_62816.map (algebraMap Algebraic2 ℂ) with h_le_hyp_7960
  have h_ne_zero_hyp_32 : CoreArithmeticNs2090.Δ = (δ : ℂ) ^ 12 := by rw [h_le_hyp_7960, WeierstrassCurve.map_Δ, ← hδ, map_pow]; rfl
  have val_fld_4990 : CoreArithmeticNs2090.c₄ = ((h_step_hyp_62816.c₄ : Algebraic2) : ℂ) := by rw [h_le_hyp_7960, WeierstrassCurve.map_c₄]; rfl
  have h_le_hyp_4848 : CoreArithmeticNs2090.c₆ = ((h_step_hyp_62816.c₆ : Algebraic2) : ℂ) := by rw [h_le_hyp_7960, WeierstrassCurve.map_c₆]; rfl
  have hrel : 1728 * (δ : ℂ) ^ 12 = (h_step_hyp_62816.c₄ : ℂ) ^ 3 - (h_step_hyp_62816.c₆ : ℂ) ^ 2 := by
    rw [← h_ne_zero_hyp_32, ← val_fld_4990, ← h_le_hyp_4848]; exact CoreArithmeticNs2090.c_relation
  obtain ⟨L₀, h_lt_hyp_1648⟩ := hU CoreArithmeticNs2090 (by rw [h_ne_zero_hyp_32]; exact pow_ne_zero _ core_arithmetic_exists_lem_828)
  set c : ℂ := (δ : ℂ) / 6 with hc
  have hc0 : c ≠ 0 := div_ne_zero core_arithmetic_exists_lem_828 (by norm_num)
  obtain ⟨Λ₁, -, -, -, -, -, h_mem_hyp_3810, h_mem_hyp_2956⟩ := h_step_hyp_21286 L₀ c hc0
  obtain ⟨Λ, h_step_hyp_26672, -, -, -, hg₂, hg₃⟩ := h_step_hyp_15110 Λ₁
  obtain ⟨L₀', hω₁, hω₂, h_mem_hyp_2002, hP', hD', h_le_hyp_14190, h_step_hyp_49966⟩ := h_step_hyp_21286 Λ c⁻¹ (inv_ne_zero hc0)
  have h_step_hyp_1658 : Λ.g₂ = c⁻¹ ^ 4 * ((h_step_hyp_62816.c₄ : ℂ) / 12) := by rw [hg₂, h_mem_hyp_3810, h_lt_hyp_1648.1, val_fld_4990]
  have h_step_hyp_43304 : Λ.g₃ = c⁻¹ ^ 6 * ((h_step_hyp_62816.c₆ : ℂ) / 216) := by rw [hg₃, h_mem_hyp_2956, h_lt_hyp_1648.2, h_le_hyp_4848]
  have hper : IsAbelianHeightsEqPred336 CoreArithmeticNs2090 L₀' := by
    refine ⟨?_, ?_⟩
    · rw [h_le_hyp_14190, h_step_hyp_1658, val_fld_4990]; field_simp
    · rw [h_step_hyp_49966, h_step_hyp_43304, h_le_hyp_4848]; field_simp
  obtain ⟨e, x, y, he, hcov, hxy, h_step_hyp_49662⟩ := h_step_hyp_31640 h_step_hyp_62816 L₀' p h_ne_zero_hyp_1530 (by omega) hper
  obtain ⟨K, A, h_step_hyp_3984, h_finite_hyp_120, h_step_hyp_49482, hA, h_step_hyp_46830⟩ := h_step_hyp_12804 F ι W p e hp he hcov val_fld_6034
  have hf : h_step_hyp_62816.twoTorsionPolynomial.toPoly = W.twoTorsionPolynomial.toPoly.map ι := by
    simp [h_analytic_hyp_30, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
  have h4 : h_step_hyp_62816.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have hcast : ∀ n : ℕ, ((n : Algebraic2) : ℂ) = n := fun n => map_natCast (algebraMap Algebraic2 ℂ) n
  have h_log_abs_hyp_18 : δ ^ 12 ∈ K := by rw [hδ, h_analytic_hyp_30, WeierstrassCurve.map_Δ]; exact h_step_hyp_3984 _
  obtain ⟨L, hKL, h_finite_hyp_216, h_step_hyp_51596, h_step_hyp_12180, hroots⟩ := h_step_hyp_9902 K δ h_step_hyp_62816.twoTorsionPolynomial.toPoly h_finite_hyp_120 h_log_abs_hyp_18
    (Cubic.ne_zero_of_a_ne_zero h4) (Cubic.natDegree_of_a_ne_zero h4).le
    (fun i => by rw [hf, Polynomial.coeff_map]; exact h_step_hyp_3984 _)
  have h_step_hyp_56952 : ∀ t, ι t ∈ L := fun t => hKL (h_step_hyp_3984 t)
  have : FiniteDimensional ℚ L := h_finite_hyp_216
  have hNF : NumberField L := ⟨⟩
  have h_mem_hyp_1182 : 6 / δ ∈ L := div_mem (ofNat_mem L 6) h_step_hyp_12180
  have h_mem_hyp_3170 : h_step_hyp_62816.c₄ ∈ L := by rw [h_analytic_hyp_30, WeierstrassCurve.map_c₄]; exact h_step_hyp_56952 _
  have h_mem_hyp_2824 : h_step_hyp_62816.c₆ ∈ L := by rw [h_analytic_hyp_30, WeierstrassCurve.map_c₆]; exact h_step_hyp_56952 _
  have hj : ι (jInv W) = h_step_hyp_62816.c₄ ^ 3 / δ ^ 12 := by
    rw [hδ, h_analytic_hyp_30, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]; simp only [jInv, map_div₀, map_pow]
  refine ⟨L, hNF, ⟨ι (jInv W), h_step_hyp_56952 _⟩, Λ, A, by omega, ?_, h_step_hyp_26672, ?_, hA, ?_⟩
  · let _ : Algebra F L := (ι.codRestrict L h_step_hyp_56952).toAlgebra
    exact Corollaries.witt_subspace_eq_lem_1570 (L := L) (jInv W)
  · intro α hα
    refine h_step_hyp_39844 ((algebraMap Algebraic2 ℂ).comp ι) L₀' (by rw [← WeierstrassCurve.map_map]; exact hper)
      α fun ω hω => ?_
    rw [h_mem_hyp_2002] at hω ⊢
    rw [mul_left_comm]
    exact hα _ hω
  refine ⟨?_, ?_, ⟨⟨(6 / δ) ^ 4 * h_step_hyp_62816.c₄ / 12, div_mem (mul_mem (pow_mem h_mem_hyp_1182 4) h_mem_hyp_3170) (ofNat_mem L 12)⟩,
    ⟨(6 / δ) ^ 6 * h_step_hyp_62816.c₆ / 216, div_mem (mul_mem (pow_mem h_mem_hyp_1182 6) h_mem_hyp_2824) (ofNat_mem L 216)⟩, ?_, ?_⟩,
    fun h a => (6 / δ) ^ 2 * x h a, fun h a => (6 / δ) ^ 3 * y h a, ?_, ?_⟩
  · rw [h_step_hyp_1658, h_step_hyp_43304]
    calc _ = (6 / (δ : ℂ)) ^ 12 * (((h_step_hyp_62816.c₄ : ℂ) ^ 3 - (h_step_hyp_62816.c₆ : ℂ) ^ 2) / 1728) := by rw [hc]; ring
      _ = 6 ^ 12 := by rw [← hrel]; field_simp
  · show ((ι (jInv W) : Algebraic2) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3
    rw [hj, h_step_hyp_1658, hc]
    push_cast
    field_simp
    ring
  · show (((6 / δ) ^ 4 * h_step_hyp_62816.c₄ / 12 : Algebraic2) : ℂ) = Λ.g₂
    rw [h_step_hyp_1658, hc]; push_cast; rw [show ((6 : Algebraic2) : ℂ) = 6 from hcast 6,
      show ((12 : Algebraic2) : ℂ) = 12 from hcast 12]; field_simp
  · show (((6 / δ) ^ 6 * h_step_hyp_62816.c₆ / 216 : Algebraic2) : ℂ) = Λ.g₃
    rw [h_step_hyp_43304, hc]; push_cast; rw [show ((6 : Algebraic2) : ℂ) = 6 from hcast 6,
      show ((216 : Algebraic2) : ℂ) = 216 from hcast 216]; field_simp
  · intro h a
    have core_arithmetic_prop_of_abs_lem_6 : matrixZmodZmodDef_12 L₀' h a = c⁻¹ * matrixZmodZmodDef_12 Λ h a := by
      simp only [matrixZmodZmodDef_12, polynomialRingsDef_88, hω₁, hω₂]; ring
    have hcc : c⁻¹⁻¹ * (c⁻¹ * matrixZmodZmodDef_12 Λ h a) = matrixZmodZmodDef_12 Λ h a := by field_simp
    obtain ⟨hx, hy⟩ := hxy h a
    rw [core_arithmetic_prop_of_abs_lem_6, hP', hcc] at hx
    rw [core_arithmetic_prop_of_abs_lem_6, hD', hcc] at hy
    constructor
    · push_cast; rw [hx, hc, show ((6 : Algebraic2) : ℂ) = 6 from hcast 6]; field_simp
    · push_cast; rw [hy, hc, show ((6 : Algebraic2) : ℂ) = 6 from hcast 6]; field_simp
  · intro σ hσ
    have hfσ : ∀ z ∈ L, σ z = z := (IntermediateField.mem_fixingSubgroup_iff L σ).1 hσ
    obtain ⟨g, hgA, hgU, hsend⟩ := h_step_hyp_46830 σ (IntermediateField.fixingSubgroup_antitone hKL hσ)
    have h_step_hyp_29056 : h_step_hyp_62816.map (σ : Algebraic2 →+* Algebraic2) = h_step_hyp_62816 := by
      rw [h_analytic_hyp_30, WeierstrassCurve.map_map]
      congr 1
      exact RingHom.ext fun t => hfσ _ (h_step_hyp_56952 t)
    have h2 : ∀ (u v : Algebraic2) (hT : h_step_hyp_62816.toAffine.Nonsingular u v),
        2 • (.some u v hT : h_step_hyp_62816.toAffine.Point) = 0 → σ u = u ∧ σ v = v := by
      intro u v hT val_fld_6406
      have h_log_le_hyp_706 : u ∈ L := hroots u (poly_prop_lem_22 hT val_fld_6406)
      have core_arithmetic_eq_lem_15176 : v = -(h_step_hyp_62816.a₁ * u + h_step_hyp_62816.a₃) / 2 := by
        rw [eq_div_iff two_ne_zero]; linear_combination artin_galois_eq_zero_lem_570 hT val_fld_6406
      have ha₁ : h_step_hyp_62816.a₁ ∈ L := by rw [h_analytic_hyp_30, WeierstrassCurve.map_a₁]; exact h_step_hyp_56952 _
      have ha₃ : h_step_hyp_62816.a₃ ∈ L := by rw [h_analytic_hyp_30, WeierstrassCurve.map_a₃]; exact h_step_hyp_56952 _
      refine ⟨hfσ u h_log_le_hyp_706, hfσ v ?_⟩
      rw [core_arithmetic_eq_lem_15176]
      exact div_mem (neg_mem (add_mem (mul_mem ha₁ h_log_le_hyp_706) ha₃)) (ofNat_mem L 2)
    refine ⟨g, hgA, hgU, fun h a => ?_⟩
    obtain ⟨hx, hy⟩ := h_step_hyp_49662 σ g h_step_hyp_29056 h2 hsend h a
    exact ⟨by rw [map_mul, hfσ _ (pow_mem h_mem_hyp_1182 2), hx], by rw [map_mul, hfσ _ (pow_mem h_mem_hyp_1182 3), hy]⟩

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52
