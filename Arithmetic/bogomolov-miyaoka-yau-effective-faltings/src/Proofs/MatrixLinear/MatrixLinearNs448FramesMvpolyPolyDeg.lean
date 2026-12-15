import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs448

open Module IntermediateField
open scoped NNReal

section Frames

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem MatrixLinearNs1310.mvpolyPolyDegDef {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : Fin r → V} (hf : MatrixLinearNs1310 b ν f) {d : Fin r → Ω}
    (hd : ∀ i, b (d i) = 1) : MatrixLinearNs1310 b ν fun i => d i • f i := by
  intro a
  have hs : ∑ i, a i • d i • f i = ∑ i, (a i * d i) • f i := by simp only [smul_smul]
  rw [hs, hf]
  simp only [map_mul, hd, mul_one]

theorem submodule_eq_of_lin_indep_lem_4 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f e : Fin r → V} (hf : MatrixLinearNs1310 b ν f)
    (he : LinearIndependent Ω e) (hmem : ∀ i, f i ∈ Submodule.span Ω (Set.range e)) :
    Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) := by
  have : FiniteDimensional Ω (Submodule.span Ω (Set.range e)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range _)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)) ?_
  rw [finrank_span_eq_card hf.nat_deg_eq_of_lin_indep_deriv_lem, finrank_span_eq_card he]

theorem sum_eq_of_matrix_lem_170 (H : Matrix (Fin r) (Fin r) Ω) (e : Fin r → V) (a : Fin r → Ω) :
    ∑ i, a i • ∑ l, H i l • e l = ∑ l, (∑ i, a i * H i l) • e l := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end Frames

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {V : Type} [AddCommGroup V] [Module Ω V]
  {r : ℕ}

theorem matrix_sum_mem_of_lin_indep_submodule_lem (N : CoreArithmeticNs172 L t) (hD : LogNormStruct2 L t V V V) {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0}
    {e : Fin r → V} (b : ArtinGaloisDefsNs6 L t) (hind : LinearIndependent Ω e) (log_height_finrank_le_lem_62 : WittSubspaceNs60 N ν e)
    (h_step_hyp_7594 : AbelianHeightsNs22 b.1 (ν b) (Submodule.span Ω (Set.range e)))
    (zmodDef_48 : ∀ v ∈ linear_recurrence_le_lem N e, ∃ c ∈ N.1, ν b v = b.1 c) :
    ∃ H : Matrix (Fin r) (Fin r) Ω, (∀ i l, H i l ∈ N.1) ∧ MatrixLinearNs1310 b.1 (ν b) fun i => ∑ l, H i l • e l := by
  obtain ⟨g, c, hg, h_step_hyp_2712⟩ := hD.core_arithmetic_eq_lem_18102 N ν r e b hind log_height_finrank_le_lem_62 h_step_hyp_7594
  choose c' h_step_hyp_51714 h_step_hyp_17514 using fun i => zmodDef_48 (∑ l, g i l • e l) ⟨g i, fun l => hg i l, rfl⟩
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 := h_step_hyp_2712.apply i
    simp only [h, zero_smul, h_step_hyp_2712.core_arithmetic_eq_zero_lem_6] at h1
    exact zero_ne_one h1
  have core_arithmetic_eq_lem_15176 : ∀ i, b.1 (c' i) = (b.1 (c i))⁻¹ := by
    intro i
    have hs : ∑ l, g i l • e l = (c i)⁻¹ • (c i • ∑ l, g i l • e l) := (inv_smul_smul₀ (hc0 i) _).symm
    rw [← h_step_hyp_17514 i, hs, h_step_hyp_2712.smul _ (Submodule.subset_span ⟨i, rfl⟩), h_step_hyp_2712.apply i, mul_one, Valuation.map_inv]
  have h_poly_hyp_90 : ∀ i, c' i ≠ 0 := by
    intro i h
    have h1 := core_arithmetic_eq_lem_15176 i
    rw [h, Valuation.map_zero] at h1
    exact (inv_ne_zero ((b.1.ne_zero_iff).mpr (hc0 i))) h1.symm
  refine ⟨Matrix.of fun i l => (c' i)⁻¹ * g i l, fun i l => mul_mem (inv_mem (h_step_hyp_51714 i)) (hg i l), ?_⟩
  have hf : (fun i => ∑ l, Matrix.of (fun i l => (c' i)⁻¹ * g i l) i l • e l) =
      fun i => ((c' i)⁻¹ * (c i)⁻¹) • (c i • ∑ l, g i l • e l) := by
    funext i
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one, Finset.smul_sum]
    simp only [Matrix.of_apply, smul_smul]
  rw [hf]
  refine MatrixLinearNs1310.mvpolyPolyDegDef h_step_hyp_2712 fun i => ?_
  rw [map_mul, Valuation.map_inv, Valuation.map_inv, core_arithmetic_eq_lem_15176 i, inv_inv]
  exact mul_inv_cancel₀ ((b.1.ne_zero_iff).mpr (hc0 i))

theorem WittSubspaceNs60.matrixDef_10 {N : CoreArithmeticNs172 L t} {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {e : Fin r → V} (log_height_finrank_le_lem_62 : WittSubspaceNs60 N ν e)
    {H : Matrix (Fin r) (Fin r) Ω} (hH : ∀ i l, H i l ∈ N.1) : WittSubspaceNs60 N ν fun i => ∑ l, H i l • e l := by
  intro γ b b' hm a
  rw [sum_eq_of_matrix_lem_170, sum_eq_of_matrix_lem_170, log_height_finrank_le_lem_62 γ b b' hm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  congr 1
  exact γ.commutes ⟨H i l, hH i l⟩

theorem sum_mem_of_lin_indep_matrix_lem (N : CoreArithmeticNs172 L t) {e : Fin r → V} {H : Matrix (Fin r) (Fin r) Ω}
    (hH : ∀ i l, H i l ∈ N.1) (hli : LinearIndependent Ω fun i => ∑ l, H i l • e l) {v : V}
    (core_arithmetic_eq_lem_15176 : v ∈ linear_recurrence_le_lem N e) : ∃ a : Fin r → Ω, (∀ i, a i ∈ N.1) ∧ v = ∑ i, a i • ∑ l, H i l • e l := by
  obtain ⟨g, hg, rfl⟩ := core_arithmetic_eq_lem_15176
  let φ : N.1 →+* Ω := N.1.val.toRingHom
  let ConvexMeasureNs2026 : Matrix (Fin r) (Fin r) N.1 := Matrix.of fun i l => ⟨H i l, hH i l⟩
  have mvpoly_poly_coeff_eq_lem_106 : ConvexMeasureNs2026.map φ = H := by
    ext i l
    rfl
  have diff_det_eq_of_matrix_lem_6 : H.det ≠ 0 := by
    intro h
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply hx0
    funext i
    refine Fintype.linearIndependent_iff.mp hli x ?_ i
    rw [sum_eq_of_matrix_lem_170]
    refine Finset.sum_eq_zero fun l _ => ?_
    have := congrFun hx l
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    rw [this, zero_smul]
  have h_det_hyp_40 : ConvexMeasureNs2026.det ≠ 0 := by
    intro h
    apply diff_det_eq_of_matrix_lem_6
    rw [← mvpoly_poly_coeff_eq_lem_106]
    have := RingHom.map_det φ ConvexMeasureNs2026
    rw [h, map_zero] at this
    exact this.symm
  let G : Matrix (Fin r) (Fin r) Ω := ConvexMeasureNs2026⁻¹.map φ
  have hGH : G * H = 1 := by
    rw [← mvpoly_poly_coeff_eq_lem_106, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h_det_hyp_40)]
    exact Matrix.map_one φ (map_zero φ) (map_one φ)
  refine ⟨fun i => ∑ l, g l * G l i, fun i => sum_mem fun l _ => mul_mem (hg l) (ConvexMeasureNs2026⁻¹ l i).2, ?_⟩
  rw [sum_eq_of_matrix_lem_170]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have hm : ∑ i, (∑ l, g l * G l i) * H i m = ∑ l, g l * (G * H) l m := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hm, hGH]
  simp [Matrix.one_apply]

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs448
