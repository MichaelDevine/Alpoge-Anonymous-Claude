import Proofs.MatrixLinear.MatrixLinearNs1040RegularMatrixLinear362
import Proofs.MatrixLinear.MatrixLinearNs1040MatrixLinearEq

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {Y : ArtinGaloisNs80 k K}
  {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)} (ψ : primeDef_240 Y b q →+* ℂ)
  {AbelianHeightsNs490 : Fin n → Derivation k K K} {z : Fin n → K}

theorem sum_eq_lem_358 (prop_fld_2140 : ∀ m, ∀ w ∈ Y.localRing b q, AbelianHeightsNs490 m w ∈ Y.localRing b q) (c : Fin n → ℂ)
    {u w : K} (hu : u ∈ Y.localRing b q) (hw : w ∈ Y.localRing b q) :
    ∑ m, c m * matrixLinearDef_568 ψ (AbelianHeightsNs490 m (u * w)) =
      matrixLinearDef_568 ψ u * ∑ m, c m * matrixLinearDef_568 ψ (AbelianHeightsNs490 m w) +
        matrixLinearDef_568 ψ w * ∑ m, c m * matrixLinearDef_568 ψ (AbelianHeightsNs490 m u) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    matrix_linear_eq_lem_13364 ψ (matrix_linear_mem_lem_2468 hu (prop_fld_2140 m w hw)) (matrix_linear_mem_lem_2468 hw (prop_fld_2140 m u hu)),
    matrix_linear_eq_lem_10146 ψ hu (prop_fld_2140 m w hw), matrix_linear_eq_lem_10146 ψ hw (prop_fld_2140 m u hu)]
  ring

theorem lin_indep_eq_of_ideal_lem_6
    (hunit : ∀ t : Y.artin_galois_eq_lem_7100 b, t ∉ q.asIdeal → matrixLinearDef_568 ψ t ≠ 0)
    (hDz : ∀ m i, AbelianHeightsNs490 m (z i) = if i = m then 1 else 0)
    (prop_fld_2140 : ∀ m, ∀ w ∈ Y.localRing b q, AbelianHeightsNs490 m w ∈ Y.localRing b q)
    (hz : ∀ i, z i ∈ Y.localRing b q) :
    LinearIndependent ℂ (fun m : Fin n => fun l : Fin (Y.M + 1) =>
      matrixLinearDef_568 ψ (AbelianHeightsNs490 m (Y.x l / Y.x b))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hgen : ∀ l, ∑ m, c m * matrixLinearDef_568 ψ (AbelianHeightsNs490 m (Y.x l / Y.x b)) = 0 := by
    intro l
    have := congrFun hc l
    simpa [Finset.sum_apply] using this
  have h_step_hyp_260 : ∀ w ∈ Y.artin_galois_eq_lem_7100 b, ∑ m, c m * matrixLinearDef_568 ψ (AbelianHeightsNs490 m w) = 0 := by
    intro w hw
    change w ∈ Algebra.adjoin k _ at hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      exact hgen l
    | algebraMap r => simp [Derivation.map_algebraMap, sum_eq_zero_lem_230]
    | add u w hu hw h_eq_hyp_8570 h_step_hyp_48786 =>
      have hu' := schemes_curves_mem_of_prime_lem_6 Y b q hu
      have hw' := schemes_curves_mem_of_prime_lem_6 Y b q hw
      simp only [map_add, matrix_linear_eq_lem_13364 ψ (prop_fld_2140 _ u hu') (prop_fld_2140 _ w hw'), mul_add,
        Finset.sum_add_distrib, h_eq_hyp_8570, h_step_hyp_48786, add_zero]
    | mul u w hu hw h_eq_hyp_8570 h_step_hyp_48786 =>
      rw [sum_eq_lem_358 ψ prop_fld_2140 c (schemes_curves_mem_of_prime_lem_6 Y b q hu)
        (schemes_curves_mem_of_prime_lem_6 Y b q hw), h_eq_hyp_8570, h_step_hyp_48786, mul_zero, mul_zero, add_zero]
  have hloc : ∀ w ∈ Y.localRing b q, ∑ m, c m * matrixLinearDef_568 ψ (AbelianHeightsNs490 m w) = 0 := by
    intro w hw
    obtain ⟨t, polynomial_rings_le_lem_1402, h_step_hyp_57022⟩ := id hw
    have h1 := h_step_hyp_260 _ h_step_hyp_57022
    have h2 := h_step_hyp_260 _ t.2
    rw [sum_eq_lem_358 ψ prop_fld_2140 c (schemes_curves_mem_of_prime_lem_6 Y b q t.2) hw, h2, mul_zero,
      add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hunit t polynomial_rings_le_lem_1402)
  have := hloc _ (hz i)
  simp only [hDz, apply_ite (matrixLinearDef_568 ψ), matrix_linear_eq_zero_lem_1074, sum_eq_zero_lem_230, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  exact this

theorem prod_iff_lem_14 {a : Fin n → ℕ} (hz : ∀ i, z i ∈ Y.localRing b q) :
    (∀ m, matrixLinearDef_568 ψ (logDef_18 z a m) ≠ 0) ↔ matrixLinearDef_568 ψ (∏ i, z i ^ a i) ≠ 0 := by
  rw [prod_mem_lem_70 ψ _ fun i _ => matrix_linear_mem_lem_1480 (hz i) (a i), Finset.prod_ne_zero_iff]
  refine forall_congr' fun m => ?_
  rw [matrix_linear_eq_lem_2894 ψ (hz m)]
  simp only [Finset.mem_univ, true_implies, logDef_18]
  by_cases h : a m = 0
  · simp [h, matrix_linear_eq_zero_lem_1074]
  · simp only [Nat.pos_of_ne_zero h, ite_true]
    exact (pow_ne_zero_iff h).symm

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040
