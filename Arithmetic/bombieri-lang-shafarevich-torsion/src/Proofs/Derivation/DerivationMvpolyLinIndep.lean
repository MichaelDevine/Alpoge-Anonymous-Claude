import Proofs.Derivation.DerivationMvpolySubmodule3
import Proofs.Matrix.MatrixFinrankSubmoduleEq2

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {Y : AuxNs400 k K}
  {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.aux_sym_7565 b)} (ψ : subringDef_35 Y b q →+* ℂ)
  {aux_sym_9049 : Fin n → Derivation k K K} {z : Fin n → K}

theorem sum_of_complex_lem_3 (aux_sym_9857 : ∀ m, ∀ w ∈ Y.aux_sym_5398 b q, aux_sym_9049 m w ∈ Y.aux_sym_5398 b q) (c : Fin n → ℂ)
    {u w : K} (hu : u ∈ Y.aux_sym_5398 b q) (hw : w ∈ Y.aux_sym_5398 b q) :
    ∑ m, c m * ringHomComplexDef_21 ψ (aux_sym_9049 m (u * w)) =
      ringHomComplexDef_21 ψ u * ∑ m, c m * ringHomComplexDef_21 ψ (aux_sym_9049 m w) +
        ringHomComplexDef_21 ψ w * ∑ m, c m * ringHomComplexDef_21 ψ (aux_sym_9049 m u) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    aux_eq_lem_15834 ψ (aux_mem_lem_2430 hu (aux_sym_9857 m w hw)) (aux_mem_lem_2430 hw (aux_sym_9857 m u hu)),
    aux_eq_lem_11965 ψ hu (aux_sym_9857 m w hw), aux_eq_lem_11965 ψ hw (aux_sym_9857 m u hu)]
  ring

theorem lin_indep_complex_lem_8
    (hunit : ∀ t : Y.aux_sym_7565 b, t ∉ q.asIdeal → ringHomComplexDef_21 ψ t ≠ 0)
    (hDz : ∀ m i, aux_sym_9049 m (z i) = if i = m then 1 else 0)
    (aux_sym_9857 : ∀ m, ∀ w ∈ Y.aux_sym_5398 b q, aux_sym_9049 m w ∈ Y.aux_sym_5398 b q)
    (hz : ∀ i, z i ∈ Y.aux_sym_5398 b q) :
    LinearIndependent ℂ (fun m : Fin n => fun l : Fin (Y.M + 1) =>
      ringHomComplexDef_21 ψ (aux_sym_9049 m (Y.x l / Y.x b))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hgen : ∀ l, ∑ m, c m * ringHomComplexDef_21 ψ (aux_sym_9049 m (Y.x l / Y.x b)) = 0 := by
    intro l
    have := congrFun hc l
    simpa [Finset.sum_apply] using this
  have h_step_206 : ∀ w ∈ Y.aux_sym_7565 b, ∑ m, c m * ringHomComplexDef_21 ψ (aux_sym_9049 m w) = 0 := by
    intro w hw
    change w ∈ Algebra.adjoin k _ at hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      exact hgen l
    | algebraMap r => simp [Derivation.map_algebraMap, aux_eq_zero_lem_1777]
    | add u w hu hw h_step_48999 h_step_43178 =>
      have hu' := aux_mem_lem_524 Y b q hu
      have hw' := aux_mem_lem_524 Y b q hw
      simp only [map_add, aux_eq_lem_15834 ψ (aux_sym_9857 _ u hu') (aux_sym_9857 _ w hw'), mul_add,
        Finset.sum_add_distrib, h_step_48999, h_step_43178, add_zero]
    | mul u w hu hw h_step_48999 h_step_43178 =>
      rw [sum_of_complex_lem_3 ψ aux_sym_9857 c (aux_mem_lem_524 Y b q hu)
        (aux_mem_lem_524 Y b q hw), h_step_48999, h_step_43178, mul_zero, mul_zero, add_zero]
  have hloc : ∀ w ∈ Y.aux_sym_5398 b q, ∑ m, c m * ringHomComplexDef_21 ψ (aux_sym_9049 m w) = 0 := by
    intro w hw
    obtain ⟨t, aux_sym_8012, h_step_50472⟩ := id hw
    have h1 := h_step_206 _ h_step_50472
    have h2 := h_step_206 _ t.2
    rw [sum_of_complex_lem_3 ψ aux_sym_9857 c (aux_mem_lem_524 Y b q t.2) hw, h2, mul_zero,
      add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hunit t aux_sym_8012)
  have := hloc _ (hz i)
  simp only [hDz, apply_ite (ringHomComplexDef_21 ψ), aux_eq_lem_10472, aux_eq_zero_lem_1777, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  exact this

theorem prod_iff_lem_3 {a : Fin n → ℕ} (hz : ∀ i, z i ∈ Y.aux_sym_5398 b q) :
    (∀ m, ringHomComplexDef_21 ψ (aux_sym_1565 z a m) ≠ 0) ↔ ringHomComplexDef_21 ψ (∏ i, z i ^ a i) ≠ 0 := by
  rw [prod_eq_of_finset_lem_7 ψ _ fun i _ => aux_mem_lem_1472 (hz i) (a i), Finset.prod_ne_zero_iff]
  refine forall_congr' fun m => ?_
  rw [aux_eq_lem_3556 ψ (hz m)]
  simp only [Finset.mem_univ, true_implies, aux_sym_1565]
  by_cases h : a m = 0
  · simp [h, aux_eq_lem_10472]
  · simp only [Nat.pos_of_ne_zero h, ite_true]
    exact (pow_ne_zero_iff h).symm

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712
