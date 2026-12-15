import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs2432

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {n : ℕ}

theorem matrix_linear_eq_zero_of_submodule_lem_32 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e : Fin n → V} (h : MatrixLinearNs1310 b ν e) {v : V}
    (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span Ω (Set.range e)) (h0 : ν v = 0) : v = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp core_arithmetic_eq_lem_15176
  rw [h] at h0
  have ha : ∀ i, a i = 0 := fun i => by
    have hle : b (a i) ≤ Finset.univ.sup fun j => b (a j) :=
      Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
    rw [h0] at hle
    exact (Valuation.zero_iff b).mp (le_antisymm hle (by positivity))
  simp [ha]

theorem matrix_linear_lt_of_submodule_lem_2 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (h : AbelianHeightsNs22 b ν W) {v : V}
    (core_arithmetic_eq_lem_15176 : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, hs, he⟩ := h
  exact pos_iff_ne_zero.mpr fun hz => h0 (matrix_linear_eq_zero_of_submodule_lem_32 he (hs ▸ core_arithmetic_eq_lem_15176) hz)

theorem matrix_linear_eq_of_lin_indep_sum_lem_8 {e : Fin n → V} (he : LinearIndependent Ω e) {a a' : Fin n → Ω}
    (h : ∑ i, a i • e i = ∑ i, a' i • e i) : a = a' := by
  have h0 := Fintype.linearIndependent_iff.mp he (a - a')
    (by simp [sub_smul, Finset.sum_sub_distrib, h])
  funext i
  exact sub_eq_zero.mp (h0 i)

theorem sum_le_of_lin_indep_submodule_lem {G : Type} [FunLike G Ω Ω] [RingHomClass G Ω Ω] {b b' : Valuation Ω ℝ≥0} (γ : G)
    (hb : ∀ x, b' x = b (γ x)) {e : Fin n → V} (he : LinearIndependent Ω e) {A A' : Set V}
    (hA' : A' ⊆ Submodule.span Ω (Set.range e))
    (mvpoly_poly_coeff_eq_lem_106 : ∀ a : Fin n → Ω, ∑ i, a i • e i ∈ A' → ∑ i, γ (a i) • e i ∈ A) (a : Fin n → Ω)
    (core_arithmetic_eq_lem_15176 : ∑ i, a i • e i ∈ Submodule.span Ω A') :
    expDef_2 b A (∑ i, γ (a i) • e i) ≤ expDef_2 b' A' (∑ i, a i • e i) := by
  obtain ⟨m, c, q, hq⟩ := Submodule.mem_span_set'.mp core_arithmetic_eq_lem_15176
  unfold expDef_2
  refine le_csInf ⟨Finset.univ.sup fun k => b' (c k), m, c, fun k => q k, fun k => (q k).2,
    fun k => Finset.le_sup (f := fun k => b' (c k)) (Finset.mem_univ k), hq.symm⟩ ?_
  rintro s ⟨m, c, q, h_mem_hyp_18, hcs, hsum⟩
  have hd : ∀ k, ∃ d : Fin n → Ω, q k = ∑ i, d i • e i := fun k => by
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hA' (h_mem_hyp_18 k))
    exact ⟨d, hd.symm⟩
  choose d hd using hd
  have ha : a = fun i => ∑ k, c k * d k i := by
    apply matrix_linear_eq_of_lin_indep_sum_lem_8 he
    rw [hsum]
    simp_rw [hd, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine csInf_le (OrderBot.bddBelow _) ⟨m, fun k => γ (c k), fun k => ∑ i, γ (d k i) • e i,
    fun k => mvpoly_poly_coeff_eq_lem_106 (d k) (hd k ▸ h_mem_hyp_18 k), fun k => by rw [← hb]; exact hcs k, ?_⟩
  rw [ha]
  simp_rw [map_sum, map_mul, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs2432
