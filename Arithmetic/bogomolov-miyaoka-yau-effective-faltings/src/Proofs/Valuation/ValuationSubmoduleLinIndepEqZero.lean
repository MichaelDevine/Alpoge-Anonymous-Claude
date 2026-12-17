import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.AuxNs5801

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {n : ℕ}

theorem eq_zero_of_valuation_submodule_lem {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e : Fin n → V} (h : AuxNs3290 b ν e) {v : V}
    (aux_sym_6589 : v ∈ Submodule.span Ω (Set.range e)) (h0 : ν v = 0) : v = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp aux_sym_6589
  rw [h] at h0
  have ha : ∀ i, a i = 0 := fun i => by
    have hle : b (a i) ≤ Finset.univ.sup fun j => b (a j) :=
      Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
    rw [h0] at hle
    exact (Valuation.zero_iff b).mp (le_antisymm hle (by positivity))
  simp [ha]

theorem lt_of_valuation_submodule_lem {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (h : AuxNs420 b ν W) {v : V}
    (aux_sym_6589 : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, hs, he⟩ := h
  exact pos_iff_ne_zero.mpr fun hz => h0 (eq_zero_of_valuation_submodule_lem he (hs ▸ aux_sym_6589) hz)

theorem eq_of_sum_lem_24 {e : Fin n → V} (he : LinearIndependent Ω e) {a a' : Fin n → Ω}
    (h : ∑ i, a i • e i = ∑ i, a' i • e i) : a = a' := by
  have h0 := Fintype.linearIndependent_iff.mp he (a - a')
    (by simp [sub_smul, Finset.sum_sub_distrib, h])
  funext i
  exact sub_eq_zero.mp (h0 i)

theorem sum_le_of_valuation_submodule_lem {G : Type} [FunLike G Ω Ω] [RingHomClass G Ω Ω] {b b' : Valuation Ω ℝ≥0} (γ : G)
    (hb : ∀ x, b' x = b (γ x)) {e : Fin n → V} (he : LinearIndependent Ω e) {A A' : Set V}
    (hA' : A' ⊆ Submodule.span Ω (Set.range e))
    (aux_sym_5060 : ∀ a : Fin n → Ω, ∑ i, a i • e i ∈ A' → ∑ i, γ (a i) • e i ∈ A) (a : Fin n → Ω)
    (aux_sym_6589 : ∑ i, a i • e i ∈ Submodule.span Ω A') :
    aux_sym_156 b A (∑ i, γ (a i) • e i) ≤ aux_sym_156 b' A' (∑ i, a i • e i) := by
  obtain ⟨m, c, q, hq⟩ := Submodule.mem_span_set'.mp aux_sym_6589
  unfold aux_sym_156
  refine le_csInf ⟨Finset.univ.sup fun k => b' (c k), m, c, fun k => q k, fun k => (q k).2,
    fun k => Finset.le_sup (f := fun k => b' (c k)) (Finset.mem_univ k), hq.symm⟩ ?_
  rintro s ⟨m, c, q, h_step_290, hcs, hsum⟩
  have hd : ∀ k, ∃ d : Fin n → Ω, q k = ∑ i, d i • e i := fun k => by
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hA' (h_step_290 k))
    exact ⟨d, hd.symm⟩
  choose d hd using hd
  have ha : a = fun i => ∑ k, c k * d k i := by
    apply eq_of_sum_lem_24 he
    rw [hsum]
    simp_rw [hd, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine csInf_le (OrderBot.bddBelow _) ⟨m, fun k => γ (c k), fun k => ∑ i, γ (d k i) • e i,
    fun k => aux_sym_5060 (d k) (hd k ▸ h_step_290 k), fun k => by rw [← hb]; exact hcs k, ?_⟩
  rw [ha]
  simp_rw [map_sum, map_mul, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end aux_sym_5167.AuxNs6291.Pair.AuxNs5801
