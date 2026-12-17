import Proofs.Topology.ZmodFilterDistDefs2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5582.AuxNs1686
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

private theorem aux_le_lem_8232 {J : ℝ} (aux_sym_5952 : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ aux_sym_4781.primeFinsetDef_10 J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem aux_lem_21140 : zmodDistNnrealDef_6 := by
  intro A d n W P hP
  have aux_sym_5952 : (0 : ℝ) ≤ W.J := by linarith [W.aux_sym_9862.fld_979]
  obtain ⟨h, h'⟩ := aux_le_lem_8232 aux_sym_5952 hP
  obtain ⟨𝒥, h_step_6528, -⟩ := W.aux_sym_7346.aux_sym_5969
  have eq := (h_step_6528 P h h').2
  have B := W.aux_sym_5309 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact sum_mem_of_nnreal_lem_2 (𝒥 P h h') (aux_sym_7722 W.b W.t) (aux_lem_23256 W.aux_sym_7346.aux_sym_9646) fun x hx =>
      ⟨(W.aux_sym_7346.mem x hx).1, (W.aux_sym_7346.mem x hx).2.trans (by exact_mod_cast aux_le_lem_9632)⟩
  · refine (B.aux_sym_3679 E a hE).trans (le_of_eq ?_)
    simp only [AuxNs1686.auxDef_10428]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end aux_sym_5167.E.AuxNs5582.AuxNs1686
