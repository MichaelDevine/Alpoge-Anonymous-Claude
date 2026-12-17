import Proofs.Topology.PrimeFilterLogDefs

open scoped NNReal
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

def zmodDistNnrealDef_7 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs3457 d n),
  ∀ P ∈ primeFinsetDef_10 W.scale,
  ZmodDistNnrealStruct (W.aux_sym_5969 P) (aux_sym_10288 W.scale W.logFinsetDef_4) (aux_sym_4666 W.scale W.logFinsetDef_4)
    (aux_sym_7722 W.fld_506 W.scale) ∧
  AuxNs4096.AuxNs124 (W.fld_1627 P) (AuxNs4096.finsetSumDef_40 (aux_sym_36 W.scale) W.logFinsetDef_4) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (a : σ × Fin n → ℝ≥0), AuxNs2909 (fun ω α => E α ω) →
    dist (W.fld_1627 P E a) (W.aux_sym_5969 P E a) ≤ W.aux_sym_2535 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), AuxNs2909 (fun ω α => E α ω) →
    W.aux_sym_5969 P (fun α ω => β α * E α ω) a = W.aux_sym_5969 P E a

theorem aux_lem_25413 : zmodDistNnrealDef_7 := by
  intro A d n W P hP
  have hP' := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  have h₀ : (0 : ℝ) ≤ 2 * W.scale ^ 10 := by positivity
  have hlo : W.scale ^ 10 ≤ (P : ℕ) := Nat.ceil_le.1 hP'.1
  have hhi : ((P : ℕ) : ℝ) ≤ 2 * W.scale ^ 10 := (Nat.le_floor_iff h₀).1 hP'.2
  obtain ⟨𝒥, h_step_6528, -⟩ := W.aux_sym_7346.aux_sym_5969
  have h_step_41141 := (h_step_6528 P hlo hhi).2
  have h_step_50268 := W.aux_sym_5309 P hlo hhi
  refine ⟨?_, h_step_50268.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [h_step_41141]
    exact sum_mem_of_nnreal_lem_2 _ _ (aux_lem_23256 W.aux_sym_7346.aux_sym_9646) fun x hx =>
      ⟨(W.aux_sym_7346.mem x hx).1, (W.aux_sym_7346.mem x hx).2.trans aux_le_lem_9632⟩
  · refine (h_step_50268.aux_sym_3679 E a hE).trans_eq ?_
    rw [AuxNs3457.aux_sym_2535]
    push_cast
    ring
  · rw [h_step_41141]
    exact (𝒥 P hlo hhi).unit E _ β hE

end aux_sym_4781
