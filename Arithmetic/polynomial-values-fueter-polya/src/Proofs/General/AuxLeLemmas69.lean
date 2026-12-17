module

public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.NumberField.NumberFieldMvpolyMatrix81

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open AuxNs2565 aux_sym_5167.V.AuxNs417

private theorem aux_le_lem_5447 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have aux_sym_8526 : id ≤ G := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2)).le.trans (hG.1.2 c) |>.trans' (by simp)
  calc G b ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le aux_sym_8526 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := hG.2 b

theorem aux_lem_26505 : AuxNs5556 := by
  intro aux_sym_10934 G G' hG hN n σ ν B _ _ _ _ _ _ β ρ hcard h_step_41736 F _ _ x v h0 aux_sym_6395 h_step_35907 htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (h_step_41736 i).1 }
  have hS : S.AuxNs203 (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    aux_sym_10934 S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hG.1.2 n))
      (fun _ => by positivity) fun lead hlead => hN S lead n hlead hcard h_step_41736
  exact hS.mono (C' := fun d => (G' (n + d) : ℝ)) (aux_le_lem_5447 hG n)
    (fun d => by exact_mod_cast aux_le_lem_5447 hG (n + d)) F x v ⟨h0, aux_sym_6395, h_step_35907, htan⟩

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
