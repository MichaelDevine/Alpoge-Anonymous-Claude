module

public import Proofs.Metric.DistLogSqrt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_5167.E.AuxNs1675
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxStruct315

def aux_sym_2331 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : aux_sym_7815 α),
  x.AuxNs366 (fun a => A.AuxNs457 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ aux_sym_6548 x * (4 + aux_sym_6548 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      aux_decl_247 (A.red P (x.eval f)) (x.eval V) ≤ aux_sym_10681 (fun a => aux_decl_247 (A.red P (f a)) (V a)) x + aux_sym_6548 x * η

theorem aux_lem_29175 (r2 : aux_sym_7689) (aux_sym_1112 : AuxNs358) : aux_sym_2331 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := aux_sym_1112 A d α f D η x hx hη
  exact ⟨B, hB, fun P h_step_55255 V => (r2 A d P α f V x (aux_sym_7815.AuxNs366.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P h_step_55255))⟩

end aux_sym_5167.E.AuxNs1675
