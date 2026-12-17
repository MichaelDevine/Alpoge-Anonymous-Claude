module
public import Proofs.WittVector.WittMvpolyPrime12

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

theorem aux_lem_8447 : auxDef_10221 := by
  intro hInv aux_sym_9300 h_step_37681 p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (wittDef_19 p K n (β := β) den).coeff j ∈
      submoduleDef_45 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (aux_sym_9300 p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have aux_sym_5944 := fun j hj => (hInv p K n (α ⊕ β) 1 c (wittDef_19 p K n (β := β) den) hD j hj).2
  exact h_step_37681 p K n (α ⊕ β) β (rel p K n den num) l (-wittPrimeFinsetDef_7 n (wittDef_19 p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) aux_sym_5944 j hj

end aux_sym_5167.aux_sym_10678.AuxNs2322
