import Proofs.MvPolynomial.MvpolyRingHomAlgHom23

set_option autoImplicit false
namespace aux_sym_10601.W
def aux_sym_2880 : aux_sym_10576 := fun _ K => K = ⊥
def auxDef_12347 : Prop := ∀ (A : aux_sym_10601.A.aux_sym_6599) (W : aux_sym_7815) (O : W.V), aux_sym_270 (auxDef_168 A) O → auxDef_62 (⊥ : W.F) ⊤ → auxDef_1317 (⊥ : W.F) ⊤ → aux_sym_305 O ⊥ ⊤
theorem aux_lem_31697 (aux_sym_5846 : auxDef_12031) (aux_sym_6786 : ∀ A, auxDef_312 aux_sym_2880 (auxDef_168 A)) (aux_sym_1319 : aux_sym_349) (e : auxDef_8263) (aux_sym_6944 : auxDef_12274) (aux_sym_843 : auxDef_4007) (aux_sym_1843 : auxDef_9389) : auxDef_12347 := by
  intro A W O aux_sym_10448 m r
  by_contra n
  obtain ⟨j, q⟩ := ((aux_sym_5846 W ⊥ ⊥ m.1 m.1).2 O aux_sym_10448.1).1.exists
  refine aux_sym_302 (aux_sym_6786 A) aux_sym_1319 e aux_sym_6944 aux_sym_843 aux_sym_1843 W O ⊥ ⊥ ⊤ aux_sym_10448 m ⟨m.1, le_rfl, rfl, fun _ h _ => h⟩ ⟨j, j, q, q, rfl⟩ (fun K k l s => ?_) r
  rcases (bot_le : ⊥ ≤ K).eq_or_lt with rfl | lt
  · exact n s
  · exact m.2.2.2 K k lt l
end aux_sym_10601.W
