import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicLe
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe4
import Proofs.NumberField.NumberFieldTraceFinrank2
set_option autoImplicit false

open aux_sym_3085.P.AuxNs3045 in
theorem aux_sym_3085.P.aux_sym_9921 : aux_sym_3085.auxDef_10099 := by
  intro k Ω _ h0
  refine aux_decl_21 (I := fun p s => ∃ v, aux_sym_3085.Ab p v ∧ ∀ z, v z ≤ 1 → v (s z - z) < 1) (fun K _ _ => aux_sym_8266.F.AuxNs1267.finrank_le_of_prime_lem) (fun L _ p hp d => ?_) k h0
    fun s P l h => ⟨P, l, fun p m => (h p m).elim fun s' a => a.1.elim fun v b => ⟨v, s', b.1, b.2, a.2⟩⟩
  obtain ⟨_, b⟩ := aux_decl_417
  have := Fact.mk hp
  by_contra n
  refine AuxNs5712.of_prime_lem_75 (K := ⊥) (by rw [b]; exact hp.not_dvd_one) (fun w m g a => by_contra fun o => ?_) d
  obtain ⟨E, a⟩ := a
  obtain ⟨v, v1, v2, v3⟩ := aux_sym_734 hp E.e (by simpa using (E.above _).1 m)
  exact n ⟨g.1, ⟨v, ⟨hp, v1, v2⟩, fun z l => by
    rw [v3] at l ⊢
    simpa only [pow_one] using a z l⟩, o⟩
