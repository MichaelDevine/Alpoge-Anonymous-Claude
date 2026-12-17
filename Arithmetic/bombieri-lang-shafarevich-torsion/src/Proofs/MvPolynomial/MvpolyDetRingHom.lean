import Proofs.General.AuxDefs6
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleNeZero

set_option autoImplicit false

open MvPolynomial

namespace aux_sym_7646

theorem aux_lem_7831 : AuxStruct206 → algHomDef_56 := by
  intro aux_sym_6199 s N n d a b A E _ _ _ _ _ _ F mu
  obtain ⟨⟨e, -, he⟩, tb⟩ := aux_sym_6199.aux_sym_6351 s N d
  have aux_sym_5862 : ∀ (L : Type) [Field L] (φ : A →+* L), aux_sym_6351 d (map φ F) = aux_sym_10091 φ (aux_sym_6351 d F) := fun L _ φ => funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [he, aux_sym_10091, coeff_map, coeff_map, he]
  have ms := (aux_sym_6199.aux_sym_6299 s N A F).2.2.2.2.2.1
  have dt : ∀ (L : Type) [Field L] (φ : A →+* L) I, (aux_decl_537 I (map φ F)).det = φ (aux_decl_537 I F).det := fun L _ φ I => by
    rw [(ms L φ).2.2.1, φ.map_det]
    rfl
  obtain ⟨u₁, n₁, h₁⟩ := aux_sym_5200.aux_sym_144 F (fun π : Equiv.Perm (Fin (s + 1)) => Prod.map π id) fun π => Equiv.Perm.sign π
  obtain ⟨aux_sym_2424, n₂, h₂⟩ := aux_sym_5200.aux_decl_128 E (aux_sym_6351 d F)
  obtain ⟨u₃, n₃, h₃⟩ := aux_sym_6199.fld_925 N n d a b A E _ (aux_sym_6351 d F) (tb A F mu).1
  refine ⟨u₁ * aux_sym_2424 * u₃, mul_ne_zero (mul_ne_zero n₁ n₂) n₃, fun L _ φ u0 h => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at u0
  have r := h.rank
  have c := h.nice
  rw [aux_sym_5862] at r c
  refine ⟨h.pos, (map_ne_zero_iff _ (map_injective _ (IsFractionRing.injective A E))).2 fun z => h.ne (by rw [z, map_zero]),
    (ms E _).2.2.2.2 d mu, h₁ L φ u0.1.1 h.alt E _, ?_, ?_, h.trans.imp fun I hI => ?_⟩
  · rw [aux_sym_5862]
    exact (h₂ L φ u0.1.2).trans r
  · rw [aux_sym_5862]
    exact h₃ L φ u0.2 c
  · rw [dt] at hI ⊢
    exact (map_ne_zero_iff _ (IsFractionRing.injective A E)).2 fun z => hI (by rw [z, map_zero])

end aux_sym_7646
