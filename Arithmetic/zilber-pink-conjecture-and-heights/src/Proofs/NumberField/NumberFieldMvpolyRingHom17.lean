import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe33
set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718.AuxNs4730
open MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_5162 AuxNs924 NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem complex_of_ring_hom_card_lem (aux_sym_1733 : K.auxDef_5996) {B : Type} [CommRing B] {f : σ → B} {υ : τ → B} (b : aux_sym_6058 R) (r : Fintype.card σ ≤ R) (z : C.aux_sym_5771 R υ)
    (e : ∀ l, C.aux_sym_10005 R υ (f l)) (x : B →+* ℂ) (aux_sym_4494 : {y : B →+* ℂ | y ∘ f = x ∘ f}.Finite) : aux_sym_9152 ℂ (A 2 R) (x ∘ f) (x ∘ υ) := by
  choose P p1 p2 using e
  have k : ∀ x : B →+* ℂ, aux_sym_11009 P (x ∘ f) (x ∘ υ) := fun x => funext fun l =>
    ((congrArg x (p2 l)).trans (comp_aeval_apply υ x.toIntAlgHom (P l)) : x (f l) = aeval (x ∘ υ) (P l))
  have u : ∀ {a a' b}, aux_sym_11009 P a b → aux_sym_11009 P a' b → a = a' := fun h h' => Eq.trans h (Eq.symm h')
  have c : {b : τ → ℂ | (∃ x : B →+* ℂ, b = x ∘ υ) ∧ aux_sym_11009 P (x ∘ f) b}.Countable := ((aux_sym_4494.image fun y : B →+* ℂ => y ∘ υ).subset
    fun b h => h.1.elim fun y e => ⟨y, u (e ▸ k y) h.2, e.symm⟩).countable
  exact ((aux_sym_1733 (σ → ℂ) (τ → ℂ) R b (complex_le_of_card_lem_2 r) (complex_le_of_card_lem_2 z.1) _ (aux_lem_15761 b z.2.2 p1) () (x ∘ f) (x ∘ υ) ⟨⟨x, rfl⟩, k x⟩).2 c).1

theorem aux_sym_8060 (aux_sym_1733 : K.auxDef_5996) : auxDef_2992 := fun _ _ _ _ _ g R _ b r _ _ _ z e x => 
  complex_lem_224 (R := A 2 R) (R' := A 4 R) (complex_of_ring_hom_card_lem aux_sym_1733 b ((Fintype.card_fin _).trans_le r) z e x (aux_sym_347 g _)) (AuxNs924.aux_lem_29977 (k := 2) (l := 4) (by omega) R)
end aux_sym_4729.AuxNs5718.AuxNs4730
