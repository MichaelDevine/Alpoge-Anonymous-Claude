import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix3
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankIff

namespace AuxNs4304

open SchemeGaloisNs

section
variable {X : Type} (T : X → X → Bool)

def aux_decl_403 (l : List X) : List X := l.foldr (fun x k => bif k.any (T x) then k else x :: k) []

theorem eq_of_list_lem_11 (l : List X) : (aux_decl_403 T l).Sublist l ∧ ((aux_decl_403 T l).Pairwise fun x y => T x y = false) ∧
    ∀ x ∈ l, x ∈ aux_decl_403 T l ∨ ∃ y ∈ aux_decl_403 T l, T x y = true := by
  induction l with
  | nil => simp [aux_decl_403]
  | cons a l ih =>
    have e : aux_decl_403 T (a :: l) = bif (aux_decl_403 T l).any (T a) then aux_decl_403 T l else a :: aux_decl_403 T l := rfl
    cases h : (aux_decl_403 T l).any (T a)
    · rw [e, h, Bool.cond_false]
      refine ⟨ih.1.cons_cons a, .cons (by simpa using h) ih.2.1, List.forall_mem_cons.2 ⟨.inl (.head _), fun x m => ?_⟩⟩
      exact (ih.2.2 x m).imp (.tail _) fun ⟨y, p, q⟩ => ⟨y, .tail _ p, q⟩
    · rw [e, h, Bool.cond_true]
      exact ⟨ih.1.cons a, ih.2.1, List.forall_mem_cons.2 ⟨.inr (by simpa using h), ih.2.2⟩⟩

private theorem computable_of_list_lem_32 {α : Type} [Primcodable α] [Primcodable X] {t : α → X → Bool} {l : α → List X}
    (ht : Computable fun x : α × X => t x.1 x.2) (hl : Computable l) : Computable fun a => (l a).any (t a) := by
  have c : Computable fun x : α × X × Bool => t x.1 x.2.1 :=
    ht.comp (g := fun x : α × X × Bool => (x.1, x.2.1)) (Computable.fst.pair (aux_sym_9224.aux_sym_7783.aux_decl_90 .snd))
  refine (aux_sym_9224.aux_sym_7783.foldr hl (h := fun a y b => bif t a y then true else b) (s := fun _ => false)
    (aux_sym_9224.aux_sym_7783.aux_decl_449 c (.const true) (aux_sym_9224.aux_sym_7783.snd .snd)) (.const false)).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons y k ih => rw [List.foldr_cons, ih, List.any_cons]; cases t a y <;> rfl

theorem computable_of_list_lem_11 {α : Type} [Primcodable α] [Primcodable X] {T : α → X → X → Bool} {l : α → List X}
    (hT : Computable fun x : α × X × X => T x.1 x.2.1 x.2.2) (hl : Computable l) :
    Computable fun a => aux_decl_403 (T a) (l a) := by
  have k : Computable fun x : α × X × List X => x.2.2 := aux_sym_9224.aux_sym_7783.snd .snd
  have g : Computable fun x : (α × X × List X) × X => (x.1.1, x.1.2.1, x.2) :=
    (aux_sym_9224.aux_sym_7783.aux_decl_90 .fst).pair ((aux_sym_9224.aux_sym_7783.aux_decl_90 (aux_sym_9224.aux_sym_7783.snd .fst)).pair .snd)
  have d := computable_of_list_lem_32 (t := fun (x : α × X × List X) y => T x.1 x.2.1 y) ((hT.comp g).of_eq fun _ => rfl) k
  have c : Computable fun x : α × X × List X => x.2.1 :: x.2.2 := Computable.list_cons.comp (aux_sym_9224.aux_sym_7783.aux_decl_90 .snd) k
  exact (aux_sym_9224.aux_sym_7783.foldr hl (h := fun a x k => bif k.any (T a x) then k else x :: k) (s := fun _ => [])
    (aux_sym_9224.aux_sym_7783.aux_decl_449 d k c) (.const [])).of_eq fun _ => rfl

end

open private AuxNs6103.aux_sym_254 AuxNs6103.iff_of_scheme_lem_21 from Proofs.Scheme.SchemeNumberFieldMatrixEq2 in
open CategoryTheory in
theorem AuxNs5676.aux_lem_7345 {K : AuxStruct297} {x : listDef_93} {A B : AuxNs4256 K} (h : AuxNs5676 x B) (i : AuxNs6453 A B) :
    AuxNs5676 x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : AuxStruct92 A, (φ P).aux_decl_92 = P.aux_decl_92 ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, AuxNs6103.aux_sym_254 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AuxNs6103.iff_of_scheme_lem_21 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (AuxNs6103.iff_of_scheme_lem_21 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (AuxNs6103.iff_of_scheme_lem_21 c f _ y).2 ?_⟩
    have : P.aux_decl_92 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end AuxNs4304
