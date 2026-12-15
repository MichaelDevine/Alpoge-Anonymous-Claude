import Proofs.ArtinGalois.CoreArithmeticNs2522FinrankNeZero
import Proofs.ArtinGalois.CoreArithmeticNs2522NormIff38

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4

section
variable {X : Type} (T : X → X → Bool)

def core_arithmetic_exists_lem_36 (l : List X) : List X := l.foldr (fun x k => bif k.any (T x) then k else x :: k) []

theorem core_arithmetic_exists_lem_86 (l : List X) : (core_arithmetic_exists_lem_36 T l).Sublist l ∧ ((core_arithmetic_exists_lem_36 T l).Pairwise fun x y => T x y = false) ∧
    ∀ x ∈ l, x ∈ core_arithmetic_exists_lem_36 T l ∨ ∃ y ∈ core_arithmetic_exists_lem_36 T l, T x y = true := by
  induction l with
  | nil => simp [core_arithmetic_exists_lem_36]
  | cons a l ih =>
    have e : core_arithmetic_exists_lem_36 T (a :: l) = bif (core_arithmetic_exists_lem_36 T l).any (T a) then core_arithmetic_exists_lem_36 T l else a :: core_arithmetic_exists_lem_36 T l := rfl
    cases h : (core_arithmetic_exists_lem_36 T l).any (T a)
    · rw [e, h, Bool.cond_false]
      refine ⟨ih.1.cons_cons a, .cons (by simpa using h) ih.2.1, List.forall_mem_cons.2 ⟨.inl (.head _), fun x m => ?_⟩⟩
      exact (ih.2.2 x m).imp (.tail _) fun ⟨y, p, q⟩ => ⟨y, .tail _ p, q⟩
    · rw [e, h, Bool.cond_true]
      exact ⟨ih.1.cons a, ih.2.1, List.forall_mem_cons.2 ⟨.inr (by simpa using h), ih.2.2⟩⟩

private theorem computable_eq_lem_1254 {α : Type} [Primcodable α] [Primcodable X] {t : α → X → Bool} {l : α → List X}
    (ht : Computable fun x : α × X => t x.1 x.2) (hl : Computable l) : Computable fun a => (l a).any (t a) := by
  have c : Computable fun x : α × X × Bool => t x.1 x.2.1 :=
    ht.comp (g := fun x : α × X × Bool => (x.1, x.2.1)) (Computable.fst.pair (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .snd))
  refine (LinearRecurrenceNs142.LinearRecurrenceNatNs8.foldr hl (h := fun a y b => bif t a y then true else b) (s := fun _ => false)
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.cond_2 c (.const true) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd .snd)) (.const false)).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons y k ih => rw [List.foldr_cons, ih, List.any_cons]; cases t a y <;> rfl

theorem computable_eq_lem_330 {α : Type} [Primcodable α] [Primcodable X] {T : α → X → X → Bool} {l : α → List X}
    (hT : Computable fun x : α × X × X => T x.1 x.2.1 x.2.2) (hl : Computable l) :
    Computable fun a => core_arithmetic_exists_lem_36 (T a) (l a) := by
  have k : Computable fun x : α × X × List X => x.2.2 := LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd .snd
  have g : Computable fun x : (α × X × List X) × X => (x.1.1, x.1.2.1, x.2) :=
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .fst).pair ((LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd .fst)).pair .snd)
  have d := computable_eq_lem_1254 (t := fun (x : α × X × List X) y => T x.1 x.2.1 y) ((hT.comp g).of_eq fun _ => rfl) k
  have c : Computable fun x : α × X × List X => x.2.1 :: x.2.2 := Computable.list_cons.comp (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .snd) k
  exact (LinearRecurrenceNs142.LinearRecurrenceNatNs8.foldr hl (h := fun a x k => bif k.any (T a x) then k else x :: k) (s := fun _ => [])
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.cond_2 d k c) (.const [])).of_eq fun _ => rfl

end

open private WittSubspaceNs1084.tensorLiouvilleDef_10 WittSubspaceNs1084.schemes_curves_iff_lem_212 from Proofs.SchemesCurves.CoreArithmeticNs2522MatrixEq1502 in
open CategoryTheory in
theorem CoreArithmeticNs3336.schemes_curves_prop_lem_350 {K : AlgClosureLoc10} {x : ArtinGaloisStruct642} {A B : SchemesCurvesNs602 K} (h : CoreArithmeticNs3336 x B) (i : Isomorphic A B) :
    CoreArithmeticNs3336 x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : CoreArithmeticNs1034 A, (φ P).artinGaloisDef_16 = P.artinGaloisDef_16 ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, WittSubspaceNs1084.tensorLiouvilleDef_10 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [WittSubspaceNs1084.schemes_curves_iff_lem_212 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).2 ?_⟩
    have : P.artinGaloisDef_16 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end CoreArithmeticNs2522
