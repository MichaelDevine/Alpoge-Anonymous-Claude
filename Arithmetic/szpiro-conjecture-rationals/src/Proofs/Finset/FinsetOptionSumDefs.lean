module

public import Proofs.Convex.ConvexPolyEuclideanEq

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448
open Flat (aux_sym_9435)

structure AuxNs3734 : Type 1 where
  L : Type
  X : L → Type
  [h_step_45488 : Fintype L]
  [h_step_39781 : DecidableEq L]
  [h_step_24426 : ∀ l, Fintype (X l)]
  d : L → AuxNs119
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  fld_392 : ∀ l, wt l (blank l) = 0

attribute [instance] AuxNs3734.h_step_45488 AuxNs3734.h_step_39781 AuxNs3734.h_step_24426

inductive aux_sym_7379 (L : Type) : Type
  | o | z | t
  | aux_sym_8526 (l : L)
  deriving DecidableEq

namespace aux_sym_7379
variable {L : Type}

def aux_decl_377 (L : Type) : Option (Option (Option L)) ≃ aux_sym_7379 L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => aux_sym_8526 l
  invFun | o => none | z => some none | t => some (some none) | aux_sym_8526 l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (aux_sym_7379 L) := Fintype.ofEquiv _ (aux_decl_377 L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : aux_sym_7379 L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (aux_sym_8526 l) := by
  rw [← (aux_decl_377 L).prod_comp]
  simp only [Fintype.prod_option, mul_assoc]
  rfl

@[reducible] def aux_sym_425 (O Z K : Type) (X : L → Type) : aux_sym_7379 L → Type := aux_sym_7379.rec O Z K X

def auxDef_202 {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) : ∀ v, aux_sym_425 O Z K X v :=
  aux_sym_7379.rec a b k x

def aux_sym_2772 (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, aux_sym_425 O Z K X v where
  toFun p := auxDef_202 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (aux_sym_8526 l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem aux_lem_25038 {O Z K : Type} {X : L → Type} (x : ∀ v, aux_sym_425 O Z K X v) : ∃ a b k y, x = auxDef_202 a b k y :=
  ⟨_, _, _, _, ((aux_sym_2772 O Z K X).right_inv x).symm⟩

end aux_sym_7379

def AuxNs3734.aux_sym_195 (H : AuxNs3734) (h s : ℝ) : aux_sym_7379 H.L → AuxNs119 := aux_sym_7379.rec 0 !₂[0, h] !₂[0, s] H.d

structure aux_sym_10453 (H : AuxNs3734) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [h_step_4103 : Fintype O]
  [zmodDef_169 : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] aux_sym_10453.h_step_4103 aux_sym_10453.zmodDef_169

namespace aux_sym_10453
variable {H : AuxNs3734} {K : Type} [Fintype K]

@[reducible] def auxDef_12847 (A : aux_sym_10453 H K) (h s : ℝ) : aux_sym_10314 where
  V := aux_sym_7379 H.L
  X := aux_sym_7379.aux_sym_425 A.O A.Z K H.X
  h_step_24426 := aux_sym_7379.rec A.h_step_4103 A.zmodDef_169 inferInstance H.h_step_24426
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.aux_sym_8526 l)
  y := H.aux_sym_195 h s
  wt := aux_sym_7379.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  aux_sym_6643 := 0

variable {A B C : aux_sym_10453 H K} {h s G : ℝ}

theorem sum_eq_lem_255 (A : aux_sym_10453 H K) (h s : ℝ) (a b k x) :
    (A.auxDef_12847 h s).aux_decl_350 (aux_sym_7379.auxDef_202 a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  have : (A.auxDef_12847 h s).aux_decl_350 (aux_sym_7379.auxDef_202 a b k x) = A.w a + 0 + 0 + ∑ l, H.wt l (x l) + 0 :=
    congrArg (· + (0 : ℝ)) (aux_sym_7379.sum_eq _)
  simpa using this

theorem aux_eq_lem_8297 (A : aux_sym_10453 H K) (h s : ℝ) (a b k) : (A.auxDef_12847 h s).aux_decl_350 (aux_sym_7379.auxDef_202 a b k H.blank) = A.w a := by
  simp [sum_eq_lem_255, H.fld_392]

def AuxNs451 (A B : aux_sym_10453 H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧ ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem AuxNs451.aux_sym_4418 (hr : A.AuxNs451 B) (h s : ℝ) : (A.auxDef_12847 h s).aux_sym_7606 (B.auxDef_12847 h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M : aux_sym_7379 H.L → (∀ v, (A.auxDef_12847 h s).X v) → (∀ v, (B.auxDef_12847 h s).X v) → ℚ := fun v x x' =>
    aux_sym_7379.rec (P (x .o) (x' .o)) (Q (x .z) (x' .z)) (if x' .t = x .t then 1 else 0)
      (fun l => if x' (.aux_sym_8526 l) = x (.aux_sym_8526 l) then 1 else 0) v
  have key : ∀ a b k x a' b' k' x', ∏ v, M v (aux_sym_7379.auxDef_202 a b k x) (aux_sym_7379.auxDef_202 a' b' k' x') =
      if k' = k ∧ x' = x then P a a' * Q b b' else 0 := fun a b k x a' b' k' x' => by
    rw [aux_sym_7379.prod_eq]
    change P a a' * Q b b' * (if k' = k then 1 else 0) * ∏ l, (if x' l = x l then (1 : ℚ) else 0) = _
    rw [prod_ite_zero]
    by_cases hk : k' = k <;> simp [hk, funext_iff]
  refine aux_sym_10314.AuxNs57.aux_sym_4418 (of_sum_prod_lem_2 (H.aux_sym_195 h s) M ?_ ?_ ?_)
  · rintro (_ | _ | _ | l) x₁ x₂ x₁' x₂' e e'
    · simp only [M, e .o rfl, e' .o rfl]
    · simp only [M, e .z rfl, e' .z rfl]
    · simp only [M, e .t rfl, e' .t rfl]
    · simp only [M, e (.aux_sym_8526 l) rfl, e' (.aux_sym_8526 l) rfl]
  · intro x
    obtain ⟨a, b, k, x, rfl⟩ := aux_sym_7379.aux_lem_25038 x
    refine (hT a b k x).trans (Eq.trans ?_ (@Equiv.sum_comp _ _ _ _ (_) _ (aux_sym_7379.aux_sym_2772 B.O B.Z K H.X) _))
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    change _ = ∑ k', ∑ x', (∏ v, M v (aux_sym_7379.auxDef_202 a b k x) (aux_sym_7379.auxDef_202 a' b' k' x')) * B.T a' b' k' x'
    simp [key, ite_and]
  · intro x x' _ h1
    obtain ⟨a, b, k, x, rfl⟩ := aux_sym_7379.aux_lem_25038 x
    obtain ⟨a', b', k', x', rfl⟩ := aux_sym_7379.aux_lem_25038 x'
    rw [key] at h1
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := ite_ne_right_iff.1 h1
    rw [sum_eq_lem_255, sum_eq_lem_255]
    exact add_le_add_left (hw _ _ (left_ne_zero_of_mul h2)) _

omit [Fintype K] in
theorem AuxNs451.aux_lem_8390 (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.AuxNs451 B := by
  classical
  refine ⟨fun a a' => if a' = f a then 1 else 0, fun b b' => if b' = g b then 1 else 0, fun a b k x => ?_,
    fun a a' h => ?_⟩
  · simp [hT, ite_mul]
  · rw [(ite_ne_right_iff.1 h).1]
    exact hw a

@[reducible] def add (A B : aux_sym_10453 H K) : aux_sym_10453 H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => aux_sym_10453.add

omit [Fintype K] in
theorem AuxNs451.aux_lem_506 (hr : A.AuxNs451 B) (C : aux_sym_10453 H K) : (A ⊞ C).AuxNs451 (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0,
    Sum.elim (fun b => Sum.elim (Q b) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b <;> simp [hT]
  · rintro (a | a) (a' | a') h
    · exact hw a a' h
    · exact absurd rfl h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

omit [Fintype K] in
theorem aux_lem_28099 (A B : aux_sym_10453 H K) : (A ⊞ B).AuxNs451 (B ⊞ A) :=
  .aux_lem_8390 Sum.swap Sum.swap (by rintro (_ | _) (_ | _) <;> rfl) (by rintro (_ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem aux_lem_19440 (A B C : aux_sym_10453 H K) : ((A ⊞ B) ⊞ C).AuxNs451 (A ⊞ B ⊞ C) :=
  .aux_lem_8390 (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> exact le_rfl)

omit [Fintype K] in
theorem aux_lem_29901 (A B C : aux_sym_10453 H K) : (A ⊞ B ⊞ C).AuxNs451 ((A ⊞ B) ⊞ C) :=
  .aux_lem_8390 (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm (by rintro (_ | _ | _) (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem aux_lem_15440 (A B : aux_sym_10453 H K) : A.AuxNs451 (A ⊞ B) := .aux_lem_8390 .inl .inl (fun _ _ => rfl) fun _ => le_rfl

end aux_sym_10453
end aux_sym_4249.AuxNs65.AuxNs1448
