module

public import Proofs.Convex.ConvexPolyMatrixEq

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
  simp [Fintype.prod_option, aux_decl_377, mul_assoc]

@[reducible] def aux_sym_425 (O Z K : Type) (X : L → Type) : aux_sym_7379 L → Type := aux_sym_7379.rec O Z K X

def auxDef_202 {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) :
    ∀ v, aux_sym_425 O Z K X v :=
  aux_sym_7379.rec a b k x

def aux_sym_2772 (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, aux_sym_425 O Z K X v where
  toFun p := auxDef_202 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (aux_sym_8526 l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem aux_lem_25038 {O Z K : Type} {X : L → Type} (x : ∀ v, aux_sym_425 O Z K X v) :
    ∃ a b k y, x = auxDef_202 a b k y :=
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
  simp [aux_sym_10314.aux_decl_350, aux_sym_7379.sum_eq, aux_sym_7379.auxDef_202]

theorem aux_eq_lem_8297 (A : aux_sym_10453 H K) (h s : ℝ) (a b k) :
    (A.auxDef_12847 h s).aux_decl_350 (aux_sym_7379.auxDef_202 a b k H.blank) = A.w a := by
  simp [sum_eq_lem_255, H.fld_392]

def AuxNs451 (A B : aux_sym_10453 H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧
      ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem AuxNs451.aux_sym_4418 (hr : A.AuxNs451 B) (h s : ℝ) : (A.auxDef_12847 h s).aux_sym_7606 (B.auxDef_12847 h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M (j : aux_sym_7379 H.L) (x : ∀ v, aux_sym_7379.aux_sym_425 A.O A.Z K H.X v) (x' : ∀ v, aux_sym_7379.aux_sym_425 B.O B.Z K H.X v) : ℚ :=
    match j with
    | .o => P (x .o) (x' .o)
    | .z => Q (x .z) (x' .z)
    | .t => if x .t = x' .t then 1 else 0
    | .aux_sym_8526 l => if x (.aux_sym_8526 l) = x' (.aux_sym_8526 l) then 1 else 0
  have hM : ∀ a b k y a' b' k' y', ∏ j, M j (aux_sym_7379.auxDef_202 a b k y) (aux_sym_7379.auxDef_202 a' b' k' y') =
      if k = k' ∧ y = y' then P a a' * Q b b' else 0 := by
    intro a b k y a' b' k' y'
    rw [aux_sym_7379.prod_eq]
    show P a a' * Q b b' * (if k = k' then 1 else 0) * ∏ l, (if y l = y' l then 1 else 0) = _
    by_cases hy : y = y'
    · subst hy
      split_ifs <;> simp_all
    · obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
      rw [Finset.prod_eq_zero (mem_univ l) (by simp [hl])]
      simp [hy]
  refine .single (of_sum_prod_lem_2 (H.aux_sym_195 h s) M ?_ ?_ ?_)
  · intro j x₁ x₂ x₁' x₂' e e'
    have e₁ := e j rfl
    have e₂ := e' j rfl
    cases j <;> simp only [M, e₁, e₂]
  · intro x
    obtain ⟨a, b, k, y, rfl⟩ := aux_sym_7379.aux_lem_25038 x
    let _ : ∀ v, Fintype (aux_sym_7379.aux_sym_425 B.O B.Z K H.X v) := (B.auxDef_12847 h s).h_step_24426
    have hl : ∀ p, aux_sym_7379.aux_sym_2772 B.O B.Z K H.X p = aux_sym_7379.auxDef_202 p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ => rfl
    rw [← (aux_sym_7379.aux_sym_2772 B.O B.Z K H.X).sum_comp]
    simp only [hl, hM]
    simp [Fintype.sum_prod_type, hT, ite_and, ite_mul, aux_sym_7379.auxDef_202]
  · intro x x' _ aux_sym_8036
    obtain ⟨a, b, k, y, rfl⟩ := aux_sym_7379.aux_lem_25038 x
    obtain ⟨a', b', k', y', rfl⟩ := aux_sym_7379.aux_lem_25038 x'
    rw [hM] at aux_sym_8036
    obtain ⟨⟨rfl, rfl⟩, hPQ⟩ : (k = k' ∧ y = y') ∧ P a a' * Q b b' ≠ 0 := by
      split_ifs at aux_sym_8036 with hk
      exacts [⟨hk, aux_sym_8036⟩, absurd rfl aux_sym_8036]
    rw [sum_eq_lem_255, sum_eq_lem_255]
    linarith [hw a a' (left_ne_zero_of_mul hPQ)]

omit [Fintype K] in
theorem AuxNs451.aux_lem_8390 (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.AuxNs451 B := by
  classical
  refine ⟨fun a a' => if f a = a' then 1 else 0, fun b b' => if g b = b' then 1 else 0,
    fun a b k x => by simp [hT, ite_mul], fun a a' aux_sym_8036 => ?_⟩
  obtain rfl : f a = a' := by simpa using aux_sym_8036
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
  let I {X Y : Type} (c : X) : Y ⊕ X → ℚ := Sum.elim 0 fun c' => if c = c' then 1 else 0
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) I, Sum.elim (fun b => Sum.elim (Q b) 0) I, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp [I, Fintype.sum_sum_type, hT, ite_mul]
  · rintro (a | a) (a' | a') aux_sym_8036 <;> simp [I] at aux_sym_8036 ⊢
    · exact hw a a' aux_sym_8036
    · simp [aux_sym_8036]

omit [Fintype K] in
theorem aux_lem_28099 (A B : aux_sym_10453 H K) : (A ⊞ B).AuxNs451 (B ⊞ A) :=
  AuxNs451.aux_lem_8390 Sum.swap Sum.swap (by rintro (a | a) (b | b) <;> rfl)
    (by rintro (a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem aux_lem_19440 (A B C : aux_sym_10453 H K) : ((A ⊞ B) ⊞ C).AuxNs451 (A ⊞ B ⊞ C) :=
  AuxNs451.aux_lem_8390 (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
    (by rintro ((a | a) | a) ((b | b) | b) <;> rfl) (by rintro ((a | a) | a) <;> exact le_rfl)

omit [Fintype K] in
theorem aux_lem_29901 (A B C : aux_sym_10453 H K) : (A ⊞ B ⊞ C).AuxNs451 ((A ⊞ B) ⊞ C) :=
  AuxNs451.aux_lem_8390 (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm
    (by rintro (a | a | a) (b | b | b) <;> rfl) (by rintro (a | a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem aux_lem_15440 (A B : aux_sym_10453 H K) : A.AuxNs451 (A ⊞ B) :=
  AuxNs451.aux_lem_8390 Sum.inl Sum.inl (fun _ _ => rfl) fun _ => le_rfl

end aux_sym_10453
end aux_sym_4249.AuxNs65.AuxNs1448
