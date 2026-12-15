module

public import Proofs.TensorLiouville.CoreArithmeticNs762ProdEq102

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
open Flat (PolynomialRingsNs1990)

structure CoreArithmeticNs2198 : Type 1 where
  L : Type
  X : L → Type
  [val_fld_5512 : Fintype L]
  [val_fld_4836 : DecidableEq L]
  [prop_fld_1054 : ∀ l, Fintype (X l)]
  d : L → EuclideanPlaneR2
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  prop_fld_292 : ∀ l, wt l (blank l) = 0

attribute [instance] CoreArithmeticNs2198.val_fld_5512 CoreArithmeticNs2198.val_fld_4836 CoreArithmeticNs2198.prop_fld_1054

inductive CoreArithmeticNs2748 (L : Type) : Type
  | o | z | t
  | coreArithmeticDef_2274 (l : L)
  deriving DecidableEq

namespace CoreArithmeticNs2748
variable {L : Type}

def absDef_28 (L : Type) : Option (Option (Option L)) ≃ CoreArithmeticNs2748 L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => coreArithmeticDef_2274 l
  invFun | o => none | z => some none | t => some (some none) | coreArithmeticDef_2274 l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (CoreArithmeticNs2748 L) := Fintype.ofEquiv _ (absDef_28 L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : CoreArithmeticNs2748 L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (coreArithmeticDef_2274 l) := by
  rw [← (absDef_28 L).prod_comp]
  simp only [Fintype.prod_option, mul_assoc]
  rfl

@[reducible] def lin_indep_exists_lem (O Z K : Type) (X : L → Type) : CoreArithmeticNs2748 L → Type := CoreArithmeticNs2748.rec O Z K X

def IsCoreArithmeticEqPred18 {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) : ∀ v, lin_indep_exists_lem O Z K X v :=
  CoreArithmeticNs2748.rec a b k x

def IsCardAbsSumLePred2 (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, lin_indep_exists_lem O Z K X v where
  toFun p := IsCoreArithmeticEqPred18 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (coreArithmeticDef_2274 l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem ArtinGaloisStruct498 {O Z K : Type} {X : L → Type} (x : ∀ v, lin_indep_exists_lem O Z K X v) : ∃ a b k y, x = IsCoreArithmeticEqPred18 a b k y :=
  ⟨_, _, _, _, ((IsCardAbsSumLePred2 O Z K X).right_inv x).symm⟩

end CoreArithmeticNs2748

def CoreArithmeticNs2198.norm_iff_lem (H : CoreArithmeticNs2198) (h s : ℝ) : CoreArithmeticNs2748 H.L → EuclideanPlaneR2 := CoreArithmeticNs2748.rec 0 !₂[0, h] !₂[0, s] H.d

structure CoreArithmeticNs3798 (H : CoreArithmeticNs2198) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [val_fld_508 : Fintype O]
  [zmodDef_224 : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] CoreArithmeticNs3798.val_fld_508 CoreArithmeticNs3798.zmodDef_224

namespace CoreArithmeticNs3798
variable {H : CoreArithmeticNs2198} {K : Type} [Fintype K]

@[reducible] def coreArithmeticDef_2640 (A : CoreArithmeticNs3798 H K) (h s : ℝ) : CoreArithmeticNs3752 where
  V := CoreArithmeticNs2748 H.L
  X := CoreArithmeticNs2748.lin_indep_exists_lem A.O A.Z K H.X
  prop_fld_1054 := CoreArithmeticNs2748.rec A.val_fld_508 A.zmodDef_224 inferInstance H.prop_fld_1054
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.coreArithmeticDef_2274 l)
  y := H.norm_iff_lem h s
  wt := CoreArithmeticNs2748.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  polynomial_rings_lt_lem_158 := 0

variable {A B C : CoreArithmeticNs3798 H K} {h s G : ℝ}

theorem sum_eq_lem_758 (A : CoreArithmeticNs3798 H K) (h s : ℝ) (a b k x) :
    (A.coreArithmeticDef_2640 h s).witt_subspace_eq_lem_40 (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  have : (A.coreArithmeticDef_2640 h s).witt_subspace_eq_lem_40 (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k x) = A.w a + 0 + 0 + ∑ l, H.wt l (x l) + 0 :=
    congrArg (· + (0 : ℝ)) (CoreArithmeticNs2748.sum_eq _)
  simpa using this

theorem core_arithmetic_eq_lem_12874 (A : CoreArithmeticNs3798 H K) (h s : ℝ) (a b k) : (A.coreArithmeticDef_2640 h s).witt_subspace_eq_lem_40 (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k H.blank) = A.w a := by
  simp [sum_eq_lem_758, H.prop_fld_292]

def TensorRestricts (A B : CoreArithmeticNs3798 H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧ ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem TensorRestricts.IsAbsExistsPred156 (hr : A.TensorRestricts B) (h s : ℝ) : (A.coreArithmeticDef_2640 h s).TensorLiouvilleNs146 (B.coreArithmeticDef_2640 h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M : CoreArithmeticNs2748 H.L → (∀ v, (A.coreArithmeticDef_2640 h s).X v) → (∀ v, (B.coreArithmeticDef_2640 h s).X v) → ℚ := fun v x x' =>
    CoreArithmeticNs2748.rec (P (x .o) (x' .o)) (Q (x .z) (x' .z)) (if x' .t = x .t then 1 else 0)
      (fun l => if x' (.coreArithmeticDef_2274 l) = x (.coreArithmeticDef_2274 l) then 1 else 0) v
  have key : ∀ a b k x a' b' k' x', ∏ v, M v (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k x) (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a' b' k' x') =
      if k' = k ∧ x' = x then P a a' * Q b b' else 0 := fun a b k x a' b' k' x' => by
    rw [CoreArithmeticNs2748.prod_eq]
    change P a a' * Q b b' * (if k' = k then 1 else 0) * ∏ l, (if x' l = x l then (1 : ℚ) else 0) = _
    rw [prod_ite_zero]
    by_cases hk : k' = k <;> simp [hk, funext_iff]
  refine CoreArithmeticNs3752.CoreArithmeticNs24.IsAbsExistsPred156 (tensor_liouville_prop_of_sum_prod_lem (H.norm_iff_lem h s) M ?_ ?_ ?_)
  · rintro (_ | _ | _ | l) x₁ x₂ x₁' x₂' e e'
    · simp only [M, e .o rfl, e' .o rfl]
    · simp only [M, e .z rfl, e' .z rfl]
    · simp only [M, e .t rfl, e' .t rfl]
    · simp only [M, e (.coreArithmeticDef_2274 l) rfl, e' (.coreArithmeticDef_2274 l) rfl]
  · intro x
    obtain ⟨a, b, k, x, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
    refine (hT a b k x).trans (Eq.trans ?_ (@Equiv.sum_comp _ _ _ _ (_) _ (CoreArithmeticNs2748.IsCardAbsSumLePred2 B.O B.Z K H.X) _))
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    change _ = ∑ k', ∑ x', (∏ v, M v (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k x) (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a' b' k' x')) * B.T a' b' k' x'
    simp [key, ite_and]
  · intro x x' _ h1
    obtain ⟨a, b, k, x, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
    obtain ⟨a', b', k', x', rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x'
    rw [key] at h1
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := ite_ne_right_iff.1 h1
    rw [sum_eq_lem_758, sum_eq_lem_758]
    exact add_le_add_left (hw _ _ (left_ne_zero_of_mul h2)) _

omit [Fintype K] in
theorem TensorRestricts.core_arithmetic_prop_lem_984 (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.TensorRestricts B := by
  classical
  refine ⟨fun a a' => if a' = f a then 1 else 0, fun b b' => if b' = g b then 1 else 0, fun a b k x => ?_,
    fun a a' h => ?_⟩
  · simp [hT, ite_mul]
  · rw [(ite_ne_right_iff.1 h).1]
    exact hw a

@[reducible] def add (A B : CoreArithmeticNs3798 H K) : CoreArithmeticNs3798 H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => CoreArithmeticNs3798.add

omit [Fintype K] in
theorem TensorRestricts.core_arithmetic_eq_lem_238 (hr : A.TensorRestricts B) (C : CoreArithmeticNs3798 H K) : (A ⊞ C).TensorRestricts (B ⊞ C) := by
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
theorem abs_lt_lem_462 (A B : CoreArithmeticNs3798 H K) : (A ⊞ B).TensorRestricts (B ⊞ A) :=
  .core_arithmetic_prop_lem_984 Sum.swap Sum.swap (by rintro (_ | _) (_ | _) <;> rfl) (by rintro (_ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem abs_lt_lem_294 (A B C : CoreArithmeticNs3798 H K) : ((A ⊞ B) ⊞ C).TensorRestricts (A ⊞ B ⊞ C) :=
  .core_arithmetic_prop_lem_984 (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> exact le_rfl)

omit [Fintype K] in
theorem abs_lt_lem_504 (A B C : CoreArithmeticNs3798 H K) : (A ⊞ B ⊞ C).TensorRestricts ((A ⊞ B) ⊞ C) :=
  .core_arithmetic_prop_lem_984 (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm (by rintro (_ | _ | _) (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem core_arithmetic_eq_lem_11912 (A B : CoreArithmeticNs3798 H K) : A.TensorRestricts (A ⊞ B) := .core_arithmetic_prop_lem_984 .inl .inl (fun _ _ => rfl) fun _ => le_rfl

end CoreArithmeticNs3798
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
