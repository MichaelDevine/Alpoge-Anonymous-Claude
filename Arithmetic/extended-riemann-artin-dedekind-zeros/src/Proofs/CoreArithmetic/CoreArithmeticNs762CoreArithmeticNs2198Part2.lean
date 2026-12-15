module

public import Proofs.TensorLiouville.CoreArithmeticNs762ProdEq102Part2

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
  simp [Fintype.prod_option, absDef_28, mul_assoc]

@[reducible] def lin_indep_exists_lem (O Z K : Type) (X : L → Type) : CoreArithmeticNs2748 L → Type := CoreArithmeticNs2748.rec O Z K X

def IsCoreArithmeticEqPred18 {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) :
    ∀ v, lin_indep_exists_lem O Z K X v :=
  CoreArithmeticNs2748.rec a b k x

def IsCardAbsSumLePred2 (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, lin_indep_exists_lem O Z K X v where
  toFun p := IsCoreArithmeticEqPred18 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (coreArithmeticDef_2274 l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem ArtinGaloisStruct498 {O Z K : Type} {X : L → Type} (x : ∀ v, lin_indep_exists_lem O Z K X v) :
    ∃ a b k y, x = IsCoreArithmeticEqPred18 a b k y :=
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
  simp [CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs2748.sum_eq, CoreArithmeticNs2748.IsCoreArithmeticEqPred18]

theorem core_arithmetic_eq_lem_12874 (A : CoreArithmeticNs3798 H K) (h s : ℝ) (a b k) :
    (A.coreArithmeticDef_2640 h s).witt_subspace_eq_lem_40 (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k H.blank) = A.w a := by
  simp [sum_eq_lem_758, H.prop_fld_292]

def TensorRestricts (A B : CoreArithmeticNs3798 H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧
      ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem TensorRestricts.IsAbsExistsPred156 (hr : A.TensorRestricts B) (h s : ℝ) : (A.coreArithmeticDef_2640 h s).TensorLiouvilleNs146 (B.coreArithmeticDef_2640 h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M (j : CoreArithmeticNs2748 H.L) (x : ∀ v, CoreArithmeticNs2748.lin_indep_exists_lem A.O A.Z K H.X v) (x' : ∀ v, CoreArithmeticNs2748.lin_indep_exists_lem B.O B.Z K H.X v) : ℚ :=
    match j with
    | .o => P (x .o) (x' .o)
    | .z => Q (x .z) (x' .z)
    | .t => if x .t = x' .t then 1 else 0
    | .coreArithmeticDef_2274 l => if x (.coreArithmeticDef_2274 l) = x' (.coreArithmeticDef_2274 l) then 1 else 0
  have hM : ∀ a b k y a' b' k' y', ∏ j, M j (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k y) (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a' b' k' y') =
      if k = k' ∧ y = y' then P a a' * Q b b' else 0 := by
    intro a b k y a' b' k' y'
    rw [CoreArithmeticNs2748.prod_eq]
    show P a a' * Q b b' * (if k = k' then 1 else 0) * ∏ l, (if y l = y' l then 1 else 0) = _
    by_cases hy : y = y'
    · subst hy
      split_ifs <;> simp_all
    · obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
      rw [Finset.prod_eq_zero (mem_univ l) (by simp [hl])]
      simp [hy]
  refine .single (tensor_liouville_prop_of_sum_prod_lem (H.norm_iff_lem h s) M ?_ ?_ ?_)
  · intro j x₁ x₂ x₁' x₂' e e'
    have e₁ := e j rfl
    have e₂ := e' j rfl
    cases j <;> simp only [M, e₁, e₂]
  · intro x
    obtain ⟨a, b, k, y, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
    let _ : ∀ v, Fintype (CoreArithmeticNs2748.lin_indep_exists_lem B.O B.Z K H.X v) := (B.coreArithmeticDef_2640 h s).prop_fld_1054
    have hl : ∀ p, CoreArithmeticNs2748.IsCardAbsSumLePred2 B.O B.Z K H.X p = CoreArithmeticNs2748.IsCoreArithmeticEqPred18 p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ => rfl
    rw [← (CoreArithmeticNs2748.IsCardAbsSumLePred2 B.O B.Z K H.X).sum_comp]
    simp only [hl, hM]
    simp [Fintype.sum_prod_type, hT, ite_and, ite_mul, CoreArithmeticNs2748.IsCoreArithmeticEqPred18]
  · intro x x' _ coeff_ne_zero_of_val_lem
    obtain ⟨a, b, k, y, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
    obtain ⟨a', b', k', y', rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x'
    rw [hM] at coeff_ne_zero_of_val_lem
    obtain ⟨⟨rfl, rfl⟩, hPQ⟩ : (k = k' ∧ y = y') ∧ P a a' * Q b b' ≠ 0 := by
      split_ifs at coeff_ne_zero_of_val_lem with hk
      exacts [⟨hk, coeff_ne_zero_of_val_lem⟩, absurd rfl coeff_ne_zero_of_val_lem]
    rw [sum_eq_lem_758, sum_eq_lem_758]
    linarith [hw a a' (left_ne_zero_of_mul hPQ)]

omit [Fintype K] in
theorem TensorRestricts.core_arithmetic_prop_lem_984 (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.TensorRestricts B := by
  classical
  refine ⟨fun a a' => if f a = a' then 1 else 0, fun b b' => if g b = b' then 1 else 0,
    fun a b k x => by simp [hT, ite_mul], fun a a' coeff_ne_zero_of_val_lem => ?_⟩
  obtain rfl : f a = a' := by simpa using coeff_ne_zero_of_val_lem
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
  let I {X Y : Type} (c : X) : Y ⊕ X → ℚ := Sum.elim 0 fun c' => if c = c' then 1 else 0
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) I, Sum.elim (fun b => Sum.elim (Q b) 0) I, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp [I, Fintype.sum_sum_type, hT, ite_mul]
  · rintro (a | a) (a' | a') coeff_ne_zero_of_val_lem <;> simp [I] at coeff_ne_zero_of_val_lem ⊢
    · exact hw a a' coeff_ne_zero_of_val_lem
    · simp [coeff_ne_zero_of_val_lem]

omit [Fintype K] in
theorem abs_lt_lem_462 (A B : CoreArithmeticNs3798 H K) : (A ⊞ B).TensorRestricts (B ⊞ A) :=
  TensorRestricts.core_arithmetic_prop_lem_984 Sum.swap Sum.swap (by rintro (a | a) (b | b) <;> rfl)
    (by rintro (a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem abs_lt_lem_294 (A B C : CoreArithmeticNs3798 H K) : ((A ⊞ B) ⊞ C).TensorRestricts (A ⊞ B ⊞ C) :=
  TensorRestricts.core_arithmetic_prop_lem_984 (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
    (by rintro ((a | a) | a) ((b | b) | b) <;> rfl) (by rintro ((a | a) | a) <;> exact le_rfl)

omit [Fintype K] in
theorem abs_lt_lem_504 (A B C : CoreArithmeticNs3798 H K) : (A ⊞ B ⊞ C).TensorRestricts ((A ⊞ B) ⊞ C) :=
  TensorRestricts.core_arithmetic_prop_lem_984 (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm
    (by rintro (a | a | a) (b | b | b) <;> rfl) (by rintro (a | a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem core_arithmetic_eq_lem_11912 (A B : CoreArithmeticNs3798 H K) : A.TensorRestricts (A ⊞ B) :=
  TensorRestricts.core_arithmetic_prop_lem_984 Sum.inl Sum.inl (fun _ _ => rfl) fun _ => le_rfl

end CoreArithmeticNs3798
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
