import Mathlib

namespace Deduction

namespace ArtinGaloisNs1706

namespace CoreArithmeticNs1882

noncomputable section

variable {A : Type*} [AddCommGroup A]

def sumDef_608 (σ : AddMonoid.End A) (n : ℕ) : AddMonoid.End A := ∑ i ∈ Finset.range n, σ ^ i

def CardStruct (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (1 - σ).ker ⧸ (sumDef_608 σ n).range.addSubgroupOf (1 - σ).ker

def CoreArithmeticStruct458 (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (sumDef_608 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (sumDef_608 σ n).ker

def cardDef_8 (σ : AddMonoid.End A) (n : ℕ) : ℚ := (Nat.card (CardStruct σ n) : ℚ) / Nat.card (CoreArithmeticStruct458 σ n)

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (CardStruct σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (CoreArithmeticStruct458 σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

def coreArithmeticDef_1690 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    AddMonoid.End (Fin d → B) where
  toFun f i := if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩)
  map_zero' := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]
  map_add' f g := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]

def coreArithmeticDef_884 {G : Type*} [CommGroup G] (φ : G →* G) : AddMonoid.End (Additive G) :=
  MonoidHom.toAdditive φ

def IsCoreArithmeticEqPred2728 (σ : AddMonoid.End A) (n : ℕ) : Prop := Finite (CardStruct σ n) ∧ Finite (CoreArithmeticStruct458 σ n)

end

end CoreArithmeticNs1882

end ArtinGaloisNs1706

end Deduction
