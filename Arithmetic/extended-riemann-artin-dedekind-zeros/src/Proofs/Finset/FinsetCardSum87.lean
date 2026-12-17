import Mathlib

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs3193

noncomputable section

variable {A : Type*} [AddCommGroup A]

def finsetSumDef_149 (σ : AddMonoid.End A) (n : ℕ) : AddMonoid.End A := ∑ i ∈ Finset.range n, σ ^ i

def auxDef_6 (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (1 - σ).ker ⧸ (finsetSumDef_149 σ n).range.addSubgroupOf (1 - σ).ker

def auxDef_12638 (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (finsetSumDef_149 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (finsetSumDef_149 σ n).ker

def cardDef_7 (σ : AddMonoid.End A) (n : ℕ) : ℚ := (Nat.card (auxDef_6 σ n) : ℚ) / Nat.card (auxDef_12638 σ n)

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (auxDef_6 σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (auxDef_12638 σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

def auxDef_8001 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    AddMonoid.End (Fin d → B) where
  toFun f i := if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩)
  map_zero' := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]
  map_add' f g := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]

def auxDef_4181 {G : Type*} [CommGroup G] (φ : G →* G) : AddMonoid.End (Additive G) :=
  MonoidHom.toAdditive φ

def auxDef_12612 (σ : AddMonoid.End A) (n : ℕ) : Prop := Finite (auxDef_6 σ n) ∧ Finite (auxDef_12638 σ n)

end

end AuxNs3193

end AuxNs3766

end AuxNs288
