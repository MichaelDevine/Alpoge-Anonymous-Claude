module
public import Proofs.MatrixLinear.ConvexMeasureNs62AbsZmod22

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

noncomputable def sumDef_532 {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) (x : k) : k :=
  x + ∑ t ∈ s, (c t / (x - a t) ^ 2 + d t / (x - a t))

noncomputable def prodDef_124 {ι k : Type*} [Field k] (a : ι → k) (s : Finset ι) : k[X] :=
  ∏ t ∈ s, (X - C (a t)) ^ 2

noncomputable def sumProdDef_10 {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) : k[X] :=
  X * prodDef_124 a s + ∑ t ∈ s, (C (c t) + C (d t) * (X - C (a t))) *
    ∏ u ∈ s.erase t, (X - C (a u)) ^ 2

structure CoreArithmeticNs3348 {A K : Type*} [AddCommGroup A] [Field K] (N : AddSubgroup A) (g₂ g₃ : K)
    (X Y : A → K) : Prop where
  polynomial_rings_mem_of_has_deriv_deriv_lem : ∀ a ∉ N, Y a ^ 2 = 4 * X a ^ 3 - g₂ * X a - g₃
  neg : ∀ a ∉ N, X (-a) = X a ∧ Y (-a) = -Y a
  periodic : ∀ a b, a - b ∈ N → X a = X b ∧ Y a = Y b
  add : ∀ a b, a ∉ N → b ∉ N → a + b ∉ N → X a ≠ X b →
    X (a + b) = ((Y a - Y b) / (X a - X b)) ^ 2 / 4 - X a - X b ∧
      Y (a + b) = -(Y a + (Y a - Y b) / (X a - X b) * (X (a + b) - X a))
  double : ∀ a ∉ N, a + a ∉ N →
    X (a + a) = ((12 * X a ^ 2 - g₂) / (2 * Y a)) ^ 2 / 4 - 2 * X a ∧
      Y (a + a) = -(Y a + (12 * X a ^ 2 - g₂) / (2 * Y a) * (X (a + a) - X a))
  fibre : ∀ a b, a ∉ N → b ∉ N → X a = X b → a - b ∈ N ∨ a + b ∈ N
  det_eq_lem_278 : ∀ a ∉ N, Y a = 0 ↔ a + a ∈ N

def abelianHeightsDef_68 (M : PeriodPair) (m : ℕ) : AddSubgroup ℂ :=
  M.lattice.toAddSubgroup.comap (AddMonoidHom.mulLeft (m : ℂ))

def abelianHeightsDef_444 (M : PeriodPair) (m : ℕ) : AddSubgroup (abelianHeightsDef_68 M m) :=
  M.lattice.toAddSubgroup.comap (abelianHeightsDef_68 M m).subtype

noncomputable def abelianHeightsDef_320 (M : PeriodPair) (K : Subfield ℂ) (m : ℕ) (a : abelianHeightsDef_68 M m) : K :=
  if h : M.weierstrassP a ∈ K then ⟨_, h⟩ else 0

noncomputable def derivDef_124 (M : PeriodPair) (K : Subfield ℂ) (m : ℕ) (a : abelianHeightsDef_68 M m) : K :=
  if h : M.derivWeierstrassP a ∈ K then ⟨_, h⟩ else 0

end Corollaries.ConvexMeasureNs62
