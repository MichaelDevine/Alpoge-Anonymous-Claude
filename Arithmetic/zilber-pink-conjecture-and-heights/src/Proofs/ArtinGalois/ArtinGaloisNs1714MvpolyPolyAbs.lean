import Mathlib
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly
import Proofs.ArtinGalois.MatrixLinearNs610Abs436

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714

open PolynomialRingsNs360 TensorLiouvilleNs66 MatrixLinearNs610 MvPolynomial

noncomputable section

variable {n : ℕ}

def IsMvpolyPolyAbsExistsPred30 (K : Set ℂ) (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K}).radical

def IsMvpolyPolyExistsPred94 (K : Set ℂ) (e : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ S : Finset (Fin n), S.card = mvpolyPolyMvpolyDef_206 q + 1 →
    ∃ G ∈ q, G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def IsMvpolyPolyIdealExistsPred128 (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, IsPolynomialRingsExistsPred266 N (x a) (x i)

def mvpolyPolyIdealDef_26 (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | IsMvpolyPolyIdealExistsPred128 (mvpolyPolyDef_1024 q) r} : ℕ) : ℤ) - (mvpolyPolyMvpolyDef_206 q : ℤ)

def OptimalWithin (polynomial_rings_prop_lem_664 : Ideal (MvPolynomial (Fin n) ℂ) → ℤ) (p q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ p ≤ q ∧ ∀ q', q'.IsPrime → p ≤ q' → q' < q → polynomial_rings_prop_lem_664 q < polynomial_rings_prop_lem_664 q'

def ex (n : ℕ) : ℕ := absDef_436 3 (n + 8)

def IsMvpolyPolyIdealExistsPred54 : Prop :=
  ∀ (n δ : ℕ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), 2 ≤ δ → IsMvpolyPolyAbsExistsPred30 Set.univ δ p → OptimalWithin mvpolyPolyIdealDef_26 p q →
    IsMvpolyPolyExistsPred94 Set.univ (δ ^ ex n) q ∧ ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ mvpolyPolyDef_1024 q, ∃ y ∈ mvpolyPolyDef_1024 q, x i ≠ y i) →
      (∀ x ∈ mvpolyPolyDef_1024 q, IsPolynomialRingsExistsPred266 N (x i) (x k)) → N ≤ δ ^ ex n

def towerBound (n δ A B D : ℕ) : ℕ := absDef_436 ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 2 ^ 16)

def FewOptimal (K : Set ℂ) (ω : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  {q | OptimalWithin defect p q}.Finite ∧ {q | OptimalWithin defect p q}.ncard ≤ ω ∧ ∀ q, OptimalWithin defect p q → IsMvpolyPolyExistsPred94 K ω q ∧
    (∀ i c, IsCM c → (∀ x ∈ mvpolyPolyDef_1024 q, x i = c) → ArtinGaloisNs2718 ω c) ∧
    ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ mvpolyPolyDef_1024 q, ¬ IsCM (x i)) → (∀ x ∈ mvpolyPolyDef_1024 q, IsPolynomialRingsExistsPred266 N (x i) (x k)) → N ≤ ω

def IsMvpolyPolyIdealLePred14 : Prop :=
  ∀ A B : ℕ, 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (n δ D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (PolynomialRingsNs360.C.MatrixLinearNs972 t) ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)),
      AlgebraicIndependent ℚ t → FiniteDimensional (PolynomialRingsNs360.C.MatrixLinearNs972 t) K₀ → Module.finrank (PolynomialRingsNs360.C.MatrixLinearNs972 t) K₀ ≤ D →
      IsMvpolyPolyAbsExistsPred30 K₀ δ p → FewOptimal K₀ (towerBound n δ A B D) p

end

end ArtinGaloisNs1714
