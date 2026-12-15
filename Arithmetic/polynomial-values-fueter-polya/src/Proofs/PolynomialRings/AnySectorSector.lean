import Proofs.PolynomialRings.SectorPacking

noncomputable section
namespace Arithmetic2.Deduction.AnySector
open MvPolynomial Arithmetic2.Deduction.BinaryValues Arithmetic2.Deduction.SectorPacking
open scoped Polynomial

def sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

def DegreeTwo : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}
    (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

structure ArtinGaloisNs1844 where
  (a b c d : ℤ)
  α : ℝ
  det : a * d - b * c = 1 ∨ a * d - b * c = -1
  pos : 0 < α

def ArtinGaloisNs1844.set (p : ArtinGaloisNs1844) : Set (ℚ × ℚ) := {z | (p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2) ∈ IsAbsLePred38 p.α}

def ConvexMeasureNs1294 (S : Set (ℚ × ℚ)) : Prop := ∃ P : List ArtinGaloisNs1844, P ≠ [] ∧ ∀ z, z ∈ S ↔ ∃ p ∈ P, z ∈ p.set

def IsAbsMemPred18 (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop :=
  Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S} (Set.range (Nat.cast : ℕ → ℚ))

def CutOutInWeight : Prop := ∀ s t : ℝ, s < t → ConvexMeasureNs1294 {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}

def IsTotDegLePred12 : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), ConvexMeasureNs1294 S → IsAbsMemPred18 f S → 3 ≤ f.totalDegree → IsAbsEqZeroPred28 f S

def IsPolynomialRingsEqPred1540 : Prop :=
  IsAbsLePred84 → IsMatrixLinearExistsPred6 → IsTotDegLePred6 → ConvexMeasureNs108 → IsAbsMemPred48 → IsPolynomialRingsEqPred1134 → IsPolynomialRingsExistsPred468 → IsTotDegLePred12

def IsPolynomialRingsExistsPred46 : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), ConvexMeasureNs1294 S → IsAbsMemPred18 f S → IsAbsEqZeroPred28 f S →
  ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧
    val f z = n ∧ (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def IsPolynomialRingsEqPred856 : Prop := IsPolyCardAbsExistsPred → IsPolynomialRingsExistsPred46

def IsTotDegEqPred : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), ConvexMeasureNs1294 S → IsAbsMemPred18 f S → f.totalDegree = 2

def IsPolynomialRingsEqPred1326 : Prop := IsPolynomialRingsExistsPred304 → IsTotDegLePred12 → IsPolynomialRingsExistsPred46 → IsTotDegEqPred

def IsPolynomialRingsEqPred830 : Prop := CutOutInWeight → IsTotDegEqPred → DegreeTwo

end Arithmetic2.Deduction.AnySector
