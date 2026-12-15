import Proofs.WittSubspace.AMatrixLinearNs1444

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.PolynomialRingsNs1864
open Filter Set MvPolynomial PolynomialRingsNs2250.A Matrix
section IsCombinatoricsGraphIffPred16
variable {ι κ M : Type}
abbrev ArtinGaloisJoinNs (κ ι : Type) (e c : ℕ) := (Fin e → κ) × (Fin c → Option ι)
def prod_eq_lem_2 {e c : ℕ} (s : κ → ℂ) (y : ι → ℂ) (w : ArtinGaloisJoinNs κ ι e c) : ℂ := (∏ i, s (w.1 i)) * ∏ i, (w.2 i).elim 1 y
def sum_eq_lem_42 [Fintype M] (a : M → ℤ) (m : M → ℂ) : ℂ := ∑ w, a w * m w
def mvpolyPolySuppDef [Fintype M] (a : M → ℤ) : ℕ := ∑ w, (a w).natAbs
def PolynomialRingsNs410 (p : Ideal (CoreArithmeticNs226 ι)) : Prop := (range fun τ => mvpolyPolyIdealDef_84 τ p).Finite
def MatrixLinearNs2466 (s : κ → CoreArithmeticNs226 ι) : Prop := ∀ τ, absDef_436 τ s = s
def abelian_heights_le_lem_94 (S : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ τ : MatrixLinearNs34, τ ∘ y ∈ S}
def MatrixLinearNs92 (A : ArtinGaloisNs1916) : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (τ : MatrixLinearNs34), (∀ k, IsAlgebraic ℚ (x k)) → A.h (τ ∘ x) = A.h x
def CoreArithmeticStepNs2 [Fintype M] {X : Type} (S : Set X) (m : X → M → ℂ) (T : ℕ) (a b : M → ℤ) (q : ℕ) : Prop := 0 < q ∧ T * mvpolyPolySuppDef b ≤ q ∧ ∀ x ∈ S, q * sum_eq_lem_42 a (m x) = sum_eq_lem_42 b (m x)
end IsCombinatoricsGraphIffPred16

def IsLogNeZeroPred6 : Prop := ∀ (A : ConvexMeasureDynNs2) (M : Type) [Fintype M] (m : M → ℂ) (a b : M → ℤ), sum_eq_lem_42 a m ≠ 0 → (∀ T q, CoreArithmeticStepNs2 univ (fun _ : Unit => m) T a b q → Real.log T ≤ A.h m) ∧
  ∀ z : ℂ, z * sum_eq_lem_42 a m = sum_eq_lem_42 b m → A.h ![1, z] ≤ A.h m + (mvpolyPolySuppDef a + mvpolyPolySuppDef b)
def IsMatrixLinearNeZeroPred52 : Prop := ∀ (A : ConvexMeasureDynNs2) (ι κ : Type) [Fintype ι] [Fintype κ] e c (s : κ → ℂ) (y : ι → ℂ), s ≠ 0 → (prod_eq_lem_2 s y : ArtinGaloisJoinNs κ ι e c → ℂ) ≠ 0 ∧
  A.h (prod_eq_lem_2 s y : ArtinGaloisJoinNs κ ι e c → ℂ) = e * A.h s + c * A.h (ev (mvpolyPolyIdealDef_66 ι) y)

def ArtinGaloisStruct484 : Prop := (∀ a : ℂ, (∀ τ : MatrixLinearNs34, τ a = a) → a ∈ range ((↑) : ℚ → ℂ)) ∧ ∀ a : ℂ, (range fun τ : MatrixLinearNs34 => τ a).Finite ↔ IsAlgebraic ℚ a
def IsMatrixLinearExistsPred482 : Prop := ∃ A, MatrixLinearNs92 A
def IsCompactNormExistsPred : Prop := ∀ (ι : Type) [Fintype ι] (y : ι → ℂ), ∃ p : Ideal (CoreArithmeticNs226 ι), p.IsPrime ∧ PolynomialRingsNs410 p ∧ ∃ᶠ x in gen p, x ∈ abelian_heights_le_lem_94 {y}
def MvpolyPolyAnalyticStruct4 : Prop := ∀ (M : Type) [Fintype M] (W : Submodule ℂ (M → ℂ)), (∀ τ : MatrixLinearNs34, ∀ w ∈ W, τ ∘ w ∈ W) → W ≤ .span ℂ {w ∈ W | ∃ a : M → ℤ, w = fun k => (a k : ℂ)}
def mvpolyPolyDef_42 {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs
def IsMvpolyPolyDegExistsPred : Prop := ∀ n (P : MvPolynomial (Fin n) ℤ) (δ T : ℕ), P ≠ 0 → 0 < T → (∀ i, P.degreeOf i ≤ δ) → ∃ (a w : MvPolynomial (Fin n) ℤ) (q : ℕ), 0 < q ∧ T * mvpolyPolyDef_42 w ≤ q ∧
  mvpolyPolyDef_42 w ≤ (T * (2 * δ + 1) ^ n + 2) ^ 2 ^ n ∧ (∀ i, a.degreeOf i ≤ 2 * δ ∧ w.degreeOf i ≤ 2 * δ) ∧ P ∣ q • a - w ∧ (P ∣ a → w ≠ 0)
def IsPolyLogSuppNeZeroPred : Prop := ∀ (A : ConvexMeasureDynNs2) (w : Polynomial ℂ) (L : ℝ), w ≠ 0 → (∀ i, IsIntegral ℤ (w.coeff i)) → (∀ τ : MatrixLinearNs34, ∑ i ∈ w.support, ‖τ (w.coeff i)‖ ≤ L) →
  (w.roots.map fun z => A.h ![1, z]).sum ≤ Real.log L
def IsIdealSumProdFrequentlyPred : Prop := ∀ r, ∃ c : ℝ, ∀ (ι : Type) [Fintype ι] (p : Ideal (CoreArithmeticNs226 ι)) (s : Fin (r + 1) → Fin 2 → CoreArithmeticNs226 ι) A (Λ : ℕ), ConvexMeasureNs106 p r → MatrixLinearNs92 A → PolynomialRingsNs410 p → (∀ i, MatrixLinearNs2466 (s i) ∧ s i 1 ∉ p) →
  (ContainsSpecialLinear p fun k : Fin (r + 1) → Fin 2 => ∏ i, s i (k i)) → (∃ᶠ y in gen p, ∑ i, A.h (ev (s i) y) ≤ c * (Λ + 1)) ∨
    ∃ (e : ℕ) (a b : ArtinGaloisJoinNs (Fin (r + 1) → Fin 2) ι e 0 → ℤ) (q : ℕ), let m := fun y => prod_eq_lem_2 (fun k => ∏ i, ev (s i) y (k i)) y
      CoreArithmeticStepNs2 (IsMvpolyPolyIdealLePred6 p) m (3 ^ (Λ * (e + 1))) a b q ∧ ∃ y ∈ IsMvpolyPolyIdealLePred6 p, sum_eq_lem_42 a (m y) ≠ 0
def IsMatrixLinearExistsPred604 : Prop := ConvexMeasureStruct96 fun ι _ p _ => ∀ (κ : Type) [Fintype κ] (s : κ → CoreArithmeticNs226 ι) (u v : ℕ), PolynomialRingsNs410 p → MatrixLinearNs2466 s → Sub (coreArithmeticDef_62 p (mvpolyPolyIdealDef_66 ι) ^ v) (coreArithmeticDef_62 p s ^ u) → ∃ c, ∀ j i, ∃ a b : ArtinGaloisJoinNs κ ι (u * j) c → ℤ,
  (∀ y ∈ IsMvpolyPolyIdealLePred6 p, y i ^ (v * j) * sum_eq_lem_42 a (prod_eq_lem_2 (ev s y) y) = sum_eq_lem_42 b (prod_eq_lem_2 (ev s y) y)) ∧ ∃ y ∈ IsMvpolyPolyIdealLePred6 p, sum_eq_lem_42 a (prod_eq_lem_2 (ev s y) y) ≠ 0

end PolynomialRingsNs1080.PolynomialRingsNs1864
