import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.PolynomialRings.PolynomialRingsNs360AlgebraicNumbers
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42
import Proofs.ArtinGalois.CPoly30
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly
import Proofs.MatrixLinear.TensorLiouvilleNs66MvpolyPolyIdeal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.PolynomialRingsNs1996

open TensorLiouvilleNs66

noncomputable section

def zmodDef_58 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) : Set (Fin n ⊕ Fin k) :=
  {w | ∀ a : PolynomialRingsNs360.AlgebraicNumbers, (MvPolynomial.X w - MvPolynomial.C a : MvpolyPolyIdealStruct156 n k) ∉ p}

def mvpolyPolyIdealDef_20 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) : Ideal (MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers) :=
  p.comap (MvPolynomial.rename (R := PolynomialRingsNs360.AlgebraicNumbers) (Sum.inl : Fin n → Fin n ⊕ Fin k))

def artinGaloisDef_1140 {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  Finset.univ.sup fun j => (a j).natAbs

def artinGaloisDef_1472 {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) : ℤ :=
  a j * a' j' - a j' * a' j

def IsMatrixLinearEqPred1664 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsMvpolyPolyIdealEqPred10 p → ∀ v ∈ zmodDef_58 p, ∀ F : MvpolyPolyIdealStruct156 n k, F ∉ p →
    ∃ (w : Polynomial PolynomialRingsNs360.AlgebraicNumbers) (G : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers)), w ≠ 0 ∧
      Polynomial.aeval (MvPolynomial.X v : MvpolyPolyIdealStruct156 n k) w -
          F * Polynomial.evalEval (MvPolynomial.X v) F
            (G.map (Polynomial.mapRingHom (algebraMap PolynomialRingsNs360.AlgebraicNumbers (MvpolyPolyIdealStruct156 n k)))) ∈ p

def IsMvpolyPolyIdealEqZeroPred12 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsMvpolyPolyIdealEqPred10 p → ∀ F : MvpolyPolyIdealStruct156 n k, F ∉ p →
    {P | P ∈ MatrixLinearNs838 p ∧ MvPolynomial.aeval P F = 0}.Finite ∧
      ∀ P ∈ MatrixLinearNs838 p, MvPolynomial.aeval P F = 0 → ∀ v, IsAlgebraic ℚ (P v)

def IsAbsExistsPred106 : Prop :=
  ∀ (k : ℕ) (θ : Fin k → ℝ) (Q : ℕ), 1 ≤ Q →
    ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
      ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ)

def IsArtinGaloisLePred190 : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v → AbelianHeightsNs446.affineHeight (u * v) ≤ AbelianHeightsNs446.affineHeight u + AbelianHeightsNs446.affineHeight v

def IsLogLePred44 : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v →
    AbelianHeightsNs446.affineHeight (u + v) - Real.log 2 ≤ AbelianHeightsNs446.affineHeight u + AbelianHeightsNs446.affineHeight v

def IsAbsEqPred22 : Prop :=
  ∀ (u : ℂ) (m : ℤ), IsAlgebraic ℚ u → AbelianHeightsNs446.affineHeight (u ^ m) = |(m : ℝ)| * AbelianHeightsNs446.affineHeight u

def IsPolyLogNatDegEqZeroPred : Prop :=
  ∀ u : ℂ, IsAlgebraic ℚ u → ∀ u' : ℂ, Polynomial.aeval u' (minpoly ℚ u) = 0 →
    Real.log ‖u'‖ ≤ ((minpoly ℚ u).natDegree : ℝ) * AbelianHeightsNs446.affineHeight u

def IsPolyLogCoeffNeZeroPred : Prop :=
  ∀ f : Polynomial ℂ, f ≠ 0 → (∀ i : ℕ, IsAlgebraic ℚ (f.coeff i)) →
    ∀ α : ℂ, f.eval α = 0 →
      AbelianHeightsNs446.affineHeight α ≤ (∑ i ∈ Finset.range (f.natDegree + 1), AbelianHeightsNs446.affineHeight (f.coeff i)) +
        Real.log (f.natDegree : ℝ)

def IsPolyLogCoeffExistsPred : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (R : Polynomial ℂ) (B : ℝ), R.natDegree ≤ e →
    (∀ a : ℕ, a ≤ e → IsAlgebraic ℚ (R.eval (a : ℂ)) ∧ AbelianHeightsNs446.affineHeight (R.eval (a : ℂ)) ≤ B) →
      ∀ i : ℕ, IsAlgebraic ℚ (R.coeff i) ∧
        AbelianHeightsNs446.affineHeight (R.coeff i) ≤ C * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2))

def CardStruct : Prop := IsArtinGaloisLePred190 ∧ IsLogLePred44 ∧ IsAbsEqPred22 ∧ IsPolyLogNatDegEqZeroPred ∧ IsPolyLogCoeffNeZeroPred ∧ IsPolyLogCoeffExistsPred

def AbelianHeightsNs24 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (m : ℕ) (Φ : Polynomial (Polynomial ℂ)), m ≤ N ^ 4 ∧ Φ.Monic ∧
    Φ.natDegree ≤ m ∧ (∀ i : ℕ, (Φ.coeff i).natDegree ≤ m) ∧
      ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N x y

def PolynomialRingsNs38 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x y : ℂ), PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N x y → IsAlgebraic ℚ x →
    AbelianHeightsNs446.affineHeight y ≤ C * (AbelianHeightsNs446.affineHeight x + Real.log (N : ℝ) + 1)

def MatrixLinearNs1458 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsMvpolyPolyIdealEqPred10 p → IsIdealIdealExistsPred4 p →
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ IsMvpolyPolyAbsExistsPred8 p, ∀ (i i' : Fin n) (N : ℕ), PolynomialRingsNs360.MatrixLinearNs100 N (matrixLinearDef_100 P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ zmodDef_58 p ∧
        AbelianHeightsNs446.affineHeight (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40

def ArtinGaloisNs2688 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsMvpolyPolyIdealEqPred10 p → ∀ v ∈ zmodDef_58 p,
    ∃ (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), 0 < C ∧ E.Finite ∧
      ∀ P ∈ IsMvpolyPolyAbsExistsPred8 p, P ∉ E → ∀ w : Fin n ⊕ Fin k, AbelianHeightsNs446.affineHeight (P w) ≤ C * (AbelianHeightsNs446.affineHeight (P v) + 1)

def PolynomialRingsNs1640 : Prop :=
  ∀ (G : Polynomial (Polynomial ℂ)) (δ : ℕ),
    (∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) → (∀ i : ℕ, (G.coeff i).natDegree ≤ δ) →
      ∃ C : ℝ, ∀ φ y : ℂ, IsAlgebraic ℚ φ → Polynomial.evalEval φ y G = 0 →
        G.map (Polynomial.evalRingHom φ) ≠ 0 → AbelianHeightsNs446.affineHeight y ≤ (δ : ℝ) * AbelianHeightsNs446.affineHeight φ + C

def IsArtinGaloisEqPred20 : Prop := CardStruct → AbelianHeightsNs24 → PolynomialRingsNs38 → MatrixLinearNs1458 ∧ ArtinGaloisNs2688 ∧ PolynomialRingsNs1640

def coefficientNorm : Prop :=
  ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → (∀ m : ℕ, 0 < m → α ^ m ≠ 1) →
    1 / (50 * ((minpoly ℚ α).natDegree : ℝ) ^ 3) ≤ AbelianHeightsNs446.affineHeight α

def ArtinGaloisNs94 : Prop :=
  ∀ (ζ : ℂ) (m d : ℕ), 0 < m → ζ ^ m = 1 → (minpoly ℚ ζ).natDegree ≤ d →
    orderOf ζ ≤ 2 * d ^ 2

def IsTendstoEqZeroPred : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q : ℕ),
    (∀ j : Fin k, P (Sum.inr j) ≠ 0) → (∀ j : Fin k, IsAlgebraic ℚ (P (Sum.inr j))) →
      (∀ j : Fin k, AbelianHeightsNs446.affineHeight (P (Sum.inr j)) ≤ H) → a ≠ 0 → idealProdDef a P = 1 → 1 ≤ Q →
        ∃ b : Fin k → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → b j = 0) ∧
          (∀ j, (a j).natAbs = artinGaloisDef_1140 a → b j ≠ 0) ∧
            AbelianHeightsNs446.affineHeight (idealProdDef b P) ≤ (k : ℝ) * H / (Q : ℝ)

def IsTendstoNormEventuallyPred4 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, AbelianHeightsNs446.affineHeight (P (Sum.inr j)) ≤ H) → a ≠ 0 → idealProdDef a P = 1 → 1 ≤ Q →
          50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ c : Fin k → ℤ, c ≠ 0 ∧ idealProdDef c P = 1 ∧
              (∀ j, |c j| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → c j = 0) ∧
                (∀ j, (a j).natAbs = artinGaloisDef_1140 a → c j ≠ 0)

def IsLinIndepAbsExistsPred : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ), (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
    LinearIndependent ℤ ![a, a'] → idealProdDef a P = 1 → idealProdDef a' P = 1 →
      ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ artinGaloisDef_1472 a a' j j' ≠ 0 ∧
        (∀ l l' : Fin k, |artinGaloisDef_1472 a a' l l'| ≤ |artinGaloisDef_1472 a a' j j'|) ∧
          c j = artinGaloisDef_1472 a a' j j' ∧ c j' = 0 ∧ c' j = 0 ∧ c' j' = artinGaloisDef_1472 a a' j j' ∧
            (∀ l, |c l| ≤ |artinGaloisDef_1472 a a' j j'|) ∧ (∀ l, |c' l| ≤ |artinGaloisDef_1472 a a' j j'|) ∧
              idealProdDef c P = 1 ∧ idealProdDef c' P = 1

def IsFinrankLinIndepNeZeroPred : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, AbelianHeightsNs446.affineHeight (P (Sum.inr j)) ≤ H) → LinearIndependent ℤ ![a, a'] →
          idealProdDef a P = 1 → idealProdDef a' P = 1 → 1 ≤ Q → 50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ c j ≠ 0 ∧ c j' = 0 ∧ c' j = 0 ∧
              c' j' ≠ 0 ∧ (∀ l, |c l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧
                (∀ l, |c' l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ idealProdDef c P = 1 ∧ idealProdDef c' P = 1

def IsArtinGaloisEqPred1760 : Prop := coefficientNorm → ArtinGaloisNs94 → IsTendstoEqZeroPred → IsLinIndepAbsExistsPred → IsTendstoNormEventuallyPred4 ∧ IsFinrankLinIndepNeZeroPred

def IsMvpolyPolyIdealExistsPred152 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsMvpolyPolyIdealEqPred10 p → (∃ i : Fin n, Sum.inl i ∈ zmodDef_58 p) →
    (mvpolyPolyIdealDef_20 p).IsPrime ∧ ringKrullDim (MvPolynomial (Fin n) PolynomialRingsNs360.AlgebraicNumbers ⧸ mvpolyPolyIdealDef_20 p) = 1

def IsIdealEqPred30 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsIdealIdealExistsPred4 p → PolynomialRingsNs360.IsMvpolyPolyPropPred74 (mvpolyPolyIdealDef_20 p)

def IsIdealMemPred12 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), ∀ P ∈ MatrixLinearNs838 p, matrixLinearDef_100 P ∈ PolynomialRingsNs360.mvpolyPolyDef_1024 (mvpolyPolyIdealDef_20 p)

def IsIdealAbsExistsPred12 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsMvpolyPolyIdealEqPred10 p → (∃ i : Fin n, Sum.inl i ∈ zmodDef_58 p) →
    ∀ x : Fin n → ℂ, {P | P ∈ MatrixLinearNs838 p ∧ matrixLinearDef_100 P = x}.Finite

def IsIdealEqPred6 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsIdealIdealExistsPred4 p → (∀ i : Fin n, Sum.inl i ∉ zmodDef_58 p) → IsIdealAbsIdealExistsPred10 p = ∅

def IsArtinGaloisEqPred2038 : Prop :=
  PolynomialRingsNs360.ZilberPinkHolds → IsMvpolyPolyIdealExistsPred152 → IsIdealEqPred30 → IsIdealMemPred12 → IsIdealAbsExistsPred12 → IsIdealEqPred6 → TensorLiouvilleNs66.CoreArithmeticNs3660

def IsArtinGaloisEqPred1416 : Prop := IsMatrixLinearEqPred1664 → IsMvpolyPolyIdealExistsPred152

def IsArtinGaloisEqPred1888 : Prop := IsAbsExistsPred106 → IsTendstoEqZeroPred

def IsArtinGaloisEqPred1034 : Prop := coefficientNorm → ArtinGaloisNs94 → IsAbsExistsPred106 → IsLinIndepAbsExistsPred → IsTendstoEqZeroPred ∧ IsTendstoNormEventuallyPred4 ∧ IsFinrankLinIndepNeZeroPred

def IsArtinGaloisEqPred452 : Prop := PolynomialRingsNs360.ZilberPinkHolds → IsMatrixLinearEqPred1664 → IsIdealEqPred30 → IsIdealAbsExistsPred12 → IsIdealEqPred6 → TensorLiouvilleNs66.CoreArithmeticNs3660

theorem mvpoly_poly_eq_zero_lem_44 : IsIdealMemPred12 := by
  intro n k p P hP
  have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
  show ∀ F ∈ mvpolyPolyIdealDef_20 p, MvPolynomial.aeval (matrixLinearDef_100 P) F = 0
  intro F hF
  have h := hP' _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.aeval_rename] at h
  exact h

example : IsAlgClosed PolynomialRingsNs360.AlgebraicNumbers := inferInstance

theorem artin_galois_eq_lem_4774 {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) :
    artinGaloisDef_1472 a a' j' j = - artinGaloisDef_1472 a a' j j' := by
  unfold artinGaloisDef_1472; ring

theorem artin_galois_le_lem_2492 {k : ℕ} (a : Fin k → ℤ) (j : Fin k) : (a j).natAbs ≤ artinGaloisDef_1140 a :=
  Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ j)

theorem prime_eq_of_ideal_lem_8 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (hp : IsMvpolyPolyIdealEqPred10 p) : (mvpolyPolyIdealDef_20 p).IsPrime := by
  have : p.IsPrime := hp.1
  unfold mvpolyPolyIdealDef_20
  exact Ideal.comap_isPrime _ _

theorem abs_lt_lem_248 (θ : Fin 0 → ℝ) (Q : ℕ) :
    ∃ (u : ℕ) (b : Fin 0 → ℤ), 1 ≤ u ∧ u ≤ Q ^ 0 ∧
      ∀ j : Fin 0, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) :=
  ⟨1, fun j => j.elim0, le_rfl, by rw [pow_zero], fun j => j.elim0⟩

theorem artin_galois_eq_lem_5834 (h : IsArtinGaloisEqPred2038) (hc : IsArtinGaloisEqPred1416) : IsArtinGaloisEqPred452 :=
  fun h_eq_hyp_3170 h_step_hyp_23234 h_le_hyp_12420 hF hC => h h_eq_hyp_3170 (hc h_step_hyp_23234) h_le_hyp_12420 mvpoly_poly_eq_zero_lem_44 hF hC

theorem artin_galois_eq_lem_4564 (h : IsArtinGaloisEqPred1760) (h3 : IsArtinGaloisEqPred1888) : IsArtinGaloisEqPred1034 :=
  fun h1 h2 hD h4 => ⟨h3 hD, (h h1 h2 (h3 hD) h4).1, (h h1 h2 (h3 hD) h4).2⟩

end

end TensorLiouvilleNs66.PolynomialRingsNs1996
