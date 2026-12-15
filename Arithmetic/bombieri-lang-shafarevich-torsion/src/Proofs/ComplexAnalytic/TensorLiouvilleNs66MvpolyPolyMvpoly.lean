import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.PolynomialRings.PolynomialRingsNs360AlgebraicNumbers

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66

noncomputable section

def mvpolyPolyMvpolyDef_206 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℕ :=
  (Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q)).toNat

def IsMvpolyPolyIdealExistsPred108 {n : ℕ} (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, PolynomialRingsNs360.IsCM c ∧ ∀ x ∈ Y, x i = c) ∨
      ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N (x a) (x i)

def defect {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | IsMvpolyPolyIdealExistsPred108 (PolynomialRingsNs360.mvpolyPolyDef_1024 q) r} : ℕ) : ℤ) - (mvpolyPolyMvpolyDef_206 q : ℤ)

def artinGaloisDef_834 (z : ℂ) : ℂ := if h : 0 < z.im then PolynomialRingsNs360.discrDef_12 ⟨z, h⟩ else 0

def artinGaloisDef_534 {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i => artinGaloisDef_834 (z i)

def IsMvpolyPolyAbsEqZeroPred2 {n : ℕ} (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {y | ∀ F ∈ PolynomialRingsNs1066, MvPolynomial.eval y F = 0}

def IsMvpolyPolyPropPred20 {n : ℕ} (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (CoreArithmeticNs782 : Finset (Fin n))
    (g : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (z : Fin n → ℂ) : Prop :=
  artinGaloisDef_534 z ∈ IsMvpolyPolyAbsEqZeroPred2 PolynomialRingsNs1066 ∧ ∀ i : Fin n,
    |(z i).re| ≤ 1 / 2 ∧ 1 ≤ ‖z i‖ ∧ 0 < (z i).im ∧ 0 < (g i).det ∧
      ((g i 0 0 : ℝ) : ℂ) * z (a i) + ((g i 0 1 : ℝ) : ℂ) =
        z i * (((g i 1 0 : ℝ) : ℂ) * z (a i) + ((g i 1 1 : ℝ) : ℂ)) ∧
      (i ∈ CoreArithmeticNs782 → a i = i ∧ g i 1 0 ≠ 0)

def ArtinGaloisNs2220 {n : ℕ} (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (CoreArithmeticNs782 : Finset (Fin n))
    (p : Fin n → ℂ) : Prop :=
  ∃ (g : ℂ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ → Fin n → ℂ),
    (∀ (i : Fin n) (r s : Fin 2), AnalyticOnNhd ℂ (fun w => g w i r s) (Metric.ball 0 2)) ∧
    (∀ i : Fin n, AnalyticOnNhd ℂ (fun w => z w i) (Metric.ball 0 2)) ∧
    z 0 = p ∧ (∃ w ∈ Metric.ball (0 : ℂ) 2, z w ≠ z 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 2, artinGaloisDef_534 (z w) ∈ IsMvpolyPolyAbsEqZeroPred2 PolynomialRingsNs1066 ∧ ∀ i : Fin n,
      0 < (z w i).im ∧ (g w i).det ≠ 0 ∧
        g w i 0 0 * z w (a i) + g w i 0 1 = z w i * (g w i 1 0 * z w (a i) + g w i 1 1) ∧
        (i ∈ CoreArithmeticNs782 → g w i 1 0 ≠ 0)) ∧
    ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 2, MvPolynomial.eval ![g w i r s, g w i' r' s'] H = 0

def IsMvpolyPolyMatrixExistsPred28 : Prop :=
  ∀ (n : ℕ) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (CoreArithmeticNs782 : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ CoreArithmeticNs782 → i ∈ CoreArithmeticNs782) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (MatrixLinearNs1282 : Finset (Fin n → ℂ)),
      (∀ z ∈ MatrixLinearNs1282, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ IsMvpolyPolyPropPred20 PolynomialRingsNs1066 a CoreArithmeticNs782 g z) →
      c * T ^ ε < (MatrixLinearNs1282.card : ℝ) → ∃ p ∈ MatrixLinearNs1282, ArtinGaloisNs2220 PolynomialRingsNs1066 a CoreArithmeticNs782 p

def IsMvpolyPolyIdealExistsPred86 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ defect q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → defect q < e →
            ∃ q' ∈ Qs, q' ≤ q

def IsMvpolyPolyIdealLePred22 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
        ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
          defect q < defect q'}.Finite

def LinearRecurrenceNs164 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ defect q ≤ 0) ∧
          ∀ x ∈ PolynomialRingsNs360.mvpolyPolyDef_1024 p, (∀ i : Fin n, PolynomialRingsNs360.IsCM (x i)) → ∃ q ∈ Qs, x ∈ PolynomialRingsNs360.mvpolyPolyDef_1024 q

def artinGaloisDef_56 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (s : Set F) : ℕ∞ :=
  (AlgebraicIndependent.matroid C F).eRk s

def mvpolyPolyDef_302 {ι F : Type} [Field F] (Q R : ι → F) (i : ι) : F :=
  1728 * Q i ^ 3 / (Q i ^ 3 - R i ^ 2)

def ComplexAnalyticStruct14 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      (Fintype.card ι : ℕ∞) + 1 ≤ artinGaloisDef_56 C (Set.range t) + artinGaloisDef_56 C (Set.range (mvpolyPolyDef_302 Q R)) ∨
        ∃ i k : ι, i ≠ k ∧ artinGaloisDef_56 C {t i, t k} ≤ 1 ∧ artinGaloisDef_56 C {mvpolyPolyDef_302 Q R i, mvpolyPolyDef_302 Q R k} ≤ 1

end

end TensorLiouvilleNs66
