import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
open NumberField Height MvPolynomial Module

def abelianHeightsDef_194 (r n : ℕ) : ℕ := ((r + 1) * n) ^ r

def IsSuppCoeffNatDegLePred (r n : ℕ) : ℕ := (r + 1) * n * abelianHeightsDef_194 r n

def coreArithmeticDef_404 (r n : ℕ) : ℕ := (IsSuppCoeffNatDegLePred r n + 1) ^ r

def abelianHeightsDef_460 (n : ℕ) : ℕ := n * (n + 1) ^ n

def abelianHeightsDef_112 (r n : ℕ) : ℕ :=
  coreArithmeticDef_404 r n ^ coreArithmeticDef_404 r n * ((n + 1) ^ r * abelianHeightsDef_460 n) ^ (r * abelianHeightsDef_194 r n * coreArithmeticDef_404 r n)

def mvpolyPolyMatrixDef_98 (r n : ℕ) : ℕ := n * r * abelianHeightsDef_194 r n * coreArithmeticDef_404 r n

def matrixMvpolyPolyDef_2 {F : Type} [Field F] {r : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (D M : ℕ) :
    Matrix (Fin r → Fin (M + 1)) ((Fin r → Fin (D + 1)) × Fin (D + 1)) F :=
  Matrix.of fun γ col => ((∏ i, f i ^ (col.1 i : ℕ)) * X j ^ (col.2 : ℕ)).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))

def mvpolyPolyMvpolyDef_296 {κ τ F : Type} [Field F] [DecidableEq τ] {r : ℕ} (c : κ → F) (s : τ) (e : Fin r ≃ {t // t ≠ s})
    (R : κ ⊕ τ → MvPolynomial (κ ⊕ τ) ℤ) (i : Fin r) : MvPolynomial (Fin r) F :=
  aeval (Sum.elim (fun k => C (c k)) fun t => if h : t = s then 1 else X (e.symm ⟨t, h⟩)) (R (.inr (e i).1))

def LogHeightFinrankCardStruct : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (n : ℕ) (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (s : τ),
  Fintype.card (κ ⊕ τ) ≤ n → z s = 1 → (c = 0 ∨ ∃ k, c k = 1) → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    logHeight z ≤ abelianHeightsDef_638 n * (logHeight c + finrank ℚ F)

def WittSubspaceEvalNs2 : Prop := LogHeightFinrankCardStruct → AbelianHeightsNs284

def MatrixLinearNs438 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  z s = 1 → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    (∀ i, eval (fun i => z (e i).1) (mvpolyPolyMvpolyDef_296 c s e S.R i) = 0) ∧
      (Matrix.of fun i j => eval (fun i => z (e i).1) (pderiv j (mvpolyPolyMvpolyDef_296 c s e S.R i))).det ≠ 0

def PolynomialRingsNs1026 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i, (mvpolyPolyMvpolyDef_296 c s e S.R i).totalDegree ≤ n

def CardCoeffStruct8 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : MatrixLinearStateNs Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s})
  (v : AbsoluteValue F ℝ), Fintype.card (κ ⊕ τ) ≤ n → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i γ,
    v ((mvpolyPolyMvpolyDef_296 c s e S.R i).coeff γ) ≤ abelianHeightsDef_460 n * max 1 (⨆ k, v (c k)) ^ n ∧
      (IsNonarchimedean v → v ((mvpolyPolyMvpolyDef_296 c s e S.R i).coeff γ) ≤ max 1 (⨆ k, v (c k)) ^ n)

def CoreArithmeticNs2836 : Prop := ∀ r n : ℕ, 1 ≤ n →
  Fintype.card (Fin r → Fin (IsSuppCoeffNatDegLePred r n + 1)) < Fintype.card ((Fin r → Fin (abelianHeightsDef_194 r n + 1)) × Fin (abelianHeightsDef_194 r n + 1))

def IsMvpolyPolyEqPred78 : Prop := ∀ (F : Type) [Field F] (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F) (a : Fin r → F)
  (j : Fin r), 1 ≤ n → (∀ i, (f i).totalDegree ≤ n) → (∀ i, eval a (f i) = 0) →
  (Matrix.of fun i k => eval a (pderiv k (f i))).det ≠ 0 →
    ∃ p : Polynomial F, p ≠ 0 ∧ p.eval (a j) = 0 ∧ ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (polynomial_rings_eq_lem_4394 : Fin m → Fin r → Fin (IsSuppCoeffNatDegLePred r n + 1))
        (det_ne_zero_of_lin_indep_lem : Fin m → (Fin r → Fin (abelianHeightsDef_194 r n + 1)) × Fin (abelianHeightsDef_194 r n + 1)), m ≤ coreArithmeticDef_404 r n ∧
        (p.coeff k = ((matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n)).submatrix polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem).det ∨
          p.coeff k = -((matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n)).submatrix polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem).det)

def IsAbelianHeightsEqPred156 : Prop := CoreArithmeticNs2836 → MatrixLinearNs1160 → PolynomialRingsNs620 → IsMvpolyPolyEqPred78

def PolynomialRingsNs580 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (A : ℝ), 1 ≤ A → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ A) → ∀ γ col,
    v (matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n) γ col) ≤ ((n + 1) ^ r * A) ^ (r * abelianHeightsDef_194 r n)

def PolynomialRingsNs466 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ)
  (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (A : ℝ), IsNonarchimedean v → 1 ≤ A → (∀ i γ, v ((f i).coeff γ) ≤ A) →
    ∀ γ col, v (matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n) γ col) ≤ A ^ (r * abelianHeightsDef_194 r n)

def MatrixLinearNs960 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (m : ℕ) (M : Matrix (Fin m) (Fin m) F)
  (x : ℝ), IsNonarchimedean v → 1 ≤ x → (∀ i j, v (M i j) ≤ x) → v M.det ≤ x ^ m

def MvpolyPolyDetStruct6 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (B : ℝ), 1 ≤ n → 1 ≤ B → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ abelianHeightsDef_460 n * B ^ n) →
  ∀ (m : ℕ) (polynomial_rings_eq_lem_4394 : Fin m → Fin r → Fin (IsSuppCoeffNatDegLePred r n + 1))
    (det_ne_zero_of_lin_indep_lem : Fin m → (Fin r → Fin (abelianHeightsDef_194 r n + 1)) × Fin (abelianHeightsDef_194 r n + 1)), m ≤ coreArithmeticDef_404 r n →
    v ((matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n)).submatrix polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem).det ≤ abelianHeightsDef_112 r n * B ^ mvpolyPolyMatrixDef_98 r n ∧
      (IsNonarchimedean v → (∀ i γ, v ((f i).coeff γ) ≤ B ^ n) →
        v ((matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n)).submatrix polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem).det ≤ B ^ mvpolyPolyMatrixDef_98 r n)

def MatrixLinearNs1004 : Prop := PolynomialRingsNs580 → PolynomialRingsNs466 → MatrixLinearNs960 → MvpolyPolyDetStruct6

def AbelianHeightsNs158 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (a : F), p ≠ 0 → p.eval a = 0 →
  logHeight ![a, 1] ≤ logHeight (fun k : Fin (p.natDegree + 1) => p.coeff k) + finrank ℚ F * Real.log 2

def AbelianHeightsNs236 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (u : ι → F)
  (b : κ → F) (A : ℝ) (E : ℕ), 1 ≤ A →
  (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), ∀ k, v (u k) ≤ A * max 1 (⨆ i, v (b i)) ^ E) →
  (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), ∀ k, v (u k) ≤ max 1 (⨆ i, v (b i)) ^ E) →
    logHeight u ≤ finrank ℚ F * Real.log A + E * logHeight (Sum.elim (fun _ : Unit => (1 : F)) b)

def AbelianHeightsNs292 : Prop := ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (b : κ → F),
  (b = 0 ∨ ∃ k, b k = 1) → logHeight (Sum.elim (fun _ : Unit => (1 : F)) b) = logHeight b

def AbelianHeightsNs64 : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : Type) [Fintype τ] (z : τ → F) (s : τ), z s = 1 →
  logHeight z ≤ ∑ t, logHeight ![z t, 1]

def IsLogLePred12 : Prop := ∀ r n : ℕ, 1 ≤ n → r + 1 ≤ n →
  Real.log (abelianHeightsDef_112 r n) ≤ (coreArithmeticDef_404 r n * (r * (IsSuppCoeffNatDegLePred r n + 1)) + r * abelianHeightsDef_194 r n * coreArithmeticDef_404 r n * (2 * n * (n + 1)) : ℕ)

def IsAbelianHeightsLePred98 : Prop := ∀ n r : ℕ, 1 ≤ n → r + 1 ≤ n →
  r * mvpolyPolyMatrixDef_98 r n ≤ abelianHeightsDef_638 n ∧
    r * (coreArithmeticDef_404 r n * (r * (IsSuppCoeffNatDegLePred r n + 1)) + r * abelianHeightsDef_194 r n * coreArithmeticDef_404 r n * (2 * n * (n + 1)) + 1) ≤ abelianHeightsDef_638 n

def AbelianHeightsNs424 : Prop := MatrixLinearNs438 → PolynomialRingsNs1026 → CardCoeffStruct8 → IsMvpolyPolyEqPred78 → MvpolyPolyDetStruct6 → AbelianHeightsNs158 →
  AbelianHeightsNs236 → AbelianHeightsNs292 → AbelianHeightsNs64 → IsLogLePred12 → IsAbelianHeightsLePred98 → LogHeightFinrankCardStruct

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
