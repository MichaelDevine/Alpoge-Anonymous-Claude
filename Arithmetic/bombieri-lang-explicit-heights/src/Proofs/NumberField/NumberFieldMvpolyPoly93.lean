import Proofs.NumberField.NumberFieldMvpolyPoly8

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs3282
open NumberField Height MvPolynomial Module

def auxDef_2815 (r n : ℕ) : ℕ := ((r + 1) * n) ^ r

def auxDef_811 (r n : ℕ) : ℕ := (r + 1) * n * auxDef_2815 r n

def auxDef_1875 (r n : ℕ) : ℕ := (auxDef_811 r n + 1) ^ r

def auxDef_7239 (n : ℕ) : ℕ := n * (n + 1) ^ n

def auxDef_1556 (r n : ℕ) : ℕ :=
  auxDef_1875 r n ^ auxDef_1875 r n * ((n + 1) ^ r * auxDef_7239 n) ^ (r * auxDef_2815 r n * auxDef_1875 r n)

def auxDef_9623 (r n : ℕ) : ℕ := n * r * auxDef_2815 r n * auxDef_1875 r n

def mvpolyMatrixCoeffDef {F : Type} [Field F] {r : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (D M : ℕ) :
    Matrix (Fin r → Fin (M + 1)) ((Fin r → Fin (D + 1)) × Fin (D + 1)) F :=
  Matrix.of fun γ col => ((∏ i, f i ^ (col.1 i : ℕ)) * X j ^ (col.2 : ℕ)).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))

def mvpolyAevalDef_72 {κ τ F : Type} [Field F] [DecidableEq τ] {r : ℕ} (c : κ → F) (s : τ) (e : Fin r ≃ {t // t ≠ s})
    (R : κ ⊕ τ → MvPolynomial (κ ⊕ τ) ℤ) (i : Fin r) : MvPolynomial (Fin r) F :=
  aeval (Sum.elim (fun k => C (c k)) fun t => if h : t = s then 1 else X (e.symm ⟨t, h⟩)) (R (.inr (e i).1))

def numberFieldFinrankCardDef_3 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (n : ℕ) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (s : τ),
  Fintype.card (κ ⊕ τ) ≤ n → z s = 1 → (c = 0 ∨ ∃ k, c k = 1) → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    logHeight z ≤ auxDef_10462 n * (logHeight c + finrank ℚ F)

def AuxNs1493 : Prop := numberFieldFinrankCardDef_3 → AuxNs3282

def AuxNs1211 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  z s = 1 → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    (∀ i, eval (fun i => z (e i).1) (mvpolyAevalDef_72 c s e S.R i) = 0) ∧
      (Matrix.of fun i j => eval (fun i => z (e i).1) (pderiv j (mvpolyAevalDef_72 c s e S.R i))).det ≠ 0

def AuxNs3059 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i, (mvpolyAevalDef_72 c s e S.R i).totalDegree ≤ n

def cardCoeffISupDef : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s})
  (v : AbsoluteValue F ℝ), Fintype.card (κ ⊕ τ) ≤ n → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i γ,
    v ((mvpolyAevalDef_72 c s e S.R i).coeff γ) ≤ auxDef_7239 n * max 1 (⨆ k, v (c k)) ^ n ∧
      (IsNonarchimedean v → v ((mvpolyAevalDef_72 c s e S.R i).coeff γ) ≤ max 1 (⨆ k, v (c k)) ^ n)

def AuxNs4845 : Prop := ∀ r n : ℕ, 1 ≤ n →
  Fintype.card (Fin r → Fin (auxDef_811 r n + 1)) < Fintype.card ((Fin r → Fin (auxDef_2815 r n + 1)) × Fin (auxDef_2815 r n + 1))

def mvpolyCoeffDef_10 : Prop := ∀ (F : Type) [Field F] (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F) (a : Fin r → F)
  (j : Fin r), 1 ≤ n → (∀ i, (f i).totalDegree ≤ n) → (∀ i, eval a (f i) = 0) →
  (Matrix.of fun i k => eval a (pderiv k (f i))).det ≠ 0 →
    ∃ p : Polynomial F, p ≠ 0 ∧ p.eval (a j) = 0 ∧ ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (aux_sym_6674 : Fin m → Fin r → Fin (auxDef_811 r n + 1))
        (aux_sym_3327 : Fin m → (Fin r → Fin (auxDef_2815 r n + 1)) × Fin (auxDef_2815 r n + 1)), m ≤ auxDef_1875 r n ∧
        (p.coeff k = ((mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n)).submatrix aux_sym_6674 aux_sym_3327).det ∨
          p.coeff k = -((mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n)).submatrix aux_sym_6674 aux_sym_3327).det)

def auxDef_2082 : Prop := AuxNs4845 → AuxNs2985 → AuxNs1932 → mvpolyCoeffDef_10

def AuxNs1841 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (A : ℝ), 1 ≤ A → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ A) → ∀ γ col,
    v (mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n) γ col) ≤ ((n + 1) ^ r * A) ^ (r * auxDef_2815 r n)

def AuxNs1454 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ)
  (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (A : ℝ), IsNonarchimedean v → 1 ≤ A → (∀ i γ, v ((f i).coeff γ) ≤ A) →
    ∀ γ col, v (mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n) γ col) ≤ A ^ (r * auxDef_2815 r n)

def AuxNs2439 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (m : ℕ) (M : Matrix (Fin m) (Fin m) F)
  (x : ℝ), IsNonarchimedean v → 1 ≤ x → (∀ i j, v (M i j) ≤ x) → v M.det ≤ x ^ m

def mvpolyDetCoeffDef : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (B : ℝ), 1 ≤ n → 1 ≤ B → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ auxDef_7239 n * B ^ n) →
  ∀ (m : ℕ) (aux_sym_6674 : Fin m → Fin r → Fin (auxDef_811 r n + 1))
    (aux_sym_3327 : Fin m → (Fin r → Fin (auxDef_2815 r n + 1)) × Fin (auxDef_2815 r n + 1)), m ≤ auxDef_1875 r n →
    v ((mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n)).submatrix aux_sym_6674 aux_sym_3327).det ≤ auxDef_1556 r n * B ^ auxDef_9623 r n ∧
      (IsNonarchimedean v → (∀ i γ, v ((f i).coeff γ) ≤ B ^ n) →
        v ((mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n)).submatrix aux_sym_6674 aux_sym_3327).det ≤ B ^ auxDef_9623 r n)

def AuxNs2593 : Prop := AuxNs1841 → AuxNs1454 → AuxNs2439 → mvpolyDetCoeffDef

def AuxNs1919 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (a : F), p ≠ 0 → p.eval a = 0 →
  logHeight ![a, 1] ≤ logHeight (fun k : Fin (p.natDegree + 1) => p.coeff k) + finrank ℚ F * Real.log 2

def AuxNs2856 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (u : ι → F)
  (b : κ → F) (A : ℝ) (E : ℕ), 1 ≤ A →
  (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), ∀ k, v (u k) ≤ A * max 1 (⨆ i, v (b i)) ^ E) →
  (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), ∀ k, v (u k) ≤ max 1 (⨆ i, v (b i)) ^ E) →
    logHeight u ≤ finrank ℚ F * Real.log A + E * logHeight (Sum.elim (fun _ : Unit => (1 : F)) b)

def AuxNs3414 : Prop := ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (b : κ → F),
  (b = 0 ∨ ∃ k, b k = 1) → logHeight (Sum.elim (fun _ : Unit => (1 : F)) b) = logHeight b

def AuxNs878 : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : Type) [Fintype τ] (z : τ → F) (s : τ), z s = 1 →
  logHeight z ≤ ∑ t, logHeight ![z t, 1]

def logDef_27 : Prop := ∀ r n : ℕ, 1 ≤ n → r + 1 ≤ n →
  Real.log (auxDef_1556 r n) ≤ (auxDef_1875 r n * (r * (auxDef_811 r n + 1)) + r * auxDef_2815 r n * auxDef_1875 r n * (2 * n * (n + 1)) : ℕ)

def auxDef_12633 : Prop := ∀ n r : ℕ, 1 ≤ n → r + 1 ≤ n →
  r * auxDef_9623 r n ≤ auxDef_10462 n ∧
    r * (auxDef_1875 r n * (r * (auxDef_811 r n + 1)) + r * auxDef_2815 r n * auxDef_1875 r n * (2 * n * (n + 1)) + 1) ≤ auxDef_10462 n

def AuxNs4884 : Prop := AuxNs1211 → AuxNs3059 → cardCoeffISupDef → mvpolyCoeffDef_10 → mvpolyDetCoeffDef → AuxNs1919 →
  AuxNs2856 → AuxNs3414 → AuxNs878 → logDef_27 → auxDef_12633 → numberFieldFinrankCardDef_3

end aux_sym_5167.AuxNs409.AuxNs3282
