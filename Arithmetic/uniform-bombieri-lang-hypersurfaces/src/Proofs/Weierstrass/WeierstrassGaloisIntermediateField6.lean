module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField12

@[expose] public section

namespace AuxNs3019.AuxNs6114

open aux_sym_4157 Real Module Matrix Complex
open scoped Classical

def weierstrassGaloisIntermediateFieldDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W), 5 ≤ p → weierstrassZmodDef_3 W p e → ¬ weierstrassMatrixZmodDef_4 W p →
      ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ matrixZmodDef_34 A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, aux_sym_5431 W σ (e a) = e (a ᵥ* g)

def AuxNs4695 : Prop := matrixSubgroupZmodDef_6 → matrixDetTraceDef_8 → weierstrassGaloisIntermediateFieldDef_6

def weierstrassIntermediateFieldNumberFieldDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    weierstrassRingHomComplexDef_3 W → 5 ≤ p → ¬ weierstrassMatrixZmodDef_4 W p →
      ∃ (L : IntermediateField ℚ aux_sym_335) (_ : NumberField L) (j : L) (Λ : PeriodPair)
        (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), finrank ℚ L ≤ 4320 * finrank ℚ F ∧
        ht j = ht (aux_sym_4971 W) ∧ AuxStruct253 Λ ∧ complexDef_535 Λ ∧ matrixZmodDef_34 A ∧
        weierstrassGaloisIntermediateFieldDef_12 L j Λ A

def auxDef_11398 : Prop :=
  weierstrassComplexDef_31 → weierstrassComplexDef_6 → weierstrassNumberFieldZmodDef → weierstrassGaloisIntermediateFieldDef_6 → weierstrassIntermediateFieldNumberFieldDef_6

def AuxNs5452 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), p.Prime → 5 ≤ p →
    weierstrassDef_14 W p → ¬ weierstrassMatrixZmodDef_4 W p

def AuxNs5830 : Prop := weierstrassIntermediateFieldNumberFieldDef_6 → intermediateFieldNumberFieldMatrixDef_8 → AuxNs5452 → auxDef_7105

def weierstrassDef_4 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (m : ℕ) (x y : K) (h),
    IsNonarchimedean v → v W.a₁ ≤ 1 → v W.a₂ ≤ 1 → v W.a₃ ≤ 1 → v W.a₄ ≤ 1 → v W.a₆ ≤ 1 →
    m • (.some x y h : W.toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ 1

def AuxNs6443 : Prop :=
  ∀ Λ : PeriodPair, AuxStruct253 Λ →
    (∀ (z : ℂ) (δ : ℝ), 0 < δ → (∀ ω ∈ Λ.lattice, δ ≤ ‖z - ω‖) →
      ‖Λ.weierstrassP z‖ ≤ δ⁻¹ ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2) ∧
    ∀ R : ℝ, 1 ≤ R → ∑' v : Fin 2 → ℤ, (if R ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) ≤
      30 / (R ^ 2 * ‖Λ.ω₁‖ ^ 4)

def weierstrassNormExpDef : Prop :=
  ∀ Λ : PeriodPair, 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 ≠ 0 ∧ (1 ≤ |(Λ.ω₂ / Λ.ω₁).im| →
    ‖6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2‖ ≤
      10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * Real.exp (-π * |(Λ.ω₂ / Λ.ω₁).im|))

def weierstrassComplexNormDef_6 : Prop :=
  ∀ (c₄ c₆ x y : ℂ) (m : ℕ) (h), c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (⟨0, 0, 0, -27 * c₄, -54 * c₆⟩ : WeierstrassCurve ℂ).toAffine.Point) = 0 →
      ‖x‖ ≤ 10 ^ 9 * m ^ 2 * max 1 ‖c₄‖

def auxDef_4465 : Prop :=
  weierstrassComplexDef_31 → weierstrassComplexDef_6 → weierstrassComplexNormDef_2 → AuxNs6443 → weierstrassNormExpDef → weierstrassComplexNormDef_6

def weierstrassIntermediateFieldNumberFieldDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ aux_sym_335) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (l : ℝ), 3 ≤ p → AuxStruct253 Λ →
    weierstrassGaloisIntermediateFieldDef_12 L j Λ A → l = aux_sym_226 (finrank ℚ L) (ht j) p →
      ‖Λ.ω₂ / Λ.ω₁‖ ≤ l ∧ ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100) ∧
      ∀ (ι : Type) (P : MvPolynomial ι ℤ) (val : ι → ℂ) (γ : L), (∀ i, val i = Λ.g₂ / 2 ∨
        ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), val i = Λ.weierstrassP (aux_sym_8280 Λ h a) ∨
          val i = Λ.derivWeierstrassP (aux_sym_8280 Λ h a)) →
        ((γ : aux_sym_335) : ℂ) = MvPolynomial.aeval val P → γ ≠ 0 →
          -(finrank ℚ L * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) + l / 10 * P.totalDegree) ≤
            Real.log ‖((γ : aux_sym_335) : ℂ)‖

def auxDef_4472 : Prop :=
  weierstrassComplexDef_6 → weierstrassComplexNormDef_2 → weierstrassNormExpDef → weierstrassDef_4 → weierstrassComplexNormDef_6 →
    weierstrassIntermediateFieldNumberFieldDef_3

def intermediateFieldNumberFieldFinrankDef_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ aux_sym_335) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ℤ), AuxStruct253 Λ → (fun i => (ν i : ZMod p)) ≠ 0 →
    weierstrassGaloisIntermediateFieldDef_12 L j Λ (matrixZmodDef_41 fun i => (ν i : ZMod p)) →
    aux_sym_226 (finrank ℚ L) (ht j) p ^ 30 < p → p < max (ν 0).natAbs (ν 1).natAbs ^ 4

def auxDef_14066 : Prop := weierstrassNormExpDef → weierstrassIntermediateFieldNumberFieldDef_3 → intermediateFieldNumberFieldFinrankDef_12

def AuxNs506 : Prop :=
  ∀ (n : Type) [Fintype n] (M : Matrix n n ℂ), ‖M.trace‖ ^ 2 ≤ M.rank * ∑ i, ∑ k, ‖M i k‖ ^ 2

noncomputable def weierstrassZmodComplexDef_3 {p : ℕ} (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) : ℂ :=
  ∑ a ∈ s, (6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2 - Λ.g₂ / 2)

def matrixLinIndepZmodDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 10 ^ 8 ≤ p →
    AuxStruct253 Λ → matrixZmodDef_34 A → (∀ ν : Fin 2 → ℤ, (fun i => (ν i : ZMod p)) ≠ 0 →
      A = matrixZmodDef_41 (fun i => (ν i : ZMod p)) → p < max (ν 0).natAbs (ν 1).natAbs ^ 4) →
      ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
        p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
        (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
        LinearIndependent ℂ fun i m => weierstrassZmodComplexDef_3 Λ (S i m)

def auxDef_856 : Prop := AuxNs506 → AuxNs6443 → matrixLinIndepZmodDef_2

def AuxNs5411 : Prop :=
  ∀ k : ℕ, ∃ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ k + 1 ∧
    ∑ m ∈ P.support, (P.coeff m).natAbs ≤ 7 ^ k * k.factorial ∧ ∀ (Λ : PeriodPair), ∀ z ∉ Λ.lattice,
      iteratedDeriv k Λ.weierstrassP z =
        MvPolynomial.aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] P

def intermediateFieldNumberFieldMatrixDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ aux_sym_335) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → AuxStruct253 Λ → weierstrassGaloisIntermediateFieldDef_12 L j Λ A → N ≤ p ^ 4 → T ≤ p ^ 2 →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) → (∀ i, |b i| ≤ 2 ^ T) → a ≤ T →
    k < T → matrixZmodComplexDef_19 Λ (∑ i, (b i : ℂ) • fun m => weierstrassZmodComplexDef_3 Λ (S i m)) ![1, (a : ℕ)] k = 0 ∨
      Real.exp (-(aux_sym_226 (finrank ℚ L) (ht j) p ^ 2 * T / 10)) ≤
        ‖matrixZmodComplexDef_19 Λ (∑ i, (b i : ℂ) • fun m => weierstrassZmodComplexDef_3 Λ (S i m)) ![1, (a : ℕ)] k‖

def auxDef_7930 : Prop := AuxNs5411 → weierstrassIntermediateFieldNumberFieldDef_3 → intermediateFieldNumberFieldMatrixDef_6

def AuxNs5036 : Prop :=
  AuxNs6443 → weierstrassComplexNormDef_2 → weierstrassIntermediateFieldNumberFieldDef_3 → intermediateFieldNumberFieldFinrankDef_12 → matrixLinIndepZmodDef_2 → intermediateFieldNumberFieldMatrixDef_6 →
    matrixZmodPrimeDef_25 → auxDef_6928 → intermediateFieldNumberFieldMatrixDef_8

def AuxNs6621 : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 ≤ Y → AnalyticOnNhd ℂ φ {t | |t.im| ≤ Y} →
    (∀ t, |t.im| ≤ Y → φ (t + 1) = φ t ∧ ‖φ t‖ ≤ M) → (∀ i < n, ‖φ ((i : ℕ) / n)‖ ≤ ε) →
    ∀ t : ℂ, |t.im| ≤ 1 / n → ‖φ t‖ ≤ 60 * n * ε + 30 * M * Real.exp (-π * n * Y)

def auxDef_9870 : Prop :=
  ∀ (φ : ℂ → ℂ) (r M ε : ℝ) (n : ℕ), 1 ≤ n → 0 < r → r ≤ 1 / 2 →
    AnalyticOnNhd ℂ φ (Metric.closedBall 0 1) → (∀ s, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ i < n, ‖φ (r * cexp (2 * π * I * (i : ℕ) / n))‖ ≤ ε) →
    ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def weierstrassZmodComplexDef_2 : Prop :=
  ∀ (p : ℕ) (Λ : PeriodPair) (l Y : ℝ) (ω : ℂ), Odd p → AuxStruct253 Λ → 10 ≤ l → l ≤ Y →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ω = Λ.ω₁ ∨ ω = Λ.ω₂ → ∃ (S : ℂ → ℂ) (G : (Fin 2 → ZMod p) → ℂ → ℂ),
      (∀ t, S (t + 1) = S t) ∧ (∀ t, ‖t‖ ≤ 1 / (8 * l) → (8 * l) ^ (-(12 * l * Y)) ≤ ‖S t‖) ∧ ∀ a,
        AnalyticOnNhd ℂ (G a) {t | |t.im| ≤ Y + 1} ∧ ∀ t : ℂ, |t.im| ≤ Y + 1 →
          ‖G a t‖ ≤ (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) ∧
          (ω / 2 + t * ω / p + aux_sym_728 Λ a ∉ Λ.lattice →
            G a t = S t * Λ.weierstrassP (ω / 2 + t * ω / p + aux_sym_728 Λ a))

def AuxNs4024 : Prop := AuxNs6443 → weierstrassZmodComplexDef_2

def AuxNs4313 : Prop :=
  ∀ (N H : ℕ) (ι : Type) [Fintype ι] (u : ι → Fin N → ℂ) (M ε : ℝ), 0 < ε → ε ≤ M →
    (∀ i, H * ∑ k, ‖u i k‖ ≤ M) → (5 * M / ε) ^ (2 * Fintype.card ι) < (H + 1 : ℝ) ^ N →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ (∀ k, |b k| ≤ H) ∧ ∀ i, ‖∑ k, (b k : ℂ) * u i k‖ ≤ ε

def AuxNs2353 : Prop := AuxNs6621 → auxDef_9870 → weierstrassZmodComplexDef_2 → AuxNs4313 → matrixZmodPrimeDef_25

end AuxNs3019.AuxNs6114
