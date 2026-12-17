module
public import Proofs.Measure.MeasurableMeasureIntegral66
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def complexDerivDef_29 (a : ℕ → ℤ) (G : ℂ → ℂ) : Prop :=
  Differentiable ℂ G ∧ ∀ s : ℂ, 2 < s.re → G s = LSeries (fun n => (a n : ℂ)) s

def complexDef_604 {M : ℕ} (f : CuspForm (Gamma0 M) 2) : Prop :=
  ∃ w : ℤˣ, ∀ τ τ' : ℍ, (M : ℂ) * τ * τ' = -1 → f τ' = ((w : ℤ) : ℂ) * M * (τ : ℂ) ^ 2 * f τ

def AuxNs331 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) : Prop :=
  (θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) ∨ (θ = 1 / 4 ∧ complexDef_604 f)

open scoped Classical in
noncomputable def weierstrassFilterDef (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m

open scoped Classical in
noncomputable def aux_decl_123 (W : WeierstrassCurve ℚ) {k : ℕ} (P : Fin k → W.toAffine.Point) : ℝ :=
  (Matrix.of fun i j => (weierstrassFilterDef W (P i + P j) - weierstrassFilterDef W (P i) - weierstrassFilterDef W (P j)) / 2).det

open scoped Classical in
noncomputable def weierstrassCardDef (W : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (AddCommGroup.torsion W.toAffine.Point)

open scoped Classical in
def weierstrassLinIndepComplexDef_5 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), weierstrassComplexDef_33 W L f →
    complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (M : ℝ) ^ (1 / 2 + θ + δ) * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) *
          aux_decl_123 (W.baseChange ℚ) P

def weierstrassPrimeComplexDef : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), weierstrassComplexDef_33 W L f →
    complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) → n ≠ 0 →
        (n : ℝ) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def weierstrassSubmoduleLinIndepDef : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), weierstrassComplexDef_33 W L f →
    complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, weierstrassFilterDef (W.baseChange ℚ) (Q i) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def weierstrassLinIndepComplexDef : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      c * log (auxDef_564 (W.map (Int.castRingHom ℂ))) ^ k ≤ aux_decl_123 (W.baseChange ℚ) P

def auxDef_10935 : Prop := aux_decl_844 → weierstrassLinIndepComplexDef_5 ∧ weierstrassPrimeComplexDef ∧ weierstrassSubmoduleLinIndepDef ∧ weierstrassLinIndepComplexDef

def complexDef_469 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → AuxNs4803 f a →
    (∃ G, complexDerivDef_29 a G) ∧ ∀ G, complexDerivDef_29 a G → ∀ s : ℂ,
      MellinConvergent (fun t : ℝ => f (ofComplex (Complex.I * t))) s ∧
      G s = (2 * π : ℂ) ^ s / Complex.Gamma s * mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s

def complexDef_505 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → AuxNs4803 f a →
    cardDef_11 a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def auxDef_7639 : Prop := complexNormExpDef_2 → AuxNs2166 → measurableComplexDef → auxDef_9873 → complexDef_505

def complexNormExpDef_16 : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def complexNormExpDef_8 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → AuxNs4803 f a →
    cardDef_11 a → complexDerivDef_29 a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def auxDef_12571 : Prop := complexDef_469 → complexDef_505 → complexNormExpDef_16 → complexNormExpDef_8

def complexDerivNormDef_20 : Prop :=
  ∀ A δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G →
    (∀ s : ℂ, 1 < s.re → G s ≠ 0) → (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * exp (δ * m)

def complexDerivNormDef_3 : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ)
    (θ : ℝ), 1 ≤ M → AuxNs4803 f a → a 1 = 1 → cardDef_11 a → complexDerivDef_29 a G →
    AuxNs331 f G θ → ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ)

def complexNormDef_23 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ),
    1 ≤ M → AuxNs4803 f a → cardDef_11 a → complexDerivDef_29 a G → complexDef_604 f →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * (M : ℝ) ^ (1 / 4 + δ)

def auxDef_6002 : Prop := complexDef_469 → AuxNs6130 → complexNormDef_23

def auxDef_8408 : Prop := complexNormExpDef_8 → complexDerivNormDef_20 → complexNormDef_23 → complexDerivNormDef_3

def weierstrassPrimeComplexDef_2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M l : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M →
    weierstrassPrimeDef_23 W a → AuxNs4803 f a → complexDerivDef_29 a G → l.Prime → ¬ l ∣ M → ¬ (l : ℤ) ∣ W.Δ →
      ∃ γ ∈ Gamma0 M, ((l + 1 - aux_sym_1277 W l : ℤ) : ℂ) * G 1 = aux_sym_10246 a (γ • I) - aux_sym_10246 a I

def auxDef_13437 : Prop := complexDef_469 → AuxNs1700 → weierstrassPrimeComplexDef_2

def primeLogDef_2 : Prop :=
  ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def auxDef_5798 : Prop :=
  AuxNs1978 → AuxNs4869 → weierstrassPrimeDef_13 → weierstrassDef_51 → weierstrassComplexLogDef_5 → weierstrassPrimeComplexDef_2 →
    primeLogDef_2 → complexDerivNormDef_3 → weierstrassComplexNormDef_8 → weierstrassPrimeComplexDef

def matrixDetSumDef : Prop :=
  ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm → 0 < μ →
    (∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, B i j * v i * v j) →
      ∃ U : GL (Fin k) ℤ, ∏ l, ∑ i, ∑ j, B i j * U l i * U l j ≤ (4 / 3) ^ (k * (k - 1) / 2) * B.det

open scoped Classical in
def weierstrassComplexLogDef_3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ auxDef_2138 A B), aux_sym_2112 A B ≠ 0 ∧ aux_sym_1463 A B ∧
      c * log (auxDef_564 (W.map (Int.castRingHom ℂ))) ≤ logDef_64 A B ∧
      ∀ P, weierstrassFilterDef (W.baseChange ℚ) P = filterDef_7 (e P)

def auxDef_2238 : Prop := weierstrassDef_67 → tendstoNhdsFilterDef_2 → weierstrassComplexLogDef_3

def auxDef_5591 : Prop :=
  weierstrassComplexLogDef_3 → auxDef_3177 → auxDef_12976 → matrixDetSumDef → weierstrassLinIndepComplexDef

def auxDef_1347 : Prop :=
  AuxNs1978 → AuxNs4869 → weierstrassDef_51 → complexDerivNormDef_3 → weierstrassComplexNormDef_8 →
    weierstrassComplexLogDef_3 → finsetCardDef_36 → weierstrassLinIndepComplexDef → weierstrassLinIndepComplexDef_5

def auxDef_11850 : Prop :=
  weierstrassLinIndepComplexDef_5 → weierstrassDef_37 → weierstrassComplexLogDef_3 → auxDef_3177 → auxDef_12976 → matrixDetSumDef →
    weierstrassSubmoduleLinIndepDef

end AuxNs3019
