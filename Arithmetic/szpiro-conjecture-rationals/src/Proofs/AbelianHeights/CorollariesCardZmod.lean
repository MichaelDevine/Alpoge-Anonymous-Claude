module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def cardZmodDef (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  p - Nat.card {z : ZMod p × ZMod p // (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2}

def abelianHeightsDef_278 (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ := if (p : ℤ) ∣ W.Δ then 0 else 1

def IsPrimeEqZeroPred6 (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ p n : ℕ, p.Prime →
    a (p * n) = cardZmodDef W p * a n - if p ∣ n then abelianHeightsDef_278 W p * p * a (n / p) else 0

def CoreArithmeticNs2810 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ)

noncomputable def sumDef_622 (a : ℕ → ℤ) (q : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) / n * q ^ n

noncomputable def abelianHeightsDef_800 (a : ℕ → ℤ) (τ : ℍ) : ℂ := sumDef_622 a (Function.Periodic.qParam 1 τ)

def IsAbelianHeightsMemPred4 (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : Prop :=
  ∀ γ ∈ Γ, ∀ τ : ℍ, c * (abelianHeightsDef_800 a (γ • τ) - abelianHeightsDef_800 a τ) ∈ L.lattice

noncomputable def IsNcardAbsExistsPred38 (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : ℕ∞ :=
  ⨆ w : ℂ, {x : MulAction.orbitRel.Quotient Γ ℍ |
    ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * abelianHeightsDef_800 a τ - w ∈ L.lattice}.encard

noncomputable def normSumIntegralDef {M : ℕ} (f : CuspForm (Gamma0 M) 2) : ℝ :=
  ∑ᶠ σ : SL(2, ℤ) ⧸ Gamma0 M, ∫ z in ((↑) : ℍ → ℂ) '' ModularGroup.fd,
    ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z)‖ ^ 2

def IsAbelianHeightsPropPred32 (W : WeierstrassCurve ℤ) (L : PeriodPair) {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    Prop :=
  W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧ IsAbelianHeightsEqPred336 (W.map (Int.castRingHom ℂ)) L ∧ 1 ≤ M ∧
    CoreArithmeticNs2810 f (W.baseChange ℚ).LFunction

def IsAbelianHeightsExistsPred64 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), IsAbelianHeightsPropPred32 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ IsAbelianHeightsMemPred4 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        IsNcardAbsExistsPred38 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧ (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ)

def IsAbelianHeightsEqPred742 : Prop := IsAbelianHeightsExistsPred226 → IsAbelianHeightsExistsPred64

def IsAbelianHeightsExistsPred110 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → IsAbelianHeightsEqPred336 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    IsPrimeEqZeroPred6 W a → CoreArithmeticNs2810 f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ IsAbelianHeightsMemPred4 (Gamma0 M) a c L

def IsAbelianHeightsExistsPred232 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → CoreArithmeticNs2810 f a → IsAbelianHeightsMemPred4 (Gamma0 M) a c L →
      ∃ D : ℕ, IsNcardAbsExistsPred38 (Gamma0 M) a c L = D ∧
        D * absDef_354 L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * normSumIntegralDef f

def IsAbelianHeightsNeZeroPred82 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c D : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → CoreArithmeticNs2810 f a → IsAbelianHeightsMemPred4 (Gamma0 M) a c L → IsNcardAbsExistsPred38 (Gamma0 M) a c L = D →
      D * absDef_354 L = 4 * π ^ 2 * (c : ℝ) ^ 2 * normSumIntegralDef f

def IsCardAbsLePred (a : ℕ → ℤ) : Prop := ∀ n : ℕ, |(a n : ℝ)| ≤ n.divisors.card * √n

def IsAbelianHeightsExistsPred214 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    CoreArithmeticNs2810 f a → IsCardAbsLePred a → normSumIntegralDef f ≤ C * (M : ℝ) ^ (1 + δ)

def IsPrimeLePred22 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), p.Prime →
    (¬ (p : ℤ) ∣ W.Δ → cardZmodDef W p ^ 2 ≤ 4 * p) ∧
    ((p : ℤ) ∣ W.Δ → cardZmodDef W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1)

def LinearRecurrenceNs114 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), IsPrimeEqZeroPred6 W a → IsCardAbsLePred a

def IsAbelianHeightsEqPred1094 : Prop := IsPrimeLePred22 → LinearRecurrenceNs114

def AbelianHeightsNs170 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    IsPrimeEqZeroPred6 W (W.baseChange ℚ).LFunction

def IsAbelianHeightsNeZeroPred66 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), W.Δ ≠ 0 →
    IsPrimeEqZeroPred6 W a → CoreArithmeticNs2810 f a → abelianHeightsDef_422 W ∣ M

def AbelianHeightsNs560 : Prop :=
  AbelianHeightsNs170 → LinearRecurrenceNs114 → IsAbelianHeightsNeZeroPred66 → IsAbelianHeightsExistsPred110 → IsAbelianHeightsExistsPred232 →
    IsAbelianHeightsExistsPred214 → IsAbelianHeightsLePred80 → IsAbsExistsPred280 → IsAbelianHeightsExistsPred64

def ComplexAnalyticNs44 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → CoreArithmeticNs2810 f a →
    AnalyticOnNhd ℂ (sumDef_622 a) (Metric.ball 0 1) ∧
    (∀ (σ : SL(2, ℤ)) (τ : ℍ), HasDerivAt (fun z : ℂ => abelianHeightsDef_800 a (σ • ofComplex z))
      (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) τ) ∧
    (∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ,
      abelianHeightsDef_800 a (γ • τ) - abelianHeightsDef_800 a τ = abelianHeightsDef_800 a (γ • τ') - abelianHeightsDef_800 a τ') ∧
    ∀ σ : SL(2, ℤ), ∃ l : ℂ, Filter.Tendsto (fun τ : ℍ => abelianHeightsDef_800 a (σ • τ)) atImInfty (nhds l)

open scoped Classical in
noncomputable def derivDef_30 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then 0
  else -2 / (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃)

def IsHasSumEventuallyPred2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (a : ℕ → ℤ), W.Δ ≠ 0 →
    IsAbelianHeightsEqPred336 (W.map (Int.castRingHom ℂ)) L → IsPrimeEqZeroPred6 W a →
      ∃ b : ℕ → ℤ, ∀ᶠ q in nhds (0 : ℂ),
        HasSum (fun n : ℕ => (b n : ℂ) * q ^ n) (derivDef_30 (W.map (Int.castRingHom ℂ)) L (sumDef_622 a q))

def IsAbelianHeightsExistsPred192 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    IsPrimeEqZeroPred6 W a → CoreArithmeticNs2810 f a → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧
      ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
        m * (abelianHeightsDef_800 a (γ • τ) - abelianHeightsDef_800 a τ) = abelianHeightsDef_800 a (γ' • τ) - abelianHeightsDef_800 a τ

end Corollaries
