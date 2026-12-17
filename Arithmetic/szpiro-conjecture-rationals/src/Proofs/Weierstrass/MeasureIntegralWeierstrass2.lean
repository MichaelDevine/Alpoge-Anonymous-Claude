module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def aux_sym_1277 (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  p - Nat.card {z : ZMod p × ZMod p // (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2}

def aux_sym_3242 (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ := if (p : ℤ) ∣ W.Δ then 0 else 1

def weierstrassPrimeDef_23 (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ p n : ℕ, p.Prime →
    a (p * n) = aux_sym_1277 W p * a n - if p ∣ n then aux_sym_3242 W p * p * a (n / p) else 0

def AuxNs4803 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ)

noncomputable def complexSumDef_70 (a : ℕ → ℤ) (q : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) / n * q ^ n

noncomputable def aux_sym_10246 (a : ℕ → ℤ) (τ : ℍ) : ℂ := complexSumDef_70 a (Function.Periodic.qParam 1 τ)

def subgroupDef_36 (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : Prop :=
  ∀ γ ∈ Γ, ∀ τ : ℍ, c * (aux_sym_10246 a (γ • τ) - aux_sym_10246 a τ) ∈ L.lattice

noncomputable def subgroupComplexISupDef (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : ℕ∞ :=
  ⨆ w : ℂ, {x : MulAction.orbitRel.Quotient Γ ℍ |
    ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * aux_sym_10246 a τ - w ∈ L.lattice}.encard

noncomputable def integralComplexNormDef_2 {M : ℕ} (f : CuspForm (Gamma0 M) 2) : ℝ :=
  ∑ᶠ σ : SL(2, ℤ) ⧸ Gamma0 M, ∫ z in ((↑) : ℍ → ℂ) '' ModularGroup.fd,
    ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z)‖ ^ 2

def weierstrassComplexDef_33 (W : WeierstrassCurve ℤ) (L : PeriodPair) {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    Prop :=
  W.Δ ≠ 0 ∧ IsGloballyMinimalInternal W ∧ weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) L ∧ 1 ≤ M ∧
    AuxNs4803 f (W.baseChange ℚ).LFunction

def weierstrassDef_16 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), weierstrassComplexDef_33 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ subgroupDef_36 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        subgroupComplexISupDef (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧ (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ)

def auxDef_8808 : Prop := aux_decl_844 → weierstrassDef_16

def weierstrassComplexLogDef_5 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    weierstrassPrimeDef_23 W a → AuxNs4803 f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ subgroupDef_36 (Gamma0 M) a c L

def auxDef_10300 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → AuxNs4803 f a → subgroupDef_36 (Gamma0 M) a c L →
      ∃ D : ℕ, subgroupComplexISupDef (Gamma0 M) a c L = D ∧
        D * complexDef_387 L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * integralComplexNormDef_2 f

def auxDef_12394 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c D : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → AuxNs4803 f a → subgroupDef_36 (Gamma0 M) a c L → subgroupComplexISupDef (Gamma0 M) a c L = D →
      D * complexDef_387 L = 4 * π ^ 2 * (c : ℝ) ^ 2 * integralComplexNormDef_2 f

def cardDef_11 (a : ℕ → ℤ) : Prop := ∀ n : ℕ, |(a n : ℝ)| ≤ n.divisors.card * √n

def auxDef_9873 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    AuxNs4803 f a → cardDef_11 a → integralComplexNormDef_2 f ≤ C * (M : ℝ) ^ (1 + δ)

def weierstrassPrimeDef_13 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), p.Prime →
    (¬ (p : ℤ) ∣ W.Δ → aux_sym_1277 W p ^ 2 ≤ 4 * p) ∧
    ((p : ℤ) ∣ W.Δ → aux_sym_1277 W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1)

def AuxNs4869 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), weierstrassPrimeDef_23 W a → cardDef_11 a

def auxDef_13099 : Prop := weierstrassPrimeDef_13 → AuxNs4869

def AuxNs1978 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    weierstrassPrimeDef_23 W (W.baseChange ℚ).LFunction

def weierstrassDef_51 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), W.Δ ≠ 0 →
    weierstrassPrimeDef_23 W a → AuxNs4803 f a → aux_sym_5228 W ∣ M

def AuxNs6705 : Prop :=
  AuxNs1978 → AuxNs4869 → weierstrassDef_51 → weierstrassComplexLogDef_5 → auxDef_10300 →
    auxDef_9873 → weierstrassComplexDef_28 → weierstrassDef_55 → weierstrassDef_16

def AuxNs1700 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → AuxNs4803 f a →
    AnalyticOnNhd ℂ (complexSumDef_70 a) (Metric.ball 0 1) ∧
    (∀ (σ : SL(2, ℤ)) (τ : ℍ), HasDerivAt (fun z : ℂ => aux_sym_10246 a (σ • ofComplex z))
      (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) τ) ∧
    (∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ,
      aux_sym_10246 a (γ • τ) - aux_sym_10246 a τ = aux_sym_10246 a (γ • τ') - aux_sym_10246 a τ') ∧
    ∀ σ : SL(2, ℤ), ∃ l : ℂ, Filter.Tendsto (fun τ : ℍ => aux_sym_10246 a (σ • τ)) atImInfty (nhds l)

open scoped Classical in
noncomputable def weierstrassComplexDef_5 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then 0
  else -2 / (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃)

def weierstrassComplexEventuallyDef_2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (a : ℕ → ℤ), W.Δ ≠ 0 →
    weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) L → weierstrassPrimeDef_23 W a →
      ∃ b : ℕ → ℤ, ∀ᶠ q in nhds (0 : ℂ),
        HasSum (fun n : ℕ => (b n : ℂ) * q ^ n) (weierstrassComplexDef_5 (W.map (Int.castRingHom ℂ)) L (complexSumDef_70 a q))

def weierstrassDef_49 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    weierstrassPrimeDef_23 W a → AuxNs4803 f a → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧
      ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
        m * (aux_sym_10246 a (γ • τ) - aux_sym_10246 a τ) = aux_sym_10246 a (γ' • τ) - aux_sym_10246 a τ

end AuxNs3019
