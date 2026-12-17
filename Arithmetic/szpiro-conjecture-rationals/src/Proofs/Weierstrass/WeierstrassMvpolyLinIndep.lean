module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries7
public import Proofs.Weierstrass.WeierstrassMatrixDet

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def auxDef_7443 (a : ℕ → ℤ) (M : ℕ) : Prop := ∃ f : CuspForm (Gamma0 M) 2, AuxNs4803 f a

def primeDef_160 (a : ℕ → ℤ) (M : ℕ) : Prop :=
  1 ≤ M ∧ auxDef_7443 a M ∧ ∀ p : ℕ, p.Prime → p ∣ M → ¬ auxDef_7443 a (M / p)

def weierstrassDef_57 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M : ℕ), W.Δ ≠ 0 → weierstrassPrimeDef_23 W a → primeDef_160 a M →
    M ∣ 2 ^ 12 * 3 ^ 3 * aux_sym_5228 W

def weierstrassDef_50 : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M ∧
    AuxNs4803 f W.LFunction ∧ complexDef_604 f

def weierstrassDef_45 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), weierstrassComplexDef_33 W L f ∧
      aux_sym_5228 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * aux_sym_5228 W ∧ 1 ≤ c ∧
      subgroupDef_36 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      subgroupComplexISupDef (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C * (aux_sym_5228 W : ℝ) ^ (2 + δ)

open scoped Classical in
def weierstrassLinIndepComplexDef_4 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 →
    IsGloballyMinimalInternal W → complexDerivDef_29 (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (aux_sym_5228 W : ℝ) ^ (1 / 2 + θ + δ) * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) *
          aux_decl_123 (W.baseChange ℚ) P

def auxDef_13516 : Prop := aux_decl_844 → weierstrassDef_50 → weierstrassDef_45 ∧ weierstrassLinIndepComplexDef_4

def complexDef_119 : Prop :=
  ∀ (M N : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → 1 ≤ N → AuxNs4803 f a →
    (∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) → auxDef_7443 a N

def auxDef_12913 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → AuxNs4803 f a → a 1 ≠ 0 →
    complexDef_604 f → primeDef_160 a M

def subgroupPrimeDef_3 : Prop :=
  ∀ N p : ℕ, p.Prime → Gamma0 (p * N) ⊔ Subgroup.zpowers (aux_sym_9510 N) = Gamma0 N

def primeDef_56 : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → primeDef_160 a M →
    (∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) → ¬ p ∣ M

def auxDef_1336 : Prop := complexDef_119 → subgroupPrimeDef_3 → matrixPrimeDef_4 → primeDef_56

def primeDef_33 : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → primeDef_160 a M → e ≠ 0 → (∀ n, a (p * n) = e * a n) →
    ¬ p ^ 2 ∣ M

def auxDef_1013 : Prop := complexDef_119 → subgroupPrimeDef_3 → primeDef_33

noncomputable def zmodComplexSumDef_8 (a : ℕ → ℤ) (h : ℕ) (x : ZMod h) (τ : ℍ) : ℂ :=
  ∑' n : ℕ, if (n : ZMod h) = x then (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n else 0

def zmodComplexDef_4 : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) (x : ZMod h), 1 ≤ M → h ^ 2 ∣ M → auxDef_7443 a M →
    ∃ g : CuspForm (Gamma1 M) 2, (g : ℍ → ℂ) = zmodComplexSumDef_8 a h x

noncomputable def aux_sym_1911 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (t : ZMod h) : ℍ → ℂ :=
  ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) •
    zmodComplexSumDef_8 a h x ∣[(2 : ℤ)] (aux_sym_9510 (M / h) ^ k.val)

def zmodComplexCoeffDef_2 : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) [NeZero h], 1 ≤ M → h ^ 3 ∣ M → auxDef_7443 a M →
    (∀ (x : ZMod h) (k n : ℕ), (n : ZMod h) ≠ x →
      (qExpansion 1 (zmodComplexSumDef_8 a h x ∣[(2 : ℤ)] (aux_sym_9510 (M / h) ^ k))).coeff n = 0) ∧
    ∀ t : ZMod h, ∃ g : CuspForm (Gamma0 M) 2, (g : ℍ → ℂ) = aux_sym_1911 a M h t

def auxDef_10214 : Prop := zmodComplexDef_4 → zmodComplexCoeffDef_2

def zmodPrimeCoeffDef : Prop :=
  ∀ (a : ℕ → ℤ) (M h l : ℕ) [NeZero h] (e : ℤ) (t : ZMod h), 1 ≤ M → h ^ 3 ∣ M → auxDef_7443 a M →
    l.Prime → ¬ l ∣ h → (∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) →
      ∀ n, (qExpansion 1 (aux_sym_1911 a M h t)).coeff (l * n) =
        e * (qExpansion 1 (aux_sym_1911 a M h t)).coeff n -
          if l ∣ n ∧ ¬ l ∣ M then l * (qExpansion 1 (aux_sym_1911 a M h t)).coeff (n / l) else 0

def auxDef_3811 : Prop := zmodComplexCoeffDef_2 → zmodPrimeCoeffDef

def weierstrassZmodPrimeDef_4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)], W.Δ ≠ 0 → weierstrassPrimeDef_23 W a →
    primeDef_160 a M → p.Prime → 1 ≤ α → (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ,
      zmodComplexSumDef_8 a (p ^ α) 1 ∣[(2 : ℤ)] aux_sym_9510 (M / p ^ α) =
        ZMod.stdAddChar (t : ZMod (p ^ α)) • zmodComplexSumDef_8 a (p ^ α) 1

def auxDef_13827 : Prop :=
  zmodComplexCoeffDef_2 → zmodPrimeCoeffDef → primeDef_56 → primeDef_33 → primeDef_177 → complexDef_119 →
    subgroupPrimeDef_3 → weierstrassZmodPrimeDef_4

def mvpolyComplexEvalDef_19 : Prop :=
  ∀ (M : ℕ) (g : ModularForm (Gamma1 M) 4), 5 ≤ M → ∃ (A B : MvPolynomial (Fin 3) ℂ) (k : ℕ),
    A.IsWeightedHomogeneous ![4, 6, 4] k ∧ B.IsWeightedHomogeneous ![4, 6, 4] (k + 4) ∧
    (∃ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, complexSumDef_20 M τ] A ≠ 0) ∧
    ∀ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, complexSumDef_20 M τ] A * g τ =
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, complexSumDef_20 M τ] B

def auxDef_6110 : Prop := AuxNs2990 → mvpolyComplexEvalDef_19

def zmodCoprimeComplexDef : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (M h : ℕ) [NeZero h], h ∣ M → 2 < M / h → ∃ (b : ℕ → ℤ) (r : ℕ → ZMod h → ℚ),
    (∀ τ : ℍ, HasSum (fun n : ℕ => (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (κ * complexSumDef_20 M τ)) ∧
    ∀ i : ℕ, i.Coprime h → ∀ τ : ℍ, HasSum (fun n : ℕ => (∑ d : ZMod h, (r n (i * d) : ℂ) *
      ZMod.stdAddChar d) * Function.Periodic.qParam h τ ^ n)
        (κ * (complexSumDef_20 M ∣[(4 : ℤ)] (aux_sym_9510 (M / h) ^ i)) τ)

def zmodComplexCoeffDef : Prop :=
  ∀ (M h : ℕ) [NeZero h] (g : CuspForm (Gamma1 M) 2) (b : ℕ → ℤ) (t : ZMod h), h ∣ M → 4 < M / h →
    g ≠ 0 → (∀ n, (qExpansion 1 g).coeff n = b n) →
    (g : ℍ → ℂ) ∣[(2 : ℤ)] aux_sym_9510 (M / h) = ZMod.stdAddChar t • (g : ℍ → ℂ) →
      ∀ u : (ZMod h)ˣ, 2 * t * ((u : ZMod h) ^ 2 - 1) = 0

def auxDef_1995 : Prop := mvpolyComplexEvalDef_19 → zmodCoprimeComplexDef → zmodComplexCoeffDef

def auxDef_5740 : Prop :=
  weierstrassPrimeDef_13 → primeDef_56 → primeDef_33 → zmodComplexDef_4 → weierstrassZmodPrimeDef_4 → zmodComplexCoeffDef →
    weierstrassDef_57

def weierstrassZmodPrimeDef : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)] (f : CuspForm (Gamma0 M) 2),
    W.Δ ≠ 0 → weierstrassPrimeDef_23 W a → primeDef_160 a M → AuxNs4803 f a → p.Prime → 1 ≤ α →
    (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ, aux_sym_1911 a M (p ^ α) t = f ∧
      ∀ t' : ZMod (p ^ α), t' ≠ t → aux_sym_1911 a M (p ^ α) t' = 0

def auxDef_7019 : Prop :=
  zmodComplexCoeffDef_2 → zmodPrimeCoeffDef → primeDef_56 → primeDef_33 → primeDef_177 → complexDef_119 →
    subgroupPrimeDef_3 → weierstrassZmodPrimeDef

def zmodDef_30 : Prop :=
  ∀ (a : ℕ → ℤ) (M h c : ℕ) [NeZero h] (f : CuspForm (Gamma0 M) 2) (L : PeriodPair) (t : ZMod h),
    1 ≤ M → h ^ 3 ∣ M → 1 ≤ c → AuxNs4803 f a → a 1 ≠ 0 → subgroupDef_36 (Gamma0 M) a c L →
    aux_sym_1911 a M h t = f → ∀ u : (ZMod h)ˣ, aux_sym_1911 a M h ((u : ZMod h) ^ 2 * t) ≠ 0

def auxDef_7974 : Prop := AuxNs1700 → zmodDef_30

def auxDef_5879 : Prop :=
  weierstrassPrimeDef_13 → primeDef_56 → primeDef_33 → weierstrassComplexDef_31 → weierstrassComplexLogDef_5 → weierstrassZmodPrimeDef → zmodDef_30 →
    weierstrassDef_57

def auxDef_11382 : Prop :=
  weierstrassComplexDef_31 → AuxNs1978 → auxDef_12913 → weierstrassDef_51 → weierstrassDef_57 →
    weierstrassDef_37 → weierstrassLinIndepComplexDef → weierstrassDef_16 → weierstrassLinIndepComplexDef_5 → weierstrassDef_50 →
      weierstrassDef_45 ∧ weierstrassLinIndepComplexDef_4

end AuxNs3019
