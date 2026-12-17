module
public import Proofs.Weierstrass.MeasureWeierstrassComplex

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def auxDef_12475 : ℕ := 35

def auxDef_5213 (P : ℕ → ℕ) : ℕ := 104 * P 0 + 4

def auxDef_1833 (g c : ℕ) : ℕ := g + 10 ^ 21 * (c + 1) + 16

def auxDef_1982 : ℕ := auxDef_1833 auxDef_12475 (auxDef_5213 auxDef_11450)

noncomputable def auxDef_14237 (A n : ℕ) : ℝ := 1 / (6 * ((A : ℝ) + 1) * ((n : ℝ) + 1))

def auxDef_854 (A n : ℕ) : ℕ :=
  3 ^ (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
    3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1)))

def auxDef_308 (D : ℕ → ℕ) (n : ℕ) : ℕ := 320 * 3 ^ 44 * D n

def auxDef_3174 (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ) (r n : ℕ) : ℕ :=
  r.factorial * max (L A n * (6 * (A + 1) * (n + 1)) ^ r) (V n * (n + 4) ^ r)

def auxDef_12780 : ℕ → ℕ → ℕ :=
  auxDef_3174 auxDef_1982 auxDef_854 (auxDef_308 auxDef_2057)

def auxDef_4721 : ℕ := 2 ^ 26

def auxDef_12006 (r n : ℕ) : ℕ := 3 * auxDef_12780 r n

def complexNormExpDef_5 (C : ℕ) : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def complexNormExpDef_17 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → AuxNs4803 f a →
    cardDef_11 a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def complexNormExpDef_3 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → AuxNs4803 f a →
    cardDef_11 a → complexDerivDef_29 a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def complexDerivNormDef_17 (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ (A n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ auxDef_14237 A n → ‖G s‖ ≤ L A n * exp (m / ((n : ℝ) + 1))

def complexNormDef_41 (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → AuxNs4803 f a →
    cardDef_11 a → complexDerivDef_29 a G → complexDef_604 f →
      ∀ s : ℂ, ‖s - 1‖ ≤ 1 / ((n : ℝ) + 4) → ‖G s‖ ≤ C n * (M : ℝ) ^ (1 / 4 + 1 / ((n : ℝ) + 1))

def complexDerivNormDef_10 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ) (θ : ℝ), 1 ≤ M →
    AuxNs4803 f a → a 1 = 1 → cardDef_11 a → complexDerivDef_29 a G → AuxNs331 f G θ →
      ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1))

def primeLogDef_7 (C : ℕ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def weierstrassComplexDerivDef (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), weierstrassComplexDef_33 W L f →
    complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ → ∀ Ω : ℝ,
      (Ω = integralWeierstrassDef (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) *
          auxDef_564 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def auxDef_2095 : Prop := complexNormExpDef_5 auxDef_12475

def auxDef_10198 : Prop :=
  ∀ P : ℕ → ℕ, complexNormExpDef_2 → AuxNs2166 → measurableComplexDef → auxDef_13404 P →
    complexNormExpDef_17 (auxDef_5213 P)

def auxDef_4712 : Prop :=
  ∀ g c : ℕ, complexDef_469 → complexNormExpDef_17 c → complexNormExpDef_5 g →
    complexNormExpDef_3 (auxDef_1833 g c)

def auxDef_3073 : Prop := complexDerivNormDef_17 auxDef_854

def auxDef_10158 : Prop :=
  ∀ D : ℕ → ℕ, complexDef_469 → cardDef_150 D → complexNormExpDef_5 auxDef_12475 →
    complexNormDef_41 (auxDef_308 D)

def auxDef_9402 : Prop :=
  ∀ (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ), complexNormExpDef_3 A → complexDerivNormDef_17 L →
    complexNormDef_41 V → complexDerivNormDef_10 (auxDef_3174 A L V)

def auxDef_10276 : Prop := primeLogDef_7 auxDef_4721

def auxDef_11333 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, AuxNs1978 → AuxNs4869 → complexDerivNormDef_10 C → weierstrassDef_37 →
    weierstrassComplexNormDef_2 → weierstrassComplexDerivDef (fun r n => 3 * C r n)

def computableDef_75 : Prop :=
  Computable₂ auxDef_854 ∧ Computable₂ auxDef_12780 ∧ Computable₂ auxDef_12006

end AuxNs3019
