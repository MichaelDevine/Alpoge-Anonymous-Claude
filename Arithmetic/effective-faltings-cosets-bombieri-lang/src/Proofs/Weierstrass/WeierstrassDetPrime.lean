module
public import Proofs.Weierstrass.WeierstrassFinrankLog
public import Proofs.Topology.DetPrimeFilter

@[expose] public section

namespace AuxNs3019

open Real

def normLogDef_2 (C : ℝ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖aux_sym_689 A B v‖ - 4 * Real.log ‖v‖| ≤ C * logDef_64 A B

def detNormLogDef_2 (C : ℝ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((aux_sym_1471 A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(aux_sym_689 A B)^[m] (v b)‖ +
          3 * j * C * logDef_64 A B)

def primeLogFinsetDef_9 (C : ℝ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → auxDef_2138 A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b ↦ (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ aux_sym_2112 A B ∧
          ∀ b (i : ℕ), ¬ auxDef_1959 p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, filterDef_7 (P b) + C * 4 ^ j * j * logDef_64 A B

def logSumDef_22 (C : ℝ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B →
    logDef_64 A B / 20 - C ≤ ∑ p ∈ finsetDef_144 A B, Real.log p

def auxDef_10544 (c J₀ : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B → J₀ ≤ logDef_64 A B →
    ∀ P : auxDef_2138 A B, ¬ IsOfFinAddOrder P → c * logDef_64 A B ≤ filterDef_7 P

def auxDef_5439 (H : ℕ) : ℕ := (auxDef_1353 (1 + auxDef_349 * H) + 1) ^ 2

def auxDef_1605 (g : ℕ → ℕ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ H : ℕ, logDef_64 A B ≤ H →
    ∀ P : auxDef_2138 A B, ¬ IsOfFinAddOrder P → 1 / (g H : ℝ) ≤ filterDef_7 P

def auxDef_3157 (N : ℕ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B →
    ∀ P : auxDef_2138 A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def weierstrassLogDef_5 (C : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∃ A B : ℤ, aux_sym_2112 A B ≠ 0 ∧ aux_sym_1463 A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(aux_sym_2112 A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ auxDef_2138 A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (weierstrassDef_71 A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def auxDef_5400 : Prop := normLogDef_2 auxDef_3730

def auxDef_1149 : Prop :=
  tendstoNhdsFilterDef_2 → auxDef_9523 → auxDef_9383 → normLogDef_2 auxDef_3730 →
    auxDef_6322 auxDef_349

def auxDef_12740 : Prop :=
  normLogDef_2 auxDef_3730 → auxDef_9383 → detNormLogDef_2 auxDef_3730

def auxDef_2105 : Prop :=
  tendstoNhdsFilterDef_2 → auxDef_9523 → auxDef_9383 → detNormLogDef_2 auxDef_3730 →
    detPrimeSumDef → detDef_20 → detPrimeDef → primeDef_149 →
      primeLogFinsetDef_9 aux_sym_8617

def auxDef_859 : Prop :=
  ∀ K : ℕ, auxDef_2696 (1 / 50) K → logSumDef_22 (aux_sym_10097 K)

def auxDef_4640 : Prop :=
  ∀ K : ℕ, auxDef_1755 → primeLogFinsetDef_9 aux_sym_8617 → primeDef_88 → primeDef_7 →
    logSumDef_22 (aux_sym_10097 K) →
      auxDef_10544 (1 / (auxDef_10609 : ℝ)) (auxDef_12786 K)

def finsetCardDef_45 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ H : ℕ, ∀ s : Finset (auxDef_2138 A B),
    (∀ P ∈ s, P.naiveHeight ≤ H) → s.card ≤ auxDef_1353 H

def auxDef_5970 : Prop :=
  auxDef_6322 auxDef_349 → auxDef_1755 → finsetCardDef_45 →
    auxDef_1605 auxDef_5439

def auxDef_10699 : Prop :=
  ∀ K : ℕ, auxDef_10544 (1 / (auxDef_10609 : ℝ)) (auxDef_12786 K) →
    auxDef_1605 auxDef_5439 → auxDef_8933 (auxDef_9936 K)

def auxDef_11761 : Prop :=
  ∀ K : ℕ, auxDef_12938 → auxDef_6322 auxDef_349 → primeLogFinsetDef_9 aux_sym_8617 →
    primeDef_98 → primeDef_88 → primeDef_7 →
      logSumDef_22 (aux_sym_10097 K) → finsetCardDef_45 →
        auxDef_3157 (auxDef_7240 K)

def auxDef_10941 : Prop :=
  ∀ N : ℕ, auxDef_452 → auxDef_10018 → auxDef_3157 N →
    auxDef_555 N

def auxDef_2778 : Prop :=
  ∀ N : ℕ, auxDef_9523 → auxDef_555 N →
    finsetCardDef_10 (2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1)

def auxDef_8524 : Prop :=
  ∀ c D τ : ℕ, auxDef_2528 c → auxDef_8933 (1 / (D : ℝ)) →
    auxDef_6322 auxDef_349 → auxDef_3177 → auxDef_1755 →
      finsetCardDef_10 τ →
        finrankFinsetCardDef_3 (max (4 * (c + auxDef_349) * D + 1) (τ ^ 2))

def auxDef_11310 : Prop :=
  ∀ c : ℝ, auxDef_8933 c → logDef_95 (c / 6)

def logDef_134 : Prop :=
  weierstrassDef_67 → weierstrassDef_46 → weierstrassLogDef_5 (12 * Real.log 36)

def logDef_123 : Prop :=
  ∀ c : ℝ, auxDef_8933 c → weierstrassLogDef_5 (12 * Real.log 36) → auxDef_10552 →
    auxDef_4639 → weierstrassLogDef (c / 78)

end AuxNs3019
