module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix34

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def aux_sym_8280 (L : PeriodPair) (p : ℕ) (a : Fin 2 → ZMod p) : ℂ :=
  (((a 0).val : ℂ) * L.ω₁ + ((a 1).val : ℂ) * L.ω₂) / p

def complexDef_97 : Prop :=
  ∀ (τ : ℍ) (μ : ℂ) (L : PeriodPair), μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    L.g₂ = μ ^ 4 * ModularForm.E₄ τ / 12 ∧ L.g₃ = μ ^ 6 * ModularForm.E₆ τ / 216

def weierstrassZmodPrimeDef_3 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (a : Fin 2 → ZMod p) (X : ℕ → ℂ), 3 ≤ p → auxDef_8123 W.c₄ W.c₆ τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → a ≠ 0 →
    (∀ k ∈ Finset.Ico 1 p, X k = L.weierstrassP (aux_sym_8280 L p (k • a)) - W.b₂ / 12) →
      (∏ k ∈ Finset.Ico 1 p, aux_sym_6085 W (X k)) ^ 2 / W.Δ ^ (p - 1) = zmodComplexDef_5 τ a

def auxDef_549 : Prop := complexFinsetCardDef_4 → complexDef_97 → weierstrassZmodPrimeDef_3

def weierstrassNumberFieldRingHomDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (L : PeriodPair), W.Δ ≠ 0 → 3 ≤ p →
    auxDef_8123 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → ∃ e, weierstrassZmodDef_3 W p e ∧ ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) = L.weierstrassP (aux_sym_8280 L p a) - ι (algebraMap F _ W.b₂) / 12 ∧
        L.derivWeierstrassP (aux_sym_8280 L p a) ≠ 0

def auxDef_4112 : Prop := weierstrassNumberFieldZmodDef → weierstrassComplexDef_6 → complexDef_97 → weierstrassNumberFieldRingHomDef

def ringHomComplexDef_51 : Prop :=
  ∀ (K : Type) [Field K] (ι : K →+* ℂ) (σ : K ≃+* K), ∃ σ' : ℂ ≃+* ℂ, ∀ x, σ' (ι x) = ι (σ x)

def ringHomComplexFinsetDef_3 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (w : ℂ) (S : Finset ℂ),
    (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ w ∈ S) → ∃ y, ι y = w

def auxDef_5669 : Prop := ringHomComplexDef_51 → ringHomComplexFinsetDef_3

def AuxNs6855 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ →
      ∃ g : (Fin 3 → ZMod p) → ModularForm (Gamma p) k, (∀ x τ, g x τ = aux_sym_4133 κ s τ x) ∧
        ∀ x m, ∃ c : ℤ, (qExpansion p (g x)).coeff m = c

def auxDef_3147 : Prop := matrixZmodPrimeDef_13 → AuxNs6855

def weierstrassZmodPrimeDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (g₃ : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3) (h_step_40358 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5),
    3 ≤ p → μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    (∀ a τ', (2 * π * Complex.I) ^ 3 * g₃ a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 3 v τ' else 0) →
    (∀ a τ', (2 * π * Complex.I) ^ 5 * h_step_40358 a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 5 v τ' else 0) →
      (∀ a (γ : SL(2, ℤ)), (g₃ a : ℍ → ℂ) ∣[(3 : ℤ)] γ =
        g₃ (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a (γ : SL(2, ℤ)), (h_step_40358 a : ℍ → ℂ) ∣[(5 : ℤ)] γ =
        h_step_40358 (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      ∀ a, a ≠ 0 →
        L.derivWeierstrassP (aux_sym_8280 L p a) = 2 * Complex.I * p ^ 3 * μ ^ 3 * g₃ a τ ∧
          L.weierstrassP (aux_sym_8280 L p a) * g₃ a τ = -(p ^ 2 * μ ^ 2 * h_step_40358 a τ)

def weierstrassNumberFieldMatrixDef_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → auxDef_9115 p n s k →
    complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → auxDef_8123 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), weierstrassZmodDef_3 W p e ∧ (∀ x, ι (f x) = μ ^ k * aux_sym_4133 κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, aux_sym_5431 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = aux_sym_9481 ρ g (fun y => ι (f y)) x) ∧
        ∀ L : PeriodPair, L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
          ι ((e a).xRep 0) = L.weierstrassP (aux_sym_8280 L p a) - ι (algebraMap F _ W.b₂) / 12

def auxDef_8534 : Prop :=
  submoduleRingHomComplexDef → ringHomZmodPrimeDef_2 → matrixZmodPrimeDef_13 → AuxNs6855 → weierstrassNumberFieldRingHomDef →
    ringHomComplexDef_51 → ringHomComplexFinsetDef_3 → weierstrassZmodPrimeDef_5 → weierstrassNumberFieldMatrixDef_7

def auxDef_12599 : Prop :=
  submoduleRingHomComplexDef → ringHomZmodPrimeDef_2 → matrixZmodPrimeDef_13 → weierstrassComplexDef_6 → weierstrassNumberFieldZmodDef → weierstrassNumberFieldMatrixDef_7

def auxDef_12134 : Prop :=
  weierstrassNumberFieldMatrixDef_7 → weierstrassZmodPrimeDef_3 → weierstrassNumberFieldMatrixDef_16

def auxDef_4817 : Prop := weierstrassNumberFieldMatrixDef_7 → weierstrassNumberFieldMatrixDef_14

def auxDef_702 : Prop :=
  auxDef_12599 → auxDef_549 → complexDef_97 → auxDef_12134 →
    auxDef_5905

end AuxNs3019
