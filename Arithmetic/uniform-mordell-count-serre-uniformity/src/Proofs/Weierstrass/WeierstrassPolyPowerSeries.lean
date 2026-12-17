module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly14
public import Proofs.Weierstrass.WeierstrassNumberFieldPlace6

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve
open scoped Classical

noncomputable abbrev weierstrassLaurentDef (K : Type) [Field K] (j₀ : ℤ) :
    WeierstrassCurve (LaurentSeries K) :=
  aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)

def polyPowerSeriesLaurentDef_2 {K : Type} [Field K] (p : ℕ) (j₀ : ℤ)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ ∀ μ : ℕ, ∃ g : K⟦X⟧,
    weierstrassFinsetSumDef_2 (weierstrassLaurentDef K j₀) p T - j₀ -
        Polynomial.aeval (aux_sym_4971 (weierstrassLaurentDef K j₀) - j₀) (trunc μ φ) =
      (aux_sym_4971 (weierstrassLaurentDef K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g

def weierstrassPrimeFinsetDef_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (weierstrassDef_74 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, aux_sym_6085 W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def powerSeriesLaurentPrimeDef_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (x₁ : K⟦X⟧), p.Prime → 5 ≤ p →
    addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
      ∃ T₀ : (aux_sym_4300 j₀ (0 : K)).toAffine.Point, addOrderOf T₀ = p ∧
        ∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧,
          (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x ∧ constantCoeff x = (k • T₀).xRep 0

def primeDef_128 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (aux_sym_4300 j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → auxDef_806 p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = aux_sym_6330 j₀ θ (T₀.xRep 0) →
      weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ (0 : K)) p T₀ = j₀

def auxDef_10943 : Prop := weierstrassPrimeFinsetDef_3 → primeDef_128

def powerSeriesLaurentPrimeDef_6 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (x₁ h_step_43829 : K⟦X⟧), p.Prime → 5 ≤ p →
    auxDef_806 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_43829 →
    constantCoeff h_step_43829 = aux_sym_6330 j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ J : K⟦X⟧, weierstrassFinsetSumDef_2 (weierstrassLaurentDef K j₀) p T = HahnSeries.ofPowerSeries ℤ K J ∧
        rescale (if j₀ = 1728 then -1 else θ) J = J

def auxDef_12516 : Prop :=
  weierstrassPrimeDef_57 → weierstrassEvalDef_2 → powerSeriesLaurentPrimeDef_6

def powerSeriesLaurentPrimeDef_7 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (x₁ h_step_43829 : K⟦X⟧), p.Prime → 5 ≤ p →
    auxDef_806 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_43829 →
    constantCoeff h_step_43829 = aux_sym_6330 j₀ θ (constantCoeff x₁) →
      ∃ φ : K⟦X⟧, polyPowerSeriesLaurentDef_2 p j₀ T φ

def auxDef_931 : Prop :=
  powerSeriesLaurentPrimeDef_3 → powerSeriesLaurentPrimeDef_6 → primeDef_128 → powerSeriesLaurentPrimeDef_7

def powerSeriesLaurentPrimeDef : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (x₁ h_step_43829 : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    auxDef_806 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_43829 →
    constantCoeff h_step_43829 = aux_sym_6330 j₀ θ (constantCoeff x₁) → polyPowerSeriesLaurentDef_2 p j₀ T φ →
      auxDef_1142 p j₀ (coeff 1 φ)

def powerSeriesLaurentPrimeDef_9 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (x₁ h_step_43829 : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    auxDef_806 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_43829 →
    constantCoeff h_step_43829 = aux_sym_6330 j₀ θ (constantCoeff x₁) → polyPowerSeriesLaurentDef_2 p j₀ T φ →
      auxDef_9398 (j₀ : K) (coeff 1 φ) φ

def auxDef_8434 : Prop :=
  powerSeriesLaurentPrimeDef_7 → powerSeriesLaurentPrimeDef → powerSeriesLaurentPrimeDef_9 → polyPowerSeriesLaurentDef_3

def auxDef_2622 : Prop := weierstrassNumberFieldPrimeDef_2 → weierstrassPrimeFinsetDef_3

end AuxNs3019
