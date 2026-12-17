module
public import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly7

@[expose] public section

namespace AuxNs3019

open scoped Classical in
def weierstrassComplexDerivDef_3 (Z : (ℂ → ℂ) → Prop) (B : ℕ → ℝ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2)
    (w : ℤ) (σ : ℝ) (L : ℂ → ℂ), W.Δ ≠ 0 →
    (∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|) →
    Λ.g₂ = (W.c₄ : ℂ) / 12 → Λ.g₃ = (W.c₆ : ℂ) / 216 → 1 ≤ M →
    (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ)) →
    (w = 1 ∨ w = -1) → (∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ) →
    σ < 1 → DifferentiableOn ℂ L {s : ℂ | σ < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) → Z L → L 1 ≠ 0 →
      ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧ ∀ r : ℚ, L 1 = r * Ω →
        |(r.num : ℝ)| ≤ B (∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p)

open scoped Classical in
def weierstrassMatrixRingHomDef_4 (N₁ : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ →
    N₁ ≤ ∏ q ∈ W.Δ.natAbs.primeFactors, q → p.Prime → 13 ≤ p →
      ∃ e : (Fin 2 → ZMod p) →+ ((W.baseChange ℚ).baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
          ∃ σ : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ, ∀ v,
            WeierstrassCurve.Affine.Point.map (W' := W.baseChange ℚ) (S := ℚ)
              (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ).toRatAlgHom (e v) =
              e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def complexLogDef_9 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → aux_sym_4157.NaturalInequalityAtInternal ε K →
    weierstrassComplexDerivDef_3 (fun _ => True)
      (fun N => 10 ^ 15 * (13 + Real.log N) ^ 4 * (N : ℝ) ^ (1 / 4 : ℝ) * aux_sym_7981 ε K N) ∧
    ∀ n : ℕ, weierstrassComplexDerivDef_3 (fun L => ∀ s : ℂ, 1 < s.re → L s ≠ 0) fun N => 10 ^ 15 *
      auxDef_7102 0 n * (13 + Real.log N) ^ 3 * (N : ℝ) ^ (1 / (n + 1) : ℝ) * aux_sym_7981 ε K N

def auxDef_5596 : Prop := ∀ K : ℕ, 1 ≤ K → aux_sym_4157.NaturalInequalityAtInternal (1 / 500) K → weierstrassMatrixRingHomDef_4 (3 ^ 350 * K ^ 7)

open scoped Classical in
def integralWeierstrassComplexDef (Z : (ℂ → ℂ) → Prop) (r : ℕ) (B : ℕ → ℝ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2)
    (w : ℤ) (σ : ℝ) (L : ℂ → ℂ) (Ω : ℝ), W.Δ ≠ 0 →
    (∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|) →
    Λ.g₂ = (W.c₄ : ℂ) / 12 → Λ.g₃ = (W.c₆ : ℂ) / 216 → 1 ≤ M →
    (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ)) →
    (w = 1 ∨ w = -1) → (∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ) →
    σ < 1 → DifferentiableOn ℂ L {s : ℂ | σ < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) → Z L →
    ((∃ ω ∈ Λ.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) ∨
      Ω = 2 * ∫ x in {x : ℝ | 0 < 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆},
        (Real.sqrt (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))⁻¹) →
      ‖iteratedDeriv r L 1‖ ≤
        B (∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) * Ω

open scoped Classical in
def weierstrassFilterLogDef (c : ℝ) (t : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 →
    (∀ s : Finset W.toAffine.Point, (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ t) ∧
    ∀ h : W.toAffine.Point → ℝ, h 0 = 0 →
      (∀ x y hxy, h (.some x y hxy) = Real.log (max |((x.num : ℤ) : ℝ)| ((x.den : ℕ) : ℝ))) →
      ∀ P, ¬ IsOfFinAddOrder P →
        c ≤ Filter.limUnder Filter.atTop fun i : ℕ => h ((2 ^ i : ℕ) • P) / (4 : ℝ) ^ i

def weierstrassPrimeProdDef (N₁ : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ ∏ q ∈ W.Δ.natAbs.primeFactors, q →
    ∃ l : ℕ, l.Prime ∧ 11 < l ∧ (l : ℤ) ∣ W.Δ ∧ ¬ (l : ℤ) ^ 7 ∣ W.Δ

def complexLogDef_10 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → aux_sym_4157.NaturalInequalityAtInternal ε K → ∀ r : ℕ,
    integralWeierstrassComplexDef (fun _ => True) r (fun N => 10 ^ 6 * r.factorial * 4 ^ r * (13 + Real.log N) ^ (r + 1) *
      (N : ℝ) ^ (1 / 4 : ℝ) * aux_sym_7981 ε K N) ∧
    ∀ n : ℕ, integralWeierstrassComplexDef (fun L => ∀ s : ℂ, 1 < s.re → L s ≠ 0) r fun N =>
      10 ^ 6 * auxDef_7102 r n * (N : ℝ) ^ (1 / (n + 1) : ℝ) * aux_sym_7981 ε K N

def finsetCardDef_63 : Prop :=
  ∀ (c : ℝ) (t : ℕ), 0 < c →
    (∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B → ∀ P : auxDef_2138 A B, ¬ IsOfFinAddOrder P →
      c * logDef_64 A B ≤ filterDef_7 P) →
    (∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ s : Finset (auxDef_2138 A B), (∀ P ∈ s, IsOfFinAddOrder P) →
      s.card ≤ t) → weierstrassFilterLogDef (c / 2) t

def auxDef_14211 : Prop :=
  ∀ K : ℕ, 1 ≤ K → aux_sym_4157.NaturalInequalityAtInternal (1 / 500) K → weierstrassPrimeProdDef (3 ^ 350 * K ^ 7)

end AuxNs3019
