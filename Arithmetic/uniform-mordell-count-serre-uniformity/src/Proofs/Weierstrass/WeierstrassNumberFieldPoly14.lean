module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField36
public import Proofs.Weierstrass.WeierstrassPolyEval

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module Matrix PowerSeries WeierstrassCurve
open scoped Classical

def aux_sym_4300 {K : Type} [CommRing K] (j₀ : ℤ) (t : K) : WeierstrassCurve K :=
  if j₀ = 1728 then { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * t }
  else { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27 * t, a₆ := -54 }

def aux_sym_6330 {K : Type} [Field K] (j₀ : ℤ) (θ : K) (x : K) : K :=
  if j₀ = 1728 then -x else θ * x

def auxDef_806 (p : ℕ) (j₀ a b l : ℤ) {K : Type} [Field K] (θ : K) : Prop :=
  (j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p ∧ (p : ℤ) ∣ l ^ 2 + 1 ∨
    j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p ∧ (p : ℤ) ∣ l ^ 2 + l + 1) ∧
    (p : ℤ) ∣ a + b * l

def weierstrassNumberFieldAlgHomDef_7 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (j₀ : ℤ) (p : ℕ), W.Δ ≠ 0 → p.Prime → j₀ = 0 ∨ j₀ = 1728 → (j₀ = 1728 → W.c₄ ≠ 0) →
    (j₀ = 0 → W.c₆ ≠ 0) →
    w.valuation L 6 = 1 → w.valuation L (aux_sym_4971 W) ≤ 1 → w.valuation L (aux_sym_4971 W - j₀) < 1 →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
        (w' : HeightOneSpectrum (𝓞 L')) (e : ℕ) (t₀ : L') (C : VariableChange L')
        (s : Finset (aux_sym_4300 j₀ (0 : L')).toAffine.Point),
        0 < e ∧ (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) ∧
        w'.valuation L' t₀ < 1 ∧ C • W.baseChange L' = aux_sym_4300 j₀ t₀ ∧
        s.card = p ^ 2 ∧ ∀ P ∈ s, p • P = 0

def weierstrassPrimeDef_57 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K)
    (ε : (C • W).toAffine.Point ≃+ W.toAffine.Point) (p : ℕ) (T : (C • W).toAffine.Point),
    W.Δ ≠ 0 → (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r) → p.Prime →
      addOrderOf T = p → weierstrassFinsetSumDef_2 (C • W) p T = weierstrassFinsetSumDef_2 W p (ε T)

def weierstrassNumberFieldAlgHomDef : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) (ξ : L), W.Δ ≠ 0 →
    p.Prime → 5 ≤ p → addOrderOf T = p → IsPrimitiveRoot ξ 12 → weierstrassNumberFieldAlgHomDef_5 W p T w →
      ∃ (j₀ a b : ℤ) (l : ℕ) (θ : L), auxDef_806 p j₀ a b l θ ∧
        w.valuation L (aux_sym_4971 (W.baseChange L) - j₀) < 1 ∧
        ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
          (e : ℕ) (t₀ : L') (C : VariableChange L')
          (ε : (C • (W.baseChange L).baseChange L').toAffine.Point ≃+
            ((W.baseChange L).baseChange L').toAffine.Point)
          (T' : (C • (W.baseChange L).baseChange L').toAffine.Point), 0 < e →
          (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
          w'.valuation L' t₀ < 1 → C • (W.baseChange L).baseChange L' = aux_sym_4300 j₀ t₀ →
          (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
          (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
            w'.valuation L' ((l • T').xRep 0 -
              aux_sym_6330 j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1

def weierstrassEvalDef_2 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (P : W.toAffine.Point) (n : ℕ), W.Δ ≠ 0 →
    Odd n → (n : K) ≠ 0 → P ≠ 0 → (n • P = 0 ↔ (W.preΨ n).eval (P.xRep 0) = 0)

def numberFieldPrimeFinsetDef_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (p : ℕ)
    (s : Finset (aux_sym_4300 j₀ (0 : L)).toAffine.Point), j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p →
    w.valuation L (6 * p : L) = 1 → s.card = p ^ 2 → (∀ Q ∈ s, p • Q = 0) →
    ∀ P Q : (aux_sym_4300 j₀ (0 : L)).toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 →
      w.valuation L (P.xRep 0) ≤ 1 ∧
      w.valuation L (((aux_sym_4300 j₀ (0 : L)).preΨ p).derivative.eval (P.xRep 0)) = 1 ∧
      (Q ≠ 0 → Q ≠ P → Q ≠ -P → w.valuation L (P.xRep 0 - Q.xRep 0) = 1)

def auxDef_9886 : Prop :=
  weierstrassNumberFieldPrimeDef_10 → weierstrassNumberFieldPrimeDef_16 → weierstrassEvalDef_2 → numberFieldPrimeFinsetDef_2

def numberFieldPrimeFinsetDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (p : ℕ)
    (s : Finset (aux_sym_4300 j₀ (0 : L)).toAffine.Point) (P : (aux_sym_4300 j₀ t₀).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 →
    s.card = p ^ 2 → (∀ Q ∈ s, p • Q = 0) → addOrderOf P = p →
      ∃ P₀ : (aux_sym_4300 j₀ (0 : L)).toAffine.Point, addOrderOf P₀ = p ∧ ∀ k : ℕ, 0 < k → k < p →
        w.valuation L ((k • P).xRep 0 - (k • P₀).xRep 0) < 1

def numberFieldPowerSeriesLaurentDef : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ) (P₀ : (aux_sym_4300 j₀ (0 : K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf P₀ = p →
      ∃ (T : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point)
        (x : ℕ → K⟦X⟧), addOrderOf T = p ∧ ∀ k, 0 < k → k < p →
          (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k) ∧
          constantCoeff (x k) = (k • P₀).xRep 0 ∧
          ∀ (_ : NumberField K) (w : HeightOneSpectrum (𝓞 K)), w.valuation K (6 * p : K) = 1 →
            (∀ i, 0 < i → i < p → w.valuation K ((i • P₀).xRep 0) ≤ 1) →
              ∀ n, w.valuation K (coeff n (x k)) ≤ 1

def polyPowerSeriesLaurentDef_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point)
    (x₁ h_step_43829 : K⟦X⟧), p.Prime → 5 ≤ p → auxDef_806 p j₀ a b l θ → addOrderOf T = p →
    T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_43829 →
    constantCoeff h_step_43829 = aux_sym_6330 j₀ θ (constantCoeff x₁) →
      ∃ (u : K) (φ : K⟦X⟧), auxDef_1142 p j₀ u ∧ auxDef_9398 (j₀ : K) u φ ∧ ∀ μ : ℕ, ∃ g : K⟦X⟧,
        weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)) p T - j₀ -
            Polynomial.aeval (aux_sym_4971 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)) - j₀)
              (trunc μ φ) =
          (aux_sym_4971 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)) - j₀) ^ μ *
            HahnSeries.ofPowerSeries ℤ K g

def numberFieldPowerSeriesPrimeDef_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (j₀ : ℤ) (u : L)
    (φ : L⟦X⟧), p.Prime → 5 ≤ p → w.valuation L (6 * p : L) = 1 → auxDef_1142 p j₀ u →
      auxDef_9398 (j₀ : L) u φ → ∀ n, w.valuation L (coeff n φ) ≤ 1

def auxDef_10663 : Prop := weierstrassNumberFieldZmodDef → weierstrassNumberFieldAlgHomDef_7

def numberFieldPrimeEvalDef : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ) (P : (aux_sym_4300 j₀ (0 : K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf P = p →
      ((aux_sym_4300 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0) ≠ 0 ∧
      ∀ (_ : NumberField K) (w : HeightOneSpectrum (𝓞 K)), w.valuation K (6 * p : K) = 1 →
        (∀ i, 0 < i → i < p → w.valuation K ((i • P).xRep 0) ≤ 1) →
          w.valuation K (((aux_sym_4300 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0)) = 1

def auxDef_3342 : Prop :=
  weierstrassNumberFieldZmodDef → weierstrassEvalDef_2 → numberFieldPrimeFinsetDef_2 → numberFieldPrimeEvalDef

def auxDef_12305 : Prop := weierstrassEvalDef_2 → numberFieldPrimeEvalDef → numberFieldPowerSeriesLaurentDef

def auxDef_10003 : Prop := weierstrassEvalDef_2 → numberFieldPrimeFinsetDef_2 → numberFieldPrimeFinsetDef

def auxDef_7033 : Prop := weierstrassNumberFieldPrimeDef_10 → weierstrassNumberFieldPrimeDef_16 → weierstrassNumberFieldAlgHomDef

def auxDef_13278 : Prop := weierstrassEvalDef_3 → weierstrassEvalDef_2

def auxDef_4053 : Prop :=
  weierstrassDef_73 → polyPowerSeriesCoeffDef_4 → weierstrassNumberFieldAlgHomDef_7 → weierstrassPrimeDef_57 → weierstrassNumberFieldAlgHomDef → weierstrassEvalDef_2 →
    numberFieldPrimeFinsetDef_2 → numberFieldPrimeFinsetDef → numberFieldPowerSeriesLaurentDef → polyPowerSeriesLaurentDef_3 → numberFieldPowerSeriesPrimeDef_2 →
      weierstrassNumberFieldPowerSeriesDef

end AuxNs3019
