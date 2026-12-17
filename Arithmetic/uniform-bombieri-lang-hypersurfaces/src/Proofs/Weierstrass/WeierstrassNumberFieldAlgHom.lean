module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField16

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def weierstrassDef_33 {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  (x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y) - W.b₈

def weierstrassDef_32 {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  2 * (x + y) * (x * y) + W.b₂ * (x * y) + W.b₄ * (x + y) + W.b₆

def weierstrassMultisetDef : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    ∀ (P Q : W.toAffine.Point), P ≠ 0 → Q ≠ 0 → ∀ s t u a b : ℝ,
      s = v (weierstrassDef_33 W (P.xRep 0) (Q.xRep 0)) → t = v (weierstrassDef_32 W (P.xRep 0) (Q.xRep 0)) →
      u = v (P.xRep 0 - Q.xRep 0) ^ 2 → a = v ((P + Q).xRep 0) → b = v ((P - Q).xRep 0) →
        (∀ r : ℝ, 0 < r → 0 < u → s = r ^ 2 * u → t ≤ r * u → a = r ∧ b = r) ∧
        (∀ r : ℝ, 0 < r → 0 < u → s ≤ r ^ 2 * u → t ≤ r * u → a ≤ r ∧ b ≤ r) ∧
        (0 < u → s * u < t ^ 2 → ({a, b} : Multiset ℝ) = {t / u, s / t}) ∧
        (u = 0 → 0 < t → ({a, b} : Multiset ℝ) = {1, s / t}) ∧
        (0 < s → t ≤ s → u ≤ s → 1 ≤ a ∧ 1 ≤ b)

def weierstrassMultisetDef_3 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P Q : W.toAffine.Point) : Prop :=
  ({aux_sym_9238 v W (P + Q), aux_sym_9238 v W (P - Q)} : Multiset ℝ) =
    {min (aux_sym_9238 v W P) (aux_sym_9238 v W Q) / max (aux_sym_9238 v W P) (aux_sym_9238 v W Q),
      max (aux_sym_9238 v W P * aux_sym_9238 v W Q)
        (v W.b₈ / (aux_sym_9238 v W P * aux_sym_9238 v W Q))}

def weierstrassDef_30 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    weierstrassDef_52 v W → ∀ P Q : W.toAffine.Point, 1 ≤ v (P.xRep 0) → v (Q.xRep 0) < 1 →
      weierstrassMultisetDef_3 v W P Q

def weierstrassDef_19 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    weierstrassDef_52 v W → ∀ P Q : W.toAffine.Point, v (P.xRep 0) < 1 → v (Q.xRep 0) ≤ √(v W.b₈) →
      weierstrassMultisetDef_3 v W P Q

def weierstrassDef_60 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    weierstrassDef_52 v W → ∀ P Q : W.toAffine.Point, √(v W.b₈) < v (Q.xRep 0) →
      v (Q.xRep 0) ≤ v (P.xRep 0) → v (P.xRep 0) < 1 → weierstrassMultisetDef_3 v W P Q

def auxDef_10323 : Prop := weierstrassMultisetDef → weierstrassDef_30

def auxDef_3297 : Prop := weierstrassMultisetDef → weierstrassDef_19

def auxDef_7331 : Prop := weierstrassMultisetDef → weierstrassDef_60

def auxDef_7245 : Prop := weierstrassDef_30 → weierstrassDef_19 → weierstrassDef_60 → weierstrassMultisetDef_2

def primeFinsetMultisetDef : Prop :=
  ∀ (n : ℝ) (p : ℕ) (i : ℕ → ℝ), 0 < n → p.Prime → 3 ≤ p → i 0 = 0 → i p = 0 → 0 ≤ i 1 →
    i 1 ≤ n / 2 → (∀ k, ({i (k + 2), i k} : Multiset ℝ) =
      {|i (k + 1) - i 1|, min (i (k + 1) + i 1) (n - (i (k + 1) + i 1))}) →
      (∀ k, i k = 0) ∨ ((∀ k ∈ Finset.Ico 1 p, 0 < i k ∧ i k < n / 2) ∧
        4 * p * ∑ k ∈ Finset.Ico 1 p, i k = ((p : ℝ) ^ 2 - 1) * n)

def primeFinsetMultisetDef_2 : Prop :=
  ∀ (β : ℝ) (p : ℕ) (f : ℕ → ℝ), 0 < β → β < 1 → p.Prime → 3 ≤ p → f 0 = 1 → f p = 1 →
    (∀ k, √β ≤ f k ∧ f k ≤ 1) → (∀ k, ({f (k + 2), f k} : Multiset ℝ) =
      {min (f (k + 1)) (f 1) / max (f (k + 1)) (f 1),
        max (f (k + 1) * f 1) (β / (f (k + 1) * f 1))}) →
      (∀ k, f k = 1) ∨ ((∀ k ∈ Finset.Ico 1 p, √β < f k ∧ f k < 1) ∧
        (∏ k ∈ Finset.Ico 1 p, f k) ^ (4 * p) = β ^ (p ^ 2 - 1))

def auxDef_13893 : Prop := primeFinsetMultisetDef → primeFinsetMultisetDef_2

def auxDef_13602 : Prop := weierstrassMultisetDef_2 → primeFinsetMultisetDef_2 → weierstrassPrimeDef_54

def weierstrassAlgHomDef_7 : Prop :=
  ∀ (F K K' : Type) [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    (W : WeierstrassCurve F) (f : K →ₐ[F] K') (p : ℕ) (T : (W.baseChange K).toAffine.Point),
      weierstrassFinsetProdDef (W.baseChange K') p (Affine.Point.map (W' := W) f T) =
        f (weierstrassFinsetProdDef (W.baseChange K) p T)

def weierstrassPrimeDef_39 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ (p : ℕ) (T : (C • W).toAffine.Point),
      p.Prime → addOrderOf T = p → weierstrassFinsetProdDef W p (e T) = weierstrassFinsetProdDef (C • W) p T

def auxDef_4837 : Prop := weierstrassDef_73 → weierstrassPrimeDef_39

def weierstrassPrimeDef_47 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K), IsNonarchimedean v → W.Δ ≠ 0 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      (v (aux_sym_4971 W) ≤ 1 → v 6 ^ (12 * (p - 1)) ≤ v (weierstrassFinsetProdDef W p T)) ∧
      (1 < v (aux_sym_4971 W) → v (aux_sym_4971 W) ^ (p - 1) ≤ v (weierstrassFinsetProdDef W p T) ∨
        v (weierstrassFinsetProdDef W p T) ^ p * v (aux_sym_4971 W) ^ (p - 1) = 1)

def auxDef_2251 : Prop := weierstrassPrimeDef_39 → weierstrassPrimeDef_54 → weierstrassPrimeDef_30 → weierstrassPrimeDef_47

def numberFieldAlgHomDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ) (q : ℝ), IsNonarchimedean v ∧ 1 < q ∧
      ∀ x : F, x ≠ 0 → v (algebraMap F (AlgebraicClosure F) x) = q ^ (-aux_sym_7900 w x)

def numberFieldDef_10 {F : Type} [Field F] [NumberField F] (p : ℕ) (j ρ : F)
    (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  (0 ≤ aux_sym_7900 w j → aux_sym_7900 w ρ ≤ 12 * (p - 1) * aux_sym_7900 w (6 : F)) ∧
  (aux_sym_7900 w j < 0 → aux_sym_7900 w ρ ≤ (p - 1) * aux_sym_7900 w j ∨ p * aux_sym_7900 w ρ = -(p - 1) * aux_sym_7900 w j)

def weierstrassNumberFieldAlgHomDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : auxDef_4766 W)
    (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p T →
      ρ ≠ 0 ∧ ∀ w, numberFieldDef_10 p (aux_sym_4971 W) ρ w

def auxDef_8492 : Prop := numberFieldAlgHomDef_8 → weierstrassPrimeDef_30 → weierstrassPrimeDef_47 → weierstrassNumberFieldAlgHomDef_4

def auxDef_6529 : Prop := weierstrassAlgHomDef_7 → weierstrassNumberFieldAlgHomDef_4 → weierstrassNumberFieldPrimeDef_20

end AuxNs3019
