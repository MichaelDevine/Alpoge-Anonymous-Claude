module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

noncomputable def weierstrassFinsetSumDef_4 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄)

noncomputable def weierstrassFinsetSumDef_3 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p,
    (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 + 3 * W.b₄ * (k • T).xRep 0 + W.b₆)

noncomputable def weierstrassDef_74 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : WeierstrassCurve K where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * weierstrassFinsetSumDef_4 W p T / 2
  a₆ := W.a₆ - W.b₂ * weierstrassFinsetSumDef_4 W p T / 2 - 7 * weierstrassFinsetSumDef_3 W p T / 2

def weierstrassNumberFieldPrimeDef_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (weierstrassDef_74 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, aux_sym_6085 W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def weierstrassNumberFieldPlaceDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : InfinitePlace L,
      v ((k • T).xRep 0 + W.b₂ / 12) ^ 6 ≤ (p : ℝ) ^ 12 * max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def weierstrassNumberFieldPlaceDef_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : FinitePlace L,
      (v (36 * (p : L) ^ 2) * v ((k • T).xRep 0 + W.b₂ / 12)) ^ 6 ≤ max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def auxDef_12355 : Prop :=
  weierstrassComplexDef_31 → weierstrassComplexDef_6 → complexFinsetCardDef_4 → weierstrassNumberFieldPrimeDef_2

def auxDef_1301 : Prop :=
  weierstrassComplexDef_31 → weierstrassComplexDef_6 → weierstrassComplexNormDef_2 → weierstrassNumberFieldPlaceDef

def auxDef_6413 : Prop :=
  weierstrassNumberFieldPrimeDef_2 → weierstrassNumberFieldPlaceDef → weierstrassNumberFieldPlaceDef_2 → numberFieldDef_194

end AuxNs3019
