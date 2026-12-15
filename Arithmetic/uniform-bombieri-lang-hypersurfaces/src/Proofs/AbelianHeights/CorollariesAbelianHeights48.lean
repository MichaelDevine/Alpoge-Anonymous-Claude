module

public import Proofs.AbelianHeights.CorollariesNumberFieldSchemesCurvesStruct92

@[expose] public section

namespace Corollaries

open Real Filter Topology WeierstrassCurve

noncomputable def abelianHeightsDef_48 (L : PeriodPair) : ℂ := L.g₂ ^ 3 - 27 * L.g₃ ^ 2

def IsDerivIffPred6 : Prop :=
  ∀ L : PeriodPair, abelianHeightsDef_48 L ≠ 0 ∧
    ∀ z ∉ L.lattice, (L.derivWeierstrassP z = 0 ↔ 2 * z ∈ L.lattice)

def IsAbelianHeightsEqPred988 : Prop := IsAbelianHeightsExistsPred152 → IsDerivIffPred6

def IsHasDerivDerivEqPred : Prop :=
  ∀ L : PeriodPair, ∀ z ∉ L.lattice, HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z ∧
    HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z

def IsTendstoDerivNePred : Prop :=
  ∀ L : PeriodPair, Tendsto (fun z => z ^ 2 * L.weierstrassP z) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun z => z ^ 3 * L.derivWeierstrassP z) (𝓝[≠] 0) (𝓝 (-2))

noncomputable def derivDef_72 (L : PeriodPair) (z w : ℂ) : ℂ :=
  (L.derivWeierstrassP z - L.derivWeierstrassP w) / (L.weierstrassP z - L.weierstrassP w)

def IsAbelianHeightsNePred : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      L.weierstrassP (z + w) = derivDef_72 L z w ^ 2 / 4 - L.weierstrassP z - L.weierstrassP w

def IsAbelianHeightsEqPred362 : Prop :=
  IsAbelianHeightsExistsPred152 → IsHasDerivDerivEqPred → IsTendstoDerivNePred → IsAbelianHeightsNePred

def IsDerivNePred : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w → L.derivWeierstrassP (z + w) =
      -(L.derivWeierstrassP z + derivDef_72 L z w * (L.weierstrassP (z + w) - L.weierstrassP z))

def IsAbelianHeightsEqPred448 : Prop := IsHasDerivDerivEqPred → IsAbelianHeightsNePred → IsDerivNePred

noncomputable def abelianHeightsDef_220 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

noncomputable def derivDef_62 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * abelianHeightsDef_220 W L z - W.a₃) / 2

def IsAbelianHeightsExistsPred212 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsAbelianHeightsEqPred336 W L →
    (∀ z ∉ L.lattice, W.toAffine.Nonsingular (abelianHeightsDef_220 W L z) (derivDef_62 W L z)) ∧
    ∀ x y : ℂ, W.toAffine.Equation x y → ∃ z ∉ L.lattice, abelianHeightsDef_220 W L z = x ∧ derivDef_62 W L z = y

def IsAbelianHeightsEqPred828 : Prop := IsAbelianHeightsExistsPred152 → IsDerivIffPred6 → IsAbelianHeightsExistsPred212

def IsAbelianHeightsNePred2 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      abelianHeightsDef_220 W L (z + w) = W.toAffine.addX (abelianHeightsDef_220 W L z) (abelianHeightsDef_220 W L w)
        (W.toAffine.slope (abelianHeightsDef_220 W L z) (abelianHeightsDef_220 W L w) (derivDef_62 W L z) (derivDef_62 W L w)) ∧
      derivDef_62 W L (z + w) = W.toAffine.addY (abelianHeightsDef_220 W L z) (abelianHeightsDef_220 W L w) (derivDef_62 W L z)
        (W.toAffine.slope (abelianHeightsDef_220 W L z) (abelianHeightsDef_220 W L w) (derivDef_62 W L z) (derivDef_62 W L w))

def IsAbelianHeightsEqPred1198 : Prop := IsAbelianHeightsNePred → IsDerivNePred → IsAbelianHeightsNePred2

def IsAbelianHeightsEqPred446 : Prop :=
  IsAbelianHeightsExistsPred152 → IsAbelianHeightsExistsPred212 → IsAbelianHeightsNePred2 → IsSurjIffPred2

def IsAbelianHeightsExistsPred180 : Prop :=
  ∀ (L : PeriodPair) (f g : ℂ → ℂ), Meromorphic f → Meromorphic g →
    (∀ l ∈ L.lattice, ∀ z, f (z + l) = f z) → (∀ l ∈ L.lattice, ∀ z, g (z + l) = g z) →
    (∀ z, meromorphicOrderAt g z ≠ ⊤) → (∀ z, meromorphicOrderAt g z ≤ meromorphicOrderAt f z) →
      ∃ c : ℂ, ∀ z, f =ᶠ[𝓝[≠] z] fun u => c * g u

def IsWittMatrixPrimeDvdPred : Prop :=
  ∀ (L : PeriodPair) (z : ℂ),
    (z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = ((-3 : ℤ) : WithTop ℤ)) ∧
    (z ∉ L.lattice → 2 * z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 1) ∧
    (2 * z ∉ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 0)

def IsAbelianHeightsEqPred314 : Prop := IsDerivIffPred6 → IsHasDerivDerivEqPred → IsWittMatrixPrimeDvdPred

def IsAbelianHeightsExistsPred136 (L L' : PeriodPair) (s : Finset ℂ) : Prop :=
  L.lattice ≤ L'.lattice ∧ (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) ∧
    (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') ∧
    ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice

def IsCardMemPred : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), IsAbelianHeightsExistsPred136 L L' s →
    ∀ x ∈ L'.lattice, ((s.card : ℂ) + 1) * x ∈ L.lattice

def IsDerivCardProdMemPred : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), IsAbelianHeightsExistsPred136 L L' s → Even s.card → ∀ z ∉ L'.lattice,
    L.derivWeierstrassP z * ∏ t ∈ s, L.derivWeierstrassP (z + t) =
      (∏ t ∈ s, L.derivWeierstrassP t) * L'.derivWeierstrassP z

def IsAbelianHeightsEqPred498 : Prop :=
  IsAbelianHeightsExistsPred180 → IsWittMatrixPrimeDvdPred → IsTendstoDerivNePred → IsCardMemPred → IsDerivCardProdMemPred

def IsAbelianHeightsEqPred756 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), 2 * a ∈ L.lattice → 2 * b ∈ L.lattice → a ∉ L.lattice →
    b ∉ L.lattice → a + b ∉ L.lattice → ∀ z : ℂ, 2 * z ∉ L.lattice →
      L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
        L.derivWeierstrassP (z + (a + b)) = abelianHeightsDef_48 L

def AbelianHeightsNs142 : Prop :=
  IsAbelianHeightsExistsPred152 → IsDerivIffPred6 → IsHasDerivDerivEqPred → IsTendstoDerivNePred → IsAbelianHeightsExistsPred180 →
    IsWittMatrixPrimeDvdPred → IsAbelianHeightsEqPred756

def IsAbelianHeightsEqPred254 : Prop :=
  IsCardMemPred → IsDerivCardProdMemPred → IsAbelianHeightsEqPred756 → IsDerivCardProdExistsPred

def IsPrimeIffPred16 : Prop :=
  ∀ (L : PeriodPair) (p : ℕ) (t : ℂ), p.Prime → t ∉ L.lattice → (p : ℂ) * t ∈ L.lattice →
    ∃ L' : PeriodPair, ∀ z, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * t ∈ L.lattice

def IsAbelianHeightsIffPred12 : Prop :=
  ∀ (L : PeriodPair) (c : ℂ), c ≠ 0 → ∃ L' : PeriodPair, (∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) ∧
    abelianHeightsDef_48 L' = c ^ 12 * abelianHeightsDef_48 L

def IsPrimeExistsPred140 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 →
    IsAbelianHeightsEqPred336 W L → p.Prime → 3 ≤ p → addOrderOf T = p →
      ∃ L' : PeriodPair, (∀ ω ∈ L'.lattice, (p : ℂ) * ω ∈ L.lattice) ∧
        abelianHeightsDef_48 L' * abelianHeightsDef_502 W p T = W.Δ

def IsAbelianHeightsEqPred516 : Prop := IsSurjIffPred2 → IsDerivCardProdExistsPred → IsPrimeIffPred16 → IsPrimeExistsPred140

def IsPrimeNormExistsPred : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p → 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖abelianHeightsDef_502 W p T‖

def IsAbelianHeightsEqPred318 : Prop :=
  IsAbelianHeightsExistsPred252 → IsPrimeExistsPred140 → IsNormExistsPred24 → IsNormNeZeroPred2 → IsPrimeNormExistsPred

def IsPrimeCardProdIffPred : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ 12 * ∏ T ∈ s, twoCubic W (T.xRep 0) ^ 2 = W.Δ ^ (p ^ 2 - 1)

def IsAbelianHeightsEqPred822 : Prop :=
  IsAbelianHeightsExistsPred252 → IsSurjIffPred2 → IsDerivCardProdExistsPred → IsAbelianHeightsIffPred12 → IsPrimeCardProdIffPred

def IsAbelianHeightsEqPred802 : Prop := IsPrimeNormExistsPred → IsPrimeCardProdIffPred → IsPrimeCardNormIffPred

end Corollaries
