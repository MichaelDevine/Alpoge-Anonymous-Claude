module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField16

@[expose] public section

namespace AuxNs3019

open Real Filter Topology WeierstrassCurve

noncomputable def complexDef_31 (L : PeriodPair) : ℂ := L.g₂ ^ 3 - 27 * L.g₃ ^ 2

def auxDef_11855 : Prop :=
  ∀ L : PeriodPair, complexDef_31 L ≠ 0 ∧
    ∀ z ∉ L.lattice, (L.derivWeierstrassP z = 0 ↔ 2 * z ∈ L.lattice)

def auxDef_12054 : Prop := weierstrassComplexDef_18 → auxDef_11855

def weierstrassDerivDef : Prop :=
  ∀ L : PeriodPair, ∀ z ∉ L.lattice, HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z ∧
    HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z

def weierstrassTendstoNhdsDef : Prop :=
  ∀ L : PeriodPair, Tendsto (fun z => z ^ 2 * L.weierstrassP z) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun z => z ^ 3 * L.derivWeierstrassP z) (𝓝[≠] 0) (𝓝 (-2))

noncomputable def aux_sym_5740 (L : PeriodPair) (z w : ℂ) : ℂ :=
  (L.derivWeierstrassP z - L.derivWeierstrassP w) / (L.weierstrassP z - L.weierstrassP w)

def weierstrassComplexDef_8 : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      L.weierstrassP (z + w) = aux_sym_5740 L z w ^ 2 / 4 - L.weierstrassP z - L.weierstrassP w

def auxDef_4503 : Prop :=
  weierstrassComplexDef_18 → weierstrassDerivDef → weierstrassTendstoNhdsDef → weierstrassComplexDef_8

def weierstrassComplexDef_4 : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w → L.derivWeierstrassP (z + w) =
      -(L.derivWeierstrassP z + aux_sym_5740 L z w * (L.weierstrassP (z + w) - L.weierstrassP z))

def auxDef_5315 : Prop := weierstrassDerivDef → weierstrassComplexDef_8 → weierstrassComplexDef_4

noncomputable def aux_sym_2585 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

noncomputable def weierstrassComplexDef_13 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * aux_sym_2585 W L z - W.a₃) / 2

def weierstrassComplexDef_23 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), weierstrassComplexDef_10 W L →
    (∀ z ∉ L.lattice, W.toAffine.Nonsingular (aux_sym_2585 W L z) (weierstrassComplexDef_13 W L z)) ∧
    ∀ x y : ℂ, W.toAffine.Equation x y → ∃ z ∉ L.lattice, aux_sym_2585 W L z = x ∧ weierstrassComplexDef_13 W L z = y

def auxDef_10025 : Prop := weierstrassComplexDef_18 → auxDef_11855 → weierstrassComplexDef_23

def weierstrassComplexDef_12 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      aux_sym_2585 W L (z + w) = W.toAffine.addX (aux_sym_2585 W L z) (aux_sym_2585 W L w)
        (W.toAffine.slope (aux_sym_2585 W L z) (aux_sym_2585 W L w) (weierstrassComplexDef_13 W L z) (weierstrassComplexDef_13 W L w)) ∧
      weierstrassComplexDef_13 W L (z + w) = W.toAffine.addY (aux_sym_2585 W L z) (aux_sym_2585 W L w) (weierstrassComplexDef_13 W L z)
        (W.toAffine.slope (aux_sym_2585 W L z) (aux_sym_2585 W L w) (weierstrassComplexDef_13 W L z) (weierstrassComplexDef_13 W L w))

def auxDef_14231 : Prop := weierstrassComplexDef_8 → weierstrassComplexDef_4 → weierstrassComplexDef_12

def auxDef_5305 : Prop :=
  weierstrassComplexDef_18 → weierstrassComplexDef_23 → weierstrassComplexDef_12 → weierstrassComplexDef_6

def complexNhdsDef : Prop :=
  ∀ (L : PeriodPair) (f g : ℂ → ℂ), Meromorphic f → Meromorphic g →
    (∀ l ∈ L.lattice, ∀ z, f (z + l) = f z) → (∀ l ∈ L.lattice, ∀ z, g (z + l) = g z) →
    (∀ z, meromorphicOrderAt g z ≠ ⊤) → (∀ z, meromorphicOrderAt g z ≤ meromorphicOrderAt f z) →
      ∃ c : ℂ, ∀ z, f =ᶠ[𝓝[≠] z] fun u => c * g u

def auxDef_5921 : Prop :=
  ∀ (L : PeriodPair) (z : ℂ),
    (z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = ((-3 : ℤ) : WithTop ℤ)) ∧
    (z ∉ L.lattice → 2 * z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 1) ∧
    (2 * z ∉ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 0)

def auxDef_3785 : Prop := auxDef_11855 → weierstrassDerivDef → auxDef_5921

def complexFinsetDef_9 (L L' : PeriodPair) (s : Finset ℂ) : Prop :=
  L.lattice ≤ L'.lattice ∧ (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) ∧
    (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') ∧
    ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice

def complexFinsetCardDef : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), complexFinsetDef_9 L L' s →
    ∀ x ∈ L'.lattice, ((s.card : ℂ) + 1) * x ∈ L.lattice

def complexFinsetCardDef_2 : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), complexFinsetDef_9 L L' s → Even s.card → ∀ z ∉ L'.lattice,
    L.derivWeierstrassP z * ∏ t ∈ s, L.derivWeierstrassP (z + t) =
      (∏ t ∈ s, L.derivWeierstrassP t) * L'.derivWeierstrassP z

def auxDef_5741 : Prop :=
  complexNhdsDef → auxDef_5921 → weierstrassTendstoNhdsDef → complexFinsetCardDef → complexFinsetCardDef_2

def auxDef_9067 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), 2 * a ∈ L.lattice → 2 * b ∈ L.lattice → a ∉ L.lattice →
    b ∉ L.lattice → a + b ∉ L.lattice → ∀ z : ℂ, 2 * z ∉ L.lattice →
      L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
        L.derivWeierstrassP (z + (a + b)) = complexDef_31 L

def AuxNs1815 : Prop :=
  weierstrassComplexDef_18 → auxDef_11855 → weierstrassDerivDef → weierstrassTendstoNhdsDef → complexNhdsDef →
    auxDef_5921 → auxDef_9067

def auxDef_3288 : Prop :=
  complexFinsetCardDef → complexFinsetCardDef_2 → auxDef_9067 → complexFinsetCardDef_4

def primeComplexDef_14 : Prop :=
  ∀ (L : PeriodPair) (p : ℕ) (t : ℂ), p.Prime → t ∉ L.lattice → (p : ℂ) * t ∈ L.lattice →
    ∃ L' : PeriodPair, ∀ z, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * t ∈ L.lattice

def complexDef_577 : Prop :=
  ∀ (L : PeriodPair) (c : ℂ), c ≠ 0 → ∃ L' : PeriodPair, (∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) ∧
    complexDef_31 L' = c ^ 12 * complexDef_31 L

def weierstrassPrimeComplexDef_7 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 →
    weierstrassComplexDef_10 W L → p.Prime → 3 ≤ p → addOrderOf T = p →
      ∃ L' : PeriodPair, (∀ ω ∈ L'.lattice, (p : ℂ) * ω ∈ L.lattice) ∧
        complexDef_31 L' * weierstrassFinsetProdDef W p T = W.Δ

def auxDef_5911 : Prop := weierstrassComplexDef_6 → complexFinsetCardDef_4 → primeComplexDef_14 → weierstrassPrimeComplexDef_7

def weierstrassPrimeComplexDef_4 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p → 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖weierstrassFinsetProdDef W p T‖

def auxDef_3833 : Prop :=
  weierstrassComplexDef_31 → weierstrassPrimeComplexDef_7 → normDef_8 → weierstrassComplexNormDef_2 → weierstrassPrimeComplexDef_4

def weierstrassPrimeComplexDef_5 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ 12 * ∏ T ∈ s, aux_sym_6085 W (T.xRep 0) ^ 2 = W.Δ ^ (p ^ 2 - 1)

def auxDef_9965 : Prop :=
  weierstrassComplexDef_31 → weierstrassComplexDef_6 → complexFinsetCardDef_4 → complexDef_577 → weierstrassPrimeComplexDef_5

def auxDef_9703 : Prop := weierstrassPrimeComplexDef_4 → weierstrassPrimeComplexDef_5 → weierstrassPrimeComplexDef_8

end AuxNs3019
