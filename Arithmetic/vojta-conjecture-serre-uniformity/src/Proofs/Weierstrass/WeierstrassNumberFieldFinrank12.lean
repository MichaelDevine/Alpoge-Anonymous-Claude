module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly10

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

noncomputable def auxDef_3976 (c γ d : ℕ) (κ a : ℝ) : ℝ :=
  (10 ^ 50 * (c + 1) * (d * (γ + 1) * (1 + a) / (1 - 5 * κ / 6)) ^ 2) ^ (8 * (γ + 1))

def weierstrassNumberFieldFinrankDef_27 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → numberFieldDef_207 F κ a →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → weierstrassRingHomComplexDef_3 W → p.Prime →
      auxDef_3976 c γ (finrank ℚ F) κ a < p → weierstrassMatrixZmodDef_4 W p

def weierstrassNumberFieldFinrankDef_49 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → numberFieldDef_207 F κ a →
    ∀ (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime →
      auxDef_3976 c γ (finrank ℚ F) κ a < p → auxDef_14281 W₁ W₂ p → weierstrassPolyAevalDef_2 W₁ W₂

end AuxNs3019
