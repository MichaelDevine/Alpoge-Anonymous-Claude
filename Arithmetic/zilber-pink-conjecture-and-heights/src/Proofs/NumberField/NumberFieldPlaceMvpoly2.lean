import Proofs.NumberField.NumberFieldPlaceMvpoly50

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 MvPolynomial NumberField aux_sym_349

def numberFieldPlaceProdDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, numberFieldFinrankExpDef_4 F * N w ≤ w u ∧ w u ≤ 3 * numberFieldFinrankExpDef_4 F * N w

def numberFieldDef_130 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ numberFieldPlaceDef_16 (u * v) (Real.exp (aux_sym_4393 u))

def numberFieldRingHomComplexDef_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ numberFieldFinrankExpDef_4 F * c → numberFieldPlaceDef_16 x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * numberFieldFinrankExpDef_4 F * c ∧
    Real.log (numberFieldFinrankExpDef_4 F * c) ≤ aux_sym_4393 x ∧ aux_sym_4393 x ≤ Real.log (3 * numberFieldFinrankExpDef_4 F * c)

def numberFieldRingHomComplexDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ aux_sym_4393 u ≤ aux_sym_4393 U ∧
    aux_sym_2211 U ≤ aux_sym_2211 u + Real.log (9 * numberFieldFinrankExpDef_4 F) ∧ aux_sym_2211 V ≤ aux_sym_2211 u + Real.log (9 * numberFieldFinrankExpDef_4 F) ∧
    aux_sym_2211 M ≤ Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ∧ aux_sym_4393 M ≤ Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2)

def numberFieldLogDef_25 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    auxDef_26 (auxDef_1681 B k) F ≤ J →
    2 ≤ numberFieldFinrankExpDef_4 F ∧ 0 < J ∧ auxDef_26 (B (auxDef_5527 k)) F ≤ 2 * J ∧
    (B (auxDef_5527 k) : ℝ) * Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ≤ J ∧ Real.log (9 * numberFieldFinrankExpDef_4 F) ≤ J / 4

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
