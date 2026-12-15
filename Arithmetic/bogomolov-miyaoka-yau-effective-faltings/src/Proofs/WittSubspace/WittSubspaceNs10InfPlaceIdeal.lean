import Proofs.WittSubspace.WittSubspaceNs10WittSubspaceStruct70

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville MvPolynomial NumberField WittSubspaceNs70

def InfPlaceIdealNormIdealStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExpDef_2 F * N w ≤ w u ∧ w u ≤ 3 * finrankExpDef_2 F * N w

def ExpStruct26 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ IsInfPlaceLePred2 (u * v) (Real.exp (logNorm u))

def LogNormStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ finrankExpDef_2 F * c → IsInfPlaceLePred2 x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * finrankExpDef_2 F * c ∧
    Real.log (finrankExpDef_2 F * c) ≤ logNorm x ∧ logNorm x ≤ Real.log (3 * finrankExpDef_2 F * c)

def LogNormStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm u ≤ logNorm U ∧
    logHeightFinrankDef_2 U ≤ logHeightFinrankDef_2 u + Real.log (9 * finrankExpDef_2 F) ∧ logHeightFinrankDef_2 V ≤ logHeightFinrankDef_2 u + Real.log (9 * finrankExpDef_2 F) ∧
    logHeightFinrankDef_2 M ≤ Real.log (9 * finrankExpDef_2 F ^ 2) ∧ logNorm M ≤ Real.log (9 * finrankExpDef_2 F ^ 2)

def LogStruct32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    artinGaloisDef_10 (wittSubspaceDef_166 B k) F ≤ J →
    2 ≤ finrankExpDef_2 F ∧ 0 < J ∧ artinGaloisDef_10 (B (wittSubspaceDef_442 k)) F ≤ 2 * J ∧
    (B (wittSubspaceDef_442 k) : ℝ) * Real.log (9 * finrankExpDef_2 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * finrankExpDef_2 F ^ 2) ≤ J ∧ Real.log (9 * finrankExpDef_2 F) ≤ J / 4

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
