import Proofs.NumberField.NumberFieldEnnrealNnreal8
import Proofs.Measure.MeasureIntegralNumberField10

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def AuxNs1382 : Prop :=
  ∀ A : AuxStruct6, (∀ S : A.M.Sub Unit, A.AuxNs457 S → AuxNs6153.aux_sym_8606 (aux_decl_669 S)) ∧
    ∀ a b : AuxNs6153 A, AuxNs6153.aux_sym_8606 a → AuxNs6153.aux_sym_8606 b → AuxNs6153.aux_sym_8606 (a ⊔ b) ∧ AuxNs6153.aux_sym_8606 (a ⊓ b) ∧
      ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
        ∑' ℓ, w ℓ * (AuxNs6153.index (a ⊔ b) ℓ).toReal + ∑' ℓ, w ℓ * (AuxNs6153.index (a ⊓ b) ℓ).toReal =
          ∑' ℓ, w ℓ * (AuxNs6153.index a ℓ).toReal + ∑' ℓ, w ℓ * (AuxNs6153.index b ℓ).toReal + ∑' ℓ, w ℓ * A.B.auxDef_9267 ℓ a.1 b.1

def logFinsetSumDef_8 : Prop :=
  ∀ (A : AuxStruct6) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}, AuxNs278.aux_decl_987 r Y → AuxNs278.aux_decl_987 r Z → ∀ {q : ℕ},
    2 * r ≤ 2 ^ q → Y (-r) = Z (-r) → (∀ j, A.AuxNs457 (Y j) ∧ A.AuxNs457 (Z j)) →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ {w : Nat.Primes → ℝ} {c : ℝ}, (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ {e : ℝ}, (∀ S S', A.AuxNs457 S → A.AuxNs457 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.auxDef_9267 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * (AuxNs6153.index (auxDef_12078 r Y Z i) ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (AuxNs278.conv r Y Z i)

def AuxNs1293 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}, 0 < δ → AuxNs3783 y δ R → AuxNs3783 z δ R →
    A.B.aux_sym_139 ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal

def AuxNs4771 : Prop :=
  ∀ (A : AuxStruct6) {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.AuxNs1526 y → A.AuxNs1526 z → AuxNs3783 y δ R → AuxNs3783 z δ R →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ e : ℝ, 0 ≤ e → (∀ S S', A.AuxNs457 S → A.AuxNs457 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.auxDef_9267 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.B.aux_sym_139 ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ))

def AuxNs2078 : Prop :=
  ∀ (A : AuxStruct6) {y z : A.M.F} {δ R : ℝ}, 0 < δ → A.AuxNs1526 y → A.AuxNs1526 z → AuxNs3783 y δ R → AuxNs3783 z δ R →
    ∀ (ℓ : Nat.Primes) (n : A.X ℓ), (A.aux_sym_68 ℓ).aux_sym_10069 n = 0 →
      (A.aux_sym_68 ℓ).b y n + (A.aux_sym_68 ℓ).b z n - A.B.aux_sym_139 ℓ y z ≤ (A.aux_sym_68 ℓ).b (y ⊞₂ z) n

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
