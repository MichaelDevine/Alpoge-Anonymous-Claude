module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly10

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def auxDef_3661 {F : Type} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def auxDef_13828 {F : Type} [Field F] [NumberField F] (n : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (aux_sym_7900 v j = 1 ∨ aux_sym_7900 v j = 2 ∨ aux_sym_7900 v (j - 1728) = 1)}

def auxDef_4839 {F : Type} [Field F] [NumberField F] (n M : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -aux_sym_7900 v j ∧ -aux_sym_7900 v j < M}

def numberFieldLogDef_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (j : F) (n M : ℕ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 →
    0 < M → finrankIdealLogDef_6 (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + auxDef_3661 (auxDef_13828 n j) +
      auxDef_3661 (auxDef_4839 n M j) + 2 * log 1728

def numberFieldLogDef_22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), numberFieldDef_207 F κ c → 0 ≤ κ →
    ∀ (j : F) (n M : ℕ) (ε : ℝ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 → 0 < M →
    auxDef_3661 (auxDef_13828 n j) + auxDef_3661 (auxDef_4839 n M j) ≤ ε * (ht j + 1) →
    κ * (5 / 6 + 1 / M + ε) < 1 →
    ht j ≤ (κ * (log n + ε + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + ε))

end AuxNs3019
