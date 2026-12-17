module
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

namespace AuxNs599

open NumberField IsDedekindDomain Real Module aux_sym_4157

variable {F : Type} [Field F] [NumberField F]

noncomputable def aux_sym_7900 (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ :=
  -WithZero.log (v.valuation F x)

noncomputable def auxDef_3661 (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def auxDef_13828 (n : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (aux_sym_7900 v j = 1 ∨ aux_sym_7900 v j = 2 ∨ aux_sym_7900 v (j - 1728) = 1)}

def auxDef_4839 (n M : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -aux_sym_7900 v j ∧ -aux_sym_7900 v j < M}

def auxDef_907 (F : Type) [Field F] [NumberField F] (κ c : ℝ) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ κ * finrankIdealLogDef_6 x + c

end AuxNs599
