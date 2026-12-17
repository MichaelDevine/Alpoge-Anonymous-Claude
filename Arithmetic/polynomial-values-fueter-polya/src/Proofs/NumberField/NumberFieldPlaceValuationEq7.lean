module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

private theorem place_ideal_eq_lem_12 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-aux_sym_7900 v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [aux_sym_7900, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem aux_ne_zero_lem_971 (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage
    FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v aux_sym_6589 => ?_
  change ‖FinitePlace.embedding v x‖ ≠ 1
  rw [place_ideal_eq_lem_12 v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
    (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
  exact aux_sym_6589

private theorem aux_ne_zero_lem_965 (j : F) :
    {v : HeightOneSpectrum (𝓞 F) | numberFieldDef_110 v j} ⊆
      {v | aux_sym_7900 v j ≠ 0} ∪ {v | aux_sym_7900 v (j - 1728) ≠ 0} := by
  rintro v (h | h | h)
  · exact Or.inl (ne_of_lt h)
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)
theorem aux_lem_24435 (M p : ℕ) (j : F) : (auxDef_7332 M p j).Finite := by
  refine ((aux_ne_zero_lem_971 j).union (aux_ne_zero_lem_971 (j - 1728))).subset ?_
  rintro v ⟨-, h | h | h⟩
  · exact Or.inl (ne_of_lt (neg_pos.mp h.1))
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)

theorem finrank_ideal_eq_lem_6 (M p : ℕ) (j : F) :
    numberFieldFinrankIdealDef_28 M p j = (∑ᶠ v ∈ auxDef_7332 M p j, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

theorem aux_lem_14604 (M p : ℕ) (j₁ j₂ : F) : (numberFieldDef_56 M p j₁ j₂).Finite := by
  refine (((aux_ne_zero_lem_971 j₁).union (aux_ne_zero_lem_971 (j₁ - 1728))).union
    ((aux_ne_zero_lem_971 j₂).union (aux_ne_zero_lem_971 (j₂ - 1728)))).subset ?_
  rintro v ⟨-, -, -, h | h⟩
  · exact Or.inl (aux_ne_zero_lem_965 j₁ h)
  · exact Or.inr (aux_ne_zero_lem_965 j₂ h)

theorem finrank_ideal_mem_lem_2 (M p : ℕ) (j₁ j₂ : F) :
    numberFieldFinrankIdealDef_24 M p j₁ j₂ =
      (∑ᶠ v ∈ numberFieldDef_56 M p j₁ j₂, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

end AuxNs3019
