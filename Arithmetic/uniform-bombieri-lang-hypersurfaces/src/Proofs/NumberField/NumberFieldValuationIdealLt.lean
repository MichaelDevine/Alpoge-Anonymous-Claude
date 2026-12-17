module
public import Proofs.NumberField.NumberFieldFinrankIdeal18
public import Proofs.Weierstrass.WeierstrassGaloisNumberField16

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem aux_lt_lem_158 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < aux_sym_7900 v x) : v.valuation F x < 1 := by
  unfold aux_sym_7900 at h
  by_cases hx : v.valuation F x = 0
  · rw [hx]
    exact zero_lt_one
  · have h' : WithZero.log (v.valuation F x) < 0 := by omega
    simpa using (WithZero.log_lt_iff_lt_exp hx).1 h'

private theorem aux_lt_lem_766 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < -aux_sym_7900 v x) : 1 < v.valuation F x := by
  unfold aux_sym_7900 at h
  have hx : v.valuation F x ≠ 0 := by
    intro hx
    rw [hx, WithZero.log_zero] at h
    simp at h
  have h' : (0 : ℤ) < WithZero.log (v.valuation F x) := by omega
  simpa using (WithZero.lt_log_iff_exp_lt hx).1 h'

private theorem aux_eq_lem_12585 (v : HeightOneSpectrum (𝓞 F)) (x : F) : aux_sym_7900 v x⁻¹ = -aux_sym_7900 v x := by
  unfold aux_sym_7900
  rw [map_inv₀, WithZero.log_inv]

private theorem aux_eq_zero_lem_673 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : aux_sym_7900 v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F (n : 𝓞 F)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) v).2 h
  rw [map_natCast] at h1
  unfold aux_sym_7900
  rw [h1]
  simp

private theorem aux_eq_lem_8882 {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : 0 < -aux_sym_7900 v j) : aux_sym_7900 v (j - 1728) = aux_sym_7900 v j := by
  have hj := aux_lt_lem_766 h
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    calc v.valuation F (1728 : F) = v.valuation F (algebraMap (𝓞 F) F 1728) := by
          rw [map_ofNat (algebraMap (𝓞 F) F)]
      _ ≤ 1 := HeightOneSpectrum.valuation_le_one (K := F) v (1728 : 𝓞 F)
  unfold aux_sym_7900
  rw [Valuation.map_sub_eq_of_lt_left _ (h1728.trans_lt hj)]

private theorem aux_lt_lem_400 (j : F) :
    {v : HeightOneSpectrum (𝓞 F) |
      0 < -aux_sym_7900 v j ∨ 0 < aux_sym_7900 v j ∨ 0 < aux_sym_7900 v (j - 1728)}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) j).union
    ((HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹))).subset ?_
  rintro v (h | h | h)
  · exact Or.inl (aux_lt_lem_766 h)
  · refine Or.inr (Or.inl (aux_lt_lem_766 ?_))
    rw [aux_eq_lem_12585]
    omega
  · refine Or.inr (Or.inr (aux_lt_lem_766 ?_))
    rw [aux_eq_lem_12585]
    omega

theorem aux_le_lem_1792 (j : F) (p M : ℕ) :
    auxDef_3661 (auxDef_13828 (6 * p) j) + auxDef_3661 (auxDef_4839 (6 * p) M j) ≤
      numberFieldFinrankIdealDef_28 M p j := by
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | aux_sym_7900 v (6 * p : F) = 0 ∧
      ((0 < -aux_sym_7900 v j ∧ -aux_sym_7900 v j < M) ∨ (0 < aux_sym_7900 v j ∧ ¬ (3 : ℤ) ∣ aux_sym_7900 v j) ∨
        (0 < aux_sym_7900 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ aux_sym_7900 v (j - 1728)))} with hS
  have hcast : ((6 * p : ℕ) : F) = 6 * p := by push_cast; ring
  have hfin : S.Finite := (aux_lt_lem_400 j).subset (by
    rintro v ⟨-, (h | h | h)⟩
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1))
  have hA : auxDef_13828 (6 * p) j ⊆ S := by
    rintro v ⟨aux_sym_6589, h⟩
    refine ⟨by rw [← hcast]; exact aux_eq_zero_lem_673 aux_sym_6589, ?_⟩
    rcases h with h | h | h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hB : auxDef_4839 (6 * p) M j ⊆ S := by
    rintro v ⟨aux_sym_6589, h₁, h₂⟩
    exact ⟨by rw [← hcast]; exact aux_eq_zero_lem_673 aux_sym_6589, Or.inl ⟨h₁, h₂⟩⟩
  have hdisj : Disjoint (auxDef_13828 (6 * p) j) (auxDef_4839 (6 * p) M j) := by
    rw [Set.disjoint_left]
    rintro v ⟨-, h⟩ ⟨-, h_step_52772, -⟩
    have hsub := aux_eq_lem_8882 h_step_52772
    omega
  have hAB : auxDef_13828 (6 * p) j ∪ auxDef_4839 (6 * p) M j ⊆ S := Set.union_subset hA hB
  have key : (∑ᶠ v ∈ auxDef_13828 (6 * p) j, log (Ideal.absNorm v.asIdeal : ℝ)) +
      ∑ᶠ v ∈ auxDef_4839 (6 * p) M j, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_mem_union hdisj (hfin.subset hA) (hfin.subset hB), ← Set.union_sdiff_cancel hAB,
      finsum_mem_union Set.disjoint_sdiff_right ((hfin.subset hA).union (hfin.subset hB))
        hfin.sdiff]
    exact le_add_of_nonneg_right
      (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ Real.log_natCast_nonneg _)
  unfold auxDef_3661 numberFieldFinrankIdealDef_28
  rw [← add_div]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end AuxNs3019
