module
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain AbcStatement

variable {F : Type} [Field F] [NumberField F]

private theorem abelian_heights_le_of_prime_spectrum_val_lem_18 {x : F} (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v, (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) → v ∈ U) :
    logarithmicRadical x ≤ primeSpectrumIdealNormIdealDef_10 U := by
  have hs : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    U.finite_toSet.subset fun v core_arithmetic_eq_lem_15176 => hU v core_arithmetic_eq_lem_15176
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨
      v.valuation F (x - 1) ≠ 1), Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ hs.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    finsum_mem_eq_finite_toFinset_sum _ hs
  unfold logarithmicRadical primeSpectrumIdealNormIdealDef_10
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v core_arithmetic_eq_lem_15176 => hU v (hs.mem_toFinset.1 core_arithmetic_eq_lem_15176))
    fun _ _ _ => Real.log_natCast_nonneg _

theorem abelian_heights_le_of_prime_spectrum_val_lem_10 {x : F} (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ T, v.valuation F x = 1 ∧ v.valuation F (x - 1) = 1) : logarithmicRadical x ≤ primeSpectrumIdealNormIdealDef_10 T := by
  refine abelian_heights_le_of_prime_spectrum_val_lem_18 T fun v core_arithmetic_eq_lem_15176 => ?_
  by_contra h_step_hyp_43026
  obtain ⟨h1, h2⟩ := h v h_step_hyp_43026
  exact core_arithmetic_eq_lem_15176.elim (· h1) (· h2)

theorem abelian_heights_le_of_prime_spectrum_val_lem_26 {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (witt_subspace_eq_zero_lem_174 : ∀ v ∉ T, v.valuation F x < 1 → v.valuation F x ≤ WithZero.exp (-(p : ℤ)))
    (h_step_hyp_59630 : ∀ v ∉ T, 1 < v.valuation F x → WithZero.exp (r : ℤ) ≤ v.valuation F x)
    (matrix_linear_le_lem_796 : ∀ v ∉ T, v.valuation F (x - 1) < 1 → v.valuation F (x - 1) ≤ WithZero.exp (-(q : ℤ))) :
    logarithmicRadical x ≤ primeSpectrumIdealNormIdealDef_10 T + ht x / p + ht x / r + ht (x - 1) / q := by
  classical
  have h_step_hyp_8388 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  set Z := (primeSpectrumFinPlaceValDef x).filter fun v => v ∉ T ∧ v.valuation F x < 1
  set P := (primeSpectrumFinPlaceValDef x).filter fun v => v ∉ T ∧ 1 < v.valuation F x
  set O := (primeSpectrumFinPlaceValDef (x - 1)).filter fun v => v ∉ T ∧ v.valuation F (x - 1) < 1
  have hsub : logarithmicRadical x ≤ primeSpectrumIdealNormIdealDef_10 (T ∪ Z ∪ P ∪ O) := by
    refine abelian_heights_le_of_prime_spectrum_val_lem_18 _ fun v core_arithmetic_eq_lem_15176 => ?_
    by_cases h_step_hyp_43026 : v ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h_step_hyp_43026))
    rcases ne_or_eq (v.valuation F x) 1 with h | h
    · rcases h.lt_or_gt with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(val_iff_of_prime_spectrum_lem_14 hx0).2 h.ne, h_step_hyp_43026, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(val_iff_of_prime_spectrum_lem_14 hx0).2 h.ne', h_step_hyp_43026, h⟩))
    · have coeff_ne_zero_of_val_lem : v.valuation F (x - 1) ≠ 1 := core_arithmetic_eq_lem_15176.resolve_left (not_not.2 h)
      have hle : v.valuation F (x - 1) ≤ 1 :=
        (v.valuation F).map_sub_le h.le (map_one (v.valuation F)).le
      exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨(val_iff_of_prime_spectrum_lem_14 h_step_hyp_8388).2 coeff_ne_zero_of_val_lem, h_step_hyp_43026, lt_of_le_of_ne hle coeff_ne_zero_of_val_lem⟩)
  have IsConvexMeasureExistsPred82 : (p : ℝ) * primeSpectrumIdealNormIdealDef_10 Z ≤ ht x := witt_subspace_le_of_prime_spectrum_val_lem hx0 Z p fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨-, h_step_hyp_43026, hlt⟩ := Finset.mem_filter.1 core_arithmetic_eq_lem_15176
    exact witt_subspace_eq_zero_lem_174 v h_step_hyp_43026 hlt
  have hP : (r : ℝ) * primeSpectrumIdealNormIdealDef_10 P ≤ ht x := by
    rw [← log_height_eq_lem_14]
    refine witt_subspace_le_of_prime_spectrum_val_lem (inv_ne_zero hx0) P r fun v core_arithmetic_eq_lem_15176 => ?_
    obtain ⟨-, h_step_hyp_43026, hlt⟩ := Finset.mem_filter.1 core_arithmetic_eq_lem_15176
    rw [map_inv₀, WithZero.exp_neg]
    exact inv_anti₀ WithZero.exp_pos (h_step_hyp_59630 v h_step_hyp_43026 hlt)
  have hO : (q : ℝ) * primeSpectrumIdealNormIdealDef_10 O ≤ ht (x - 1) := witt_subspace_le_of_prime_spectrum_val_lem h_step_hyp_8388 O q fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨-, h_step_hyp_43026, hlt⟩ := Finset.mem_filter.1 core_arithmetic_eq_lem_15176
    exact matrix_linear_le_lem_796 v h_step_hyp_43026 hlt
  have hZ' : primeSpectrumIdealNormIdealDef_10 Z ≤ ht x / p := (le_div_iff₀' (by exact_mod_cast hp)).2 IsConvexMeasureExistsPred82
  have hP' : primeSpectrumIdealNormIdealDef_10 P ≤ ht x / r := (le_div_iff₀' (by exact_mod_cast hr)).2 hP
  have h_eq_hyp_4800 : primeSpectrumIdealNormIdealDef_10 O ≤ ht (x - 1) / q := (le_div_iff₀' (by exact_mod_cast hq)).2 hO
  have h1 := witt_subspace_le_of_prime_spectrum_lem (T ∪ Z ∪ P) O
  have h2 := witt_subspace_le_of_prime_spectrum_lem (T ∪ Z) P
  have h3 := witt_subspace_le_of_prime_spectrum_lem T Z
  linarith

end Corollaries
