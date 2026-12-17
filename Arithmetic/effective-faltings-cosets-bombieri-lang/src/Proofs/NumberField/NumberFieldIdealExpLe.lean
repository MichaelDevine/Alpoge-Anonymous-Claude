module
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

namespace AuxNs3019

open NumberField IsDedekindDomain aux_sym_4157

variable {F : Type} [Field F] [NumberField F]

private theorem le_of_finset_lem_124 {x : F} (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v, (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) → v ∈ U) :
    finrankIdealLogDef_6 x ≤ aux_decl_841 U := by
  have hs : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    U.finite_toSet.subset fun v aux_sym_6589 => hU v aux_sym_6589
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨
      v.valuation F (x - 1) ≠ 1), Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ hs.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    finsum_mem_eq_finite_toFinset_sum _ hs
  unfold finrankIdealLogDef_6 aux_decl_841
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v aux_sym_6589 => hU v (hs.mem_toFinset.1 aux_sym_6589))
    fun _ _ _ => Real.log_natCast_nonneg _

theorem le_of_finset_lem_89 {x : F} (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ T, v.valuation F x = 1 ∧ v.valuation F (x - 1) = 1) : finrankIdealLogDef_6 x ≤ aux_decl_841 T := by
  refine le_of_finset_lem_124 T fun v aux_sym_6589 => ?_
  by_contra h_step_37996
  obtain ⟨h1, h2⟩ := h v h_step_37996
  exact aux_sym_6589.elim (· h1) (· h2)

theorem le_of_exp_finset_lem_4 {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (aux_sym_6647 : ∀ v ∉ T, v.valuation F x < 1 → v.valuation F x ≤ WithZero.exp (-(p : ℤ)))
    (h_step_52772 : ∀ v ∉ T, 1 < v.valuation F x → WithZero.exp (r : ℤ) ≤ v.valuation F x)
    (aux_sym_3753 : ∀ v ∉ T, v.valuation F (x - 1) < 1 → v.valuation F (x - 1) ≤ WithZero.exp (-(q : ℤ))) :
    finrankIdealLogDef_6 x ≤ aux_decl_841 T + ht x / p + ht x / r + ht (x - 1) / q := by
  classical
  have h_step_7377 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  set Z := (finsetDef_122 x).filter fun v => v ∉ T ∧ v.valuation F x < 1
  set P := (finsetDef_122 x).filter fun v => v ∉ T ∧ 1 < v.valuation F x
  set O := (finsetDef_122 (x - 1)).filter fun v => v ∉ T ∧ v.valuation F (x - 1) < 1
  have hsub : finrankIdealLogDef_6 x ≤ aux_decl_841 (T ∪ Z ∪ P ∪ O) := by
    refine le_of_finset_lem_124 _ fun v aux_sym_6589 => ?_
    by_cases h_step_37996 : v ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h_step_37996))
    rcases ne_or_eq (v.valuation F x) 1 with h | h
    · rcases h.lt_or_gt with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(aux_iff_lem_416 hx0).2 h.ne, h_step_37996, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(aux_iff_lem_416 hx0).2 h.ne', h_step_37996, h⟩))
    · have aux_sym_8036 : v.valuation F (x - 1) ≠ 1 := aux_sym_6589.resolve_left (not_not.2 h)
      have hle : v.valuation F (x - 1) ≤ 1 :=
        (v.valuation F).map_sub_le h.le (map_one (v.valuation F)).le
      exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨(aux_iff_lem_416 h_step_7377).2 aux_sym_8036, h_step_37996, lt_of_le_of_ne hle aux_sym_8036⟩)
  have aux_sym_5944 : (p : ℝ) * aux_decl_841 Z ≤ ht x := le_of_exp_finset_lem hx0 Z p fun v aux_sym_6589 => by
    obtain ⟨-, h_step_37996, hlt⟩ := Finset.mem_filter.1 aux_sym_6589
    exact aux_sym_6647 v h_step_37996 hlt
  have hP : (r : ℝ) * aux_decl_841 P ≤ ht x := by
    rw [← aux_lem_7544]
    refine le_of_exp_finset_lem (inv_ne_zero hx0) P r fun v aux_sym_6589 => ?_
    obtain ⟨-, h_step_37996, hlt⟩ := Finset.mem_filter.1 aux_sym_6589
    rw [map_inv₀, WithZero.exp_neg]
    exact inv_anti₀ WithZero.exp_pos (h_step_52772 v h_step_37996 hlt)
  have hO : (q : ℝ) * aux_decl_841 O ≤ ht (x - 1) := le_of_exp_finset_lem h_step_7377 O q fun v aux_sym_6589 => by
    obtain ⟨-, h_step_37996, hlt⟩ := Finset.mem_filter.1 aux_sym_6589
    exact aux_sym_3753 v h_step_37996 hlt
  have hZ' : aux_decl_841 Z ≤ ht x / p := (le_div_iff₀' (by exact_mod_cast hp)).2 aux_sym_5944
  have hP' : aux_decl_841 P ≤ ht x / r := (le_div_iff₀' (by exact_mod_cast hr)).2 hP
  have h_step_27837 : aux_decl_841 O ≤ ht (x - 1) / q := (le_div_iff₀' (by exact_mod_cast hq)).2 hO
  have h1 := le_of_finset_lem_10 (T ∪ Z ∪ P) O
  have h2 := le_of_finset_lem_10 (T ∪ Z) P
  have h3 := le_of_finset_lem_10 T Z
  linarith

end AuxNs3019
