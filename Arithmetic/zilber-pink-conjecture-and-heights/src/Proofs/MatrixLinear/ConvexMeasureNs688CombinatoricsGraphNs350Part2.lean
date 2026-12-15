module
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEqPart3
public import Proofs.CoreArithmetic.ConvexMeasureNs688ConeAbsLe1556Part2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] (g : MatrixLinearNs806 p m)

abbrev CombinatoricsGraphNs350 : CoreArithmeticNs3798 p m := .span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0, MatrixLinearNs370.matrix_linear_exists_lem g 1}
theorem matrix_linear_eq_lem_7218 : (CombinatoricsGraphNs350 g).FG := by rw [CombinatoricsGraphNs350, submodule_ne_zero_lem_16]; exact submodule_eq_lem_306 g _
theorem convex_measure_prop_of_zmod_lem_176 : IsCompl (CombinatoricsGraphNs350 g) (log_eventually_lem_8 g 2) := by
  rw [CombinatoricsGraphNs350, submodule_ne_zero_lem_16]; convert matrix_linear_eq_lem_7098 g 2 using 2; ext i; fin_cases i <;> rfl
theorem matrix_prime_zmod_le_lem : logDef_34 (CombinatoricsGraphNs350 g) ⊥ = 2 * m + 2 := by
  rw [CombinatoricsGraphNs350, submodule_ne_zero_lem_16, abs_sum_eq_lem_22 (by simp [Fin.forall_fin_two])]; simp; ring
omit [Fact p.Prime] in
theorem submodule_prime_le_of_zmod_lem (s : ZMod (p ^ (m + 1))) :
    (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0 + s • MatrixLinearNs370.matrix_linear_exists_lem g 1} : CoreArithmeticNs3798 p m) ≤ CombinatoricsGraphNs350 g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 <| add_mem (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
omit [Fact p.Prime] in
theorem submodule_le_lem_16 (s) : submoduleAbsZmodDef g s ≤ CombinatoricsGraphNs350 g := by
  refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩)
  · exact (Submodule.span_singleton_le_iff_mem _ _).1 (submodule_prime_le_of_zmod_lem g s)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
theorem matrix_linear_eq_lem_11856 (s) : (submoduleAbsZmodDef g s).FG := let ⟨g', _, _, e⟩ := matrix_linear_ne_zero_lem_734 g s; e ▸ submodule_eq_lem_306 g' _
theorem matrix_linear_eq_lem_9002 (s) : logDef_34 (submoduleAbsZmodDef g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := matrix_linear_ne_zero_lem_734 g s
  rw [e, abs_sum_eq_lem_22 (by simp [Fin.forall_fin_two])]; simp; ring
theorem submodule_eq_lem_44 (s : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0 + s • MatrixLinearNs370.matrix_linear_exists_lem g 1}) (hyp g 0) := by
  obtain ⟨g', zero, off, -⟩ := matrix_linear_ne_zero_lem_734 g s
  have e : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => off l hl)
  rw [← zero, ← e]; exact matrix_linear_eq_lem_7954 g' 0
omit [Fact p.Prime] in
theorem submodule_ne_zero_lem_18 : log_eventually_lem_8 g 2 ≤ hyp g 0 :=
  Submodule.span_mono <| Set.image_mono fun l (hl : 2 ≤ l) =>
    Set.mem_compl_singleton_iff.2 (by omega)
theorem submodule_eq_lem_346 : Codisjoint (hyp g 0) (CombinatoricsGraphNs350 g) :=
  (Codisjoint.mono_right (submodule_ne_zero_lem_18 g) (convex_measure_prop_of_zmod_lem_176 g).codisjoint).symm
theorem matrix_linear_le_of_prime_lem : hyp g 0 ⊓ CombinatoricsGraphNs350 g = .span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1} := by
  have le : (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1} : CoreArithmeticNs3798 p m) ≤ hyp g 0 :=
    Submodule.span_mono (by rintro _ rfl; exact ⟨1, one_ne_zero, rfl⟩)
  rw [CombinatoricsGraphNs350, Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    (matrix_linear_eq_lem_7954 g 0).inf_eq_bot, sup_bot_eq]

variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {ζ : CoreArithmeticNs3798 p m → M.F} (h : MatrixLinearNs722 m κ ζ)
include h
theorem matrix_linear_eq_lem_8358 (s) : norm_integral_eq_of_measurable_lem (ζ (CombinatoricsGraphNs350 g) ⊞₂ ζ (submoduleAbsZmodDef g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [convex_measure_le_lem_3988, h.matrix_linear_eq_lem_11436 (matrix_linear_eq_lem_7218 g), h.matrix_linear_eq_lem_11436 (matrix_linear_eq_lem_11856 g s), h.prop_fld_856 _ _ (matrix_linear_eq_lem_7218 g)
    (matrix_linear_eq_lem_11856 g s), inf_eq_right.2 (submodule_le_lem_16 g s), matrix_prime_zmod_le_lem, matrix_linear_eq_lem_9002]; ring
theorem matrix_linear_eq_lem_524 : ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1}) = ζ (hyp g 0) ⊞₂ ζ (CombinatoricsGraphNs350 g) := by
  rw [h.matrix_linear_eq_lem_7054 (.inr (submodule_eq_lem_464 g 0)) (.inl (matrix_linear_eq_lem_7218 g)) (submodule_eq_lem_346 g),
    matrix_linear_le_of_prime_lem]
theorem zmod_eq_lem_832 : FilteredRingGrading.ConvexMeasureShiftNs (ζ (CombinatoricsGraphNs350 g)) (ζ (log_eventually_lem_8 g 2)) :=
  h.matrix_linear_eq_lem_3368 (.inl (matrix_linear_eq_lem_7218 g)) (.inr (submodule_eq_lem_392 g 2)) (convex_measure_prop_of_zmod_lem_176 g)
theorem zmod_prop_lem_70 (s : ZMod (p ^ (m + 1))) :
    FilteredRingGrading.ConvexMeasureShiftNs (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0 + s • MatrixLinearNs370.matrix_linear_exists_lem g 1})) (ζ (hyp g 0)) :=
  h.matrix_linear_eq_lem_3368 (.inl (Submodule.fg_span_singleton _)) (.inr (submodule_eq_lem_464 g 0)) (submodule_eq_lem_44 g s)
theorem matrix_linear_eq_lem_1734 {N : CoreArithmeticNs3798 p m} (le : N ≤ CombinatoricsGraphNs350 g) :
    FilteredRingGrading.WittSubspacePointsNs4 (ζ (CombinatoricsGraphNs350 g)) (ζ (log_eventually_lem_8 g 2)) (ζ N) :=
  h.matrix_linear_prop_lem_2440 (matrix_linear_eq_lem_7218 g) (submodule_eq_lem_392 g 2) (convex_measure_prop_of_zmod_lem_176 g) (.inl (matrix_linear_eq_lem_13260 (matrix_linear_eq_lem_7218 g) le))
    (.inl le)
theorem matrix_linear_le_lem_82 : FilteredRingGrading.WittSubspacePointsNs4 (ζ (CombinatoricsGraphNs350 g)) (ζ (log_eventually_lem_8 g 2)) (ζ (hyp g 0)) :=
  h.matrix_linear_prop_lem_216 (matrix_linear_eq_lem_7218 g) (submodule_eq_lem_392 g 2) (convex_measure_prop_of_zmod_lem_176 g) (.inr (submodule_eq_lem_464 g 0))
    (.inr (submodule_ne_zero_lem_18 g))
theorem matrix_linear_le_lem_1598 :
    norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (primeDef_210 (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0})) (ζ (submoduleAbsZmodDef g 1))
      (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [matrix_linear_eq_lem_524 g h, ← matrix_linear_eq_lem_8358 g h 1]
  refine pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (core_arithmetic_le_lem_3062 (zmod_eq_lem_832 g h)
    (matrix_linear_eq_lem_1734 g h (Submodule.span_mono (by simp))) (matrix_linear_eq_lem_1734 g h (submodule_le_lem_16 g 1))
    (matrix_linear_le_lem_82 g h) ?_) 2
  simpa using zmod_prop_lem_70 g h 0
theorem matrix_linear_le_lem_1490 :
    norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (primeDef_210 (ζ (submoduleAbsZmodDef g 0)) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0 + MatrixLinearNs370.matrix_linear_exists_lem g 1}))
      (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [matrix_linear_eq_lem_524 g h, ← matrix_linear_eq_lem_8358 g h 0]
  refine pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (core_arithmetic_le_lem_4342 (zmod_eq_lem_832 g h)
    (matrix_linear_eq_lem_1734 g h (submodule_le_lem_16 g 0)) (matrix_linear_eq_lem_1734 g h ?_) (matrix_linear_le_lem_82 g h) ?_) 2
  · simpa using submodule_prime_le_of_zmod_lem g 1
  · simpa using zmod_prop_lem_70 g h 1
end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
