module
public import Proofs.CoreArithmetic.AbelianHeightsNs156CoreArithmeticEqPart6

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

private def euclidDef_4 (t : ℚ) : ℚ := (t ^ 2 - 1) / (2 * t)

private def euclidAbsDef_2 (i : Fin 20) : EuclideanSpace ℝ (Fin 2) :=
  if i = 2 then !₂[0, 1] else !₂[(euclidDef_4 ((i : ℕ) + 1) : ℝ), 0]

private theorem euclid_abs_eq_lem (a b : ℚ) :
    dist (!₂[(a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[(b : ℝ), 0] = ((|a - b| : ℚ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, Real.dist_eq, sq_abs]
  push_cast
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

private theorem euclid_eq_lem_6 {t : ℚ} (ht : 0 < t) :
    dist (!₂[(euclidDef_4 t : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] =
      (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by
  have hpos : (0 : ℝ) ≤ (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by exact_mod_cast by positivity
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq hpos]
  congr 1
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, euclidDef_4]
  push_cast
  field_simp
  ring

private theorem tensor_liouville_eq_lem_600 {s t : ℚ} (hs : 0 < s) (ht : 0 < t)
    (h : euclidDef_4 s = euclidDef_4 t) : s = t := by
  rw [euclidDef_4, euclidDef_4, div_eq_div_iff (by positivity) (by positivity)] at h
  have h' : (s - t) * (s * t + 1) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.1 h' with h₀ | h₀
  · exact sub_eq_zero.1 h₀
  · nlinarith [mul_pos hs ht]

private theorem tensor_liouville_eq_lem_426 (i j : Fin 20) :
    ∃ q : ℚ, dist (euclidAbsDef_2 i) (euclidAbsDef_2 j) = q := by
  have hpos : ∀ k : Fin 20, (0 : ℚ) < (k : ℕ) + 1 := fun k ↦ by positivity
  unfold euclidAbsDef_2
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨_, by rw [dist_comm, euclid_eq_lem_6 (hpos j)]⟩
  · exact ⟨_, euclid_eq_lem_6 (hpos i)⟩
  · exact ⟨_, euclid_abs_eq_lem _ _⟩

private theorem inj_eq_lem_100 : Function.Injective euclidAbsDef_2 := by
  intro i j h
  unfold euclidAbsDef_2 at h
  split_ifs at h with hi hj hj
  · rw [hi, hj]
  · simpa using congrArg (· 1) h
  · simpa using congrArg (· 1) h
  · have h₀ : euclidDef_4 ((i : ℕ) + 1) = euclidDef_4 ((j : ℕ) + 1) := by
      exact_mod_cast by simpa using congrArg (· 0) h
    have := tensor_liouville_eq_lem_600 (by positivity) (by positivity) h₀
    exact Fin.ext (by exact_mod_cast add_right_cancel this)

private theorem tensor_liouville_not_lem :
    ¬ Collinear ℝ {euclidAbsDef_2 0, euclidAbsDef_2 1, euclidAbsDef_2 2} := by
  rw [collinear_iff_of_mem (Set.mem_insert _ _)]
  rintro ⟨v, core_arithmetic_eq_lem_15176⟩
  obtain ⟨r, hr⟩ := core_arithmetic_eq_lem_15176 _ (by simp : euclidAbsDef_2 1 ∈ _)
  obtain ⟨s, hs⟩ := core_arithmetic_eq_lem_15176 _ (by simp : euclidAbsDef_2 2 ∈ _)
  have h₀ : r * v 0 = 3 / 4 := by
    have h := congrArg (· 0) hr
    norm_num [euclidAbsDef_2, euclidDef_4] at h
    linarith
  have h₁ : r * v 1 = 0 := by simpa [euclidAbsDef_2] using (congrArg (· 1) hr).symm
  have h₂ : s * v 1 = 1 := by simpa [euclidAbsDef_2] using (congrArg (· 1) hs).symm
  rcases mul_eq_zero.1 h₁ with h | h
  · norm_num [h] at h₀
  · norm_num [h] at h₂

theorem sum_le_lem_990 : IsCoreArithmeticExistsPred80 := by
  choose d hd using tensor_liouville_eq_lem_426
  have hle : ∀ (f : Fin 20 → Fin 20 → ℕ) i j, f i j ≤ ∑ i, ∑ j, f i j := fun f i j ↦
    (Finset.single_le_sum (f := f i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, f i j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))
  refine ⟨∑ i, ∑ j, ((d i j).num.natAbs + (d i j).den), Set.range euclidAbsDef_2, euclidAbsDef_2,
    ?_, ⟨inj_eq_lem_100, fun i ↦ ⟨i, rfl⟩, fun i j ↦ ⟨d i j, ?_, hd i j⟩⟩,
    tensor_liouville_not_lem⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨d i j, hd i j⟩
  · have := hle (fun i j ↦ (d i j).num.natAbs + (d i j).den) i j
    exact ⟨(Nat.le_add_right _ _).trans this, (Nat.le_add_left _ _).trans this⟩

end Corollaries.AbelianHeightsNs156
