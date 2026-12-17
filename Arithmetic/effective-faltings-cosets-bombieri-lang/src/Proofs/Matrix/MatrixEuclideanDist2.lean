module
public import Proofs.NumberField.NumberFieldFinrankLog35

@[expose] public section

namespace AuxNs3019.AuxNs1893

private def auxDef_5442 (t : ℚ) : ℚ := (t ^ 2 - 1) / (2 * t)

private def euclideanDef_9 (i : Fin 20) : EuclideanSpace ℝ (Fin 2) :=
  if i = 2 then !₂[0, 1] else !₂[(auxDef_5442 ((i : ℕ) + 1) : ℝ), 0]

private theorem euclidean_dist_eq_lem (a b : ℚ) :
    dist (!₂[(a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[(b : ℝ), 0] = ((|a - b| : ℚ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, Real.dist_eq, sq_abs]
  push_cast
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

private theorem euclidean_dist_lem_2 {t : ℚ} (ht : 0 < t) :
    dist (!₂[(auxDef_5442 t : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] =
      (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by
  have hpos : (0 : ℝ) ≤ (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by exact_mod_cast by positivity
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq hpos]
  congr 1
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, auxDef_5442]
  push_cast
  field_simp
  ring

private theorem aux_eq_lem_10217 {s t : ℚ} (hs : 0 < s) (ht : 0 < t)
    (h : auxDef_5442 s = auxDef_5442 t) : s = t := by
  rw [auxDef_5442, auxDef_5442, div_eq_div_iff (by positivity) (by positivity)] at h
  have h' : (s - t) * (s * t + 1) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.1 h' with h₀ | h₀
  · exact sub_eq_zero.1 h₀
  · nlinarith [mul_pos hs ht]

private theorem dist_eq_lem_65 (i j : Fin 20) :
    ∃ q : ℚ, dist (euclideanDef_9 i) (euclideanDef_9 j) = q := by
  have hpos : ∀ k : Fin 20, (0 : ℚ) < (k : ℕ) + 1 := fun k ↦ by positivity
  unfold euclideanDef_9
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨_, by rw [dist_comm, euclidean_dist_lem_2 (hpos j)]⟩
  · exact ⟨_, euclidean_dist_lem_2 (hpos i)⟩
  · exact ⟨_, euclidean_dist_eq_lem _ _⟩

private theorem aux_injective_lem_76 : Function.Injective euclideanDef_9 := by
  intro i j h
  unfold euclideanDef_9 at h
  split_ifs at h with hi hj hj
  · rw [hi, hj]
  · simpa using congrArg (· 1) h
  · simpa using congrArg (· 1) h
  · have h₀ : auxDef_5442 ((i : ℕ) + 1) = auxDef_5442 ((j : ℕ) + 1) := by
      exact_mod_cast by simpa using congrArg (· 0) h
    have := aux_eq_lem_10217 (by positivity) (by positivity) h₀
    exact Fin.ext (by exact_mod_cast add_right_cancel this)

private theorem aux_lem_1222 :
    ¬ Collinear ℝ {euclideanDef_9 0, euclideanDef_9 1, euclideanDef_9 2} := by
  rw [collinear_iff_of_mem (Set.mem_insert _ _)]
  rintro ⟨v, aux_sym_6589⟩
  obtain ⟨r, hr⟩ := aux_sym_6589 _ (by simp : euclideanDef_9 1 ∈ _)
  obtain ⟨s, hs⟩ := aux_sym_6589 _ (by simp : euclideanDef_9 2 ∈ _)
  have h₀ : r * v 0 = 3 / 4 := by
    have h := congrArg (· 0) hr
    norm_num [euclideanDef_9, auxDef_5442] at h
    linarith
  have h₁ : r * v 1 = 0 := by simpa [euclideanDef_9] using (congrArg (· 1) hr).symm
  have h₂ : s * v 1 = 1 := by simpa [euclideanDef_9] using (congrArg (· 1) hs).symm
  rcases mul_eq_zero.1 h₁ with h | h
  · norm_num [h] at h₀
  · norm_num [h] at h₂

theorem aux_lem_21779 : auxDef_1631 := by
  choose d hd using dist_eq_lem_65
  have hle : ∀ (f : Fin 20 → Fin 20 → ℕ) i j, f i j ≤ ∑ i, ∑ j, f i j := fun f i j ↦
    (Finset.single_le_sum (f := f i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, f i j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))
  refine ⟨∑ i, ∑ j, ((d i j).num.natAbs + (d i j).den), Set.range euclideanDef_9, euclideanDef_9,
    ?_, ⟨aux_injective_lem_76, fun i ↦ ⟨i, rfl⟩, fun i j ↦ ⟨d i j, ?_, hd i j⟩⟩,
    aux_lem_1222⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨d i j, hd i j⟩
  · have := hle (fun i j ↦ (d i j).num.natAbs + (d i j).den) i j
    exact ⟨(Nat.le_add_right _ _).trans this, (Nat.le_add_left _ _).trans this⟩

end AuxNs3019.AuxNs1893
