module
public import Proofs.WittSubspace.Subspace2Poly118
public import Proofs.WittSubspace.Subspace2SumLeInf

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem lin_indep_eq_lem_42 (m : ℕ) (k : Fin (m + 1)) :
    LinearIndependent K fun i => wittSubspaceDef_928 (K := K) m (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, h_le_hyp_10348, h_le_hyp_6126⟩ : ∃ G : Fin (m + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • wittSubspaceDef_928 (K := K) m r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, h_le_hyp_10348, zero_smul, zero_add]
    simpa only [h_le_hyp_6126] using hg
  have h_step_hyp_46074 : ∀ j : Fin m, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, wittSubspaceDef_928, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ h_le_hyp_10348
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := h_step_hyp_46074 s
      rw [h_le_hyp_10348, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := h_step_hyp_46074 j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← h_le_hyp_6126 i]
  exact hG _

theorem sum_eq_lem_1068 {m : ℕ} (y : Fin m → K) : wittSubspaceDef_928 m 0 ⬝ᵥ y = ∑ l, y l := by
  simp [dotProduct, wittSubspaceDef_928]

theorem witt_subspace_eq_lem_2482 {m : ℕ} (y : Fin m → K) (j : Fin m) :
    wittSubspaceDef_928 m j.succ ⬝ᵥ y = y j := by
  simp [dotProduct, wittSubspaceDef_928, Fin.succ_ne_zero, Fin.succ_inj]

theorem witt_subspace_prop_of_sum_lem_20 {m : ℕ} (F : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    ∑ i : Fin m, F (p.succAbove i) = ∑ j : Fin m, F j.succ + (F 0 - F p) := by
  have h1 := Fin.sum_univ_succAbove F p
  have h2 := Fin.sum_univ_succ F
  linarith

theorem log_eq_of_inf_place_fin_place_lem {m : ℕ} (y : Fin m → K) (hy : ∀ l, y l ≠ 0)
    (T : Finset (FinitePlace K)) (hT : ∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T)
    (hm : 0 < m) :
    (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j))) +
      ∑ v ∈ T, ∑ j : Fin m, Real.log (finiteNorm v y / v (y j)) = m * Real.log (relativeLogHeight y) := by
  classical
  let U : Finset (FinitePlace K) := T ∪ Finset.univ.biUnion fun l =>
    (show (Function.mulSupport fun v : FinitePlace K => v (y l)).Finite from
      FinitePlace.hasFiniteMulSupport (hy l)).toFinset
  have hTU : T ⊆ U := Finset.subset_union_left
  have hU : ∀ l, ∀ v, v ∉ U → v (y l) = 1 := by
    intro l v core_arithmetic_eq_lem_15176
    by_contra h
    exact core_arithmetic_eq_lem_15176 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by simpa using h⟩))
  have hy0 : y ≠ 0 := fun h => hy ⟨0, hm⟩ (congrFun h _)
  have hI : ∀ w : InfinitePlace K, 0 < infiniteNorm w y := fun w =>
    (InfinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) ⟨0, hm⟩)
  have hF : ∀ v : FinitePlace K, 0 < finiteNorm v y := fun v =>
    (FinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) ⟨0, hm⟩)
  have matrix_linear_le_lem_796 : ∀ v, v ∉ U → finiteNorm v y = 1 := fun v core_arithmetic_eq_lem_15176 =>
    witt_subspace_eq_of_fin_place_lem_6 hy0 v fun i _ => hU i v core_arithmetic_eq_lem_15176
  have hoff : ∀ v, v ∉ T → ∀ j, finiteNorm v y = v (y j) := by
    intro v core_arithmetic_eq_lem_15176 j
    have heq : ∀ l, v (y l) = v (y j) := fun l => by
      by_contra h
      exact core_arithmetic_eq_lem_15176 (hT v ⟨l, j, h⟩)
    haveI : Nonempty (Fin m) := ⟨j⟩
    unfold finiteNorm
    simp only [heq]
    exact ciSup_const
  have hsplit : ∀ f : FinitePlace K → ℝ, ∑ v ∈ U, f v = ∑ v ∈ U \ T, f v + ∑ v ∈ T, f v :=
    fun f => (Finset.sum_sdiff hTU).symm
  have hR := inf_place_log_mem_of_fin_place_lem_2 y U hI hF matrix_linear_le_lem_796
  have hj : ∀ j, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j))) +
      ∑ v ∈ T, Real.log (finiteNorm v y / v (y j)) = Real.log (relativeLogHeight y) := by
    intro j
    have hP := inf_place_log_eq_zero_of_fin_place_lem_2 (hy j) U (fun v core_arithmetic_eq_lem_15176 => hU j v core_arithmetic_eq_lem_15176)
    have h_log_sum_mem_hyp_22 : ∑ v ∈ U \ T, Real.log (finiteNorm v y) = ∑ v ∈ U \ T, Real.log (v (y j)) :=
      Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [hoff v (Finset.mem_sdiff.mp core_arithmetic_eq_lem_15176).2 j]
    have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j)) =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y) -
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        rw [Real.log_div (hI w).ne' (InfinitePlace.pos_iff.mpr (hy j)).ne', mul_sub]
    have e2 : ∑ v ∈ T, Real.log (finiteNorm v y / v (y j)) =
        ∑ v ∈ T, Real.log (finiteNorm v y) - ∑ v ∈ T, Real.log (v (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ =>
        Real.log_div (hF v).ne' (FinitePlace.pos_iff.mpr (hy j)).ne'
    rw [hsplit] at hP
    rw [hR, hsplit, h_log_sum_mem_hyp_22, e1, e2]
    linarith
  have c1 : (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j))) =
      ∑ j : Fin m, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j)) :=
    Finset.sum_comm
  have c2 : (∑ v ∈ T, ∑ j : Fin m, Real.log (finiteNorm v y / v (y j))) =
      ∑ j : Fin m, ∑ v ∈ T, Real.log (finiteNorm v y / v (y j)) :=
    Finset.sum_comm
  rw [c1, c2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hj j]
  simp

theorem witt_subspace_lt_lem_78 : InfPlaceFinPlaceSumStruct := by
  intro K _ _ m hm y hy hu T hT w
  classical
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, w (y l) = infiniteNorm w y := exists_eq_ciSup_of_finite
  refine ⟨fun w' => (if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove,
    fun _ => (0 : Fin (m + 1)).succAbove,
    ⟨fun w' => lin_indep_eq_lem_42 m _,
      fun _ _ => lin_indep_eq_lem_42 m 0⟩, ?_⟩
  have hinf : ∀ w' : InfinitePlace K, ∑ i : Fin m, (w'.mult : ℝ) * Real.log (infiniteNorm w' y /
      w' (wittSubspaceDef_928 m ((if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w'.mult : ℝ) * Real.log (infiniteNorm w' y / w' (y j)) +
        if w' = w then (w.mult : ℝ) * Real.log (infiniteNorm w y / w (∑ l, y l)) else 0 := by
    intro w'
    have h := witt_subspace_prop_of_sum_lem_20
      (fun r => (w'.mult : ℝ) * Real.log (infiniteNorm w' y / w' (wittSubspaceDef_928 m r ⬝ᵥ y)))
      (if w' = w then l₀.succ else 0)
    rw [h]
    simp only [witt_subspace_eq_lem_2482, sum_eq_lem_1068]
    by_cases hw : w' = w
    · rw [if_pos hw, if_pos hw, hw, witt_subspace_eq_lem_2482, ← hl₀,
        div_self ((InfinitePlace.pos_iff (w := w)).mpr (hy l₀)).ne', Real.log_one, mul_zero, sub_zero]
    · rw [if_neg hw, if_neg hw, sum_eq_lem_1068, sub_self]
  have hfin : ∀ v : FinitePlace K, ∑ i : Fin m,
      Real.log (finiteNorm v y / v (wittSubspaceDef_928 m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (finiteNorm v y / v (y j)) := by
    intro v
    simp only [Fin.succAbove_zero_apply, witt_subspace_eq_lem_2482]
  have key := log_eq_of_inf_place_fin_place_lem y hy T hT hm0
  unfold infPlaceFinPlaceDef affineHeight
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ w), add_right_comm, key]
  apply le_of_eq
  ring

end Arithmetic2.Roth.Subspace2
