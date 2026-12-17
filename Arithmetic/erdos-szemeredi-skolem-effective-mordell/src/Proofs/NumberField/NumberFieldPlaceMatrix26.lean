module
public import Proofs.NumberField.NumberFieldPlacePoly28
public import Proofs.NumberField.NumberFieldPlaceMatrixLe35

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem lin_indep_lem_34 (m : ℕ) (k : Fin (m + 1)) :
    LinearIndependent K fun i => auxDef_12414 (K := K) m (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, h_step_36882, h_step_22058⟩ : ∃ G : Fin (m + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • auxDef_12414 (K := K) m r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, h_step_36882, zero_smul, zero_add]
    simpa only [h_step_22058] using hg
  have h_step_40667 : ∀ j : Fin m, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, auxDef_12414, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ h_step_36882
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := h_step_40667 s
      rw [h_step_36882, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := h_step_40667 j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← h_step_22058 i]
  exact hG _

theorem sum_eq_lem_368 {m : ℕ} (y : Fin m → K) : auxDef_12414 m 0 ⬝ᵥ y = ∑ l, y l := by
  simp [dotProduct, auxDef_12414]

theorem aux_eq_lem_11499 {m : ℕ} (y : Fin m → K) (j : Fin m) :
    auxDef_12414 m j.succ ⬝ᵥ y = y j := by
  simp [dotProduct, auxDef_12414, Fin.succ_ne_zero, Fin.succ_inj]

theorem sum_eq_lem_555 {m : ℕ} (F : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    ∑ i : Fin m, F (p.succAbove i) = ∑ j : Fin m, F j.succ + (F 0 - F p) := by
  have h1 := Fin.sum_univ_succAbove F p
  have h2 := Fin.sum_univ_succ F
  linarith

theorem place_log_eq_of_finset_lem_2 {m : ℕ} (y : Fin m → K) (hy : ∀ l, y l ≠ 0)
    (T : Finset (FinitePlace K)) (hT : ∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T)
    (hm : 0 < m) :
    (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (placeISupDef_2 w y / w (y j))) +
      ∑ v ∈ T, ∑ j : Fin m, Real.log (placeISupDef v y / v (y j)) = m * Real.log (auxDef_2074 y) := by
  classical
  let U : Finset (FinitePlace K) := T ∪ Finset.univ.biUnion fun l =>
    (show (Function.mulSupport fun v : FinitePlace K => v (y l)).Finite from
      FinitePlace.hasFiniteMulSupport (hy l)).toFinset
  have hTU : T ⊆ U := Finset.subset_union_left
  have hU : ∀ l, ∀ v, v ∉ U → v (y l) = 1 := by
    intro l v aux_sym_6589
    by_contra h
    exact aux_sym_6589 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by simpa using h⟩))
  have hy0 : y ≠ 0 := fun h => hy ⟨0, hm⟩ (congrFun h _)
  have hI : ∀ w : InfinitePlace K, 0 < placeISupDef_2 w y := fun w =>
    (InfinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) ⟨0, hm⟩)
  have hF : ∀ v : FinitePlace K, 0 < placeISupDef v y := fun v =>
    (FinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) ⟨0, hm⟩)
  have aux_sym_3753 : ∀ v, v ∉ U → placeISupDef v y = 1 := fun v aux_sym_6589 =>
    eq_of_place_lem_24 hy0 v fun i _ => hU i v aux_sym_6589
  have hoff : ∀ v, v ∉ T → ∀ j, placeISupDef v y = v (y j) := by
    intro v aux_sym_6589 j
    have heq : ∀ l, v (y l) = v (y j) := fun l => by
      by_contra h
      exact aux_sym_6589 (hT v ⟨l, j, h⟩)
    haveI : Nonempty (Fin m) := ⟨j⟩
    unfold placeISupDef
    simp only [heq]
    exact ciSup_const
  have hsplit : ∀ f : FinitePlace K → ℝ, ∑ v ∈ U, f v = ∑ v ∈ U \ T, f v + ∑ v ∈ T, f v :=
    fun f => (Finset.sum_sdiff hTU).symm
  have hR := place_log_eq_of_finset_lem y U hI hF aux_sym_3753
  have hj : ∀ j, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w y / w (y j))) +
      ∑ v ∈ T, Real.log (placeISupDef v y / v (y j)) = Real.log (auxDef_2074 y) := by
    intro j
    have hP := place_log_eq_zero_of_finset_lem_2 (hy j) U (fun v aux_sym_6589 => hU j v aux_sym_6589)
    have h_step_51911 : ∑ v ∈ U \ T, Real.log (placeISupDef v y) = ∑ v ∈ U \ T, Real.log (v (y j)) :=
      Finset.sum_congr rfl fun v aux_sym_6589 => by rw [hoff v (Finset.mem_sdiff.mp aux_sym_6589).2 j]
    have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w y / w (y j)) =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w y) -
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        rw [Real.log_div (hI w).ne' (InfinitePlace.pos_iff.mpr (hy j)).ne', mul_sub]
    have e2 : ∑ v ∈ T, Real.log (placeISupDef v y / v (y j)) =
        ∑ v ∈ T, Real.log (placeISupDef v y) - ∑ v ∈ T, Real.log (v (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ =>
        Real.log_div (hF v).ne' (FinitePlace.pos_iff.mpr (hy j)).ne'
    rw [hsplit] at hP
    rw [hR, hsplit, h_step_51911, e1, e2]
    linarith
  have c1 : (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (placeISupDef_2 w y / w (y j))) =
      ∑ j : Fin m, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w y / w (y j)) :=
    Finset.sum_comm
  have c2 : (∑ v ∈ T, ∑ j : Fin m, Real.log (placeISupDef v y / v (y j))) =
      ∑ j : Fin m, ∑ v ∈ T, Real.log (placeISupDef v y / v (y j)) :=
    Finset.sum_comm
  rw [c1, c2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hj j]
  simp

theorem aux_lem_13261 : numberFieldPlaceFinrankDef_66 := by
  intro K _ _ m hm y hy hu T hT w
  classical
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, w (y l) = placeISupDef_2 w y := exists_eq_ciSup_of_finite
  refine ⟨fun w' => (if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove,
    fun _ => (0 : Fin (m + 1)).succAbove,
    ⟨fun w' => lin_indep_lem_34 m _,
      fun _ _ => lin_indep_lem_34 m 0⟩, ?_⟩
  have hinf : ∀ w' : InfinitePlace K, ∑ i : Fin m, (w'.mult : ℝ) * Real.log (placeISupDef_2 w' y /
      w' (auxDef_12414 m ((if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w'.mult : ℝ) * Real.log (placeISupDef_2 w' y / w' (y j)) +
        if w' = w then (w.mult : ℝ) * Real.log (placeISupDef_2 w y / w (∑ l, y l)) else 0 := by
    intro w'
    have h := sum_eq_lem_555
      (fun r => (w'.mult : ℝ) * Real.log (placeISupDef_2 w' y / w' (auxDef_12414 m r ⬝ᵥ y)))
      (if w' = w then l₀.succ else 0)
    rw [h]
    simp only [aux_eq_lem_11499, sum_eq_lem_368]
    by_cases hw : w' = w
    · rw [if_pos hw, if_pos hw, hw, aux_eq_lem_11499, ← hl₀,
        div_self ((InfinitePlace.pos_iff (w := w)).mpr (hy l₀)).ne', Real.log_one, mul_zero, sub_zero]
    · rw [if_neg hw, if_neg hw, sum_eq_lem_368, sub_self]
  have hfin : ∀ v : FinitePlace K, ∑ i : Fin m,
      Real.log (placeISupDef v y / v (auxDef_12414 m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (placeISupDef v y / v (y j)) := by
    intro v
    simp only [Fin.succAbove_zero_apply, aux_eq_lem_11499]
  have key := place_log_eq_of_finset_lem_2 y hy T hT hm0
  unfold placeFinrankLogDef_2 aux_decl_372
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ w), add_right_comm, key]
  apply le_of_eq
  ring

end aux_sym_5167.AuxNs191.AuxNs380
