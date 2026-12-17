module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

private theorem finset_exists_of_sum_lem {R ι : Type} [AddCommGroup R] [Fintype ι]
    [DecidableEq ι] (y : ι → R) (hsum : ∑ i, y i = 0) (aux_sym_8036 : ∃ i, y i ≠ 0) :
    ∃ I : Finset ι, finsetCardSumDef_4 y I := by
  classical
  set S : Finset ι := Finset.univ.filter (fun i => y i ≠ 0) with hS
  have h_step_53826 : ∑ i ∈ S, y i = 0 := by
    rw [hS, Finset.sum_filter_ne_zero]
    exact hsum
  have h_step_50788 : S.Nonempty := by
    obtain ⟨i, hi⟩ := aux_sym_8036
    exact ⟨i, by simp [hS, hi]⟩
  set C : Finset (Finset ι) :=
    S.powerset.filter (fun J => J.Nonempty ∧ ∑ i ∈ J, y i = 0) with hC
  have h_step_9271 : C.Nonempty := ⟨S, by simp [hC, h_step_50788, h_step_53826]⟩
  obtain ⟨I, h_step_7875, h_step_19526⟩ := C.exists_min_image Finset.card h_step_9271
  simp only [hC, Finset.mem_filter, Finset.mem_powerset] at h_step_7875
  obtain ⟨hIS, h_step_11975, h_step_49266⟩ := h_step_7875
  have hnz : ∀ i ∈ I, y i ≠ 0 := fun i hi => by
    have := hIS hi
    simpa [hS] using this
  refine ⟨I, ?_, hnz, h_step_49266, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by
      have := h_step_11975.card_pos
      omega)
    exact hnz i (Finset.mem_singleton_self i) (by simpa using h_step_49266)
  · intro J hJI h_step_9750 h_step_55730
    have hJC : J ∈ C := by
      simp only [hC, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hJI.subset.trans hIS, h_step_9750, h_step_55730⟩
    have h1 := h_step_19526 J hJC
    have h2 := Finset.card_lt_card hJI
    omega

private theorem of_finset_lem_256 {R ι : Type} [AddCommGroup R] {y z : ι → R}
    {I : Finset ι} (h : ∀ i ∈ I, y i = z i) (hy : finsetCardSumDef_4 y I) :
    finsetCardSumDef_4 z I := by
  obtain ⟨hcard, hnz, hsum, aux_sym_2099⟩ := hy
  refine ⟨hcard, fun i hi => ?_, ?_, fun J aux_sym_5952 h_step_9750 => ?_⟩
  · rw [← h i hi]
    exact hnz i hi
  · rw [← Finset.sum_congr rfl h]
    exact hsum
  · rw [← Finset.sum_congr rfl fun i hi => h i (aux_sym_5952.subset hi)]
    exact aux_sym_2099 J aux_sym_5952 h_step_9750

private theorem finset_card_ne_zero_lem {R ι : Type} [AddCommGroup R] [DecidableEq R] [Fintype ι]
    [DecidableEq ι] (n : ℕ) :
    ∀ y : ι → R, (Finset.univ.filter (fun i => y i ≠ 0)).card = n → ∑ i, y i = 0 →
      ∃ P : Finset (Finset ι), (∀ I ∈ P, finsetCardSumDef_4 y I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hcard hsum
  by_cases aux_sym_8036 : ∃ i, y i ≠ 0
  swap
  · push Not at aux_sym_8036
    exact ⟨∅, by simp, by simp, fun i hi => absurd (aux_sym_8036 i) hi⟩
  obtain ⟨I, hI⟩ := finset_exists_of_sum_lem y hsum aux_sym_8036
  have h_step_17777 := hI.1
  have h_step_39190 := hI.2.1
  have h_step_49266 := hI.2.2.1
  set y' : ι → R := fun i => if i ∈ I then 0 else y i with hy'
  have hsplit : ∀ i, y i = y' i + if i ∈ I then y i else 0 := by
    intro i
    by_cases hi : i ∈ I <;> simp [hy', hi]
  have hsum' : ∑ i, y' i = 0 := by
    have h1 : ∑ i, y i = ∑ i, y' i + ∑ i ∈ I, y i := by
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter]
    rw [h1, h_step_49266, add_zero] at hsum
    exact hsum
  have hlt : (Finset.univ.filter (fun i => y' i ≠ 0)).card < n := by
    rw [← hcard]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨j, hj⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨j, by simp [h_step_39190 j hj], by simp [hy', hj]⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases h : i ∈ I
      · simp [hy', h] at hi
      · simpa [hy', h] using hi
  obtain ⟨P', h_step_24056, h_step_16545, h_step_28254⟩ := ih _ hlt y' rfl hsum'
  have hout : ∀ J ∈ P', ∀ j ∈ J, j ∉ I := by
    intro J aux_sym_5952 j hj h_step_10507
    exact (h_step_24056 J aux_sym_5952).2.1 j hj (by simp [hy', h_step_10507])
  have h_step_43093 : ∀ J ∈ P', ∀ j ∈ J, y' j = y j := by
    intro J aux_sym_5952 j hj
    simp [hy', hout J aux_sym_5952 j hj]
  refine ⟨insert I P', ?_, ?_, ?_⟩
  · intro J aux_sym_5952
    rcases Finset.mem_insert.mp aux_sym_5952 with aux_sym_5952 | aux_sym_5952
    · rw [aux_sym_5952]
      exact hI
    · exact of_finset_lem_256 (h_step_43093 J aux_sym_5952) (h_step_24056 J aux_sym_5952)
  · intro A hA B hB hAB
    rcases Finset.mem_insert.mp hA with hA | hA <;> rcases Finset.mem_insert.mp hB with hB | hB
    · exact absurd (hA.trans hB.symm) hAB
    · rw [hA]
      exact Finset.disjoint_left.mpr fun j h_step_10507 h_step_27973 => hout B hB j h_step_27973 h_step_10507
    · rw [hB]
      exact Finset.disjoint_left.mpr fun j h_step_14430 h_step_10507 => hout A hA j h_step_14430 h_step_10507
    · exact h_step_16545 A hA B hB hAB
  · intro i hi
    by_cases h_step_50391 : i ∈ I
    · exact ⟨I, Finset.mem_insert_self I P', h_step_50391⟩
    · obtain ⟨J, aux_sym_5952, h_step_1603⟩ := h_step_28254 i (by simp [hy', h_step_50391, hi])
      exact ⟨J, Finset.mem_insert_of_mem aux_sym_5952, h_step_1603⟩

theorem aux_lem_22750 : finsetSumDef_83 := by
  unfold finsetSumDef_83
  intro R _ ι _ _ y hsum
  classical
  exact finset_card_ne_zero_lem _ y rfl hsum

end aux_sym_5167.AuxNs191.AuxNs380
