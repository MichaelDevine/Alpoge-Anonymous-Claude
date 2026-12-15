import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace CombinatoricsGraphNs82

variable {L : Type} [Field L] {β : ℕ+ → Set L}

theorem schemes_curves_mem_lem_2 (hβ : IsAbelianHeightsPropPred28 β) {x : L} {A B : ℕ+} (hx : x ∈ β A) (h : A ∣ B) :
    x ∈ β B := by
  obtain ⟨c, rfl⟩ := h
  exact hβ.mono A c hx

theorem abs_mem_lem_8 (hβ : IsAbelianHeightsPropPred28 β) : (0 : L) ∈ β 1 := by
  rcases hβ.total 0 with h | h
  · exact h
  · simpa using h

theorem matrix_zmod_mem_lem (hβ : IsAbelianHeightsPropPred28 β) : (1 : L) ∈ β 1 := by
  rcases hβ.total 1 with h | h
  · exact h
  · simpa using h

theorem submodule_matrix_sum_mem_lem (hβ : IsAbelianHeightsPropPred28 β) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → L)
    (K : ℕ+) (hf : ∀ i ∈ s, f i ∈ β K) : ∑ i ∈ s, f i ∈ β ((2 * K) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using abs_mem_lem_8 hβ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact hβ.add K _ (f a) (hf a (Finset.mem_insert_self a s)) (∑ i ∈ s, f i)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem witt_subspace_mem_of_witt_lem (hβ : IsAbelianHeightsPropPred28 β) {x : L} {K : ℕ+} (hx : x ∈ β K) :
    ∀ m : ℕ, x ^ m ∈ β (K ^ m)
  | 0 => by simpa using matrix_zmod_mem_lem hβ
  | m + 1 => by
    rw [pow_succ, pow_succ]
    exact hβ.mul _ _ _ (witt_subspace_mem_of_witt_lem hβ hx m) _ hx

theorem matrix_linear_exists_lem_8 (hβ : IsAbelianHeightsPropPred28 β) {ι : Type*} [DecidableEq ι] (e : ι → L) (s : Finset ι)
    (hs : s.Nonempty) (h0 : ∀ i ∈ s, e i ≠ 0) :
    ∃ l ∈ s, ∀ l' ∈ s, e l' / e l ∈ β 1 := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    have h_dvd_hyp_70 : e a ≠ 0 := h0 a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
    · refine ⟨a, Finset.mem_insert_self a _, fun l' hl' => ?_⟩
      rcases Finset.mem_insert.1 hl' with rfl | h
      · rw [div_self h_dvd_hyp_70]; exact matrix_zmod_mem_lem hβ
      · simp at h
    · obtain ⟨l, hl, hmax⟩ := ih coeff_ne_zero_of_val_lem (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have h_le_hyp_4608 : e l ≠ 0 := h0 l (Finset.mem_insert_of_mem hl)
      rcases hβ.total (e a / e l) with h | h
      · refine ⟨l, Finset.mem_insert_of_mem hl, fun l' hl' => ?_⟩
        rcases Finset.mem_insert.1 hl' with rfl | h'
        · exact h
        · exact hmax l' h'
      · rw [inv_div] at h
        refine ⟨a, Finset.mem_insert_self a s, fun l' hl' => ?_⟩
        rcases Finset.mem_insert.1 hl' with rfl | h'
        · rw [div_self h_dvd_hyp_70]; exact matrix_zmod_mem_lem hβ
        · have hm := hβ.mul 1 1 _ (hmax l' h') _ h
          rw [mul_one] at hm
          have hq : e l' / e l * (e l / e a) = e l' / e a := by
            field_simp
          rwa [hq] at hm

end CombinatoricsGraphNs82

theorem CombinatoricsGraphNs82 : IsCoreArithmeticEqPred2758 := by
  intro _ n m N
  refine ⟨(2 * (N * N)) ^ n * ((2 * (N * 1)) ^ n) ^ m, ?_⟩
  intro L _ β e hβ
  classical
  constructor
  · intro γ hγ
    have h := CombinatoricsGraphNs82.submodule_matrix_sum_mem_lem hβ Finset.univ (fun l => γ l * e l) (N * N)
      (fun l _ => hβ.mul _ _ _ (hγ l).1 _ (hγ l).2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact CombinatoricsGraphNs82.schemes_curves_mem_lem_2 hβ h (dvd_mul_of_dvd_right (dvd_mul_right _ _) N)
  · intro he
    have coeff_ne_zero_of_val_lem : (Finset.univ.filter fun l => e l ≠ 0).Nonempty := by
      obtain ⟨l, hl⟩ := Function.ne_iff.1 he
      exact ⟨l, by simpa using hl⟩
    obtain ⟨l, hl, hmax⟩ := CombinatoricsGraphNs82.matrix_linear_exists_lem_8 hβ e _ coeff_ne_zero_of_val_lem
      (fun i hi => (Finset.mem_filter.1 hi).2)
    have h_le_hyp_4608 : e l ≠ 0 := (Finset.mem_filter.1 hl).2
    refine ⟨l, h_le_hyp_4608, fun γ w hγ hw => ?_⟩
    have hq : ∀ l', e l' / e l ∈ β 1 := by
      intro l'
      by_cases h : e l' = 0
      · rw [h, zero_div]; exact CombinatoricsGraphNs82.abs_mem_lem_8 hβ
      · exact hmax l' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hs := CombinatoricsGraphNs82.submodule_matrix_sum_mem_lem hβ Finset.univ (fun l' => γ l' * (e l' / e l)) (N * 1)
      (fun l' _ => hβ.mul _ _ _ (hγ l') _ (hq l'))
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have heq : (∑ l', γ l' * e l') / e l = ∑ l', γ l' * (e l' / e l) := by
      rw [Finset.sum_div]
      simp only [mul_div_assoc]
    rw [heq]
    have hw' := hβ.mul _ _ w hw _ (CombinatoricsGraphNs82.witt_subspace_mem_of_witt_lem hβ hs m)
    exact CombinatoricsGraphNs82.schemes_curves_mem_lem_2 hβ hw' (mul_dvd_mul_left N (dvd_mul_left _ _))

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
