import Proofs.NumberField.NumberFieldPlaceMvpoly109

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs1001
open Finset NumberField Height Module AuxNs2565 V V.AuxNs417 V.AuxNs417.NumberFieldPlaceNs17

theorem aux_lem_28481 : auxDef_2704 := by
  intro h_step_22234 h_step_2547 S Λ lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v hΛ h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => h_step_22234 S Λ lead hl F x v h hN hΛ w
  have hfin := fun w : FinitePlace F => h_step_2547 S Λ lead hl F x v h hN hΛ w
  choose a ha hab using hinf
  choose b hb hbu h_step_51704 using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  set m : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} → F :=
    fun p => matrixDef_211 Λ x v p.1.1 p.1.2 with hm
  have h_step_20972 : auxDef_7287 S Λ x v = logHeight m := rfl
  obtain ⟨T1, aux_sym_9572⟩ := place_finset_ne_zero_of_number_field_lem x
  obtain ⟨aux_sym_1183, aux_sym_10464⟩ := place_finset_ne_zero_of_number_field_lem m
  obtain ⟨aux_sym_6445, aux_sym_9278⟩ := place_finset_ne_zero_of_number_field_lem (fun k : S.Frame => S.matrixDetDef_8 lead x v k)
  set T := T1 ∪ aux_sym_1183 ∪ aux_sym_6445 with hT
  have h_step_50869 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have h_step_49059 : ∀ w ∉ T, w ∉ aux_sym_1183 := fun w hw h2 => hw (by simp [hT, h2])
  have h_step_33771 : ∀ w ∉ T, w ∉ aux_sym_6445 := fun w hw h3 => hw (by simp [hT, h3])
  have aux_sym_8526 : m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ = 1 := by
    have aux_sym_6589 := h.2.2.1
    have aux_sym_6395 : (Matrix.of fun s t => v s (Sum.inl t)).det = 1 := by
      convert Matrix.det_one (n := S.σ) (R := F)
      ext s t
      simp [aux_sym_6589, Matrix.one_apply]
    show matrixDef_211 Λ x v Sum.inl Sum.inl = 1
    rw [matrixDef_211, aux_sym_6395, one_mul]
    refine Finset.prod_eq_one fun t _ => ?_
    split_ifs with ht
    · exact div_self (hΛ _ ht)
    · rfl
  have hnone : ∀ w ∉ T, ¬ ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l') := by
    rintro w hw ⟨l, h_step_19986, l', -, hlt⟩
    rw [aux_sym_9572 w (h_step_50869 w hw) l (hΛ l h_step_19986)] at hlt
    by_cases h0 : x l' = 0
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le_one)
    · rw [aux_sym_9572 w (h_step_50869 w hw) l' h0] at hlt
      exact lt_irrefl _ hlt
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set aux_sym_10930 : InfinitePlace F → ℝ := fun w => Real.log (w (S.matrixDetDef_8 lead x v (a w))) with h_step_19878
  set h_step_222 : FinitePlace F → ℝ := fun w => Real.log (w (S.matrixDetDef_8 lead x v (b w))) with h_step_34225
  set ind : FinitePlace F → ℝ := fun w => @ite _ (∃ t, w (S.aux_sym_8902 lead x (b w) t) ≠ 1) (Classical.propDecidable _)
    (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hind
  set aux_sym_4293 : FinitePlace F → ℝ := fun w => @ite _ (∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l'))
    (Classical.propDecidable _) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with h_step_45713
  have hH : logHeight m = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    place_log_eq_lem m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ aux_sym_8526 T fun w hw i hi => aux_sym_10464 w (h_step_49059 w hw) i hi
  have hB : ∀ s, numberFieldDef_113 S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    place_log_eq_lem (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => aux_sym_9572 w (h_step_50869 w hw) l hl'
  have hF : aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * aux_sym_10930 w + ∑ w ∈ T, (h_step_222 w - ind w) := by
    rw [aux_sym_5267]
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_step_41654
    apply hw
    have hu : ¬ ∃ t, w (S.aux_sym_8902 lead x (b w) t) ≠ 1 := fun hu => hnone w h_step_41654 (hbu w hu)
    simp only [hu, ↓reduceIte, sub_zero]
    rw [aux_sym_9278 w (h_step_33771 w h_step_41654) (b w) (hb w).1, Real.log_one]
  have hC : numberFieldIdealLogDef_6 S.β Λ x = ∑ w ∈ T, aux_sym_4293 w := by
    rw [numberFieldIdealLogDef_6]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_step_41654
    apply hw
    simp only [hnone w h_step_41654, ↓reduceIte]
  have hvb : ∀ w : InfinitePlace F, P w ≤ aux_sym_10930 w + ∑ s, M s w + c0 := by
    intro w
    have h_step_15765 : 0 < w (S.matrixDetDef_8 lead x v (a w)) := w.1.pos (ha w).1
    have h_step_52482 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have h_step_5230 : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [aux_sym_8526, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have aux_sym_8200 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_step_52482 s
    have hle : (⨆ J, w (m J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixDetDef_8 lead x v (a w))) :=
      Real.iSup_le (fun J => hab w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have aux_sym_5417 := Real.log_le_log h_step_5230 hle
    rw [Real.log_mul hK.ne' (mul_pos aux_sym_8200 h_step_15765).ne', Real.log_mul aux_sym_8200.ne' h_step_15765.ne',
      Real.log_prod (fun s _ => (h_step_52482 s).ne'), ← mul_pow, Real.log_pow] at aux_sym_5417
    simp only [hP, h_step_19878, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ h_step_222 w + ∑ s, M' s w := by
    intro w
    have h_step_15765 : 0 < w (S.matrixDetDef_8 lead x v (b w)) := w.1.pos (hb w).1
    have h_step_52482 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have h_step_5230 : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [aux_sym_8526, map_one]))
    have aux_sym_8200 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_step_52482 s
    have hle : (⨆ J, w (m J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixDetDef_8 lead x v (b w)) :=
      Real.iSup_le (fun J => h_step_51704 w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have aux_sym_5417 := Real.log_le_log h_step_5230 hle
    rw [Real.log_mul aux_sym_8200.ne' h_step_15765.ne', Real.log_prod (fun s _ => (h_step_52482 s).ne')] at aux_sym_5417
    simp only [hP', h_step_34225, hM']
    linarith
  have hic : ∀ w, ind w ≤ aux_sym_4293 w := by
    intro w
    simp only [hind, h_step_45713]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hbu w h1) h2
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  have h_step_5457 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * aux_sym_10930 w +
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F, ((w.mult : ℝ) * aux_sym_10930 w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, h_step_5457,
          mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (h_step_222 w - ind w) + ∑ s, ∑ w ∈ T, M' s w + ∑ w ∈ T, aux_sym_4293 w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, ((h_step_222 w - ind w) + ∑ s, M' s w + aux_sym_4293 w) :=
        Finset.sum_le_sum fun w _ => by linarith [hwb w, hic w]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have aux_sym_7858 : ∑ s, numberFieldDef_113 S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [h_step_20972, hH, hF, aux_sym_7858, hC]
  linarith

end aux_sym_5167.AuxNs409.AuxNs1001
