module

public import Proofs.Measure.MeasurableMeasureIntegral100
public import Proofs.Measure.MeasureIntegralEventuallyEq3
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureMatrixFilterDefs8

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs5632

open aux_sym_4249 aux_sym_4249.AuxNs1997 aux_sym_10020

def aux_sym_3831 : List (aux_sym_384 aux_sym_247 × ℝ) → aux_sym_1917 aux_sym_247
  | [] => aux_sym_23 fun _ => ⊤
  | p :: l => aux_sym_23 fun t => if t ≤ p.2 then p.1 else aux_sym_3831 l (t - p.2)

def aux_sym_8606 (I : Finset aux_sym_247) (l : List (aux_sym_384 aux_sym_247 × ℝ)) : Prop :=
  l.Pairwise (fun p q => p.1 ≤ q.1) ∧ ∀ p ∈ l, p.1.aux_sym_7508 I ∧ 0 ≤ p.2

def finsetListSumDef (I : Finset aux_sym_247) (l : List (aux_sym_384 aux_sym_247 × ℝ)) (r : ℝ) : ℝ :=
  (l.map fun p => if r ≤ aux_sym_6188 I p.1 then p.2 else 0).sum

theorem aux_eq_lem_6516 {t : ℝ} (ht : 0 < t) : aux_sym_3831 [] t = ⊤ := by
  simp [aux_sym_3831, aux_sym_23, not_le.2 ht]

theorem le_of_list_lem_5 (Y : aux_sym_384 aux_sym_247) (a : ℝ) (l : List (aux_sym_384 aux_sym_247 × ℝ)) {t : ℝ} (ht : 0 < t) :
    aux_sym_3831 ((Y, a) :: l) t = if t ≤ a then Y else aux_sym_3831 l (t - a) := by
  simp [aux_sym_3831, aux_sym_23, not_le.2 ht]

theorem aux_lem_31992 (l : List (aux_sym_384 aux_sym_247 × ℝ)) {t : ℝ} (ht : t ≤ 0) : aux_sym_3831 l t = ⊥ := by
  cases l <;> simp [aux_sym_3831, aux_sym_23, ht]

theorem aux_sym_7511 (l : List (aux_sym_384 aux_sym_247 × ℝ)) {t : ℝ} (ht : 0 < t) :
    aux_sym_3831 l t = ⊤ ∨ ∃ p ∈ l, aux_sym_3831 l t = p.1 := by
  induction l generalizing t with
  | nil => exact Or.inl (aux_eq_lem_6516 ht)
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    rw [le_of_list_lem_5 Y a l ht]
    split_ifs with h
    · exact Or.inr ⟨(Y, a), List.mem_cons_self, rfl⟩
    · rcases ih (t := t - a) (by linarith [not_le.1 h]) with h' | ⟨q, hq, e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem aux_sym_8606.aux_decl_195 {I : Finset aux_sym_247} {p : aux_sym_384 aux_sym_247 × ℝ} {l : List (aux_sym_384 aux_sym_247 × ℝ)} (h : aux_sym_8606 I (p :: l)) :
    aux_sym_8606 I l :=
  ⟨(List.pairwise_cons.1 h.1).2, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

theorem of_finset_list_lem_3 {I : Finset aux_sym_247} {l : List (aux_sym_384 aux_sym_247 × ℝ)} (h : aux_sym_8606 I l) :
    (aux_sym_3831 l).AuxNs423 ∧ (aux_sym_3831 l).AuxNs6217 I := by
  induction l with
  | nil =>
    refine aux_lem_12273 monotone_const ?_ (fun _ => ⟨1, one_pos, fun _ _ => rfl⟩) ⟨0, rfl⟩
      (fun _ _ => show aux_sym_3124 I ≤ ⊤ from le_top)
    rw [Set.range_const]
    exact Set.finite_singleton _
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    obtain ⟨hc, hon⟩ := ih h.aux_decl_195
    have hY : Y.aux_sym_7508 I := (h.2 (Y, a) List.mem_cons_self).1
    have hle : ∀ q ∈ l, Y ≤ q.1 := (List.pairwise_cons.1 h.1).1
    have aux_sym_1515 : ∀ s, 0 < s → Y ≤ aux_sym_3831 l s := fun s hs => by
      rcases aux_sym_7511 l hs with e | ⟨q, hq, e⟩
      · rw [e]; exact le_top
      · rw [e]; exact hle q hq
    refine aux_lem_12273 (φ := fun t => if t ≤ a then Y else aux_sym_3831 l (t - a)) ?_ ?_ ?_ ?_ ?_
    · intro t₁ t₂ h₁₂
      simp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact aux_sym_1515 _ (by linarith [not_le.1 h₂])
      · exact absurd (h₁₂.trans h₂) h₁
      · exact hon.mono (by linarith)
    · refine ((Set.finite_singleton Y).union hon.finite).subset ?_
      rintro _ ⟨t, rfl⟩
      simp only
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
    · intro t
      by_cases ht : t ≤ a
      · exact ⟨1, one_pos, fun s hs => by simp only [ht, hs.2.trans ht, ite_true]⟩
      · obtain ⟨ε, hε, hε'⟩ := hon.left (t - a)
        refine ⟨min ε (t - a), lt_min hε (by linarith [not_le.1 ht]), fun s hs => ?_⟩
        have hm := min_le_right ε (t - a)
        have hm' := min_le_left ε (t - a)
        have hs₁ : ¬ s ≤ a := by linarith [hs.1]
        simp only [hs₁, ht, ite_false]
        exact hε' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · obtain ⟨t₀, ht₀⟩ := hon.high
      refine ⟨a + max t₀ 1, ?_⟩
      have h₁ : ¬ a + max t₀ 1 ≤ a := by linarith [le_max_right t₀ 1]
      simp only [h₁, ite_false, add_sub_cancel_left]
      exact top_unique (ht₀ ▸ hon.mono (le_max_left t₀ 1))
    · intro t ht
      by_cases h₁ : t ≤ a
      · simp only [h₁, ite_true]; exact hY
      · simp only [h₁, ite_false]; exact hon.pos _ (by linarith [not_le.1 h₁])

theorem eq_of_list_lem_59 (Y : aux_sym_384 aux_sym_247) {a : ℝ} (ha : 0 < a) (l : List (aux_sym_384 aux_sym_247 × ℝ)) :
    aux_sym_5108 a (aux_sym_3831 ((Y, a) :: l)) = aux_sym_3831 l := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [aux_sym_5108, aux_sym_23, ht, ite_true]; exact (aux_lem_31992 l ht).symm
  · simp only [aux_sym_5108, aux_sym_23, ht, ite_false]
    rw [le_of_list_lem_5 Y a l (by linarith [not_le.1 ht])]
    simp only [show ¬ t + a ≤ a by linarith [not_le.1 ht], ite_false, add_sub_cancel_right]

theorem eq_of_list_lem_144 (Y : aux_sym_384 aux_sym_247) (l : List (aux_sym_384 aux_sym_247 × ℝ)) : aux_sym_3831 ((Y, 0) :: l) = aux_sym_3831 l := by
  funext t
  by_cases ht : t ≤ 0
  · rw [aux_lem_31992 _ ht, aux_lem_31992 _ ht]
  · rw [le_of_list_lem_5 Y 0 l (not_le.1 ht)]
    simp only [ht, ite_false, sub_zero]

theorem aux_eq_lem_6736 (Y : aux_sym_384 aux_sym_247) : aux_sym_1917.F Y = aux_sym_3831 [(Y, 1)] := by
  funext t
  by_cases ht : t ≤ 0
  · rw [aux_lem_31992 _ ht]; simp [aux_sym_1917.F, ht]
  · rw [le_of_list_lem_5 Y 1 [] (not_le.1 ht)]
    by_cases h₁ : t ≤ 1
    · simp [aux_sym_1917.F, ht, h₁]
    · simp only [aux_sym_1917.F, ht, h₁, ite_false]
      exact (aux_eq_lem_6516 (by linarith [not_le.1 h₁])).symm

theorem le_of_finset_lem_64 (I : Finset aux_sym_247) (Y : aux_sym_384 aux_sym_247) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    sSup (aux_sym_325 I ((aux_sym_1917.F Y).aux_sym_226 a) r) = if r ≤ aux_sym_6188 I Y then a else 0 := by
  split_ifs with hY
  · have e : aux_sym_325 I ((aux_sym_1917.F Y).aux_sym_226 a) r = Ioc 0 a := by
      ext t
      simp only [aux_sym_325, mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨ht, hr'⟩
        refine ⟨ht, ?_⟩
        by_contra aux_sym_7163
        rw [aux_le_lem_3214 Y ha ht, ite_eq_right aux_sym_7163, eq_zero_of_finset_lem_53] at hr'
        linarith
      · rintro ⟨ht, aux_sym_7163⟩
        exact ⟨ht, by rw [aux_le_lem_3214 Y ha ht, ite_eq_left aux_sym_7163]; exact hY⟩
    rw [e, csSup_Ioc ha]
  · have e : aux_sym_325 I ((aux_sym_1917.F Y).aux_sym_226 a) r = ∅ := by
      ext t
      simp only [aux_sym_325, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [aux_le_lem_3214 Y ha ht]
      split_ifs
      · exact lt_of_not_ge hY
      · rw [eq_zero_of_finset_lem_53]; exact hr
    rw [e, Real.sSup_empty]

theorem eq_of_finset_list_lem_4 {I : Finset aux_sym_247} {l : List (aux_sym_384 aux_sym_247 × ℝ)} (h : aux_sym_8606 I l) {r : ℝ} (hr : 0 < r) :
    sSup (aux_sym_325 I (aux_sym_3831 l) r) = finsetListSumDef I l r := by
  induction l with
  | nil =>
    have e : aux_sym_325 I (aux_sym_3831 []) r = ∅ := by
      ext t
      simp only [aux_sym_325, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [aux_eq_lem_6516 ht, eq_zero_of_finset_lem_53]; exact hr
    simp [e, finsetListSumDef]
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    have ha : 0 ≤ a := (h.2 (Y, a) List.mem_cons_self).2
    have hl : finsetListSumDef I ((Y, a) :: l) r = (if r ≤ aux_sym_6188 I Y then a else 0) + finsetListSumDef I l r := by
      simp [finsetListSumDef]
    rw [hl]
    rcases ha.eq_or_lt with h₀ | hpos
    · subst h₀
      rw [eq_of_list_lem_144, ih h.aux_decl_195]
      simp
    · have h_step_46113 : aux_sym_3831 ((Y, a) :: l) a = Y := by
        rw [le_of_list_lem_5 Y a l hpos, ite_eq_left le_rfl]
      have first : ∀ t, 0 < t → t ≤ a → aux_sym_3831 ((Y, a) :: l) t = aux_sym_3831 ((Y, a) :: l) a := by
        intro t ht aux_sym_7163
        rw [h_step_46113, le_of_list_lem_5 Y a l ht, ite_eq_left aux_sym_7163]
      rw [aux_eq_lem_9736 (of_finset_list_lem_3 h).2 hpos first hr, h_step_46113, eq_of_list_lem_59 Y hpos, ih h.aux_decl_195,
        le_of_finset_lem_64 I Y hpos hr]

theorem le_of_finset_list_lem {I : Finset aux_sym_247} {l : List (aux_sym_384 aux_sym_247 × ℝ)} (h : aux_sym_8606 I l) :
    ∀ t, 0 < t → aux_sym_6188 I (aux_sym_3831 l t) ≤ aux_sym_6188 I (aux_sym_3124 I) :=
  fun t ht => le_of_finset_lem_111 I ((of_finset_list_lem_3 h).2.pos t ht)

theorem of_finset_list_lem_5 {I : Finset aux_sym_247} {S : Set (aux_sym_384 aux_sym_247)} (hS : IsChain (· ≤ ·) S)
    {l l' : List (aux_sym_384 aux_sym_247 × ℝ)} (h : aux_sym_8606 I l) (h' : aux_sym_8606 I l') (h_step_34078 : ∀ p ∈ l, p.1 ∈ S)
    (h_step_5082 : ∀ p ∈ l', p.1 ∈ S) : aux_sym_1917.AuxNs6159 I (aux_sym_3831 l) (aux_sym_3831 l') := by
  obtain ⟨hc, hon⟩ := of_finset_list_lem_3 h
  obtain ⟨hc', h_step_24504⟩ := of_finset_list_lem_3 h'
  refine ⟨hon, h_step_24504, fun s t => ?_⟩
  by_cases hs : s ≤ 0
  · left; rw [aux_eq_lem_15418 hc hs]; exact le_sup_right
  by_cases ht : t ≤ 0
  · right; rw [aux_eq_lem_15418 hc' ht]; exact le_sup_right
  rw [aux_eq_lem_14159 hon (not_le.1 hs), aux_eq_lem_14159 h_step_24504 (not_le.1 ht)]
  rcases aux_sym_7511 l (not_le.1 hs) with e | ⟨p, hp, e⟩
  · right; rw [e]; exact le_top
  rcases aux_sym_7511 l' (not_le.1 ht) with e' | ⟨q, hq, e'⟩
  · left; rw [e']; exact le_top
  rw [e, e']
  exact hS.total (h_step_34078 p hp) (h_step_5082 q hq)

theorem integral_eq_of_finset_list_lem {K : Type} [Field K] (A : AuxStruct53 K) {I : Finset aux_sym_247} {S : Set (aux_sym_384 aux_sym_247)}
    (hS : IsChain (· ≤ ·) S) {l l' : List (aux_sym_384 aux_sym_247 × ℝ)} (h : aux_sym_8606 I l) (h' : aux_sym_8606 I l')
    (h_step_34078 : ∀ p ∈ l, p.1 ∈ S) (h_step_5082 : ∀ p ∈ l', p.1 ∈ S) :
    aux_sym_6129 (A.F (aux_sym_3831 l)) (A.F (aux_sym_3831 l')) = ∫ r in Ioc 0 (aux_sym_6188 I (aux_sym_3124 I)), finsetListSumDef I l r * finsetListSumDef I l' r := by
  rw [A.eq_of_finset_lem_213 (of_finset_list_lem_5 hS h h' h_step_34078 h_step_5082),
    integral_eq_lem_38 (of_finset_list_lem_3 h).1 (of_finset_list_lem_3 h).2 (of_finset_list_lem_3 h').1 (of_finset_list_lem_3 h').2 (le_of_finset_list_lem h)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [eq_of_finset_list_lem_4 h hr.1, eq_of_finset_list_lem_4 h' hr.1]

theorem aux_sym_2604 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (p : X) : aux_sym_6129 p p = aux_sym_2804 p ^ 2 := by
  simp only [aux_sym_6129, dist_self]; ring

theorem aux_eq_zero_lem_2069 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (p : X) : aux_sym_6129 p 0 = 0 := by
  simp only [aux_sym_6129, aux_sym_2804, dist_self]; ring

theorem aux_eq_lem_10541 {X : Type*} [MetricSpace X] [aux_sym_10020 X] {p q : X} (h₁ : aux_sym_6129 p p = aux_sym_6129 p q)
    (h₂ : aux_sym_6129 q q = aux_sym_6129 p q) : p = q := by
  have e : dist p q ^ 2 = aux_sym_6129 p p + aux_sym_6129 q q - 2 * aux_sym_6129 p q := by
    rw [aux_sym_2604, aux_sym_2604]; simp only [aux_sym_6129]; ring
  rw [h₁, h₂] at e
  have : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact dist_eq_zero.1 this

end aux_sym_10207.aux_sym_86.AuxNs5632
