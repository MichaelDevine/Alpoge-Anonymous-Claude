module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs280MonoPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs280CombinatoricsGraphEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1828

open PlacedTensorLiouville PlacedTensorLiouville.CombinatoricsGraphNs280 CoreArithmeticNs3666

def convex_measure_eq_lem_2594 : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ) → ConvexMeasureNs406 CombinatoricsGraphNs16
  | [] => core_arithmetic_prop_lem_2 fun _ => ⊤
  | p :: l => core_arithmetic_prop_lem_2 fun t => if t ≤ p.2 then p.1 else convex_measure_eq_lem_2594 l (t - p.2)

def CoreArithmeticNs3170 (I : Finset CombinatoricsGraphNs16) (l : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)) : Prop :=
  l.Pairwise (fun p q => p.1 ≤ q.1) ∧ ∀ p ∈ l, p.1.ArtinGaloisNs2186 I ∧ 0 ≤ p.2

def IsConvexMeasureLePred146 (I : Finset CombinatoricsGraphNs16) (l : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)) (r : ℝ) : ℝ :=
  (l.map fun p => if r ≤ artinGaloisDef_934 I p.1 then p.2 else 0).sum

theorem convex_measure_le_lem_1684 {t : ℝ} (ht : 0 < t) : convex_measure_eq_lem_2594 [] t = ⊤ := by
  simp [convex_measure_eq_lem_2594, core_arithmetic_prop_lem_2, not_le.2 ht]

theorem convex_measure_le_lem_1410 (Y : ConvexMeasureNs106 CombinatoricsGraphNs16) (a : ℝ) (l : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)) {t : ℝ} (ht : 0 < t) :
    convex_measure_eq_lem_2594 ((Y, a) :: l) t = if t ≤ a then Y else convex_measure_eq_lem_2594 l (t - a) := by
  simp [convex_measure_eq_lem_2594, core_arithmetic_prop_lem_2, not_le.2 ht]

theorem convex_measure_exists_lem_524 (l : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)) {t : ℝ} (ht : t ≤ 0) : convex_measure_eq_lem_2594 l t = ⊥ := by
  cases l <;> simp [convex_measure_eq_lem_2594, core_arithmetic_prop_lem_2, ht]

theorem convex_measure_exists_lem_380 (l : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)) {t : ℝ} (ht : 0 < t) :
    convex_measure_eq_lem_2594 l t = ⊤ ∨ ∃ p ∈ l, convex_measure_eq_lem_2594 l t = p.1 := by
  induction l generalizing t with
  | nil => exact Or.inl (convex_measure_le_lem_1684 ht)
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    rw [convex_measure_le_lem_1410 Y a l ht]
    split_ifs with h
    · exact Or.inr ⟨(Y, a), List.mem_cons_self, rfl⟩
    · rcases ih (t := t - a) (by linarith [not_le.1 h]) with h' | ⟨q, hq, e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem CoreArithmeticNs3170.computable_eq_lem_18 {I : Finset CombinatoricsGraphNs16} {p : ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ} {l : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)} (h : CoreArithmeticNs3170 I (p :: l)) :
    CoreArithmeticNs3170 I l :=
  ⟨(List.pairwise_cons.1 h.1).2, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

theorem convex_measure_prop_lem_1046 {I : Finset CombinatoricsGraphNs16} {l : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)} (h : CoreArithmeticNs3170 I l) :
    (convex_measure_eq_lem_2594 l).Chain2 ∧ (convex_measure_eq_lem_2594 l).ConvexMeasureNs1992 I := by
  induction l with
  | nil =>
    refine convex_measure_prop_of_mono_lem_2 monotone_const ?_ (fun _ => ⟨1, one_pos, fun _ _ => rfl⟩) ⟨0, rfl⟩
      (fun _ _ => show coreArithmeticDef_826 I ≤ ⊤ from le_top)
    rw [Set.range_const]
    exact Set.finite_singleton _
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    obtain ⟨hc, hon⟩ := ih h.computable_eq_lem_18
    have hY : Y.ArtinGaloisNs2186 I := (h.2 (Y, a) List.mem_cons_self).1
    have hle : ∀ q ∈ l, Y ≤ q.1 := (List.pairwise_cons.1 h.1).1
    have zmodDef_48 : ∀ s, 0 < s → Y ≤ convex_measure_eq_lem_2594 l s := fun s hs => by
      rcases convex_measure_exists_lem_380 l hs with e | ⟨q, hq, e⟩
      · rw [e]; exact le_top
      · rw [e]; exact hle q hq
    refine convex_measure_prop_of_mono_lem_2 (φ := fun t => if t ≤ a then Y else convex_measure_eq_lem_2594 l (t - a)) ?_ ?_ ?_ ?_ ?_
    · intro t₁ t₂ h₁₂
      simp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact zmodDef_48 _ (by linarith [not_le.1 h₂])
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

theorem convex_measure_eq_lem_2808 (Y : ConvexMeasureNs106 CombinatoricsGraphNs16) {a : ℝ} (ha : 0 < a) (l : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)) :
    IsCombinatoricsGraphLtPred14 a (convex_measure_eq_lem_2594 ((Y, a) :: l)) = convex_measure_eq_lem_2594 l := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [IsCombinatoricsGraphLtPred14, core_arithmetic_prop_lem_2, ht, ite_true]; exact (convex_measure_exists_lem_524 l ht).symm
  · simp only [IsCombinatoricsGraphLtPred14, core_arithmetic_prop_lem_2, ht, ite_false]
    rw [convex_measure_le_lem_1410 Y a l (by linarith [not_le.1 ht])]
    simp only [show ¬ t + a ≤ a by linarith [not_le.1 ht], ite_false, add_sub_cancel_right]

theorem convex_measure_le_lem_4364 (Y : ConvexMeasureNs106 CombinatoricsGraphNs16) (l : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)) : convex_measure_eq_lem_2594 ((Y, 0) :: l) = convex_measure_eq_lem_2594 l := by
  funext t
  by_cases ht : t ≤ 0
  · rw [convex_measure_exists_lem_524 _ ht, convex_measure_exists_lem_524 _ ht]
  · rw [convex_measure_le_lem_1410 Y 0 l (not_le.1 ht)]
    simp only [ht, ite_false, sub_zero]

theorem convex_measure_le_lem_1728 (Y : ConvexMeasureNs106 CombinatoricsGraphNs16) : ConvexMeasureNs406.F Y = convex_measure_eq_lem_2594 [(Y, 1)] := by
  funext t
  by_cases ht : t ≤ 0
  · rw [convex_measure_exists_lem_524 _ ht]; simp [ConvexMeasureNs406.F, ht]
  · rw [convex_measure_le_lem_1410 Y 1 [] (not_le.1 ht)]
    by_cases h₁ : t ≤ 1
    · simp [ConvexMeasureNs406.F, ht, h₁]
    · simp only [ConvexMeasureNs406.F, ht, h₁, ite_false]
      exact (convex_measure_le_lem_1684 (by linarith [not_le.1 h₁])).symm

theorem convex_measure_le_lem_1924 (I : Finset CombinatoricsGraphNs16) (Y : ConvexMeasureNs106 CombinatoricsGraphNs16) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    sSup (InjSurjStruct I ((ConvexMeasureNs406.F Y).tensorLiouvilleDef_6 a) r) = if r ≤ artinGaloisDef_934 I Y then a else 0 := by
  split_ifs with hY
  · have e : InjSurjStruct I ((ConvexMeasureNs406.F Y).tensorLiouvilleDef_6 a) r = Ioc 0 a := by
      ext t
      simp only [InjSurjStruct, mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨ht, hr'⟩
        refine ⟨ht, ?_⟩
        by_contra core_arithmetic_prop_lem_2528
        rw [convex_measure_le_lem_1292 Y ha ht, ite_eq_right core_arithmetic_prop_lem_2528, combinatorics_graph_eq_zero_lem_530] at hr'
        linarith
      · rintro ⟨ht, core_arithmetic_prop_lem_2528⟩
        exact ⟨ht, by rw [convex_measure_le_lem_1292 Y ha ht, ite_eq_left core_arithmetic_prop_lem_2528]; exact hY⟩
    rw [e, csSup_Ioc ha]
  · have e : InjSurjStruct I ((ConvexMeasureNs406.F Y).tensorLiouvilleDef_6 a) r = ∅ := by
      ext t
      simp only [InjSurjStruct, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [convex_measure_le_lem_1292 Y ha ht]
      split_ifs
      · exact lt_of_not_ge hY
      · rw [combinatorics_graph_eq_zero_lem_530]; exact hr
    rw [e, Real.sSup_empty]

theorem convex_measure_eq_lem_5418 {I : Finset CombinatoricsGraphNs16} {l : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)} (h : CoreArithmeticNs3170 I l) {r : ℝ} (hr : 0 < r) :
    sSup (InjSurjStruct I (convex_measure_eq_lem_2594 l) r) = IsConvexMeasureLePred146 I l r := by
  induction l with
  | nil =>
    have e : InjSurjStruct I (convex_measure_eq_lem_2594 []) r = ∅ := by
      ext t
      simp only [InjSurjStruct, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [convex_measure_le_lem_1684 ht, combinatorics_graph_eq_zero_lem_530]; exact hr
    simp [e, IsConvexMeasureLePred146]
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    have ha : 0 ≤ a := (h.2 (Y, a) List.mem_cons_self).2
    have hl : IsConvexMeasureLePred146 I ((Y, a) :: l) r = (if r ≤ artinGaloisDef_934 I Y then a else 0) + IsConvexMeasureLePred146 I l r := by
      simp [IsConvexMeasureLePred146]
    rw [hl]
    rcases ha.eq_or_lt with h₀ | hpos
    · subst h₀
      rw [convex_measure_le_lem_4364, ih h.computable_eq_lem_18]
      simp
    · have h_step_hyp_52078 : convex_measure_eq_lem_2594 ((Y, a) :: l) a = Y := by
        rw [convex_measure_le_lem_1410 Y a l hpos, ite_eq_left le_rfl]
      have first : ∀ t, 0 < t → t ≤ a → convex_measure_eq_lem_2594 ((Y, a) :: l) t = convex_measure_eq_lem_2594 ((Y, a) :: l) a := by
        intro t ht core_arithmetic_prop_lem_2528
        rw [h_step_hyp_52078, convex_measure_le_lem_1410 Y a l ht, ite_eq_left core_arithmetic_prop_lem_2528]
      rw [convex_measure_eq_lem_4386 (convex_measure_prop_lem_1046 h).2 hpos first hr, h_step_hyp_52078, convex_measure_eq_lem_2808 Y hpos, ih h.computable_eq_lem_18,
        convex_measure_le_lem_1924 I Y hpos hr]

theorem convex_measure_le_lem_2938 {I : Finset CombinatoricsGraphNs16} {l : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)} (h : CoreArithmeticNs3170 I l) :
    ∀ t, 0 < t → artinGaloisDef_934 I (convex_measure_eq_lem_2594 l t) ≤ artinGaloisDef_934 I (coreArithmeticDef_826 I) :=
  fun t ht => combinatorics_graph_eq_zero_lem_470 I ((convex_measure_prop_lem_1046 h).2.pos t ht)

theorem convex_measure_prop_lem_1128 {I : Finset CombinatoricsGraphNs16} {S : Set (ConvexMeasureNs106 CombinatoricsGraphNs16)} (hS : IsChain (· ≤ ·) S)
    {l l' : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)} (h : CoreArithmeticNs3170 I l) (h' : CoreArithmeticNs3170 I l') (h_mem_hyp_2646 : ∀ p ∈ l, p.1 ∈ S)
    (h_mem_hyp_442 : ∀ p ∈ l', p.1 ∈ S) : ConvexMeasureNs406.CombinatoricsGraphNs962 I (convex_measure_eq_lem_2594 l) (convex_measure_eq_lem_2594 l') := by
  obtain ⟨hc, hon⟩ := convex_measure_prop_lem_1046 h
  obtain ⟨hc', h_step_hyp_27716⟩ := convex_measure_prop_lem_1046 h'
  refine ⟨hon, h_step_hyp_27716, fun s t => ?_⟩
  by_cases hs : s ≤ 0
  · left; rw [convex_measure_eq_lem_7132 hc hs]; exact le_sup_right
  by_cases ht : t ≤ 0
  · right; rw [convex_measure_eq_lem_7132 hc' ht]; exact le_sup_right
  rw [combinatorics_graph_eq_lem_5412 hon (not_le.1 hs), combinatorics_graph_eq_lem_5412 h_step_hyp_27716 (not_le.1 ht)]
  rcases convex_measure_exists_lem_380 l (not_le.1 hs) with e | ⟨p, hp, e⟩
  · right; rw [e]; exact le_top
  rcases convex_measure_exists_lem_380 l' (not_le.1 ht) with e' | ⟨q, hq, e'⟩
  · left; rw [e']; exact le_top
  rw [e, e']
  exact hS.total (h_mem_hyp_2646 p hp) (h_mem_hyp_442 q hq)

theorem integral_eq_lem_124 {K : Type} [Field K] (A : ConvexMeasureNs210 K) {I : Finset CombinatoricsGraphNs16} {S : Set (ConvexMeasureNs106 CombinatoricsGraphNs16)}
    (hS : IsChain (· ≤ ·) S) {l l' : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ)} (h : CoreArithmeticNs3170 I l) (h' : CoreArithmeticNs3170 I l')
    (h_mem_hyp_2646 : ∀ p ∈ l, p.1 ∈ S) (h_mem_hyp_442 : ∀ p ∈ l', p.1 ∈ S) :
    tensorLiouvilleDef_126 (A.F (convex_measure_eq_lem_2594 l)) (A.F (convex_measure_eq_lem_2594 l')) = ∫ r in Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I)), IsConvexMeasureLePred146 I l r * IsConvexMeasureLePred146 I l' r := by
  rw [A.convex_measure_eq_lem_3688 (convex_measure_prop_lem_1128 hS h h' h_mem_hyp_2646 h_mem_hyp_442),
    integral_eq_lem_144 (convex_measure_prop_lem_1046 h).1 (convex_measure_prop_lem_1046 h).2 (convex_measure_prop_lem_1046 h').1 (convex_measure_prop_lem_1046 h').2 (convex_measure_le_lem_2938 h)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [convex_measure_eq_lem_5418 h hr.1, convex_measure_eq_lem_5418 h' hr.1]

theorem convex_measure_eq_zero_lem_266 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (p : X) : tensorLiouvilleDef_126 p p = norm_integral_eq_of_measurable_lem p ^ 2 := by
  simp only [tensorLiouvilleDef_126, dist_self]; ring

theorem convex_measure_eq_zero_lem_1086 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (p : X) : tensorLiouvilleDef_126 p 0 = 0 := by
  simp only [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_self]; ring

theorem convex_measure_eq_lem_4748 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {p q : X} (h₁ : tensorLiouvilleDef_126 p p = tensorLiouvilleDef_126 p q)
    (h₂ : tensorLiouvilleDef_126 q q = tensorLiouvilleDef_126 p q) : p = q := by
  have e : dist p q ^ 2 = tensorLiouvilleDef_126 p p + tensorLiouvilleDef_126 q q - 2 * tensorLiouvilleDef_126 p q := by
    rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266]; simp only [tensorLiouvilleDef_126]; ring
  rw [h₁, h₂] at e
  have : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact dist_eq_zero.1 this

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1828
