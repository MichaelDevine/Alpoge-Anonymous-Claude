module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart13
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs280
open CoreArithmeticNs3666 ConvexMeasureNs406
set_option warn.classDefReducibility false

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I : Finset N} {x y w : ConvexMeasureNs406 N}

omit [DecidableEq N] in
theorem combinatorics_graph_eq_lem_5412 (h : x.ConvexMeasureNs1992 I) {t : ℝ} (ht : 0 < t) : x.core_arithmetic_eq_lem_110 I t = x t := sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem convex_measure_eq_lem_7132 (hx : x.Chain2) {t : ℝ} (ht : t ≤ 0) : x.core_arithmetic_eq_lem_110 I t = coreArithmeticDef_826 I := by
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, hx.2 t ht, bot_sup_eq]

theorem combinatorics_graph_le_lem_2908 (I : Finset N) : coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn : n ∈ I then CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 e.1 n hn else CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 e.2 n hn

def core_arithmetic_prop_lem_2 (φ : ℝ → ConvexMeasureNs106 N) : ConvexMeasureNs406 N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem mono_exists_lem (φ : ℝ → ConvexMeasureNs106 N) {t : ℝ} (ht : 0 < t) : core_arithmetic_prop_lem_2 φ t = φ t := ite_eq_right ht.not_ge

theorem convex_measure_prop_of_mono_lem_2 {φ : ℝ → ConvexMeasureNs106 N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).ArtinGaloisNs2186 I) : (core_arithmetic_prop_lem_2 φ).Chain2 ∧ (core_arithmetic_prop_lem_2 φ).ConvexMeasureNs1992 I := by
  have neg : ∀ t ≤ 0, core_arithmetic_prop_lem_2 φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h : (core_arithmetic_prop_lem_2 φ).ConvexMeasureNs1992 I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [mono_exists_lem φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [mono_exists_lem φ hs, mono_exists_lem φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (mono_exists_lem φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [mono_exists_lem φ ht, mono_exists_lem φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [mono_exists_lem φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, neg t ht, bot_sup_eq, combinatorics_graph_le_lem_2908]

def InjSurjStruct (I : Finset N) (x : ConvexMeasureNs406 N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ artinGaloisDef_934 I (x t)}

theorem convex_measure_le_of_mono_lem_2 (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ InjSurjStruct I x r) : t ≤ T := by
  by_contra hlt
  have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, combinatorics_graph_eq_zero_lem_530] at h₂
  exact absurd hr h₂.not_gt

theorem convex_measure_eq_lem_2934 (h : x.ConvexMeasureNs1992 I) {r : ℝ} (hr : 0 < r) : BddAbove (InjSurjStruct I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => convex_measure_le_of_mono_lem_2 h.mono hT hr ht⟩

theorem convex_measure_le_lem_3556 (r : ℝ) : 0 ≤ sSup (InjSurjStruct I x r) := Real.sSup_nonneg fun _ ht => ht.1.le

theorem zmod_eq_lem_874 (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) {r : ℝ} (hr : 0 < r) : x.artinGaloisDef_40 I r = sSup (InjSurjStruct I x r) := by
  rw [ConvexMeasureNs406.artinGaloisDef_40]
  rcases le_or_gt r (artinGaloisDef_934 I (coreArithmeticDef_826 I)) with hle | hgt
  · have h_closed_hyp_32 : {t | r ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t)} = Set.Iic 0 ∪ InjSurjStruct I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [convex_measure_eq_lem_7132 hx ht, hle, ht]
      · simp [combinatorics_graph_eq_lem_5412 h ht, InjSurjStruct, ht]
    rw [h_closed_hyp_32]
    rcases (InjSurjStruct I x r).eq_empty_or_nonempty with he | coeff_ne_zero_of_val_lem
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (convex_measure_eq_lem_2934 h hr) coeff_ne_zero_of_val_lem, csSup_Iic]
      exact max_eq_right (convex_measure_le_lem_3556 r)
  · congr 1
    ext t
    have h₁ : artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t) < r := (combinatorics_graph_eq_zero_lem_470 I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [combinatorics_graph_eq_lem_5412 h ht.1] at h₁
    exact h₁.not_ge ht.2

theorem combinatorics_graph_mem_lem_116 (x : ConvexMeasureNs406 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.tensorLiouvilleDef_6 ξ).artinGaloisDef_40 I r = ξ * x.artinGaloisDef_40 I r := by
  rw [ConvexMeasureNs406.artinGaloisDef_40, ConvexMeasureNs406.artinGaloisDef_40, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem convex_measure_eq_lem_6904 (m : ConvexMeasureNs2058 N) (hw : w.Chain2) (hx : x.Chain2) (hy : y.Chain2) (core_arithmetic_eq_lem_9530 : CombinatoricsGraphNs962 I w x)
    (wittSubspaceDef_1018 : CombinatoricsGraphNs962 I w y) (idealDef_14 : CombinatoricsGraphNs962 I x y)
    (h : ∀ r, 0 < r → w.artinGaloisDef_40 I r = x.artinGaloisDef_40 I r + y.artinGaloisDef_40 I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, one, two⟩ := ConvexMeasureNs454.core_arithmetic_eq_lem_24 m.mass convex_measure_eq_lem_2768 m.normal
  have key : ∀ {x y : ConvexMeasureNs406 N}, x.Chain2 → y.Chain2 → CombinatoricsGraphNs962 I w x → CombinatoricsGraphNs962 I x y →
      (∀ r, 0 < r → w.artinGaloisDef_40 I r = x.artinGaloisDef_40 I r + y.artinGaloisDef_40 I r) →
      dist (m.F w) ((2 : ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy core_arithmetic_eq_lem_9530 idealDef_14 h
    have two_pos : (0 : ℝ) < (2 : ℝ≥0) := by norm_num
    have complexAnalyticDef_38 := (core_arithmetic_eq_lem_9530.tensorLiouvilleDef_6 one_pos two_pos).1
    rw [ConvexMeasureNs406.convex_measure_eq_lem_7410] at complexAnalyticDef_38
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (convex_measure_eq_lem_2768.scale hx two_pos) complexAnalyticDef_38).2.1,
      (two I _ _ hx hy idealDef_14).2.1, integralDef_16, integralDef_16]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (log_le_lem_810 _ _)] at hr
    rw [combinatorics_graph_mem_lem_116 x two_pos, h r hr.1]
    push_cast
    ring
  refine CoreArithmeticNs3666.convex_measure_eq_lem_1448 (key hx hy core_arithmetic_eq_lem_9530 idealDef_14 h) ?_
  rw [key hy hx wittSubspaceDef_1018 idealDef_14.symm fun r hr => by rw [h r hr, add_comm], dist_comm]

omit [DecidableEq N] in
theorem convex_measure_prop_of_mono_lem_4 (hw : Monotone w) (hx : x.Chain2) (hy : y.Chain2) (h_step_hyp_42628 : x.ConvexMeasureNs1992 I) (h_step_hyp_41456 : y.ConvexMeasureNs1992 I)
    (tensorLiouvilleDef_118 : ∀ t, 0 < t → ∃ s, x t = w s) (coreArithmeticDef_2608 : ∀ t, 0 < t → ∃ s, y t = w s) : CombinatoricsGraphNs962 I x y := by
  refine ⟨h_step_hyp_42628, h_step_hyp_41456, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [convex_measure_eq_lem_7132 hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [convex_measure_eq_lem_7132 hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := tensorLiouvilleDef_118 s hs
  obtain ⟨t', ht'⟩ := coreArithmeticDef_2608 t ht
  rw [combinatorics_graph_eq_lem_5412 h_step_hyp_42628 hs, combinatorics_graph_eq_lem_5412 h_step_hyp_41456 ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h

def IsCombinatoricsGraphLtPred14 (a : ℝ) (x : ConvexMeasureNs406 N) : ConvexMeasureNs406 N := core_arithmetic_prop_lem_2 fun t => x (t + a)

theorem convex_measure_eq_lem_5072 (h : x.ConvexMeasureNs1992 I) {a : ℝ} (ha : 0 ≤ a) : (IsCombinatoricsGraphLtPred14 a x).Chain2 ∧ (IsCombinatoricsGraphLtPred14 a x).ConvexMeasureNs1992 I := by
  refine convex_measure_prop_of_mono_lem_2 (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t - a, by simpa using ht⟩

omit [DecidableEq N] in
theorem convex_measure_le_lem_1292 (Y : ConvexMeasureNs106 N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (ConvexMeasureNs406.F Y).tensorLiouvilleDef_6 a t = if t ≤ a then Y else ⊤ := by
  simp only [ConvexMeasureNs406.tensorLiouvilleDef_6, ConvexMeasureNs406.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]

theorem convex_measure_eq_lem_4386 (h : x.ConvexMeasureNs1992 I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (InjSurjStruct I x r) = sSup (InjSurjStruct I ((ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a) r) + sSup (InjSurjStruct I (IsCombinatoricsGraphLtPred14 a x) r) := by
  have abs_ne_lem_12 : ∀ t, t ∈ InjSurjStruct I (IsCombinatoricsGraphLtPred14 a x) r ↔ 0 < t ∧ r ≤ artinGaloisDef_934 I (x (t + a)) := fun t =>
    and_congr_right fun ht => by rw [IsCombinatoricsGraphLtPred14, mono_exists_lem _ ht]
  have h_mem_hyp_1400 : ∀ t, t ∈ InjSurjStruct I ((ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ artinGaloisDef_934 I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [convex_measure_le_lem_1292 _ ha ht]
    split_ifs with core_arithmetic_prop_lem_2528
    · simp [core_arithmetic_prop_lem_2528]
    · simp [core_arithmetic_prop_lem_2528, combinatorics_graph_eq_zero_lem_530, hr]
  rcases le_or_gt r (artinGaloisDef_934 I (x a)) with hle | hgt
  · have head : InjSurjStruct I ((ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a) r = Set.Ioc 0 a := by
      ext t; simp [h_mem_hyp_1400, hle]
    have ha' : a ∈ InjSurjStruct I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with core_arithmetic_prop_lem_2528 | core_arithmetic_prop_lem_2528
      · linarith [convex_measure_le_lem_3556 (I := I) (x := IsCombinatoricsGraphLtPred14 a x) r]
      · have : t - a ∈ InjSurjStruct I (IsCombinatoricsGraphLtPred14 a x) r := (abs_ne_lem_12 _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (convex_measure_eq_lem_2934 (convex_measure_eq_lem_5072 h ha.le).2 hr) this]
    · have bdd := convex_measure_eq_lem_2934 h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [abs_ne_lem_12] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small : ∀ t, 0 < t → artinGaloisDef_934 I (x t) < r := fun t ht => by
      rcases le_or_gt t a with core_arithmetic_prop_lem_2528 | core_arithmetic_prop_lem_2528
      · rwa [first t ht core_arithmetic_prop_lem_2528]
      · exact (combinatorics_graph_eq_zero_lem_470 I (h.mono core_arithmetic_prop_lem_2528.le)).trans_lt hgt
    have e₁ : InjSurjStruct I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂ : InjSurjStruct I ((ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((h_mem_hyp_1400 t).1 ht).2
    have e₃ : InjSurjStruct I (IsCombinatoricsGraphLtPred14 a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t + a) (by linarith [ht.1])).not_ge ((abs_ne_lem_12 t).1 ht).2
    simp [e₁, e₂, e₃]

theorem convex_measure_eq_lem_5076 (m : ConvexMeasureNs2058 N) (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (ConvexMeasureNs406.F (x a))) ⊞₂ m.F (IsCombinatoricsGraphLtPred14 a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  have head : ((ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a).Chain2 := convex_measure_eq_lem_2768.scale (convex_measure_lt_lem_286 hY) ha'
  have h_eq_hyp_2160 := (convex_measure_eq_lem_6660 hY).tensorLiouvilleDef_6 ha'
  obtain ⟨tail, h_step_hyp_10202⟩ := convex_measure_eq_lem_5072 h ha'.le
  have v₀ : ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁ : ∀ t, 0 < t → ∃ s, (ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a t = x s := fun t ht => by
    rw [convex_measure_le_lem_1292 _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂ : ∀ t, 0 < t → ∃ s, IsCombinatoricsGraphLtPred14 a x t = x s := fun t ht => ⟨t + a, mono_exists_lem _ ht⟩
  rw [← ((ConvexMeasureNs454.core_arithmetic_eq_lem_24 m.mass convex_measure_eq_lem_2768 m.normal).2.1 _ (convex_measure_lt_lem_286 hY)).2.2.2 a ha.ne']
  refine convex_measure_eq_lem_6904 m hx head tail (convex_measure_prop_of_mono_lem_4 h.mono hx head h h_eq_hyp_2160 v₀ v₁)
    (convex_measure_prop_of_mono_lem_4 h.mono hx tail h h_step_hyp_10202 v₀ v₂)
    (convex_measure_prop_of_mono_lem_4 h.mono head tail h_eq_hyp_2160 h_step_hyp_10202 v₁ v₂) fun r hr => ?_
  rw [zmod_eq_lem_874 hx h hr, zmod_eq_lem_874 head h_eq_hyp_2160 hr, zmod_eq_lem_874 tail h_step_hyp_10202 hr, convex_measure_eq_lem_4386 h ha' first hr]

end PlacedTensorLiouville.CombinatoricsGraphNs280
