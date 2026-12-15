module

public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraph2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs280AbelianHeightsEq

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs280
open ConvexMeasureNs406 ComplexAnalyticNs196
set_option warn.classDefReducibility false

section General
variable {N N' : Type} [ConvexMeasureTypeclass N] [DecidableEq N] [ConvexMeasureTypeclass N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : ConvexMeasureNs406 N} {A A' : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N}

def monoDef (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (x : ConvexMeasureNs406 N) : ConvexMeasureNs406 N' := core_arithmetic_prop_lem_2 fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem matrix_le_lem_8 (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) : Monotone (Setoid.comap A : ConvexMeasureNs106 N → ConvexMeasureNs106 N') :=
  fun _ _ h _ _ e => h e

omit [DecidableEq N] in
theorem convex_measure_prop_lem_1408 (h : x.ConvexMeasureNs1992 I) (hA : coreArithmeticDef_826 J ≤ Setoid.comap A (coreArithmeticDef_826 I)) :
    (monoDef A x).Chain2 ∧ (monoDef A x).ConvexMeasureNs1992 J := by
  refine convex_measure_prop_of_mono_lem_2 ((matrix_le_lem_8 A).comp h.mono) ?_ (fun t => ?_) (h.high.imp fun t ht => ?_)
    fun t ht => hA.trans (matrix_le_lem_8 A (h.pos t ht))
  · have := h.finite.image (Setoid.comap A)
    rwa [← Set.range_comp] at this
  · obtain ⟨ε, hε, e⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [e s hs]⟩
  · rw [ht]; rfl

theorem combinatorics_graph_eq_lem_4112 (I : Finset N) (b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N))) :
    (fun n : I => extend_2 I b n) = b := funext fun n => dite_eq_left n.2

theorem convex_measure_iff_lem_154 {ω : ConvexMeasureStruct2 N} {b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N))} :
    coreArithmeticDef_826 I ω (extend_2 I b) ↔ (fun n : I => ω n) = b := by
  rw [coreArithmeticDef_826, Setoid.ker_def, combinatorics_graph_eq_lem_4112]

theorem combinatorics_graph_eq_lem_6248 (I : Finset N) (ω : ConvexMeasureStruct2 N) : coreArithmeticDef_826 I ω (extend_2 I fun n => ω n) :=
  convex_measure_iff_lem_154.2 rfl

omit [DecidableEq N] in
theorem convex_measure_eq_lem_2296 (J : Finset N') (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (Y : ConvexMeasureNs106 N) :
    artinGaloisDef_934 J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (extend_2 J a)) := by
  rw [combinatorics_graph_eq_lem_270]
  exact convex_measure_eq_lem_5230 fun a b => Quotient.eq.trans (Quotient.eq (r := Setoid.comap A Y)).symm

omit [DecidableEq N] in
theorem convex_measure_eq_lem_1428 (J : Finset N') (A A' : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (Y : ConvexMeasureNs106 N) :
    artinGaloisDef_934 J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - artinGaloisDef_934 J (Setoid.comap A' Y) =
      IsConvexMeasureLePred86 (fun a => Quotient.mk Y (A (extend_2 J a))) fun a => Quotient.mk Y (A' (extend_2 J a)) := by
  rw [IsConvexMeasureLePred86, convex_measure_eq_lem_2296 J A', combinatorics_graph_eq_lem_270]
  congr 1
  refine convex_measure_eq_lem_5230 fun a b => ?_
  rw [Prod.mk.injEq, Quotient.eq, Quotient.eq, Quotient.eq]
  rfl

theorem convex_measure_exists_lem_18 (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (Y : ConvexMeasureNs106 N), Y.ArtinGaloisNs2186 I → convexMeasureDef_588 J (fun ω => ¬ coreArithmeticDef_826 I (A ω) (A' ω)) ≤ δ →
      abelian_heights_eq_lem_3072 J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := CombinatoricsGraphStruct20 (Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : N))))
    (show 0 < (ε / 2) ^ 2 by positivity)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have det_eq_lem_278 : ∀ A A' : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N, convexMeasureDef_588 J (fun ω => ¬ coreArithmeticDef_826 I (A ω) (A' ω)) ≤ δ →
      √(artinGaloisDef_934 J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - artinGaloisDef_934 J (Setoid.comap A' Y)) ≤ ε / 2 := by
    intro A A' hp
    rw [Real.sqrt_le_iff, convex_measure_eq_lem_1428]
    refine ⟨by positivity, h _ _ (Finset.univ.image fun b => Quotient.mk Y (extend_2 I b)) Finset.card_image_le
      (fun a => Finset.mem_image.2 ⟨_, Finset.mem_univ _, (Quotient.sound (hY (combinatorics_graph_eq_lem_6248 I _))).symm⟩)
      ((convex_measure_iff_lem_124 fun a ne e => ne (Quotient.sound (hY e))).trans hp)⟩
  have h₁ := det_eq_lem_278 A A' hp
  have h₂ := det_eq_lem_278 A' A ((convex_measure_iff_lem_124 fun a ne e => ne ((coreArithmeticDef_826 I).symm e)).trans hp)
  rw [inf_comm] at h₂
  rw [abelian_heights_eq_lem_3072]
  linarith

theorem convex_measure_exists_lem_392 (m : ConvexMeasureNs2058 N') (h : x.ConvexMeasureNs1992 I) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N), coreArithmeticDef_826 J ≤ Setoid.comap A (coreArithmeticDef_826 I) → coreArithmeticDef_826 J ≤ Setoid.comap A' (coreArithmeticDef_826 I) →
      convexMeasureDef_588 J (fun ω => ¬ coreArithmeticDef_826 I (A ω) (A' ω)) ≤ δ → dist (m.F (monoDef A x)) (m.F (monoDef A' x)) ≤ ε := by
  obtain ⟨T, hT⟩ := h.high
  have pos : 0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, close⟩ := convex_measure_exists_lem_18 (N' := N') I (div_pos hε pos)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  rw [← mul_div_cancel₀ ε pos.ne']
  refine convex_measure_le_lem_42 m (convex_measure_prop_lem_1408 h hA).1 (convex_measure_prop_lem_1408 h hA').1 (convex_measure_prop_lem_1408 h hA).2 (convex_measure_prop_lem_1408 h hA').2
    pos.le (fun t ht => ?_) fun t ht => ?_
  · have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h.mono ((le_max_left _ _).trans ht.le)))
    rw [monoDef, monoDef, mono_exists_lem _ (pos.trans ht), mono_exists_lem _ (pos.trans ht), this]
    rfl
  · rw [monoDef, monoDef, mono_exists_lem _ ht, mono_exists_lem _ ht]
    exact close J A A' _ (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem convex_measure_eq_lem_7282 (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (g : Equiv.Perm (ConvexMeasureStruct2 N')) (x : ConvexMeasureNs406 N) :
    (monoDef A x).move g = monoDef (A ∘ g.symm) x := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp only [ConvexMeasureNs406.move, monoDef, core_arithmetic_prop_lem_2, ht, ite_true]
    exact (CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).map_bot
  · rw [ConvexMeasureNs406.move, monoDef, monoDef, mono_exists_lem _ ht, mono_exists_lem _ ht]; rfl

theorem log_card_le_lem_120 (J : Finset N') (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) {Y : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I) :
    artinGaloisDef_934 J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : N)))) := by
  rw [convex_measure_eq_lem_2296]
  refine (convex_measure_iff_lem_152 (Z := fun a (n : I) => A (extend_2 J a) n) fun a b e => Quotient.sound (hY e)).trans ?_
  exact log_card_sum_le_lem_20 _

theorem integral_eq_lem_144 (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) {x' : ConvexMeasureNs406 N} (hx' : x'.Chain2) (h' : x'.ConvexMeasureNs1992 I) {L : ℝ}
    (hL : ∀ t, 0 < t → artinGaloisDef_934 I (x t) ≤ L) :
    integralDef_18 I x x' = ∫ r in Set.Ioc 0 L, sSup (InjSurjStruct I x r) * sSup (InjSurjStruct I x' r) := by
  have off : ∀ L : ℝ, (∀ t, 0 < t → artinGaloisDef_934 I (x t) ≤ L) →
      ∫ r in Set.Ioi 0, sSup (InjSurjStruct I x r) * sSup (InjSurjStruct I x' r) =
        ∫ r in Set.Ioc 0 L, sSup (InjSurjStruct I x r) * sSup (InjSurjStruct I x' r) := fun L hL => by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun r hr => ?_
    have lt : L < r := not_le.1 fun le => hr.2 ⟨hr.1, le⟩
    have : InjSurjStruct I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ((hL t ht.1).trans_lt lt).not_ge ht.2
    simp [this]
  rw [← off L hL, off _ fun t ht => combinatorics_graph_eq_zero_lem_470 I (h.pos t ht), integralDef_18,
    intervalIntegral.integral_of_le (log_le_lem_810 _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [zmod_eq_lem_874 hx h hr.1, zmod_eq_lem_874 hx' h' hr.1]

theorem mono_le_lem_78 (h : x.ConvexMeasureNs1992 I) : AntitoneOn (fun r => sSup (InjSurjStruct I x r)) (Set.Ioi 0) :=
  fun r hr _ _ le => Real.sSup_le
    (fun _ ht => le_csSup (convex_measure_eq_lem_2934 h hr) ⟨ht.1, le.trans ht.2⟩) (convex_measure_le_lem_3556 r)

theorem convex_measure_le_of_mono_lem_4 (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (InjSurjStruct I x r) ≤ T := Real.sSup_le (fun _ ht => convex_measure_le_of_mono_lem_2 h hT hr ht) h₀

theorem abs_eq_of_sum_lem_8 (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (hA' : coreArithmeticDef_826 J ≤ Setoid.comap A' (coreArithmeticDef_826 I)) :
    ∃ h, Renaming h J ∧ convexMeasureDef_588 J (fun ω => ¬ coreArithmeticDef_826 I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N)), |card_abs_prod_le_lem (fun a => (fun n : I => A (extend_2 J a) n) = b) -
        card_abs_prod_le_lem fun a => (fun n : I => A' (extend_2 J a) n) = b| := by
  obtain ⟨e, he⟩ := abs_sum_ne_lem_2 (fun a (n : I) => A (extend_2 J a) n) fun a (n : I) => A' (extend_2 J a) n
  obtain ⟨h, core_arithmetic_eq_lem_22754, hh⟩ := combinatorics_graph_eq_of_disjoint_lem_38 J e
  have key : ∀ a, ¬ coreArithmeticDef_826 I (A (extend_2 J a)) (A' (h (extend_2 J a))) →
      (fun n : I => A' (extend_2 J (e a)) n) ≠ fun n : I => A (extend_2 J a) n := fun a ne eq => by
    have h₁ : coreArithmeticDef_826 J (h (extend_2 J a)) (extend_2 J (e a)) :=
      convex_measure_iff_lem_154.2 (funext fun n => by rw [hh, combinatorics_graph_eq_lem_4112])
    have h₂ : coreArithmeticDef_826 I (A' (extend_2 J (e a))) (A (extend_2 J a)) := eq
    exact ne ((coreArithmeticDef_826 I).symm ((coreArithmeticDef_826 I).trans (hA' h₁) h₂))
  exact ⟨h⁻¹, core_arithmetic_eq_lem_22754.core_arithmetic_eq_lem_90, (convex_measure_iff_lem_124 key).trans he⟩
end General

variable {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}

theorem sum_lt_lem_6 (k : ℕ) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : x.pull k = monoDef (CombinatoricsGraphNs16.approx k) x := rfl

theorem disjoint_eq_lem_54 (k : ℕ) (h : x.ConvexMeasureNs1992 I) : (x.pull k).Chain2 ∧ (x.pull k).ConvexMeasureNs1992 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) :=
  convex_measure_prop_lem_1408 h (combinatorics_graph_le_lem_500 subset_rfl)

theorem tendsto_card_eq_lem (I : Finset CombinatoricsGraphNs16) (b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) :
    Tendsto (fun k => card_abs_prod_le_lem fun a => (fun n : I => CombinatoricsGraphNs16.approx k (extend_2 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) a) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))))) :=
  (tendsto_card_eq_lem_6 I (extend_2 I b)).congr fun _ => convex_measure_eq_zero_lem_322 fun _ => convex_measure_iff_lem_154

theorem tendsto_card_eq_lem_2 {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} (hg : Renaming g I)
    (b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) :
    Tendsto (fun k => card_abs_prod_le_lem fun a => (fun n : I => g.symm (CombinatoricsGraphNs16.approx k (extend_2 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) a)) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))))) := by
  refine (tendsto_card_eq_lem_6 I (g (extend_2 I b))).congr fun k => convex_measure_eq_zero_lem_322 fun a => .trans ?_ convex_measure_iff_lem_154
  exact ⟨fun e => by simpa using hg.core_arithmetic_eq_lem_90.2 _ _ e, fun e => by simpa using hg.2 _ _ e⟩

theorem tendsto_eq_lem_18 {Y : ConvexMeasureNs106 CombinatoricsGraphNs16} (hY : Y.ArtinGaloisNs2186 I) :
    Tendsto (fun k => artinGaloisDef_934 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (Setoid.comap (CombinatoricsGraphNs16.approx k) Y)) atTop (𝓝 (artinGaloisDef_934 I Y)) := by
  rw [combinatorics_graph_eq_lem_270 I Y]
  refine (tendsto_eq_of_prime_zmod_lem _ (tendsto_card_eq_lem I) fun b => Quotient.mk Y (extend_2 I b)).congr fun k => ?_
  rw [convex_measure_eq_lem_2296]
  congr 1
  exact funext fun a => (Quotient.sound (hY (combinatorics_graph_eq_lem_6248 I _))).symm

theorem convex_measure_eventually_lem_48 (h : x.ConvexMeasureNs1992 I) {r : ℝ} (hr : r ∉ artinGaloisDef_934 I '' Set.range x) :
    ∀ᶠ k in atTop, InjSurjStruct (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) r = InjSurjStruct I x r := by
  have : ∀ Y ∈ Set.range x, ∀ᶠ k in atTop, ConvexMeasureNs106.ArtinGaloisNs2186 Y I →
      (r ≤ artinGaloisDef_934 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (Setoid.comap (CombinatoricsGraphNs16.approx k) Y) ↔ r ≤ artinGaloisDef_934 I Y) := fun Y hY => by
    by_cases on : ConvexMeasureNs106.ArtinGaloisNs2186 Y I
    · rcases lt_or_gt_of_ne (show r ≠ artinGaloisDef_934 I Y from fun e => hr ⟨Y, hY, e.symm⟩) with lt | gt
      · exact ((tendsto_eq_lem_18 on).eventually_const_lt lt).mono fun k hk _ => iff_of_true hk.le lt.le
      · exact ((tendsto_eq_lem_18 on).eventually_lt_const gt).mono fun k hk _ =>
          iff_of_false hk.not_ge gt.not_ge
    · exact .of_forall fun k val_fld_6358 => absurd val_fld_6358 on
  refine ((eventually_all_finite h.finite).2 this).mono fun k hk => Set.ext fun t => ?_
  refine and_congr_right fun ht => ?_
  rw [sum_lt_lem_6, monoDef, mono_exists_lem _ ht]
  exact hk _ ⟨t, rfl⟩ (h.pos t ht)

theorem matrix_linear_exists_lem_8 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨t, ht⟩ := h.high
  obtain ⟨t', ht'⟩ := h'.high
  refine ⟨max 1 (max t t'), lt_max_of_lt_left one_pos, top_le_iff.1 (ht.ge.trans (h.mono ?_)),
    top_le_iff.1 (ht'.ge.trans (h'.mono ?_))⟩ <;> simp

theorem tendsto_eq_lem_52 (hx : x.Chain2) (hx' : x'.Chain2) (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) :
    Tendsto (fun k => integralDef_18 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (integralDef_18 I x x')) := by
  set L := Real.log (Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))))
  obtain ⟨T, hT, top, top'⟩ := matrix_linear_exists_lem_8 h h'
  have bound : ∀ {y : ConvexMeasureNs406 CombinatoricsGraphNs16}, y.ConvexMeasureNs1992 I → y T = ⊤ → ∀ k r, 0 < r →
      |sSup (InjSurjStruct (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (y.pull k) r)| ≤ T := fun hy e k r hr => by
    rw [abs_of_nonneg (convex_measure_le_lem_3556 r)]
    exact convex_measure_le_of_mono_lem_4 (disjoint_eq_lem_54 k hy).2.mono hT.le (by rw [sum_lt_lem_6, monoDef, mono_exists_lem _ hT, e]; rfl) hr
  have measurable_exp_eq_of_cont_lem_2 : ∀ {y : ConvexMeasureNs406 CombinatoricsGraphNs16}, y.ConvexMeasureNs1992 I → ∀ k, AEStronglyMeasurable
      (fun r => sSup (InjSurjStruct (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (y.pull k) r)) (volume.restrict (Set.Ioc 0 L)) := fun hy k =>
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((mono_le_lem_78 (disjoint_eq_lem_54 k hy).2).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
  rw [integral_eq_lem_144 (L := L) hx h hx' h' fun t ht => log_card_le_lem_120 I id (h.pos t ht)]
  simp only [fun k => integral_eq_lem_144 (L := L) (disjoint_eq_lem_54 k h).1 (disjoint_eq_lem_54 k h).2 (disjoint_eq_lem_54 k h').1
    (disjoint_eq_lem_54 k h').2 fun t ht => by rw [sum_lt_lem_6, monoDef, mono_exists_lem _ ht]; exact log_card_le_lem_120 _ _ (h.pos t ht)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T) (fun k => (measurable_exp_eq_of_cont_lem_2 h k).mul (measurable_exp_eq_of_cont_lem_2 h' k))
    (integrableOn_const (by simp)) (fun k => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bound h top k r hr.1) (bound h' top' k r hr.1) (abs_nonneg _) hT.le
  · have null := ((h.finite.image (artinGaloisDef_934 I)).union (h'.finite.image (artinGaloisDef_934 I))).countable.ae_notMem
      (volume.restrict (Set.Ioc 0 L))
    refine null.mono fun r hr => tendsto_const_nhds.congr' ?_
    rw [Set.mem_union, not_or] at hr
    filter_upwards [convex_measure_eventually_lem_48 h hr.1, convex_measure_eventually_lem_48 h' hr.2] with k e e'
    rw [e, e']

theorem tendsto_eq_lem_382 {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (ConvexMeasureStruct2 matrixDef_658), (∀ k, Renaming (h k) (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I)) ∧
      Tendsto (fun k => convexMeasureDef_588 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) fun ω =>
        ¬ coreArithmeticDef_826 I (g.symm (CombinatoricsGraphNs16.approx k ω)) (CombinatoricsGraphNs16.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h core_arithmetic_eq_lem_22754 le using fun k => abs_eq_of_sum_lem_8 (g.symm ∘ CombinatoricsGraphNs16.approx k)
    (combinatorics_graph_le_lem_500 (k := k) (I := I) subset_rfl)
  have lim := tendsto_finsetSum Finset.univ fun b _ =>
    ((tendsto_card_eq_lem_2 hg b).sub (tendsto_card_eq_lem I b)).abs
  rw [sub_self, abs_zero, Finset.sum_const_zero] at lim
  exact ⟨h, core_arithmetic_eq_lem_22754, squeeze_zero (fun k => convex_measure_le_lem_3616 _) le lim⟩

end PlacedTensorLiouville.CombinatoricsGraphNs280
