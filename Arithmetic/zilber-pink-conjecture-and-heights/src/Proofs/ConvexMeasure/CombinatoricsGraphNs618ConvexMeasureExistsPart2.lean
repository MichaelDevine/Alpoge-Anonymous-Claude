module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
public import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureIffPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_exists_lem_372 {Λ : Type*} [CoreArithmeticExtendNs4 Λ] (x : FilteredRingGrading Λ) (a b : ℝ) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, x.schemes_curves_eq_lem_2 {c} = 0 := by
  have coeff_ne_zero_of_val_lem : MeasureTheory.volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨c, hc, hc'⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae coeff_ne_zero_of_val_lem
    (MeasureTheory.ae_restrict_of_ae (FilteredRingGrading.ConvexMeasureNs186.abs_eq_zero_lem_200 x))
  exact ⟨c, hc, hc'⟩

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def IsConvexMeasureEqPred118 (S : h.W.M.Sub Unit) : Prop := ∀ g : SchemesCurvesNs400 CombinatoricsGraphNs16, (h.W.act.hom g).app Unit S = S

structure SumStruct100 (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop where
  fixed : ∀ j, h.IsConvexMeasureEqPred118 (A j)
  ne_bot : ∀ j, A j ≠ ⊥
  sum : ∀ T : h.W.M.Sub Unit, ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (T ⊓ A j) = ConvexMeasureNs826.matrixLinearDef_900 T
  lin_indep_submodule_disjoint_exists_lem : ∀ i j, i ≠ j → A i ⊓ A j = ⊥
  atom : ∀ S, h.IsConvexMeasureEqPred118 S → ∀ j, A j ⊓ S = ⊥ ∨ A j ⊓ S = A j

theorem convex_measure_eq_lem_1086 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) :
    (h.W.act.hom g).app Unit ⊤ = ⊤ ∧ (h.W.act.hom g).app Unit ⊥ = ⊥ := by
  have e : ∀ a, (h.W.act.hom g).app Unit ((0 : h.W.M.F).step a) = (0 : h.W.M.F).step a := fun a => by
    rw [← ConvexMeasureNs210.convex_measure_eq_lem_2926, ConvexMeasureNs210.convex_measure_eq_zero_lem_490]
  have e0 := e 0
  have e1 := e 1
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, if_pos le_rfl] at e0
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, if_neg (by norm_num)] at e1
  exact ⟨e0, e1⟩

theorem convex_measure_eq_lem_4486 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (S : h.W.M.Sub Unit) :
    g • (FilteredRingGrading.propIndicator S : h.W.M.F) = FilteredRingGrading.propIndicator ((h.W.act.hom g).app Unit S) := by
  obtain ⟨ht, hb⟩ := h.convex_measure_eq_lem_1086 g
  apply FilteredRingGrading.ext
  funext a
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_2926]
  by_cases h0 : a ≤ 0
  · rw [FilteredRingGrading.convex_measure_le_lem_3596 _ h0, FilteredRingGrading.convex_measure_le_lem_3596 _ h0, ht]
  · by_cases h1 : a ≤ 1
    · rw [FilteredRingGrading.convex_measure_lt_lem_182 _ (lt_of_not_ge h0) h1, FilteredRingGrading.convex_measure_lt_lem_182 _ (lt_of_not_ge h0) h1]
    · rw [FilteredRingGrading.convex_measure_eq_lem_5914 _ (lt_of_not_ge h1), FilteredRingGrading.convex_measure_eq_lem_5914 _ (lt_of_not_ge h1), hb]

theorem convex_measure_iff_lem_184 (S : h.W.M.Sub Unit) : h.IsConvexMeasureEqPred118 S ↔ ConvexMeasureConeNs18 (FilteredRingGrading.propIndicator S : h.W.M.F) := by
  constructor
  · intro hS g
    rw [h.convex_measure_eq_lem_4486, hS g]
  · intro hS g
    have e := congrArg (fun y : h.W.M.F => y.step 1) ((h.convex_measure_eq_lem_4486 g S).symm.trans (hS g))
    simpa only [FilteredRingGrading.convex_measure_lt_lem_182 _ one_pos le_rfl] using e

theorem convex_measure_eq_lem_3300 (p : h.W.M.F) (hp : ConvexMeasureConeNs18 p) (a : ℝ) : h.IsConvexMeasureEqPred118 (p.step a) := fun g => by
  rw [← ConvexMeasureNs210.convex_measure_eq_lem_2926, ← ConvexMeasureNs210.convex_measure_eq_lem_14, hp g]

theorem convex_measure_prop_lem_460 {S T : h.W.M.Sub Unit} (hS : h.IsConvexMeasureEqPred118 S) (hT : h.IsConvexMeasureEqPred118 T) :
    h.IsConvexMeasureEqPred118 (S ⊓ T) := fun g => by
  have k : ConvexMeasureNs826.ConvexMeasureNs748 (h.W.act.hom g) := h.W.prop_fld_1460 g
  have e := k.convex_measure_eq_lem_398 (ι := Unit) (fun b : Bool => cond b S T)
  rw [iInf_bool_eq, iInf_bool_eq] at e
  simpa [hS g, hT g] using e

theorem card_le_lem_622 : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : h.W.M.Sub Unit) = 1 := by
  rw [ConvexMeasureNs826.card_eq_lem_38, h.W.mass, Fintype.card_unit]; norm_num

theorem convex_measure_le_lem_2630 (S : h.W.M.Sub Unit) : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 S := by
  have := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (bot_le : (⊥ : h.W.M.Sub Unit) ≤ S)
  rwa [ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at this

theorem convex_measure_lt_lem_236 (S : h.W.M.Sub Unit) (h0 : S ≠ ⊥) : 0 < ConvexMeasureNs826.matrixLinearDef_900 S := by
  have := ConvexMeasureNs826.tendsto_mono_exists_lem_2 (bot_lt_iff_ne_bot.2 h0)
  rwa [ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at this

theorem convex_measure_le_lem_3102 (S : h.W.M.Sub Unit) (y : h.W.M.F) (hy : ∀ a ≤ 0, y.step a = ⊤) :
    0 ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) y := by
  rw [FilteredRingGrading.integral_le_lem_134]
  apply MeasureTheory.integral_nonneg
  intro a
  simp only [Pi.zero_apply]
  by_cases ha : a ≤ 0
  · simp only [hy a ha, inf_top_eq, if_pos ha, sub_self, le_refl]
  · rw [if_neg ha, sub_zero, ConvexMeasureNs826.convex_measure_eq_lem_1920]
    exact h.convex_measure_le_lem_2630 _

theorem card_le_lem_248 (S : h.W.M.Sub Unit) (hS : h.IsConvexMeasureEqPred118 S) (h0 : S ≠ ⊥) :
    1 / (Fintype.card h.D : ℝ) ≤ ConvexMeasureNs826.matrixLinearDef_900 S := by
  have hp : ConvexMeasureConeNs18 (FilteredRingGrading.propIndicator S : h.W.M.F) := (h.convex_measure_iff_lem_184 S).1 hS
  have e := h.card_eq_of_sum_lem_2 (FilteredRingGrading.propIndicator S) hp (FilteredRingGrading.propIndicator S)
  rw [finsum_eq_sum_of_fintype, FilteredRingGrading.convex_measure_eq_lem_3758, ConvexMeasureNs826.convex_measure_eq_lem_1920] at e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (h.artin_galois_prop_lem_2248 σ (FilteredRingGrading.propIndicator S)) :=
    fun σ _ => h.convex_measure_le_lem_3102 S _ fun a ha => by
      rw [artin_galois_prop_lem_2248, FilteredRingGrading.convex_measure_eq_lem_466, FilteredRingGrading.convex_measure_le_lem_3596 _ ha]; exact h.artin_galois_eq_lem_9614 σ
  have h1 : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (h.artin_galois_prop_lem_2248 1 (FilteredRingGrading.propIndicator S)) = ConvexMeasureNs826.matrixLinearDef_900 S := by
    rw [(h.artin_galois_eq_lem_8520 1 1 _).2, FilteredRingGrading.convex_measure_eq_lem_1918, inf_idem, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  have hle := Finset.single_le_sum hnn (Finset.mem_univ (1 : L ≃ₐ[ℚ] L))
  rw [h1, e] at hle
  have hpos := h.convex_measure_lt_lem_236 S h0
  have h2 : 1 ≤ (Fintype.card h.D : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hc : (0 : ℝ) < Fintype.card h.D := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact (div_le_iff₀' hc).2 h2

theorem convex_measure_eq_lem_6706 (S : h.W.M.Sub Unit) (hS : h.IsConvexMeasureEqPred118 S) :
    ∃ S', h.IsConvexMeasureEqPred118 S' ∧ S ⊓ S' = ⊥ ∧ ∀ T : h.W.M.Sub Unit, T = (T ⊓ S) ⊔ (T ⊓ S') := by
  have hp : ConvexMeasureConeNs18 (FilteredRingGrading.propIndicator S : h.W.M.F) := (h.convex_measure_iff_lem_184 S).1 hS
  obtain ⟨p', hp', h_eq_hyp_3362, hsum⟩ := h.linear_recurrence_eq_zero_of_matrix_det_lem _ hp
  obtain ⟨a, ⟨ha0, polynomial_rings_lt_lem_106⟩, hla⟩ := convex_measure_exists_lem_372 (FilteredRingGrading.propIndicator S : h.W.M.F) 0 1 one_pos
  have core_arithmetic_exists_lem_630 : (FilteredRingGrading.propIndicator S : h.W.M.F).step a = S := FilteredRingGrading.convex_measure_lt_lem_182 _ ha0 polynomial_rings_lt_lem_106.le
  refine ⟨p'.step (-a), h.convex_measure_eq_lem_3300 p' hp' _, ?_, fun T => ?_⟩
  · have hc := h_eq_hyp_3362.convex_measure_prop_lem_14 hla
    rw [core_arithmetic_exists_lem_630] at hc
    exact hc.inf_eq_bot
  · have hk : FilteredRingGrading.ConvexMeasureShiftNs2 (FilteredRingGrading.propIndicator S) p' T := hsum (FilteredRingGrading.propIndicator T)
    have e := (h_eq_hyp_3362.convex_measure_iff_lem_22 T).1 hk a hla
    rwa [core_arithmetic_exists_lem_630] at e


def IsCardSumNePred (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop :=
  (∀ j, h.IsConvexMeasureEqPred118 (A j)) ∧ (∀ j, A j ≠ ⊥) ∧ (∀ T : h.W.M.Sub Unit, ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (T ⊓ A j) = ConvexMeasureNs826.matrixLinearDef_900 T) ∧
    ∀ i j, i ≠ j → A i ⊓ A j = ⊥

theorem card_le_lem_188 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsCardSumNePred k A) : k ≤ Fintype.card h.D := by
  obtain ⟨hf, hb, hs, -⟩ := hA
  have e := hs ⊤
  simp only [top_inf_eq] at e
  rw [h.card_le_lem_622] at e
  have hle : ∑ _j : Fin k, (1 / (Fintype.card h.D : ℝ)) ≤ ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (A j) :=
    Finset.sum_le_sum fun j _ => h.card_le_lem_248 _ (hf j) (hb j)
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  rw [mul_one_div, div_le_one hd] at hle
  exact_mod_cast hle

theorem convex_measure_prop_lem_44 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsCardSumNePred k A) (j : Fin k)
    (S : h.W.M.Sub Unit) (hS : h.IsConvexMeasureEqPred118 S) (h1 : A j ⊓ S ≠ ⊥) (h2 : A j ⊓ S ≠ A j) :
    ∃ B : Fin (k + 1) → h.W.M.Sub Unit, h.IsCardSumNePred (k + 1) B := by
  classical
  obtain ⟨hf, hb, hs, hd⟩ := hA
  obtain ⟨S', hS', h_step_hyp_31768, hsplit⟩ := h.convex_measure_eq_lem_6706 S hS
  have hle : ∀ i, Function.update A j (A j ⊓ S) i ≤ A i := fun i => by
    by_cases hi : i = j
    · subst hi; rw [Function.update_self]; exact inf_le_left
    · rw [Function.update_of_ne hi]
  have hlg : ∀ T : h.W.M.Sub Unit,
      ConvexMeasureNs826.matrixLinearDef_900 (T ⊓ A j) = ConvexMeasureNs826.matrixLinearDef_900 (T ⊓ (A j ⊓ S)) + ConvexMeasureNs826.matrixLinearDef_900 (T ⊓ (A j ⊓ S')) := by
    intro T
    have e := hsplit (T ⊓ A j)
    have hbot : (T ⊓ A j ⊓ S) ⊓ (T ⊓ A j ⊓ S') = ⊥ :=
      eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) h_step_hyp_31768.le)
    have m := ConvexMeasureNs826.convex_measure_eq_lem_6674 (T ⊓ A j ⊓ S) (T ⊓ A j ⊓ S')
    rw [← e, hbot, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero] at m
    rw [m, inf_assoc, inf_assoc]
  have key : ∀ i, (A j ⊓ S') ⊓ Function.update A j (A j ⊓ S) i = ⊥ := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      refine eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) ?_)
      rw [inf_comm]; exact h_step_hyp_31768.le
    · exact eq_bot_iff.2 (le_trans (inf_le_inf inf_le_left (hle i)) (hd j i (Ne.symm hi)).le)
  refine ⟨Fin.cons (A j ⊓ S') (Function.update A j (A j ⊓ S)), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero] using h.convex_measure_prop_lem_460 (hf j) hS'
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h.convex_measure_prop_lem_460 (hf i) hS
      · rw [Function.update_of_ne hi]; exact hf i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      intro e
      have e' := hsplit (A j)
      rw [e, sup_bot_eq] at e'
      exact h2 e'.symm
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hi]; exact hb i
  · intro T
    have e1 : ∑ i, ConvexMeasureNs826.matrixLinearDef_900 (T ⊓ Function.update A j (A j ⊓ S) i) =
        ConvexMeasureNs826.matrixLinearDef_900 (T ⊓ (A j ⊓ S)) + ∑ i ∈ Finset.univ.erase j, ConvexMeasureNs826.matrixLinearDef_900 (T ⊓ A i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have e2 := hs T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hlg T] at e2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [e1]
    linarith
  · intro i i' hii'
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => exact absurd rfl hii'
      | succ i' => simpa only [Fin.cons_zero, Fin.cons_succ] using key i'
    | succ i =>
      induction i' using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ, inf_comm] using key i
      | succ i' =>
        simp only [Fin.cons_succ]
        have coeff_ne_zero_of_val_lem : i ≠ i' := fun e => hii' (by rw [e])
        exact eq_bot_iff.2 (le_trans (inf_le_inf (hle i) (hle i')) (hd i i' coeff_ne_zero_of_val_lem).le)

theorem card_le_lem_54 : ∃ k ≤ Fintype.card h.D, ∃ A : Fin k → h.W.M.Sub Unit, h.SumStruct100 k A := by
  classical
  have hd : 1 ≤ Fintype.card h.D := Fintype.card_pos_iff.2 h.b.index_nonempty
  have hP1 : ∃ A : Fin 1 → h.W.M.Sub Unit, h.IsCardSumNePred 1 A := by
    refine ⟨fun _ => ⊤, fun _ g => (h.convex_measure_eq_lem_1086 g).1, fun _ e => ?_, fun T => by simp, ?_⟩
    · have e0 : (⊤ : h.W.M.Sub Unit) = ⊥ := e
      have e' := h.card_le_lem_622
      rw [e0, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at e'
      norm_num at e'
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨A, hA⟩ := Nat.findGreatest_spec (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.IsCardSumNePred k A) hd hP1
  refine ⟨_, Nat.findGreatest_le _, A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, fun S hS j => ?_⟩⟩
  by_contra hc
  push_neg at hc
  obtain ⟨B, hB⟩ := h.convex_measure_prop_lem_44 hA j S hS hc.1 hc.2
  have := Nat.le_findGreatest (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.IsCardSumNePred k A)
    (h.card_le_lem_188 hB) ⟨B, hB⟩
  omega

theorem convex_measure_eq_lem_5232 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SumStruct100 k A) (q : h.W.M.F) (hq : ConvexMeasureConeNs18 q)
    (h0 : ∀ j, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A j)) q = 0) (a : ℝ) (ha : 0 < a) : q.step a = ⊥ := by
  have h_step_hyp_35970 : ∀ j, q.step a ⊓ A j = ⊥ := by
    intro j
    rw [inf_comm]
    rcases hA.atom _ (h.convex_measure_eq_lem_3300 q hq a) j with e | e
    · exact e
    · exfalso
      have h_eq_hyp_76 : A j ≤ q.step a := by rw [← e]; exact inf_le_right
      have hpos := h.convex_measure_lt_lem_236 _ (hA.ne_bot j)
      have hint := FilteredRingGrading.integrable_le_lem_4 (A j) q
      have hic : MeasureTheory.Integrable ((Set.Ioc 0 a).indicator fun _ => ConvexMeasureNs826.matrixLinearDef_900 (A j)) :=
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Ioc
      have hmono : ∫ b, (Set.Ioc 0 a).indicator (fun _ => ConvexMeasureNs826.matrixLinearDef_900 (A j)) b ≤
          ∫ b, (val (A j ⊓ q.step b) - if b ≤ 0 then val (A j) else 0) := by
        refine MeasureTheory.integral_mono hic hint fun b => ?_
        simp only [Set.indicator_apply, Set.mem_Ioc]
        by_cases hb : b ≤ a
        · have hm : A j ⊓ q.step b = A j := inf_eq_left.2 (h_eq_hyp_76.trans (q.anti hb))
          rw [hm]
          by_cases polynomial_rings_eq_lem_496 : b ≤ 0
          · rw [if_pos polynomial_rings_eq_lem_496, if_neg (fun hh => absurd hh.1 (not_lt.2 polynomial_rings_eq_lem_496)), sub_self]
          · rw [if_neg polynomial_rings_eq_lem_496, if_pos ⟨lt_of_not_ge polynomial_rings_eq_lem_496, hb⟩, sub_zero, ConvexMeasureNs826.convex_measure_eq_lem_1920]
        · have polynomial_rings_eq_lem_496 : ¬ b ≤ 0 := fun hh => hb (hh.trans ha.le)
          rw [if_neg (fun hh => hb hh.2), if_neg polynomial_rings_eq_lem_496, sub_zero, ConvexMeasureNs826.convex_measure_eq_lem_1920]
          exact h.convex_measure_le_lem_2630 _
      rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc, ← FilteredRingGrading.integral_le_lem_134, h0 j,
        MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at hmono
      nlinarith
  have e := hA.sum (q.step a)
  simp only [h_step_hyp_35970, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, Finset.sum_const_zero] at e
  by_contra coeff_ne_zero_of_val_lem
  exact (h.convex_measure_lt_lem_236 _ coeff_ne_zero_of_val_lem).ne e

theorem convex_measure_eq_zero_lem_486 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SumStruct100 k A) (p : h.W.M.F) (hp : ConvexMeasureConeNs18 p)
    (h0 : ∀ j, tensorLiouvilleDef_126 p (FilteredRingGrading.propIndicator (A j)) = 0) : p = 0 := by
  obtain ⟨p', hp', h_eq_hyp_3362, hsum⟩ := h.linear_recurrence_eq_zero_of_matrix_det_lem p hp
  have h_deriv_hyp_28 : ∀ j, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A j)) p = 0 := fun j => by rw [convex_measure_eq_lem_500]; exact h0 j
  have h1 : ∀ j, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A j)) p' = 0 := fun j => by linarith [hsum (FilteredRingGrading.propIndicator (A j)), h_deriv_hyp_28 j]
  have hpos := h.convex_measure_eq_lem_5232 hA p hp h_deriv_hyp_28
  have h_lt_hyp_1972 := h.convex_measure_eq_lem_5232 hA p' hp' h1
  have hneg : ∀ a < 0, p.step a = ⊤ := by
    intro a ha
    obtain ⟨c, ⟨hac, hc0⟩, hlc⟩ := convex_measure_exists_lem_372 p a 0 ha
    have hc := h_eq_hyp_3362.convex_measure_prop_lem_14 hlc
    rw [h_lt_hyp_1972 (-c) (by linarith)] at hc
    have htop : p.step c = ⊤ := by simpa using hc.sup_eq_top
    exact top_le_iff.1 (by rw [← htop]; exact p.anti hac.le)
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs with ha
  · rcases ha.lt_or_eq with ha | ha
    · exact hneg a ha
    · rw [ha, p.left 0]
      exact le_antisymm le_top (le_iInf₂ fun b hb => (hneg b hb).ge)
  · exact hpos a (lt_of_not_ge ha)

theorem abs_iff_lem_66 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SumStruct100 k A) (x y : h.W.M.F) :
    (ConvexMeasureConeNs14 x ↔ ∀ j, tensorLiouvilleDef_126 x (FilteredRingGrading.propIndicator (A j)) = 0) ∧
      (∀ j, tensorLiouvilleDef_126 (x ⊞₂ y) (FilteredRingGrading.propIndicator (A j)) = tensorLiouvilleDef_126 x (FilteredRingGrading.propIndicator (A j)) + tensorLiouvilleDef_126 y (FilteredRingGrading.propIndicator (A j))) ∧
      ∀ j, |tensorLiouvilleDef_126 x (FilteredRingGrading.propIndicator (A j))| ≤ norm_integral_eq_of_measurable_lem (absDef_564 x) := by
  have hfix : ∀ j, ConvexMeasureConeNs18 (FilteredRingGrading.propIndicator (A j) : h.W.M.F) := fun j => (h.convex_measure_iff_lem_184 _).1 (hA.fixed j)
  have hpr : ConvexMeasureConeNs18 (absDef_564 x) := (h.artin_galois_eq_lem_348 x x 0 1).1
  refine ⟨⟨fun hx j => (h.convex_measure_iff_lem_368 x).1 hx _ (hfix j), fun hx => (h.convex_measure_iff_lem_368 x).2 fun p hp => ?_⟩,
    fun j => (h.artin_galois_eq_lem_1158 _ (hfix j) x y).1, fun j => ?_⟩
  · have hz : absDef_564 x = 0 := h.convex_measure_eq_zero_lem_486 hA (absDef_564 x) hpr fun j => by
      rw [← h.artin_galois_eq_lem_9522 x _ (hfix j)]; exact hx j
    rw [h.artin_galois_eq_lem_9522 x p hp, hz, convex_measure_eq_lem_500, convex_measure_eq_zero_lem_128]
  · rw [h.artin_galois_eq_lem_9522 x _ (hfix j)]
    have hn : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator (A j) : h.W.M.F) ≤ 1 := by
      have e : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator (A j) : h.W.M.F) ^ 2 ≤ 1 := by
        rw [← convex_measure_eq_zero_lem_266, FilteredRingGrading.convex_measure_eq_lem_1918, inf_idem, ConvexMeasureNs826.convex_measure_eq_lem_1920, ← h.card_le_lem_622]
        exact ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top
      nlinarith [convex_measure_eq_zero_lem_728 (FilteredRingGrading.propIndicator (A j) : h.W.M.F)]
    calc |tensorLiouvilleDef_126 (absDef_564 x) (FilteredRingGrading.propIndicator (A j))| ≤ norm_integral_eq_of_measurable_lem (absDef_564 x) * norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator (A j) : h.W.M.F) := abs_le_lem_606 _ _
      _ ≤ norm_integral_eq_of_measurable_lem (absDef_564 x) * 1 := mul_le_mul_of_nonneg_left hn (convex_measure_eq_zero_lem_728 _)
      _ = norm_integral_eq_of_measurable_lem (absDef_564 x) := mul_one _

end Ext

end AnalyticZeroFree.Field
