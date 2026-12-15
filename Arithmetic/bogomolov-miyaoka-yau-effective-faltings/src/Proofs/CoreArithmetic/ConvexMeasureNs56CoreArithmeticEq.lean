module

public import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMem
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart3

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs56
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem core_arithmetic_eq_lem_16428 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S') := by
  have fin : T.rel S S' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.convex_measure_le_lem_2974 _ _ _)
  rw [← convex_measure_eq_lem_4834 hS hS', IsArtinGaloisLtPred2, T.convex_measure_eq_zero_lem_766 le, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal fin]

theorem tendsto_mono_exists_lem_4 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S :=
  (T.toConvexMeasureNs1682.convex_measure_eq_lem_3082 ι).monotone (show (⟨S', hS'⟩ : T.L ι) ≤ ⟨S, hS⟩ from le)

theorem core_arithmetic_exists_of_tendsto_mono_lem {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 b = v := by
  obtain ⟨b, le, lim'⟩ := T.toConvexMeasureNs1682.tendsto_le_of_mono_lem ι (fun n => ⟨a n, ha n⟩) mono lim.bddAbove_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.core_arithmetic_le_lem_884 (l := atTop) (.core_arithmetic_prop_of_tendsto_lem_26
    (by simpa using ENNReal.tendsto_ofReal (lim'.const_sub (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.convex_measure_le_lem_3936 _ (hU ⟨n, rfl⟩)).trans_eq (core_arithmetic_eq_lem_16428 b.2 (ha n) (le n))

theorem core_arithmetic_exists_of_tendsto_lem {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 b = v := by
  obtain ⟨b, le, lim'⟩ := T.toConvexMeasureNs1682.tendsto_le_lem_2 ι (fun n => ⟨a n, ha n⟩) anti lim.bddBelow_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.core_arithmetic_le_lem_884 (l := atTop) (.core_arithmetic_prop_of_tendsto_lem_26
    (by simpa using ENNReal.tendsto_ofReal (lim'.sub_const (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.convex_measure_le_lem_2076 (hU ⟨n, rfl⟩) _).trans_eq (core_arithmetic_eq_lem_16428 (ha n) b.2 (le n))

theorem core_arithmetic_exists_lem_18 {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.tensorPower φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let s : Set (T.L ι) := {J | J.1 ∈ lowerBounds (upperBounds G)}
  have coreArithmeticDef_804 : ∀ g (hg : g ∈ G), (⟨_, T.prop_fld_1992 φ g (hG g hg)⟩ : T.L ι) ∈ s :=
    fun g hg U hU => sup_le (hU hg) (hU hφ)
  obtain ⟨N, hN, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs2062.core_arithmetic_exists_lem_18 (s := s)
    (fun J matrix_eq_zero_lem_168 J' hJ' => ⟨J ⊔ J', fun U hU => sup_le (matrix_eq_zero_lem_168 hU) (hJ' hU), le_sup_left, le_sup_right⟩)
    ⟨_, coreArithmeticDef_804 _ hφ⟩ ⟨_, Set.forall_mem_image.2 fun J matrix_eq_zero_lem_168 => tendsto_mono_exists_lem_4 hS J.2 (matrix_eq_zero_lem_168 le)⟩
  refine ⟨N, N.2, fun g hg => le_sup_left.trans (show _ ≤ N.1 from hN.1 (coreArithmeticDef_804 g hg)),
    fun U hU => T.core_arithmetic_le_lem_1474 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h_le_hyp_7184⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 h_le_hyp_7184.1
  obtain ⟨_, ⟨J, matrix_eq_zero_lem_168, rfl⟩, lt, -⟩ := core_arithmetic_eq_lem_15176.exists_between (sub_lt_self _ hδ₀)
  refine (T.convex_measure_le_lem_3936 _ (matrix_eq_zero_lem_168 hU)).trans ((core_arithmetic_eq_lem_16428 N.2 J.2 (hN.1 matrix_eq_zero_lem_168)).trans_le ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_comm.1 lt.le)).trans h_le_hyp_7184.2.le

end PlacedTensorLiouville.ConvexMeasureNs56
