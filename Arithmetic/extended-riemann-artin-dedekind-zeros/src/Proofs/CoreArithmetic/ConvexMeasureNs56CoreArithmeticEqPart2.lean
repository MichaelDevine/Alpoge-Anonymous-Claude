module
public import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart13

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs56
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem core_arithmetic_eq_lem_16428 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S') := by
  rw [← convex_measure_eq_lem_4834 hS hS', Closed2.IsArtinGaloisLtPred2, T.convex_measure_eq_zero_lem_766 le, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem ⟨S, hS⟩ ⟨S', hS'⟩)]

theorem tendsto_mono_exists_lem_4 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S := by
  have h := convex_measure_eq_lem_4834 hS hS'
  rw [Closed2.IsArtinGaloisLtPred2, T.convex_measure_eq_zero_lem_766 le, ENNReal.toReal_zero, sub_zero] at h
  linarith [ENNReal.toReal_nonneg (a := T.rel S S')]

theorem core_arithmetic_exists_of_tendsto_mono_lem {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 b = v := by
  obtain ⟨b, hb, lb⟩ := T.toConvexMeasureNs1682.tendsto_le_of_mono_lem ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => mono h) lim.bddAbove_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.const_sub (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 b.1))) fun n => ?_
  exact (T.convex_measure_le_lem_2974 _ (a n) U).trans_eq (by rw [T.convex_measure_eq_zero_lem_766 (hU ⟨n, rfl⟩), add_zero, core_arithmetic_eq_lem_16428 b.2 (ha n) (hb n)])

theorem core_arithmetic_exists_of_tendsto_lem {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 b = v := by
  obtain ⟨b, hb, lb⟩ := T.toConvexMeasureNs1682.tendsto_le_lem_2 ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => anti h) lim.bddBelow_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.sub_const (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 b.1))) fun n => ?_
  exact (T.convex_measure_le_lem_2974 U (a n) _).trans_eq (by rw [T.convex_measure_eq_zero_lem_766 (hU ⟨n, rfl⟩), zero_add, core_arithmetic_eq_lem_16428 (ha n) b.2 (hb n)])

theorem core_arithmetic_exists_lem_18 {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.tensorPower φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let K := {X | X ∈ T.L ι ∧ X ∈ lowerBounds (upperBounds G)}
  have sup_mem : ∀ X ∈ K, ∀ Y ∈ K, X ⊔ Y ∈ K := fun X hX Y hY =>
    ⟨(T.L ι).sup_mem hX.1 hY.1, fun U hU => sup_le (hX.2 hU) (hY.2 hU)⟩
  have bdd : BddAbove (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 '' K) := ⟨_, by rintro _ ⟨X, hX, rfl⟩; exact tendsto_mono_exists_lem_4 hS hX.1 (hX.2 le)⟩
  have w : T.tensorPower φ (T.o.pow ι) ∈ K := ⟨tendsto_mem_lem_8 φ (T.matrix_mem_lem_52 ι), fun U hU => hU hφ⟩
  obtain ⟨u, -, hu, h_step_hyp_31588⟩ := exists_seq_tendsto_sSup ⟨_, Set.mem_image_of_mem T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 w⟩ bdd
  choose X hX h_det_hyp_82 using h_step_hyp_31588
  have mvpoly_poly_val_exists_lem_10 : ∀ n, partialSups X n ∈ K := fun n => by
    rw [partialSups_apply]; exact Finset.sup'_induction _ _ sup_mem fun i _ => hX i
  obtain ⟨b, hbL, h_eq_hyp_2112, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_exists_of_tendsto_mono_lem (fun n => (mvpoly_poly_val_exists_lem_10 n).1) (partialSups X).monotone
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (hu.congr fun n => (h_det_hyp_82 n).symm) tendsto_const_nhds
      (fun n => tendsto_mono_exists_lem_4 (mvpoly_poly_val_exists_lem_10 n).1 (hX n).1 (le_partialSups X n)) fun n => le_csSup bdd ⟨_, mvpoly_poly_val_exists_lem_10 n, rfl⟩)
  have h_step_hyp_50392 : b ∈ K := ⟨hbL, fun U hU => h_eq_hyp_2112.2 (by rintro _ ⟨n, rfl⟩; exact (mvpoly_poly_val_exists_lem_10 n).2 hU)⟩
  refine ⟨b, hbL, fun g hg => ?_, fun U hU => h_step_hyp_50392.2 hU⟩
  have hc : b ⊔ T.coreArithmeticDef_804 φ g ∈ K := sup_mem b h_step_hyp_50392 _ ⟨T.prop_fld_1992 φ g (hG g hg), fun U hU => sup_le (hU hg) (hU hφ)⟩
  have hcb : b ⊔ T.coreArithmeticDef_804 φ g ≤ b := T.strict (by
    rw [core_arithmetic_eq_lem_16428 hc.1 hbL le_sup_left, ENNReal.ofReal_eq_zero, sub_nonpos, core_arithmetic_eq_lem_15176]
    exact le_csSup bdd ⟨_, hc, rfl⟩)
  exact (show g ≤ T.coreArithmeticDef_804 φ g from le_sup_left).trans (le_sup_right.trans hcb)

end PlacedTensorLiouville.ConvexMeasureNs56
