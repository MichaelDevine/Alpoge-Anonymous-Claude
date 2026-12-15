import Proofs.CoreArithmetic.CoreArithmeticNs3364ZmodEq18
import Proofs.CoreArithmetic.CoreArithmeticNs3364FinPlaceLog
import Proofs.WittSubspace.CoreArithmeticNs3364CoreArithmeticLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364ExpLe528Part2
import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart9
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMove
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLe382
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLog
import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart20
import Proofs.ConvexMeasure.PlacedTensorLiouvilleBasicConvexMeasureNs1682
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventually
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMemCoprime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart3
import Proofs.WittSubspace.WittSubspaceNs806AbsLe760
import Proofs.CombinatoricsGraph.WittSubspaceNs806MvpolyPolyTot
import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSum
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleConvexMeasure14
import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2
import Proofs.MatrixLinear.PlacedTensorLiouvilleLogCardLe
import Proofs.WittSubspace.PlacedTensorLiouvilleSubmoduleLeWitt
import Proofs.WittSubspace.PlacedTensorLiouvilleLogSumLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleExpEqIntegrable
import Proofs.CoreArithmetic.CoreArithmeticNs2322ArtinGaloisNs1088Part2
import Proofs.CoreArithmetic.GCoreArithmeticEqPart9
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmeticPrime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart15
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart29

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville Arithmetic2 Arithmetic2.E

private theorem combinatorics_graph_le_lem_1732 {b : ℕ} {J t : ℝ} (ht : 8 ≤ t)
    (matrix_eq_zero_lem_168 : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J :=
  calc 8 * t ^ 2 ≤ t * t ^ 2 := by gcongr
    _ = t ^ 3 := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ J := matrix_eq_zero_lem_168

private theorem combinatorics_graph_le_lem_330 {Q t : ℝ} (hQ : 100 ≤ Q) (ht : Q ^ 200 ≤ t) :
    400 * Q ^ 14 ≤ t ^ 3 :=
  calc 400 * Q ^ 14 ≤ Q ^ 2 * Q ^ 14 := by gcongr; nlinarith
    _ = Q ^ 16 := by ring
    _ ≤ (Q ^ 200) ^ 3 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ t ^ 3 := by gcongr

theorem card_le_lem_740 {n b C Q : ℕ} {c₀ J t : ℝ} (h_eq_hyp_6070 : LogStruct44 n b C c₀ J t) (hQ : 100 ≤ Q)
    (hn : n ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    (∀ z ∈ coreArithmeticDef_2370 J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧
      100 * (n : ℝ) * (coreArithmeticDef_2370 J t Q).card ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_step_hyp_45786 : (Q : ℝ) ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans ht
  have matrix_eq_zero_lem_168 : 8 * t ^ 2 ≤ J := combinatorics_graph_le_lem_1732 (by linarith) h_eq_hyp_6070.prop_fld_2026
  have h_lt_hyp_1466 : 0 ≤ J := by linarith [h_eq_hyp_6070.prop_fld_718]
  have h12 : 100 ≤ (Q : ℝ) ^ 12 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h13 : 100 ≤ (Q : ℝ) ^ 13 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_ne_hyp_158 : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left h_lt_hyp_1466 (by norm_num) h12
  have h_step_hyp_22110 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left h_lt_hyp_1466 (by norm_num) h13
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [coreArithmeticDef_2370, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by
              gcongr; exact_mod_cast (by omega : i ≤ Q ^ 13 + 1)
          _ = J + J / (Q : ℝ) ^ 13 := by rw [add_mul, mul_div_cancel₀ _ (by positivity), one_mul]
      have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      unfold coreArithmeticDef_752
      constructor <;> nlinarith
  · have hc : (coreArithmeticDef_2370 J t Q).card ≤ Q ^ 13 + 3 := by
      have := (Finset.card_image_le (s := Finset.range (Q ^ 13 + 2))
        (f := fun i : ℕ => coreArithmeticDef_752 J t Q + i * (J / (Q : ℝ) ^ 13))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc' : ((coreArithmeticDef_2370 J t Q).card : ℝ) ≤ 4 * (Q : ℝ) ^ 13 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc 100 * (n : ℝ) * (coreArithmeticDef_2370 J t Q).card ≤ 100 * Q * (4 * (Q : ℝ) ^ 13) := by
          gcongr
      _ = 400 * (Q : ℝ) ^ 14 := by ring
      _ ≤ t ^ 3 := combinatorics_graph_le_lem_330 hQ' ht

theorem core_arithmetic_le_lem_5446 {T : Arithmetic2.WittSubspaceNs848} {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m : ℕ} (hyp :
    CoreArithmeticNs2322.MatrixLinearNs104 T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have hnm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have hm : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have hn : 0 < T.n := let ⟨l⟩ :=
      hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have prop_fld_212 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨hnm, hn, by omega, by omega⟩

end ExplicitBounds.CoreArithmeticNs3364
