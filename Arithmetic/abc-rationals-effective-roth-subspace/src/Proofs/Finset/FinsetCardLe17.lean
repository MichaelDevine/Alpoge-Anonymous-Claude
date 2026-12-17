import Proofs.ZMod.ZmodEq
import Proofs.Finset.NnrealFinsetCardLe14
import Proofs.General.ExpNnrealSumLe
import Proofs.Finset.ExpLogNnrealLe4
import Proofs.Measure.MeasureIntegralMatrix9
import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Measure.MeasureEventuallyFilterLe13
import Proofs.Measure.MeasureFilterDist14
import Proofs.Measure.MeasureIntegralMatrixEq4
import Proofs.Measure.MeasurableMeasureIntegrableLe6
import Proofs.Prime.PrimeLogFinsupp
import Proofs.Measure.MeasureEventuallyFilter10
import Proofs.Measure.MeasureIntegralMatrixEq
import Proofs.Measure.MeasureMatrixTendstoDefs2
import Proofs.Measure.MeasureEventuallyFilter
import Proofs.Measure.MeasureDistLogEq2
import Proofs.Measure.MeasureEventuallyFilter12
import Proofs.Measure.MeasureMatrixDetLe3
import Proofs.Matrix.MatrixNormLog3
import Proofs.Measure.MeasureMatrixEventually
import Proofs.Measure.MeasureEventuallyFilter2
import Proofs.Matrix.MatrixDetLog
import Proofs.Measure.MeasureMatrixFilterLe2
import Proofs.Measure.MeasureIntegralMatrixLe3
import Proofs.Finset.LogNnrealFinsetLe
import Proofs.Prime.PrimeLogFinsetLe2
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegrableIntegral8
import Proofs.ZMod.ZmodPrimeList2
import Proofs.General.AuxLemmas1303
import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Topology.ZmodTendstoEventuallyEq
import Proofs.Measure.MeasureFilterContinuousExists
import Proofs.Measure.MeasureFilterEnnrealNonempty6

noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_5167 aux_sym_5167.E

private theorem aux_le_lem_5800 {b : ℕ} {J t : ℝ} (ht : 8 ≤ t)
    (aux_sym_5952 : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J :=
  calc 8 * t ^ 2 ≤ t * t ^ 2 := by gcongr
    _ = t ^ 3 := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ J := aux_sym_5952

private theorem aux_le_lem_1067 {Q t : ℝ} (hQ : 100 ≤ Q) (ht : Q ^ 200 ≤ t) :
    400 * Q ^ 14 ≤ t ^ 3 :=
  calc 400 * Q ^ 14 ≤ Q ^ 2 * Q ^ 14 := by gcongr; nlinarith
    _ = Q ^ 16 := by ring
    _ ≤ (Q ^ 200) ^ 3 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ t ^ 3 := by gcongr

theorem card_le_lem_268 {n b C Q : ℕ} {c₀ J t : ℝ} (h_step_34892 : LogStruct7 n b C c₀ J t) (hQ : 100 ≤ Q)
    (hn : n ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    (∀ z ∈ finsetDef_365 J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧
      100 * (n : ℝ) * (finsetDef_365 J t Q).card ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_step_40429 : (Q : ℝ) ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans ht
  have aux_sym_5952 : 8 * t ^ 2 ≤ J := aux_le_lem_5800 (by linarith) h_step_34892.fld_2533
  have h_step_35628 : 0 ≤ J := by linarith [h_step_34892.fld_979]
  have h12 : 100 ≤ (Q : ℝ) ^ 12 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h13 : 100 ≤ (Q : ℝ) ^ 13 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_step_19828 : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left h_step_35628 (by norm_num) h12
  have h_step_19556 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left h_step_35628 (by norm_num) h13
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [finsetDef_365, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by
              gcongr; exact_mod_cast (by omega : i ≤ Q ^ 13 + 1)
          _ = J + J / (Q : ℝ) ^ 13 := by rw [add_mul, mul_div_cancel₀ _ (by positivity), one_mul]
      have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      unfold auxDef_3556
      constructor <;> nlinarith
  · have hc : (finsetDef_365 J t Q).card ≤ Q ^ 13 + 3 := by
      have := (Finset.card_image_le (s := Finset.range (Q ^ 13 + 2))
        (f := fun i : ℕ => auxDef_3556 J t Q + i * (J / (Q : ℝ) ^ 13))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc' : ((finsetDef_365 J t Q).card : ℝ) ≤ 4 * (Q : ℝ) ^ 13 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc 100 * (n : ℝ) * (finsetDef_365 J t Q).card ≤ 100 * Q * (4 * (Q : ℝ) ^ 13) := by
          gcongr
      _ = 400 * (Q : ℝ) ^ 14 := by ring
      _ ≤ t ^ 3 := aux_le_lem_1067 hQ' ht

theorem aux_le_lem_8539 {T : aux_sym_5167.AuxNs4834} {s : AuxNs4096.AuxStruct286} {m : ℕ} (hyp :
    AuxNs3967.AuxNs327 T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have hnm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have hm : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have hn : 0 < T.n := let ⟨l⟩ :=
      hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have aux_sym_1236 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨hnm, hn, by omega, by omega⟩

end aux_sym_4781.AuxStruct286
