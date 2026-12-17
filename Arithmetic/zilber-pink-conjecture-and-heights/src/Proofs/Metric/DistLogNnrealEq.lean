import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.Measure.MeasureMatrixEventuallyMem2
import Proofs.Measure.MeasurePolySubmodule2
import Proofs.Measure.MeasureFilterDistMem
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasureFilterContinuousEq3

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 aux_sym_387)
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_4249 aux_sym_10020

private theorem aux_eq_lem_1875 {L : Type*} [aux_sym_7861 L] (u v : aux_sym_6440 L) : u.aux_sym_2728 ⊞₂ v.aux_sym_2728 = (u ⊞₂ v).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

private theorem aux_le_lem_4817 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (aux_sym_5270 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (aux_sym_3543 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have aux_sym_1427 : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs aux_sym_5270
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have aux_sym_6643 : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg aux_sym_5270 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have aux_sym_8524 : k * e ≤ k := mul_le_of_le_one_right aux_sym_5270 e1
  have aux_sym_5187 : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_step_29792 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem aux_lem_16101 : auxDef_8863 := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp aux_sym_5952 hδ hdist hb hX hY
  show (k : ℝ) * A.AuxNs3026 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 + (k : ℝ) ^ 2 / 2 + δ * (2 * aux_sym_2804 x.aux_sym_2728 + k))
  have hX' : -A.logDef_120 q Λ (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤ X := hX
  have hY' : A.logDef_120 q Λ x ≤ Y := hY
  have h_step_33741 : Real.log q * dist p Λ ≤ J * (aux_sym_2804 x.aux_sym_2728 + δ) := hdist
  have hb' : Real.log q * (A.aux_sym_68 q).b x Λ + J * aux_sym_2804 x.aux_sym_2728 ^ 2 - δ * J * aux_sym_2804 x.aux_sym_2728 ≤ Real.log q * (A.aux_sym_68 q).b x p := by
    rw [← aux_sym_2604]; exact hb
  have hI : A.AuxNs1526 ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) := (AuxStruct6.AuxNs1526.aux_sym_294 hT).smul _
  have hIR : aux_sym_10033.AuxNs2652 ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) R :=
    ((AuxNs1028.MeasureFilterNs27.aux_lem_7496 T).smul k).mono (by simpa using hk)
  have hind : A.logDef_120 q p ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) = -((k : ℝ) * A.AuxNs3026 q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have aux_sym_903 : A.logDef_120 q p (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤
      A.logDef_120 q p x + A.logDef_120 q p ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) R hp hR hx hI hxR hIR
  have hlip : |A.logDef_120 q p (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) - A.logDef_120 q Λ (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T)| ≤
      Real.log q * (aux_sym_2804 (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T).aux_sym_2728 * dist p Λ) :=
    (hB.aux_sym_10973 q p Λ hp hΛ).2.1 _
  have h_step_42919 := (abs_le.1 hlip).1
  have hxp : A.logDef_120 q p x = A.logDef_120 q Λ x + Real.log q * ((A.aux_sym_68 q).b x Λ - (A.aux_sym_68 q).b x p) := by
    unfold AuxStruct6.logDef_120; ring
  have e1 : aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ 1 := by
    have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
    have aux_sym_7862 := (AuxNs1028.MeasureFilterNs27.aux_lem_7496 (M := A.M) T).aux_sym_7862.aux_sym_9458 (Nat.cast_nonneg _) hm.le
    exact (aux_sym_6440.aux_le_lem_2853 hm _).trans (by simpa using aux_sym_7862)
  have hV : (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T).aux_sym_2728 = x.aux_sym_2728 ⊞₂ (k : ℝ≥0) • (aux_sym_6440.aux_sym_294 T).aux_sym_2728 := by
    rw [← aux_eq_lem_1875, aux_sym_6440.eq_of_nnreal_lem_268]
  have aux_sym_3543 : aux_sym_2804 (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T).aux_sym_2728 ^ 2 =
      aux_sym_2804 x.aux_sym_2728 ^ 2 + (k : ℝ) ^ 2 * aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ^ 2 + 2 * ((k : ℝ) * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728) := by
    rw [hV, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 x.aux_sym_2728, NNReal.coe_natCast, mul_pow]
  have hcs : aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 ≤ aux_sym_2804 x.aux_sym_2728 * aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 :=
    (le_abs_self _).trans ((aux_le_lem_2748 _ _).trans_eq (mul_comm _ _))
  set a := aux_sym_2804 x.aux_sym_2728
  set v := aux_sym_2804 (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T).aux_sym_2728
  set e := aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728
  set s := aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728
  have a0 : 0 ≤ a := aux_sym_6881 _
  have v0 : 0 ≤ v := aux_sym_6881 _
  have e0 : 0 ≤ e := aux_sym_6881 _
  have aux_sym_5270 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := aux_le_lem_4817 a0 v0 e0 e1 aux_sym_5270 hδ aux_sym_3543 (by rw [mul_comm]; exact hcs)
  have h_step_32695 := mul_le_mul_of_nonneg_left key aux_sym_5952
  have h_step_37899 := mul_le_mul_of_nonneg_left h_step_33741 v0
  have h_step_55359 : A.logDef_120 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have h_step_29619 : -A.logDef_120 q p (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤ X + v * (J * (a + δ)) := by linarith
  have h_step_17488 : (k : ℝ) * A.AuxNs3026 q p T ≤
      A.logDef_120 q p x - A.logDef_120 q p (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) + C * R * Real.log (2 * R) := by linarith
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
