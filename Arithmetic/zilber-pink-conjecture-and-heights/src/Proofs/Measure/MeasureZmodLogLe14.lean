module
public import Proofs.Measure.MeasurableMeasureIntegrable163
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureZmodDistLe80
public import Proofs.Measure.MeasureZmodNnreal33
public import Proofs.Measure.MeasurableMeasureIntegralEq50
public import Proofs.Measure.MeasureZmodDistLe74
public import Proofs.Measure.MeasureZmodDistLe75
import Proofs.Measure.MeasureZmodPrime175
import Proofs.Metric.ZmodDistLog12
import Proofs.Measure.MeasureFilterDistLe16
import Proofs.Measure.MeasureFilterDistEq14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686) {sc : AuxStruct286}

theorem AuxNs1686.AuxNs3805.le_of_nnreal_lem_101 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    |aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 X) - integralNnrealFinsetDef_3 sc.n a| ≤ 100 * sc.e * sc.T :=
  J.le_of_nnreal_lem_165 w hX

theorem AuxNs1686.AuxNs3805.aux_le_lem_8864 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a) {X : aux_sym_1797 → ZMod q}
    (hX : AuxNs2909 X) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 Z) := by
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he := sc.aux_sym_1729
  have he1 := sc.aux_sym_2272
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_14050 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ aux_sym_4786] at he1
  have h_step_27575 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ aux_sym_4786 (by norm_num)]; linarith)
  have h_step_38886 : sc.e ≤ 1 := by linarith
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt aux_sym_4786.le
  have h_step_37202 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_step_53037 : 1 ≤ √sc.T := by linarith
  have h_step_41071 : √sc.T ≤ sc.T / 10 := by nlinarith
  have hN2 : H Z ≤ √sc.T ^ 2 := by rw [hsq]; exact hH
  have hFa := aux_lem_15272 w aux_sym_5944 h_step_53037 he h_step_38886 hN2
  rw [hsq] at hFa
  have h_step_6214 := J.approx X hX
  have hM := J.dist_le_lem_81 w hX aux_sym_5944
  have h_step_28969 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_step_50304 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have h_step_26438 : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have h_step_29987 := aux_lt_lem_112 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT h_step_41943 he he1 sc.fld_1990 h_step_28969 h_step_50304
    (by positivity) h_step_26438 rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have h_step_49122 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have h_step_589 := (by linarith : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.le_of_dist_lem_6 h_step_6214 hFa he hS1 hS2 hK0 sc.ω hM h_step_589
  have h_step_21241 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have aux_sym_5782 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ aux_sym_5782]]
    exact Real.sqrt_sq he.le
  have aux_sym_4641 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) ^ 2 = H Z := aux_eq_lem_12804 aux_sym_5944
  rw [h_step_21241, aux_sym_4641] at key
  have h_step_37854 : 0 ≤ aux_sym_2804 (J.Y X) := aux_sym_6881 _
  have hA : aux_sym_2804 (J.Y X) ≤ 2 * √sc.T := J.aux_sym_9458 w hX
  have h_step_8519 : 0 ≤ H Z := by rw [← aux_sym_4641]; positivity
  have aux_sym_4074 : √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 = (aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z :=
    Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z) := Real.sqrt_nonneg _
  have h_step_27670 : (aux_sym_2804 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, h_step_38886]) 2
  have h_step_19585 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have h_step_49251 : √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z) ≤ 3 * √sc.T := by
    have h_step_256 : (aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z ≤ (3 * √sc.T) ^ 2 := by
      have h_step_19666 : (3 * √sc.T) ^ 2 = 9 * sc.T := by
        have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
        rw [this, hsq]
      rw [h_step_19666]
      linarith only [h_step_27670, h_step_19585, hH, h_step_41071, hT]
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_step_256
  have aux_sym_4200 : (sc.e + √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 + 28 * (√((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z) * sc.e) +
        196 * (sc.e * sc.e) := by ring
  have h_step_4906 : √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 =
      aux_sym_2804 (J.Y X) ^ 2 + 2 * (aux_sym_2804 (J.Y X) * sc.e) + sc.e * sc.e + H Z := by rw [aux_sym_4074]; ring
  have h1 : aux_sym_2804 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_49251 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_step_27575 he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_step_41071 he.le
  have h5 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have h_step_52904 : 0 ≤ sc.e * sc.T := by positivity
  linarith only [key, aux_sym_4200, h_step_4906, h1, h2, h3, h4, h5, h_step_52904]

set_option maxHeartbeats 800000 in
theorem AuxNs1686.AuxNs3805.aux_le_lem_4232 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a) {X : aux_sym_1797 → ZMod q}
    (hX : AuxNs2909 X) (B : aux_sym_788) (hB : aux_sym_2804 (B.top w.A.toAuxStruct53) ^ 2 ≤ sc.T ^ 2) :
    -integralNnrealFinsetDef_3 sc.n a - 100 * sc.e * sc.T ^ 2 ≤ aux_sym_6129 (J.Y X) (B.aux_sym_191 w.A.toAuxStruct53) := by
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he := sc.aux_sym_1729
  have he1 := sc.aux_sym_2272
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_14050 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ aux_sym_4786] at he1
  have h_step_27575 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ aux_sym_4786 (by norm_num)]; linarith)
  have h_step_38886 : sc.e ≤ 1 := by linarith
  have hnn : aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) = aux_sym_2804 (B.top w.A.toAuxStruct53) :=
    (dist_eq_lem_16 (aux_sym_788.aux_sym_2786 (W := w.A.toAuxStruct53) B)).1
  have hN : aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) ≤ sc.T := by
    rw [hnn]
    have h0 := aux_sym_6881 (B.top w.A.toAuxStruct53)
    nlinarith
  have aux_sym_6804 : 0 ≤ aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) := aux_sym_6881 _
  have hFa := aux_lem_17305 w B aux_sym_9572 he h_step_38886 hN
  have h_step_6214 := J.approx X hX
  have hM := J.dist_le_lem_321 w hX B
  have h_step_28969 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_step_29987 := aux_lt_lem_112 (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT h_step_41943 he he1 sc.fld_1990 h_step_28969 le_rfl
    (by positivity) (le_refl (2000 * (sc.T + 1))) rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have h_step_49122 : 0 < sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have h_step_589 := (by linarith : sc.e + (sc.G + 2000 * (sc.T + 1) + 2000 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.le_of_dist_lem_6 h_step_6214 hFa he hS1 hS2 hK0 sc.ω hM h_step_589
  have h_step_21241 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have aux_sym_5782 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ aux_sym_5782]]
    exact Real.sqrt_sq he.le
  rw [h_step_21241] at key
  have aux_sym_7333 : 0 ≤ integralNnrealFinsetDef_3 sc.n a := by
    unfold integralNnrealFinsetDef_3
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have h_step_37854 : 0 ≤ aux_sym_2804 (J.Y X) := aux_sym_6881 _
  have hA : aux_sym_2804 (J.Y X) ≤ 2 * √sc.T := J.aux_sym_9458 w hX
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt aux_sym_4786.le
  have h_step_37202 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_step_41071 : √sc.T ≤ sc.T / 10 := by nlinarith
  have h_step_35219 : integralNnrealFinsetDef_3 sc.n a ≤ 2 * sc.T + 100 := by
    have habs := J.le_of_nnreal_lem_101 w hX
    have h_step_37984 : H X ≤ sc.T := by
      have h1 : H X ≤ Real.log (Fintype.card (ZMod q)) := log_card_le_lem_38 hX.1
      rw [ZMod.card] at h1
      exact h1.trans J.log_fld_15
    have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) ^ 2 = H X := aux_eq_lem_12804 hX.1
    have h_step_1937 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) ≤ √sc.T := by
      apply Real.le_sqrt_of_sq_le; linarith
    have hip : aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 X) ≤ 2 * sc.T := by
      have hcs := le_abs_self (aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 X))
      have hcs' := aux_le_lem_2748 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 X)
      have aux_sym_8200 : aux_sym_2804 (J.Y X) * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) ≤ 2 * √sc.T * √sc.T :=
        mul_le_mul hA h_step_1937 (aux_sym_6881 _) (by positivity)
      have : 2 * √sc.T * √sc.T = 2 * sc.T := by rw [mul_assoc, ← sq, hsq]
      linarith
    have h_step_40367 : 100 * sc.e * sc.T ≤ 100 := by linarith
    have := (abs_le.mp habs).1
    linarith
  set s := √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) ^ 2 + 2 * integralNnrealFinsetDef_3 sc.n a) with h_step_18713
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have aux_sym_4074 : s ^ 2 = (aux_sym_2804 (J.Y X) + sc.e) ^ 2 + aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) ^ 2 + 2 * integralNnrealFinsetDef_3 sc.n a :=
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [aux_sym_7333]))
  have h_step_49251 : s ≤ 2 * sc.T := by
    have h_step_27670 : (aux_sym_2804 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hA, h_step_38886]) 2
    have h_step_19585 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
      have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
      rw [this, hsq]
    have hN2 : aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ aux_sym_6804 hN 2
    have h_step_256 : (aux_sym_2804 (J.Y X) + sc.e) ^ 2 + aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) ^ 2 + 2 * integralNnrealFinsetDef_3 sc.n a ≤
        (2 * sc.T) ^ 2 := by
      have h_step_23329 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
      nlinarith [h_step_27670, h_step_19585, hN2, h_step_35219, h_step_41071]
    rw [h_step_18713, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_step_256
  have aux_sym_4200 : (sc.e + s + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by
    ring
  have h_step_4906 : s ^ 2 = aux_sym_2804 (J.Y X) ^ 2 + 2 * (aux_sym_2804 (J.Y X) * sc.e) + sc.e * sc.e +
      aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) ^ 2 + 2 * integralNnrealFinsetDef_3 sc.n a := by rw [aux_sym_4074]; ring
  have h1 : aux_sym_2804 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_49251 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_step_27575 he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_step_41071 he.le
  have h5 : sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show sc.T ≤ sc.T ^ 2 by
      have := mul_le_mul_of_nonneg_left aux_sym_9572 aux_sym_4786.le; linarith) he.le
    linarith
  have aux_sym_10106 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left aux_sym_9572 he.le
    linarith
  have h_step_52904 : 0 ≤ sc.e * sc.T := by positivity
  have e1 : 2 * sc.T * sc.e = 2 * (sc.e * sc.T) := by ring
  have e2 : sc.T / 10 * sc.e = (sc.e * sc.T) / 10 := by ring
  linarith only [key, aux_sym_4200, h_step_4906, h1, h2, h3, h4, h5, aux_sym_10106, h_step_52904, e1, e2]

end aux_sym_9833
