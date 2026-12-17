module
public import Proofs.Measure.MeasurableMeasureIntegralEq50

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

set_option maxHeartbeats 800000 in
theorem AuxNs1686.AuxNs3805.le_of_nnreal_lem_165 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    |aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 X) - integralNnrealFinsetDef_3 sc.n a| ≤ 100 * sc.e * sc.T := by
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
  have h_step_7959 : Real.log q ≤ sc.T := J.log_fld_15
  have hH : H X = Real.log q := by rw [AuxNs2909.H hX, ZMod.card]
  have aux_sym_4641 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) ^ 2 = Real.log q := by rw [aux_eq_lem_12804 hX.1, hH]
  have h_step_31768 : 0 ≤ Real.log q := by rw [← aux_sym_4641]; positivity
  have h_step_37854 : 0 ≤ aux_sym_2804 (J.Y X) := aux_sym_6881 _
  have hA : aux_sym_2804 (J.Y X) ≤ 2 * √sc.T := J.aux_sym_9458 w hX
  have aux_sym_7333 : 0 ≤ integralNnrealFinsetDef_3 sc.n a := by
    unfold integralNnrealFinsetDef_3
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have h_step_8986 : 4 * sc.e / sc.T ≤ sc.e / 25 := by
    rw [div_le_div_iff₀ aux_sym_4786 (by norm_num)]; nlinarith
  have hN : sc.ω.AuxNs6603 sc.e _ := J.names X hX
  obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists _ hN (by linarith)
  obtain ⟨E, h1, hE⟩ := J.zmod_dist_le_of_nnreal_lem_5 w hX hP hQ
  have h_step_46358 : aux_sym_2804 (aux_sym_9505 (w.A.res P) X) ^ 2 = Real.log q := by rw [aux_eq_lem_12804 hX.1, hH]
  have h_step_20682 : aux_sym_2804 (aux_sym_9505 (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [h_step_46358]; exact h_step_7959))
  have h_step_23599 := aux_sym_279.aux_le_lem_2150 P (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 X)
  rw [aux_eq_lem_6944 P hX.1, aux_sym_876 (w.A.auxDef_6224 P (J.Y X))] at h_step_23599
  have aux_sym_4717 := dist_le_lem_5 (aux_sym_9505 (w.A.res P) X) (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n a E)
  have aux_sym_8200 : aux_sym_2804 (aux_sym_9505 (w.A.res P) X) * dist (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n a E) ≤ √sc.T * sc.e :=
    mul_le_mul h_step_20682 h1 dist_nonneg (by positivity)
  have h_step_10671 : (aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T) ≤ (2 * √sc.T + 1) * (sc.e / 25) :=
    mul_le_mul (by linarith) h_step_8986 (by positivity) (by positivity)
  have h_step_55546 := abs_le.mp hE
  have h_step_53896 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_step_41071 he.le
  have h_step_30172 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have h_step_52904 : 0 ≤ sc.e * sc.T := by positivity
  have h_step_17066 : aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 X) ≤ integralNnrealFinsetDef_3 sc.n a + 100 * sc.e * sc.T := by
    linarith only [h_step_23599, aux_sym_4717, aux_sym_8200, h_step_55546.2, h_step_10671, h_step_53896, h_step_30172, h_step_52904]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 X) →
      dist (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n a E) ≤ sc.e) →
      dist (w.A.auxDef_6224 P (J.Y X)) (w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 X)) ≤ sc.e +
        √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * integralNnrealFinsetDef_3 sc.n a +
          2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (aux_sym_2804 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * integralNnrealFinsetDef_3 sc.n a +
          2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    obtain ⟨E, h1, hE⟩ := J.zmod_dist_le_of_nnreal_lem_5 w hX hP hQ
    rw [aux_eq_lem_6944 P hX.1]
    have h_step_11569 : aux_sym_2804 (aux_sym_9505 (w.A.res P) X) ^ 2 = Real.log q := by rw [aux_eq_lem_12804 hX.1, hH]
    have hnc : aux_sym_2804 (w.aux_decl_194 P sc.n a E) ≤ aux_sym_2804 (J.Y X) + sc.e := by
      have h_step_35581 := dist_triangle (w.aux_decl_194 P sc.n a E) (w.A.auxDef_6224 P (J.Y X)) 0
      have h_step_48525 : dist (w.aux_decl_194 P sc.n a E) (w.A.auxDef_6224 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
      have hr : aux_sym_2804 (w.A.auxDef_6224 P (J.Y X)) = aux_sym_2804 (J.Y X) := aux_sym_279.aux_eq_lem_7953 P _
      have hc0 : aux_sym_2804 (w.aux_decl_194 P sc.n a E) = dist (w.aux_decl_194 P sc.n a E) 0 := rfl
      have hr0 : aux_sym_2804 (w.A.auxDef_6224 P (J.Y X)) = dist (w.A.auxDef_6224 P (J.Y X)) 0 := rfl
      linarith
    have hc0 := aux_sym_6881 (w.aux_decl_194 P sc.n a E)
    have h_step_55546 := abs_le.mp hE
    rw [aux_sym_876] at h_step_55546
    have h_step_28296 : dist (w.aux_decl_194 P sc.n a E) (aux_sym_9505 (w.A.res P) X) ^ 2 ≤
        (aux_sym_2804 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * integralNnrealFinsetDef_3 sc.n a +
          2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
      rw [dist_lem, h_step_11569]; nlinarith
    refine ⟨?_, le_trans (sq_nonneg _) h_step_28296⟩
    calc dist (w.A.auxDef_6224 P (J.Y X)) (aux_sym_9505 (w.A.res P) X)
        ≤ dist (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n a E) + dist (w.aux_decl_194 P sc.n a E) (aux_sym_9505 (w.A.res P) X) :=
          dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le h_step_28296)
  have hM := AuxNs26.AuxNs6603.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have h_step_12408 := (hcone P hP hQ).2
  have h_step_43708 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact h_step_7959
  have hFa := aux_lem_15272 w hX.1 h_step_53037 he h_step_38886 h_step_43708
  rw [hsq] at hFa
  have h_step_6214 := J.approx X hX
  have h_step_28969 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_step_50304 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have h_step_26438 : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have h_step_29987 := aux_lt_lem_112 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT h_step_41943 he he1 sc.fld_1990 h_step_28969 h_step_50304
    (by positivity) h_step_26438 rfl rfl
  have h_step_589 := (by linarith only [h_step_29987, h_step_27575] : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_step_28969, h_step_38886]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_step_38886, h_step_41943, hT]
  have h_step_49122 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_step_28969, h_step_41943, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.le_of_dist_lem_6 h_step_6214 hFa he hS1 hS2 hK0 sc.ω hM h_step_589
  have h_step_21241 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have aux_sym_5782 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ aux_sym_5782]]
    exact Real.sqrt_sq he.le
  rw [h_step_21241, aux_sym_4641] at key
  have aux_sym_4074 := Real.sq_sqrt h_step_12408
  have hs0 := Real.sqrt_nonneg ((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * integralNnrealFinsetDef_3 sc.n a +
    2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T)))
  have h_step_27670 : (aux_sym_2804 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, h_step_38886]) 2
  have h_step_19585 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have h_step_34718 : (2 * √sc.T + 1) * (sc.e / 25) ≤ 1 := by
    have h_step_48525 : 2 * √sc.T + 1 ≤ sc.T := by linarith only [h_step_41071, hT]
    have h2' : sc.e / 25 ≤ 1 / sc.T := by linarith only [he1, he]
    calc (2 * √sc.T + 1) * (sc.e / 25) ≤ sc.T * (1 / sc.T) :=
          mul_le_mul h_step_48525 h2' (by positivity) aux_sym_4786.le
      _ = 1 := by field_simp
  have h_step_256 : (aux_sym_2804 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * integralNnrealFinsetDef_3 sc.n a +
      2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) ≤ (3 * √sc.T) ^ 2 := by
    have h_step_19666 : (3 * √sc.T) ^ 2 = 9 * sc.T := by
      have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
      rw [this, hsq]
    rw [h_step_19666]
    linarith only [h_step_27670, h_step_19585, h_step_10671, h_step_34718, h_step_7959, aux_sym_7333, h_step_41071, hT]
  have h_step_49251 : √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * integralNnrealFinsetDef_3 sc.n a +
      2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ≤ 3 * √sc.T := by
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_step_256
  have aux_sym_4200 : (sc.e + √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * integralNnrealFinsetDef_3 sc.n a +
      2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * integralNnrealFinsetDef_3 sc.n a +
      2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 + 28 * (√((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * integralNnrealFinsetDef_3 sc.n a +
      2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_step_4906 : √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * integralNnrealFinsetDef_3 sc.n a +
      2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 = aux_sym_2804 (J.Y X) ^ 2 + 2 * (aux_sym_2804 (J.Y X) * sc.e) + sc.e * sc.e + Real.log q -
      2 * integralNnrealFinsetDef_3 sc.n a + 2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by rw [aux_sym_4074]; ring
  have hb1 : aux_sym_2804 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * integralNnrealFinsetDef_3 sc.n a +
      2 * ((aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_49251 he.le
  have h_step_34045 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_step_27575 he.le
  have h_step_45524 : integralNnrealFinsetDef_3 sc.n a - 100 * sc.e * sc.T ≤ aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 X) := by
    linarith only [key, aux_sym_4200, h_step_4906, hb1, hb2, h_step_34045, h_step_53896, h_step_30172, h_step_10671, h_step_52904]
  rw [abs_le]
  constructor
  · linarith only [h_step_45524]
  · linarith only [h_step_17066]

end aux_sym_9833
