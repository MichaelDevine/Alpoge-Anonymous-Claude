module

public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Measure.MeasureZmodDistDefs
import Proofs.Metric.DistNnrealFinsetLe12
import Proofs.Polynomial.PolyMatrixLogLe3
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureIntegralMatrix9
import Proofs.Matrix.MatrixDetFinsetEq7
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterDist26
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureDistNnrealNeZero2
import Proofs.Measure.MeasureFilterDistLe23

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.MatrixDetNs15

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private theorem sum_le_lem_66 {A : aux_sym_279} {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ ∑ v, aux_sym_2804 (D.z v) := by
  let D' : aux_sym_10033.AuxStruct29 A.M k :=
    { g := D.g, det := D.det, aux_sym_6434 := D.aux_sym_6434, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => aux_sym_1256.AuxNs6519.aux_lem_8914 }
  have h_step_10213 : D'.aux_sym_5734 = 0 := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, D']
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := aux_sym_1256.aux_eq_lem_4943 A
  have h_step_46732 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p).aux_sym_2728 ≤ 0 := by
    have h := AuxNs4796.aux_le_lem_2853 (D'.aux_lem_3719 hp)
    rwa [h_step_10213, Nat.cast_zero] at h
  have h_step_47938 : (D'.aux_sym_228.aux_sym_347 p).aux_sym_181 = 0 := by
    rw [D'.sum_eq_lem_765 hp]
    simp [D', aux_sym_6440.aux_sym_8397]
  have hsq := aux_sym_6440.aux_eq_lem_10909 hm (D'.aux_sym_228.aux_sym_347 p)
  have h0 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) = 0 := by
    have hc0 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p).aux_sym_2728 = 0 := le_antisymm h_step_46732 (aux_sym_6881 _)
    rw [hc0, h_step_47938] at hsq
    have h2 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := aux_sym_10033.dist_sum_le_lem_20 D D' rfl p hp
  calc aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ dist (D.aux_sym_228.aux_sym_347 p) (D'.aux_sym_228.aux_sym_347 p) + aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) := aux_sym_1256.AuxNs4126.dist_le_lem_343 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, aux_sym_2804 (D.z v) := rfl

private theorem nnreal_eq_lem_15 {w : aux_sym_9833.AuxNs1686} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : aux_sym_740 u (R / t)) : (t • u).aux_decl_133 (R : ℝ≥0) = t • u := by
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ aux_sym_9449, neg_mul, div_mul_cancel₀ _ aux_sym_9449.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) aux_sym_9449

private theorem dist_le_lem_252 {w : aux_sym_9833.AuxNs1686} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : aux_sym_740 u (R / t)) (hud : dist u x ≤ o) :
    dist (aux_sym_10033.aux_decl_664 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have aux_sym_3783 : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R (t • x)) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • x).aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [nnreal_eq_lem_15 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (aux_sym_10033.aux_decl_664 R (t • x)) ((t • x).aux_decl_133 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (aux_sym_10033.aux_decl_664 R (t • x)) ((t • x).aux_decl_133 (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem aux_lem_32340 {w : aux_sym_9833.AuxNs1686} {u : w.A.M.F} {R R' : ℝ} (hu : aux_sym_740 u R) (h : R ≤ R') :
    aux_sym_740 u R' := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt h ha)⟩
  rw [← h1]
  exact u.anti (by linarith)

private theorem aux_le_lem_2608 (v : AuxNs269) : (3 : ℝ) ≤ aux_sym_4323 v ∧ (aux_sym_4323 v : ℝ) ≤ 4 := by
  cases v <;> norm_num [aux_sym_4323]

private theorem aux_lem_3148 : auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

private theorem aux_le_lem_6167 {C₀ ϖ aux_sym_8766 aux_sym_8303 M L aux_sym_491 aux_sym_4686 h_step_46820 aux_sym_480 : ℝ} (hϖ : 1 ≤ ϖ) (hL : 0 ≤ L)
    (h_step_45125 : 0 ≤ aux_sym_480) (h_step_18731 : aux_sym_491 * Real.log (6 * aux_sym_491) = L * ϖ) (h_step_49687 : h_step_46820 ≤ ϖ * aux_sym_8766 + 3 * ϖ * aux_sym_8303)
    (h_step_22641 : aux_sym_480 ≤ 75 * ϖ ^ 2 * M ^ 2)
    (hDF : aux_sym_4686 ≤ h_step_46820 + C₀ * 3 * Real.log (2 * 2) * aux_sym_480 + C₀ * 3 * aux_sym_491 * Real.log (2 * 3 * aux_sym_491)) :
    aux_sym_4686 / (3 * ϖ) ≤ aux_sym_8766 / 3 + aux_sym_8303 + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L := by
  have h_step_47700 : 0 < ϖ := by linarith
  have aux_sym_9176 : 0 ≤ |C₀| := abs_nonneg C₀
  have h_step_25706 : Real.log (2 * 2) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 2 by norm_num)
    linarith
  have h_step_8541 : 0 ≤ Real.log (2 * 2) := Real.log_nonneg (by norm_num)
  have aux_sym_9572 : C₀ * 3 * Real.log (2 * 2) * aux_sym_480 ≤ |C₀| * 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
    have h1 : C₀ * (3 * Real.log (2 * 2) * aux_sym_480) ≤ |C₀| * (3 * Real.log (2 * 2) * aux_sym_480) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
    have h2 : 3 * Real.log (2 * 2) * aux_sym_480 ≤ 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
      have h3 : Real.log (2 * 2) * aux_sym_480 ≤ 3 * (75 * ϖ ^ 2 * M ^ 2) :=
        mul_le_mul h_step_25706 h_step_22641 h_step_45125 (by norm_num)
      linarith
    have h4 : |C₀| * (3 * Real.log (2 * 2) * aux_sym_480) ≤ |C₀| * (3 * 3 * (75 * ϖ ^ 2 * M ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 aux_sym_9176
    linarith
  have h_step_6550 : Real.log (2 * 3 * aux_sym_491) = Real.log (6 * aux_sym_491) := by norm_num
  have aux_sym_10464 : C₀ * 3 * aux_sym_491 * Real.log (2 * 3 * aux_sym_491) ≤ |C₀| * 3 * (L * ϖ) := by
    rw [h_step_6550, mul_assoc, h_step_18731]
    have : 0 ≤ 3 * (L * ϖ) := by positivity
    calc C₀ * 3 * (L * ϖ) = C₀ * (3 * (L * ϖ)) := by ring
      _ ≤ |C₀| * (3 * (L * ϖ)) := mul_le_mul_of_nonneg_right (le_abs_self C₀) this
      _ = |C₀| * 3 * (L * ϖ) := by ring
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem aux_le_lem_7700 {C₀ ϖ h_step_55885 aux_sym_5163 δ aux_sym_8766 aux_sym_8303 M L Dc : ℝ} (hϖ : 1 ≤ ϖ) (h_step_43680 : 0 ≤ aux_sym_5163) (hδ : 0 ≤ δ)
    (hsC : 0 ≤ aux_sym_8766) (h_step_12023 : 0 ≤ aux_sym_8303) (hL : 0 ≤ L) (hM : 0 ≤ ϖ * M ^ 2)
    (h_step_3241 : Dc ≤ aux_sym_8766 / 3 + aux_sym_8303 + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L) :
    3 * (h_step_55885 + (4 * aux_sym_5163 + δ) + 5 / ϖ) + δ ≤ 3 * h_step_55885 + (700 * |C₀| + 100) * (aux_sym_5163 + δ + 1 / ϖ) ∧
    3 * Dc + aux_sym_8303 ≤ aux_sym_8766 + (700 * |C₀| + 100) * (ϖ * M ^ 2 + L + aux_sym_8303) ∧
    3 * ((4 * aux_sym_5163 + δ) + 10 / ϖ) + δ ≤ (700 * |C₀| + 100) * (aux_sym_5163 + δ + 1 / ϖ) ∧
    Dc ≤ (700 * |C₀| + 100) * (aux_sym_8766 + ϖ * M ^ 2 + L + aux_sym_8303) := by
  have aux_sym_9176 : 0 ≤ |C₀| := abs_nonneg C₀
  have hu : 0 ≤ 1 / ϖ := by positivity
  have h5 : 5 / ϖ = 5 * (1 / ϖ) := by ring
  have h_step_42554 : 10 / ϖ = 10 * (1 / ϖ) := by ring
  have hp1 : 0 ≤ |C₀| * (aux_sym_5163 + δ + 1 / ϖ) := by positivity
  have hp2 : 0 ≤ |C₀| * (ϖ * M ^ 2) := mul_nonneg aux_sym_9176 hM
  have hp3 : 0 ≤ |C₀| * L := mul_nonneg aux_sym_9176 hL
  have h_step_24319 : 0 ≤ |C₀| * aux_sym_8303 := mul_nonneg aux_sym_9176 h_step_12023
  have aux_sym_8215 : 0 ≤ |C₀| * aux_sym_8766 := mul_nonneg aux_sym_9176 hsC
  rw [h5, h_step_42554]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem log_sum_le_lem_10 : ∃ C₀ : ℝ, ∀ (w : aux_sym_9833.AuxNs1686) (aux_sym_9820 : Fin 3 → w.A.M.F) (aux_sym_491 : ℕ)
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_9820 v) aux_sym_491), (∀ v, w.A.AuxNs1526 (aux_sym_9820 v)) → 1 ≤ aux_sym_491 →
    w.d.D ((AuxNs207.auxDef_7061 aux_sym_11033 aux_sym_9820 aux_sym_491 hz).aux_sym_228.aux_sym_347 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) ≤
      ∑ v, w.d.D (aux_sym_9820 v) + C₀ * 3 * Real.log (2 * 2) * ∑ v, aux_sym_2804 (aux_sym_9820 v) ^ 2 +
        C₀ * 3 * aux_sym_491 * Real.log (2 * 3 * aux_sym_491) := by
  obtain ⟨C₀, hC₀⟩ := aux_sym_10207.aux_sym_4778.AuxNs6776.log_sum_le_lem_41
  refine ⟨C₀, fun w aux_sym_9820 aux_sym_491 hz hfin h_step_32113 => ?_⟩
  have h_step_5611 : ∀ v : Fin 3, (AuxNs207.auxDef_7061 aux_sym_11033 aux_sym_9820 aux_sym_491 hz).g v =
      aux_sym_9362 ℚ (aux_sym_10207.aux_sym_4778.aux_sym_3825 ((![0, 1, 2] : Fin 3 → ℤ) v)) := fun v => rfl
  have aux_sym_3753 : ∀ v : Fin 3, (aux_sym_10207.aux_sym_4778.aux_sym_3825 ((![0, 1, 2] : Fin 3 → ℤ) v)).det = 1 := fun v => by
    simp [aux_sym_10207.aux_sym_4778.aux_sym_3825, Matrix.det_fin_two]
  have aux_sym_7917 : ∀ v : Fin 3, aux_sym_109 (aux_sym_10207.aux_sym_4778.aux_sym_3825 ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold aux_sym_109
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases v <;> fin_cases i <;> fin_cases l <;> simp [aux_sym_10207.aux_sym_4778.aux_sym_3825]
  let E : aux_sym_279.AuxNs3693 w.A 3 := aux_sym_279.AuxNs3693.mk (AuxNs207.auxDef_7061 aux_sym_11033 aux_sym_9820 aux_sym_491 hz)
    (fun v => aux_sym_10207.aux_sym_4778.aux_sym_3825 ((![0, 1, 2] : Fin 3 → ℤ) v)) h_step_5611 aux_sym_3753 hfin 2 aux_sym_7917
  have hsone := hC₀ w.A w.d 3 E ![0, 1, 2] 2 aux_sym_491 (by norm_num) aux_sym_11033 (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) h_step_32113
  have hoff : (AuxNs207.auxDef_7061 aux_sym_11033 aux_sym_9820 aux_sym_491 hz).aux_sym_10349 ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_5611]
    fin_cases v <;> simp [aux_sym_10207.aux_sym_4778.aux_sym_3825]
  have h_step_34955 : (AuxNs207.auxDef_7061 aux_sym_11033 aux_sym_9820 aux_sym_491 hz).aux_sym_228.aux_sym_347 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = E.aux_sym_347 (1, 0) := by
    rw [show (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = ((1 : ℚ), (0 : ℚ)) by simp]
    exact aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ hoff
  rw [h_step_34955]
  push_cast at hsone
  exact hsone

private theorem le_of_nnreal_lem_59 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] (ϖ : ℝ≥0) (hϖ : 1 ≤ ϖ) (aux_sym_491 : ℕ)
    (y : Fin 3 → AuxStruct302 w Γ) (X₀ : aux_sym_1797 → Γ) (h_step_36059 : AuxNs2909 X₀) {R o b : ℝ} (D : Fin 3 → ℝ)
    (hy : ∀ v, AuxNs243 (y v) R (D v) o) (hR : R ≤ aux_sym_491 / ϖ) (hb : ∀ v, aux_sym_2804 ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ b) :
    aux_sym_2804 ((AuxStruct302.smul 3 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ aux_sym_491 y)).Y X₀) ≤ 3 * (2 * (ϖ * o) + 1 + b) / ϖ := by
  have h_step_44170 : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have h_step_47700 : (0 : ℝ) < ϖ := by linarith
  have h_step_2318 : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_step_47700
  show aux_sym_2804 ((3 : ℝ≥0) • AuxNs207.nnrealDef_80 aux_sym_11033 (1, 0) ϖ aux_sym_491 y X₀) ≤ _
  unfold AuxNs207.nnrealDef_80
  rw [aux_eq_lem_14871, aux_eq_lem_14871]
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have hp : (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) ≠ 0 := by simp
  have h_step_46732 := aux_sym_6440.aux_eq_lem_10909 hm ((AuxNs207.nnrealDef_29 aux_sym_11033 ϖ aux_sym_491 y X₀).aux_sym_228.aux_sym_347 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)))
  have h_step_41493 : aux_sym_2804 ((AuxNs207.nnrealDef_29 aux_sym_11033 ϖ aux_sym_491 y X₀).aux_sym_228.aux_sym_347 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).aux_sym_2728 ≤
      aux_sym_2804 ((AuxNs207.nnrealDef_29 aux_sym_11033 ϖ aux_sym_491 y X₀).aux_sym_228.aux_sym_347 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) := by
    refine (pow_le_pow_iff_left₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ((AuxNs207.nnrealDef_29 aux_sym_11033 ϖ aux_sym_491 y X₀).aux_sym_228.aux_sym_347 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).aux_sym_181]
  have hG := sum_le_lem_66 (AuxNs207.nnrealDef_29 aux_sym_11033 ϖ aux_sym_491 y X₀) hp
  have aux_sym_9320 : ∀ v, aux_sym_2804 ((AuxNs207.nnrealDef_29 aux_sym_11033 ϖ aux_sym_491 y X₀).z v) ≤ 2 * (ϖ * o) + 1 + b := by
    intro v
    show aux_sym_2804 (aux_sym_10033.aux_decl_664 aux_sym_491 ((ϖ : ℝ≥0) • (y v).Y X₀)) ≤ _
    obtain ⟨u, hu, hud⟩ := hy v X₀ h_step_36059
    have hd := dist_le_lem_252 h_step_2318 (aux_lem_32340 hu.range hR) hud
    have h1 := aux_sym_1256.AuxNs4126.dist_le_lem_343 (aux_sym_10033.aux_decl_664 aux_sym_491 ((ϖ : ℝ≥0) • (y v).Y X₀)) ((ϖ : ℝ≥0) • (y v).Y X₀)
    linarith [hb v]
  rw [Fin.sum_univ_three] at hG
  have hsum := add_le_add (add_le_add (aux_sym_9320 0) (aux_sym_9320 1)) (aux_sym_9320 2)
  have key : aux_sym_2804 ((AuxNs207.nnrealDef_29 aux_sym_11033 ϖ aux_sym_491 y X₀).aux_sym_228.aux_sym_347 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).aux_sym_2728 ≤
      3 * (2 * (ϖ * o) + 1 + b) := by linarith
  simp only [Int.cast_one, Int.cast_zero] at key
  push_cast
  rw [le_div_iff₀ h_step_47700]
  have e : (3 : ℝ) * ((3 * (ϖ : ℝ))⁻¹ *
      aux_sym_2804 ((AuxNs207.nnrealDef_29 aux_sym_11033 ϖ aux_sym_491 y X₀).aux_sym_228.aux_sym_347 ((1 : ℚ), (0 : ℚ))).aux_sym_2728) * ϖ =
      aux_sym_2804 ((AuxNs207.nnrealDef_29 aux_sym_11033 ϖ aux_sym_491 y X₀).aux_sym_228.aux_sym_347 ((1 : ℚ), (0 : ℚ))).aux_sym_2728 := by
    field_simp
  rw [e]
  exact key

private theorem aux_le_lem_8262 {C₀ ϖ ν aux_sym_5163 δ : ℝ} (hϖ : 1 ≤ ϖ) (hν : 0 ≤ ν) (h_step_43680 : 0 ≤ aux_sym_5163)
    (hδ1 : δ ≤ 1) : 3 * (2 * (ϖ * (4 * aux_sym_5163 + δ)) + 1 + 4 * ϖ * ν) / ϖ ≤ (700 * |C₀| + 100) * (ν + aux_sym_5163 + 1) := by
  have h_step_47700 : 0 < ϖ := by linarith
  have aux_sym_9176 : 0 ≤ |C₀| := abs_nonneg C₀
  rw [div_le_iff₀ h_step_47700]
  have h1 : 0 ≤ |C₀| * (ν + aux_sym_5163 + 1) * ϖ := by positivity
  have h2 : ϖ * δ ≤ ϖ := by nlinarith
  nlinarith [mul_nonneg h_step_47700.le hν, mul_nonneg h_step_47700.le h_step_43680]

theorem log_nnreal_le_lem_34 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : aux_sym_9833.AuxNs1686) {Γ : Type} [Fintype Γ] {S S₁ δ : ℝ}, AuxStruct74 S S₁ δ →
    ∀ (ϖ : ℝ≥0), 1 ≤ ϖ → ∀ (aux_sym_491 : ℕ) (z : AuxNs269 → AuxStruct302 w Γ) (aux_sym_1382 : AuxNs269 → ℝ) {aux_sym_3135 aux_sym_5163 ν : ℝ},
    0 ≤ aux_sym_3135 → 0 ≤ aux_sym_5163 → 0 ≤ ν → (∀ i, 0 ≤ aux_sym_1382 (aux_sym_1160 i)) →
    (∀ i, AuxNs243 (z (aux_sym_1160 i)) aux_sym_3135 (aux_sym_1382 (aux_sym_1160 i)) aux_sym_5163) → (∀ i, aux_sym_1607 (z (aux_sym_1160 i)) ≤ ν) →
    (ϖ : ℝ) * (4 * aux_sym_3135 + 4 * aux_sym_5163 + 2) + 4 ≤ aux_sym_491 → (aux_sym_491 : ℝ) / ϖ + 4 * aux_sym_3135 + 4 * aux_sym_5163 + 10 ≤ S₁ →
    C * (∑ i, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_1382 (aux_sym_1160 i) + ϖ * (ν + aux_sym_5163 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ +
      S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 →
    AuxNs243 (nnrealDef_221 ϖ aux_sym_491 z) (3 * (aux_sym_491 / ϖ) + C * (aux_sym_5163 + δ + 1 / ϖ))
            (∑ i, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_1382 (aux_sym_1160 i) +
              C * (ϖ * (ν + aux_sym_5163 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ + S₁ ^ 6 * Real.log S))
            (C * (aux_sym_5163 + δ + 1 / ϖ)) ∧
      aux_sym_1607 (nnrealDef_221 ϖ aux_sym_491 z) ≤ C * (ν + aux_sym_5163 + 1) := by
  obtain ⟨C₀, hC₀⟩ := log_sum_le_lem_10
  refine ⟨700 * |C₀| + 100, by linarith [abs_nonneg C₀], ?_⟩
  intro w Γ _ S S₁ δ hr ϖ hϖ aux_sym_491 z aux_sym_1382 aux_sym_3135 aux_sym_5163 ν h_step_10338 h_step_43680 hν hDz hzr h_step_45960 h_step_44942 hS₁ hS
  have aux_sym_9176 : 0 ≤ |C₀| := abs_nonneg C₀
  have h_step_44170 : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have h_step_47700 : (0 : ℝ) < ϖ := by linarith
  have h_step_14824 : (10 : ℝ) ^ 9 ≤ S₁ := hr.fld_2679
  have h_step_4953 : (100 : ℝ) ≤ S := hr.fld_1307
  have hδ1 : δ ≤ 1 := hr.fld_2776
  have aux_sym_6035 : 0 ≤ δ := le_trans (by positivity) hr.fld_1423
  have h_step_14377 : (4 : ℝ) ≤ aux_sym_491 := by nlinarith
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_12023 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_step_39578
  have h_step_33487 : 0 ≤ Real.log (6 * aux_sym_491) := Real.log_nonneg (by linarith)
  have h_step_40940 : 0 ≤ (aux_sym_491 : ℝ) * Real.log (6 * aux_sym_491) / ϖ := by positivity
  have aux_sym_7333 : 0 ≤ (ϖ : ℝ) * (ν + aux_sym_5163 + 1) ^ 2 := by positivity
  have h_step_19795 := fun i : Fin 3 => aux_le_lem_2608 (aux_sym_1160 i)
  have h_step_1239 : 0 ≤ ∑ i, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_1382 (aux_sym_1160 i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(h_step_19795 i).1]) (hDz i)
  have h_step_25259 : 0 ≤ ∑ i, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_1382 (aux_sym_1160 i) + ϖ * (ν + aux_sym_5163 + 1) ^ 2 +
      aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ + S₁ ^ 6 * Real.log S := by linarith
  have h_step_34892 : ∑ i, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_1382 (aux_sym_1160 i) + ϖ * (ν + aux_sym_5163 + 1) ^ 2 + aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ +
      S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 :=
    le_trans (le_mul_of_one_le_left h_step_25259 (by linarith)) hS
  have h_step_23944 : aux_sym_3135 ≤ S₁ := by
    have : 0 ≤ (aux_sym_491 : ℝ) / ϖ := by positivity
    linarith
  have h_step_45246 : ∀ i, aux_sym_1382 (aux_sym_1160 i) ≤ S / 10 ^ 9 := by
    intro i
    have h1 : aux_sym_1382 (aux_sym_1160 i) ≤ (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_1382 (aux_sym_1160 i) :=
      le_mul_of_one_le_left (hDz i) (by linarith [(h_step_19795 i).1])
    have h2 : (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_1382 (aux_sym_1160 i) ≤ ∑ j, (aux_sym_4323 (aux_sym_1160 j) : ℝ) * aux_sym_1382 (aux_sym_1160 j) :=
      Finset.single_le_sum (f := fun j => (aux_sym_4323 (aux_sym_1160 j) : ℝ) * aux_sym_1382 (aux_sym_1160 j))
        (fun j _ => mul_nonneg (by linarith [(h_step_19795 j).1]) (hDz j)) (Finset.mem_univ i)
    linarith
  let y : Fin 3 → AuxStruct302 w Γ := fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (z (aux_sym_1160 i))
  have hyR : ∀ i, AuxNs243 (y i) (4 * aux_sym_3135 + δ) ((aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_1382 (aux_sym_1160 i) + S₁ ^ 6 * Real.log S)
      (4 * aux_sym_5163 + δ) := by
    intro i
    have h := AuxNs207.aux_lem_31831 hr (aux_sym_4323 (aux_sym_1160 i)) (by linarith [(h_step_19795 i).2]) h_step_23944 (h_step_45246 i) (hzr i)
    have hR' : (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_3135 ≤ 4 * aux_sym_3135 := mul_le_mul_of_nonneg_right (h_step_19795 i).2 h_step_10338
    have ho' : (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_5163 ≤ 4 * aux_sym_5163 := mul_le_mul_of_nonneg_right (h_step_19795 i).2 h_step_43680
    exact AuxNs207.aux_lem_32701 h (by linarith) le_rfl (by linarith)
  have h_step_48482 : (ϖ : ℝ) * δ ≤ ϖ * 1 := mul_le_mul_of_nonneg_left hδ1 h_step_47700.le
  have h_step_33915 : (ϖ : ℝ) * ((4 * aux_sym_3135 + δ) + (4 * aux_sym_5163 + δ)) + 4 ≤ aux_sym_491 := by linarith
  have h_step_47396 : 4 * aux_sym_3135 + δ ≤ aux_sym_491 / ϖ := by
    rw [le_div_iff₀ h_step_47700]
    have : (4 * aux_sym_3135 + δ) * ϖ ≤ (4 * aux_sym_3135 + 4 * aux_sym_5163 + 2) * ϖ :=
      mul_le_mul_of_nonneg_right (by linarith) h_step_47700.le
    linarith
  rcases em (∃ X₀ : aux_sym_1797 → Γ, AuxNs2909 X₀) with ⟨X₀, h_step_36059⟩ | hno
  swap
  · refine ⟨fun X hX => absurd ⟨X, hX⟩ hno, ?_⟩
    have h0 : aux_sym_1607 (nnrealDef_221 ϖ aux_sym_491 z) = 0 := by simp [AuxNs207.aux_sym_1607, hno]
    rw [h0]
    positivity
  obtain ⟨aux_sym_9820, hz, hfin, h_step_18121, hdist, h_step_25907⟩ := DistNnrealNs8.dist_le_of_nnreal_lem_6 (k := 3) (by norm_num) aux_sym_11033 hϖ
    (R₀ := aux_sym_491) (z := y) (fun i => (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_1382 (aux_sym_1160 i) + S₁ ^ 6 * Real.log S) hyR h_step_33915 X₀ h_step_36059
  have hc := h_step_25907 (1, 0) aux_lem_3148
  simp only [Nat.cast_ofNat] at hc
  have aux_sym_4595 : ∀ v, aux_sym_2804 ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ 4 * ϖ * ν := by
    intro v
    have h2 : aux_sym_2804 ((ϖ : ℝ≥0) • (y v).Y X₀) = ϖ * (aux_sym_4323 (aux_sym_1160 v) * aux_sym_2804 ((z (aux_sym_1160 v)).Y X₀)) := by
      show aux_sym_2804 (ϖ • (aux_sym_4323 (aux_sym_1160 v) • (z (aux_sym_1160 v)).Y X₀)) = _
      rw [aux_eq_lem_14871, aux_eq_lem_14871]
    have h3 : aux_sym_2804 ((z (aux_sym_1160 v)).Y X₀) ≤ ν := by rw [← AuxNs207.aux_eq_lem_14495 _ X₀ h_step_36059]; exact h_step_45960 v
    have h5 : (aux_sym_4323 (aux_sym_1160 v) : ℝ) * aux_sym_2804 ((z (aux_sym_1160 v)).Y X₀) ≤ 4 * ν :=
      calc (aux_sym_4323 (aux_sym_1160 v) : ℝ) * aux_sym_2804 ((z (aux_sym_1160 v)).Y X₀) ≤ 4 * aux_sym_2804 ((z (aux_sym_1160 v)).Y X₀) :=
            mul_le_mul_of_nonneg_right (h_step_19795 v).2 (aux_sym_6881 _)
        _ ≤ 4 * ν := by linarith
    rw [h2]
    calc (ϖ : ℝ) * (aux_sym_4323 (aux_sym_1160 v) * aux_sym_2804 ((z (aux_sym_1160 v)).Y X₀)) ≤ ϖ * (4 * ν) :=
          mul_le_mul_of_nonneg_left h5 h_step_47700.le
      _ = 4 * ϖ * ν := by ring
  have h_step_27475 : 0 ≤ (ϖ : ℝ) * ν := mul_nonneg h_step_47700.le hν
  have h_step_20618 : 0 ≤ (ϖ : ℝ) * aux_sym_5163 := mul_nonneg h_step_47700.le h_step_43680
  have h_step_737 : ∀ v, aux_sym_2804 (aux_sym_9820 v) ≤ 5 * ϖ * (ν + aux_sym_5163 + 1) := by
    intro v
    have h1 := aux_sym_1256.AuxNs4126.dist_le_lem_343 (aux_sym_9820 v) ((ϖ : ℝ≥0) • (y v).Y X₀)
    have h4 := hdist v
    have aux_sym_10106 := aux_sym_4595 v
    linarith
  have h_step_32113 : 1 ≤ aux_sym_491 := by exact_mod_cast (show (1 : ℝ) ≤ aux_sym_491 by linarith)
  have hF := hC₀ w aux_sym_9820 aux_sym_491 hz hfin h_step_32113
  have h_step_49687 : ∑ v, w.d.D (aux_sym_9820 v) ≤ ϖ * ∑ i, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_1382 (aux_sym_1160 i) +
      3 * ϖ * (S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (aux_sym_9820 v) ≤ ∑ v, (ϖ : ℝ) * ((aux_sym_4323 (aux_sym_1160 v) : ℝ) * aux_sym_1382 (aux_sym_1160 v) + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => h_step_18121 v
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp
          ring
  have h_step_22641 : ∑ v, aux_sym_2804 (aux_sym_9820 v) ^ 2 ≤ 75 * ϖ ^ 2 * (ν + aux_sym_5163 + 1) ^ 2 := by
    calc ∑ v, aux_sym_2804 (aux_sym_9820 v) ^ 2 ≤ ∑ _v : Fin 3, (5 * ϖ * (ν + aux_sym_5163 + 1)) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (aux_sym_6881 _) (h_step_737 v) 2
      _ = _ := by simp; ring
  have h_step_13776 : 0 ≤ ∑ v, aux_sym_2804 (aux_sym_9820 v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_step_18731 : (aux_sym_491 : ℝ) * Real.log (6 * aux_sym_491) = (aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ) * ϖ := by
    field_simp
  have h_step_49078 := aux_le_lem_6167 h_step_44170 h_step_40940 h_step_13776 h_step_18731 h_step_49687 h_step_22641 hF
  obtain ⟨hA1, hA2, aux_sym_5044, aux_sym_9466⟩ := aux_le_lem_7700 (h_step_55885 := aux_sym_491 / ϖ) h_step_44170 h_step_43680 aux_sym_6035 h_step_1239 h_step_12023 h_step_40940 aux_sym_7333 h_step_49078
  have h5 : 5 / (ϖ : ℝ) ≤ 5 := by
    rw [div_le_iff₀ h_step_47700]
    linarith
  have hcR : (aux_sym_491 : ℝ) / ϖ + (4 * aux_sym_5163 + δ) + 5 / ϖ ≤ S₁ := by linarith
  have h3 := AuxNs207.aux_lem_31831 hr 3 (by norm_num; linarith) hcR (by linarith) hc
  refine ⟨AuxNs207.aux_lem_32701 h3 hA1 hA2 aux_sym_5044, ?_⟩
  rw [AuxNs207.aux_eq_lem_14495 _ X₀ h_step_36059]
  exact le_trans (le_of_nnreal_lem_59 ϖ hϖ aux_sym_491 y X₀ h_step_36059 _ hyR h_step_47396 aux_sym_4595) (aux_le_lem_8262 h_step_44170 hν h_step_43680 hδ1)

end aux_sym_10207.AuxNs259.MatrixDetNs15
