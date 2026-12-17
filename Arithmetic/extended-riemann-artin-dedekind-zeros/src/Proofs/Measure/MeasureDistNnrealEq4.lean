module

public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistNnrealLe10
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureDetPrimeNe2
import Proofs.Matrix.MatrixDetZmodEq20
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureZmodPrimeLe66
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1306

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

private theorem nnreal_eq_lem_76 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : aux_sym_10033.AuxNs2652 L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
      (fun _ => L) R (fun _ => hL)).aux_sym_228.aux_sym_347 p = (k : ℝ≥0) • L := by
  set D := matrixDetDef_15 (A := w.A) (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.aux_sym_127 = 1 := aux_eq_lem_4943 w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with h_step_50861
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = aux_sym_10033.aux_sym_439 (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, matrixDetDef_15, aux_sym_439, aux_sym_10033.aux_sym_439, N, ]
  have h_step_14260 : aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ k * aux_sym_2804 L := by
    have h1 := (AuxNs1028.dist_sum_le_lem_25 hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [AuxNs1028.aux_eq_lem_15758 hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, aux_sym_6129 (D.z v) L ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 p) L := aux_sym_10033.aux_sym_233 D p hp L
  have hsum : ∑ v, aux_sym_6129 (D.z v) L = k * aux_sym_2804 L ^ 2 := by
    have hz : ∀ v, aux_sym_6129 (D.z v) L = aux_sym_2804 L ^ 2 := fun _ => aux_sym_2604 L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := dist_lem (D.aux_sym_228.aux_sym_347 p) ((k : ℝ≥0) • L)
  rw [aux_eq_lem_14871, eq_of_nnreal_lem_359] at hd
  have hF0 := aux_sym_6881 (D.aux_sym_228.aux_sym_347 p)
  have h_step_14704 := aux_sym_6881 L
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ^ 2 ≤ (k * aux_sym_2804 L) ^ 2 := pow_le_pow_left₀ hF0 h_step_14260 2
  have hle : dist (D.aux_sym_228.aux_sym_347 p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.aux_sym_228.aux_sym_347 p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.aux_sym_228.aux_sym_347 p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem nnreal_eq_lem_15 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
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

private theorem dist_le_lem_252 {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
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

theorem of_nnreal_lem_299 {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : AuxStruct302 w Γ) {o : ℝ}
    (hR : AuxNs5581 y (R / t) o) :
    aux_sym_7087 (aux_sym_5632 hν pt t R fun _ => y) y (2 * o + 22 / t) := by
  intro X hX
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨u, hu, hud⟩ := hR X hX
  have ho : 0 ≤ o := le_trans dist_nonneg hud
  have aux_sym_2439 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := aux_sym_2202.1
    rw [e1, e2] at hg
    norm_num at hg
  set L := aux_sym_10033.aux_decl_664 R (t • y.Y X) with h_step_47527
  have hL : aux_sym_10033.AuxNs2652 L R := aux_sym_10033.aux_lem_6400 R _
  have h_step_23817 := nnreal_eq_lem_76 hν L R hL aux_sym_2439
  have hY : (aux_sym_5632 hν pt t R fun _ => y).Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L).aux_sym_2728 := by
    rw [← h_step_23817]
    rfl
  have h_step_47938 : (t • y.Y X).aux_sym_181 = 0 := by
    rw [aux_sym_6440.aux_sym_1080, y.mean X hX, mul_zero]
  have h_step_46732 : (t • y.Y X).aux_sym_2728 = t • y.Y X := by
    have h := aux_sym_1256.AuxNs284.dist_eq_lem_154 hm (t • y.Y X)
    rw [h_step_47938, abs_zero] at h
    exact dist_eq_zero.1 h
  have aux_sym_7550 : ((k : ℝ≥0) * t) ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') ht.ne'
  have h_step_44705 : y.Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).aux_sym_2728) := by
    rw [h_step_46732, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ aux_sym_7550, one_smul]
  rw [hY, aux_sym_6440.eq_of_nnreal_lem_268]
  calc dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.aux_sym_2728)) (y.Y X)
      = dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.aux_sym_2728))
          (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).aux_sym_2728)) := by rw [← h_step_44705]
    _ = (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * dist L.aux_sym_2728 (t • y.Y X).aux_sym_2728) := by
        rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
    _ ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * (2 * (t * o) + 1)) := by
        gcongr
        exact (aux_sym_6440.dist_le_lem_184 hm L (t • y.Y X)).trans (dist_le_lem_252 ht hu hud)
    _ = 2 * o + 1 / t := by
        have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
        push_cast
        field_simp
    _ ≤ 2 * o + 22 / t := by
        have : (1 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) aux_sym_9449.le
        linarith

end aux_sym_10207.AuxNs1306
