module

public import Proofs.Polynomial.PolyMatrix3
import Proofs.Measure.MeasurePolyMatrixEq23
import Proofs.Measure.MeasureIntegrableIntegralEq64
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasurePolyMatrixEq20
import Proofs.Measure.MeasureIntegralEnnrealLe
import Proofs.Prime.PrimeCoprimeLogEq5
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureIntegralFilterLe4
import Proofs.Measure.MeasurableMeasureIntegrable89
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Matrix.MatrixEnnrealEqZero2
import Proofs.Measure.MeasureMatrixTendsto17

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 MeasureTheory

private theorem finset_sum_eq_of_matrix_lem_2 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ}
    (D : aux_sym_10033.AuxStruct29 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ}
    (hz : AuxNs2652 z R) (h_step_10213 : 1 ≤ D.aux_sym_5734) :
    ∑ e ∈ Finset.range (2 * D.aux_sym_5734), (D.aux_sym_7152 (e + 1)).matrixDef_241 g z R = D.aux_sym_228.matrixDef_241 g z R + D.aux_sym_5734 * z.aux_sym_181 := by
  set f : ℝ → ℝ := fun a => (D.aux_sym_228.step a).matrixDef_241 g z R - if a < 0 then z.aux_sym_181 else 0 with hf
  have hint : Integrable f :=
    AuxNs784.integrable_lem_91 D.aux_sym_228 (fun b => b.matrixDef_241 g z R)
      (by
        show (AuxNs4727.const (⊥ : M.Sub Unit)).matrixDef_241 g z R = 0
        rw [AuxNs784.eq_of_matrix_det_lem_94 hg hz]; exact AuxNs6445.aux_eq_zero_lem_1174 _)
      (by
        show (AuxNs4727.const (⊤ : M.Sub Unit)).matrixDef_241 g z R = z.aux_sym_181
        rw [AuxNs784.eq_of_matrix_det_lem_94 hg hz]; exact aux_sym_6440.aux_eq_lem_4633 _)
  have h_step_22889 : (1 : ℝ) ≤ D.aux_sym_5734 := by exact_mod_cast h_step_10213
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((D.aux_sym_5734 : ℝ) - j - 1) (D.aux_sym_5734 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * D.aux_sym_5734)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hidx : ∀ j a, a ∈ s j → D.aux_sym_204 a = j + 1 := by
    intro j a ha
    simp only [hs, Set.mem_Ioc] at ha
    have hc : ⌈a⌉ = (D.aux_sym_5734 : ℤ) - j := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    simp only [aux_sym_10033.AuxStruct29.aux_sym_204, hc]; omega
  have hae : ∀ᵐ a : ℝ, a ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]; exact measure_singleton 0
  have aux_sym_1515 : ∀ j, ∫ a in s j, f a = (D.aux_sym_7152 (j + 1)).matrixDef_241 g z R - if D.aux_sym_5734 ≤ j then z.aux_sym_181 else 0 := by
    intro j
    rw [setIntegral_congr_ae measurableSet_Ioc
      (g := fun _ => (D.aux_sym_7152 (j + 1)).matrixDef_241 g z R - if D.aux_sym_5734 ≤ j then z.aux_sym_181 else 0) ?_]
    · simp [setIntegral_const, Real.volume_real_Ioc]
    · filter_upwards [hae] with a ha0 ha
      have ha' := ha
      simp only [hs, Set.mem_Ioc] at ha'
      simp only [hf]
      rw [show D.aux_sym_228.step a = D.aux_sym_7152 (D.aux_sym_204 a) from rfl, hidx j a ha]
      by_cases hj : D.aux_sym_5734 ≤ j
      · have : (D.aux_sym_5734 : ℝ) ≤ j := by exact_mod_cast hj
        rw [if_pos (lt_of_le_of_ne (by    linarith [ha'.2]) ha0), if_pos hj]
      · have : (j : ℝ) + 1 ≤ D.aux_sym_5734 := by exact_mod_cast (Nat.lt_of_not_le hj)
        rw [if_neg (by linarith [ha'.1]),     if_neg hj]
  have hout : ∀ a, a ∉ ⋃ j ∈ Finset.range (2 * D.aux_sym_5734), s j → f a = 0 := by
    intro a ha
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists, not_and] at ha
    simp only [hf]
    rw [show D.aux_sym_228.step a = D.aux_sym_7152 (D.aux_sym_204 a) from rfl]
    by_cases hlo : a ≤ -(D.aux_sym_5734 : ℝ)
    · have hc : ⌈a⌉ ≤ -(D.aux_sym_5734 : ℤ) := Int.ceil_le.2 (by push_cast; exact hlo)
      have he : 2 * D.aux_sym_5734 < D.aux_sym_204 a := by simp only [aux_sym_10033.AuxStruct29.aux_sym_204]; omega
      rw [AuxNs784.aux_eq_lem_12756 D he, AuxNs784.eq_of_matrix_det_lem_94 hg hz, aux_sym_6440.aux_eq_lem_4633,
        if_pos (by linarith), sub_self]
    · by_cases hhi : (D.aux_sym_5734 : ℝ) < a
      · have hc : (D.aux_sym_5734 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast hhi)
        have he : D.aux_sym_204 a = 0 := by simp only [aux_sym_10033.AuxStruct29.aux_sym_204]; omega
        rw [he, AuxNs784.aux_eq_lem_2962 D, AuxNs784.eq_of_matrix_det_lem_94 hg hz, AuxNs6445.aux_eq_zero_lem_1174,
          if_neg (by linarith), sub_self]
      · exfalso
        rw [not_le] at hlo
        rw [not_lt] at hhi
        have hc1 : -(D.aux_sym_5734 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact hlo)
        have aux_sym_514 : ⌈a⌉ ≤ (D.aux_sym_5734 : ℤ) := Int.ceil_le.2 (by exact_mod_cast hhi)
        have h_step_14654 : (((D.aux_sym_5734 : ℤ) - ⌈a⌉).toNat : ℤ) = D.aux_sym_5734 - ⌈a⌉ := by omega
        have h_step_39101 : ((((D.aux_sym_5734 : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = D.aux_sym_5734 - ⌈a⌉ := by exact_mod_cast h_step_14654
        apply ha (((D.aux_sym_5734 : ℤ) - ⌈a⌉).toNat) (by omega)
        simp only [hs, Set.mem_Ioc]
        rw [h_step_39101]
        constructor
        · linarith [Int.ceil_lt_add_one a]
        · linarith [Int.le_ceil a]
  have hU : ∫ a in ⋃ j ∈ Finset.range (2 * D.aux_sym_5734), s j, f a = ∫ a, f a :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hout
  have hsplit : ∫ a in ⋃ j ∈ Finset.range (2 * D.aux_sym_5734), s j, f a =
      ∑ j ∈ Finset.range (2 * D.aux_sym_5734), ∫ a in s j, f a :=
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn
  have h_step_45713 : ∑ j ∈ Finset.range (2 * D.aux_sym_5734), (if D.aux_sym_5734 ≤ j then z.aux_sym_181 else 0) = D.aux_sym_5734 * z.aux_sym_181 := by
    rw [two_mul, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)]
    simp
  have h_step_7688 : D.aux_sym_228.matrixDef_241 g z R = ∫ a, f a := rfl
  rw [h_step_7688, ← hU, hsplit, Finset.sum_congr rfl fun j _ => aux_sym_1515 j, Finset.sum_sub_distrib, h_step_45713]
  ring

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def aux_sym_10288 (v : Fin k) (n : ℕ) : ℝ :=
  F.aux_sym_7579 * (F.E.aux_sym_7152 ((k * (2 * F.aux_sym_7579)) - n)).aux_sym_332 + (F.E.aux_sym_7152 ((k * (2 * F.aux_sym_7579)) - n)).matrixDef_241 (F.E.g v) (F.E.z v) F.aux_sym_7579

private theorem aux_eq_lem_12023 : F.E.aux_sym_5734 = k * F.aux_sym_7579 := by
  simp only [aux_sym_10033.AuxStruct29.aux_sym_5734, F.aux_sym_3438, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem aux_lem_25970 (v : Fin k) : AuxNs2652 (F.E.z v) F.aux_sym_7579 := by
  have h := F.E.int v
  rwa [F.aux_sym_3438 v] at h

private theorem aux_eq_lem_14889 : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := by
  rw [aux_sym_3844.aux_sym_10508]; exact A.mass

private theorem aux_ne_zero_lem_989 (v : Fin k) : ((F.node v : ℚ), (1 : ℚ)) ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.snd h)

theorem aux_le_lem_2907 (v : Fin k) (n : ℕ) : 0 ≤ F.aux_sym_10288 v n := by
  have h := aux_sym_3844.aux_le_lem_9167 (M := A.M)
    ((F.E.aux_sym_7152 ((k * (2 * F.aux_sym_7579)) - n)).aux_sym_3864 (F.E.g v) (2 * F.aux_sym_7579) ⊓ aux_sym_640 (F.E.z v) F.aux_sym_7579)
  simp only [aux_sym_10288, AuxNs4727.matrixDef_241]
  linarith

theorem sum_le_lem_43 (v : Fin k) :
    ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n ≤ aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) := by
  have h_step_10213 := aux_eq_lem_12023 F
  have h_step_12387 : 1 ≤ F.E.aux_sym_5734 := by rw [h_step_10213]; have := F.two_le; have := F.fld_2981; nlinarith
  have hN : k * (2 * F.aux_sym_7579) = 2 * F.E.aux_sym_5734 := by rw [h_step_10213]; ring
  have hz := aux_lem_25970 F v
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  set G : ℕ → ℝ := fun e => (F.aux_sym_7579 : ℝ) * (F.E.aux_sym_7152 e).aux_sym_332 + (F.E.aux_sym_7152 e).matrixDef_241 (F.E.g v) (F.E.z v) F.aux_sym_7579
    with hG
  have aux_sym_8919 : ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n = ∑ e ∈ Finset.range (2 * F.E.aux_sym_5734), G (e + 1) := by
    rw [Fin.sum_univ_eq_sum_range (F.aux_sym_10288 v), ← hN,
      ← Finset.sum_range_reflect (fun e => G (e + 1)) (k * (2 * F.aux_sym_7579))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    show F.aux_sym_10288 v j = G (k * (2 * F.aux_sym_7579) - 1 - j + 1)
    rw [show k * (2 * F.aux_sym_7579) - 1 - j + 1 = k * (2 * F.aux_sym_7579) - j by omega]
    rfl
  have hrk : ∑ e ∈ Finset.range (2 * F.E.aux_sym_5734), (F.E.aux_sym_7152 (e + 1)).aux_sym_332 = F.E.aux_sym_5734 + ∑ w, (F.E.z w).aux_sym_181 := by
    simp only [aux_sym_10033.AuxStruct29.aux_eq_lem_9195]; exact aux_sym_4249.AuxNs4651.sum_lem_208 F.E
  have hcon := finset_sum_eq_of_matrix_lem_2 F.E.toAuxStruct29 hg hz h_step_12387
  have aux_sym_2202 : (-(F.E.g v 0 1), F.E.g v 0 0) = ((F.node v : ℚ), (1 : ℚ)) := by
    rw [F.E.cast v, F.fld_1395 v]; simp [aux_sym_3825, aux_sym_9362]
  have aux_sym_1520 := (aux_sym_10033.aux_le_lem_914 hg F.E.aux_sym_228 (F.E.z v) F.aux_sym_7579 hz).2
  rw [aux_sym_2202] at aux_sym_1520
  have h_step_47938 := aux_sym_10033.AuxStruct29.sum_eq_lem_765 F.E.toAuxStruct29 (aux_ne_zero_lem_989 F v)
  rw [aux_sym_8919]
  simp only [hG, Finset.sum_add_distrib, ← Finset.mul_sum, hrk, hcon]
  unfold aux_sym_9445
  rw [aux_sym_6440.aux_eq_lem_2540, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_11344, h_step_47938, aux_eq_lem_14889]
  linarith

theorem aux_le_lem_1215 (v : Fin k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) ≤
             aux_sym_2804 (F.aux_sym_9445 v) * aux_sym_2804 ((F.E.aux_sym_228.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734) ∧
      aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) ≤ (2 * F.aux_sym_7579 : ℕ) * ((k * (2 * F.aux_sym_7579)) : ℕ) := by
  have h_step_10213 := aux_eq_lem_12023 F
  have hz := aux_lem_25970 F v
  have hp0 := aux_ne_zero_lem_989 F v
  have hnn : ∀ x : A.M.F, 0 ≤ aux_sym_2804 x := fun x => dist_nonneg
  have hsq : ∀ (y : A.M.F) (c : ℝ), aux_sym_2804 (y.aux_sym_366 c) ^ 2 = aux_sym_2804 y ^ 2 + 2 * c * y.aux_sym_181 + c ^ 2 := by
    intro y c
    rw [← aux_sym_10020.aux_sym_2604, ← aux_sym_10020.aux_sym_2604, aux_sym_6440.aux_eq_lem_2540, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_11344,
      aux_eq_lem_14889]
    ring
  have h_step_37110 : ∀ x b : ℝ, 0 ≤ x → 0 ≤ b → x ^ 2 ≤ b ^ 2 → x ≤ b := fun x b hx hb h => by nlinarith
  set aux_sym_1305 := F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1) with aux_sym_706
  have aux_sym_1930 : aux_sym_2804 aux_sym_1305 ^ 2 = aux_sym_2804 (F.E.aux_sym_228.aux_sym_347 p) ^ 2 := by
    rw [← F.E.aux_sym_228.aux_eq_lem_7502 hp0, ← F.E.aux_sym_228.aux_eq_lem_7502 hp]
  have hm0 : aux_sym_1305.aux_sym_181 = (F.E.aux_sym_228.aux_sym_347 p).aux_sym_181 := by
    rw [aux_sym_10033.AuxStruct29.sum_eq_lem_765 F.E.toAuxStruct29 hp0, aux_sym_10033.AuxStruct29.sum_eq_lem_765 F.E.toAuxStruct29 hp]
  have h_step_14260 : aux_sym_2804 (aux_sym_1305.aux_sym_366 F.E.aux_sym_5734) = aux_sym_2804 ((F.E.aux_sym_228.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734) := by
    rw [← Real.sqrt_sq (hnn (aux_sym_1305.aux_sym_366 F.E.aux_sym_5734)), ← Real.sqrt_sq (hnn ((F.E.aux_sym_228.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734)),
      hsq, hsq, aux_sym_1930, hm0]
  have hip : aux_sym_6129 (F.aux_sym_9445 v) (aux_sym_1305.aux_sym_366 F.E.aux_sym_5734) ≤ aux_sym_2804 (F.aux_sym_9445 v) * aux_sym_2804 (aux_sym_1305.aux_sym_366 F.E.aux_sym_5734) :=
    (le_abs_self _).trans (aux_sym_10020.aux_le_lem_2748 _ _)
  refine ⟨by rw [← h_step_14260]; exact hip, ?_⟩
  have h_step_12408 : (0 : ℝ) ≤ F.aux_sym_7579 := Nat.cast_nonneg _
  have h_step_47087 : (0 : ℝ) ≤ F.E.aux_sym_5734 := Nat.cast_nonneg _
  have aux_sym_10234 := AuxNs2728.aux_sym_9458 hz
  have hz2 := abs_le.1 (AuxNs2728.aux_le_lem_5372 hz)
  have hf := aux_sym_10033.AuxStruct29.aux_lem_3719 F.E.toAuxStruct29 hp0
  rw [← aux_sym_706] at hf
  have hf1 := AuxNs2728.aux_sym_9458 hf
  have hf2 := abs_le.1 (AuxNs2728.aux_le_lem_5372 hf)
  have hzs : aux_sym_2804 (F.aux_sym_9445 v) ≤ 2 * F.aux_sym_7579 := by
    refine h_step_37110 _ _ (hnn _) (by positivity) ?_
    rw [show F.aux_sym_9445 v = (F.E.z v).aux_sym_366 F.aux_sym_7579 from rfl, hsq]
    nlinarith [mul_le_mul aux_sym_10234 aux_sym_10234 (hnn _) h_step_12408, mul_le_mul_of_nonneg_left hz2.2 h_step_12408]
  have aux_sym_6822 : aux_sym_2804 (aux_sym_1305.aux_sym_366 F.E.aux_sym_5734) ≤ 2 * F.E.aux_sym_5734 := by
    refine h_step_37110 _ _ (hnn _) (by positivity) ?_
    rw [hsq]
    nlinarith [mul_le_mul hf1 hf1 (hnn _) h_step_47087, mul_le_mul_of_nonneg_left hf2.2 h_step_47087]
  calc aux_sym_6129 (F.aux_sym_9445 v) (aux_sym_1305.aux_sym_366 F.E.aux_sym_5734) ≤ aux_sym_2804 (F.aux_sym_9445 v) * aux_sym_2804 (aux_sym_1305.aux_sym_366 F.E.aux_sym_5734) := hip
    _ ≤ (2 * F.aux_sym_7579) * (2 * F.E.aux_sym_5734) := mul_le_mul hzs aux_sym_6822 (hnn _) (by positivity)
    _ = ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ) := by rw [h_step_10213]; push_cast; ring

end AuxNs5834

end aux_sym_10207.aux_sym_4778
