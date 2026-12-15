module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16
public import Proofs.CoreArithmetic.CoreArithmeticNs1810LogLe738
public import Proofs.MatrixLinear.CoreArithmeticNs1810MatrixLinearLt
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart69

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CoreArithmeticNs3950

private def IsAbsLePred70 (a x : ℝ) : ℝ := (max 0 (min x |a|)) ^ 2

private theorem convex_measure_le_lem_3058 (a : ℝ) {x y : ℝ} (h : x ≤ y) : IsAbsLePred70 a x ≤ IsAbsLePred70 a y := by
  unfold IsAbsLePred70
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (min_le_min h le_rfl)) 2

private theorem convex_measure_eq_zero_lem_858 (a x : ℝ) : IsAbsLePred70 a x ≤ a ^ 2 := by
  unfold IsAbsLePred70
  rw [← sq_abs a]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg a) (min_le_right _ _)) 2

private theorem convex_measure_eq_zero_lem_568 (a : ℝ) : IsAbsLePred70 a 0 = 0 := by
  unfold IsAbsLePred70
  rw [min_eq_left (abs_nonneg a)]
  simp

private theorem submodule_le_of_witt_mvpoly_lem (a : ℝ) (t i : ℕ) (hi : 2 ^ t < i) :
    (2 : ℝ) ^ t * ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤
      IsAbsLePred70 a ((i : ℝ) - 1) - IsAbsLePred70 a ((i : ℝ) - 2) := by
  have h1t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have h2t : (2 : ℝ) ^ t + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hi
  have hmono := convex_measure_le_lem_3058 a (show (i : ℝ) - 2 ≤ (i : ℝ) - 1 by linarith)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : (i : ℝ) - 1 ≤ |a| → (2 : ℝ) ^ t ≤ IsAbsLePred70 a ((i : ℝ) - 1) - IsAbsLePred70 a ((i : ℝ) - 2) := by
    intro ha
    unfold IsAbsLePred70
    rw [min_eq_left ha, min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  simp only [Set.indicator, Set.mem_Ici, Set.mem_Iio, Pi.one_apply]
  split_ifs with ha hb hb
  · linarith
  · have := matrix_linear_mem_of_mvpoly_poly_lem_134 (by rw [abs_of_pos (by linarith)]; linarith)
    linarith
  · have := matrix_linear_mem_of_mvpoly_poly_lem_134 (by rw [abs_of_neg (by linarith)]; linarith)
    linarith
  · linarith

private theorem sum_mem_lem_1154 (f : ℝ → ℝ) (m n : ℕ) (h : m ≤ n) :
    ∑ i ∈ Finset.Ioc m n, (f ((i : ℝ) - 1) - f ((i : ℝ) - 2)) = f ((n : ℝ) - 1) - f ((m : ℝ) - 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn, ih]
    push_cast
    ring_nf

private theorem tot_deg_le_lem_52 (a : ℝ) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤ a ^ 2 := by
  calc _ ≤ ∑ t ∈ Finset.range ν, ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          (IsAbsLePred70 a ((i : ℝ) - 1) - IsAbsLePred70 a ((i : ℝ) - 2)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => submodule_le_of_witt_mvpoly_lem a t i (Finset.mem_Ioc.1 hi).1
    _ = ∑ t ∈ Finset.range ν, (IsAbsLePred70 a ((2 : ℝ) ^ (t + 1) - 1) - IsAbsLePred70 a ((2 : ℝ) ^ t - 1)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [sum_mem_lem_1154 _ _ _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t))]
        push_cast
        rfl
    _ = IsAbsLePred70 a ((2 : ℝ) ^ ν - 1) - IsAbsLePred70 a ((2 : ℝ) ^ 0 - 1) :=
        Finset.sum_range_sub (fun t => IsAbsLePred70 a ((2 : ℝ) ^ t - 1)) ν
    _ ≤ a ^ 2 := by
        rw [pow_zero, sub_self, convex_measure_eq_zero_lem_568, sub_zero]
        exact convex_measure_eq_zero_lem_858 a _

private theorem sum_mem_lem_1816 (F : ℝ → ℝ) (b : ℕ) :
    ∑ m : Fin (2 * (2 * b)), (if (m : ℕ) < b then F (2 * (b : ℝ) - m) else
      if (m : ℕ) < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) := by
  have hfin := Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) (2 * (2 * b))
  rw [hfin, ← Finset.sum_range_add_sum_Ico _ (show b ≤ 2 * (2 * b) by omega),
    ← Finset.sum_Ico_consecutive _ (show b ≤ 3 * b by omega) (show 3 * b ≤ 2 * (2 * b) by omega)]
  have h1 : ∑ m ∈ Finset.range b, (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = ∑ m ∈ Finset.range b, F (2 * (b : ℝ) - m) :=
    Finset.sum_congr rfl fun m hm => by simp only [Finset.mem_range.1 hm, ↓reduceIte]
  have h2 : ∑ m ∈ Finset.Ico b (3 * b), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, h', ↓reduceIte]
  have h3 : ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (1 - F (2 * (b : ℝ) - m)) :=
    Finset.sum_congr rfl fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, show ¬ m < 3 * b by omega, ↓reduceIte]
  rw [h1, h2, h3, zero_add]
  have hsplit : ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) =
      ∑ i ∈ Finset.Ioc b (2 * b), F i + ∑ i ∈ Finset.Ioc b (2 * b), (1 - F (1 - i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_nbij' (fun m => 2 * b - m) (fun i => 2 * b - i) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      rw [Nat.cast_sub (by omega : a ≤ 2 * b)]
      push_cast
      ring_nf
  · refine Finset.sum_nbij' (fun m => m + 1 - 2 * b) (fun i => i + 2 * b - 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Nat.cast_sub (by omega : 2 * b ≤ a + 1)]
      push_cast
      ring_nf

theorem log_inj_abs_le_lem_6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (z : Fin k → A.M.F),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b → (∀ v, A.ConvexMeasureReductionNs2 (z v)) →
      ArtinGaloisNs2456 node d (2 * b) (coreArithmeticDef_778 z (2 * b)) ≤ ArtinGaloisNs2456 node d b (coreArithmeticDef_778 z b) +
        C * k * b * Real.log (2 * H) * ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
          (ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (i : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (1 - (i : ℝ)))) +
        C * coreArithmeticDef_2634 (12 * k * b) := by
  classical
  obtain ⟨C, hC⟩ := convex_measure_le_lem_2890
  refine ⟨2 * |C|, by positivity, ?_⟩
  intro A d k node H b z hinj hH coreArithmeticDef_2740 hb hz
  let PolynomialRingsNs2000 : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => (z v).step (2 * (b : ℝ) - m)
  let PolynomialRingsNs994 : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤
  let IsArtinGaloisEqPred1428 : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => PolynomialRingsNs2000 v m ⊓ PolynomialRingsNs994 v m
  have e2 : coreArithmeticDef_778 z (2 * b) = coreArithmeticDef_1480 PolynomialRingsNs2000 := by
    simp only [coreArithmeticDef_778, coreArithmeticDef_1480, PolynomialRingsNs2000, Nat.cast_mul, Nat.cast_ofNat]
  have e1 : IsMatrixLinearLtPred42 z b = coreArithmeticDef_1480 PolynomialRingsNs994 := rfl
  have matrix_linear_eq_zero_lem_508 : ∀ v, Monotone (PolynomialRingsNs2000 v) := fun v m m' h => (z v).anti (by
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h
    linarith)
  have hm1 : ∀ v, Monotone (PolynomialRingsNs994 v) := by
    intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    have hr : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h'
    simp only [PolynomialRingsNs994]
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | exact (z v).anti (by linarith) | omega
  have hm0 : ∀ v, Monotone (IsArtinGaloisEqPred1428 v) := fun v => (matrix_linear_eq_zero_lem_508 v).inf (hm1 v)
  have core_arithmetic_exists_lem_718 : ∀ v m, A.ConvexMeasureNs104 (PolynomialRingsNs2000 v m) := fun v m => (hz v).2 _
  have hw1 : ∀ v m, A.ConvexMeasureNs104 (PolynomialRingsNs994 v m) := by
    intro v m
    simp only [PolynomialRingsNs994]
    split_ifs
    exacts [convex_measure_eq_lem_6724, (hz v).2 _, convex_measure_eq_lem_3958]
  have hw0 : ∀ v m, A.ConvexMeasureNs104 (IsArtinGaloisEqPred1428 v m) := fun v m => convex_measure_eq_lem_690 (core_arithmetic_exists_lem_718 v m) (hw1 v m)
  have hb2 : 1 ≤ 2 * b := by omega
  have l1 := hC A d k node H (2 * b) PolynomialRingsNs2000 IsArtinGaloisEqPred1428 hinj hH coreArithmeticDef_2740 hb2 matrix_linear_eq_zero_lem_508 hm0 (fun v m => inf_le_left) core_arithmetic_exists_lem_718 hw0
  have sqrtNormIntegralDef := hC A d k node H (2 * b) PolynomialRingsNs994 IsArtinGaloisEqPred1428 hinj hH coreArithmeticDef_2740 hb2 hm1 hm0 (fun v m => inf_le_right) hw1 hw0
  obtain ⟨h_step_hyp_44246, linear_recurrence_eq_zero_lem_92⟩ := matrix_linear_eq_of_inj_lem_42 node d hinj hb hz
  have h_step_hyp_43466 : ArtinGaloisNs2456 node d (2 * b) (coreArithmeticDef_1480 PolynomialRingsNs994) = ArtinGaloisNs2456 node d b (coreArithmeticDef_778 z b) := by
    rw [← e1]
    unfold ArtinGaloisNs2456
    rw [h_step_hyp_44246, linear_recurrence_eq_zero_lem_92]
  have hlg : ∀ U : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit,
      ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 U) = ∑ v, ∑ m, ConvexMeasureNs826.matrixLinearDef_900 (U v m) := by
    intro U
    unfold coreArithmeticDef_1480
    rw [ConvexMeasureNs826.card_sum_eq_lem_26]
    simp only [ConvexMeasureNs2026.sum_eq_lem_2432]
  have h_sum_hyp_374 : ∀ v, ∑ m, ConvexMeasureNs826.matrixLinearDef_900 (PolynomialRingsNs2000 v m) - ∑ m, ConvexMeasureNs826.matrixLinearDef_900 (IsArtinGaloisEqPred1428 v m) +
      (∑ m, ConvexMeasureNs826.matrixLinearDef_900 (PolynomialRingsNs994 v m) - ∑ m, ConvexMeasureNs826.matrixLinearDef_900 (IsArtinGaloisEqPred1428 v m)) = ∑ i ∈ Finset.Ioc b (2 * b),
        (ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (i : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (1 - (i : ℝ)))) := by
    intro v
    rw [← sum_mem_lem_1816 (fun x => ConvexMeasureNs826.matrixLinearDef_900 ((z v).step x)) b, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [IsArtinGaloisEqPred1428, PolynomialRingsNs994, PolynomialRingsNs2000]
    split_ifs
    · rw [inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
      ring
    · rw [inf_idem]
      ring
    · rw [inf_top_eq, ConvexMeasureNs328.card_eq_lem_38 A Unit]
      simp
  have hS : ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 PolynomialRingsNs2000) - ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 IsArtinGaloisEqPred1428) + (ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 PolynomialRingsNs994) - ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 IsArtinGaloisEqPred1428)) =
      ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
        (ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (i : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (1 - (i : ℝ)))) := by
    rw [hlg, hlg, hlg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => h_sum_hyp_374 v
  have hS0 : 0 ≤ ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (i : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (1 - (i : ℝ)))) := by
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => ?_
    have h0 := ConvexMeasureNs826.matrix_le_lem_220 ((z v).step (i : ℝ))
    have h1 : ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (1 - (i : ℝ))) ≤ 1 := by
      have := ConvexMeasureNs826.core_arithmetic_le_lem_1328 (le_top : (z v).step (1 - (i : ℝ)) ≤ ⊤)
      rw [ConvexMeasureNs328.card_eq_lem_38 A Unit] at this
      simpa using this
    linarith
  rw [e2, ← h_step_hyp_43466]
  rw [show 6 * k * (2 * b) = 12 * k * b by ring] at l1 sqrtNormIntegralDef
  push_cast at l1 sqrtNormIntegralDef
  set S := ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (i : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (1 - (i : ℝ)))) with h_step_hyp_43226
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  have hL : 0 ≤ (k : ℝ) * b * Real.log (2 * (H : ℝ)) * S := by positivity
  have ideal_iff_lem_88 : 0 ≤ coreArithmeticDef_2634 (12 * k * b) := combinatorics_graph_le_lem_294 _
  have h_mem_hyp_3354 := le_abs_self C
  have a1 := le_trans (le_abs_self _) l1
  have a2 := le_trans (neg_le_abs _) sqrtNormIntegralDef
  have p1 : 0 ≤ (|C| - C) * ((k : ℝ) * b * Real.log (2 * (H : ℝ)) * S) := mul_nonneg (by linarith) hL
  have p2 : 0 ≤ (|C| - C) * coreArithmeticDef_2634 (12 * k * b) := mul_nonneg (by linarith) ideal_iff_lem_88
  have key : (ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 PolynomialRingsNs2000) - ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 IsArtinGaloisEqPred1428)) * (C * k * (2 * b) * Real.log (2 * H)) +
      (ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 PolynomialRingsNs994) - ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 IsArtinGaloisEqPred1428)) * (C * k * (2 * b) * Real.log (2 * H)) =
      2 * C * k * b * Real.log (2 * H) * S := by
    rw [← hS]
    ring
  nlinarith

theorem sum_le_lem_1534 {A : MatrixLinearNs110} {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      (ConvexMeasureNs826.matrixLinearDef_900 (z.step (i : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 (z.step (1 - (i : ℝ)))) ≤ norm_integral_eq_of_measurable_lem z ^ 2 := by
  classical
  have zmodDef_48 : ∀ S : A.M.Sub Unit, PlacedTensorLiouville.val S = ConvexMeasureNs826.matrixLinearDef_900 S := fun S => ConvexMeasureNs826.convex_measure_eq_lem_1920 S
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := by
    rw [PlacedTensorLiouville.mass_2, zmodDef_48, ConvexMeasureNs328.card_eq_lem_38 A Unit]
    simp
  have hT : ∀ i : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (z.step (i : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 (z.step (1 - (i : ℝ))) =
      ∫ a, ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.schemes_curves_eq_lem_2 := by
    intro i
    have hI1 : MeasureTheory.Integrable ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ)) z.schemes_curves_eq_lem_2 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (1 - (i : ℝ))).indicator (1 : ℝ → ℝ)) z.schemes_curves_eq_lem_2 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [MeasureTheory.integral_add hI1 hI2, MeasureTheory.integral_indicator_one measurableSet_Ici,
      MeasureTheory.integral_indicator_one measurableSet_Iio, FilteredRingGrading.convex_measure_eq_lem_1800, FilteredRingGrading.integrable_integral_lt_lem_4, h_sum_hyp_258, zmodDef_48, zmodDef_48]
    ring
  have hint : ∀ t i : ℕ, MeasureTheory.Integrable
      (fun a => (Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) z.schemes_curves_eq_lem_2 :=
    fun t i => ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).add
      ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio)
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.schemes_curves_eq_lem_2 := (FilteredRingGrading.measurable_prod_mem_lem z).integrable_sq
  rw [FilteredRingGrading.integral_eq_lem_364]
  calc _ = ∫ a, ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.schemes_curves_eq_lem_2 := by
        rw [MeasureTheory.integral_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ => hint t i]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => hT i)
    _ ≤ ∫ a, a ^ 2 ∂z.schemes_curves_eq_lem_2 :=
        MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _) hsq fun a => tot_deg_le_lem_52 a ν

end CoreArithmeticNs3950

end ArtinDedekindLSeries.CoreArithmeticNs1810
