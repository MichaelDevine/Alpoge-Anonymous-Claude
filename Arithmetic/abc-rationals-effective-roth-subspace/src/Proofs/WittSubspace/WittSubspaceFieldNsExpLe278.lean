import Proofs.WittSubspace.WittSubspaceFieldNsFieldInfPlaceMatrix
import Proofs.WittSubspace.WittSubspaceNs696FinrankAbsLe
import Proofs.ArtinGalois.WittSubspaceNs696DiscrFinrankSqrt

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Arithmetic2


private theorem exp_le_lem_278 {a b : ℝ} (h : b ≤ a) : Real.exp a + Real.exp b ≤
    Real.exp (a + 1) := by
  have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem exp_le_lem_182 {a b : ℝ} (h : b ≤ a - 1) :
    Real.exp (a - 1) ≤ Real.exp a - Real.exp b := by
  have h1 : Real.exp b ≤ Real.exp (a - 1) := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (a - 1)]

section WittSubspaceNs360
variable {F : Type} [Field F] [NumberField F]

private theorem log_le_of_inf_place_lem_8 {x : 𝓞 F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp R) : WittSubspaceNs70.logHeightFinrankDef_2 x ≤ R := by
  have hh : house (x : F) ≤ Real.exp R := by
    show ‖canonicalEmbedding F (x : F)‖ ≤ Real.exp R
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  show Real.log (max 1 (house (x : F))) ≤ R
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hR) hh

private theorem inf_place_le_lem_4 (v : InfinitePlace F) (a b : 𝓞 F) :
    v ((a * b : 𝓞 F) : F) = v (a : F) * v (b : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]

private theorem witt_subspace_le_of_inf_place_lem_30 (v : InfinitePlace F) (a b : F) : v a - v b ≤ v (a + b) := by
  have h : v (a + b + -b) ≤ v (a + b) + v (-b) := v.1.add_le _ _
  have hn : v (-b) = v b := v.1.map_neg b
  rw [add_neg_cancel_right, hn] at h
  linarith

private theorem witt_subspace_le_of_matrix_lem_6 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ matrixMatrixDef_218 B :=
  le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) f
    (le_ciSup_of_le (Finite.bddAbove_range _) i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Finite.bddAbove_range _) j)))

private theorem det_le_of_inf_place_matrix_lem {N : ℕ} (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ}
    (hM : ∀ i j, w (M i j : F) ≤ H) : w (M.det : F) ≤ (N.factorial : ℝ) * H ^ N := by
  have h := Matrix.det_le (abv := w.1) (A := (algebraMap (𝓞 F) F).mapMatrix M) (x := H)
    (fun i j => hM i j)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

private theorem witt_subspace_le_of_inf_place_matrix_lem {N : ℕ} (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ}
    (hH : 1 ≤ H) (hM : ∀ i j, w (M i j : F) ≤ H) (i j : Fin N) :
    w (M.adjugate i j : F) ≤ (N.factorial : ℝ) * H ^ N := by
  rw [Matrix.adjugate_apply]
  refine det_le_of_inf_place_matrix_lem w _ (fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using hH
    · simpa using (zero_le_one.trans hH)
  · exact hM k l

private theorem exp_le_of_inf_place_matrix_lem {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i : Fin N)
    (v : InfinitePlace F) (x : Fin N → 𝓞 F) {H R : ℝ} (hH : 0 ≤ H) (hB : ∀ j, v (B f i j : F) ≤ H)
    (hx : ∀ j, v (x j : F) ≤ Real.exp R) :
    v (finPlaceMatrixSumDef B f i fun j => (x j : F)) ≤ N * H * Real.exp R := by
  unfold finPlaceMatrixSumDef
  calc v (∑ j : Fin N, ((B f i j : 𝓞 F) : F) * (x j : F))
      ≤ ∑ j : Fin N, v (((B f i j : 𝓞 F) : F) * (x j : F)) := v.1.sum_le _ _
    _ ≤ ∑ _j : Fin N, H * Real.exp R := Finset.sum_le_sum fun j _ => by
        rw [map_mul]
        exact mul_le_mul (hB j) (hx j) (apply_nonneg _ _) hH
    _ = N * H * Real.exp R := by simp [mul_assoc]

private theorem log_exp_le_of_inf_place_finrank_lem {d N : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) (hM : M.det ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (h_step_hyp_41126 : ∀ (v : InfinitePlace F) i j, v (M i j : F) ≤ H) (x : Fin N → 𝓞 F) {R : ℝ}
    (hx : ∀ i, w ((∑ k, M i k * x k : 𝓞 F) : F) ≤ Real.exp R) (j : Fin N) :
    w (x j : F) ≤
      Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log ((N.factorial : ℝ) * H ^ N)) := by
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * H ^ N := ⟨_, rfl⟩
  rw [← h_step_hyp_50862]
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have hN : 0 < N := Fin.pos j
  have h_le_hyp_11796 : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : 1 ≤ P := h_step_hyp_50862 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have diff_det_eq_of_matrix_lem_6 : ∀ v : InfinitePlace F, v (M.det : F) ≤ Real.exp (Real.log P) := fun v => by
    rw [Real.exp_log hP0, h_step_hyp_50862]
    exact det_le_of_inf_place_matrix_lem v M (h_step_hyp_41126 v)
  have hlh : WittSubspaceNs70.logHeightFinrankDef_2 M.det ≤ Real.log P := log_le_of_inf_place_lem_8 (Real.log_nonneg hP1) diff_det_eq_of_matrix_lem_6
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (witt_subspace_le_lem_650 d F hd M.det).2 hM w
  have h_matrix_det_eq_zero_hyp : 0 < w (M.det : F) := by
    rw [InfinitePlace.pos_iff]
    exact_mod_cast hM
  have h_exp_hyp_34 : Real.exp (-((d : ℝ) * Real.log P)) ≤ w (M.det : F) := by
    rw [← Real.exp_log h_matrix_det_eq_zero_hyp, Real.exp_le_exp]
    have h1 : ((d : ℝ) - 1) * WittSubspaceNs70.logHeightFinrankDef_2 M.det ≤ ((d : ℝ) - 1) * Real.log P :=
      mul_le_mul_of_nonneg_left hlh (by linarith)
    nlinarith [Real.log_nonneg hP1]
  have coreArithmeticDef_2274 : M.det * x j = ∑ i, M.adjugate j i * ∑ k, M i k * x k := by
    have h : M.adjugate.mulVec (M.mulVec x) = M.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have mvpoly_poly_ideal_exists_lem_42 : w (M.det : F) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) := by
    rw [← inf_place_le_lem_4, coreArithmeticDef_2274]
    calc w ((∑ i, M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)
        = w (∑ i, ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)) := by
          simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
      _ ≤ ∑ i, w ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin N, P * Real.exp R := Finset.sum_le_sum fun i _ => by
          rw [inf_place_le_lem_4, h_step_hyp_50862]
          exact mul_le_mul (witt_subspace_le_of_inf_place_matrix_lem w M hH (h_step_hyp_41126 w) j i) (hx i) (apply_nonneg _ _)
            (by rw [← h_step_hyp_50862]; exact hP0.le)
      _ = (N : ℝ) * (P * Real.exp R) := by simp
  have h1 : Real.exp (-((d : ℝ) * Real.log P)) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) :=
    (mul_le_mul_of_nonneg_right h_exp_hyp_34 (apply_nonneg _ _)).trans mvpoly_poly_ideal_exists_lem_42
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  calc w (x j : F) ≤ Real.exp ((d : ℝ) * Real.log P) * ((N : ℝ) * (P * Real.exp R)) := h1
    _ = Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log P) := by
      rw [show ((d : ℝ) + 1) * Real.log P = (d : ℝ) * Real.log P + Real.log P by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log h_le_hyp_11796]
      ring

private theorem witt_subspace_eq_of_inf_place_lem_30 (v : InfinitePlace F) (S θ : 𝓞 F) (k : ℕ) :
    v ((S ^ k * θ : 𝓞 F) : F) = v (S : F) ^ k * v (θ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]

private theorem sum_eq_lem_650 {d : ℕ} (s : Fin d → 𝓞 F) : ((∑ ρ, s ρ : 𝓞 F) : F) = ∑ ρ,
    (s ρ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]

end WittSubspaceNs360

set_option maxHeartbeats 1000000 in
theorem witt_subspace_le_lem_782 (hC : IsInfPlaceFinrankExpExistsPred6) : IsInfPlaceFinrankLinIndepNeZeroPred2 wittSubspaceDef_450 := by
  intro N q d t u hN F _ _ hd B hB h_eq_hyp_2504 y _hy c J hc1 norm_le_lem_26 hL matrix_eq_zero_lem_168
  classical
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_le_hyp_11796 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_hyp_1950 : (0 : ℝ) < N := by linarith
  have h_le_hyp_1782 : 1 ≤ matrixMatrixDef_218 B := le_max_left _ _
  have h_ne_zero_hyp_280 : 0 < matrixMatrixDef_218 B := lt_of_lt_of_le one_pos h_le_hyp_1782
  have hdisc : 1 ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h_log_abs_le_hyp_14 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hdisc
  have h_log_hyp_368 : 0 ≤ Real.log (matrixMatrixDef_218 B) := Real.log_nonneg h_le_hyp_1782
  have h_step_hyp_32114 : finPlaceDiscrLogDef_2 B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixMatrixDef_218 B) := rfl
  have h_step_hyp_26740 : 1 ≤ finPlaceDiscrLogDef_2 B := by linarith
  have h_step_hyp_30148 : discrLogAbsDef_10 F d = 16 * ((d : ℝ) + 1) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    simp [discrLogAbsDef_10, kappa3]
  have coeffDef_22 : discrLogAbsDef_10 F d ≤ 16 * ((d : ℝ) + 1) ^ 2 * finPlaceDiscrLogDef_2 B := by
    rw [h_step_hyp_30148]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_le_hyp_1428 : 0 ≤ discrLogAbsDef_10 F d := by rw [h_step_hyp_30148]; positivity
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * matrixMatrixDef_218 B ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := h_step_hyp_50862 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ h_le_hyp_1782)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have h_le_hyp_12464 : (N : ℝ) ≤ N * finPlaceDiscrLogDef_2 B := le_mul_of_one_le_right h_le_hyp_1950.le h_step_hyp_26740
  have h_le_hyp_6488 : (d : ℝ) ≤ d * finPlaceDiscrLogDef_2 B := le_mul_of_one_le_right (by linarith) h_step_hyp_26740
  have matrix_linear_eq_lem_1198 : Real.log N ≤ N * finPlaceDiscrLogDef_2 B := by
    have := Real.log_le_sub_one_of_pos h_le_hyp_1950
    linarith
  have h_step_hyp_51980 : Real.log (matrixMatrixDef_218 B) ≤ finPlaceDiscrLogDef_2 B := by linarith
  have pd : Real.log d ≤ d * finPlaceDiscrLogDef_2 B := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  have h_log_le_hyp_12 : Real.log P ≤ ((N : ℝ) ^ 2 + N) * finPlaceDiscrLogDef_2 B := by
    have h_abs_le_hyp_186 : P ≤ ((N : ℝ) * matrixMatrixDef_218 B) ^ N := by
      rw [h_step_hyp_50862, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N)
          (pow_nonneg h_ne_zero_hyp_280.le N)
    have h1 : Real.log P ≤ N * (Real.log N + Real.log (matrixMatrixDef_218 B)) := by
      calc Real.log P ≤ Real.log (((N : ℝ) * matrixMatrixDef_218 B) ^ N) := Real.log_le_log hP0 h_abs_le_hyp_186
        _ = N * (Real.log N + Real.log (matrixMatrixDef_218 B)) := by
          rw [Real.log_pow, Real.log_mul h_le_hyp_1950.ne' h_ne_zero_hyp_280.ne']
    have h2 : Real.log N + Real.log (matrixMatrixDef_218 B) ≤ N * finPlaceDiscrLogDef_2 B + finPlaceDiscrLogDef_2 B := by linarith
    calc Real.log P ≤ N * (Real.log N + Real.log (matrixMatrixDef_218 B)) := h1
      _ ≤ N * (N * finPlaceDiscrLogDef_2 B + finPlaceDiscrLogDef_2 B) := mul_le_mul_of_nonneg_left h2 h_le_hyp_1950.le
      _ = ((N : ℝ) ^ 2 + N) * finPlaceDiscrLogDef_2 B := by ring
  have h_log_le_hyp_616 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have h_log_le_hyp_270 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h_log_le_hyp_1022 : 0 ≤ Real.log d := Real.log_nonneg hdR
  obtain ⟨Y, h_step_hyp_54166⟩ : ∃ Y : ℝ, Y = Real.log N + ((d : ℝ) + 1) * Real.log P := ⟨_, rfl⟩
  have h_mem_hyp_2608 : 0 ≤ Y := by rw [h_step_hyp_54166]; positivity
  have polynomial_rings_eq_lem_6492 : Y ≤ (N + ((d : ℝ) + 1) * ((N : ℝ) ^ 2 + N)) * finPlaceDiscrLogDef_2 B := by
    have := mul_le_mul_of_nonneg_left h_log_le_hyp_12 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [h_step_hyp_54166]
    linarith
  obtain ⟨Z, h_step_hyp_32496⟩ : ∃ Z : ℝ, Z = (kappa24 N d : ℝ) * finPlaceDiscrLogDef_2 B := ⟨_, rfl⟩
  have hsum : discrLogAbsDef_10 F d + Y + Real.log N + Real.log (matrixMatrixDef_218 B) + Real.log d + 2 ≤ Z := by
    have hW : (kappa24 N d : ℝ) = 16 * ((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * N ^ 2 +
        ((d : ℝ) + 1) * N +
        2 * N + d + 3 := by simp [kappa24]
    rw [h_step_hyp_32496, hW]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  set e : ℝ := (coreArithmeticDef_430 N q d t : ℝ) with he
  have he1 : 1 ≤ e := by
    have : 1 ≤ coreArithmeticDef_430 N q d t := by
      unfold coreArithmeticDef_430
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    rw [he]
    exact_mod_cast this
  have h_step_hyp_62782 : 8 * ((N : ℝ) + 1) * (e + 1) * Z ≤ J := by
    have hc : (wittSubspaceDef_450 N q d t u : ℝ) = 8 * ((N : ℝ) + 1) * (e + 1) * (kappa24 N d : ℝ) := by
      simp [wittSubspaceDef_450, he]
    rw [hc] at matrix_eq_zero_lem_168
    rw [h_step_hyp_32496]
    linarith
  have h_le_hyp_10972 : 0 ≤ (N : ℝ) * e * Z := mul_nonneg (mul_nonneg h_le_hyp_1950.le (by linarith)) (by linarith)
  have h_le_hyp_1658 : 0 ≤ e * Z := mul_nonneg (by linarith) (by linarith)
  have h_step_hyp_28710 : 0 ≤ (N : ℝ) * Z := mul_nonneg h_le_hyp_1950.le (by linarith)
  have h_step_hyp_4494 : 8 * (N : ℝ) * Z ≤ J := by linarith
  have h_le_hyp_9134 : 2 * e * Z ≤ J := by linarith
  have h_le_hyp_500 : Z ≤ J := by linarith
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have hδ : Z ≤ 1 / (2 * e) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have prop_fld_1244 : 0 ≤ 1 / (2 * e) := div_nonneg zero_le_one (by linarith)
  have h_le_hyp_3144 : Y ≤ 1 / (8 * (N : ℝ)) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show Y ≤ Z by linarith) (by linarith : (0 : ℝ) ≤ 8 * N)
    linarith

  set l : ℝ := (kappa9 N q t : ℝ) with hl
  set s : ℝ := (kappa8 N q : ℝ) with hs
  set A : ℝ := (kappa11 N q d t : ℝ) with hA
  have h_sum_mem_hyp_72 : A = 2 * d * N ^ 2 * (l + s) + 1 := by simp [hA, hl, hs, kappa11]
  have h_ne_zero_hyp_608 : 0 ≤ l := Nat.cast_nonneg _
  have h_le_hyp_610 : 4 ≤ s := by
    have : (4 : ℝ) ≤ (kappa8 N q : ℝ) := by
      unfold kappa8; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (kappa6 N q), Nat.cast_nonneg (α := ℝ) (kappa7 N q)]
    linarith
  have hg : ∀ w, infPlaceMatrixSumDef q t (c w) = l * ∑ i, c w i + N * s := fun w => rfl
  have h_le_hyp_13786 : ∀ w, ∑ i, c w i ≤ N := fun w => by
    calc ∑ i, c w i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hc1 w i
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h_sum_le_hyp_30 : ∀ w, -(2 * (d : ℝ) * N * N) ≤ ∑ i, c w i := fun w => by
    calc -(2 * (d : ℝ) * N * N) = ∑ _i : Fin N, -(2 * (d : ℝ) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i, c w i := Finset.sum_le_sum fun i _ => norm_le_lem_26 w i
  have fN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h_le_hyp_2040 : (N : ℝ) ^ 2 ≤ d * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdR
  have hN2 : (N : ℝ) ≤ 2 * d * N ^ 2 := by linarith
  have h_le_hyp_6954 : 0 ≤ (d : ℝ) * N ^ 2 := by positivity
  have h_le_hyp_5960 : (N : ℝ) * (l + s) ≤ 2 * d * N ^ 2 * (l + s) :=
      mul_le_mul_of_nonneg_right hN2 (by linarith)
  have h_log_ne_zero_hyp : l * N ≤ l * (2 * d * N ^ 2) := mul_le_mul_of_nonneg_left hN2 h_ne_zero_hyp_608
  have h_step_hyp_17480 : 4 * ((d : ℝ) * N ^ 2) ≤ (d : ℝ) * N ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_610 h_le_hyp_6954
    linarith
  have h_le_hyp_5714 : 0 ≤ (d : ℝ) * N ^ 2 * l := mul_nonneg h_le_hyp_6954 h_ne_zero_hyp_608
  have h_le_hyp_8092 : (d : ℝ) * N ≤ d * N ^ 2 := mul_le_mul_of_nonneg_left fN (by linarith)
  have h_supp_mem_hyp_60 : 0 ≤ (N : ℝ) * s := mul_nonneg h_le_hyp_1950.le (by linarith)
  have hA1 : 1 ≤ A := by rw [h_sum_mem_hyp_72]; linarith
  have CoreArithmeticNs3954 : ∀ w, 1 ≤ A - infPlaceMatrixSumDef q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (h_le_hyp_13786 w) h_ne_zero_hyp_608
    rw [hg, h_sum_mem_hyp_72]
    linarith
  have G2 : ∀ w, 1 ≤ A + infPlaceMatrixSumDef q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (h_sum_le_hyp_30 w) h_ne_zero_hyp_608
    rw [hg, h_sum_mem_hyp_72]
    linarith
  have ArtinGaloisNs2546 : ∀ w v, infPlaceMatrixSumDef q t (c w) - infPlaceMatrixSumDef q t (c v) ≤ 2 * A - 1 := fun w v => by
    have h1 := mul_le_mul_of_nonneg_left (h_le_hyp_13786 w) h_ne_zero_hyp_608
    have h2 := mul_le_mul_of_nonneg_left (h_sum_le_hyp_30 v) h_ne_zero_hyp_608
    rw [hg, hg, h_sum_mem_hyp_72]
    linarith
  have ArtinGaloisNs678 : ∀ w i, 2 ≤ 2 * A + c w i := fun w i => by
    have := norm_le_lem_26 w i
    rw [h_sum_mem_hyp_72]
    linarith
  have h_le_hyp_10782 : ∀ w, J ≤ (A - infPlaceMatrixSumDef q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (CoreArithmeticNs3954 w)) h_lt_hyp_1466
    linarith
  have h_le_hyp_9700 : ∀ w, J ≤ (A + infPlaceMatrixSumDef q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (G2 w)) h_lt_hyp_1466
    linarith
  have h_step_hyp_55146 : ∀ w v, (infPlaceMatrixSumDef q t (c w) - infPlaceMatrixSumDef q t (c v)) * J ≤ (2 * A - 1) * J :=
    fun w v => mul_le_mul_of_nonneg_right (ArtinGaloisNs2546 w v) h_lt_hyp_1466
  have h_le_hyp_7946 : ∀ w i, 2 * J ≤ (2 * A + c w i) * J :=
      fun w i => mul_le_mul_of_nonneg_right (ArtinGaloisNs678 w i) h_lt_hyp_1466
  have h_dvd_hyp_154 : J ≤ A * J := le_mul_of_one_le_left h_lt_hyp_1466 hA1

  have hcard : Fintype.card (InfinitePlace F) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hd, ← InfinitePlace.sum_mult_eq, ← Finset.card_univ,
        Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨θ, h_step_hyp_27092⟩ := hC d F hd (fun w => Real.exp ((A - infPlaceMatrixSumDef q t (c w)) * J))
    (fun w => (Real.exp_pos _).le)
  have hθ : ∀ v : InfinitePlace F, |v (θ : F) - Real.exp ((A - infPlaceMatrixSumDef q t (c v)) * J)| ≤
      Real.exp (discrLogAbsDef_10 F d) := fun v => h_step_hyp_27092 v
  have h_step_hyp_10716 : ∀ ρ : Fin d, ∃ x : 𝓞 F, ∀ w : InfinitePlace F,
      |w (x : F) - (if num w = ρ then Real.exp (2 * A * J) else 0)| ≤ Real.exp (discrLogAbsDef_10 F d) :=
    fun ρ => hC d F hd _ (fun w => by split_ifs <;> positivity)
  choose h_mem_hyp_382 h_step_hyp_10716 using h_step_hyp_10716
  obtain ⟨ε, h_step_hyp_16728⟩ : ∃ ε : Fin d → 𝓞 F, ε = fun ρ => if ρ ∈ Set.range num then h_mem_hyp_382 ρ else 0 :=
    ⟨_, rfl⟩
  have h_step_hyp_13668 : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0 := fun ρ h => by rw [h_step_hyp_16728]; simp only [if_neg h]
  have prop_fld_734 : ∀ v : InfinitePlace F, |v (ε (num v) : F) - Real.exp (2 * A * J)| ≤
      Real.exp (discrLogAbsDef_10 F d) := fun v => by
    have h := h_step_hyp_10716 (num v) v
    rw [if_pos rfl] at h
    rw [h_step_hyp_16728]
    simp only [if_pos (Set.mem_range_self v)]
    exact h
  have hε0 : ∀ ρ (v : InfinitePlace F), num v ≠ ρ → v (ε ρ : F) ≤ Real.exp (discrLogAbsDef_10 F d) :=
      fun ρ v h => by
    rw [h_step_hyp_16728]
    by_cases hρ : ρ ∈ Set.range num
    · simp only [if_pos hρ]
      have h2 := h_step_hyp_10716 ρ v
      rw [if_neg h, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h2
      exact h2
    · simp only [if_neg hρ, RingOfIntegers.coe_eq_algebraMap, map_zero]
      exact (Real.exp_pos _).le
  have h_log_le_hyp_896 : discrLogAbsDef_10 F d + Real.log d + 2 ≤ 2 * A * J := by linarith
  have h_step_hyp_28694 : ∀ v : InfinitePlace F, v (ε (num v) : F) ≤ Real.exp (2 * A * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (prop_fld_734 v)).1
    exact (by linarith : v (ε (num v) : F) ≤ Real.exp (2 * A * J) + Real.exp (discrLogAbsDef_10 F d)).trans
      (exp_le_lem_278 (by linarith))
  have h_step_hyp_20968 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 1) ≤ v (ε (num v) : F) := fun v => by
    have h := (abs_sub_le_iff.mp (prop_fld_734 v)).2
    exact (exp_le_lem_182 (b := discrLogAbsDef_10 F d) (by linarith)).trans (by linarith)
  have h_step_hyp_42028 : ∀ ρ (v : InfinitePlace F), v (ε ρ : F) ≤ Real.exp (2 * A * J + 1) := fun ρ v => by
    by_cases h : num v = ρ
    · rw [← h]; exact h_step_hyp_28694 v
    · exact (hε0 ρ v h).trans (Real.exp_le_exp.mpr (by linarith))
  have h_step_hyp_59592 : ∀ v : InfinitePlace F, v (θ : F) ≤ Real.exp ((A - infPlaceMatrixSumDef q t (c v)) * J + 1) :=
      fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).1
    exact (by
        linarith : v (θ : F) ≤ Real.exp ((A - infPlaceMatrixSumDef q t (c v)) * J) + Real.exp (discrLogAbsDef_10 F d)).trans
      (exp_le_lem_278 (by linarith [h_le_hyp_10782 v]))
  have h_step_hyp_56074 : ∀ v : InfinitePlace F, Real.exp ((A - infPlaceMatrixSumDef q t (c v)) * J - 1) ≤ v (θ : F) :=
      fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).2
    exact (exp_le_lem_182 (b := discrLogAbsDef_10 F d) (by linarith [h_le_hyp_10782 v])).trans (by linarith)
  have h_lt_hyp_1598 : ∀ (v : InfinitePlace F) f i j, v (B f i j : F) ≤ matrixMatrixDef_218 B :=
    fun v f i j => (artin_galois_le_of_inf_place_lem_2 _ v).trans (witt_subspace_le_of_matrix_lem_6 B f i j)
  have artin_galois_le_lem_3434 : ∀ f i b, ((∑ k, B f i k * y b k : 𝓞 F) : F) =
      finPlaceMatrixSumDef B f i (fun j => ((y b j : 𝓞 F) : F)) := by
    intro f i b
    simp only [finPlaceMatrixSumDef, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
  have hyv : ∀ (v : InfinitePlace F) b j, v (y b j : F) ≤ Real.exp (J + Y) := fun v b j => by
    have h := log_exp_le_of_inf_place_finrank_lem hd v (B (h_eq_hyp_2504 v)) (hB (h_eq_hyp_2504 v)) h_le_hyp_1782 (fun v' => h_lt_hyp_1598 v' (h_eq_hyp_2504 v)) (y b)
      (R := J) (fun i => by
        rw [artin_galois_le_lem_3434]
        have := mul_le_mul_of_nonneg_right (hc1 v i) h_lt_hyp_1466
        exact (hL v i b).trans (Real.exp_le_exp.mpr (by linarith))) j
    rw [← h_step_hyp_50862] at h
    exact h.trans (Real.exp_le_exp.mpr (by rw [h_step_hyp_54166]; linarith))
  have h_step_hyp_52340 : ∀ v : InfinitePlace F, v ((∑ ρ, ε ρ : 𝓞 F) : F) ≤
      Real.exp (2 * A * J + 1 + Real.log d) := fun v => by
    rw [sum_eq_lem_650]
    calc v (∑ ρ, (ε ρ : F)) ≤ ∑ ρ, v (ε ρ : F) := v.1.sum_le _ _
      _ ≤ ∑ h_step_hyp_38662 : Fin d, Real.exp (2 * A * J + 1) := Finset.sum_le_sum fun ρ _ => h_step_hyp_42028 ρ v
      _ = Real.exp (2 * A * J + 1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.exp_add (2 * A * J + 1),
          Real.exp_log (by linarith)]
        ring
  have h_step_hyp_3878 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 2) ≤ v ((∑ ρ, ε ρ : 𝓞 F) : F) :=
      fun v => by
    rw [sum_eq_lem_650, ← Finset.add_sum_erase _ _ (Finset.mem_univ (num v))]
    have h_prod_mem_hyp_4 : v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F)) ≤
        Real.exp (discrLogAbsDef_10 F d + Real.log d) := by
      calc v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
          ≤ ∑ ρ ∈ Finset.univ.erase (num v), v (ε ρ : F) := v.1.sum_le _ _
        _ ≤ ∑ h_step_hyp_38662 ∈ Finset.univ.erase (num v), Real.exp (discrLogAbsDef_10 F d) :=
            Finset.sum_le_sum fun ρ hρ => hε0 ρ v (Finset.ne_of_mem_erase hρ).symm
        _ ≤ d * Real.exp (discrLogAbsDef_10 F d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := num v)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ = Real.exp (discrLogAbsDef_10 F d + Real.log d) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have h3 := witt_subspace_le_of_inf_place_lem_30 v (ε (num v) : F) (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
    have h4 := exp_le_lem_182 (a := 2 * A * J - 1) (b := discrLogAbsDef_10 F d + Real.log d)
        (by linarith)
    rw [show 2 * A * J - 1 - 1 = 2 * A * J - 2 by ring] at h4
    linarith [h_step_hyp_20968 v]

  have h_step_hyp_34334 : ∀ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ : 𝓞 F) : F) =
      v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ coreArithmeticDef_430 N q d t * v (θ : F) := fun v => witt_subspace_eq_of_inf_place_lem_30 v _ _ _
  have h_lt_hyp_916 : ∀ v : InfinitePlace F, 0 < v (((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ : 𝓞 F) : F) := fun v => by
    rw [h_step_hyp_34334]
    exact mul_pos (pow_pos ((Real.exp_pos _).trans_le (h_step_hyp_3878 v)) _)
      ((Real.exp_pos _).trans_le (h_step_hyp_56074 v))
  refine ⟨num, ε, θ, ⟨num.injective, h_step_hyp_13668, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro b i
    refine log_le_of_inf_place_lem_8 (mul_nonneg (by positivity) h_lt_hyp_1466) fun v => (hyv v b i).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    intro ρ
    refine log_le_of_inf_place_lem_8 (mul_nonneg (by linarith) h_lt_hyp_1466) fun v => (h_step_hyp_42028 ρ v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    refine log_le_of_inf_place_lem_8 (mul_nonneg (by linarith) h_lt_hyp_1466) fun v => (h_step_hyp_59592 v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [h_le_hyp_9700 v])
  ·
    intro w i b
    refine log_le_of_inf_place_lem_8 (mul_nonneg (by linarith [ArtinGaloisNs678 w i]) h_lt_hyp_1466) fun v => ?_
    rw [inf_place_le_lem_4, artin_galois_le_lem_3434]
    by_cases core_arithmetic_eq_lem_15176 : v = w
    · subst core_arithmetic_eq_lem_15176
      calc v (ε (num v) : F) * v (finPlaceMatrixSumDef B (h_eq_hyp_2504 v) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (2 * A * J + 1) * Real.exp (c v i * J) :=
            mul_le_mul (h_step_hyp_28694 v) (hL v i b) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have coeff_ne_zero_of_val_lem : num v ≠ num w := fun h => core_arithmetic_eq_lem_15176 (num.injective h)
      calc v (ε (num w) : F) * v (finPlaceMatrixSumDef B (h_eq_hyp_2504 w) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (discrLogAbsDef_10 F d) * ((N : ℝ) * matrixMatrixDef_218 B * Real.exp (J + Y)) :=
            mul_le_mul (hε0 _ v coeff_ne_zero_of_val_lem)
              (exp_le_of_inf_place_matrix_lem B (h_eq_hyp_2504 w) i v (y b) h_ne_zero_hyp_280.le (fun j => h_lt_hyp_1598 v _ i j)
                  (fun j => hyv v b j))
              (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (discrLogAbsDef_10 F d + Real.log N + Real.log (matrixMatrixDef_218 B) + (J + Y)) := by
            simp only [Real.exp_add, Real.exp_log h_le_hyp_1950, Real.exp_log h_ne_zero_hyp_280]; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h_le_hyp_7946 w i])
  ·
    intro w
    refine log_le_of_inf_place_lem_8 (mul_nonneg (by linarith [CoreArithmeticNs3954 w]) h_lt_hyp_1466) fun v => ?_
    rw [inf_place_le_lem_4]
    by_cases core_arithmetic_eq_lem_15176 : v = w
    · subst core_arithmetic_eq_lem_15176
      calc v (ε (num v) : F) * v (θ : F)
          ≤ Real.exp (2 * A * J + 1) * Real.exp ((A - infPlaceMatrixSumDef q t (c v)) * J + 1) :=
            mul_le_mul (h_step_hyp_28694 v) (h_step_hyp_59592 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have coeff_ne_zero_of_val_lem : num v ≠ num w := fun h => core_arithmetic_eq_lem_15176 (num.injective h)
      calc v (ε (num w) : F) * v (θ : F)
          ≤ Real.exp (discrLogAbsDef_10 F d) * Real.exp ((A - infPlaceMatrixSumDef q t (c v)) * J + 1) :=
            mul_le_mul (hε0 _ v coeff_ne_zero_of_val_lem) (h_step_hyp_59592 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [h_step_hyp_55146 w v]
  ·
    have hee : 1 / (2 * e) * e = 1 / 2 := by field_simp
    have h_step_hyp_15038 : 1 / (2 * e) * e * J = J / 2 := by rw [hee]; ring
    have h_log_le_hyp_836 : e * (1 + Real.log d) ≤ e * Z :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine log_le_of_inf_place_lem_8 (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith))
      h_lt_hyp_1466) fun v => ?_
    rw [h_step_hyp_34334]
    have h_step_hyp_16452 : v (θ : F) ≤ Real.exp (2 * A * J) :=
      (h_step_hyp_59592 v).trans (Real.exp_le_exp.mpr (by linarith [h_le_hyp_9700 v]))
    calc v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ coreArithmeticDef_430 N q d t * v (θ : F)
        ≤ Real.exp (2 * A * J + 1 + Real.log d) ^ coreArithmeticDef_430 N q d t * Real.exp (2 * A * J) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (h_step_hyp_52340 v) _) h_step_hyp_16452 (apply_nonneg _ _)
            (by positivity)
      _ = Real.exp (e * (2 * A * J + 1 + Real.log d) + 2 * A * J) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  ·
    intro h0
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos := h_lt_hyp_916 v
    rw [h0] at hpos
    simp at hpos

  ·
    have hnorm : |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ) : ℝ)| =
        ∏ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ : 𝓞 F) : F) ^ v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
    have h_step_hyp_10502 : ∀ v : InfinitePlace F, (2 * A * J - 2) * e + ((A - infPlaceMatrixSumDef q t (c v)) * J - 1) ≤
        Real.log (v (((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ : 𝓞 F) : F)) := fun v => by
      have hs0 := (Real.exp_pos _).trans_le (h_step_hyp_3878 v)
      have h_ne_zero_hyp_2022 := (Real.exp_pos _).trans_le (h_step_hyp_56074 v)
      rw [h_step_hyp_34334, Real.log_mul (pow_pos hs0 _).ne' h_ne_zero_hyp_2022.ne', Real.log_pow, ← he]
      have h1 : 2 * A * J - 2 ≤ Real.log (v ((∑ ρ, ε ρ : 𝓞 F) : F)) :=
        (Real.le_log_iff_exp_le hs0).mpr (h_step_hyp_3878 v)
      have h2 : (A - infPlaceMatrixSumDef q t (c v)) * J - 1 ≤ Real.log (v (θ : F)) :=
        (Real.le_log_iff_exp_le h_ne_zero_hyp_2022).mpr (h_step_hyp_56074 v)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ e)
      linarith
    have h_step_hyp_6248 : (∑ v : InfinitePlace F, (v.mult : ℝ)) = d := by
      rw [← hd]
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ v : InfinitePlace F, (v.mult :
        ℝ) * ((2 * A * J - 2) * e + ((A - infPlaceMatrixSumDef q t (c v)) * J - 1))
        = ((2 * A * J - 2) * e + A * J - 1 - N * s * J) * ∑ v : InfinitePlace F, (v.mult : ℝ)
          - l * J * ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * c v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hg]
      ring
    have h_step_hyp_48280 : 2 * e + 1 ≤ J := by
      have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ 2 * e)
      linarith
    have h_le_hyp_3272 : (d : ℝ) * (2 * e + 1) ≤ d * J := mul_le_mul_of_nonneg_left h_step_hyp_48280 (by linarith)
    rw [hnorm, Real.log_prod (fun v _ => (pow_pos (h_lt_hyp_916 v) _).ne')]
    simp only [Real.log_pow]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult :
          ℝ) * ((2 * A * J - 2) * e + ((A - infPlaceMatrixSumDef q t (c v)) * J - 1)) := by
          rw [hsplit, h_step_hyp_6248]; linarith
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_step_hyp_10502 v) (Nat.cast_nonneg _)

theorem witt_subspace_eq_lem_1682 : IsInfPlaceFinrankLinIndepNeZeroPred2 wittSubspaceDef_450 :=
  witt_subspace_le_lem_782 artin_galois_eq_lem_5120

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
