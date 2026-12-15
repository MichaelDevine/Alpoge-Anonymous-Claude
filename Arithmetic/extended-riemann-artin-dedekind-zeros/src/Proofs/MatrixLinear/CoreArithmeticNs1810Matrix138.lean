module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16
public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.CoreArithmetic.CoreArithmeticNs1810LogSumLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CoreArithmeticNs3950

def matrixDef_138 (x : OnePoint ℤ) : Matrix (Fin 2) (Fin 2) ℤ := x.elim !![0, 1; -1, 0] convexMeasureDef_306

private def computable_abs_exists_lem (s : ℤ) (x : OnePoint ℤ) : ℤ := x.elim 1 (fun c => c - s)

private def prodDef_152 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) : ℤ := ∏ v, computable_abs_exists_lem s (node v)

private def IsSumEqZeroPred6 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) : ℤ :=
  (node v).elim 0 (fun c => prodDef_152 node s / (c - s))

private def artinGaloisDef_1432 (s M : ℤ) : Matrix (Fin 2) (Fin 2) ℚ := !![(s : ℚ), (M : ℚ); 1, 0]

private lemma matrix_linear_eq_lem_10346 (x : OnePoint ℤ) (s : ℤ) :
    (matrixMatrixDef_262 ℚ (matrixDef_138 x)) 0 0 * (s : ℚ) + (matrixMatrixDef_262 ℚ (matrixDef_138 x)) 0 1 * 1 = x.elim 1 (fun c => ((s - c : ℤ) : ℚ)) := by
  induction x using OnePoint.rec with
  | infty => simp [matrixDef_138, matrixMatrixDef_262]
  | coe c => simp [matrixDef_138, matrixMatrixDef_262, convexMeasureDef_306]; ring

private lemma norm_abs_ne_zero_lem_2 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : MatrixLinearNs110} (E : WittSubspaceNs624 A k)
    (h_ne_zero_hyp_186 : ∀ v, E.submoduleZmodDef_2 v = matrixDef_138 (node v)) (hoff : E.MatrixLinearNs2764 ((s : ℚ), 1)) (v : Fin k) : computable_abs_exists_lem s (node v) ≠ 0 := by
  have h := hoff.2 v
  rw [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast v, h_ne_zero_hyp_186 v] at h
  simp only at h
  rw [matrix_linear_eq_lem_10346] at h
  induction hx : node v using OnePoint.rec with
  | infty => simp [computable_abs_exists_lem]
  | coe c =>
    rw [hx] at h
    simp only [computable_abs_exists_lem, OnePoint.elim_some] at h ⊢
    intro h0
    apply h
    have : s - c = 0 := by omega
    simp [this]

private lemma matrix_linear_ne_zero_lem_706 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : MatrixLinearNs110} (E : WittSubspaceNs624 A k)
    (h_ne_zero_hyp_186 : ∀ v, E.submoduleZmodDef_2 v = matrixDef_138 (node v)) (hoff : E.MatrixLinearNs2764 ((s : ℚ), 1)) : prodDef_152 node s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => norm_abs_ne_zero_lem_2 node s E h_ne_zero_hyp_186 hoff v

private lemma matrix_linear_dvd_lem_32 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) (c : ℤ) (hc : node v = c) :
    c - s ∣ prodDef_152 node s := by
  have : computable_abs_exists_lem s (node v) = c - s := by rw [hc]; rfl
  rw [← this]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ v)


private lemma inj_prop_lem_186 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : prodDef_152 node s ≠ 0)
    (hinj : Function.Injective node) : Function.Injective (IsSumEqZeroPred6 node s) := by
  intro v w h
  apply hinj
  unfold IsSumEqZeroPred6 at h
  induction core_arithmetic_eq_lem_15176 : node v using OnePoint.rec with
  | infty =>
    induction hw : node w using OnePoint.rec with
    | infty => rfl
    | coe c =>
      rw [core_arithmetic_eq_lem_15176, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := matrix_linear_dvd_lem_32 node s w c hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [← h, mul_zero] at hq; exact absurd hq hM
  | coe c =>
    induction hw : node w using OnePoint.rec with
    | infty =>
      rw [core_arithmetic_eq_lem_15176, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := matrix_linear_dvd_lem_32 node s v c core_arithmetic_eq_lem_15176
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [h, mul_zero] at hq; exact absurd hq hM
    | coe c' =>
      rw [core_arithmetic_eq_lem_15176, hw] at h
      simp only [OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := matrix_linear_dvd_lem_32 node s v c core_arithmetic_eq_lem_15176
      obtain ⟨q', hq'⟩ := matrix_linear_dvd_lem_32 node s w c' hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have hc' : c' - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq'; exact hM hq'
      have e1 : prodDef_152 node s / (c - s) = q := by rw [hq, Int.mul_ediv_cancel_left _ hc]
      have e2 : prodDef_152 node s / (c' - s) = q' := by rw [hq', Int.mul_ediv_cancel_left _ hc']
      rw [e1, e2] at h
      subst h
      have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro h0; rw [h0, mul_zero] at hq; exact hM hq
      have : (c - s) * q = (c' - s) * q := by rw [← hq, ← hq']
      have := mul_right_cancel₀ polynomial_rings_eq_lem_1442 this
      have : c = c' := by omega
      rw [this]

private lemma abs_le_lem_1820 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : prodDef_152 node s ≠ 0) (v : Fin k) :
    |IsSumEqZeroPred6 node s v| ≤ ((prodDef_152 node s).natAbs : ℤ) := by
  unfold IsSumEqZeroPred6
  induction core_arithmetic_eq_lem_15176 : node v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some]
    obtain ⟨q, hq⟩ := matrix_linear_dvd_lem_32 node s v c core_arithmetic_eq_lem_15176
    have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
    rw [hq, Int.mul_ediv_cancel_left _ hc, Int.natCast_natAbs, abs_mul]
    have : 1 ≤ |c - s| := Int.one_le_abs hc
    nlinarith [abs_nonneg q]

private lemma abs_le_lem_1534 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) : (((prodDef_152 node s).natAbs : ℤ) : ℝ) ≤ ((H : ℝ) + |(s : ℝ)|) ^ k := by
  have hz : ((prodDef_152 node s).natAbs : ℤ) ≤ ((H : ℤ) + |s|) ^ k := by
    rw [Int.natCast_natAbs, prodDef_152, Finset.abs_prod]
    calc ∏ v, |computable_abs_exists_lem s (node v)| ≤ ∏ _v : Fin k, ((H : ℤ) + |s|) := by
          gcongr with v _
          induction core_arithmetic_eq_lem_15176 : node v using OnePoint.rec with
          | infty => simp [computable_abs_exists_lem]; have : (1 : ℤ) ≤ H := by exact_mod_cast hH
                     linarith [abs_nonneg s]
          | coe c =>
            simp only [computable_abs_exists_lem, OnePoint.elim_some]
            have := hn v c core_arithmetic_eq_lem_15176
            calc |c - s| ≤ |c| + |s| := abs_sub _ _
              _ ≤ _ := by linarith
      _ = _ := by simp
  have := (Int.cast_le (R := ℝ)).mpr hz
  simpa using this

private def matrixLinearDef_712 {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k) (s M : ℤ) (hM : M ≠ 0) : ConvexMeasureNs2026.Data2 A.M k where
  g v := E.g v * artinGaloisDef_1432 s M
  det v := by
    rw [Matrix.det_mul]
    refine mul_ne_zero (E.det v) ?_
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [artinGaloisDef_1432, Matrix.det_fin_two_of] using hM'
  IsMatrixLePred24 := by
    intro v w hvw h
    apply E.IsMatrixLePred24 hvw
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simp only [Matrix.mul_apply, Fin.sum_univ_two, artinGaloisDef_1432, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val'] at h
    apply mul_left_cancel₀ hM'
    linear_combination -h
  z := E.z
  R := E.R
  int := E.int

private def injDef_52 {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k) (n : Fin k → ℤ) (hn : Function.Injective n) :
    WittSubspaceNs624 A k where
  g v := matrixMatrixDef_262 ℚ (convexMeasureDef_306 (n v))
  det v := by simp [matrixMatrixDef_262, convexMeasureDef_306, Matrix.det_fin_two]
  IsMatrixLePred24 := by
    intro v w hvw h
    apply hn.ne hvw
    simp [matrixMatrixDef_262, convexMeasureDef_306] at h
    exact_mod_cast h.symm
  z := E.z
  R := E.R
  int := E.int
  submoduleZmodDef_2 v := convexMeasureDef_306 (n v)
  cast _ := rfl
  one v := by simp [convexMeasureDef_306, Matrix.det_fin_two]
  fin := E.fin
  H := ∑ v, matrixMatrixDef_2 (convexMeasureDef_306 (n v))
  bound v := Finset.single_le_sum (f := fun v => matrixMatrixDef_2 (convexMeasureDef_306 (n v))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

private lemma matrix_linear_eq_of_inj_lem_36 {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k) (node : Fin k → OnePoint ℤ) (s : ℤ)
    (hinj : Function.Injective node) (h_ne_zero_hyp_186 : ∀ v, E.submoduleZmodDef_2 v = matrixDef_138 (node v)) (hoff : E.MatrixLinearNs2764 ((s : ℚ), 1)) :
    E.convex_measure_eq_lem_120 ((s : ℚ), 1) = (injDef_52 E (IsSumEqZeroPred6 node s)
      (inj_prop_lem_186 node s (matrix_linear_ne_zero_lem_706 node s E h_ne_zero_hyp_186 hoff) hinj)).convex_measure_eq_lem_120 (1, 0) := by
  have hM := matrix_linear_ne_zero_lem_706 node s E h_ne_zero_hyp_186 hoff
  set E2 := injDef_52 E (IsSumEqZeroPred6 node s) (inj_prop_lem_186 node s hM hinj) with val_fld_1674
  have h_le_hyp_6370 : E2.MatrixLinearNs2764 ((1 : ℚ), 0) := ⟨by simp, fun v => by simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E2, injDef_52, matrixMatrixDef_262, convexMeasureDef_306]⟩
  rw [← E.toData2.convex_measure_ne_zero_lem_170 hoff, ← E2.toData2.convex_measure_ne_zero_lem_170 h_le_hyp_6370]
  have diff_det_eq_of_matrix_lem_6 : (artinGaloisDef_1432 s (prodDef_152 node s)).det ≠ 0 := by
    have hM' : (prodDef_152 node s : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [artinGaloisDef_1432, Matrix.det_fin_two_of] using hM'
  have h2 := ConvexMeasureNs2026.convex_measure_eq_of_matrix_det_lem_16 E.toData2 (matrixLinearDef_712 E s (prodDef_152 node s) hM) (artinGaloisDef_1432 s (prodDef_152 node s)) diff_det_eq_of_matrix_lem_6
    (fun v => rfl) rfl ((1 : ℚ), 0)
  have hg : ∀ v, ∃ c : ℚ, E2.g ((Function.Embedding.refl (Fin k)) v) 0 =
      c • (matrixLinearDef_712 E s (prodDef_152 node s) hM).g v 0 := by
    intro v
    simp only [Function.Embedding.refl_apply]
    induction core_arithmetic_eq_lem_15176 : node v using OnePoint.rec with
    | infty =>
      refine ⟨1, ?_⟩
      ext j
      fin_cases j <;> simp [E2, injDef_52, matrixLinearDef_712, E.cast v, h_ne_zero_hyp_186 v, core_arithmetic_eq_lem_15176, matrixDef_138, IsSumEqZeroPred6, artinGaloisDef_1432, matrixMatrixDef_262, convexMeasureDef_306,
        Matrix.mul_apply, Fin.sum_univ_two]
    | coe c =>
      obtain ⟨q, hq⟩ := matrix_linear_dvd_lem_32 node s v c core_arithmetic_eq_lem_15176
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have h_cont_hyp_126 : IsSumEqZeroPred6 node s v = q := by simp [IsSumEqZeroPred6, core_arithmetic_eq_lem_15176, hq, Int.mul_ediv_cancel_left _ hc]
      have mvpoly_poly_supp_mem_lem_114 : ((s : ℚ) - c) ≠ 0 := by
        intro h0; apply hc; have : (c : ℚ) - s = 0 := by linarith
        exact_mod_cast this
      refine ⟨1 / ((s : ℚ) - c), ?_⟩
      ext j
      fin_cases j
      · simp [E2, injDef_52, matrixLinearDef_712, E.cast v, h_ne_zero_hyp_186 v, core_arithmetic_eq_lem_15176, matrixDef_138, artinGaloisDef_1432, matrixMatrixDef_262, convexMeasureDef_306,
          Matrix.mul_apply, Fin.sum_univ_two]
        field_simp
        ring
      · simp [E2, injDef_52, matrixLinearDef_712, E.cast v, h_ne_zero_hyp_186 v, core_arithmetic_eq_lem_15176, matrixDef_138, artinGaloisDef_1432, matrixMatrixDef_262, convexMeasureDef_306,
          Matrix.mul_apply, Fin.sum_univ_two, h_cont_hyp_126, hq]
        field_simp
        ring
  have h3 := ConvexMeasureNs2026.sum_eq_lem_1406 (matrixLinearDef_712 E s (prodDef_152 node s) hM) E2.toData2 (Function.Embedding.refl _)
    (fun _ => 0) hg (fun v => by simp [E2, injDef_52, matrixLinearDef_712]) (fun w hw => absurd ⟨w, rfl⟩ hw)
    ((1 : ℚ), 0) 1 one_ne_zero
  simp only [one_smul, Finset.sum_const_zero, Int.cast_zero, FilteredRingGrading.convex_measure_eq_lem_2798] at h3
  rw [h3, h2]
  simp [artinGaloisDef_1432]

private lemma log_abs_le_lem_46 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) (hM : prodDef_152 node s ≠ 0) :
    Real.log (2 * ((prodDef_152 node s).natAbs : ℝ)) ≤ 2 * k * Real.log (2 * H + |(s : ℝ)|) := by
  have hb := abs_le_lem_1534 node s H hH hn
  push_cast at hb
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set X : ℝ := 2 * H + |(s : ℝ)| with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg (s : ℝ); linarith
  have hpos : (0 : ℝ) < 2 * ((prodDef_152 node s).natAbs : ℝ) := by
    have : (0 : ℝ) < ((prodDef_152 node s).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hM
    linarith
  have h1 : ((prodDef_152 node s).natAbs : ℝ) ≤ X ^ k := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (show (H : ℝ) + |(s : ℝ)| ≤ X by linarith) k)
    simpa using hb
  have h2 : 2 * ((prodDef_152 node s).natAbs : ℝ) ≤ X ^ (2 * k) := by
    calc 2 * ((prodDef_152 node s).natAbs : ℝ) ≤ X * X ^ k := by nlinarith [pow_pos (by linarith : (0 : ℝ) < X) k]
      _ = X ^ (k + 1) := by ring
      _ ≤ X ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by  omega)
  calc Real.log (2 * ((prodDef_152 node s).natAbs : ℝ)) ≤ Real.log (X ^ (2 * k)) := Real.log_le_log hpos h2
    _ = 2 * k * Real.log X := by rw [Real.log_pow]; push_cast; ring

theorem log_inj_abs_le_lem : ∃ C : ℝ, ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (E : WittSubspaceNs624 A k) (node : Fin k → OnePoint ℤ)
    (H R : ℕ) (s : ℤ), 1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v (c : ℤ), node v = c → |c| ≤ H) →
    (∀ v, E.submoduleZmodDef_2 v = matrixDef_138 (node v)) → (∀ v, E.R v = R) → 1 ≤ R → E.MatrixLinearNs2764 ((s : ℚ), 1) →
      d.D (E.convex_measure_eq_lem_120 ((s : ℚ), 1)) ≤ ∑ v, d.D (E.z v) +
        C * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 + C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C0, val_fld_5594⟩ := log_inj_abs_le_lem_4
  refine ⟨2 * |C0|, ?_⟩
  intro A d k E node H R s hk hinj hH hn h_ne_zero_hyp_186 hR hR1 hoff
  have hM := matrix_linear_ne_zero_lem_706 node s E h_ne_zero_hyp_186 hoff
  have h_inj_hyp_128 := inj_prop_lem_186 node s hM hinj
  have hM1 : 1 ≤ (prodDef_152 node s).natAbs := Int.natAbs_pos.mpr hM
  have hb := val_fld_5594 A d k (injDef_52 E (IsSumEqZeroPred6 node s) h_inj_hyp_128) (IsSumEqZeroPred6 node s) (prodDef_152 node s).natAbs R hk h_inj_hyp_128 hM1
    (fun v => abs_le_lem_1820 node s hM v) (fun _ => rfl) hR hR1
  rw [matrix_linear_eq_of_inj_lem_36 E node s hinj h_ne_zero_hyp_186 hoff]
  have hL := log_abs_le_lem_46 node s H hk hH hn hM
  have hN : 0 ≤ ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * ((prodDef_152 node s).natAbs : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((prodDef_152 node s).natAbs : ℝ) := by exact_mod_cast hM1
    linarith
  have core_arithmetic_exists_lem_758 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_hyp_14068 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hLr : 0 ≤ Real.log (2 * k * R) := by
    apply Real.log_nonneg
    nlinarith
  have t1 : C0 * k * Real.log (2 * ((prodDef_152 node s).natAbs : ℝ)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 ≤
      2 * |C0| * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := by
    have a1 : C0 * k * Real.log (2 * ((prodDef_152 node s).natAbs : ℝ)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 ≤
        |C0| * (k * Real.log (2 * ((prodDef_152 node s).natAbs : ℝ)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2) := by
      have hp : 0 ≤ (k : ℝ) * Real.log (2 * ((prodDef_152 node s).natAbs : ℝ)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := by
        positivity
      calc _ = C0 * ((k : ℝ) * Real.log (2 * ((prodDef_152 node s).natAbs : ℝ)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C0) hp
    have a2 : (k : ℝ) * Real.log (2 * ((prodDef_152 node s).natAbs : ℝ)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 ≤
        k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := by gcongr
    calc _ ≤ |C0| * (k * Real.log (2 * ((prodDef_152 node s).natAbs : ℝ)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2) := a1
      _ ≤ |C0| * (k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2) := by gcongr
      _ = _ := by ring
  have t2 : C0 * k * R * Real.log (2 * k * R) ≤ 2 * |C0| * k * R * Real.log (2 * k * R) := by
    have : C0 ≤ 2 * |C0| := by linarith [le_abs_self C0, abs_nonneg C0]
    have hp : 0 ≤ (k : ℝ) * R * Real.log (2 * k * R) := by positivity
    nlinarith
  have e1 : ∑ v, d.D ((injDef_52 E (IsSumEqZeroPred6 node s) h_inj_hyp_128).z v) = ∑ v, d.D (E.z v) := rfl
  have e2 : ∑ v, norm_integral_eq_of_measurable_lem ((injDef_52 E (IsSumEqZeroPred6 node s) h_inj_hyp_128).z v) ^ 2 = ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := rfl
  rw [e1, e2] at hb
  linarith

end CoreArithmeticNs3950

end ArtinDedekindLSeries.CoreArithmeticNs1810
