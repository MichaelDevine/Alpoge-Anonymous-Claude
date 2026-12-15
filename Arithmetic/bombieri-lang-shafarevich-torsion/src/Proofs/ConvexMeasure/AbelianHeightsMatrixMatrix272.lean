module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrixPart4
public import Proofs.TorusFourier.AbelianHeightsTorusIntegral

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MeasureTheory Filter Topology

variable {g : ℕ}

private def matrixMatrixDef_272 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) (x : Fin g → ℝ) : ℂ :=
  Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ) + α j) +
    2 * Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ))

private def matrixMatrixDef_242 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) (x : Fin g → ℝ) : ℂ :=
  exp (matrixMatrixDef_272 τ α β x)

private lemma convex_measure_prop_of_matrix_lem_8 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) :
    ContDiff ℝ ⊤ (matrixMatrixDef_242 τ α β) := by
  have h : ∀ i, ContDiff ℝ ⊤ (fun x : Fin g → ℝ => (x i : ℂ)) := fun i =>
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  unfold matrixMatrixDef_242 matrixMatrixDef_272
  simp only [dotProduct, mulVec]
  fun_prop

private lemma sum_le_of_matrix_lem_6 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ l : ℝ, 0 < l ∧ ∀ v : Fin g → ℝ, l * ∑ j, v j ^ 2 ≤ v ⬝ᵥ Y *ᵥ v := by
  have hq : ∀ v : Fin g → ℝ, v ≠ 0 → 0 < v ⬝ᵥ Y *ᵥ v := fun v core_arithmetic_eq_lem_15176 => by
    simpa using hY.dotProduct_mulVec_pos core_arithmetic_eq_lem_15176
  have hcont : Continuous fun v : Fin g → ℝ => v ⬝ᵥ Y *ᵥ v :=
    continuous_id.dotProduct (Continuous.matrix_mulVec continuous_const continuous_id)
  by_cases h : ∃ v₀ : Fin g → ℝ, v₀ ≠ 0
  · obtain ⟨v₀, hv₀⟩ := h
    have coeff_ne_zero_of_val_lem : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty :=
      ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, hv₀]⟩
    obtain ⟨w, hw, artin_galois_exists_of_submodule_matrix_lem⟩ :=
      (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn coeff_ne_zero_of_val_lem hcont.continuousOn
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    refine ⟨(w ⬝ᵥ Y *ᵥ w) / (g + 1), div_pos (hq w hw0) (by positivity), fun v => ?_⟩
    by_cases core_arithmetic_eq_lem_15176 : v = 0
    · subst core_arithmetic_eq_lem_15176; simp
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr core_arithmetic_eq_lem_15176
      have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
        simp [norm_smul, hn.ne']
      have h1 : w ⬝ᵥ Y *ᵥ w ≤ (‖v‖⁻¹ • v) ⬝ᵥ Y *ᵥ (‖v‖⁻¹ • v) := artin_galois_exists_of_submodule_matrix_lem hmem
      have nat_deg_eq_of_mvpoly_poly_lem_12 : (‖v‖⁻¹ • v) ⬝ᵥ Y *ᵥ (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * (v ⬝ᵥ Y *ᵥ v) := by
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      have hsum : ∑ j, v j ^ 2 ≤ (g + 1) * ‖v‖ ^ 2 := by
        calc ∑ j, v j ^ 2 ≤ ∑ _j : Fin g, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ => by
              have h2 := norm_le_pi_norm v j
              rw [Real.norm_eq_abs] at h2
              nlinarith [abs_nonneg (v j), sq_abs (v j)]
          _ = g * ‖v‖ ^ 2 := by simp
          _ ≤ (g + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
      have key : (w ⬝ᵥ Y *ᵥ w) * ‖v‖ ^ 2 ≤ v ⬝ᵥ Y *ᵥ v := by
        rw [nat_deg_eq_of_mvpoly_poly_lem_12] at h1
        calc (w ⬝ᵥ Y *ᵥ w) * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ ^ 2 * (v ⬝ᵥ Y *ᵥ v)) * ‖v‖ ^ 2 := by gcongr
          _ = v ⬝ᵥ Y *ᵥ v := by field_simp
      have hqw := hq w hw0
      calc (w ⬝ᵥ Y *ᵥ w) / (g + 1) * ∑ j, v j ^ 2
          ≤ (w ⬝ᵥ Y *ᵥ w) / (g + 1) * ((g + 1) * ‖v‖ ^ 2) := by gcongr
        _ = (w ⬝ᵥ Y *ᵥ w) * ‖v‖ ^ 2 := by field_simp
        _ ≤ _ := key
  · simp only [not_exists, not_not] at h
    refine ⟨1, one_pos, fun v => ?_⟩
    simp [h v]

private lemma convex_measure_eq_of_matrix_lem_140 (τ : Matrix (Fin g) (Fin g) ℂ) (α β x : Fin g → ℝ) :
    (matrixMatrixDef_272 τ α β x).re = -(Real.pi * ((x + α) ⬝ᵥ τ.map Complex.im *ᵥ (x + α))) := by
  have h1 : ((fun j => (x j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) = (((x + α) ⬝ᵥ β : ℝ) : ℂ) := by
    simp [dotProduct, Complex.ofReal_sum]
  have h2 : ((fun j => (x j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ) + α j).im =
      (x + α) ⬝ᵥ τ.map Complex.im *ᵥ (x + α) := by
    simp only [dotProduct, mulVec, Pi.add_apply, ← Complex.ofReal_add, Complex.im_sum,
      Complex.im_ofReal_mul, Complex.im_mul_ofReal, Matrix.map_apply]
  unfold matrixMatrixDef_272
  rw [h1]
  simp [Complex.mul_re, Complex.mul_im, h2]

private lemma exp_norm_le_of_matrix_lem_18 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (α β : Fin g → ℝ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ x, ‖matrixMatrixDef_242 τ α β x‖ ≤ C * ∏ j, Real.exp (-c * x j ^ 2) := by
  obtain ⟨l, hl, h_eq_hyp_1020⟩ := sum_le_of_matrix_lem_6 hτ.2
  refine ⟨Real.pi * l / 2, Real.exp (Real.pi * l * ∑ j, α j ^ 2), by positivity, fun x => ?_⟩
  rw [matrixMatrixDef_242, Complex.norm_exp, convex_measure_eq_of_matrix_lem_140, ← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := h_eq_hyp_1020 (x + α)
  have hsq : ∀ j, x j ^ 2 / 2 - α j ^ 2 ≤ (x + α) j ^ 2 := fun j => by
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (x j + 2 * α j)]
  have hs' : ∑ j, x j ^ 2 / 2 - ∑ j, α j ^ 2 ≤ ∑ j, (x + α) j ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun j _ => hsq j
  have h3 : Real.pi * (l * (∑ j, x j ^ 2 / 2 - ∑ j, α j ^ 2)) ≤
      Real.pi * ((x + α) ⬝ᵥ τ.map Complex.im *ᵥ (x + α)) :=
    mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hs' hl.le) h)
      Real.pi_pos.le
  have h4 : ∑ j, -(Real.pi * l / 2) * x j ^ 2 = -(Real.pi * l) * ∑ j, x j ^ 2 / 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4]
  nlinarith [h3]

private lemma convex_measure_prop_of_matrix_lem_14 (τ : Matrix (Fin g) (Fin g) ℂ)
    (α β : Fin g → ℝ) : (matrixMatrixDef_272 τ α β).HasTemperateGrowth := by
  have hc : ∀ j : Fin g, (fun x : Fin g → ℝ => (x j : ℂ) + α j).HasTemperateGrowth := by
    intro j
    have h := (ContinuousLinearMap.hasTemperateGrowth ((Complex.ofRealCLM).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g => ℝ) j))).add
      (Function.HasTemperateGrowth.const ((α j : ℂ)))
    convert h using 1
    ext x
    simp
  have hs : ∀ i : Fin g,
      (fun x : Fin g → ℝ => ∑ k, τ i k * ((x k : ℂ) + α k)).HasTemperateGrowth := by
    intro i
    exact Function.HasTemperateGrowth.sum
      (fun k _ => (Function.HasTemperateGrowth.const _).mul (hc k))
  unfold matrixMatrixDef_272
  simp only [dotProduct, mulVec]
  fun_prop

private lemma norm_le_lem_1014 (i : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ i Complex.exp z‖ ≤ ‖Complex.exp z‖ := by
  have h : ContDiffAt ℂ i Complex.exp z := Complex.contDiff_exp.contDiffAt
  rw [← h.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

private lemma norm_exists_of_matrix_lem (τ : Matrix (Fin g) (Fin g) ℂ)
    (α β : Fin g → ℝ) (n : ℕ) : ∃ (k : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ x,
      ‖iteratedFDeriv ℝ n (matrixMatrixDef_242 τ α β) x‖ ≤
        M * (1 + ‖x‖) ^ k * ‖matrixMatrixDef_242 τ α β x‖ := by
  obtain ⟨k, C, -, hC⟩ :=
    (convex_measure_prop_of_matrix_lem_14 τ α β).norm_iteratedFDeriv_le_uniform n
  refine ⟨k * n, (n.factorial : ℝ) * (max C 1) ^ n, by positivity, fun x => ?_⟩
  have hx1 : 1 ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
  have hD1 : 1 ≤ max C 1 * (1 + ‖x‖) ^ k :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) hx1
  have key := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := Complex.exp)
    (f := matrixMatrixDef_272 τ α β) Complex.contDiff_exp
    (convex_measure_prop_of_matrix_lem_14 τ α β).1 (mod_cast le_top) x
    (fun i _ => norm_le_lem_1014 i _) (fun i hi core_arithmetic_prop_lem_2620 => by
      calc ‖iteratedFDeriv ℝ i (matrixMatrixDef_272 τ α β) x‖ ≤ C * (1 + ‖x‖) ^ k := hC i core_arithmetic_prop_lem_2620 x
        _ ≤ max C 1 * (1 + ‖x‖) ^ k := by gcongr; exact le_max_left _ _
        _ = (max C 1 * (1 + ‖x‖) ^ k) ^ 1 := (pow_one _).symm
        _ ≤ (max C 1 * (1 + ‖x‖) ^ k) ^ i := pow_le_pow_right₀ hD1 hi)
  calc ‖iteratedFDeriv ℝ n (matrixMatrixDef_242 τ α β) x‖
      ≤ (n.factorial : ℝ) * ‖Complex.exp (matrixMatrixDef_272 τ α β x)‖ *
          (max C 1 * (1 + ‖x‖) ^ k) ^ n := key
    _ = (n.factorial : ℝ) * (max C 1) ^ n * (1 + ‖x‖) ^ (k * n) * ‖matrixMatrixDef_242 τ α β x‖ := by
      rw [mul_pow, ← pow_mul]
      simp only [matrixMatrixDef_242]
      ring

private lemma integrable_exp_abs_eq_lem_2 {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun t : ℝ => (1 + |t|) ^ k * Real.exp (-c * t ^ 2)) := by
  have h1 := integrable_exp_neg_mul_sq hc
  have h2 := (integrable_rpow_mul_exp_neg_mul_sq hc (s := k)
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).norm
  refine ((h1.add h2).const_mul (2 ^ k)).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  have he : 0 < Real.exp (-c * t ^ 2) := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply, norm_mul, Real.rpow_natCast,
    norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos he]
  have hk : (1 + |t|) ^ k ≤ 2 ^ k * (1 + |t| ^ k) := by
    rcases le_total |t| 1 with h | h
    · calc (1 + |t|) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ 2 ^ k * (1 + |t| ^ k) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg t) k])
    · calc (1 + |t|) ^ k ≤ (2 * |t|) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * |t| ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (1 + |t| ^ k) := by gcongr; linarith
  calc (1 + |t|) ^ k * Real.exp (-c * t ^ 2)
      ≤ 2 ^ k * (1 + |t| ^ k) * Real.exp (-c * t ^ 2) := by gcongr
    _ = 2 ^ k * (Real.exp (-c * t ^ 2) + |t| ^ k * Real.exp (-c * t ^ 2)) := by ring

private lemma norm_abs_prod_le_lem_2 (x : Fin g → ℝ) : 1 + ‖x‖ ≤ ∏ j, (1 + |x j|) := by
  have IsSumExistsPred28 : ∀ j, 1 ≤ 1 + |x j| := fun j => by linarith [abs_nonneg (x j)]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset (Fin g), 1 ≤ ∏ j ∈ s, (1 + |x j|) := fun s => by
    exact Finset.prod_induction _ (fun a : ℝ => 1 ≤ a)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun j _ => IsSumExistsPred28 j)
  have hP := mvpoly_poly_tot_deg_le_lem_206 Finset.univ
  have hn : ‖x‖ ≤ ∏ j, (1 + |x j|) - 1 := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => ?_
    rw [Real.norm_eq_abs, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    nlinarith [mvpoly_poly_tot_deg_le_lem_206 (Finset.univ.erase j), abs_nonneg (x j)]
  linarith

private lemma integrable_norm_eq_of_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (α β : Fin g → ℝ) (n : ℕ) :
    Integrable (fun x => ‖iteratedFDeriv ℝ n (matrixMatrixDef_242 τ α β) x‖) := by
  obtain ⟨c, C, hc, hb⟩ := exp_norm_le_of_matrix_lem_18 hτ α β
  obtain ⟨k, M, hM, diff_deriv_eq_lem_12⟩ := norm_exists_of_matrix_lem τ α β n
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (matrixMatrixDef_242 τ α β) :=
    (convex_measure_prop_of_matrix_lem_14 τ α β).1.cexp
  have hcont : Continuous fun x => ‖iteratedFDeriv ℝ n (matrixMatrixDef_242 τ α β) x‖ :=
    (hcd.continuous_iteratedFDeriv (mod_cast le_top)).norm
  have hint : Integrable
      (fun x : Fin g → ℝ => ∏ j, (1 + |x j|) ^ k * Real.exp (-c * x j ^ 2)) :=
    Integrable.fintype_prod (f := fun _ t => (1 + |t|) ^ k * Real.exp (-c * t ^ 2))
      (μ := fun _ => volume) (fun _ => integrable_exp_abs_eq_lem_2 hc k)
  refine (hint.const_mul (M * |C|)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_norm]
  have hE : 0 ≤ ∏ j, Real.exp (-c * x j ^ 2) := by positivity
  calc ‖iteratedFDeriv ℝ n (matrixMatrixDef_242 τ α β) x‖
      ≤ M * (1 + ‖x‖) ^ k * ‖matrixMatrixDef_242 τ α β x‖ := diff_deriv_eq_lem_12 x
    _ ≤ M * (∏ j, (1 + |x j|)) ^ k * (|C| * ∏ j, Real.exp (-c * x j ^ 2)) := by
      gcongr
      · exact norm_abs_prod_le_lem_2 x
      · exact (hb x).trans (by gcongr; exact le_abs_self C)
    _ = M * |C| * ∏ j, (1 + |x j|) ^ k * Real.exp (-c * x j ^ 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring

private def contDef_40 : (Fin g → ℝ) →L[ℝ] (Fin g → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
        ((Fin g → ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((Fin g → ℝ) →L[ℝ] ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun v w : Fin g → ℝ => v ⬝ᵥ w) add_dotProduct smul_dotProduct
        dotProduct_add dotProduct_smul)

private lemma convex_measure_eq_lem_4096 (v w : Fin g → ℝ) : contDef_40 v w = v ⬝ᵥ w := rfl

private lemma convex_measure_eq_lem_2772 (f : (Fin g → ℝ) → ℂ) (m : Fin g → ℤ) :
    torusIntegralDef f m = VectorFourier.fourierIntegral Real.fourierChar volume
      (contDef_40 (g := g)).toLinearMap₁₂ f (fun j => (m j : ℝ)) := by
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  unfold torusIntegralDef
  congr 1
  ext x
  rw [smul_eq_mul, mul_comm]
  congr 2
  have hL : (contDef_40 (g := g)).toLinearMap₁₂ x (fun j => (m j : ℝ)) =
      x ⬝ᵥ fun j => (m j : ℝ) := rfl
  rw [hL]
  simp only [dotProduct, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_intCast, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma norm_abs_le_of_matrix_lem_2 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (α β : Fin g → ℝ) (n : ℕ) :
    ∃ B : ℝ, ∀ (m : Fin g → ℤ) (j : Fin g),
      |(m j : ℝ)| ^ n * ‖torusIntegralDef (matrixMatrixDef_242 τ α β) m‖ ≤ B := by
  refine ⟨(2 * Real.pi * ‖(contDef_40 (g := g))‖) ^ 0 * (2 * 0 + 2 : ℝ) ^ n *
    ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
      ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (matrixMatrixDef_242 τ α β) v‖, fun m j => ?_⟩
  have h := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le
    (L := contDef_40 (g := g)) (μ := volume) (K := 0) (N := ⊤)
    ((convex_measure_prop_of_matrix_lem_8 τ α β).of_le le_top) (fun k n hk _ => by
      obtain rfl : k = 0 := by exact_mod_cast Nat.le_zero.mp (by exact_mod_cast hk)
      simpa using integrable_norm_eq_of_matrix_lem hτ α β n)
    (k := 0) (n := n) le_rfl le_top (Pi.single j 1) (fun j => (m j : ℝ))
  rw [norm_iteratedFDeriv_zero, convex_measure_eq_lem_4096, single_dotProduct, one_mul,
    ← convex_measure_eq_lem_2772] at h
  refine h.trans (le_of_eq ?_)
  rw [Pi.norm_single, norm_one, one_pow, one_mul]
  norm_num

private lemma convex_measure_le_lem_2866 (M : ℝ) (hM : 0 ≤ M) (k : ℕ) :
    (1 + M) ^ (2 * k) ≤ 4 ^ k * (1 + M ^ (2 * k)) := by
  have h4 : (4 : ℝ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rcases le_total M 1 with h | h
  · calc (1 + M) ^ (2 * k) ≤ 2 ^ (2 * k) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 4 ^ k * 1 := by rw [h4, mul_one]
      _ ≤ 4 ^ k * (1 + M ^ (2 * k)) := by gcongr; linarith [pow_nonneg hM (2 * k)]
  · calc (1 + M) ^ (2 * k) ≤ (2 * M) ^ (2 * k) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 4 ^ k * M ^ (2 * k) := by rw [mul_pow, h4]
      _ ≤ 4 ^ k * (1 + M ^ (2 * k)) := by gcongr; linarith

private lemma abs_eq_lem_672 :
    Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
  refine ((Real.summable_one_div_int_add_rpow (1 / 2) 2).mpr one_lt_two).of_nonneg_of_le
    (fun k => by positivity) fun k => ?_
  have hk : (k : ℝ) + 1 / 2 ≠ 0 := by
    have : (2 * k + 1 : ℤ) ≠ 0 := by omega
    intro h
    apply this
    exact_mod_cast (by linarith : (2 * (k : ℝ) + 1) = 0)
  have hle : |(k : ℝ) + 1 / 2| ≤ 1 + |(k : ℝ)| :=
    calc |(k : ℝ) + 1 / 2| ≤ |(k : ℝ)| + |1 / 2| := abs_add_le _ _
      _ ≤ 1 + |(k : ℝ)| := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  rw [Real.rpow_two, one_div]
  exact inv_anti₀ (pow_pos (abs_pos.mpr hk) 2) (pow_le_pow_left₀ (abs_nonneg _) hle 2)

private lemma convex_measure_prop_of_matrix_lem_26 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (α β : Fin g → ℝ) : Summable (torusIntegralDef (matrixMatrixDef_242 τ α β)) := by
  obtain ⟨B, hB⟩ := norm_abs_le_of_matrix_lem_2 hτ α β (2 * g)
  set constantZero := ∫ v, ‖matrixMatrixDef_242 τ α β v‖ with hB0
  have h0 : ∀ m, ‖torusIntegralDef (matrixMatrixDef_242 τ α β) m‖ ≤ constantZero := fun m => by
    rw [convex_measure_eq_lem_2772]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have h_le_hyp_3668 : 0 ≤ constantZero := (norm_nonneg _).trans (h0 0)
  have hbound : ∀ m : Fin g → ℤ, ‖torusIntegralDef (matrixMatrixDef_242 τ α β) m‖ ≤
      4 ^ g * (constantZero + max B 0) * ∏ j, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by
    intro m
    rcases isEmpty_or_nonempty (Fin g) with hg | hg
    · have : g = 0 := by
        by_contra h
        exact hg.false ⟨0, Nat.pos_of_ne_zero h⟩
      subst this
      simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, one_mul, mul_one]
      linarith [h0 m, le_max_right B 0]
    obtain ⟨ideal_zmod_eventually_lem, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => |(m j : ℝ)|)
      Finset.univ_nonempty
    set M := |(m ideal_zmod_eventually_lem : ℝ)| with hM
    have prop_fld_1538 : 0 ≤ M := abs_nonneg _
    have mvpoly_poly_tot_deg_le_lem_206 : ((1 + M) ^ (2 * g))⁻¹ ≤ ∏ j, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by
      rw [show ((1 + M) ^ (2 * g))⁻¹ = ∏ _j : Fin g, ((1 + M) ^ 2)⁻¹ by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul]]
      gcongr with j hj
      exact hj0 j hj
    have h_eq_hyp_1326 : ‖torusIntegralDef (matrixMatrixDef_242 τ α β) m‖ * (1 + M) ^ (2 * g) ≤
        4 ^ g * (constantZero + max B 0) := by
      calc ‖torusIntegralDef (matrixMatrixDef_242 τ α β) m‖ * (1 + M) ^ (2 * g)
          ≤ ‖torusIntegralDef (matrixMatrixDef_242 τ α β) m‖ * (4 ^ g * (1 + M ^ (2 * g))) := by
            gcongr; exact convex_measure_le_lem_2866 M prop_fld_1538 g
        _ = 4 ^ g * (‖torusIntegralDef (matrixMatrixDef_242 τ α β) m‖ +
            M ^ (2 * g) * ‖torusIntegralDef (matrixMatrixDef_242 τ α β) m‖) := by ring
        _ ≤ 4 ^ g * (constantZero + max B 0) := by
            gcongr
            · exact h0 m
            · exact (hB m ideal_zmod_eventually_lem).trans (le_max_left _ _)
    have hpos : 0 < (1 + M) ^ (2 * g) := by positivity
    calc ‖torusIntegralDef (matrixMatrixDef_242 τ α β) m‖
        = ‖torusIntegralDef (matrixMatrixDef_242 τ α β) m‖ * (1 + M) ^ (2 * g) *
            ((1 + M) ^ (2 * g))⁻¹ := by field_simp
      _ ≤ 4 ^ g * (constantZero + max B 0) * ((1 + M) ^ (2 * g))⁻¹ := by gcongr
      _ ≤ 4 ^ g * (constantZero + max B 0) * ∏ j, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by gcongr
  exact Summable.of_norm_bounded
    ((prod_eq_lem_416 (fun k => by positivity) abs_eq_lem_672).mul_left _) hbound

theorem convex_measure_eq_lem_2078 : IsMatrixSumIntegralEqPred := by
  intro g τ hτ α β
  obtain ⟨c, C, hc, hb⟩ := exp_norm_le_of_matrix_lem_18 hτ α β
  have h := torus_fourier_prop_of_cont_exp_lem (convex_measure_prop_of_matrix_lem_8 τ α β).continuous hc hb
    (convex_measure_prop_of_matrix_lem_26 hτ α β)
  convert h using 1
  · simp [matrixSumMatrixDef_32, matrixMatrixDef_242, matrixMatrixDef_272]
  · congr 1
    ext m
    simp only [torusIntegralDef, matrixMatrixDef_242, matrixMatrixDef_272, ← Complex.exp_add]
    congr 1

end Arithmetic2.AbelianHeights
