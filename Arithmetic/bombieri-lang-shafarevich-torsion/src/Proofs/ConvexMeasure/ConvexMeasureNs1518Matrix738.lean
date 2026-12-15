module
public import Proofs.AbelianHeights.MatrixAbsMatrix

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ConvexMeasureNs1518

open Complex Matrix MeasureTheory

variable {g M : ℕ}

private def matrixDef_738 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : ℂ :=
  exp (Real.pi * I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
      τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
      fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

private lemma sum_eq_of_matrix_lem_188 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) : matrixDef_362 M τ z c = ∑' n, matrixDef_738 M τ z c n :=
  rfl

private lemma convex_measure_eq_of_matrix_lem_100 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u m z B P : Fin g → ℂ) (k : ℤ) (hk : u ⬝ᵥ P - m ⬝ᵥ B = k) :
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + (P + τ *ᵥ m) + B))) =
      exp (-(Real.pi * I * (m ⬝ᵥ τ *ᵥ m)) - 2 * Real.pi * I * (m ⬝ᵥ z)) *
        exp (Real.pi * I * ((u + m) ⬝ᵥ τ *ᵥ (u + m)) +
          2 * Real.pi * I * ((u + m) ⬝ᵥ (z + B))) := by
  have hsym : m ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  have he : Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + (P + τ *ᵥ m) + B)) =
      (-(Real.pi * I * (m ⬝ᵥ τ *ᵥ m)) - 2 * Real.pi * I * (m ⬝ᵥ z) +
        (Real.pi * I * ((u + m) ⬝ᵥ τ *ᵥ (u + m)) +
          2 * Real.pi * I * ((u + m) ⬝ᵥ (z + B)))) + k * (2 * Real.pi * I) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (2 * Real.pi * I) * hk - (Real.pi * I) * hsym
  rw [he, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_eq_lem_2220 (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (n p q : Fin g → ℤ) :
    (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (M : ℂ) * p j) -
        (fun j => (M : ℂ) * q j) ⬝ᵥ (fun j => ((c.2 j : ℕ) : ℂ) / M) =
      ((∑ j, (M * n j * p j + (c.1 j : ℕ) * p j - q j * (c.2 j : ℕ)) : ℤ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private lemma convex_measure_eq_of_matrix_lem_108 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    matrixDef_738 M τ (z + IsMvpolyPolyMatrixLtPred12 τ M p q) c n =
      exp (-(Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * q j)) -
          2 * Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ z)) *
        matrixDef_738 M τ z c (n + fun j => (M : ℤ) * q j) := by
  have h := convex_measure_eq_of_matrix_lem_100 hτ (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M)
    (fun j => (M : ℂ) * q j) z (fun j => ((c.2 j : ℕ) : ℂ) / M) (fun j => (M : ℂ) * p j) _
    (sum_eq_lem_2220 hM c n p q)
  have hu : ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + fun j => (M : ℂ) * q j) =
      fun j => (((n + fun j => (M : ℤ) * q j) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [hu] at h
  unfold matrixDef_738 IsMvpolyPolyMatrixLtPred12
  convert h using 3

theorem convex_measure_eq_of_matrix_lem_102 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) :
    ∃ E : ℂ, E ≠ 0 ∧ ∀ c : CoreArithmeticNs3768 g M,
      matrixDef_362 M τ (z + IsMvpolyPolyMatrixLtPred12 τ M p q) c = E * matrixDef_362 M τ z c := by
  refine ⟨exp (-(Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * q j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ z)), exp_ne_zero _, fun c => ?_⟩
  rw [sum_eq_of_matrix_lem_188, sum_eq_of_matrix_lem_188]
  simp_rw [convex_measure_eq_of_matrix_lem_108 hτ hM p q z c]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight (fun j => (M : ℤ) * q j)).tsum_eq (matrixDef_738 M τ z c)

private def matrixDef_132 (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((Fin g → ℝ) × (Fin g → ℝ)) →ₗ[ℝ] (Fin g → ℂ) where
  toFun idealDef_14 := (fun j => (idealDef_14.1 j : ℂ)) + τ *ᵥ fun j => (idealDef_14.2 j : ℂ)
  map_add' a b := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun k _ => by ring

private lemma convex_measure_eq_of_matrix_lem_58 (τ : Matrix (Fin g) (Fin g) ℂ)
    (idealDef_14 : (Fin g → ℝ) × (Fin g → ℝ)) :
    matrixDef_132 τ idealDef_14 = (fun j => (idealDef_14.1 j : ℂ)) + τ *ᵥ fun j => (idealDef_14.2 j : ℂ) :=
  rfl

private lemma convex_measure_eq_of_matrix_lem_76 (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ) (j : Fin g) :
    ((τ *ᵥ fun k => (y k : ℂ)) j).im = ((τ.map Complex.im) *ᵥ y) j := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma inj_prop_of_matrix_lem_16 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    Function.Injective (matrixDef_132 τ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ h
  have hy : y = 0 := by
    by_contra hy
    have hpos := hτ.2.dotProduct_mulVec_pos hy
    have core_arithmetic_eq_of_has_deriv_lem : (τ.map Complex.im) *ᵥ y = 0 := by
      ext j
      have := congrArg (fun v => (v j).im) h
      simpa [convex_measure_eq_of_matrix_lem_58, convex_measure_eq_of_matrix_lem_76] using this
    simp [core_arithmetic_eq_of_has_deriv_lem] at hpos
  subst hy
  have hx : x = 0 := by
    ext j
    have := congrArg (fun v => (v j).re) h
    simpa [convex_measure_eq_of_matrix_lem_58, Matrix.mulVec, dotProduct] using this
  simp [hx]

private lemma surj_prop_of_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    Function.Surjective (matrixDef_132 τ) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring)).mp
    (inj_prop_of_matrix_lem_16 hτ)

private lemma convex_measure_mem_of_matrix_lem_8 (τ : Matrix (Fin g) (Fin g) ℂ) {M : ℕ}
    (hM : 0 < M) (x y : Fin g → ℝ) :
    matrixDef_132 τ (x, y) - IsMvpolyPolyMatrixLtPred12 τ M (fun j => ⌊x j / M⌋) (fun j => ⌊y j / M⌋)
      ∈ IsMatrixAbsMatrixExistsPred2 τ M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun j => x j - M * ⌊x j / M⌋, fun j => y j - M * ⌊y j / M⌋,
    fun j => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have := Int.floor_le (x j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (x j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · have := Int.floor_le (y j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (y j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · ext j
    simp only [IsMvpolyPolyMatrixLtPred12, convex_measure_eq_of_matrix_lem_58, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

private lemma convex_measure_mem_of_abs_lem_6 {M : ℕ} (hM : 0 < M) {t R : ℝ} (ht : |t| ≤ R) :
    ⌊t / M⌋ ∈ Set.Icc (-⌈R / M⌉) ⌈R / M⌉ := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : -R / M ≤ t / M := div_le_div_of_nonneg_right (by linarith [neg_abs_le t]) hM'.le
  have h2 : t / M ≤ R / M := div_le_div_of_nonneg_right (le_trans (le_abs_self t) ht) hM'.le
  constructor
  · calc -⌈R / M⌉ = ⌊-(R / M)⌋ := Int.floor_neg.symm
      _ ≤ ⌊t / M⌋ := Int.floor_mono (by rw [neg_div] at h1; exact h1)
  · exact (Int.floor_le_ceil _).trans (Int.ceil_mono h2)

theorem integral_lt_of_compact_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {M : ℕ} (hM : 0 < M) {f : (Fin g → ℂ) → ENNReal}
    (hper : ∀ p q, ∀ᵐ z, f (z + IsMvpolyPolyMatrixLtPred12 τ M p q) = f z)
    (hD : ∫⁻ z in IsMatrixAbsMatrixExistsPred2 τ M, f z < ⊤) {K : Set (Fin g → ℂ)} (hK : IsCompact K) :
    ∫⁻ z in K, f z < ⊤ := by
  let e := (LinearEquiv.ofBijective (matrixDef_132 τ)
    ⟨inj_prop_of_matrix_lem_16 hτ, surj_prop_of_matrix_lem hτ⟩).toContinuousLinearEquiv
  have hK' : IsCompact (e ⁻¹' K) := e.toHomeomorph.isCompact_preimage.2 hK
  obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
  let N : ℤ := ⌈R / M⌉
  let S : Finset ((Fin g → ℤ) × (Fin g → ℤ)) :=
    Finset.Icc (fun _ => -N) (fun _ => N) ×ˢ Finset.Icc (fun _ => -N) (fun _ => N)
  let T : S → Set (Fin g → ℂ) := fun polynomialRingsDef_1072 =>
    (fun z => z - IsMvpolyPolyMatrixLtPred12 τ M polynomialRingsDef_1072.1.1 polynomialRingsDef_1072.1.2) ⁻¹' IsMatrixAbsMatrixExistsPred2 τ M
  have hcover : K ⊆ ⋃ polynomialRingsDef_1072, T polynomialRingsDef_1072 := by
    intro z hz
    obtain ⟨⟨x, y⟩, rfl⟩ := surj_prop_of_matrix_lem hτ z
    have hxy : ‖(x, y)‖ ≤ R := hR _ (by exact hz)
    have hx : ∀ j, |x j| ≤ R := fun j =>
      ((norm_le_pi_norm x j).trans (norm_fst_le (x, y))).trans hxy
    have hy : ∀ j, |y j| ≤ R := fun j =>
      ((norm_le_pi_norm y j).trans (norm_snd_le (x, y))).trans hxy
    refine Set.mem_iUnion.2 ⟨⟨(fun j => ⌊x j / M⌋, fun j => ⌊y j / M⌋), ?_⟩,
      convex_measure_mem_of_matrix_lem_8 τ hM x y⟩
    simp only [S, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨fun j => (convex_measure_mem_of_abs_lem_6 hM (hx j)).1, fun j => (convex_measure_mem_of_abs_lem_6 hM (hx j)).2⟩,
      ⟨fun j => (convex_measure_mem_of_abs_lem_6 hM (hy j)).1, fun j => (convex_measure_mem_of_abs_lem_6 hM (hy j)).2⟩⟩
  have hT : ∀ polynomialRingsDef_1072, ∫⁻ z in T polynomialRingsDef_1072, f z = ∫⁻ z in IsMatrixAbsMatrixExistsPred2 τ M, f z := by
    intro polynomialRingsDef_1072
    set v := IsMvpolyPolyMatrixLtPred12 τ M polynomialRingsDef_1072.1.1 polynomialRingsDef_1072.1.2
    have h_eq_hyp_2418 := (MeasurableEquiv.subRight v).measurableEmbedding
    have hmp : MeasurePreserving (fun z => z - v) volume volume := measurePreserving_sub_right _ v
    calc ∫⁻ z in T polynomialRingsDef_1072, f z = ∫⁻ z in T polynomialRingsDef_1072, (fun w => f (w + v)) (z - v) := by
          simp only [sub_add_cancel]
      _ = ∫⁻ w in IsMatrixAbsMatrixExistsPred2 τ M, f (w + v) :=
          hmp.setLIntegral_comp_preimage_emb h_eq_hyp_2418 (fun w => f (w + v)) (IsMatrixAbsMatrixExistsPred2 τ M)
      _ = ∫⁻ w in IsMatrixAbsMatrixExistsPred2 τ M, f w := lintegral_congr_ae (ae_restrict_of_ae (hper _ _))
  calc ∫⁻ z in K, f z ≤ ∫⁻ z in ⋃ polynomialRingsDef_1072, T polynomialRingsDef_1072, f z := lintegral_mono_set hcover
    _ ≤ ∑' polynomialRingsDef_1072, ∫⁻ z in T polynomialRingsDef_1072, f z := lintegral_iUnion_le _ _
    _ < ⊤ := by
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.2 fun polynomialRingsDef_1072 _ => by rw [hT polynomialRingsDef_1072]; exact hD

end Arithmetic2.AbelianHeights.ConvexMeasureNs1518
