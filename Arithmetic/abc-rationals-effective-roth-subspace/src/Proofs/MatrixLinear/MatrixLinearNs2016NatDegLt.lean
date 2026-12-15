import Proofs.WittSubspace.MatrixLinearNs2016WittSubspace212

section

noncomputable section

namespace ExplicitBounds.MatrixLinearNs2016

open NumberField Polynomial

section h_step_hyp_3512

variable {f : ℤ[X]} {d : ℕ}

private theorem nat_deg_lt_lem_36 (hf : f.Monic) (hd : f.natDegree = d)
    (core_arithmetic_eq_lem_3242 : 1 ≤ d) (p : ℤ[X]) : (p %ₘ f).natDegree < d :=
  hd ▸ natDegree_modByMonic_lt p hf (by rintro rfl; simp at hd; omega)

private theorem coeff_eq_of_nat_deg_lem_34 (hf : f.Monic) (hd : f.natDegree = d)
    {r : ℤ[X]} (hr : r.natDegree < d) : (X * r) %ₘ f = X * r - C (r.coeff (d - 1)) * f := by
  rw [modByMonic_eq_of_dvd_sub hf (p₂ := X * r - C (r.coeff (d - 1)) * f) ⟨C (r.coeff (d - 1)),
    by ring⟩, modByMonic_eq_self_iff hf, degree_eq_natDegree hf.ne_zero, hd,
    degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [coeff_sub, coeff_C_mul, coeff_X_mul]
  rcases Nat.lt_or_ge k d with h | h
  · rw [show k = d - 1 by omega, show d - 1 + 1 = f.natDegree by omega, hf.coeff_natDegree,
      mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 1), mul_zero, sub_zero]

private theorem coeff_abs_le_of_nat_deg_lem_2 (hf : f.Monic) (hd : f.natDegree = d) (core_arithmetic_eq_lem_3242 : 1 ≤ d)
    {E : ℝ} (h_step_hyp_4904 : 0 ≤ E) (hE : ∀ i, |(f.coeff i : ℝ)| ≤ E) (n b : ℕ) :
    |(((X ^ n : ℤ[X]) %ₘ f).coeff b : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
  have h_eq_hyp_684 : (1 : ℝ) ≤ 1 + E := by linarith
  have h_step_hyp_47216 (n : ℕ) (hn : n < d) (b : ℕ) :
      |(((X ^ n : ℤ[X]) %ₘ f).coeff b : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
    rw [(modByMonic_eq_self_iff hf).2
      (by rw [degree_X_pow, degree_eq_natDegree hf.ne_zero, hd]; exact_mod_cast hn), coeff_X_pow]
    split_ifs <;> simp [one_le_pow₀ h_eq_hyp_684, pow_nonneg (zero_le_one.trans h_eq_hyp_684)]
  induction n generalizing b with
  | zero => exact h_step_hyp_47216 0 (by omega) b
  | succ n ih =>
    by_cases hn : n + 1 < d
    · exact h_step_hyp_47216 _ hn b
    have core_arithmetic_exists_lem_630 : (X ^ (n + 1) : ℤ[X]) %ₘ f = (X * ((X ^ n : ℤ[X]) %ₘ f)) %ₘ f := by
      refine modByMonic_eq_of_dvd_sub hf ⟨X * ((X ^ n : ℤ[X]) /ₘ f), ?_⟩
      linear_combination (-X) * modByMonic_add_div (X ^ n : ℤ[X]) f
    have hX : |((X * ((X ^ n : ℤ[X]) %ₘ f)).coeff b : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
      rcases b with _ | b
      · simp [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + E)]
      · rw [coeff_X_mul]; exact ih b
    rw [core_arithmetic_exists_lem_630,
      coeff_eq_of_nat_deg_lem_34 hf hd (nat_deg_lt_lem_36 hf hd core_arithmetic_eq_lem_3242 _),
      coeff_sub, coeff_C_mul, show n + 1 + 1 - d = n + 1 - d + 1 by omega, pow_succ, mul_one_add]
    push_cast
    refine (abs_sub _ _).trans (add_le_add hX ?_)
    rw [abs_mul]
    exact mul_le_mul (ih _) (hE _) (abs_nonneg _) (by positivity)

private theorem coeff_prop_of_nat_deg_sum_lem_14 {A : Type} [CommRing A] {θ : A} (hf : f.Monic)
    (hd : f.natDegree = d) (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hθ : aeval θ f = 0) (n : ℕ) :
    θ ^ n = ∑ i : Fin d, ((X ^ n : ℤ[X]) %ₘ f).coeff i • θ ^ (i : ℕ) := by
  have h := congrArg (aeval θ) (modByMonic_add_div (X ^ n : ℤ[X]) f)
  rw [map_add, map_mul, hθ, zero_mul, add_zero, map_pow, aeval_X] at h
  rw [← h, aeval_eq_sum_range' (nat_deg_lt_lem_36 hf hd core_arithmetic_eq_lem_3242 _), Finset.sum_range]

end h_step_hyp_3512

private def matrixCoeffDef_12 (f : ℤ[X]) (d : ℕ) (i j a : Fin d) : ℤ :=
  ((X ^ ((a : ℕ) + j) : ℤ[X]) %ₘ f).coeff i

private def mvpolyPolyMatrixDef_140 (f : ℤ[X]) (d : ℕ) (m : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ∑ a, m a * matrixCoeffDef_12 f d i j a

private def mvpolyPolyDetDef_4 (f : ℤ[X]) (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset fun _ : Fin d => Finset.univ,
    MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) * ∏ i, matrixCoeffDef_12 f d (σ i) i (φ i)) *
      ∏ i, MvPolynomial.X (φ i)

private theorem mvpoly_poly_det_eq_lem_8 (f : ℤ[X]) (d : ℕ) (m : Fin d → ℤ) :
    MvPolynomial.eval m (mvpolyPolyDetDef_4 f d) = (mvpolyPolyMatrixDef_140 f d m).det := by
  simp only [Matrix.det_apply, mvpolyPolyDetDef_4, mvpolyPolyMatrixDef_140, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, Matrix.of_apply, Finset.prod_univ_sum,
    Units.smul_def, smul_eq_mul, Finset.mul_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun φ _ => ?_
  ring

private theorem tot_deg_le_lem_48 (f : ℤ[X]) (d : ℕ) :
    (mvpolyPolyDetDef_4 f d).totalDegree ≤ d := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun φ _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]

private theorem coeff_abs_le_lem_60 (f : ℤ[X]) (d : ℕ) {T : ℝ} (val_fld_2864 : 0 ≤ T)
    (hT : ∀ i j a, |(matrixCoeffDef_12 f d i j a : ℝ)| ≤ T) (e : Fin d →₀ ℕ) :
    |((mvpolyPolyDetDef_4 f d).coeff e : ℝ)| ≤ (d.factorial * d ^ d : ℕ) * T ^ d := by
  have h_abs_hyp_36 (σ : Equiv.Perm (Fin d)) (φ : Fin d → Fin d) :
      |((MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) * ∏ i, matrixCoeffDef_12 f d (σ i) i (φ i)) *
        ∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℝ)| ≤ T ^ d := by
    have hX : (∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ) =
        MvPolynomial.monomial (∑ i, Finsupp.single (φ i) 1) 1 := by
      rw [MvPolynomial.monomial_sum_one]; rfl
    rw [hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    split_ifs
    · have h_step_hyp_63322 : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      push_cast
      rw [abs_mul, h_step_hyp_63322, one_mul, Finset.abs_prod]
      calc ∏ i, |(matrixCoeffDef_12 f d (σ i) i (φ i) : ℝ)| ≤ ∏ _i : Fin d, T := by
            gcongr; exact hT _ _ _
        _ = T ^ d := by simp
    · simp [pow_nonneg val_fld_2864]
  simp only [mvpolyPolyDetDef_4, MvPolynomial.coeff_sum, Int.cast_sum]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset fun _ : Fin d => Finset.univ,
        T ^ d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun φ _ => h_abs_hyp_36 σ φ)
    _ = _ := by simp [Fintype.card_perm, mul_assoc]

private theorem sum_mem_lem_1912 {A : Type} [CommRing A] {θ : A} {f : ℤ[X]} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hθ : aeval θ f = 0) (m : Fin d → ℤ) (j : Fin d) :
    (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ) =
      ∑ i : Fin d, mvpolyPolyMatrixDef_140 f d m i j • θ ^ (i : ℕ) := by
  calc (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ)
      = ∑ a : Fin d, ∑ i : Fin d, (m a * matrixCoeffDef_12 f d i j a) • θ ^ (i : ℕ) := by
        refine Finset.sum_mul .. |>.trans (Finset.sum_congr rfl fun a _ => ?_)
        rw [smul_mul_assoc, ← pow_add, coeff_prop_of_nat_deg_sum_lem_14 hf hd core_arithmetic_eq_lem_3242 hθ, Finset.smul_sum]
        simp_rw [smul_smul, matrixCoeffDef_12]
    _ = ∑ i : Fin d, mvpolyPolyMatrixDef_140 f d m i j • θ ^ (i : ℕ) := by
        rw [Finset.sum_comm]
        simp only [mvpolyPolyMatrixDef_140, Matrix.of_apply, Finset.sum_smul]

private theorem det_sum_eq_of_finrank_lin_indep_lem {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = d) (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hθ : aeval θ f = 0)
    (hrank : Module.finrank ℚ F = d) (hind : LinearIndependent ℤ fun a : Fin d => θ ^ (a : ℕ))
    (m : Fin d → ℤ) :
    Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) = (mvpolyPolyMatrixDef_140 f d m).det := by
  have h_eq_hyp_6332 : LinearIndependent ℚ fun a : Fin d => (θ : F) ^ (a : ℕ) := by
    refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 ?_
    convert hind.map' (algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective (𝓞 F) F)) using 1
    ext a
    simp
  have : Nonempty (Fin d) := ⟨⟨0, core_arithmetic_eq_lem_3242⟩⟩
  let B : Module.Basis (Fin d) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank h_eq_hyp_6332 (by simp [hrank])
  have hB (a : Fin d) : B a = (θ : F) ^ (a : ℕ) := by simp [B]
  have hM : Algebra.leftMulMatrix B (algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ))) =
      (mvpolyPolyMatrixDef_140 f d m).map (Int.cast : ℤ → ℚ) := by
    ext i j
    have hx : algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)) * B j =
        ∑ i : Fin d, ((mvpolyPolyMatrixDef_140 f d m i j : ℤ) : ℚ) • B i := by
      simp_rw [hB, ← map_pow, ← map_mul, sum_mem_lem_1912 hf hd core_arithmetic_eq_lem_3242 hθ m j, map_sum, map_zsmul,
        Int.cast_smul_eq_zsmul]
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx, B.repr_sum_self]
    simp
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Algebra.norm_eq_matrix_det B, hM]
  simpa using (RingHom.map_det (Int.castRingHom ℚ) (mvpolyPolyMatrixDef_140 f d m)).symm

private theorem coeff_le_of_nat_deg_lem {F : Type} [Field F] [NumberField F] {d : ℕ}
    {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = d) (core_arithmetic_eq_lem_3242 : 1 ≤ d)
    (hcoeff : ∀ i, Arithmetic2.artinGaloisDef (f.coeff i) ≤ wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) (e : Fin
        d →₀ ℕ) :
    Arithmetic2.artinGaloisDef ((mvpolyPolyDetDef_4 f d).coeff e) ≤ wittSubspaceDef_982 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  have h_le_hyp_15032 : 1 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    unfold Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
    linarith [Real.log_nonneg this]
  set c : ℝ := wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F
  have hc0 : 0 ≤ c := by positivity
  have hE (i : ℕ) : |(f.coeff i : ℝ)| ≤ Real.exp c :=
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hcoeff i))
  have hentry (i j a : Fin d) : |(matrixCoeffDef_12 f d i j a : ℝ)| ≤ Real.exp (1 + c) ^ d := by
    refine (coeff_abs_le_of_nat_deg_lem_2 hf hd core_arithmetic_eq_lem_3242 (Real.exp_pos c).le hE _ _).trans ?_
    have h2 : 1 + Real.exp c ≤ Real.exp (1 + c) := by
      rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ), Real.one_le_exp hc0]
    calc (1 + Real.exp c) ^ ((a : ℕ) + j + 1 - d) ≤ (1 + Real.exp c) ^ d :=
          pow_le_pow_right₀ (by linarith [Real.exp_pos c]) (by omega)
      _ ≤ Real.exp (1 + c) ^ d := by gcongr
  have hK : ((d.factorial * d ^ d : ℕ) : ℝ) ≤ Real.exp (2 * d ^ 2) := by
    calc ((d.factorial * d ^ d : ℕ) : ℝ) ≤ ((d ^ d * d ^ d : ℕ) : ℝ) := by
          gcongr; exact Nat.factorial_le_pow d
      _ ≤ Real.exp d ^ d * Real.exp d ^ d := by
          push_cast; gcongr <;> linarith [Real.add_one_le_exp (d : ℝ)]
      _ = Real.exp (2 * d ^ 2) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have hbound := (coeff_abs_le_lem_60 f d (by positivity) hentry e).trans
    (mul_le_mul_of_nonneg_right hK (by positivity))
  rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add] at hbound
  refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity))
    (hbound.trans (Real.exp_le_exp.2 ?_)))
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : (3 * d ^ 2 + 16 * d ^ 2 * (d + 1) ^ 3 : ℝ) ≤ 16 * (d + 2) ^ 5 := by
    nlinarith [pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 4,
      pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 3, sq_nonneg (d : ℝ)]
  simp only [c, wittSubspaceDef_212, wittSubspaceDef_982]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right matrix_linear_eq_of_mvpoly_poly_lem_444 (zero_le_one.trans h_le_hyp_15032), sq_nonneg (d : ℝ)]

theorem mvpoly_poly_sum_eq_lem_68 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} (hT : PolyStruct4 F d θ f Δ co) :
    ∃ Nf : MvPolynomial (Fin d) ℤ, Nf.totalDegree ≤ d ∧
      (∀ a, Arithmetic2.artinGaloisDef (Nf.coeff a) ≤ wittSubspaceDef_982 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) ∧
      ∀ m : Fin d → ℤ,
        MvPolynomial.eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) := by
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hT.finrank_eq ▸ Module.finrank_pos
  refine ⟨mvpolyPolyDetDef_4 f d, tot_deg_le_lem_48 f d,
    coeff_le_of_nat_deg_lem hT.monic hT.natDegree_eq core_arithmetic_eq_lem_3242 hT.prop_fld_1480,
    fun m => ?_⟩
  rw [mvpoly_poly_det_eq_lem_8, det_sum_eq_of_finrank_lin_indep_lem hT.monic hT.natDegree_eq core_arithmetic_eq_lem_3242 hT.aeval_eq_zero
    hT.finrank_eq hT.linearIndependent]

end ExplicitBounds.MatrixLinearNs2016
