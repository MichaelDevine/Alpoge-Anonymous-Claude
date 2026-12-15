module
public import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly
public import Proofs.CoreArithmetic.WittSubspaceNs70CoreArithmeticLe

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

theorem coeff_eq_lem_564 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : ArtinGaloisNs1088 p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  rw [IsPolynomialRingsExistsPred102, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ideal_eq_lem_354 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_exists_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

variable {F : Type} [Field F] [NumberField F]

theorem MatrixLinearNs1232.abelian_heights_eq_lem_3072 {s m κ d t : ℕ} {h o : ℝ} {z : ArtinGaloisFramesNs (matrixLinearDef_1332 d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : MatrixLinearNs1232 d (matrixLinearDef_1332 d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : matrixLinearDef_1332 d t * o ≤ h) (j : ℕ) :
    artinGaloisDef_1432 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) m κ (fun x => logHeightFinrankDef_2 (z x)) j + h ≤
      absSumAbsDef d s (idealNormIdealDiscrDef_2 s d t) m κ j * artinGaloisDef (Algebra.norm ℤ (z (norm_lt_of_prime_lem (matrixLinearDef_1332 d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two)
    have coreArithmeticDef_1504 : (matrixLinearDef_1332 d t : ℝ) = 22 * w := by rw [hw, matrixLinearDef_1332]; push_cast; ring
    have el : (idealNormIdealDiscrDef_2 s d t : ℝ) = 40 * (s + 1) * w := by rw [hw, idealNormIdealDiscrDef_2]; push_cast; ring
    have h_step_hyp_21206 : (1 / (t + 2) / 2 ^ (d + 2) : ℝ) = 1 / w := by rw [hw, div_div]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have artin_galois_eq_lem_8148 : h = 22 * w * y := by rw [hy]; field_simp
    have h_le_hyp_8346 : o ≤ y := by
      rw [hy, le_div_iff₀ (by positivity), mul_comm, ← coreArithmeticDef_1504]
      exact hr
    have hy0 : 0 ≤ y := ho.trans h_le_hyp_8346
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have h1 := fd.matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisFramesNs.absDef_20 (by simp)
    have h2 := fd.matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [coreArithmeticDef_1504, ← hy] at h3 h4
    have core_arithmetic_eq_lem_18972 : h * (1 / w - 6 / (22 * w)) = 16 * y := by rw [hy]; field_simp; ring
    rw [coreArithmeticDef_1504, h_step_hyp_21206, core_arithmetic_eq_lem_18972] at h5
    have hT : (1 : ℝ) ≤ MatrixLinearNs1090 m := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold MatrixLinearNs1090; positivity))
    have := core_arithmetic_le_lem_5896 (S := logHeightFinrankDef_2 (z ArtinGaloisFramesNs.absDef_20) + logHeightFinrankDef_2 (z ArtinGaloisFramesNs.matrix_linear_eq_lem_4104)) (a := logHeightFinrankDef_2 (z ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) + logHeightFinrankDef_2 (z ArtinGaloisFramesNs.artinGaloisDef_44))
      (N := artinGaloisDef (Algebra.norm ℤ (z ArtinGaloisFramesNs.IsSuppAbsLePred))) hd' hT (Nat.cast_nonneg s) hw1 hy0 (by linarith) (by linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h5)
    simp only [artinGaloisDef_1432, absSumAbsDef, norm_lt_of_prime_lem]
    rw [Nat.cast_mul, Nat.cast_sub (core_arithmetic_le_lem_5114 s d t), coreArithmeticDef_1504, el]
    push_cast
    linarith
  | succ j =>
    have h1 := fd.matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisFramesNs.a (by simp)
    have h2 := fd.matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisFramesNs.b (by simp)
    have h3 := fd.matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisFramesNs.c (by simp)
    have h4 : (8 * d : ℝ) ≤ matrixLinearDef_1332 d t := by exact_mod_cast core_arithmetic_le_lem_3250 d t
    have := core_arithmetic_le_lem_6540 (κ := κ) (G := SchemesCurvesNs400 d κ (j + 1)) (S := ∑ i ∈ Finset.range j, (SchemesCurvesNs400 d κ (i + 1) : ℝ)) hd'
      (Nat.cast_nonneg κ) (by exact_mod_cast core_arithmetic_le_lem_6502 hd κ j) (by exact_mod_cast abs_sum_le_lem_26 hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3 fd.small fd.core_arithmetic_le_lem_4224
    simp only [artinGaloisDef_1432, absSumAbsDef, norm_lt_of_prime_lem]
    rw [Finset.sum_range_succ]
    exact this

theorem core_arithmetic_exists_of_log_surj_lem : ArtinGaloisNs760 := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ h_diff_hyp_104 x h0 h1
  by_contra hcon
  have hL := discr_abs_le_lem_18 F
  have hN := log_le_lem_490 x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := core_arithmetic_le_lem_4364 d t
  have hr' : (2 : ℝ) ≤ matrixLinearDef_1332 d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * AbcStatement.logarithmicRadical x +
      (matrixLinearDef_1332 d t * (cF d (matrixLinearDef_1332 d t) * discrLogAbsDef_6 F) + J₀ * discrLogAbsDef_6 F + Q * discrLogAbsDef_6 F + discrLogAbsDef_6 F) < AbcStatement.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [coreArithmeticDef_1432, discrLogAbsDef_6]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (matrixLinearDef_1332 d t) * discrLogAbsDef_6 F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have h_le_hyp_1724 : 0 ≤ o := by rw [ho]; positivity
  have h_le_hyp_7098 : (J₀ : ℝ) ≤ J₀ * discrLogAbsDef_6 F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have h_eq_hyp_9128 : (Q : ℝ) ≤ Q * discrLogAbsDef_6 F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ matrixLinearDef_1332 d t * o := mul_le_mul_of_nonneg_right hr' h_le_hyp_1724
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * AbcStatement.logarithmicRadical x := by positivity
  have hδ : AbcStatement.logarithmicRadical x ≤ (1 - 1 / (t + 2)) * AbcStatement.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (matrixLinearDef_1332 d t) h_diff_hyp_104 hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have h_step_hyp_26740 : 1 ≤ h := by linarith
  have h_step_hyp_60666 : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have h_step_hyp_17242 : 0 < J := by linarith
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := core_arithmetic_le_lem_5746 s (idealNormIdealDiscrDef_2 s d t) m κ hd hr
  have matrix_linear_eq_lem_1882 : (50 * d : ℝ) ≤ polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) m κ := by exact_mod_cast linear_recurrence_eq_lem_500
  have h_lt_hyp_930 : ∀ y, 0 ≤ logHeightFinrankDef_2 (z y) / J := fun y => div_nonneg (log_height_ne_zero_lem_4 _) h_step_hyp_17242.le
  have norm_le_lem_1184 : ∀ y, artinGaloisDef (Algebra.norm ℤ (z y)) ≤ d * logHeightFinrankDef_2 (z y) := fun y => h_diff_hyp_104 ▸ finrank_le_lem_26 (z y)
  have core_arithmetic_le_lem_4224 : artinGaloisDef (Algebra.norm ℤ (z ArtinGaloisFramesNs.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show logHeightFinrankDef_2 (z ArtinGaloisFramesNs.c) ≤ 2 * h by linarith [fd.matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisFramesNs.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [norm_le_lem_1184 ArtinGaloisFramesNs.c]
  have nm : artinGaloisDef (Algebra.norm ℤ (z ArtinGaloisFramesNs.m)) ≤ d * h :=
    (norm_le_lem_1184 ArtinGaloisFramesNs.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, h_not_hyp_164, hkp, hσ, h_step_hyp_14332⟩ := hO F h_diff_hyp_104 J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (matrixLinearDef_1332 d t) i)) (norm_lt_of_prime_lem _) (absSumAbsDef d s (idealNormIdealDiscrDef_2 s d t) m κ)
    (fun y => logHeightFinrankDef_2 (z y) / J) (artinGaloisDef_1432 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) m κ fun y => logHeightFinrankDef_2 (z y) / J)
    (Algebra.norm ℤ (z ArtinGaloisFramesNs.c) * Algebra.norm ℤ (z ArtinGaloisFramesNs.m)) (by linarith) (by change Q * discrLogAbsDef_6 F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ h_step_hyp_17242.ne').ge, by
      rw [div_le_iff₀ h_step_hyp_17242]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((polynomial_rings_le_lem_762 hr i).1.trans linear_recurrence_eq_lem_486), fun a => by
      have := mul_le_mul_of_nonneg_left (polynomial_rings_le_of_abs_lem_10 (F := F) ((polynomial_rings_le_lem_762 hr i).2 a)) h_ne_zero_hyp_604
      rw [coeff_map, eq_intCast]
      change Q * logHeightFinrankDef_2 _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨linear_recurrence_eq_lem_320 j hj, by
      cases j with
      | zero => have := fd.hi; simp only [norm_lt_of_prime_lem]; linarith
      | succ j => simp only [norm_lt_of_prime_lem]; linarith, core_arithmetic_le_lem_5100 hd _ _ _ _ _ h_lt_hyp_930 j, by
      have h2 := fd.abelian_heights_eq_lem_3072 (s := s) (m := m) (κ := κ) hd h_le_hyp_1724 (by linarith) j
      have h3 : 1 / (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) h_step_hyp_17242]
        nlinarith
      rw [core_arithmetic_eq_lem_23592 _ _ _ _ _ _ _ h_step_hyp_17242, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 h_step_hyp_17242.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((log_abs_le_lem_66 _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (idealNormIdealDiscrDef_2 s d t) m κ d (matrixLinearDef_1332 d t) _ hc hd hr (core_arithmetic_le_lem_5114 s d t) le_rfl p hkp _ h_lt_hyp_930
  have matrix_det_prod_eq_lem_68 : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (ArtinGaloisFramesNs (matrixLinearDef_1332 d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => threeSiteGhzOrWittVar p (fun _ : ArtinGaloisFramesNs (matrixLinearDef_1332 d t) × Fin d => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => threeSiteGhzOrWittVar p (fun _ : ArtinGaloisFramesNs (matrixLinearDef_1332 d t) × Fin d => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [matrix_det_prod_eq_lem_68] at h_step_hyp_14332
  have hz := h_step_hyp_14332 _ hmem
  have IsSubmoduleAbsExistsPred82 := coeff_exists_lem_2 (hσ (z ArtinGaloisFramesNs.c)) fun hdvd => h_not_hyp_164 (hdvd.mul_right _)
  have matrix_linear_le_lem_562 := coeff_exists_lem_2 (hσ (z ArtinGaloisFramesNs.m)) fun hdvd => h_not_hyp_164 (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, coeff_eq_lem_564] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (IsSubmoduleAbsExistsPred82 i)))
    (pow_ne_zero _ (pow_ne_zero _ (matrix_linear_le_lem_562 i)))) hz

end Arithmetic2.WittSubspaceNs70
