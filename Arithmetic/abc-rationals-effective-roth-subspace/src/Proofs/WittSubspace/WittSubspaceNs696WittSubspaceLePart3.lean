import Proofs.WittSubspace.WittSubspaceNs696TypesIdealDvdFin
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Arithmetic2

theorem witt_subspace_le_lem_580 (h_step_hyp_43102 : IsFinPlaceFinrankSumExistsPred) (hTS : IsSumLePred92) : IsFinPlaceFinrankLinIndepExistsPred kappa26 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T IsArtinGaloisExistsPred252 y _hy a J h_step_hyp_28046 matrix_linear_eq_lem_2406 h_step_hyp_42902 h_step_hyp_30152 zmodDef_48 h_step_hyp_35598 matrix_eq_zero_lem_168
  have hN1 : 1 ≤ N := by omega
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_le_hyp_11796 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have norm_le_lem_480 : 2 ≤ kappa4 N t := witt_subspace_le_lem_864 hN1
  obtain ⟨v₀⟩ := fin_place_finrank_ne_zero_lem (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (IsArtinGaloisExistsPred252 v₀).elim0)
  have h_eq_zero_hyp_4 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (h_eq_zero_hyp_4 v).le
  have h_step_hyp_43338 : ∀ g, (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v = g), (Ideal.absNorm
          v.maximalIdeal.asIdeal : ℝ) ^ IsWittSubspaceLePred32 (kappa4 N t) (a v) := by
    intro g
    simp only [idealFinPlaceDef_2, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have h_step_hyp_40252 : ∀ g, (0 : ℝ) < Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g) := by
    intro g
    rw [h_step_hyp_43338]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [h_eq_zero_hyp_4 v]) _
  have h_step_hyp_19248 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g) := by exact_mod_cast h_step_hyp_40252 g
    exact_mod_cast h
  have h_ne_zero_hyp_1200 : ∀ g, idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g ≠ ⊥ := by
    intro g h
    have h1 := h_step_hyp_40252 g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have h_log_le_hyp_1198 : ∀ g, Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g)) = ∑ v ∈ T.filter (fun
      v => finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v = g),
      (IsWittSubspaceLePred32 (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [h_step_hyp_43338, Real.log_prod (fun v _ => (pow_pos (by linarith [h_eq_zero_hyp_4 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have h_mem_hyp_2636 : ∀ v ∈ T, (IsWittSubspaceLePred32 (kappa4 N t) (a v) : ℝ) ≤ ((∑ i, a v i : ℕ) : ℝ) := fun v core_arithmetic_eq_lem_15176 => by
    have h2 := matrix_linear_eq_lem_2406 v core_arithmetic_eq_lem_15176
    exact_mod_cast (core_arithmetic_eq_lem_890 N (kappa4 N t) (a v) norm_le_lem_480).2.2.2 (by omega)
  have h_sum_hyp_20 : ∑ g, Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g)) ≤ 6 * (d :
      ℝ) * N * J := by
    calc ∑ g, Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g)) = ∑ v ∈ T,
          (IsWittSubspaceLePred32 (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
          simp_rw [h_log_le_hyp_1198]
          exact Finset.sum_fiberwise T (finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a) _
      _ ≤ idealNormIdealLogDef T a := Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => mul_le_mul_of_nonneg_right (h_mem_hyp_2636 v core_arithmetic_eq_lem_15176) (hlg
          v)
      _ ≤ _ := h_step_hyp_30152
  have h_log_hyp_360 : ∀ g, Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g)) ≤ 6 * (d :
      ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (h_step_hyp_19248 g')) (Finset.mem_univ g)).trans h_sum_hyp_20
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have h_le_hyp_852 : 1 ≤ matrixMatrixDef_218 B := le_max_left _ _
  have h_le_hyp_3720 : 0 ≤ Real.log (matrixMatrixDef_218 B) := Real.log_nonneg h_le_hyp_852
  have hH : finPlaceDiscrLogDef_2 B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixMatrixDef_218 B) := rfl
  have h_le_hyp_1782 : 1 ≤ finPlaceDiscrLogDef_2 B := by rw [hH]; linarith
  have hS0 : 0 ≤ discrLogAbsDef_10 F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_eq_hyp_1224 : discrLogAbsDef_10 F d ≤ kappa3 d * finPlaceDiscrLogDef_2 B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) matrix_eq_zero_lem_168
  have h_le_hyp_2026 : ∀ X Y : ℕ, X ≤ 2 + kappa20 N q t * d + (d + 2) * kappa15 N q t * kappa20 N q t +
      kappa15 N q t * kappa20 N q t * d + kappa20 N q t + kappa5 N t * kappa20 N q t * d + kappa5 N t * d →
      Y ≤ N + 1 → kappa3 d * X + Y ≤ kappa26 N q d t u := by
    intro X Y hX hY
    unfold kappa26
    have := Nat.mul_le_mul_left (kappa3 d) hX
    omega
  have h_step_hyp_30148 : ∀ X Y : ℕ, kappa3 d * X + Y ≤ kappa26 N q d t u →
      (X : ℝ) * discrLogAbsDef_10 F d + Y * finPlaceDiscrLogDef_2 B ≤ (kappa26 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B := by
    intro X Y h
    have h1 : ((kappa3 d * X + Y : ℕ) : ℝ) * finPlaceDiscrLogDef_2 B ≤ (kappa26 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * discrLogAbsDef_10 F d ≤ X * (kappa3 d * finPlaceDiscrLogDef_2 B) := mul_le_mul_of_nonneg_left h_eq_hyp_1224
        (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have h_disjoint_hyp_10 : discrLogAbsDef_10 F d ≤ J := by
    have h := h_step_hyp_30148 1 0 (h_le_hyp_2026 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (discrLogAbsDef_10 F d) * (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g) : ℝ) ^ ((1
          : ℝ) / d) :=
    fun g => witt_subspace_le_lem_694 d F hd (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g) (h_ne_zero_hyp_1200 g)
  choose sumDef_606 h_eq_hyp_4496 h_ne_zero_hyp_446 h_step_hyp_55894 using hsg
  have h_exists_hyp_404 : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {sumDef_606 g} = idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g * m := fun
      g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g)).mpr
        (h_eq_hyp_4496 g))
  choose m hm using h_exists_hyp_404
  have mvpoly_poly_tot_deg_exists_lem_32 : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact h_ne_zero_hyp_446 g h1
  have h_eq_hyp_1912 : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => mvpoly_poly_tot_deg_exists_lem_32 g (Ideal.absNorm_eq_zero_iff.mp h)
  have h_step_hyp_57732 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast h_eq_hyp_1912 g
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have h_lt_hyp_924 : 0 < M := by
    rw [h_step_hyp_22732]
    exact Finset.prod_pos fun g _ => by exact_mod_cast h_eq_hyp_1912 g
  have h_ideal_dvd_hyp_4 : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr (by
        simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (h_ideal_dvd_hyp_4 g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [h_step_hyp_22732]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| = (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g)
      : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (sumDef_606 g)).natAbs : ℝ) = |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have h_step_hyp_22282 : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ discrLogAbsDef_10 F d + Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a
      g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (discrLogAbsDef_10 F d) * (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g) : ℝ) ^ ((1
        : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0) (Real.one_le_rpow (h_step_hyp_19248 g) (by
          positivity))
    refine (log_le_of_norm_lem (sumDef_606 g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact h_step_hyp_55894 g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (h_step_hyp_40252 g) _).ne', Real.log_exp,
        Real.log_rpow (h_step_hyp_40252 g)]
      ring
  have h_step_hyp_9438 : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ discrLogAbsDef_10 F d + 6 * N * J := by
    intro g
    have h1 := h_step_hyp_22282 g
    have h2 : Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_log_hyp_360 g]
    linarith
  have h_sum_hyp_132 : ∑ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ kappa20 N q t * discrLogAbsDef_10 F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_sum_hyp_20]
    calc ∑ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ ∑ g, (discrLogAbsDef_10 F d + Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a
           g)) / d) :=
          Finset.sum_le_sum fun g _ => h_step_hyp_22282 g
      _ = kappa20 N q t * discrLogAbsDef_10 F d + (∑ g, Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a
          g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_le_lem_492,
              Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have h_log_le_hyp_546 : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * discrLogAbsDef_10 F d := by
    intro g
    have h1 := (witt_subspace_le_lem_650 d F hd (sumDef_606 g)).1
    have hpos : 0 < |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (h_step_hyp_40252 g) (by linarith [h_step_hyp_57732 g])
    have h2 : Real.log |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| ≤ Arithmetic2.artinGaloisDef (Algebra.norm ℤ (sumDef_606 g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (h_step_hyp_40252 g).ne' (by linarith [h_step_hyp_57732 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (h_step_hyp_22282 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (discrLogAbsDef_10 F d + Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g)) / d) =
        d * discrLogAbsDef_10 F d + Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g)) := by
      field_simp
    linarith
  have h_le_hyp_3986 : Real.log (M : ℝ) ≤ kappa20 N q t * d * discrLogAbsDef_10 F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [h_step_hyp_22732, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (h_eq_hyp_1912 g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : MatrixLinearStruct60 N q (kappa5 N t), (d : ℝ) * discrLogAbsDef_10 F d :=
          Finset.sum_le_sum fun g _ => h_log_le_hyp_546 g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_le_lem_492, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have h_step_hyp_53524 : Arithmetic2.artinGaloisDef M = Real.log M := by
    unfold Arithmetic2.artinGaloisDef
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : MatrixLinearStruct60 N q (kappa5 N t)) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j = sumDef_606 g ^ (g.2 i : ℕ) * z := by
    intro g i b
    have h_step_hyp_53834 : idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g ^ (g.2 i : ℕ) ∣ Ideal.span {∑ j, B g.1 i j * y b
        j} := by
      unfold idealFinPlaceDef_2
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ h_eq_hyp_9068
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          h_eq_hyp_9068 ((FinitePlace.maximalIdeal_inj v v').mp (IsDedekindDomain.HeightOneSpectrum.ext
                  h))).pow
      · intro v core_arithmetic_eq_lem_15176
        obtain ⟨h_step_hyp_43026, h_step_hyp_11082⟩ := Finset.mem_filter.mp core_arithmetic_eq_lem_15176
        apply ideal_dvd_of_fin_place_ideal_norm_lem
        have hf : IsArtinGaloisExistsPred252 v = g.1 := by rw [← h_step_hyp_11082]; rfl
        have he : (g.2 i : ℕ) = wittSubspaceDef_778 (kappa4 N t) (a v) i := by rw [← h_step_hyp_11082]; rfl
        have h1 := zmodDef_48 v h_step_hyp_43026 i b
        rw [hf] at h1
        have h_step_hyp_41258 : finPlaceMatrixSumDef B g.1 i (fun j => ((y b j : 𝓞 F) : F)) = ((∑ j, B g.1 i j * y b j : 𝓞
            F) : F) := by
          simp only [finPlaceMatrixSumDef, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [h_step_hyp_41258] at h1
        have polynomial_rings_eq_lem_5740 : IsWittSubspaceLePred32 (kappa4 N t) (a v) * (g.2 i : ℕ) ≤ a v i := by
          rw [he]
          exact Nat.mul_div_le (a v i) _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [h_eq_zero_hyp_4 v]) _) (pow_le_pow_right₀ (h_eq_zero_hyp_4 v).le
            polynomial_rings_eq_lem_5740))
    have h_step_hyp_40926 : m g ^ (g.2 i : ℕ) ∣ Ideal.span {(M : 𝓞 F) ^ kappa5 N t} := by
      rw [← Ideal.span_singleton_pow]
      exact (pow_dvd_pow _ (Fin.is_le (g.2 i))).trans (pow_dvd_pow_of_dvd (hmM g) _)
    have log_height_le_lem_26 : Ideal.span {sumDef_606 g ^ (g.2 i : ℕ)} ∣
        Ideal.span {(M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm g, mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g ^ _)]
      exact mul_dvd_mul h_step_hyp_40926 h_step_hyp_53834
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp log_height_le_lem_26
  choose polynomialRingsDef_766 h_step_hyp_19990 using hrel
  have hW : ∀ v : FinitePlace F, ∃ g, v (((M ^ kappa15 N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ g' ∈ Finset.univ.erase g, sumDef_606 g' ^ sumDef_402 N q t g' : 𝓞 F) : F) := by
    intro v
    refine ⟨finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v, ?_⟩
    have hnot : ¬ (∏ g' ∈ Finset.univ.erase (finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v), idealFinPlaceDef_2 N q t hN1 T
        IsArtinGaloisExistsPred252 a g' ^ sumDef_402 N q t g') ≤
        v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g', hg', hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have core_arithmetic_eq_lem_15176 := witt_subspace_mem_of_fin_place_ideal_lem v (T.filter (fun v' => finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v' =
          g')) (fun v' => IsWittSubspaceLePred32 (kappa4 N t) (a v'))
        (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp hg').1 (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2.symm
    obtain ⟨z, h_mem_hyp_1992, h_step_hyp_8818⟩ := SetLike.not_le_iff_exists.mp hnot
    apply witt_subspace_le_of_fin_place_ideal_lem v z _ _ h_step_hyp_8818
    have e1 : ∀ g', Ideal.span {sumDef_606 g' ^ sumDef_402 N q t g'} =
        idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g' ^ sumDef_402 N q t g' * m g' ^ sumDef_402 N q t g' := by
      intro g'
      rw [← Ideal.span_singleton_pow, hm g', mul_pow]
    have log_height_le_lem_26 : Ideal.span {∏ g' ∈ Finset.univ.erase (finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v), sumDef_606 g' ^
        sumDef_402 N q t g'} ∣
        (∏ g' ∈ Finset.univ.erase (finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v), idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a g' ^
            sumDef_402 N q t g') *
          Ideal.span {((M ^ kappa15 N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g' ∈ Finset.univ.erase (finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v), m g' ^ sumDef_402 N q t g'
          ∣ ∏ g' ∈ Finset.univ.erase (finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v), Ideal.span {((Ideal.absNorm
              (m g') : ℤ) : 𝓞 F)} ^ kappa15 N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g' _ =>
              (pow_dvd_pow_of_dvd (h_ideal_dvd_hyp_4 g') _).trans (pow_dvd_pow _ (sum_le_lem_280 N q t g'))
        _ ∣ ∏ g', Ideal.span {((Ideal.absNorm (m g') : ℤ) : 𝓞 F)} ^ kappa15 N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
        _ = Ideal.span {((M ^ kappa15 N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, h_step_hyp_22732]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp log_height_le_lem_26 (Ideal.mul_mem_mul h_mem_hyp_1992 (Ideal.mem_span_singleton_self _))
  obtain ⟨A, h_sum_hyp_230, h_eq_hyp_5770⟩ := h_step_hyp_43102 d F hd (MatrixLinearStruct60 N q (kappa5 N t)) (fun g => sumDef_606 g ^ sumDef_402 N q t g)
    (M ^ kappa15 N q t) (fun g => pow_ne_zero _ (h_ne_zero_hyp_446 g)) (pow_ne_zero _ h_lt_hyp_924.ne') hW

  have h_le_hyp_10434 : ∀ g, 0 ≤ WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) := fun g => log_norm_le_lem_6 (sumDef_606 g)
  have hwb := witt_subspace_le_lem_1122 N q d t hN hq core_arithmetic_eq_lem_3242
  have h_le_hyp_4220 : Arithmetic2.artinGaloisDef M ≤ (kappa26 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B := by
    have h := h_step_hyp_30148 (kappa20 N q t * d) 0 (h_le_hyp_2026 _ 0 (by omega) (by omega))
    push_cast at h
    rw [h_step_hyp_53524]
    linarith
  have h_step_hyp_37934 : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := h_step_hyp_9438 g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left (mul_nonneg (by positivity)
        h_lt_hyp_1466) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) h_lt_hyp_1466
    linarith
  have h_step_hyp_8754 : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (A g) ≤ kappa21 N q d t * J := by
    intro g
    have h1 := h_eq_hyp_5770 g
    have hV : ∑ g', WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g' ^ sumDef_402 N q t g') ≤ kappa15 N q t * (kappa20 N q t * discrLogAbsDef_10 F d + 6
        * N * J) := by
      calc ∑ g', WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g' ^ sumDef_402 N q t g') ≤ ∑ g', (kappa15 N q t : ℝ) * WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g') :=
            Finset.sum_le_sum fun g' _ => (witt_subspace_le_lem_388 _ _).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le_lem_280 N q t g') (h_le_hyp_10434 g'))
        _ = kappa15 N q t * ∑ g', WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g') := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left h_sum_hyp_132 (Nat.cast_nonneg _)
    have hx : Arithmetic2.artinGaloisDef (M ^ kappa15 N q t) ≤ kappa15 N q t * (kappa20 N q t * d * discrLogAbsDef_10 F d) := by
      have h_le_hyp_13224 : (1 : ℝ) ≤ ((M ^ kappa15 N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold Arithmetic2.artinGaloisDef
      rw [abs_of_pos (by linarith), max_eq_right h_le_hyp_13224]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left h_le_hyp_3986 (Nat.cast_nonneg _)
    simp only [card_le_lem_492] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := h_step_hyp_30148 ((d + 2) * kappa15 N q t * kappa20 N q t + kappa15 N q t * kappa20 N q t * d +
        kappa20 N q t + 1) 0
      (h_le_hyp_2026 _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * kappa15 N q t + 1 : ℕ) : ℝ) * J ≤ kappa21 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) h_lt_hyp_1466
    push_cast at h5
    linarith
  have h_step_hyp_40006 : ∀ g i b, WittSubspaceNs70.logHeightFinrankDef_2 (polynomialRingsDef_766 g i b) ≤ kappa21 N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) *
        J) := fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos
          (le_max_left _ _))).mp (h_step_hyp_35598 b' j))
    have h_eq_hyp_6446 : ∀ j, house ((B g.1 i j : 𝓞 F) : F) ≤ matrixMatrixDef_218 B := fun j => by
      unfold matrixMatrixDef_218
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g.1 ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g.1 i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g.1 i j' : 𝓞 F) : F)).bddAbove j
    have h_step_hyp_1130 : house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) ≤
        N * (matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g.1 i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (h_eq_hyp_6446 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g))) with hc0
    have h_lt_hyp_1930 : 0 < c0 := Real.exp_pos _
    have h_le_hyp_6492 : c0 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h_le_hyp_10434 g])
    have h_abs_hyp_8 := (witt_subspace_le_lem_650 d F hd (sumDef_606 g)).2 (h_ne_zero_hyp_446 g)
    set Q := (M : ℝ) ^ kappa5 N t * (N * (matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
        J))) with hQ
    set E := Real.exp (kappa5 N t * (((d : ℝ) - 1) * WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g))) with hE
    have h_step_hyp_39136 : c0 ^ kappa5 N t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have h_step_hyp_9322 : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
          J) := one_le_mul_of_one_le_of_one_le h_le_hyp_852 e1
      have matrix_linear_eq_lem_9940 : (1 : ℝ) ≤ N * (matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) matrix_linear_eq_lem_9940
    have val_fld_2826 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith)
        (h_le_hyp_10434 g)))
    have h_step_hyp_25648 : ∀ φ : F →+* ℂ, ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((sumDef_606 g : 𝓞 F) : F)‖ := by
        have h := h_abs_hyp_8 (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((sumDef_606 g : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (h_ne_zero_hyp_446 g)))
        calc c0 ≤ Real.exp (Real.log ‖φ ((sumDef_606 g : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have h_step_hyp_51576 : ((M : ℤ) : F) ^ kappa5 N t * ((∑ j, B g.1 i j * y b j : 𝓞 F) : F) =
          ((sumDef_606 g : 𝓞 F) : F) ^ (g.2 i : ℕ) * ((polynomialRingsDef_766 g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (h_step_hyp_19990 g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) h_step_hyp_51576
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ kappa5 N t ≤ ‖φ ((sumDef_606 g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
        (pow_le_pow_of_le_one h_lt_hyp_1930.le h_le_hyp_6492 (Fin.is_le (g.2 i))).trans (pow_le_pow_left₀ h_lt_hyp_1930.le
            hw _)
      have h_abs_hyp_108 : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [h_abs_hyp_108] at hn
      have h_step_hyp_18182 := norm_nonneg (φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ * c0 ^ kappa5 N t ≤ Q := by
        rw [hQ]
        calc ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ * c0 ^ kappa5 N t ≤
              ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ * ‖φ ((sumDef_606 g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
              mul_le_mul_of_nonneg_left hce h_step_hyp_18182
          _ = (M : ℝ) ^ kappa5 N t * ‖φ (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans h_step_hyp_1130) (pow_nonneg (by linarith) _)
      calc ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ = ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ * (c0 ^ kappa5 N t * E) := by
             rw [h_step_hyp_39136, mul_one]
        _ = (‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ * c0 ^ kappa5 N t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have diff_on_diff_exists_lem_8 := log_le_of_norm_lem (polynomialRingsDef_766 g i b) (Q * E) (one_le_mul_of_one_le_of_one_le h_step_hyp_9322
        val_fld_2826) h_step_hyp_25648
    have h_log_hyp_6 : Real.log (Q * E) = kappa5 N t * Real.log M + (Real.log N + (Real.log (matrixMatrixDef_218 B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + kappa5 N t * (((d : ℝ) - 1) * WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g)) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ kappa5 N t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := mul_pos (by
          linarith) (Real.exp_pos _)
      have h_exp_lt_hyp : (0 : ℝ) < N * (matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
          J)) := mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr h_exp_lt_hyp).ne' (Real.exp_pos _).ne', Real.log_mul hMr.ne'
          h_exp_lt_hyp.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne', Real.log_mul (ne_of_gt (by
            linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [h_log_hyp_6] at diff_on_diff_exists_lem_8
    have linear_recurrence_eq_lem_486 : (kappa5 N t : ℝ) * Real.log M ≤ kappa5 N t * (kappa20 N q t * d * discrLogAbsDef_10 F d) :=
      mul_le_mul_of_nonneg_left h_le_hyp_3986 (Nat.cast_nonneg _)
    have linear_recurrence_eq_lem_500 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have linear_recurrence_eq_lem_320 : Real.log (matrixMatrixDef_218 B) ≤ finPlaceDiscrLogDef_2 B := by rw [hH]; linarith
    have linear_recurrence_eq_lem_844 : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h_eq_hyp_248 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_844 h_lt_hyp_1466
    have linear_recurrence_eq_lem_372 : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have core_arithmetic_le_of_matrix_zmod_lem : ((d : ℝ) - 1) * WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ d * (discrLogAbsDef_10 F d + 6 * N * J) :=
      mul_le_mul (by linarith) (h_step_hyp_9438 g) (h_le_hyp_10434 g) (by positivity)
    have core_arithmetic_eq_lem_21820 := mul_le_mul_of_nonneg_left core_arithmetic_le_of_matrix_zmod_lem (Nat.cast_nonneg (kappa5 N t))
    have core_arithmetic_eq_lem_17608 : (N : ℝ) ≤ N * finPlaceDiscrLogDef_2 B := le_mul_of_one_le_right (by positivity) h_le_hyp_1782
    have h4 := h_step_hyp_30148 (kappa5 N t * kappa20 N q t * d + kappa5 N t * d) (N + 1) (h_le_hyp_2026 _ _ (by omega) (by
        omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * kappa5 N t * d : ℕ) : ℝ) * J ≤ kappa21 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) h_lt_hyp_1466
    push_cast at h5
    linarith

  have h_eq_hyp_1620 : (kappa9 N q t : ℝ) * finPlaceIdealNormIdealDef_10 T a - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * kappa8 N q * J ≤ ∑ g, (sumDef_402 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (sumDef_606 g) :
          ℝ)| := by
    have hΔ : 24 * (N : ℝ) * (N + 1) ≤ 1 / ((t : ℝ) + 1) * (kappa4 N t : ℝ) := by
      have e : 1 / ((t : ℝ) + 1) * (kappa4 N t : ℝ) = 24 * N * (N + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
        unfold kappa4
        push_cast
        ring
      rw [e]
    have h_le_hyp_14824 : ∑ P : T, ((∑ i, a P.1 i : ℕ) : ℝ) * Real.log (Ideal.absNorm
        P.1.maximalIdeal.asIdeal) ≤
        6 * (d : ℝ) * N * J := by
      exact (Finset.sum_coe_sort T (fun v => ((∑ i, a v i : ℕ) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))).trans_le h_step_hyp_30152
    have h1 := hTS N d (kappa4 N t) (kappa9 N q t) (kappa8 N q) (1 / ((t : ℝ) + 1)) J (↥T) (fun P => a P.1)
      (fun P => Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal)) norm_le_lem_480 (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
      (by positivity) h_lt_hyp_1466 (fun P => hlg P.1) hΔ h_le_hyp_14824
    have c1 : ∑ P : ↥T, (((∑ i, a P.1 i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
        P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
          v.maximalIdeal.asIdeal))
    have c2 : ∑ P : ↥T, max 0 ((kappa9 N q t : ℝ) * (((∑ i, wittSubspaceDef_778 (kappa4 N t) (a P.1) i : ℕ) : ℝ) -
        1) - kappa8 N q) *
          (IsWittSubspaceLePred32 (kappa4 N t) (a P.1) : ℝ) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, max 0 ((kappa9 N q t : ℝ) * (((∑ i, wittSubspaceDef_778 (kappa4 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8
            N q) *
          (IsWittSubspaceLePred32 (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => max 0 ((kappa9 N q t : ℝ) * (((∑ i, wittSubspaceDef_778 (kappa4 N t) (a v) i :
          ℕ) : ℝ) - 1) -
        kappa8 N q) * (IsWittSubspaceLePred32 (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal))
    rw [c1, c2] at h1
    have hex : finPlaceIdealNormIdealDef_10 T a = ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal) := by
      unfold finPlaceIdealNormIdealDef_10
      refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
      have h2 := matrix_linear_eq_lem_2406 v core_arithmetic_eq_lem_15176
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h_le_hyp_1668 : ∀ v, (sumDef_402 N q t (finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v) : ℝ) = max 0 ((kappa9 N q t : ℝ) *
        (((∑ i, wittSubspaceDef_778 (kappa4 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8 N q) := fun v =>
      witt_subspace_eq_lem_1916 (kappa9 N q t) (∑ i, wittSubspaceDef_778 (kappa4 N t) (a v) i) (kappa8 N q)
    have h_sum_eq_hyp_24 : ∑ g, (sumDef_402 N q t g : ℝ) * Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a
        g)) = ∑ v ∈ T,
        max 0 ((kappa9 N q t : ℝ) * (((∑ i, wittSubspaceDef_778 (kappa4 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8 N q) *
          (IsWittSubspaceLePred32 (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
      calc ∑ g, (sumDef_402 N q t g : ℝ) * Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a
             g)) = ∑ g, ∑ v ∈ T.filter (fun v => finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v = g),
            (sumDef_402 N q t (finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v) : ℝ) * (IsWittSubspaceLePred32 (kappa4 N t) (a v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [h_log_le_hyp_1198 g, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
            rw [(Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2]
            ring
        _ = ∑ v ∈ T, (sumDef_402 N q t (finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a v) : ℝ) * (IsWittSubspaceLePred32 (kappa4 N t) (a
            v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := Finset.sum_fiberwise T
                  (finPlaceDef_8 N q t hN1 IsArtinGaloisExistsPred252 a) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [h_le_hyp_1668 v]
    have h_eq_hyp_734 : ∑ g, (sumDef_402 N q t g : ℝ) * Real.log (Ideal.absNorm (idealFinPlaceDef_2 N q t hN1 T IsArtinGaloisExistsPred252 a
        g)) ≤
        ∑ g, (sumDef_402 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| := by
      refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [hnorm]
      exact Real.log_le_log (h_step_hyp_40252 g) (le_mul_of_one_le_right (h_step_hyp_40252 g).le (h_step_hyp_57732 g))
    have matrix_linear_eq_lem_9940 : (kappa9 N q t : ℝ) * d * (1 / ((t : ℝ) + 1)) * J / 4 = kappa9 N q t * d * J / (4 * ((t :
        ℝ) + 1)) := by
      field_simp
    rw [hex]
    linarith
  refine ⟨sumDef_606, fun x => polynomialRingsDef_766 x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { val_fld_6148 := h_lt_hyp_924.ne'
      prop_fld_1724 := h_le_hyp_4220
      core_arithmetic_ne_zero_lem_16 := h_ne_zero_hyp_446
      prop_fld_1492 := fun g i b => h_step_hyp_19990 g i b
      sum_prod_mem_fld := by
        have h := h_sum_hyp_230
        push_cast at h
        exact h
      prop_fld_1522 := h_step_hyp_37934
      prop_fld_346 := fun x => h_step_hyp_40006 x.1 x.2.1 x.2.2
      prop_fld_1764 := h_step_hyp_8754
      wittSubspaceDef_534 := h_eq_hyp_1620 }

end ExplicitBounds.WittSubspaceNs696
