import Proofs.PolynomialRings.CurvesAbelianHeightsLePart2
import Proofs.WittSubspace.WittSubspaceComplexNsPrimeSpectrumFin
import Proofs.WittSubspace.WittSubspaceNs1164WittSubspaceLe
import Proofs.WittSubspace.WittSubspaceComplexNsPolynomialRingsLe

noncomputable section

namespace ExplicitBounds.Curves

open NumberField Polynomial Module PlacedTensorLiouville Arithmetic2 Arithmetic2.D

def IsAbelianHeightsLePred40 (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

private theorem abelian_heights_le_lem_1138 (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ IsAbelianHeightsLePred40 a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ IsAbelianHeightsLePred40 a N d ∧
    (d : ℝ) + 2 ≤ IsAbelianHeightsLePred40 a N d ∧ (N : ℝ) + 1 ≤ IsAbelianHeightsLePred40 a N d ∧
    (2 : ℝ) ≤ IsAbelianHeightsLePred40 a N d := by
  have hN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left N.cast_nonneg (by exact_mod_cast ha)
  have h_step_hyp_20084 : (d : ℝ) + 2 ≤ a * N + d + 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have h_le_hyp_12420 : (N : ℝ) + 1 ≤ a * N + d + 2 := by linarith [d.cast_nonneg (α := ℝ)]
  have hK : (IsAbelianHeightsLePred40 a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    simp [IsAbelianHeightsLePred40]
  rw [hK]
  generalize (a : ℝ) * N + d + 2 = S at h_step_hyp_20084 h_le_hyp_12420 ⊢
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hS : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem witt_subspace_le_lem_812 {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (core_arithmetic_eq_lem_15176 : v ≤ h + c * Y) :
    v ≤ 1 * (h + K * Y) := by
  nlinarith

private theorem witt_subspace_le_lem_1138 {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (h_le_hyp_11624 : Λ ≤ Y)
    (h_le_hyp_12420 : N + a * N ≤ 2 * S) (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) :
    N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have h_step_hyp_60828 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ a * Y)]

private theorem mvpoly_poly_tot_deg_le_lem_112 {R : Type} [CommRing R] [Nontrivial R] (m : R) :
    (MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) R).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  all_goals exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem mvpoly_poly_coeff_le_lem_118 {F : Type} [Field F] [NumberField F] (m : 𝓞 F)
    (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤
      house (m : F) + 2 := by
  have h_step_hyp_30444 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X]
    split_ifs <;> simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤
      house (m : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs <;> simp [NumberField.house]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  push_cast
  refine (matrix_linear_le_lem_2126 _ _).trans ?_
  linarith [matrix_linear_le_lem_2126 (((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F)
    (((MvPolynomial.X 3 * MvPolynomial.X 0 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F),
    h_step_hyp_30444 3 0, h_step_hyp_30444 4 2]

theorem mvpoly_poly_finrank_ne_zero_lem_2 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N →
      MvpolyPolyStruct242 a N ArtinGaloisNs1534 →
      (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
      MvPolynomial.eval ![1, t'] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
      (wittMvpolyPolyDef_48 ArtinGaloisNs1534).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 →
      (∀ w : InfinitePlace F, w t' ≤ 2) →
      ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
        (∀ i, (mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i).totalDegree ≤ polynomialRingsDef_340 a N d ∧
          (∀ m, Real.log (max 1 (house (((mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i).coeff m : 𝓞 F) : F))) ≤
            IsAbelianHeightsLePred40 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
          MvPolynomial.eval z (mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i) = 0) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤
          IsAbelianHeightsLePred40 a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
          polynomialRingsDef_428 a l *
            (AbcStatement.ht t' + IsAbelianHeightsLePred40 a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
        (d : ℝ) *
            (AbcStatement.ht t' - IsAbelianHeightsLePred40 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤
          Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z 0)) ∧
        Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z 0)) ≤
          (d : ℝ) *
            (AbcStatement.ht t' + IsAbelianHeightsLePred40 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
          (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 := by
  intro a N d F _ _ hd ArtinGaloisNs1534 s' t' Λ hΛ ha hN hG hc _ h₁ matrix_linear_exists_lem_288 ht
  subst hd
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := (finrank ℚ F).cast_nonneg
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h_step_hyp_25244 : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h_le_hyp_11624 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h_le_hyp_15032 : WittSubspaceNs70.discrLogAbsDef_6 F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by
    unfold WittSubspaceNs70.discrLogAbsDef_6; linarith
  generalize 1 + Λ + Real.log |(discr F : ℝ)| = Y at h_step_hyp_25244 h_le_hyp_11624 h_le_hyp_15032 ⊢
  have hY : 1 ≤ Y := by linarith
  obtain ⟨polynomialRingsDef_1050, det_le_lem_16, h_step_hyp_61206, h_step_hyp_47786, linear_recurrence_eq_lem_500⟩ := abelian_heights_le_lem_1138 a N (finrank ℚ F) ha
  generalize (IsAbelianHeightsLePred40 a N (finrank ℚ F) : ℝ) = K at polynomialRingsDef_1050 det_le_lem_16 h_step_hyp_61206 h_step_hyp_47786 linear_recurrence_eq_lem_500 ⊢
  have h_step_hyp_18352 : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 (by linarith)
  have h_finrank_le_hyp_26 : (finrank ℚ F + 2) * Y ≤ K * Y := mul_le_mul_of_nonneg_right h_step_hyp_61206 (by linarith)
  have hh : 0 ≤ AbcStatement.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨z, x, hx, hzx, h_step_hyp_15620, h_log_norm_hyp_2, -, h_abs_le_hyp_118, hm⟩ :=
    WittSubspaceComplexNs.ideal_finrank_ne_zero_of_inf_place_exp_lem t'
      (Real.log 2) (Real.log_nonneg one_le_two) (fun w => by rw [Real.exp_log two_pos]; exact ht w)
  generalize AbcStatement.ht t' = h at hh h_step_hyp_15620 h_log_norm_hyp_2 h_abs_le_hyp_118 ⊢
  have hxh : house (x : F) ≤ Real.exp (h + Y) :=
    (finrank_exp_le_lem_14 x).trans (Real.exp_le_exp.2 (by linarith))
  have h_step_hyp_22656 : house (z : F) ≤ Real.exp (h + 2 * Y) :=
    (finrank_exp_le_lem_14 z).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z, x}
  have hI : Ideal.absNorm I ≠ 0 := fun h0 =>
    hx <| (Ideal.mem_bot).1 <| Ideal.absNorm_eq_zero_iff.1 h0 ▸ Ideal.subset_span (by simp)
  have hm₀ : house ((Ideal.absNorm I : 𝓞 F) : F) = Ideal.absNorm I := by
    simpa using house_intCast (K := F) (Ideal.absNorm I : ℤ)
  have h_le_hyp_5840 : house ((Ideal.absNorm I : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hm₀, ← Real.exp_log (by positivity : (0 : ℝ) < Ideal.absNorm I)]
    exact Real.exp_le_exp.2 (hm.trans (mul_le_mul_of_nonneg_left h_le_hyp_15032 core_arithmetic_exists_lem_828))
  have hN1 := WittSubspaceNs1164.abs_ne_zero_lem_86 hx
  have h_exp_hyp_128 : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log (one_pos.trans_le hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ h_abs_le_hyp_118)
    nlinarith [mul_le_mul_of_nonneg_left h_log_eq_hyp_6 core_arithmetic_exists_lem_828]
  obtain ⟨u₁, tensorLiouvilleDef_56, hrel, hu₂, hu₁⟩ :=
    finrank_exp_le_of_ideal_discr_lem x z _ hx hh h_step_hyp_25244 hxh h_step_hyp_22656 h_le_hyp_5840 h_exp_hyp_128 (Ideal.absNorm_mem I)
  obtain ⟨y, -, hy0, hyh⟩ := mvpoly_poly_eq_lem_1798 hG (by omega) hc matrix_linear_exists_lem_288 x z hzx
    (Real.one_le_exp (by linarith)) (hxh.trans (Real.exp_le_exp.2 (by linarith))) h_step_hyp_22656
  have h_le_hyp_5516 : a * N ≤ polynomialRingsDef_340 a N (finrank ℚ F) := by
    have : a * N ≤ polynomialRingsDef_564 a N := by
      unfold polynomialRingsDef_564
      nlinarith [Nat.zero_le (polynomialRingsDef_894 a N), Nat.le_mul_of_pos_right (a * N) (by positivity :
        0 < a * N ^ 3)]
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h_le_hyp_4428 : 2 ≤ polynomialRingsDef_340 a N (finrank ℚ F) := le_trans (by nlinarith) h_le_hyp_5516
  have combinatorics_graph_ne_zero_lem_98 : Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) = WittSubspaceComplexNs.logNorm x := by
    rw [Arithmetic2.artinGaloisDef, WittSubspaceComplexNs.logNorm, max_eq_right hN1]
  have h_eq_hyp_8132 : ∀ i m, house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hc i m))
  refine ⟨Ideal.absNorm I, ![x, y, z, u₁, tensorLiouvilleDef_56], fun i => ?_, ?_, fun l => ?_, ?_, ?_,
    by exact_mod_cast hI, hx, ?_⟩
  · fin_cases i
    · refine ⟨(tot_deg_le_of_mvpoly_poly_lem_252 ha hG).trans h_le_hyp_5516,
        fun m => ?_, by simpa [mvpolyPolyMvpolyDef_274, mvpoly_poly_eq_lem_2048]⟩
      have hb : house (((mvpolyPolyMvpolyDef_114 ArtinGaloisNs1534).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
        refine (coeff_le_of_mvpoly_poly_lem_12 hG (Real.exp_pos Λ).le h_eq_hyp_8132 m).trans ?_
        rw [Real.exp_add]
        gcongr
        linarith [Real.add_one_le_exp (N : ℝ)]
      refine (log_exp_le_lem_52 _ (by positivity) hb).trans ?_
      linarith [mul_le_mul_of_nonneg_right h_step_hyp_47786 (by linarith : 0 ≤ Y),
        le_mul_of_one_le_right N.cast_nonneg hY]
    · refine ⟨(mvpoly_poly_tot_deg_le_lem_112 _).trans (by omega), fun m => ?_, ?_⟩
      · have hb : house (((mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 (Ideal.absNorm I : 𝓞 F) 1).coeff m : 𝓞 F) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          refine (mvpoly_poly_coeff_le_lem_118 _ m).trans ?_
          have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have h1 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          rw [Real.exp_add]
          linarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ Real.exp (finrank ℚ F * Y))]
        refine (log_exp_le_lem_52 _ (by positivity) hb).trans ?_
        linarith
      · simp [mvpolyPolyMvpolyDef_274]
        linear_combination -hrel
  · refine (log_exp_le_lem_52 _ (by positivity) h_le_hyp_5840).trans ?_
    linarith
  · fin_cases l
    · change WittSubspaceNs70.logHeightFinrankDef_2 x ≤ 1 * _
      linarith
    · change WittSubspaceNs70.logHeightFinrankDef_2 y ≤ (a : ℝ) * _
      have hb : house (y : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        rw [← Real.exp_nat_mul]
        calc (N : ℝ) * ((a * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by
              gcongr
              · linarith [Real.add_one_le_exp (N : ℝ)]
              · exact Real.add_one_le_exp _
          _ = _ := by simp only [← Real.exp_add]; ring_nf
      refine (log_exp_le_lem_52 _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact witt_subspace_le_lem_1138 ha' hY h_le_hyp_11624 (S := (a : ℝ) * N + finrank ℚ F + 2)
        (by nlinarith) (by positivity) polynomialRingsDef_1050
    · change WittSubspaceNs70.logHeightFinrankDef_2 z ≤ 1 * _
      linarith
    · exact witt_subspace_le_lem_812 (by linarith) det_le_lem_16 (log_exp_le_lem_52 _ (by positivity) hu₁)
    · exact witt_subspace_le_lem_812 (by linarith) (by linarith) (log_exp_le_lem_52 _ (by positivity) hu₂)
  · change _ ≤ Arithmetic2.artinGaloisDef (Algebra.norm ℤ x)
    rw [combinatorics_graph_ne_zero_lem_98]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828) h_abs_le_hyp_118
  · change Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) ≤ _
    rw [combinatorics_graph_ne_zero_lem_98]
    exact (WittSubspaceComplexNs.finrank_le_lem_138 x hx).2.trans
      (mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828)
  · simpa [hzx, mul_comm] using mvpoly_poly_deriv_ne_zero_lem_36 (combinatorics_graph_prop_of_mvpoly_poly_lem_34 hG) (by exact_mod_cast hx) h₁

end ExplicitBounds.Curves
