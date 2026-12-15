import Proofs.CombinatoricsGraph.CurvesInfPlaceFinrank

noncomputable section

namespace ExplicitBounds.Curves

open NumberField Polynomial Module PlacedTensorLiouville Arithmetic2 Arithmetic2.D PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section
variable {F : Type} [Field F] [NumberField F]

def combinatoricsGraphDef_656 (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def combinatoricsGraphDef_468 (a N d : ℕ) : ℕ := (a * N + 2) * (combinatoricsGraphDef_656 a N d + d + 2)

def IsCombinatoricsGraphLePred84 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + combinatoricsGraphDef_468 a N d) + 1 + combinatoricsGraphDef_656 a N d + combinatoricsGraphDef_468 a N d

private theorem combinatorics_graph_le_lem_166 {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ combinatoricsGraphDef_656 a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ combinatoricsGraphDef_468 a N d * X := by
  have key : n + (1 + n + c) * d + n * combinatoricsGraphDef_656 a N d ≤ combinatoricsGraphDef_468 a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (combinatoricsGraphDef_656 a N d) hn
    unfold combinatoricsGraphDef_468
    nlinarith
  have artin_galois_eq_lem_4406 : (n : ℝ) + (1 + n + c) * d + n * combinatoricsGraphDef_656 a N d ≤ combinatoricsGraphDef_468 a N d := by
    exact_mod_cast key
  have hj' : (j : ℝ) ≤ combinatoricsGraphDef_656 a N d := by exact_mod_cast hj
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right core_arithmetic_le_lem_1142 hX
  have e2 : (n : ℝ) * j ≤ n * combinatoricsGraphDef_656 a N d * X :=
    (mul_le_mul_of_nonneg_left hj' core_arithmetic_le_lem_1142).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * combinatoricsGraphDef_656 a N d) * X := by nlinarith
    _ ≤ combinatoricsGraphDef_468 a N d * X := mul_le_mul_of_nonneg_right artin_galois_eq_lem_4406 (by linarith)

private theorem deriv_log_le_of_mvpoly_poly_lem_2 {a N : ℕ}
    {ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvpolyPolyStruct242 a N ArtinGaloisNs1534) {L : ℝ} (hL : 0 ≤ L)
    (h_eq_hyp_9156 : ∀ i e, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff e : 𝓞 F) : F))) ≤ L) (i e) :
    Real.log (max 1 (house ((((derivative ArtinGaloisNs1534).coeff i).coeff e : 𝓞 F) : F))) ≤ N + L := by
  rw [mvpoly_poly_deriv_eq_lem_280, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · refine log_le_of_exp_lem_52 (by positivity) ?_
    have e1 : ((((i : 𝓞 F) + 1) * (ArtinGaloisNs1534.coeff (i + 1)).coeff e : 𝓞 F) : F) =
        ((i + 1 : ℕ) : F) * (((ArtinGaloisNs1534.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
      push_cast
      ring
    rw [e1, Real.exp_add]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ (mvpoly_poly_log_le_lem_4 (h_eq_hyp_9156 (i + 1) e))
      (house_nonneg _) (Real.exp_pos _).le)
    rw [combinatorics_graph_eq_lem_4902]
    calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.natDegree_eq]; omega)]
    refine (log_eq_zero_lem_6 ?_).trans_le (by positivity)
    simp [witt_subspace_eq_zero_lem_18]

private theorem core_arithmetic_lt_lem_402 (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) :
    ∃ m : ℕ, 1 ≤ m ∧
      Real.log m ≤ finrank ℚ F * (suppCoeffSumDef G + hP_2 lam + AbcStatement.ht α + AbcStatement.ht β) ∧
      (∀ i e, (m : F) * (G.coeff i).coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (∀ e, (m : F) * lam.coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (m : F) * α ∈ (algebraMap (𝓞 F) F).range ∧ (m : F) * β ∈ (algebraMap (𝓞 F) F).range := by
  classical
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := finrank_log_sum_exists_lem
    (G.support.sigma fun i => (G.coeff i).support) fun p => (G.coeff p.1).coeff p.2
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := finrank_log_sum_exists_lem lam.support lam.coeff
  obtain ⟨m₃, h_le_hyp_13718, h_ne_zero_hyp_1500, h_step_hyp_1076⟩ := finrank_log_sum_exists_lem Finset.univ ![α, β]
  set R := (algebraMap (𝓞 F) F).range
  have hR (k n : ℕ) (x : F) (h : ∃ y : 𝓞 F, (y : F) = n * x) : ((k * n : ℕ) : F) * x ∈ R := by
    rw [Nat.cast_mul, mul_assoc]
    exact R.mul_mem (natCast_mem R k) (RingHom.mem_range.2 h)
  refine ⟨m₂ * m₃ * m₁, Nat.mul_pos (Nat.mul_pos hm₂ h_le_hyp_13718) hm₁, ?_, fun i e => ?_, fun e => ?_,
    ?_, ?_⟩
  · have e₁ : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * AbcStatement.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * suppCoeffSumDef G := by
      rw [Finset.sum_sigma, suppCoeffSumDef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hP_2, Finset.mul_sum]
    have e₂ : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * AbcStatement.ht (lam.coeff e) =
        finrank ℚ F * hP_2 lam := by
      rw [hP_2, Finset.mul_sum]
    have e₃ : ∑ i : Fin 2, (finrank ℚ F : ℝ) * AbcStatement.ht (![α, β] i) =
        finrank ℚ F * (AbcStatement.ht α + AbcStatement.ht β) := by
      simp [Fin.sum_univ_two, mul_add]
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith only [e₁ ▸ hl₁, e₂ ▸ hl₂, e₃ ▸ h_step_hyp_1076]
  · by_cases he : (G.coeff i).coeff e = 0
    · rw [he, mul_zero]
      exact R.zero_mem
    refine hR _ _ _ (hy₁ ⟨i, e⟩ (Finset.mem_sigma.2 ⟨Polynomial.mem_support_iff.2 fun h =>
      he (by rw [h]; rfl), MvPolynomial.mem_support_iff.2 he⟩))
  · by_cases he : e ∈ lam.support
    · rw [show m₂ * m₃ * m₁ = m₃ * m₁ * m₂ by ring]
      exact hR _ _ _ (hy₂ e he)
    · rw [MvPolynomial.notMem_support_iff.1 he, mul_zero]
      exact R.zero_mem
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 0) (h_ne_zero_hyp_1500 0 (Finset.mem_univ _))
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 1) (h_ne_zero_hyp_1500 1 (Finset.mem_univ _))

end

theorem mvpoly_poly_log_height_eq_zero_lem :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      AbcStatement.ht t ≤ (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) a N d * polynomialRingsDef_362 G α β lam ∨
      ∃ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_mvpoly_poly_hyp_52 : MvPolynomial (Fin 2) (𝓞 F))
        (s' t' : F),
        MvpolyPolyStruct242 a N ArtinGaloisNs1534 ∧
        Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤
          (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) a N d * polynomialRingsDef_362 G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) a N d *
          polynomialRingsDef_362 G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) a N d *
          polynomialRingsDef_362 G α β lam ∧
        (∀ m, Real.log (max 1 (house ((h_mvpoly_poly_hyp_52.coeff m : 𝓞 F) : F))) ≤
          (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) a N d * polynomialRingsDef_362 G α β lam) ∧
        MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 ∧
        MvPolynomial.eval ![1, t'] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 ∧
        (wittMvpolyPolyDef_48 ArtinGaloisNs1534).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
        AbcStatement.ht t ≤ AbcStatement.ht t' + (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) a N d * polynomialRingsDef_362 G α β lam ∧
        AbcStatement.ht t' ≤ AbcStatement.ht t + (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) a N d * polynomialRingsDef_362 G α β lam ∧
        ∀ w : InfinitePlace F, w t' ≤ 2 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  set X := polynomialRingsDef_362 G α β lam with h_step_hyp_53260
  set J := combinatoricsGraphDef_656 a N d with h_log_height_sum_hyp_2
  set K0 := combinatoricsGraphDef_468 a N d with h_step_hyp_60462
  set cm := (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424 a N d : ℝ) with h_step_hyp_46286
  set cr := (combinatoricsGraphDef_424 a N d : ℝ) with h_step_hyp_20920
  have hN := hD.N2
  have ha := hD.a1
  have hsum : suppCoeffSumDef G + hP_2 lam + AbcStatement.ht α + AbcStatement.ht β ≤ X := by
    simp only [h_step_hyp_53260, polynomialRingsDef_362]
    linarith [discr_abs_le_lem_22 F]
  have hX1 : 1 ≤ X := by
    simp only [h_step_hyp_53260, polynomialRingsDef_362]
    linarith [witt_subspace_le_lem_268 G, abelian_heights_le_of_mvpoly_poly_lem_30 lam, log_height_le_lem_88 α, log_height_le_lem_88 β, discr_abs_le_lem_22 F]
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have abs_eq_lem_1044 : cm = cr * (1 + N + K0) + 1 + J + K0 := by
    simp only [h_step_hyp_46286, h_step_hyp_20920, IsCombinatoricsGraphLePred84, h_log_height_sum_hyp_2, h_step_hyp_60462]
    push_cast
    ring
  have h_le_hyp_5692 : 0 ≤ cr := Nat.cast_nonneg _
  have h_le_hyp_9126 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_le_hyp_9758 : 0 ≤ cr * (1 + N + K0) := by positivity
  have h_le_hyp_2594 : (K0 : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_hyp_61424
    linarith
  have h_le_hyp_3474 : (J : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_hyp_61424
    linarith
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h_log_lt_hyp_34 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases matrix_linear_exists_lem_1318 : t = 0
  · left
    rw [matrix_linear_exists_lem_1318, mvpoly_poly_sum_ne_zero_lem_2]
    exact mul_nonneg (by positivity) h_step_hyp_61424
  have h_eq_hyp_5818 := deriv_prop_lem_34 hD.form
  obtain ⟨j, h_le_hyp_950, h_ne_zero_hyp_424, h_eq_hyp_1886⟩ := log_sum_ne_zero_lem t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (tensor_liouville_le_lem_2 G (derivative G)))
    (mvpoly_poly_ne_zero_lem_176 h_eq_hyp_5818 (deriv_ne_zero_lem_10 hD))
  have h_mem_hyp_632 : j ≤ J := h_le_hyp_950.trans (by
    rw [hd, h_log_height_sum_hyp_2, combinatoricsGraphDef_656]
    exact Nat.add_le_add_left (mvpoly_poly_nat_deg_le_lem_22 h_eq_hyp_5818) _)
  have h_mvpoly_poly_hyp_140 : MvPolynomial.eval ![-(j : F), 1] (tensor_liouville_le_lem_2 G (derivative G)) ≠ 0 := by
    rwa [mvpoly_poly_eq_lem_1256] at h_ne_zero_hyp_424
  have h_lt_hyp_1456 : (j : ℝ) ≤ J := by exact_mod_cast h_mem_hyp_632
  have h_log_le_hyp_276 : (j : ℝ) * Real.log 2 ≤ J * X :=
    mul_le_mul h_lt_hyp_1456 (h_log_eq_hyp_6.trans hX1) h_log_lt_hyp_34 h_lt_hyp_1466
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := h_eq_hyp_1886 (InfinitePlace.mk φ)
    rw [h0, map_zero] at h
    norm_num at h
  have h_step_hyp_17044 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ matrix_linear_exists_lem_1318]; ring
    rw [e]
    exact mul_ne_zero matrix_linear_exists_lem_1318 hu0
  have h_step_hyp_17588 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    field_simp
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    rw [h_step_hyp_17588, map_inv₀]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (h_eq_hyp_1886 w)
      _ = 2 := by norm_num
  have h_eq_hyp_996 := (WittSubspaceComplexNs.log_le_lem_76 F (t⁻¹ + (j : F))).2.2.1
  have h_eq_hyp_4764 := (WittSubspaceComplexNs.log_le_lem_76 F t).2.2.1
  have h_step_hyp_28054 : AbcStatement.ht (t / (1 + (j : F) * t)) ≤ AbcStatement.ht t + j * Real.log 2 := by
    rw [h_step_hyp_17588, h_eq_hyp_996, ← h_eq_hyp_4764]
    exact log_abs_le_lem_2 t⁻¹ j
  have h_le_hyp_10836 : AbcStatement.ht t ≤ AbcStatement.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [h_step_hyp_17588, h_eq_hyp_996, ← h_eq_hyp_4764]
    simpa using log_le_lem_806 (t⁻¹ + (j : F)) j
  obtain ⟨m, hm1, h_log_le_hyp_546, h_mem_hyp_1506, h_step_hyp_8482, h_step_hyp_23726, h_mem_hyp_3546⟩ := core_arithmetic_lt_lem_402 G α β lam
  set R := (algebraMap (𝓞 F) F).range
  have h_step_hyp_19426 (n : ℕ) : (n : F) ∈ R := natCast_mem R n
  replace h_log_le_hyp_546 : Real.log m ≤ d * X :=
    hdR ▸ h_log_le_hyp_546.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have h_step_hyp_47216 (x : F) (hx : AbcStatement.ht x ≤ X) : Real.log (max 1 (house x)) ≤ d * X := by
    obtain ⟨-, -, -, -, h⟩ := finrank_log_exists_lem_2 x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx core_arithmetic_exists_lem_828)
  have h_cont_hyp_150 (i e) : Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * X := by
    refine h_step_hyp_47216 _ ?_
    by_cases he : (G.coeff i).coeff e = 0
    · rw [he, mvpoly_poly_sum_ne_zero_lem_2]
      exact h_step_hyp_61424
    have hi : i ∈ G.support := Polynomial.mem_support_iff.2 fun h => he (by rw [h]; rfl)
    calc AbcStatement.ht ((G.coeff i).coeff e) ≤ hP_2 (G.coeff i) :=
          Finset.single_le_sum (f := fun e => AbcStatement.ht ((G.coeff i).coeff e))
            (fun _ _ => log_height_le_lem_88 _) (MvPolynomial.mem_support_iff.2 he)
      _ ≤ suppCoeffSumDef G := Finset.single_le_sum (f := fun i => hP_2 (G.coeff i)) (fun _ _ => abelian_heights_le_of_mvpoly_poly_lem_30 _) hi
      _ ≤ X := by linarith [abelian_heights_le_of_mvpoly_poly_lem_30 lam, log_height_le_lem_88 α, log_height_le_lem_88 β]
  have h_log_hyp_438 (e) : Real.log (max 1 (house (lam.coeff e))) ≤ d * X := by
    refine h_step_hyp_47216 _ ?_
    by_cases he : e ∈ lam.support
    · calc AbcStatement.ht (lam.coeff e) ≤ hP_2 lam :=
            Finset.single_le_sum (f := fun e => AbcStatement.ht (lam.coeff e)) (fun _ _ => log_height_le_lem_88 _) he
        _ ≤ X := by linarith [witt_subspace_le_lem_268 G, log_height_le_lem_88 α, log_height_le_lem_88 β]
    · rw [MvPolynomial.notMem_support_iff.1 he, mvpoly_poly_sum_ne_zero_lem_2]
      exact h_step_hyp_61424
  have h_cont_hyp_258 : Real.log (max 1 (house α)) ≤ d * X :=
    h_step_hyp_47216 α (by linarith [witt_subspace_le_lem_268 G, abelian_heights_le_of_mvpoly_poly_lem_30 lam, log_height_le_lem_88 β])
  have h_step_hyp_61750 : Real.log (max 1 (house β)) ≤ d * X :=
    h_step_hyp_47216 β (by linarith [witt_subspace_le_lem_268 G, abelian_heights_le_of_mvpoly_poly_lem_30 lam, log_height_le_lem_88 α])
  have polynomial_rings_exists_lem_126 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h_log_exp_le_hyp_2 : (m : ℝ) ≤ Real.exp (d * X) := (Real.log_le_iff_le_exp (by positivity)).1 h_log_le_hyp_546
  have h_step_hyp_61504 : MvpolyPolyStruct242 a N G := ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩
  have val_fld_2938 : G.coeff N = 1 := by
    simpa [hD.form.deg] using hD.form.monic.coeff_natDegree
  have h_step_hyp_45194 (i) : (G.map (mvpolyPolyDef_1044 (m : F) (j : F) : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | rfl | hi
    · have h := mvpoly_poly_mem_of_supp_coeff_lem (G.coeff i) m j 0 fun e he => by
        have hk : 1 ≤ e 0 + e 1 :=
          (witt_subspace_le_of_mvpoly_poly_lem_48 h_step_hyp_61504 he).2 ▸ Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1
          (R.mul_mem (R.pow_mem (h_step_hyp_19426 m) (e 0 + e 1 - 1)) (h_mem_hyp_1506 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring
      rwa [pow_zero, map_one, one_mul] at h
    · rw [val_fld_2938, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
      exact Subring.zero_mem _
  obtain ⟨ArtinGaloisNs1534, h_step_hyp_31806⟩ :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_step_hyp_45194 i))
  have h_step_hyp_24648 : wittMvpolyPolyDef_48 ArtinGaloisNs1534 = G.map (mvpolyPolyDef_1044 (m : F) (j : F) : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 F) := h_step_hyp_31806
  obtain ⟨h_mvpoly_poly_hyp_52, h_log_le_hyp_68⟩ := RingHom.mem_range.1 (mvpoly_poly_mem_of_supp_coeff_lem lam m j 2 fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1
      (R.mul_mem (R.pow_mem (h_step_hyp_19426 m) (e 0 + e 1 + 1)) (h_step_hyp_8482 e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy, pow_succ _ (e 0 + e 1 + 1)]
    ring)
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem h_step_hyp_23726 (R.mul_mem (h_step_hyp_19426 j) h_mem_hyp_3546))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 h_mem_hyp_3546
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h_eq_hyp_7774 : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have h_step_hyp_12456 : Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F)) := by
    rw [h_step_hyp_24648, h_log_le_hyp_68, hα₁', h_eq_hyp_7774]
    exact mvpoly_poly_prop_lem_300 hD polynomial_rings_exists_lem_126 (j : F)
  have h_step_hyp_46990 : MvpolyPolyStruct242 a N ArtinGaloisNs1534 := polynomial_rings_prop_of_mvpoly_poly_lem_60 RingOfIntegers.coe_injective
    ⟨h_step_hyp_12456.form.monic, h_step_hyp_12456.form.deg, h_step_hyp_12456.form.hom⟩
  have h_step_hyp_55418 : tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534)) =
      mvpolyPolyDef_1044 (m : F) (j : F) (tensor_liouville_le_lem_2 G (derivative G)) := by
    rw [h_step_hyp_24648]
    exact deriv_eq_lem_178 hD.form.monic _ _
  have matrix_linear_le_lem_662 :
      MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 := by
    rw [h_step_hyp_55418, mvpoly_poly_eq_lem_1098, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      mvpoly_poly_eq_lem_336 h_eq_hyp_5818]
    exact mul_ne_zero (pow_ne_zero _ polynomial_rings_exists_lem_126) h_mvpoly_poly_hyp_140
  set t' := t / (1 + (j : F) * t) with ht'
  have h_mvpoly_poly_hyp_20 : MvPolynomial.eval ![1, t'] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) *
        MvPolynomial.eval ![1, t] (tensor_liouville_le_lem_2 G (derivative G)) := by
    rw [h_step_hyp_55418, mvpoly_poly_eq_lem_1098, ← mvpoly_poly_eq_lem_336 h_eq_hyp_5818]
    congr 2
    ext i
    fin_cases i <;> simp [ht'] <;> field_simp; ring
  have matrix_linear_exists_lem_288 : (wittMvpolyPolyDef_48 ArtinGaloisNs1534).eval₂ (MvPolynomial.eval ![1, t'])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_step_hyp_24648, mvpoly_poly_eq_lem_658 hD.form (m : F) (j : F) s t h_step_hyp_17044, hst, mul_zero]
  have h_eq_hyp_696 (i e) : Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hc : (((ArtinGaloisNs1534.coeff i).coeff e : 𝓞 F) : F) =
        ((G.map (mvpolyPolyDef_1044 (m : F) (j : F) : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 F)).coeff i).coeff e := by
      rw [← h_step_hyp_24648, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rw [hc, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := mvpoly_poly_le_of_coeff_lem_2 (hD.form.hom i hi.le) m j 0 hm1 (by positivity)
        (h_cont_hyp_150 i) h_log_le_hyp_546 e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (combinatorics_graph_le_lem_166 hn (by omega) h_mem_hyp_632 hX1)
    · refine (log_eq_zero_lem_6 ?_).trans_le (by positivity)
      rcases hi.lt_or_eq with hi | rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
        exact witt_subspace_eq_zero_lem_18.trans_le zero_le_one
      · rw [val_fld_2938, map_one, MvPolynomial.coeff_one]
        split_ifs
        · exact witt_subspace_le_lem_220.le
        · exact witt_subspace_eq_zero_lem_18.trans_le zero_le_one
  have h_log_hyp_290 (e) : Real.log (max 1 (house ((h_mvpoly_poly_hyp_52.coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hce : ((h_mvpoly_poly_hyp_52.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * mvpolyPolyDef_1044 (m : F) (j : F) lam).coeff e := by
      rw [← h_log_le_hyp_68, MvPolynomial.coeff_map]
    rw [hce]
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact (mvpoly_poly_le_of_coeff_lem_2 hD.val_fld_4140 m j 2 hm1 (by positivity) h_log_hyp_438 h_log_le_hyp_546
      e).trans (combinatorics_graph_le_lem_166 (by omega) (by omega) h_mem_hyp_632 hX1)
  have h_eq_hyp_1476 (x : F) (hx : Real.log (max 1 (house x)) ≤ d * X) :
      house ((m : F) * x) ≤ Real.exp (2 * (d * X)) :=
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * X) * Real.exp (d * X) := by
          rw [combinatorics_graph_eq_lem_4902]
          exact mul_le_mul h_log_exp_le_hyp_2 (mvpoly_poly_log_le_lem_4 hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * X)) := by rw [← Real.exp_add, two_mul]
  have h_eq_zero_hyp_76 := combinatorics_graph_le_lem_166 (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) h_mem_hyp_632 hX1
  push_cast at h_eq_zero_hyp_76
  have h_step_hyp_14310 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * X := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * X)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring,
        Real.exp_add]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ (1 + j) * Real.exp (2 * (d * X)) := by
            rw [combinatorics_graph_eq_lem_4902, add_mul, one_mul]
            gcongr
            exacts [h_eq_hyp_1476 α h_cont_hyp_258, h_eq_hyp_1476 β h_step_hyp_61750]
        _ ≤ Real.exp j * Real.exp (2 * (d * X)) := by
            gcongr
            linarith [Real.add_one_le_exp (j : ℝ)]
    refine (log_le_of_exp_lem_52 (by positivity) h).trans ?_
    linarith only [h_eq_zero_hyp_76]
  have h_log_hyp_264 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * X := by
    rw [h_eq_hyp_7774]
    refine (log_le_of_exp_lem_52 (by positivity) (h_eq_hyp_1476 β h_step_hyp_61750)).trans ?_
    linarith only [h_eq_zero_hyp_76, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  by_cases hz : MvPolynomial.eval ![1, t] (tensor_liouville_le_lem_2 G (derivative G)) = 0
  · left
    have hz' :
        MvPolynomial.eval ![1, t'] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) = 0 := by
      rw [h_mvpoly_poly_hyp_20, hz, mul_zero]
    have h_le_hyp_13824 : (0 : ℝ) ≤ K0 * X := by positivity
    have witt_subspace_prop_of_mvpoly_poly_lem_138 := combinatorics_graph_prop_of_mvpoly_poly_lem_158 hd h_step_hyp_46990 (L := N + K0 * X) (by positivity)
      (fun i e => (h_eq_hyp_696 i e).trans (by linarith only [val_fld_4070])) (deriv_log_le_of_mvpoly_poly_lem_2 h_step_hyp_46990
        h_le_hyp_13824 h_eq_hyp_696) matrix_linear_le_lem_662 hz' hw'
    have h_le_hyp_7152 : cr ≤ cr * X := le_mul_of_one_le_right h_le_hyp_5692 hX1
    have e1 : cr * (1 + (N + K0 * X)) = cr + cr * N + cr * K0 * X := by ring
    have e2 : cm * X = cr * X + cr * N * X + cr * K0 * X + X + J * X + K0 * X := by
      rw [abs_eq_lem_1044]
      ring
    have h_le_hyp_15366 : cr * N ≤ cr * N * X := le_mul_of_one_le_right (by positivity) hX1
    linarith only [h_le_hyp_10836, witt_subspace_prop_of_mvpoly_poly_lem_138, h_log_le_hyp_276, h_le_hyp_7152, h_log_eq_hyp_6, hX1, e1, e2, h_le_hyp_13824, h_le_hyp_15366]
  · right
    refine ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, ((m : F) / (1 + (j : F) * t)) ^ a * s, t', h_step_hyp_46990, h_step_hyp_12456,
      fun i e => (h_eq_hyp_696 i e).trans h_le_hyp_2594, h_step_hyp_14310.trans h_le_hyp_2594, h_log_hyp_264.trans h_le_hyp_2594,
      fun e => (h_log_hyp_290 e).trans h_le_hyp_2594, matrix_linear_le_lem_662, ?_, matrix_linear_exists_lem_288, by linarith only [h_le_hyp_10836, h_log_le_hyp_276, h_le_hyp_3474],
      by linarith only [h_step_hyp_28054, h_log_le_hyp_276, h_le_hyp_3474], hw'⟩
    rw [h_mvpoly_poly_hyp_20]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero polynomial_rings_exists_lem_126 h_step_hyp_17044)) hz

end ExplicitBounds.Curves
