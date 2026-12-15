import Proofs.CombinatoricsGraph.CurvesCombinatoricsGraph424
import Proofs.CombinatoricsGraph.ExplicitBoundsMono

noncomputable section

namespace ExplicitBounds.Curves

open NumberField Polynomial Module PlacedTensorLiouville Arithmetic2 Arithmetic2.D PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def abelianHeightsDef_626 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section

variable {F : Type} [Field F] [NumberField F]

private theorem card_supp_le_of_mvpoly_poly_lem_44 {R : Type} [CommSemiring R]
    {P : MvPolynomial (Fin 2) R} {D : ℕ} (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have IsPolyCoeffNatDegLePred6 : ∀ m ∈ P.support, m 0 + m 1 = D := fun m hm => by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hP (MvPolynomial.mem_support_iff.1 hm)
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) (fun m hm => ?_) fun m hm m' hm' h => ?_
        · simp only [Finset.coe_range, Set.mem_Iio]
          have := IsPolyCoeffNatDegLePred6 m hm
          omega
        · have h1 := IsPolyCoeffNatDegLePred6 m hm
          have h2 := IsPolyCoeffNatDegLePred6 m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem witt_subspace_ne_zero_of_witt_prime_lem {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)) (u : 𝓞 F) (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) :
    wittPrimeDef_8 (σ u) ≠ 0 := by
  intro h0
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := matrix_linear_dvd_lem_76 u
  have h1 := congrArg (wittPrimeDef_8.comp σ) core_arithmetic_eq_lem_15176
  simp only [RingHom.comp_apply, map_intCast, map_mul, h0, zero_mul] at h1
  exact hp ((CharP.intCast_eq_zero_iff (AlgClosureLoc6 p) p _).1 h1)

private theorem mvpoly_poly_prop_lem_398 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyStruct242 a N G) (φ : R →+* S) :
    MvpolyPolyStruct242 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  natDegree_eq := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  prop_fld_1454 i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.prop_fld_1454 i hi).map φ

private theorem mvpoly_poly_eq_lem_1212 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (q : Fin 2) :
    mvpolyPolyMvpolyDef_274 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (mvpolyPolyMvpolyDef_274 G m0
        q) := by
  fin_cases q
  · simp only [mvpolyPolyMvpolyDef_274, mvpolyPolyMvpolyDef_114, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [mvpolyPolyMvpolyDef_274]

private theorem mvpoly_poly_log_le_lem_2 {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ}
    (hP : P.IsHomogeneous D) (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B)
    (g : Fin 2 → 𝓞 F) (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤
      Real.log (D + 1) + B + D * L := by
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have h_le_hyp_4022 : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have h_abs_hyp_36 : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have IsPolyCoeffNatDegLePred6 : m 0 + m 1 = D := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hP (MvPolynomial.mem_support_iff.1 hm)
    have h_ideal_mem_hyp_64 : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => mvpoly_poly_log_le_lem_4 (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← IsPolyCoeffNatDegLePred6, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (mvpoly_poly_log_le_lem_4 (hB m))
      ((house_mul_le _ _).trans ?_) (house_nonneg _) (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (h_ideal_mem_hyp_64 0) _)
      (pow_le_pow_left₀ (house_nonneg _) (h_ideal_mem_hyp_64 1) _) (pow_nonneg (house_nonneg _) _) (by positivity)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤
      (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    rw [MvPolynomial.eval_eq']
    refine (card_sum_le_lem_114 _ _ h_abs_hyp_36).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_supp_le_of_mvpoly_poly_lem_44 hP)
      (by positivity)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp h_le_hyp_4022)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) :=
        Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end

theorem mvpoly_poly_finrank_ne_zero_lem_4 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ
      → 0 ≤ L → E₃ ≠ 0 →
      MvpolyPolyStruct242 a N ArtinGaloisNs1534 → (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
        L →
      m0 ≠ 0 → z 0 ≠ 0 →
      MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative
        (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
      (∀ q, MvPolynomial.eval z (mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 q) = 0) →
      ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ Arithmetic2.artinGaloisDef E ≤ Arithmetic2.artinGaloisDef E₃ + (abelianHeightsDef_626 combinatoricsGraphDef_424) a N d * (1
          + Λ) + 2 *
        d * (a * N ^ 2 + 1) * L ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ E →
          MvpolyPolyStruct242 a N (ArtinGaloisNs1534.map (MvPolynomial.map σ)) ∧
          MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (derivative (wittMvpolyDef_10 σ ArtinGaloisNs1534))) ≠ 0 ∧
          MvPolynomial.eval ![wittPrimeDef_8 (σ (z 0)), wittPrimeDef_8 (σ (z 2))] (tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534)
              (derivative
            (wittMvpolyDef_10 σ ArtinGaloisNs1534))) ≠ 0 ∧
          wittPrimeDef_8 (σ (z 0)) ≠ 0 ∧ wittPrimeDef_8 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (mvpolyPolyMvpolyDef_274 (ArtinGaloisNs1534.map (MvPolynomial.map σ)) (σ m0) q) = 0
            := by
  intro a N d F _ _ hd ArtinGaloisNs1534 m0 z E₃ Λ L hΛ hL val_fld_2138 h_step_hyp_46990 polyCoeffSumDef_2 abs_eq_lem_1044 h_step_hyp_21172 hz2 hm0 hx0 matrix_linear_le_lem_662 hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := mvpolyPolyMvpolyDef_158 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have h_step_hyp_16332 : tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (MvpolyPolyStruct116 _ _ _ ArtinGaloisNs1534 _ h_step_hyp_46990.monic).symm
  have hRh : R.IsHomogeneous D := .of_map hinj
    (h_step_hyp_16332 ▸ deriv_prop_lem_34 (combinatorics_graph_prop_of_mvpoly_poly_lem_34 h_step_hyp_46990))
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative ArtinGaloisNs1534).coeff i).coeff m : 𝓞 F) : F))) ≤
      Λ + N := by
    intro i m
    rw [mvpoly_poly_deriv_eq_lem_280, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have convexMeasureDef_912 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      rw [show ((((i : 𝓞 F) + 1) * (ArtinGaloisNs1534.coeff (i + 1)).coeff m : 𝓞 F) : F) =
        (((i : 𝓞 F) + 1 : 𝓞 F) : F) * (((ArtinGaloisNs1534.coeff (i + 1)).coeff m : 𝓞 F) : F) by norm_cast]
      linarith [log_le_lem_238 (((i : 𝓞            F) + 1 : 𝓞 F) : F)
        (((ArtinGaloisNs1534.coeff (i + 1)).coeff m : 𝓞 F) : F),
        log_le_lem_1190                             (F := F) i, polyCoeffSumDef_2 (i + 1) m]
    · have h0 : ArtinGaloisNs1534.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [h_step_hyp_46990.natDegree_eq]; omega)
      rw [h0, (by simp : (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff m = 0), mul_zero,
        log_eq_zero_lem_18]
      positivity
  have h_step_hyp_15036 : ∀ i, ((derivative ArtinGaloisNs1534).coeff i).totalDegree ≤ a * N := by
    intro i
    by_cases h0 : (derivative ArtinGaloisNs1534).coeff i = 0
    · simp [h0]
    · rw [(deriv_coeff_prop_of_mvpoly_poly_lem h_step_hyp_46990 i).totalDegree h0]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤
      combinatoricsGraphDef_424 a N d * (1 + (Λ + N)) :=
    mvpoly_poly_finrank_le_lem_4 a N d F hd ArtinGaloisNs1534 (derivative ArtinGaloisNs1534) (Λ + N) (by positivity) h_step_hyp_46990
      ((natDegree_derivative_le _).trans (by rw [h_step_hyp_46990.natDegree_eq]; omega)) h_step_hyp_15036
      (fun i m => (polyCoeffSumDef_2 i m).trans (by linarith)) hH
  set r1 := MvPolynomial.eval ![0, 1] R
  set r2 := MvPolynomial.eval ![z 0, z 2] R
  have h_step_hyp_30842 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (algebraMap (𝓞 F) F ∘ g)
      (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) =
      algebraMap (𝓞 F) F (MvPolynomial.eval g R) := fun g => by rw [h_step_hyp_16332, MvPolynomial.map_eval]
  have h_ne_zero_hyp_1056 : r1 ≠ 0 := fun h => matrix_linear_le_lem_662 <| by
    rw [show ![(0 : F), 1] = algebraMap (𝓞 F) F ∘ ![0, 1] by ext i; fin_cases i <;> simp, h_step_hyp_30842]
    exact (map_eq_zero_iff _ hinj).2 h
  have h_ne_zero_hyp_1512 : r2 ≠ 0 := fun h => hxz <| by
    rw [show ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] = algebraMap (𝓞 F) F ∘ ![z 0, z 2] by
      ext i; fin_cases i <;> rfl, h_step_hyp_30842]
    exact (map_eq_zero_iff _ hinj).2 h
  set E := E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
    (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) with hE
  refine ⟨E, ?_, dvd_mul_right _ _, ?_, ?_⟩
  · simp only [hE, mul_ne_zero_iff, Algebra.norm_ne_zero_iff]
    exact ⟨val_fld_2138, hx0, hm0, h_ne_zero_hyp_1056, h_ne_zero_hyp_1512⟩
  ·
    have hnorm : ∀ u : 𝓞 F, Arithmetic2.artinGaloisDef (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) :=
      fun u => hd ▸ finrank_le_lem_196 u
    have linear_recurrence_eq_lem_228 := mvpoly_poly_log_le_lem_2 hRh hB ![0, 1] (L := 0) fun i => by
      fin_cases i <;> simp [witt_subspace_eq_zero_lem_18, witt_subspace_le_lem_220]
    have linear_recurrence_eq_lem_836 := mvpoly_poly_log_le_lem_2 hRh hB ![z 0, z 2] fun i => by fin_cases i <;> assumption
    have h_log_abs_le_hyp_14 : Real.log ((D : ℝ) + 1) ≤ D := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)]
    have h_prod_le_hyp_10 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        calc D ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ combinatoricsGraphDef_424 a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsplit : Arithmetic2.artinGaloisDef E ≤ Arithmetic2.artinGaloisDef E₃ + (Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z 0)) + (Arithmetic2.artinGaloisDef (Algebra.norm
        ℤ m0) +
        (Arithmetic2.artinGaloisDef (Algebra.norm ℤ r1) + Arithmetic2.artinGaloisDef (Algebra.norm ℤ r2)))) := by
      linarith [log_abs_le_lem_188 E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
        (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), log_abs_le_lem_188 (Algebra.norm ℤ (z 0))
        (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)),
        log_abs_le_lem_188 (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2),
        log_abs_le_lem_188 (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)]
    have h_eq_hyp_3754 : ((abelianHeightsDef_626 combinatoricsGraphDef_424 a N d : ℕ) : ℝ) =
        d * (1 + 4 * D + 2 * (combinatoricsGraphDef_424 a N d * (N + 1))) := by
      simp only [abelianHeightsDef_626, hD]
      push_cast
      ring
    rw [h_eq_hyp_3754]
    have g1 := mul_le_mul_of_nonneg_left h_step_hyp_21172 core_arithmetic_exists_lem_828
    have g2 := mul_le_mul_of_nonneg_left abs_eq_lem_1044 core_arithmetic_exists_lem_828
    have coreArithmeticDef_2204 := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_228 core_arithmetic_exists_lem_828
    have artin_galois_eq_lem_10278 := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_836 core_arithmetic_exists_lem_828
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_prod_le_hyp_10 hL) core_arithmetic_exists_lem_828
    have s2 : (d : ℝ) * (combinatoricsGraphDef_424 a N d * (1 + (Λ + N))) ≤
        d * (combinatoricsGraphDef_424 a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) core_arithmetic_exists_lem_828
      nlinarith
    have t1 : 0 ≤ (d : ℝ) * D * Λ := by positivity
    have t2 : (d : ℝ) * Real.log (D + 1) ≤ d * D := mul_le_mul_of_nonneg_left h_log_abs_le_hyp_14 core_arithmetic_exists_lem_828
    have matrix_linear_le_lem_2088 : 0 ≤ (d : ℝ) * L := by positivity
    have matrix_linear_lt_lem_352 : 0 ≤ (d : ℝ) * (a * N ^ 2 * L) := by positivity
    have matrix_linear_eq_lem_12402 : 0 ≤ (d : ℝ) * D := by positivity
    linarith [hnorm (z 0), hnorm m0, hnorm r1, hnorm r2]
  · intro p _ σ h_step_hyp_49208
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣ E → wittPrimeDef_8 (σ u) ≠ 0 :=
      fun u hu => witt_subspace_ne_zero_of_witt_prime_lem σ u fun h => h_step_hyp_49208 (h.trans hu)
    have h_step_hyp_26672 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (wittPrimeDef_8.comp σ ∘ g)
        (tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (derivative (wittMvpolyDef_10 σ ArtinGaloisNs1534))) =
        wittPrimeDef_8.comp σ (MvPolynomial.eval g R) := by
      intro g
      rw [mvpoly_poly_eq_of_witt_lem, Polynomial.derivative_map]
      change MvPolynomial.eval _ (mvpolyPolyMvpolyDef_158 _ _) = _
      rw [← MvpolyPolyStruct116 _ _ _ ArtinGaloisNs1534 _ h_step_hyp_46990.monic, MvPolynomial.map_eval]
    have h_mem_hyp_2576 : Algebra.norm ℤ r1 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
    have h_prod_mem_hyp_12 : Algebra.norm ℤ r2 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
    refine ⟨mvpoly_poly_prop_lem_398 h_step_hyp_46990 σ, ?_, ?_, hnd _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
      hnd _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _), fun q => ?_⟩
    · rw [show ![(0 : AlgClosureLoc6 p), 1] = wittPrimeDef_8.comp σ ∘ ![0, 1]
        by ext i; fin_cases i <;> simp, h_step_hyp_26672]
      exact hnd r1 h_mem_hyp_2576
    · rw [show ![wittPrimeDef_8 (σ (z 0)), wittPrimeDef_8 (σ (z 2))] = wittPrimeDef_8.comp σ ∘ ![z 0, z
        2] by
        ext i; fin_cases i <;> rfl, h_step_hyp_26672]
      exact hnd r2 h_prod_mem_hyp_12
    · have h := MvPolynomial.map_eval σ z (mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 q)
      rw [hrel q, map_zero] at h
      rw [mvpoly_poly_eq_lem_1212]
      exact h.symm

end ExplicitBounds.Curves
