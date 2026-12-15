module

public import Proofs.ArtinGalois.ArtinGaloisGaussNs2GaussMvpolyPolyCoeff

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.ArtinGaloisNs54

open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Arithmetic2.ArtinGaloisNs1256 MatrixLinearNs158 ArtinGaloisGaussNs2

public theorem artin_galois_eq_lem_7188 : ArtinGaloisGaussNs2 := by
  intro G hG hT E s F Y κ _ x hτ hκ h_eq_hyp_1120 h_step_hyp_11026 hF hx
  classical
  obtain ⟨⟨⟨-, h_step_hyp_56674, -, -, h_step_hyp_23118, h_step_hyp_60506, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, h_step_hyp_36616⟩ := hT
  have hbv : (mvpolyPolyDef_62 s F Y hτ h_eq_hyp_1120 h_step_hyp_11026 hF).artinGaloisDef_538 = mvpolyPolyDef_822 E := artin_galois_lt_lem_812 hτ h_eq_hyp_1120 h_step_hyp_11026 hF
  have h_step_hyp_45388 : (mvpolyPolyDef_62 s F Y hτ h_eq_hyp_1120 h_step_hyp_11026 hF).artinGaloisDef_148 = Y := deriv_nat_deg_eq_lem_8 hτ h_eq_hyp_1120 h_step_hyp_11026 hF
  have hdisc := deriv_nat_deg_eq_lem_2 hτ h_eq_hyp_1120 h_step_hyp_11026 hF
  set Res := F.resultant F.derivative F.natDegree (F.natDegree - 1)
  have hms : (F.map (mvpolyPolyDef_440 E)).natDegree ≤ s := Polynomial.natDegree_map_le.trans h_step_hyp_11026.1
  have hindep : AlgebraicIndependent ℚ (mvpolyPolyDef_822 E) := E.indep.comp _ (equivFin E.τ).symm.injective
  have h_ne_zero_hyp_904 : Res ≠ 0 := fun h => (mvpolyPolyDef_62 s F Y hτ h_eq_hyp_1120 h_step_hyp_11026 hF).polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 (by rw [hdisc, h]; exact map_zero _)
  have h_step_hyp_36754 : aeval (mvpolyPolyDef_822 E) (map (algebraMap ℤ ℚ) (mvpolyPolyDef_440 E Res)) = aeval E.y Res := by
    rw [aeval_map_algebraMap, artin_galois_eq_of_mvpoly_poly_lem_226]
  have hRK : aeval E.y Res ≠ 0 := by
    rw [← h_step_hyp_36754]
    intro h
    apply h_ne_zero_hyp_904
    have h0 : map (algebraMap ℤ ℚ) (mvpolyPolyDef_440 E Res) = 0 := hindep (by rw [h, map_zero])
    have h1 : mvpolyPolyDef_440 E Res = 0 :=
      MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
    rw [← mvpoly_poly_eq_lem_668 Res, h1, map_zero]
  have hg : (s + 1) ≤ G s := hG.core_arithmetic_le_lem_36 s
  have fin : ∀ {k y : ℕ}, k ≤ 39 → y ≤ G^[k] (s + 1) → y ≤ G^[40] s := fun hk hy =>
    hy.trans ((hG.core_arithmetic_le_lem_2330 hk hg).trans (le_of_eq (Function.iterate_succ_apply G 39 s).symm))
  have core_arithmetic_eq_lem_7168 : 1 ≤ G^[1] (s + 1) := (show 1 ≤ (s + 1) by omega).trans (hG.core_arithmetic_le_lem_262 1 (s + 1))
  have h2g : 2 * (s + 1) + 1 ≤ G^[2] (s + 1) := by
    have a1 : (s + 1) + (s + 1) ≤ G^[1] (s + 1) := hG.log_le_lem_14 (i := 0) le_rfl le_rfl
    have a2 : (s + 1) + (s + 1) + 1 ≤ G^[2] (s + 1) := hG.log_le_lem_14 (i := 1) a1 core_arithmetic_eq_lem_7168
    omega
  have hg1 : G (2 * (s + 1) + 1) ≤ G^[3] (s + 1) := hG.abelian_heights_le_lem_2 h2g
  have hg2 : G (G (G (2 * (s + 1) + 1))) ≤ G^[5] (s + 1) := hG.abelian_heights_le_lem_2 (hG.abelian_heights_le_lem_2 hg1)
  have h_le_hyp_14766 : (s + 1) ≤ G (2 * (s + 1) + 1) := (show (s + 1) ≤ 2 * (s + 1) + 1 by omega).trans (hG.core_arithmetic_le_lem_36 _).le
  have h_dvd_hyp_98 : 8 * (s + 1) ^ 2 ≤ G^[3] (s + 1) := by
    have hsq : (s + 1) ^ 2 ≤ G^[2] (s + 1) := by rw [sq]; exact hG.up (hG.tensor_liouville_le_lem_8 (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.tensor_liouville_le_lem_8 (le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 (s + 1)) : 8 ≤ G^[2] (s + 1)) hsq
  have h_step_hyp_15316 : E.ConvexMeasureNs1988 (s + 1) (mvpolyPolyDef_822 E) :=
    ⟨hτ.trans (Nat.le_succ s), by rw [Fintype.card_fin]; exact hτ.trans (Nat.le_succ s),
      fun k => artin_galois_prop_lem_278 (show 1 ≤ s + 1 by omega) (mvpoly_poly_ne_lem_8 E.y _)⟩
  have hxi : ∀ l, IsIntegral (matrixLinearDef_1596 (mvpolyPolyDef_822 E)) (x l) := fun l => by
    have h := (mvpolyPolyDef_62 s F Y hτ h_eq_hyp_1120 h_step_hyp_11026 hF).artin_galois_prop_lem_954 (hx l).2.1
    rwa [hbv] at h
  obtain ⟨WittSubspaceWeightNs10, CoreArithmeticNs1616, hN1, h_step_hyp_46924, val_fld_3716⟩ := mvpoly_poly_exists_of_card_lem hG hInt h_step_hyp_23118 E (s + 1) (card E.τ) (mvpolyPolyDef_822 E) h_step_hyp_15316 x
    (hκ.trans (Nat.le_succ s)) (fun l => artin_galois_prop_lem_278 (Nat.le_succ s) (hx l).2.2)
    (fun l => artin_galois_prop_lem_230 _ (hxi l))
  have h_step_hyp_46074 : ∀ l, ∃ c : Fin (F.map (mvpolyPolyDef_440 E)).natDegree → MvPolynomial (Fin (card E.τ)) ℚ,
      aeval E.y Res * x l = ∑ j, aeval (mvpolyPolyDef_822 E) (c j) * Y ^ (j : ℕ) := fun l => by
    obtain ⟨c, hc⟩ := mvpoly_poly_nat_deg_eq_lem_24 (mvpolyPolyDef_62 s F Y hτ h_eq_hyp_1120 h_step_hyp_11026 hF) ⟨x l, (hx l).1⟩
      ((mvpolyPolyDef_62 s F Y hτ h_eq_hyp_1120 h_step_hyp_11026 hF).artin_galois_prop_lem_954 (hx l).2.1)
    rw [hbv, h_step_hyp_45388, hdisc] at hc
    exact ⟨c, by rw [← h_step_hyp_36754]; exact hc⟩
  choose c hc using h_step_hyp_46074
  have h_step_hyp_32108 : AlgOfSize (2 * s + 1) E.y Y := polynomial_rings_prop_of_mvpoly_poly_lem_732 E.y F h_eq_hyp_1120 h_step_hyp_11026 ((hF F).mpr dvd_rfl)
  have h_step_hyp_12070 : ∀ j : Fin (F.map (mvpolyPolyDef_440 E)).natDegree, AlgOfSize (G (2 * s + 1)) E.y (Y ^ (j : ℕ)) := fun j => by
    have hq : QuotOfSize (2 * s + 1) (fun _ : Unit => Y) (Y ^ (j : ℕ)) := by
      refine ⟨X () ^ (j : ℕ), 1, mvpoly_poly_le_lem_296 (by have := j.2; omega) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 ()) _), ?_,
        by simp, by simp⟩
      rw [← C_1]; exact mvpoly_poly_tot_deg_le_lem_60 1 Nat.one_le_two_pow
    exact (h_step_hyp_56674 E (2 * s + 1) Unit).1 (fun _ => Y) _ (fun _ => h_step_hyp_32108) hq
  have h_le_hyp_14300 : s + 1 ≤ G (2 * s + 1) := (show s + 1 ≤ 2 * s + 1 by omega).trans (hG.core_arithmetic_le_lem_36 _).le
  have hg1 : G (2 * s + 1) ≤ G^[3] (s + 1) := hG.abelian_heights_le_lem_2 (by omega)
  have hθ : E.ConvexMeasureNs1988 (G (2 * s + 1)) (fun j : Fin (F.map (mvpolyPolyDef_440 E)).natDegree => Y ^ (j : ℕ)) :=
    ⟨by omega, by rw [Fintype.card_fin]; omega, h_step_hyp_12070⟩
  have hy : E.ConvexMeasureNs1988 (G (2 * s + 1)) E.y :=
    ⟨by omega, by omega, fun i => artin_galois_prop_lem_278 (by omega) (mvpoly_poly_ne_lem_8 E.y i)⟩
  have hgen : gen (mvpolyPolyDef_822 E) = gen E.y := by
    show IntermediateField.adjoin ℚ (Set.range (E.y ∘ (equivFin E.τ).symm)) = _
    rw [(equivFin E.τ).symm.surjective.range_comp]
  have hmem : ∀ l, x l ∈ Submodule.span (gen E.y) (Set.range fun j : Fin (F.map (mvpolyPolyDef_440 E)).natDegree => Y ^ (j : ℕ)) := fun l => by
    have hx' : x l = ∑ j, (aeval E.y Res)⁻¹ * aeval (mvpolyPolyDef_822 E) (c l j) * Y ^ (j : ℕ) := by
      have h0 : x l = (aeval E.y Res)⁻¹ * (aeval E.y Res * x l) := by
        rw [← mul_assoc, inv_mul_cancel₀ hRK, one_mul]
      rw [h0, hc l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have core_arithmetic_prop_lem_2620 : (aeval E.y Res)⁻¹ * aeval (mvpolyPolyDef_822 E) (c l j) ∈ gen E.y := by
      rw [← hgen, ← h_step_hyp_36754]
      exact mul_mem (inv_mem (artin_galois_mem_of_mvpoly_poly_lem_112 _ _)) (artin_galois_mem_of_mvpoly_poly_lem_112 _ _)
    exact Submodule.smul_mem _ (⟨_, core_arithmetic_prop_lem_2620⟩ : gen E.y) (Submodule.subset_span ⟨j, rfl⟩)
  have matrix_linear_eq_lem_10524 := fun l => convex_measure_eq_of_zmod_lem_86 hG h_step_hyp_60506 h_step_hyp_23118 E (G (2 * s + 1)) _ Y (x l) hθ hy
    (artin_galois_prop_lem_278 (by omega) (hx l).2.2) (hmem l)
  choose a p q hxa hpq using matrix_linear_eq_lem_10524
  have hden : ∀ l j, ∃ core_arithmetic_le_lem_4224 : ℕ, core_arithmetic_le_lem_4224 ≠ 0 ∧ ∃ submoduleDef_248 : MvPolynomial (Fin (card E.τ)) ℤ,
      map (algebraMap ℤ ℚ) submoduleDef_248 = (core_arithmetic_le_lem_4224 : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => mvpoly_poly_eq_lem_442 _
  choose core_arithmetic_le_lem_4224 hnc submoduleDef_248 hcz using hden
  have h_step_hyp_53244 : ∀ l j, aeval (mvpolyPolyDef_822 E) (submoduleDef_248 l j) = core_arithmetic_le_lem_4224 l j * aeval (mvpolyPolyDef_822 E) (c l j) := fun l j => by
    rw [← aeval_map_algebraMap ℚ, hcz, map_mul, map_natCast]
  have huniq : ∀ l j, aeval E.y Res * a l j = aeval (mvpolyPolyDef_822 E) (c l j) := by
    intro l
    have h := artin_galois_eq_zero_of_mvpoly_poly_lem_30 (mvpolyPolyDef_822 E) (F.map (mvpolyPolyDef_440 E)) (h_eq_hyp_1120.map _) Y (artin_galois_iff_of_mvpoly_poly_lem_24 hF)
      (fun j => aeval E.y Res * a l j - aeval (mvpolyPolyDef_822 E) (c l j))
      (fun j => C ((core_arithmetic_le_lem_4224 l j : ℕ) : ℤ) * (mvpolyPolyDef_440 E Res * mvpolyPolyDef_440 E (p l j)) - mvpolyPolyDef_440 E (q l j) * submoduleDef_248 l j)
      (fun j => C ((core_arithmetic_le_lem_4224 l j : ℕ) : ℤ) * mvpolyPolyDef_440 E (q l j))
      (fun j => by
        rw [map_mul, aeval_C, artin_galois_eq_of_mvpoly_poly_lem_226]
        exact mul_ne_zero (by simpa using hnc l j) (hpq l j).2.2.2.1)
      (fun j => by
        have e1 : aeval (mvpolyPolyDef_822 E) (C ((core_arithmetic_le_lem_4224 l j : ℕ) : ℤ) * mvpolyPolyDef_440 E (q l j)) = (core_arithmetic_le_lem_4224 l j : E.K) * aeval E.y (q l j) := by
          rw [map_mul, aeval_C, artin_galois_eq_of_mvpoly_poly_lem_226]; simp
        have e2 : aeval (mvpolyPolyDef_822 E) (C ((core_arithmetic_le_lem_4224 l j : ℕ) : ℤ) * (mvpolyPolyDef_440 E Res * mvpolyPolyDef_440 E (p l j)) - mvpolyPolyDef_440 E (q l j) * submoduleDef_248 l j) =
            (core_arithmetic_le_lem_4224 l j : E.K) * (aeval E.y Res * aeval E.y (p l j)) -
              aeval E.y (q l j) * ((core_arithmetic_le_lem_4224 l j : E.K) * aeval (mvpolyPolyDef_822 E) (c l j)) := by
          rw [map_sub, map_mul, map_mul, map_mul, aeval_C, artin_galois_eq_of_mvpoly_poly_lem_226, artin_galois_eq_of_mvpoly_poly_lem_226, artin_galois_eq_of_mvpoly_poly_lem_226, h_step_hyp_53244]
          simp
        rw [e1, e2, ← (hpq l j).2.2.2.2]
        ring)
      (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hc l, show ∑ j, aeval E.y Res * a l j * Y ^ (j : ℕ) = aeval E.y Res * ∑ j, a l j * Y ^ (j : ℕ) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, ← hxa l, sub_self])
    exact fun j => sub_eq_zero.mp (h j)
  have hrel : ∀ l j, map (algebraMap ℤ ℚ) (mvpolyPolyDef_440 E (q l j)) * c l j =
      map (algebraMap ℤ ℚ) (mvpolyPolyDef_440 E Res * mvpolyPolyDef_440 E (p l j)) := fun l j => hindep (by
    simp only [map_mul, aeval_map_algebraMap, artin_galois_eq_of_mvpoly_poly_lem_226, ← huniq l j, ← (hpq l j).2.2.2.2]
    ring)
  have h_step_hyp_43754 : ∀ l j, ∃ h_mvpoly_poly_hyp_70 : ℕ, 0 < h_mvpoly_poly_hyp_70 ∧ h_mvpoly_poly_hyp_70 ≤ 2 ^ G (G (G (2 * s + 1))) ∧
      ∃ d : MvPolynomial (Fin (card E.τ)) ℤ, map (algebraMap ℤ ℚ) d = (h_mvpoly_poly_hyp_70 : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => by
      have h_step_hyp_23164 : mvpolyPolyDef_440 E (q l j) ≠ 0 := fun h => (hpq l j).2.2.2.1 (by rw [← artin_galois_eq_of_mvpoly_poly_lem_226, h, map_zero])
      obtain ⟨m0, hm0⟩ := exists_coeff_ne_zero h_step_hyp_23164
      obtain ⟨h_mvpoly_poly_hyp_70, h_eq_hyp_3440, h_step_hyp_61390, d, hd⟩ := mvpoly_poly_eq_lem_2212 _ _ (c l j) (hrel l j) hm0
      refine ⟨h_mvpoly_poly_hyp_70, h_eq_hyp_3440, h_step_hyp_61390.trans ?_, d, hd⟩
      exact (Finset.single_le_sum (fun a _ => Nat.zero_le _) (mem_support_iff.mpr hm0)).trans
        (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hpq l j).2.2.1).2
  choose ArtinGaloisNs452 h_le_hyp_4490 h_step_hyp_7850 d hd using h_step_hyp_43754
  set N2 : ℕ := ∏ t : κ × Fin (F.map (mvpolyPolyDef_440 E)).natDegree, ArtinGaloisNs452 t.1 t.2 with hN2
  have h_lt_hyp_1942 : 0 < N2 := Finset.prod_pos fun t _ => h_le_hyp_4490 t.1 t.2
  set CoreArithmeticNs286 : κ → Fin (F.map (mvpolyPolyDef_440 E)).natDegree → ℕ := fun l j => ∏ t ∈ Finset.univ.erase (l, j), ArtinGaloisNs452 t.1 t.2
  have h_step_hyp_42760 : ∀ l j, N2 = ArtinGaloisNs452 l j * CoreArithmeticNs286 l j := fun l j =>
    (Finset.mul_prod_erase _ (fun t : κ × Fin (F.map (mvpolyPolyDef_440 E)).natDegree => ArtinGaloisNs452 t.1 t.2) (Finset.mem_univ (l, j))).symm
  set D : κ → Fin (F.map (mvpolyPolyDef_440 E)).natDegree → MvPolynomial (Fin (card E.τ)) ℤ := fun l j => C ((WittSubspaceWeightNs10 * CoreArithmeticNs286 l j : ℕ) : ℤ) * d l j with hD
  have h_det_mem_hyp : ∀ l j, aeval (mvpolyPolyDef_822 E) (d l j) = ArtinGaloisNs452 l j * aeval (mvpolyPolyDef_822 E) (c l j) := fun l j =>
    artin_galois_eq_of_mvpoly_poly_lem_382 _ (hd l j)
  have h_ne_zero_hyp_1494 : ∀ l j, aeval E.y (mvpolyPolyDef_918 E (D l j)) = ((WittSubspaceWeightNs10 * N2 : ℕ) : E.K) * aeval (mvpolyPolyDef_822 E) (c l j) := fun l j => by
    have e1 : aeval (mvpolyPolyDef_822 E) (D l j) = ((WittSubspaceWeightNs10 * CoreArithmeticNs286 l j : ℕ) : E.K) * aeval (mvpolyPolyDef_822 E) (d l j) := by
      simp only [hD]
      rw [map_mul, aeval_C]
      simp
    rw [mvpoly_poly_eq_lem_1422, e1, h_det_mem_hyp, h_step_hyp_42760 l j]
    push_cast
    ring
  have h_eq_hyp_562 : WittSubspaceWeightNs10 ≤ G^[9] (s + 1) := h_step_hyp_46924
  have h_le_hyp_12948 : ∀ l j, ArtinGaloisNs452 l j ≤ G^[6] (s + 1) := fun l j =>
    (h_step_hyp_7850 l j).trans (hG.core_arithmetic_le_lem_770 (hG.abelian_heights_le_lem_2 (hG.abelian_heights_le_lem_2 hg1)))
  have h_step_hyp_21098 : card (κ × Fin (F.map (mvpolyPolyDef_440 E)).natDegree) ≤ G^[6] (s + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.tensor_liouville_le_lem_8 (i := 0) (show card κ ≤ s + 1 by omega) (show (F.map (mvpolyPolyDef_440 E)).natDegree ≤ s + 1 by omega))
      (by norm_num)
  have h_lt_hyp_1612 : 0 < G^[6] (s + 1) := lt_of_lt_of_le (Nat.succ_pos s) (hG.core_arithmetic_le_lem_262 6 _)
  have h_le_hyp_14034 : N2 ≤ G^[7] (s + 1) := by
    have h1 : N2 ≤ G^[6] (s + 1) ^ card (κ × Fin (F.map (mvpolyPolyDef_440 E)).natDegree) := by
      rw [hN2]
      have := Finset.prod_le_pow_card Finset.univ (fun t : κ × Fin (F.map (mvpolyPolyDef_440 E)).natDegree => ArtinGaloisNs452 t.1 t.2) (G^[6] (s + 1))
        fun t _ => h_le_hyp_12948 t.1 t.2
      simpa using this
    exact h1.trans ((Nat.pow_le_pow_right h_lt_hyp_1612 h_step_hyp_21098).trans (hG.artin_galois_le_of_nat_deg_lem le_rfl le_rfl))
  have hN : WittSubspaceWeightNs10 * N2 ≤ G^[10] (s + 1) := hG.tensor_liouville_le_lem_8 h_eq_hyp_562 (hG.up h_le_hyp_14034 (by norm_num))
  have h_exp_hyp_102 : WittSubspaceWeightNs10 * N2 ≤ 2 ^ G^[10] (s + 1) := hN.trans Nat.lt_two_pow_self.le
  have h_step_hyp_27244 : Bounded2 (8 * (s + 1) ^ 2) Res := by
    have h := (mvpolyPolyDef_62 s F Y hτ h_eq_hyp_1120 h_step_hyp_11026 hF).nat_deg_le_lem_74
    rw [hdisc] at h
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_1020 (equivFin E.τ).symm h
    rwa [show rename (equivFin E.τ).symm (mvpolyPolyDef_440 E Res) = Res from mvpoly_poly_eq_lem_668 Res] at h2
  have h_step_hyp_52604 : ∀ l j, Bounded2 (G^[14] (s + 1)) (mvpolyPolyDef_918 E (D l j)) := fun l j => by
    have h_step_hyp_24618 : Bounded2 (G^[5] (s + 1)) (p l j) := mvpoly_poly_le_lem_296 (hG.abelian_heights_le_lem_2 (hG.abelian_heights_le_lem_2 hg1)) (hpq l j).2.1
    have h_step_hyp_45578 : Bounded2 (G^[5] (s + 1)) (q l j) := mvpoly_poly_le_lem_296 (hG.abelian_heights_le_lem_2 (hG.abelian_heights_le_lem_2 hg1)) (hpq l j).2.2.1
    have h_step_hyp_15194 : Bounded2 (G^[12] (s + 1)) (C ((WittSubspaceWeightNs10 * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      have h1 : Bounded2 (G^[10] (s + 1)) (C ((WittSubspaceWeightNs10 * N2 : ℕ) : ℤ) : MvPolynomial E.τ ℤ) :=
        mvpoly_poly_tot_deg_le_lem_60 _ (by rw [Int.natAbs_natCast]; exact h_exp_hyp_102)
      have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_300 h1 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_step_hyp_27244 h_step_hyp_24618)
      refine mvpoly_poly_le_lem_296 ?_ h2
      have e1 : 8 * (s + 1) ^ 2 + G^[5] (s + 1) ≤ G^[11] (s + 1) :=
        hG.log_le_lem_14 (hG.up h_dvd_hyp_98 (by norm_num)) (hG.up le_rfl (by norm_num))
      exact hG.log_le_lem_14 (hG.up le_rfl (by norm_num)) e1
    have core_arithmetic_eq_lem_15176 : aeval E.y (q l j) * aeval E.y (mvpolyPolyDef_918 E (D l j)) =
        aeval E.y (C ((WittSubspaceWeightNs10 * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      rw [h_ne_zero_hyp_1494, map_mul, map_mul, aeval_C, ← huniq l j, ← (hpq l j).2.2.2.2]
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      ring
    have hquot : QuotOfSize (G^[12] (s + 1)) E.y (aeval E.y (mvpolyPolyDef_918 E (D l j))) :=
      ⟨_, _, h_step_hyp_15194, mvpoly_poly_le_lem_296 (hG.up le_rfl (by norm_num)) h_step_hyp_45578, (hpq l j).2.2.2.1, core_arithmetic_eq_lem_15176⟩
    have log_height_finrank_log_le_lem_8 := (h_step_hyp_56674 E (G^[12] (s + 1)) E.τ).1 E.y _
      (fun i => artin_galois_prop_lem_278 ((show 1 ≤ s + 1 by omega).trans (hG.core_arithmetic_le_lem_262 12 _)) (mvpoly_poly_ne_lem_8 E.y i)) hquot
    have hb := h_step_hyp_36616 E (G (G^[12] (s + 1))) (mvpolyPolyDef_918 E (D l j))
      (hτ.trans ((Nat.le_succ s).trans ((hG.core_arithmetic_le_lem_262 12 _).trans (hG.core_arithmetic_le_lem_36 _).le))) log_height_finrank_log_le_lem_8
    rwa [← Function.iterate_succ_apply' G 12, ← Function.iterate_succ_apply' G 13] at hb
  refine ⟨WittSubspaceWeightNs10 * N2, fun l => ∑ j, Polynomial.C (mvpolyPolyDef_918 E (D l j)) * Polynomial.X ^ (j : ℕ),
    fun l => ((CoreArithmeticNs1616 l).scaleRoots (C (N2 : ℤ))).map (mvpolyPolyDef_918 E), Nat.mul_pos hN1 h_lt_hyp_1942, fin (k := 10) (by norm_num) hN,
    h_ne_zero_hyp_904, fun l => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact artin_galois_prop_of_mvpoly_poly_lem_438 (fin (k := 14) (by norm_num) le_rfl) (poly_sum_prop_of_mvpoly_lem_8 _ (h_step_hyp_52604 l)
      (hms.trans ((Nat.le_succ s).trans (hG.core_arithmetic_le_lem_262 14 _))))
  · have hn : ∀ k ≤ (CoreArithmeticNs1616 l).natDegree, N2 ^ k ≤ 2 ^ G^[10] (s + 1) := fun k hk =>
      ((Nat.pow_le_pow_right h_lt_hyp_1942 (hk.trans (val_fld_3716 l).2.1.1)).trans
        ((Nat.pow_le_pow_left (h_le_hyp_14034.trans (hG.up le_rfl (by norm_num))) _).trans
          (hG.artin_galois_le_of_nat_deg_lem le_rfl le_rfl))).trans Nat.lt_two_pow_self.le
    have mvpoly_poly_supp_mem_lem_114 := artin_galois_prop_of_mvpoly_poly_lem_396 (CoreArithmeticNs1616 l) N2 (val_fld_3716 l).2.1 hn
    have hle : G^[9] (s + 1) + G^[10] (s + 1) ≤ G^[40] s :=
      fin (k := 11) (by norm_num) (hG.log_le_lem_14 (hG.up le_rfl (by norm_num)) le_rfl)
    exact artin_galois_prop_of_mvpoly_poly_lem_438 hle (artin_galois_prop_of_mvpoly_poly_lem_376 _ mvpoly_poly_supp_mem_lem_114)
  · exact ((Polynomial.monic_scaleRoots_iff _).mpr (val_fld_3716 l).1).map _
  · simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h_ne_zero_hyp_1494]
    rw [mul_assoc, hc l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [artin_galois_eq_of_mvpoly_poly_lem_58]
    have h := Polynomial.scaleRoots_eval₂_eq_zero (aeval (mvpolyPolyDef_822 E)).toRingHom (s := C (N2 : ℤ)) (val_fld_3716 l).2.2
    have e : ((WittSubspaceWeightNs10 * N2 : ℕ) : E.K) * x l = (aeval (mvpolyPolyDef_822 E)).toRingHom (C (N2 : ℤ)) * ((WittSubspaceWeightNs10 : E.K) * x l) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [show (algebraMap ℤ E.K) (N2 : ℤ) = (N2 : E.K) by simp]
      push_cast
      ring
    rw [e]
    exact h

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.ArtinGaloisNs54
