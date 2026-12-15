module
public import Proofs.ArtinGalois.CurveReductionArtinGalois2496
public import Proofs.ArtinGalois.CurveReductionArtinGaloisIff
public import Proofs.CoreArithmetic.CurveReductionCoprime28
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart9

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e) {J : ℝ}
  (he : X.CoreArithmeticNs26 J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem artin_galois_eq_lem_4474 : C.PrimeSpectrumCoprimeStruct (C.pair l).1 (C.pair l).2 hl := by
  classical
  obtain ⟨e', IsNatDegLePred24, h_step_hyp_42450, matrix_linear_eq_zero_lem_1192, hA, hB, h_step_hyp_23306⟩ := C.coreArithmeticDef_826 l hl
  have submoduleDef_132 := C.core_arithmetic_eq_of_log_prime_lem he hl (C.pair l).1 matrix_linear_eq_zero_lem_1192 hA
  have polynomialRingsDef_984 := C.core_arithmetic_eq_of_log_prime_lem he hl (C.pair l).2 matrix_linear_eq_zero_lem_1192 hB
  set A := (C.pair l).1
  set B := (C.pair l).2
  set R := (X.place l hl).reduction
  set n := s.σ.coreArithmeticDef_362
  set mvpoly_poly_tot_deg_le_lem_236 := matrixLinearDef_196 X.F X.x (X.place l hl).coord
  have h_dvd_hyp_70 : ∀ a, algebraMap X.K X.L (e a / mvpoly_poly_tot_deg_le_lem_236 ^ 4) ∈ R.W := fun a => by
    have hmem : e a ∈ submodulePrimeSpectrumDef l e := ⟨Pi.single a 1, fun b => by
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb], by simp [Pi.single_apply]⟩
    rw [he.prop_fld_2080 l hl] at hmem
    exact hmem.mem
  have hσ : ∀ c j, algebraMap X.K X.L (artinGaloisDef_1340 e (la c) j / mvpoly_poly_tot_deg_le_lem_236 ^ 4) ∈ R.W ∧
      R.combinatoricsGraphDef_30 (algebraMap X.K X.L (artinGaloisDef_1340 e (la c) j / mvpoly_poly_tot_deg_le_lem_236 ^ 4)) = artinGaloisDef_1340 e' (la c) j := fun c j => by
    have e1 : algebraMap X.K X.L (artinGaloisDef_1340 e (la c) j / mvpoly_poly_tot_deg_le_lem_236 ^ 4) =
        submoduleSumDef (fun a => algebraMap X.K X.L (e a / mvpoly_poly_tot_deg_le_lem_236 ^ 4)) (la c j) := by
      simp only [artinGaloisDef_1340, submoduleSumDef, Finset.sum_div, map_sum, mul_div_assoc, map_mul, map_natCast]
    obtain ⟨h1, h2⟩ := MatrixLinearNs112.artin_galois_mem_lem_1318 h_dvd_hyp_70 (la c j)
    refine ⟨e1 ▸ h1, ?_⟩
    rw [e1, h2]
    exact congrArg (fun f => submoduleSumDef f (la c j)) (funext fun a => (matrix_linear_eq_zero_lem_1192 a).symm)
  have h_ne_zero_hyp_1368 : artinGaloisDef_1340 e' (la A) 0 ≠ 0 := hA.matrix_linear_ne_zero_lem_18.1
  have abs_sum_le_lem_246 : R.artinGaloisDef_2 (algebraMap X.K X.L (artinGaloisDef_1340 e (la A) 0 / mvpoly_poly_tot_deg_le_lem_236 ^ 4)) = 1 :=
    MatrixLinearNs112.polynomial_rings_iff_of_val_lem_4.1 (by rw [(hσ A 0).2]; exact h_ne_zero_hyp_1368)
  have h_ne_zero_hyp_1456 : mvpoly_poly_tot_deg_le_lem_236 ≠ 0 := fun h => by
    rw [h, zero_pow (by norm_num), div_zero, map_zero, map_zero] at abs_sum_le_lem_246
    exact zero_ne_one abs_sum_le_lem_246
  have h_eq_hyp_4880 : ∀ j, algebraMap X.K X.L (C.artinGaloisDef_1590 A B j) =
      algebraMap X.K X.L (artinGaloisDef_1340 e (la B) j / mvpoly_poly_tot_deg_le_lem_236 ^ 4) / algebraMap X.K X.L (artinGaloisDef_1340 e (la A) 0 / mvpoly_poly_tot_deg_le_lem_236 ^ 4) :=
    fun j => by rw [← map_div₀, div_div_div_cancel_right₀ (pow_ne_zero 4 h_ne_zero_hyp_1456)]; rfl
  have log_height_finrank_le_lem_62 : ∀ j, algebraMap X.K X.L (C.artinGaloisDef_1590 A B j) ∈ R.W ∧
      R.combinatoricsGraphDef_30 (algebraMap X.K X.L (C.artinGaloisDef_1590 A B j)) = artinGaloisDef_1340 e' (la B) j / artinGaloisDef_1340 e' (la A) 0 :=
    fun j => by
      rw [h_eq_hyp_4880, ← (hσ B j).2, ← (hσ A 0).2]
      exact MatrixLinearNs112.artin_galois_mem_lem_960 (hσ B j).1 abs_sum_le_lem_246
  have h_step_hyp_868 : R.artinGaloisDef_2 (algebraMap X.K X.L (C.artinGaloisDef_1590 A B 0)) = 1 :=
    MatrixLinearNs112.polynomial_rings_iff_of_val_lem_4.1 (by rw [(log_height_finrank_le_lem_62 0).2]; exact div_ne_zero hB.matrix_linear_ne_zero_lem_18.1 h_ne_zero_hyp_1368)
  have h_eq_hyp_6104 : R.artinGaloisDef_2 (algebraMap X.K X.L (matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A) (C.artinGaloisDef_1550 B))) = 1 := by
    have ht : Transcendental X.F (C.artinGaloisDef_1550 A) := C.abs_eq_lem_746 (.inl A)
    rw [artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L ht]
    refine submoduleDef_132.isPrimitive.artin_galois_eq_lem_4206 polynomialRingsDef_984.isPrimitive.mem ?_
    rw [polynomialRingsDef_984.val_fld_3214]
    exact hB.IsMvpolyPolyExistsPred114
  have h_step_hyp_43754 := C.artin_galois_prop_lem_800 he hl
  have h_supp_le_hyp_2 : (C.G A).natDegree = n := h_step_hyp_43754.CombinatoricsGraphNs350.natDegree_eq.trans ((C.finrank_nat_deg_abs_eq_lem (.inl A)).trans (mul_one _))
  have h_inj_hyp_8 : Function.Injective (mapRingHom (algebraMap R.matrixLinearDef_1540 X.convex_measure_eq_lem_122)) :=
    map_injective _ Subtype.val_injective
  obtain ⟨MatrixLinearNs806, h_mem_hyp_440⟩ := MatrixLinearNs112.mvpoly_poly_eq_lem_1646 (R := R) submoduleDef_132.coeff_mem
  obtain ⟨MatrixLinearNs2738, h_step_hyp_18880⟩ := MatrixLinearNs112.mvpoly_poly_eq_lem_1646 (R := R) polynomialRingsDef_984.coeff_mem
  have h_step_hyp_54336 : MatrixLinearNs806.map (mapRingHom R.polynomialRingsDef_1218) = IsNatDegLePred24 := by
    ext j i
    rw [MatrixLinearNs112.coeff_eq_lem_32 h_mem_hyp_440, submoduleDef_132.prop_fld_254]
  have h_step_hyp_24710 : MatrixLinearNs2738.map (mapRingHom R.polynomialRingsDef_1218) = h_step_hyp_42450 := by
    ext j i
    rw [MatrixLinearNs112.coeff_eq_lem_32 h_step_hyp_18880, polynomialRingsDef_984.prop_fld_254]
  have h_step_hyp_5438 : MatrixLinearNs806.Monic := monic_of_injective h_inj_hyp_8 (h_mem_hyp_440 ▸ h_step_hyp_43754.CombinatoricsGraphNs350.monic.map _)
  have h_nat_deg_hyp_30 : MatrixLinearNs806.natDegree = n := by
    rw [← natDegree_map_eq_of_injective h_inj_hyp_8, h_mem_hyp_440,
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective), h_supp_le_hyp_2]
  have h_nat_deg_hyp_16 : IsNatDegLePred24.natDegree = n := by rw [← h_step_hyp_54336, h_step_hyp_5438.natDegree_map, h_nat_deg_hyp_30]
  have h_nat_deg_hyp_46 : h_step_hyp_42450.natDegree = n := by
    have e1 := hA.coeff_nat_deg_eq_lem
    have e2 := hB.coeff_nat_deg_eq_lem
    omega
  have mvpoly_poly_log_height_exists_lem_14 : ∀ (c : s.σ.Γ) (Gc : R.matrixLinearDef_1540[X][Y]) (MatrixLinearNs1222 : (X.place l hl).matrixLinearDef_232[X][Y]),
      Gc.map (mapRingHom (algebraMap R.matrixLinearDef_1540 X.convex_measure_eq_lem_122)) = (C.G c).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)) →
      C.IsPrimeExistsPred196 hl c e' MatrixLinearNs1222 → algebraMap X.K X.L (C.matrixDef_20 c) ∈ R.W ∧
        R.combinatoricsGraphDef_30 (algebraMap X.K X.L (C.matrixDef_20 c)) = aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e' (la c)))
          (artinGaloisDef_1564 (artinGaloisDef_1340 e' (la c))) (derivative (Gc.map (mapRingHom R.polynomialRingsDef_1218))) := by
    intro c Gc MatrixLinearNs1222 h_cont_hyp_150 rc
    have hd : (derivative Gc).map (mapRingHom (algebraMap R.matrixLinearDef_1540 X.convex_measure_eq_lem_122)) =
        (derivative (C.G c)).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)) := by
      rw [← derivative_map, h_cont_hyp_150, derivative_map]
    rw [ArtinGaloisNs1470.matrixDef_20, MatrixLinearNs112.core_arithmetic_eq_lem_15544 hd, ← rc.val_fld_3214, ← rc.val_fld_4078,
      derivative_map]
    exact MatrixLinearNs112.artin_galois_mem_lem_418 rc.isPrimitive.mem rc.val_fld_4328 _
  obtain ⟨h_step_hyp_53576, h_lt_hyp_902⟩ := mvpoly_poly_log_height_exists_lem_14 A MatrixLinearNs806 IsNatDegLePred24 h_mem_hyp_440 submoduleDef_132
  obtain ⟨h_step_hyp_24618, h_step_hyp_40728⟩ := mvpoly_poly_log_height_exists_lem_14 B MatrixLinearNs2738 h_step_hyp_42450 h_step_hyp_18880 polynomialRingsDef_984
  rw [h_step_hyp_54336] at h_lt_hyp_902
  rw [h_step_hyp_24710] at h_step_hyp_40728
  have h_mem_hyp_3224 : algebraMap X.K X.L (C.artinGaloisDef_350 A B) ∈ R.W := by
    rw [ArtinGaloisNs1470.artinGaloisDef_350, map_mul, map_pow]
    exact mul_mem (pow_mem (log_height_finrank_le_lem_62 0).1 _) h_step_hyp_24618
  have complex_analytic_ne_zero_lem_68 : R.combinatoricsGraphDef_30 (algebraMap X.K X.L (C.artinGaloisDef_350 A B)) =
      derivNatDegDef (artinGaloisDef_1340 e' (la B)) h_step_hyp_42450 / artinGaloisDef_1340 e' (la A) 0 ^ n := by
    rw [ArtinGaloisNs1470.artinGaloisDef_350, map_mul, map_pow, MatrixLinearNs112.polynomial_rings_eq_lem_2366 (pow_mem (log_height_finrank_le_lem_62 0).1 _) h_step_hyp_24618,
      MatrixLinearNs112.abs_ne_zero_lem_310, (log_height_finrank_le_lem_62 0).2, h_step_hyp_40728, derivNatDegDef, h_nat_deg_hyp_46, div_pow]
    ring
  have hbound := C.artin_galois_eq_lem_9900 A B
  obtain ⟨N, h_nat_deg_le_hyp_108, h_step_hyp_38098⟩ := Frame.LinearRecurrenceNs.deriv_deg_nat_deg_lt_lem_2 h_step_hyp_43754.CombinatoricsGraphNs350 hbound.1
  rw [h_supp_le_hyp_2] at h_nat_deg_le_hyp_108
  have h_step_hyp_38240 : aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) N = C.artinGaloisDef_350 A B * C.matrixDef_20 A := h_step_hyp_38098
  have hdisc := C.coeff_eq_lem_850 A B (N := N) ⟨h_nat_deg_le_hyp_108, h_step_hyp_38240⟩
  have h_eq_hyp_4796 : ∀ j i, algebraMap X.F X.L ((N.coeff j).coeff i) ∈ R.W :=
    (submoduleDef_132.matrix_linear_prop_of_finrank_lem_4.coeff_iff_of_deg_lem_2 h_nat_deg_le_hyp_108).1 (by rw [h_step_hyp_38240, map_mul]; exact mul_mem h_mem_hyp_3224 h_step_hyp_53576)
  obtain ⟨N', hN'⟩ := MatrixLinearNs112.mvpoly_poly_eq_lem_1646 (R := R) h_eq_hyp_4796
  have h_step_hyp_5382 : derivNatDegDef (artinGaloisDef_1340 e' (la B)) h_step_hyp_42450 / artinGaloisDef_1340 e' (la A) 0 ^ n *
      aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e' (la A))) (artinGaloisDef_1564 (artinGaloisDef_1340 e' (la A))) (derivative IsNatDegLePred24) =
      aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e' (la A))) (artinGaloisDef_1564 (artinGaloisDef_1340 e' (la A))) (N'.map (mapRingHom R.polynomialRingsDef_1218)) := by
    have h3 : R.combinatoricsGraphDef_30 (algebraMap X.K X.L (aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) N)) =
        aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e' (la A))) (artinGaloisDef_1564 (artinGaloisDef_1340 e' (la A))) (N'.map (mapRingHom R.polynomialRingsDef_1218)) := by
      rw [MatrixLinearNs112.core_arithmetic_eq_lem_15544 hN', (MatrixLinearNs112.artin_galois_mem_lem_418 submoduleDef_132.isPrimitive.mem submoduleDef_132.val_fld_4328 N').2,
        submoduleDef_132.val_fld_3214, submoduleDef_132.val_fld_4078]
    rw [← h3, h_step_hyp_38240, map_mul, MatrixLinearNs112.polynomial_rings_eq_lem_2366 h_mem_hyp_3224 h_step_hyp_53576, complex_analytic_ne_zero_lem_68, h_lt_hyp_902]
  have h_nat_deg_le_hyp_22 : (N'.map (mapRingHom R.polynomialRingsDef_1218)).natDegree ≤ n := by
    refine natDegree_map_le.trans ?_
    rw [← natDegree_map_eq_of_injective h_inj_hyp_8, hN',
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective)]
    exact natDegree_le_of_degree_le h_nat_deg_le_hyp_108.le
  have h_step_hyp_7664 := h_step_hyp_43754.ideal_prime_norm_iff_lem hbound.1 h_mem_hyp_3224
  have h_step_hyp_56902 : ∀ i, (((C.artinGaloisDef_1290 A B).coeff 0).map (algebraMap X.F X.convex_measure_eq_lem_122)).coeff i ∈ R.matrixLinearDef_1540 := fun i => by
    rw [coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver _).2 (Frame.coeff_prop_lem_48 h_step_hyp_7664 0 i)
  obtain ⟨c', hc', h_step_hyp_26818⟩ := MatrixLinearNs112.mvpoly_poly_eq_lem_2190 (R := R) h_step_hyp_56902
  have hres : ∀ {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (P Q : S[X][Y]),
      (resultant P Q n n).map φ = resultant (P.map (mapRingHom φ)) (Q.map (mapRingHom φ)) n n := by
    intro S T _ _ φ P Q
    rw [resultant_map_map, coe_mapRingHom]
  have key : (-1) ^ n * c' * derivDef_84 n MatrixLinearNs806 = resultant MatrixLinearNs806 N' n n := by
    apply map_injective (algebraMap R.matrixLinearDef_1540 X.convex_measure_eq_lem_122) Subtype.val_injective
    rw [hres, h_mem_hyp_440, hN', ← hres, ← hdisc]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, hc', ← artin_galois_eq_lem_2936,
      h_mem_hyp_440]
    rfl
  have h_eq_hyp_4048 : (-1) ^ n * c'.map R.polynomialRingsDef_1218 * derivDef_84 n IsNatDegLePred24 = resultant IsNatDegLePred24 (N'.map (mapRingHom R.polynomialRingsDef_1218)) n n := by
    have h := congrArg (Polynomial.map R.polynomialRingsDef_1218) key
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, ← artin_galois_eq_lem_2936,
      h_step_hyp_54336, hres] at h
    rwa [h_step_hyp_54336] at h
  obtain ⟨hc0, h_step_hyp_47460, hcop⟩ := ArtinGaloisNs2528.nat_deg_ne_zero_of_deriv_lem hA hB h_nat_deg_hyp_16 h_step_hyp_23306 h_nat_deg_le_hyp_22 h_step_hyp_5382 h_eq_hyp_4048
  have hlc : ((-1) ^ n * c'.map R.polynomialRingsDef_1218).coeff (n * n) ≠ 0 := by
    rw [← h_step_hyp_47460, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hc0
  have h_ne_zero_hyp_1846 : R.polynomialRingsDef_1218 (c'.coeff (n * n)) ≠ 0 := by
    have e1 : ((-1 : (X.place l hl).matrixLinearDef_232[X]) ^ n) = Polynomial.C ((-1) ^ n) := by
      rw [map_pow, map_neg, map_one]
    rw [e1, coeff_C_mul, coeff_map] at hlc
    exact right_ne_zero_of_mul hlc
  have hunit := MatrixLinearNs112.core_arithmetic_le_lem_6002 h_ne_zero_hyp_1846
  have h_step_hyp_26080 : algebraMap X.F X.convex_measure_eq_lem_122 (((C.artinGaloisDef_1290 A B).coeff 0).coeff (n * n)) = (c'.coeff (n * n) : X.convex_measure_eq_lem_122) := by
    have h := congrArg (fun p => p.coeff (n * n)) hc'
    simp only [coeff_map] at h
    exact h.symm
  have h_step_hyp_8582 : (c'.coeff (n * n) : X.convex_measure_eq_lem_122) ≠ 0 := fun h =>
    h_ne_zero_hyp_1846 (by rw [show c'.coeff (n * n) = 0 from Subtype.ext h, map_zero])
  have h_ne_zero_hyp_1602 : ((C.artinGaloisDef_1290 A B).coeff 0).coeff (n * n) ≠ 0 := fun h => h_step_hyp_8582 (by rw [← h_step_hyp_26080, h, map_zero])
  have h_coeff_nat_deg_le_hyp_2 : ((C.artinGaloisDef_1290 A B).coeff 0).natDegree ≤ n * n := by
    have h := hbound.coeff_nat_deg_le_lem_50 0
    have hη : (C.matrixDef_10 (.inl A)).degree_2 = n := (C.finrank_nat_deg_abs_eq_lem (.inl A)).trans (mul_one _)
    rwa [hη, Nat.sub_zero] at h
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : R.matrixLinearDef_1540, v * c'.coeff (n * n) = 1 := ⟨_, hunit.val_inv_mul⟩
  have hm : (Polynomial.C v * c').Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one (n * n) (natDegree_C_mul_le _ _ |>.trans ?_) (by rw [coeff_C_mul, core_arithmetic_eq_lem_15176])
    rw [h_step_hyp_26818]
    exact natDegree_map_le.trans h_coeff_nat_deg_le_hyp_2
  refine ⟨⟨?_, natDegree_C_mul_le _ _ |>.trans h_coeff_nat_deg_le_hyp_2⟩, ⟨Polynomial.C v * c', derivDef_84 n MatrixLinearNs806, hm, ?_, ?_, ?_⟩,
    fun j => (log_height_finrank_le_lem_62 j).1, h_step_hyp_868, h_eq_hyp_6104⟩
  · show (Polynomial.C (((C.artinGaloisDef_1290 A B).coeff 0).coeff (n * n))⁻¹ * (C.artinGaloisDef_1290 A B).coeff 0).coeff (n * n) = 1
    rw [coeff_C_mul, inv_mul_cancel₀ h_ne_zero_hyp_1602]
  · refine coprime_prop_lem_28 R.polynomialRingsDef_1218 (fun a ha => MatrixLinearNs112.core_arithmetic_le_lem_6002 ha) hm ?_
    rw [Polynomial.map_mul, map_C, ← artin_galois_eq_lem_2936, h_step_hyp_54336]
    have hu' : IsUnit (R.polynomialRingsDef_1218 v) := IsUnit.of_mul_eq_one _ (by rw [← map_mul, core_arithmetic_eq_lem_15176, map_one])
    rw [isCoprime_mul_unit_left_left (isUnit_C.2 hu')]
    exact hcop.of_mul_left_right
  · show (Polynomial.C v * c').map _ =
      (Polynomial.C (((C.artinGaloisDef_1290 A B).coeff 0).coeff (n * n))⁻¹ * (C.artinGaloisDef_1290 A B).coeff 0).map _
    rw [Polynomial.map_mul, map_C, hc', Polynomial.map_mul, map_C, map_inv₀, h_step_hyp_26080]
    congr 2
    refine eq_inv_of_mul_eq_one_left ?_
    exact congrArg Subtype.val core_arithmetic_eq_lem_15176
  · rw [← artin_galois_eq_lem_2936, h_mem_hyp_440, artin_galois_eq_lem_2936]

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
