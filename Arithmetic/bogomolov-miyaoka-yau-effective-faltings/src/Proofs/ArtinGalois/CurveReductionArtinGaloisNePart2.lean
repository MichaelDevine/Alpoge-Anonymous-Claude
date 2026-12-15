module
public import Proofs.ArtinGalois.CurveReductionArtinGalois2496
public import Proofs.ArtinGalois.CurveReductionArtinGaloisIff
public import Proofs.CoreArithmetic.CurveReductionDerivEq402
public import Proofs.ArtinGalois.CurveReductionClosedSumProdNe
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart9

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e) (A B : s.σ.Γ) {num den : X.F[X][Y]}
  (hnum : C.ArtinGaloisNs666 A num (C.artinGaloisDef_1590 A B 1 * C.matrixDef_20 A))
  (hden : C.ArtinGaloisNs666 A den (C.artinGaloisDef_1590 A B 0 * C.matrixDef_20 A))
include hnum hden

omit hnum hden in
private theorem artin_galois_ne_zero_lem_482 : matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A) (C.artinGaloisDef_1550 B) ≠ 0 := by
  have hA' := ((C.schemes_curves_mem_lem_198 A).artin_galois_eq_lem_3658).transcendental
  have hA := artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L hA'
  have hB := artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L ((C.schemes_curves_mem_lem_198 B).artin_galois_eq_lem_3658).transcendental
  intro h0
  have h1 := artin_galois_eq_lem_5720 hA hB (algebraMap X.K X.L (C.artinGaloisDef_1550 A))
  rw [artin_galois_eq_lem_9070 hA, ← artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L hA', h0, map_zero, zero_mul] at h1
  exact one_ne_zero h1
theorem artin_galois_eq_lem_2974 :
    aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (polynomial_rings_eq_lem_1032 (C.G A) den num) =
      C.matrixDef_20 A * (C.artinGaloisDef_1590 A B 0 * C.matrixDef_20 A) ^ 2 * matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A) (C.artinGaloisDef_1550 B) := by
  have hp := (C.schemes_curves_mem_lem_198 A).artin_galois_eq_lem_3658
  have hd : matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A) (C.artinGaloisDef_1550 A) = 1 :=
    MatrixLinearNs112.artin_galois_iff_lem_270 X.convex_measure_eq_lem_122 X.L hp.transcendental
  have diff_deriv_eq_lem_12 (u : X.F[X][Y]) : aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (polynomial_rings_eq_lem_660 (C.G A) u) =
      C.matrixDef_20 A * matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A) (aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) u) := by
    simpa [hd] using deriv_eq_lem_636 (matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A)) hp.aeval_eq_zero u
  obtain ⟨h_ne_zero_hyp_1368, hP, -⟩ := (C.schemes_curves_mem_lem_198 A).matrix_linear_ne_zero_lem_18
  obtain ⟨hB0, -, -⟩ := (C.schemes_curves_mem_lem_198 B).matrix_linear_ne_zero_lem_18
  have hq : aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) num =
      C.artinGaloisDef_1550 B * aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) den := by
    rw [hnum.eq, hden.eq]
    simp only [artinGaloisDef_1590, artinGaloisDef_1550, artinGaloisDef_278]
    field_simp
  simp only [polynomial_rings_eq_lem_1032, map_sub, map_mul, diff_deriv_eq_lem_12]
  rw [← hden.eq, hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem artin_galois_ne_zero_lem_748 : aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (polynomial_rings_eq_lem_1032 (C.G A) den num) ≠ 0 := by
  obtain ⟨h_ne_zero_hyp_1368, hP, -⟩ := (C.schemes_curves_mem_lem_198 A).matrix_linear_ne_zero_lem_18
  obtain ⟨hB0, -, -⟩ := (C.schemes_curves_mem_lem_198 B).matrix_linear_ne_zero_lem_18
  rw [C.artin_galois_eq_lem_2974 A B hnum hden]
  refine mul_ne_zero (mul_ne_zero hP (pow_ne_zero _ (mul_ne_zero ?_ hP))) (C.artin_galois_ne_zero_lem_482 A B)
  simp only [artinGaloisDef_1590]
  exact div_ne_zero hB0 h_ne_zero_hyp_1368

omit hnum hden in
private theorem val_le_of_mvpoly_poly_lem_2 {P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L} {t : X.L} (ht : P.1 t ≤ 1) (q : X.F[X]) :
    P.1 (aeval t q) ≤ 1 := by
  rw [← aeval_map_algebraMap X.convex_measure_eq_lem_122]
  exact artin_galois_exists_lem_860 P ht _

omit hnum hden in
private theorem val_eq_of_prime_spectrum_lem_48 (P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L) {c : X.F} (hc : c ≠ 0) :
    P.1 (algebraMap X.F X.L c) = 1 := by
  have h0 : algebraMap X.F X.L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [P.sum_eq_zero_lem_206 h0, IsScalarTower.algebraMap_apply X.F X.convex_measure_eq_lem_122 X.L, P.artin_galois_ne_zero_lem_566, neg_zero, WithZero.exp_zero]

private theorem artin_galois_prop_lem_1782 (hlc : C.coeffDef_88 A B ≠ 0) :
    (C.matrixDef_10 (.inl A)).LinearRecurrenceNs (aeval (C.artinGaloisDef_1550 A) ((C.matrix_linear_eq_lem_10600 A * C.polyCoeffDef_4 A B) ^ (s.artinGaloisDef_754 - 1)) /
      aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (polynomial_rings_eq_lem_1032 (C.G A) den num)) := by
  have hA : ArtinGaloisNs2528 _ _ _ := C.schemes_curves_mem_lem_198 A
  have hB : ArtinGaloisNs2528 _ _ _ := C.schemes_curves_mem_lem_198 B
  have h_step_hyp_53576 := (C.schemes_curves_mem_lem_198 A).artin_galois_eq_lem_3658
  have hg := s.σ.two_le
  have hinj := map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective
  have hnA : ((C.G A).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))).natDegree = s.σ.coreArithmeticDef_362 := by
    rw [natDegree_map_eq_of_injective hinj, (C.schemes_curves_mem_lem_198 A).coeff_nat_deg_eq_lem hg]
    rfl
  have hn1 : 1 ≤ s.σ.coreArithmeticDef_362 := by simp only [WittSubspaceNs8.coreArithmeticDef_362]; omega
  have h_lt_hyp_1466 := C.artin_galois_ne_zero_lem_748 A B hnum hden
  set J := aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (polynomial_rings_eq_lem_1032 (C.G A) den num) with matrix_eq_zero_lem_168
  have hxA : algebraMap X.K X.L (C.artinGaloisDef_1550 A) = artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i) :=
    map_div₀ _ _ _
  have hyA : algebraMap X.K X.L (C.artinGaloisDef_428 A) = artinGaloisDef_1564 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i) :=
    map_div₀ _ _ _
  have hxB : algebraMap X.K X.L (C.artinGaloisDef_1550 B) = artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la B) i) :=
    map_div₀ _ _ _
  have zmodDef_48 (q : X.F[X][Y]) : algebraMap X.K X.L (aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) q) =
      aevalAeval (artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i))
        (artinGaloisDef_1564 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i)) (q.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) := by
    rw [MatrixLinearNs112.artin_galois_eq_lem_4080, hxA, hyA, MatrixLinearNs112.artin_galois_eq_lem_8688]
  have mvpoly_poly_log_height_exists_lem_14 (q : X.F[X]) : algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) q) =
      aeval (artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i)) q := by
    rw [← hxA, aeval_algebraMap_apply]
  refine artin_galois_prop_lem_1258 X.convex_measure_eq_lem_122 X.L h_step_hyp_53576.transcendental fun P hP => ?_
  have hx : P.1 (artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i)) ≤ 1 := by
    rw [← hxA, ← CoreArithmeticNs226.val_eq_zero_lem_16]
    exact hP
  have he : s.artinGaloisDef_754 - 1 ≠ 0 := by
    simp only [ArtinGaloisNs502.artinGaloisDef_754]
    have := Nat.one_le_pow 2 _ hn1
    omega
  rw [map_pow]
  rcases eq_or_ne (aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A * C.polyCoeffDef_4 A B)) 0 with h0 | h0
  · rw [h0, zero_pow he, zero_div, map_zero]
    simp [CoreArithmeticNs226.nat_deg_exists_lem]
  have h_lt_hyp_1346 : algebraMap X.K X.L J ≠ 0 := (_root_.map_ne_zero _).2 h_lt_hyp_1466
  have h_deriv_hyp_28 : algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A * C.polyCoeffDef_4 A B)) ≠ 0 :=
    (_root_.map_ne_zero _).2 h0
  rw [map_div₀, map_pow, CoreArithmeticNs226.sum_prod_ne_zero_lem_10 P (pow_ne_zero _ h_deriv_hyp_28) h_lt_hyp_1346, CoreArithmeticNs226.artin_galois_eq_lem_18]
  have ha : 0 ≤ P.nat_deg_exists_lem (algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A * C.polyCoeffDef_4 A B))) := by
    rw [CoreArithmeticNs226.val_eq_zero_lem_16, mvpoly_poly_log_height_exists_lem_14]
    exact val_le_of_mvpoly_poly_lem_2 hx _
  have h_le_hyp_12792 : P.nat_deg_exists_lem (algebraMap X.K X.L J) ≤
      (s.artinGaloisDef_754 - 1 : ℕ) * P.nat_deg_exists_lem (algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A * C.polyCoeffDef_4 A B))) := by
    rcases ha.eq_or_lt with ha0 | polynomial_rings_lt_lem_106
    · have hsplit : algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A * C.polyCoeffDef_4 A B)) =
          algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A)) *
            algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.polyCoeffDef_4 A B)) := by
        rw [map_mul, map_mul]
      rw [hsplit] at h_deriv_hyp_28
      have hr0 := left_ne_zero_of_mul h_deriv_hyp_28
      have hm0 := right_ne_zero_of_mul h_deriv_hyp_28
      have h_card_le_hyp_374 : 0 ≤ P.nat_deg_exists_lem (algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A))) := by
        rw [CoreArithmeticNs226.val_eq_zero_lem_16, mvpoly_poly_log_height_exists_lem_14]
        exact val_le_of_mvpoly_poly_lem_2 hx _
      have h_step_hyp_34698 : 0 ≤ P.nat_deg_exists_lem (algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.polyCoeffDef_4 A B))) := by
        rw [CoreArithmeticNs226.val_eq_zero_lem_16, mvpoly_poly_log_height_exists_lem_14]
        exact val_le_of_mvpoly_poly_lem_2 hx _
      have hsum := ha0
      rw [hsplit, P.artin_galois_ne_zero_lem_4 hr0 hm0] at hsum
      have hr1 : P.1 (algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A))) = 1 := by
        rw [P.sum_eq_zero_lem_206 hr0, show P.nat_deg_exists_lem (algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A))) = 0 by omega, neg_zero,
          WithZero.exp_zero]
      have hm1 : P.1 (algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.polyCoeffDef_4 A B))) = 1 := by
        rw [P.sum_eq_zero_lem_206 hm0, show P.nat_deg_exists_lem (algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.polyCoeffDef_4 A B))) = 0 by omega,
          neg_zero, WithZero.exp_zero]
      have hgA : ArtinGaloisNs3078 (artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i))
          (artinGaloisDef_1564 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i))
          ((C.G A).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) P := by
        refine hA.CombinatoricsGraphNs350.artin_galois_prop_of_nat_deg_lem_24 hx ?_
        rw [hnA, artin_galois_eq_lem_2936, aeval_map_algebraMap, ← mvpoly_poly_log_height_exists_lem_14]
        exact hr1
      have hχ : aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_350 A B) (C.artinGaloisDef_1290 A B) = 0 :=
        (C.artin_galois_eq_lem_9900 A B).1.artin_galois_eq_zero_lem_124
      have hχ' : aevalAeval (artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i))
          (algebraMap X.K X.L (C.artinGaloisDef_350 A B))
          ((C.artinGaloisDef_1290 A B).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) = 0 := by
        rw [MatrixLinearNs112.artin_galois_eq_lem_8688, ← hxA, ← MatrixLinearNs112.artin_galois_eq_lem_4080, hχ, map_zero]
      have h_step_hyp_18768 := ((C.matrixDef_10 (.inl A)).artin_galois_eq_zero_lem_814 (C.artinGaloisDef_350 A B)).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))
      have hlm : algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.polyCoeffDef_4 A B)) =
          algebraMap X.F X.L (C.coeffDef_88 A B) * algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) ((C.artinGaloisDef_1290 A B).coeff 0)) := by
        show algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (Polynomial.C (C.coeffDef_88 A B) * (C.artinGaloisDef_1290 A B).coeff 0)) = _
        rw [map_mul, aeval_C, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [hlm, map_mul, val_eq_of_prime_spectrum_lem_48 P hlc, one_mul] at hm1
      have hconst : P.1 (aeval (artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i))
          (((C.artinGaloisDef_1290 A B).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))).coeff 0)) = 1 := by
        rw [coeff_map, coe_mapRingHom, aeval_map_algebraMap, ← mvpoly_poly_log_height_exists_lem_14]
        exact hm1
      have hunit := artin_galois_eq_of_coeff_lem_16 h_step_hyp_18768 hχ' hx hconst
      rw [C.artin_galois_eq_lem_4608 A B] at hunit
      have hgB := (hA.artin_galois_iff_of_nat_deg_lem hB hnA hx).1 hunit
      have hW := deriv_eq_lem_196 hA hB hgA hgB
      have h_lt_hyp_794 : algebraMap X.K X.L J = aevalAeval (artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i))
          (artinGaloisDef_1564 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i))
          (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)))) *
          ((algebraMap X.K X.L (artinGaloisDef_1340 e (la B) 0) / algebraMap X.K X.L (artinGaloisDef_1340 e (la A) 0)) *
            aevalAeval (artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i))
              (artinGaloisDef_1564 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i))
              (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))))) ^ 2 *
          matrixLinearDef_196 X.convex_measure_eq_lem_122 (artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la A) i))
            (artinGaloisDef_278 fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la B) i)) := by
        rw [matrix_eq_zero_lem_168, C.artin_galois_eq_lem_2974 A B hnum hden, map_mul, map_mul, map_pow, map_mul,
          artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L h_step_hyp_53576.transcendental, hxA, hxB, derivative_map, ← zmodDef_48, artinGaloisDef_1590, map_div₀]
      have h_step_hyp_126 : P.nat_deg_exists_lem (algebraMap X.K X.L J) = 0 := by
        rw [CoreArithmeticNs226.nat_deg_exists_lem, h_lt_hyp_794, hW, WithZero.log_one, neg_zero]
      rw [h_step_hyp_126, ← ha0, mul_zero]
    · have h_tot_deg_le_hyp_6 : ArtinGaloisNs2758 s.σ.coreArithmeticDef_362 den := by
        obtain ⟨N, hN, hT⟩ := C.artin_galois_exists_lem_272 A B 0
        rwa [ArtinGaloisNs666.convex_measure_mem_lem_14 C A hden hN]
      have h_le_hyp_12796 : ArtinGaloisNs2758 s.σ.coreArithmeticDef_362 num := by
        obtain ⟨N, hN, hT⟩ := C.artin_galois_exists_lem_272 A B 1
        rwa [ArtinGaloisNs666.convex_measure_mem_lem_14 C A hnum hN]
      have hW := ArtinGaloisNs2758.polynomial_rings_eq_lem_1032 ((C.schemes_curves_mem_lem_198 A).coeff_nat_deg_le_lem_88 hg) h_tot_deg_le_hyp_6 h_le_hyp_12796
      have h_lt_hyp_794 := zmodDef_48 (polynomial_rings_eq_lem_1032 (C.G A) den num)
      rw [← matrix_eq_zero_lem_168] at h_lt_hyp_794
      have hle := finrank_le_lem_266 hA.transcendental hA.deg_exists_lem_8
        (hW.map (algebraMap X.F X.convex_measure_eq_lem_122)) (h_lt_hyp_794 ▸ h_lt_hyp_1346) P
      rw [← h_lt_hyp_794, ← hA.CombinatoricsGraphNs350.natDegree_eq, hnA] at hle
      have hpp : ((s.artinGaloisDef_754 - 1 : ℕ) : ℤ) = 4 * (s.σ.coreArithmeticDef_362 : ℤ) ^ 2 - 1 := by
        simp only [ArtinGaloisNs502.artinGaloisDef_754]
        have := Nat.one_le_pow 2 _ hn1
        push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * s.σ.coreArithmeticDef_362 ^ 2)]
        ring
      rw [hpp]
      have h_le_hyp_3954 : (1 : ℤ) ≤ s.σ.coreArithmeticDef_362 := by exact_mod_cast hn1
      rw [show (8 * s.σ.g - 8 : ℕ) = s.σ.coreArithmeticDef_362 from rfl] at hle
      push_cast at hle
      have h_le_hyp_6916 : 1 ≤ P.nat_deg_exists_lem (algebraMap X.K X.L (aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A * C.polyCoeffDef_4 A B))) := polynomial_rings_lt_lem_106
      have hm := mul_le_mul_of_nonneg_left h_le_hyp_6916 (show (0 : ℤ) ≤ 4 * (s.σ.coreArithmeticDef_362 : ℤ) ^ 2 - 1 by nlinarith)
      nlinarith
  linarith

theorem artin_galois_exists_lem_310 (hlc : C.coeffDef_88 A B ≠ 0) :
    ∃ U, C.ArtinGaloisNs666 A U (aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A ^ s.artinGaloisDef_754 * C.polyCoeffDef_4 A B ^ s.artinGaloisDef_754) /
      aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (polynomial_rings_eq_lem_1032 (C.G A) den num)) := by
  have h_step_hyp_53576 := (C.schemes_curves_mem_lem_198 A).artin_galois_eq_lem_3658
  have hn := (C.schemes_curves_mem_lem_198 A).coeff_nat_deg_eq_lem s.σ.two_le
  have hn1 : 1 ≤ s.σ.coreArithmeticDef_362 := by have := s.σ.two_le; simp only [WittSubspaceNs8.coreArithmeticDef_362]; omega
  obtain ⟨N, -, hN⟩ := Frame.LinearRecurrenceNs.deriv_deg_nat_deg_lt_lem_2 (η := C.matrixDef_10 (.inl A)) (y := C.artinGaloisDef_428 A)
    (G := C.G A) h_step_hyp_53576 (C.artin_galois_prop_lem_1782 A B hnum hden hlc)
  obtain ⟨U', V, hUV⟩ := deriv_eq_of_nat_deg_lem_4 (G := C.G A) (n := s.σ.coreArithmeticDef_362) (by omega) hn.le
  refine ⟨(N * V * Polynomial.C (C.polyCoeffDef_4 A B)) %ₘ C.G A, ?_⟩
  convert C.artin_galois_prop_lem_1964 A (N * V * Polynomial.C (C.polyCoeffDef_4 A B)) using 1
  have hUV' := congrArg (aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A)) hUV
  rw [map_add, map_mul, map_mul, h_step_hyp_53576.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hUV'
  change aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) N = _ * C.matrixDef_20 A at hN
  obtain ⟨q, hq⟩ : ∃ q, s.artinGaloisDef_754 = q + 1 := ⟨s.artinGaloisDef_754 - 1, by
    simp only [ArtinGaloisNs502.artinGaloisDef_754]; have := Nat.one_le_pow 2 _ hn1; omega⟩
  have hd : aeval (C.artinGaloisDef_1550 A) (C.matrix_linear_eq_lem_10600 A) = C.matrixDef_20 A * aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) V := hUV'.symm
  rw [map_mul (aevalAeval _ _) (N * V), map_mul (aevalAeval _ _) N V, aevalAeval_C, hN, hq, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, hd]
  ring


end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
