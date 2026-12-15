module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNePart2
public import Proofs.CoreArithmetic.CurveReductionAbsLt340
public import Proofs.ArtinGalois.CurveReductionWittSubspaceEq
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart6

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {C : ArtinGaloisNs1470 la X e} {A B : s.σ.Γ}
  {f : CoreArithmeticStruct508 s.σ.g → X.K} {b : CoreArithmeticNs1012 s X.F} {P : CoreArithmeticNs244 X.F}

theorem ArtinGaloisNs1794.artin_galois_eq_lem_7540 (h : C.ArtinGaloisNs1794 A B P) : P.coeffDef_66 = C.polyCoeffDef_4 A B := by
  rw [CoreArithmeticNs244.coeffDef_66, h.eqn, h.lcInv]

theorem ArtinGaloisNs1794.artin_galois_prop_lem_1308 (h : C.ArtinGaloisNs1794 A B P) (hb : C.ArtinGaloisNs766 f b)
    (hm : CoreArithmeticNs3424 (s.σ.coreArithmeticDef_362 * s.σ.coreArithmeticDef_362) (C.polyCoeffDef_4 A B)) : P.ArtinGaloisNs2492 b A B s.artinGaloisDef_754 := by
  obtain ⟨hgA, h_step_hyp_15192, hδ⟩ := (C.schemes_curves_mem_lem_198 A).matrix_linear_ne_zero_lem_18
  obtain ⟨hgB, -, -⟩ := (C.schemes_curves_mem_lem_198 B).matrix_linear_ne_zero_lem_18
  have prop_fld_1140 : matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 A) ≠ 0 := hδ
  have h_eq_hyp_5400 : ArtinGaloisNs1122 (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (C.G A) := (C.schemes_curves_mem_lem_198 A).artin_galois_eq_lem_3658
  obtain ⟨t, -, ht⟩ := hb.artin_galois_eq_lem_7100
  have key : ∀ c' j, aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (b.coreArithmeticDef_472 A (s.σ.s c' j)) =
      t • artinGaloisDef_1340 e (la c') j * C.matrixDef_20 A ^ (4 * s.σ.coreArithmeticDef_362) / matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 A) ^ 4 :=
    fun c' j => by rw [eq_div_iff (pow_ne_zero _ hδ)]; exact ht A c' j
  have IsPolyCoeffNatDegLePred6 : (C.matrixDef_10 (.inl A)).degree_2 = s.σ.coreArithmeticDef_362 := by
    rw [C.witt_subspace_le_lem_918]; simp [ArtinGaloisNs502.coreArithmeticDef_238]
  have hn : 1 ≤ s.σ.coreArithmeticDef_362 := by have := s.σ.two_le; simp only [WittSubspaceNs8.coreArithmeticDef_362]; omega
  refine ⟨?fraction, h.nonzero, ?polar, ?wronskian, ?val_fld_6388, ?coeff_nat_deg_le_fld, ?eqn, ?detDef_34, h.artin_galois_eq_lem_1140⟩
  case fraction =>
    rw [hb.mvpolyPolyDef_636 A, ← h_eq_hyp_5400.polynomial_rings_iff_lem_186]
    simp only [map_sub, map_mul, h.den.eq, h.num.eq, key, artinGaloisDef_1590, Algebra.smul_def]
    field_simp
    ring
  case polar =>
    rw [hb.mvpolyPolyDef_636 A, ← h_eq_hyp_5400.polynomial_rings_iff_lem_186]
    simp only [map_sub, map_mul, map_pow, h.polar.eq, aevalAeval_C]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ h_step_hyp_15192), sub_self]
  case wronskian =>
    rw [hb.mvpolyPolyDef_636 A, ← h_eq_hyp_5400.polynomial_rings_iff_lem_186]
    simp only [map_sub, map_mul, aevalAeval_C]
    rw [h.wronskian.eq, mul_div_cancel₀ _ (C.artin_galois_ne_zero_lem_748 A B h.num h.den), map_mul, sub_self]
  case val_fld_6388 =>
    rw [h.eqn]
    refine ⟨?_, (Frame.coeff_nat_deg_eq_lem_48 _).trans_le IsPolyCoeffNatDegLePred6.le⟩
    have := (Frame.artin_galois_eq_zero_lem_814 (η := C.matrixDef_10 (.inl A)) (C.artinGaloisDef_350 A B)).coeff_natDegree
    rwa [Frame.coeff_nat_deg_eq_lem_48, IsPolyCoeffNatDegLePred6] at this
  case coeff_nat_deg_le_fld =>
    intro j
    have := (C.artin_galois_eq_lem_9900 A B).coeff_nat_deg_le_lem_50 j
    rw [IsPolyCoeffNatDegLePred6] at this
    rw [h.eqn]
    exact this
  case detDef_34 =>
    rw [h.artin_galois_eq_lem_7540]; exact hm
  case eqn =>
    set n := s.σ.coreArithmeticDef_362 with h_step_hyp_57984
    set r := C.artinGaloisDef_350 A B with h_step_hyp_7974
    set z := aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (b.coreArithmeticDef_472 A (s.σ.s A 0)) with h_step_hyp_18292
    have hsum : ∑ j ∈ Finset.range (n + 1), aeval (C.artinGaloisDef_1550 A) ((C.artinGaloisDef_1290 A B).coeff j) * r ^ j = 0 := by
      have h0 := (C.artin_galois_eq_lem_9900 A B).1.artin_galois_eq_zero_lem_124
      rw [as_sum_range_C_mul_X_pow ((C.matrixDef_10 (.inl A)).coeffSumDef (C.artinGaloisDef_350 A B)), Frame.coeff_nat_deg_eq_lem_48,
        IsPolyCoeffNatDegLePred6] at h0
      simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y] at h0
      exact h0
    have mvpoly_poly_log_height_exists_lem_14 : aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (s.σ.derivDef_90 b.mvpolyPolyDef_636 (b.coreArithmeticDef_472 A) B) =
        aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (b.coreArithmeticDef_472 A (s.σ.s B 0)) ^ (n - 1) * C.matrixDef_20 B := by
      rw [WittSubspaceNs8.derivDef_90, WittSubspaceNs8.core_arithmetic_eq_lem_14840 (u := C.artinGaloisDef_1550 B) (v := C.artinGaloisDef_428 B) ?_ ?_
        (WittSubspaceNs8.polynomial_rings_eq_lem_4630 b.core B).mvpoly_poly_deriv_mem_lem]
      · have hBe := hb.mvpolyPolyDef_636 B
        simp only [CoreArithmeticNs1012.mvpolyPolyDef_636] at hBe
        rw [hBe, ← h_step_hyp_57984]
      · rw [key, key]; simp only [artinGaloisDef_1550, artinGaloisDef_278, Algebra.smul_def]; field_simp
      · rw [key, key]; simp only [artinGaloisDef_428, artinGaloisDef_1564, Algebra.smul_def]; field_simp
    have hap : aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (b.coreArithmeticDef_472 A (s.σ.s B 0)) *
        aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (s.σ.derivDef_90 b.mvpolyPolyDef_636 (b.coreArithmeticDef_472 A) B) = r * z ^ n := by
      rw [mvpoly_poly_log_height_exists_lem_14, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, h_step_hyp_7974, h_step_hyp_18292, artinGaloisDef_350, artinGaloisDef_1590, key,
        key, ← h_step_hyp_57984]
      simp only [Algebra.smul_def, div_pow, mul_pow]
      field_simp
    rw [hb.mvpolyPolyDef_636 A, ← h_eq_hyp_5400.polynomial_rings_iff_lem_186, h.eqn, map_sum]
    calc _ = ∑ j ∈ Finset.range (n + 1), aeval (C.artinGaloisDef_1550 A) ((C.artinGaloisDef_1290 A B).coeff j) * r ^ j * z ^ (n * n) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h_eq_hyp_7932 : z ^ (n * n) = z ^ (n * j) * z ^ (n * (n - j)) := by
            rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hj']
          rw [map_mul, map_mul, map_pow, aevalAeval_C, map_pow, ← h_step_hyp_18292, map_mul, hap, h_eq_hyp_7932, mul_pow, ← pow_mul]
          ring
      _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
