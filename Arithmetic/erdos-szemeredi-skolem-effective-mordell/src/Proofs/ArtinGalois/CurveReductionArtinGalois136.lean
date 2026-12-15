module
public import Proofs.ArtinGalois.CurveReductionMatrixMvpolyPoly
public import Proofs.ArtinGalois.CurveReductionValuationInjNatDeg
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEq
public import Proofs.ArtinGalois.CurveReductionCoreArithmeticNs294

@[expose] public section

noncomputable section

open PlacedTensorLiouville ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module Arithmetic2.CurveReduction.WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def CoreArithmeticNs244.artinGaloisDef_136 (P : CoreArithmeticNs244 A) (b : CoreArithmeticNs1012 s A) (c : s.σ.Γ) (e : ℕ) {T : Type} [CommRing T]
    (g : A →+* WittSubspaceCarryNs p T) : CoreArithmeticNs312 p T where
  G := (b.mvpolyPolyDef_636 c).map (mapRingHom g)
  num := P.num.map (mapRingHom g)
  den := P.den.map (mapRingHom g)
  n := P.n.map (wittSubspaceDef_76.comp g)
  m := (P.coeffDef_66 ^ e).map (wittSubspaceDef_76.comp g)
  a := P.a.map (wittSubspaceDef_76.comp g)
  U := P.prop_fld_684.map (mapRingHom (wittSubspaceDef_76.comp g))

def CoreArithmeticNs244.artinGaloisDef_170 (P : CoreArithmeticNs244 A) (b : CoreArithmeticNs1012 s A) (c : s.σ.Γ) (i j : CoreArithmeticStruct508 s.σ.g) (m r : ℕ) :
    A[X][Y] :=
  (b.coreArithmeticDef_472 c (s.basis i) %ₘ b.mvpolyPolyDef_636 c) ^ m * (b.coreArithmeticDef_472 c (s.basis j) %ₘ b.mvpolyPolyDef_636 c) * P.prop_fld_1980 ^ r

variable {b : CoreArithmeticNs1012 s A} {P : CoreArithmeticNs244 A} {c c' : s.σ.Γ} {e : ℕ} {x : ArtinGaloisNs1010 p A}

private theorem artin_galois_eq_lem_4928 (x : ArtinGaloisNs1010 p A) (Q : A[X][Y]) :
    coeff_nat_deg_mem_lem (Q.map (mapRingHom x.matrixMvpolyPolyDef)) = Q.map (mapRingHom x.combinatoricsGraphDef_30) := by
  rw [coeff_nat_deg_mem_lem, Polynomial.map_map, mapRingHom_comp, x.witt_prime_exists_lem]

namespace ArtinGaloisNs1914

variable (C : ArtinGaloisNs1914 b x) (c : s.σ.Γ)

private theorem artin_galois_eq_lem_2290 : C.M.red (C.val_fld_4152.artin_galois_eq_lem_7100 c).x = (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_1008 C.polynomial_rings_mem_of_has_deriv_deriv_lem c := by
  rw [C.val_fld_4152.matrix_linear_eq_lem_1500, ArtinGaloisNs1914.artin_galois_eq_lem_1718, C.convex_measure_mem_lem_62, C.artin_galois_eq_of_prime_lem_52]

private theorem artin_galois_eq_lem_8466 : C.M.red (C.val_fld_4152.artin_galois_eq_lem_7100 c).y = (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_378 C.polynomial_rings_mem_of_has_deriv_deriv_lem c := by
  rw [C.val_fld_4152.matrix_linear_eq_lem_2034, ArtinGaloisNs1914.artin_galois_eq_lem_1718, C.convex_measure_mem_lem_62, C.artin_galois_eq_of_prime_lem_52]

private theorem artin_galois_eq_lem_5048 : coeff_nat_deg_mem_lem (C.val_fld_4152.artin_galois_eq_lem_7100 c).G = (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).mvpolyPolyDef_636 c := by
  rw [C.val_fld_4152.matrix_linear_eq_lem_11646, WittSubspaceNs8.matrix_linear_eq_lem_2970, ArtinGaloisNs1914.artin_galois_eq_lem_1718]

end ArtinGaloisNs1914

private theorem ArtinGaloisNs1914.artin_galois_prop_lem_2238 (C : ArtinGaloisNs1914 b x) (c c' : s.σ.Γ) :
    IsUnit (aevalAeval (C.val_fld_4152.artin_galois_eq_lem_7100 c).x (C.val_fld_4152.artin_galois_eq_lem_7100 c).y ((b.schemesCurvesDef_528 x.matrixMvpolyPolyDef).coreArithmeticDef_472 c (s.σ.s c' 0))) := by
  obtain ⟨κ, -, core_arithmetic_eq_lem_15176⟩ := C.val_fld_4152.factor_zeros_in_closed_ball c
  have hu := C.val_fld_4152.matrix_linear_eq_lem_14062 c'
  rw [show WittSubspaceNs8.matrixLinearDef_334 (b.schemesCurvesDef_528 x.matrixMvpolyPolyDef).core C.M.coord C.z (c', 0) =
    aevalAeval C.M.coord C.z (WittSubspaceNs8.coreArithmeticDef_2572 (b.schemesCurvesDef_528 x.matrixMvpolyPolyDef).core (s.σ.s c' 0)) from rfl, core_arithmetic_eq_lem_15176] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem CoreArithmeticNs244.ArtinGaloisNs2492.artin_galois_prop_lem_3062 (h : P.ArtinGaloisNs2492 b c c' e) (he : 0 < e) (C : ArtinGaloisNs1914 b x) :
    (P.artinGaloisDef_136 b c e x.matrixMvpolyPolyDef).CoreArithmeticNs294 (C.val_fld_4152.artin_galois_eq_lem_7100 c) (C.val_fld_4152.artin_galois_eq_lem_7100 c') := by
  have hn : (P.artinGaloisDef_136 b c e x.matrixMvpolyPolyDef).n = (P.schemesCurvesDef_528 x.combinatoricsGraphDef_30).n := by
    show P.n.map (wittSubspaceDef_76.comp x.matrixMvpolyPolyDef) = P.n.map x.combinatoricsGraphDef_30
    rw [x.witt_prime_exists_lem]
  have hr := h.map x.combinatoricsGraphDef_30
  refine ⟨(CoreArithmeticNs1012.core_arithmetic_eq_lem_1166 b _ c).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.artin_galois_eq_lem_2290, C.artin_galois_eq_lem_8466, C.artin_galois_eq_lem_5048]
    exact (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).deriv_ne_zero_lem_44 C.polynomial_rings_mem_of_has_deriv_deriv_lem c
  · set u := (C.val_fld_4152.artin_galois_eq_lem_7100 c).x
    set v := (C.val_fld_4152.artin_galois_eq_lem_7100 c).y
    obtain ⟨q, hq⟩ := (h.map x.matrixMvpolyPolyDef).fraction
    have hz : aevalAeval u v ((b.schemesCurvesDef_528 x.matrixMvpolyPolyDef).mvpolyPolyDef_636 c) = 0 := (C.val_fld_4152.artin_galois_eq_lem_7100 c).aeval_eq_zero
    have e1 := congrArg (aevalAeval u v) hq
    rw [map_mul, hz, zero_mul, map_sub, map_mul, map_mul, sub_eq_zero] at e1
    have hx := C.val_fld_4152.matrix_linear_eq_lem_3764 c c'
    refine (C.artin_galois_prop_lem_2238 c c').mul_left_cancel ?_
    show _ * (_ * aevalAeval u v (P.schemesCurvesDef_528 x.matrixMvpolyPolyDef).den) = _ * aevalAeval u v (P.schemesCurvesDef_528 x.matrixMvpolyPolyDef).num
    rw [← e1, ← mul_assoc, mul_comm (aevalAeval u v _) (C.val_fld_4152.artin_galois_eq_lem_7100 c').x]
    exact congrArg (· * _) hx
  · exact (h.detDef_34.coeff_le_lem_2.pow e).map _
  · rw [hn]
    exact hr.nonzero.matrix_linear_ne_zero_lem_18
  · simpa [CoreArithmeticNs244.artinGaloisDef_136] using Polynomial.map_dvd (wittSubspaceDef_76.comp x.matrixMvpolyPolyDef) h.artin_galois_eq_lem_1140
  · intro Q hQx h_nat_deg_hyp_20
    rw [C.artin_galois_eq_lem_2290] at hQx h_nat_deg_hyp_20
    rw [hn] at h_nat_deg_hyp_20
    unfold ArtinGaloisNs228.CoreArithmeticNs3170
    rw [C.artin_galois_eq_lem_2290, C.artin_galois_eq_lem_8466, C.artin_galois_eq_lem_5048]
    exact hr.artin_galois_prop_lem_2620 C.polynomial_rings_mem_of_has_deriv_deriv_lem hQx h_nat_deg_hyp_20
  · intro Q hQ
    rw [C.artin_galois_eq_lem_2290, hn] at hQ
    unfold ArtinGaloisNs228.CoreArithmeticNs3170
    rw [C.artin_galois_eq_lem_2290, C.artin_galois_eq_lem_8466, C.artin_galois_eq_lem_5048]
    exact hr.artin_galois_prop_lem_2324 C.polynomial_rings_mem_of_has_deriv_deriv_lem he hQ
  · rw [C.artin_galois_eq_lem_2290, C.artin_galois_eq_lem_8466]
    obtain ⟨q, hq⟩ := hr.wronskian
    have hz := ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).deriv_ne_zero_lem_44 C.polynomial_rings_mem_of_has_deriv_deriv_lem c).aeval_eq_zero
    have e1 := congrArg (aevalAeval ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_1008 C.polynomial_rings_mem_of_has_deriv_deriv_lem c)
      ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_378 C.polynomial_rings_mem_of_has_deriv_deriv_lem c)) hq
    simp only [map_sub, map_mul, hz, zero_mul, sub_eq_zero, aevalAeval_C] at e1
    dsimp only [CoreArithmeticNs244.artinGaloisDef_136]
    rw [artin_galois_eq_lem_4928, artin_galois_eq_lem_4928, artin_galois_eq_lem_4928, x.witt_prime_exists_lem,
      ← CoreArithmeticNs1012.core_arithmetic_eq_lem_1166]
    rw [CoreArithmeticNs244.poly_coeff_eq_lem_42] at e1
    simpa [CoreArithmeticNs244.schemesCurvesDef_528, Polynomial.map_pow, map_mul, aevalAeval_C] using e1

private theorem artin_galois_eq_lem_7272 {K : Type} [Field K] {sum_eq_lem_636 sj core_arithmetic_eq_lem_18448 IsAbsExistsPred342 d gy u IsCombinatoricsGraphLePred60 : K} {wi polynomialRingsDef_892 m r k : ℕ}
    (hd : d ≠ 0) (ha : core_arithmetic_eq_lem_18448 * d ^ wi = sum_eq_lem_636 * gy ^ (wi * k)) (hb : IsAbsExistsPred342 * d ^ polynomialRingsDef_892 = sj * gy ^ (polynomialRingsDef_892 * k))
    (mvpoly_poly_log_height_exists_lem_14 : gy ^ k * u = IsCombinatoricsGraphLePred60) (hm : wi * m + polynomialRingsDef_892 = r) :
    sum_eq_lem_636 ^ m * sj / d ^ r * IsCombinatoricsGraphLePred60 ^ r = core_arithmetic_eq_lem_18448 ^ m * IsAbsExistsPred342 * u ^ r := by
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hd), ← mvpoly_poly_log_height_exists_lem_14]
  calc sum_eq_lem_636 ^ m * sj * (gy ^ k * u) ^ r = (sum_eq_lem_636 * gy ^ (wi * k)) ^ m * (sj * gy ^ (polynomialRingsDef_892 * k)) * u ^ r := by
        rw [← hm]; ring
    _ = (core_arithmetic_eq_lem_18448 * d ^ wi) ^ m * (IsAbsExistsPred342 * d ^ polynomialRingsDef_892) * u ^ r := by rw [ha, hb]
    _ = core_arithmetic_eq_lem_18448 ^ m * IsAbsExistsPred342 * u ^ r * d ^ r := by rw [← hm]; ring

theorem CoreArithmeticNs244.ArtinGaloisNs2492.artin_galois_eq_lem_6520 (h : P.ArtinGaloisNs2492 b c c' e) (he : 0 < e) (C : ArtinGaloisNs1914 b x)
    {i j : CoreArithmeticStruct508 s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) :
    C.artinGaloisDef_550 i j m = (P.artinGaloisDef_136 b c e x.matrixMvpolyPolyDef).value_2
      ((P.artinGaloisDef_170 b c i j m (p + 1)).map (mapRingHom x.combinatoricsGraphDef_30)) (p + 1) := by
  classical
  have hG : (b.mvpolyPolyDef_636 c).Monic := WittSubspaceNs8.nat_deg_eq_lem_10 b.core c
  have hB : (P.artinGaloisDef_170 b c i j m (p + 1)).map (mapRingHom x.combinatoricsGraphDef_30) =
      ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).coreArithmeticDef_472 c (s.basis i) %ₘ (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).mvpolyPolyDef_636 c) ^ m *
        ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).coreArithmeticDef_472 c (s.basis j) %ₘ (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).mvpolyPolyDef_636 c) *
          (P.schemesCurvesDef_528 x.combinatoricsGraphDef_30).prop_fld_1980 ^ (p + 1) := by
    simp only [CoreArithmeticNs244.artinGaloisDef_170, Polynomial.map_mul, Polynomial.map_pow, map_modByMonic _ hG,
      CoreArithmeticNs1012.core_arithmetic_eq_lem_10068, CoreArithmeticNs1012.core_arithmetic_eq_lem_1166]
    rfl
  have hn : ∀ t : C.polynomial_rings_mem_of_has_deriv_deriv_lem.K, aeval t (P.artinGaloisDef_136 b c e x.matrixMvpolyPolyDef).n = aeval t (P.schemesCurvesDef_528 x.combinatoricsGraphDef_30).n := by
    intro t
    show aeval t (P.n.map (wittSubspaceDef_76.comp x.matrixMvpolyPolyDef)) = aeval t (P.n.map x.combinatoricsGraphDef_30)
    rw [x.witt_prime_exists_lem]
  have hp2 := (Fact.out : p.Prime).two_le
  unfold ArtinGaloisNs1914.artinGaloisDef_550
  refine C.family.artin_galois_eq_lem_8678 C.val_fld_4152.IsMvpolyPolyExistsPred114 (h.artin_galois_prop_lem_3062 he C) ?_ (by omega) ?_
  · rw [C.convex_measure_mem_lem_62]
    exact C.artin_galois_mem_lem hm
  rw [C.artin_galois_eq_lem_2290, C.artin_galois_eq_lem_8466, C.convex_measure_mem_lem_62, hB, hn]
  obtain ⟨q, hq⟩ := (h.map x.combinatoricsGraphDef_30).polar
  have hsep := (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artin_galois_eq_lem_6484 C.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hd := (artin_galois_iff_lem_552 hsep).1 (C.polynomial_rings_mem_of_has_deriv_deriv_lem.witt_subspace_eq_lem_2302.artin_galois_eq_lem_7100 c).IsMvpolyPolyExistsPred114
  have ha := (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).deriv_eq_lem_94 C.polynomial_rings_mem_of_has_deriv_deriv_lem c i
  have hb := (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).deriv_eq_lem_94 C.polynomial_rings_mem_of_has_deriv_deriv_lem c j
  have hz := ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).deriv_ne_zero_lem_44 C.polynomial_rings_mem_of_has_deriv_deriv_lem c).aeval_eq_zero
  have absDef_164 : ∀ N : (MatrixLinearNs370.AlgClosureLoc6 p)[X][Y],
      aevalAeval ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_1008 C.polynomial_rings_mem_of_has_deriv_deriv_lem c) ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_378 C.polynomial_rings_mem_of_has_deriv_deriv_lem c)
        (N %ₘ (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).mvpolyPolyDef_636 c) =
      aevalAeval ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_1008 C.polynomial_rings_mem_of_has_deriv_deriv_lem c) ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_378 C.polynomial_rings_mem_of_has_deriv_deriv_lem c) N := by
    intro N
    rw [modByMonic_eq_sub_mul_div N ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).mvpolyPolyDef_636 c), map_sub, map_mul, hz, zero_mul, sub_zero]
  have mvpoly_poly_log_height_exists_lem_14 := congrArg
    (aevalAeval ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_1008 C.polynomial_rings_mem_of_has_deriv_deriv_lem c) ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_378 C.polynomial_rings_mem_of_has_deriv_deriv_lem c)) hq
  simp only [map_sub, map_mul, map_pow, hz, zero_mul, sub_eq_zero, aevalAeval_C] at mvpoly_poly_log_height_exists_lem_14
  simp only [map_mul, map_pow, absDef_164]
  exact artin_galois_eq_lem_7272 hd ha hb mvpoly_poly_log_height_exists_lem_14 hm

end Arithmetic2.CurveReduction
