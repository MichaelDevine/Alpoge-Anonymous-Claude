module
public import Proofs.MatrixLinear.CurveReductionAbelianHeightsExists
public import Proofs.ArtinGalois.CurveReductionLeMvpolyPolyPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField AbcStatement Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

section Local

variable {k L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]

private theorem nat_deg_le_lem_76 {U V : L} {G : k[X][Y]} (matrix_linear_eq_lem_8968 : ArtinGaloisNs1122 U V G) {P : CoreArithmeticNs226 k L}
    (hU : P.1 U ≤ 1) : artinGaloisDef_216 k U P ≤ G.natDegree - 1 := by
  have hs := CoreArithmeticNs226.schemes_curves_le_lem_178 P hU
  have core_arithmetic_eq_zero_lem_46 : U - algebraMap k L (P.ev U) ≠ 0 := fun h0 =>
    matrix_linear_eq_lem_8968.transcendental (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.nat_deg_exists_lem (U - algebraMap k L (P.ev U)) := (P.val_lt_lem_2 core_arithmetic_eq_zero_lem_46).2 hs
  have hle := finrank_le_lem_216 matrix_linear_eq_lem_8968.transcendental P (P.ev U)
  rw [← matrix_linear_eq_lem_8968.natDegree_eq] at hle
  have h_step_hyp_30152 := (artin_galois_ne_zero_lem_544 P core_arithmetic_eq_zero_lem_46 (Int.cast_ne_zero.2 hpos.ne')).2
  rw [map_sub, Derivation.map_algebraMap, sub_zero] at h_step_hyp_30152
  rw [artinGaloisDef_216, h_step_hyp_30152]
  omega

private theorem deriv_nat_deg_mem_lem {U V : L} {G : k[X][Y]} (matrix_linear_eq_lem_8968 : ArtinGaloisNs1122 U V G) (hsep : IsDerivCoeffExistsPred2 k U)
    (hd : ArtinGaloisNs2758 G.natDegree G) (hG : aevalAeval U V (derivative G) ≠ 0) {m : ℕ} (hm : 0 < m) {h : L}
    (hh : h ∈ submoduleDef_316 k U m) :
    h * aevalAeval U V (derivative G) ^ (m * G.natDegree - 1) ∈
      matrixDef_200 ((((m * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (val_iff_lem_160 k U)⁻) := by
  set n := G.natDegree
  set CoreArithmeticNs1036 := aevalAeval U V (derivative G)
  have hn1 : 1 ≤ n := matrix_linear_eq_lem_8968.nat_deg_lt_lem
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' (by omega))
  rcases eq_or_ne h 0 with rfl | infPlaceFinPlaceDiscrDef
  · rw [zero_mul]
    exact zero_mem _
  have h_le_hyp_6554 : U ≠ 0 := by
    rintro rfl
    exact matrix_linear_eq_lem_8968.transcendental isAlgebraic_zero
  have hV := artin_galois_mem_of_nat_deg_lem_2 h_le_hyp_6554 matrix_linear_eq_lem_8968.monic hd matrix_linear_eq_lem_8968.aeval_eq_zero
  have h_eq_hyp_9156 := Finsupp.le_def.1 ((artin_galois_iff_lem_658 hG).1 (artin_galois_mem_lem_1054 h_le_hyp_6554 hV hd.mvpoly_poly_deriv_mem_lem))
  have h_step_hyp_1130 := Finsupp.le_def.1 ((artin_galois_iff_lem_658 infPlaceFinPlaceDiscrDef).1 hh)
  rw [artin_galois_iff_lem_658 (mul_ne_zero infPlaceFinPlaceDiscrDef (pow_ne_zero _ hG)), Finsupp.le_def]
  intro P
  have a1 := h_step_hyp_1130 P
  have a2 := h_eq_hyp_9156 P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    smul_eq_mul, supp_eq_lem_4, artin_galois_ne_zero_lem_34 hsep] at a1 a2 ⊢
  rw [P.artin_galois_ne_zero_lem_4 infPlaceFinPlaceDiscrDef (pow_ne_zero _ hG), ← zpow_natCast, P.artin_galois_eq_zero_lem_668]
  have hneg : (val_iff_lem_160 k U)⁻ P = max (-P.nat_deg_exists_lem U) 0 := by
    rw [← supp_eq_lem_4 (k := k)]
    rfl
  rw [hneg] at a2 ⊢
  have hM : ((m * n - 1 : ℕ) : ℤ) = m * n - 1 := by push_cast [Nat.cast_sub hmn]; ring
  have hn' : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  push_cast [Nat.cast_mul, hM, hn'] at a2 ⊢
  have prop_fld_1538 : (0 : ℤ) ≤ m * n - 1 := by rw [← hM]; positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  by_cases hU : P.1 U ≤ 1
  · have hUo : 0 ≤ P.nat_deg_exists_lem U := (P.val_eq_zero_lem_16 U).2 hU
    rw [max_eq_right (by omega)] at a2 ⊢
    have hV' := artin_galois_le_lem_34 P matrix_linear_eq_lem_8968.monic matrix_linear_eq_lem_8968.aeval_eq_zero hU
    have h_le_hyp_14222 := artin_galois_le_lem_358 P hU hV' (derivative G)
    have h_ne_zero_hyp_72 : 0 ≤ P.nat_deg_exists_lem CoreArithmeticNs1036 := (P.val_eq_zero_lem_16 _).2 h_le_hyp_14222
    by_cases h_step_hyp_58940 : P.1 CoreArithmeticNs1036 = 1
    · have h0 := ArtinGaloisNs3078.artin_galois_eq_zero_lem_84 ⟨hU, h_step_hyp_58940⟩ matrix_linear_eq_lem_8968.monic matrix_linear_eq_lem_8968.aeval_eq_zero matrix_linear_eq_lem_8968.artin_galois_eq_lem_5068
      rw [h0] at a1
      nlinarith [mul_nonneg prop_fld_1538 h_ne_zero_hyp_72]
    · have h_le_hyp_13022 : 1 ≤ P.nat_deg_exists_lem CoreArithmeticNs1036 := (P.val_lt_lem_2 hG).2 (lt_of_le_of_ne h_le_hyp_14222 h_step_hyp_58940)
      have hdx := nat_deg_le_lem_76 matrix_linear_eq_lem_8968 hU
      have h_mem_hyp_1130 : artinGaloisDef_216 k U P ≤ (n : ℤ) - 1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left h_mem_hyp_1130 hm0, mul_le_mul_of_nonneg_left h_le_hyp_13022 prop_fld_1538]
  · have h_lt_hyp_1092 : P.nat_deg_exists_lem U < 0 := lt_of_not_ge (mt (P.val_eq_zero_lem_16 U).1 hU)
    rw [max_eq_left (by omega)] at a2 ⊢
    have hdx := (artin_galois_ne_zero_lem_544 P h_le_hyp_6554 (Int.cast_ne_zero.2 h_lt_hyp_1092.ne)).2
    change artinGaloisDef_216 k U P = _ at hdx
    rw [hdx] at a1
    nlinarith [mul_nonneg prop_fld_1538 a2, mul_nonneg hm0 (show (0 : ℤ) ≤ 1 - P.nat_deg_exists_lem U by omega)]

end Local

namespace SchemesCurvesNs262

variable {g d : ℕ} {X : SchemesCurvesNs262 g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

omit [Fintype α] in
private theorem matrix_linear_eq_lem_4192 (f : Fin 3 → X.K) :
    artinGaloisDef_278 (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (artinGaloisDef_278 f) := by
  simp [artinGaloisDef_278]

omit [Fintype α] in
private theorem matrix_linear_eq_lem_6620 (f : Fin 3 → X.K) :
    artinGaloisDef_1564 (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (artinGaloisDef_1564 f) := by
  simp [artinGaloisDef_1564]

private theorem matrix_linear_eq_lem_11684 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [(monomial j).map_add, Polynomial.map_add, map_add, map_add, hp, hq]
      exact (map_add _ _ _).symm
    | monomial i b =>
      simp [← IsScalarTower.algebraMap_apply]

private theorem PolynomialRingsNs2092.core_arithmetic_eq_lem_24 (h : X.PolynomialRingsNs2092 e la G) :
    ArtinGaloisNs1122 (algebraMap X.K X.L (artinGaloisDef_278 (artinGaloisDef_1340 e la))) (algebraMap X.K X.L (artinGaloisDef_1564 (artinGaloisDef_1340 e la)))
      (G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) ∧
    IsDerivCoeffExistsPred2 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (artinGaloisDef_278 (artinGaloisDef_1340 e la))) ∧
    ArtinGaloisNs2758 (G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))).natDegree
      (G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) := by
  have h' : ArtinGaloisNs2528 _ _ _ := h
  have h1 := h'.CombinatoricsGraphNs350
  have h2 := h'.IsMvpolyPolyExistsPred114
  rw [matrix_linear_eq_lem_4192, matrix_linear_eq_lem_6620] at h1
  rw [matrix_linear_eq_lem_4192] at h2
  exact ⟨h1, h2, h'.nat_deg_fld_2⟩

theorem PolynomialRingsNs2092.matrix_linear_exists_lem_832 (hg : 2 ≤ g) (h : X.PolynomialRingsNs2092 e la G) {k : ℕ} (hk : 0 < k) {s : X.K}
    (hs : s ∈ X.SchemesCurvesStruct118 k) :
    ∃ N, X.DerivInjStruct2 (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) G k s N := by
  have : CharZero X.convex_measure_eq_lem_122 := charZero_of_injective_algebraMap (algebraMap X.F X.convex_measure_eq_lem_122).injective
  obtain ⟨matrix_linear_eq_lem_8968, hsep, hd⟩ := h.core_arithmetic_eq_lem_24
  obtain ⟨-, h_ne_zero_hyp_1506, hD0⟩ := h.matrix_linear_ne_zero_lem_18
  set u := artinGaloisDef_278 (artinGaloisDef_1340 e la)
  set v := artinGaloisDef_1564 (artinGaloisDef_1340 e la)
  set n := 8 * g - 8
  have hinj : Function.Injective (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)) :=
    Polynomial.map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective
  have hn : (G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))).natDegree = n := by
    rw [natDegree_map_eq_of_injective hinj, h.coeff_nat_deg_eq_lem hg]
  have h_tendsto_hyp_40 : aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v)
      (derivative (G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)))) =
      algebraMap X.K X.L (aevalAeval u v (derivative G)) := by
    rw [derivative_map, matrix_linear_eq_lem_11684]
  have h_eq_hyp_2474 := artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L X.transcendental
  have hdu := artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L X.transcendental u
  have hh := (artin_galois_iff_lem_534 h_eq_hyp_2474 hsep k _).1 (artin_galois_iff_lem_2.1 hs)
  have hw := deriv_nat_deg_mem_lem matrix_linear_eq_lem_8968 hsep hd (by rw [h_tendsto_hyp_40]; exact (_root_.map_ne_zero _).2 h_ne_zero_hyp_1506) hk hh
  obtain ⟨q, hq, h_step_hyp_9328, h_step_hyp_14030⟩ := matrix_linear_eq_lem_8968.deriv_deg_nat_deg_lt_lem_2 hd hsep hw
  rw [hn] at h_step_hyp_9328 h_step_hyp_14030
  have matrix_linear_eq_lem_14132 : 1 ≤ k * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk.ne' (by omega))
  obtain ⟨N, hN, hNe⟩ := matrix_linear_eq_lem_8968.witt_subspace_exists_of_supp_lem (F := X.F) hq
    (w := s * aevalAeval u v (derivative G) ^ (k * n) / matrixLinearDef_196 X.F X.x u ^ k) (by
      obtain ⟨j, hj⟩ : ∃ j, k * n = j + 1 := ⟨k * n - 1, by omega⟩
      rw [← h_step_hyp_14030, h_tendsto_hyp_40, hj, Nat.add_sub_cancel, map_div₀, map_mul, map_pow, map_pow, hdu, pow_succ]
      ring)
  refine ⟨N, ⟨?_, ?_, ?_⟩⟩
  · rw [← hN, degree_map_eq_of_injective hinj, hn] at hq
    exact hq
  · refine (ArtinGaloisNs2758.matrix_linear_prop_of_mvpoly_poly_lem (algebraMap X.F X.convex_measure_eq_lem_122).injective (hN ▸ h_step_hyp_9328)).mono ?_
    have hn1 : 1 ≤ n := by omega
    zify [hn1, matrix_linear_eq_lem_14132, le_add_left hn1]
    nlinarith
  · rw [hNe, div_mul_cancel₀ _ (pow_ne_zero _ hD0)]

private theorem PolynomialRingsNs2092.matrix_linear_le_lem_1904 (h : X.PolynomialRingsNs2092 e la G) {k : ℕ} {s : X.K} {N : X.F[X][Y]}
    (hN : X.DerivInjStruct2 (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) G k s N) (hs : s ≠ 0)
    {P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L}
    (hP : ArtinGaloisNs3078 (algebraMap X.K X.L (artinGaloisDef_278 (artinGaloisDef_1340 e la))) (algebraMap X.K X.L (artinGaloisDef_1564 (artinGaloisDef_1340 e la)))
      (G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) P) :
    0 ≤ P.nat_deg_exists_lem (algebraMap X.K X.L s) + k * artinGaloisDef_216 X.convex_measure_eq_lem_122 (algebraMap X.K X.L X.x) P := by
  obtain ⟨matrix_linear_eq_lem_8968, hsep, -⟩ := h.core_arithmetic_eq_lem_24
  have h_eq_hyp_2474 := artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L X.transcendental
  have e1 := congrArg (algebraMap X.K X.L) hN.eq
  simp only [map_mul, map_pow] at e1
  rw [artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L X.transcendental, ← matrix_linear_eq_lem_11684, ← matrix_linear_eq_lem_11684,
    ← derivative_map] at e1
  set CoreArithmeticNs1036 := aevalAeval (algebraMap X.K X.L (artinGaloisDef_278 (artinGaloisDef_1340 e la)))
    (algebraMap X.K X.L (artinGaloisDef_1564 (artinGaloisDef_1340 e la))) (derivative (G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))))
  have hP2 : P.1 CoreArithmeticNs1036 = 1 := hP.2
  have h_tendsto_hyp_40 : P.nat_deg_exists_lem CoreArithmeticNs1036 = 0 := by simp [CoreArithmeticNs226.nat_deg_exists_lem, hP2]
  have h_step_hyp_56316 : CoreArithmeticNs1036 ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hP2
    exact zero_ne_one hP2
  have hr : algebraMap X.K X.L s * CoreArithmeticNs1036 ^ (k * (8 * g - 8)) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).2 hs) (pow_ne_zero _ h_step_hyp_56316)
  rw [← e1] at hr
  have o := congrArg P.nat_deg_exists_lem e1
  rw [P.artin_galois_ne_zero_lem_4 (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr), P.artin_galois_ne_zero_lem_4 ((_root_.map_ne_zero _).2 hs)
    (pow_ne_zero _ h_step_hyp_56316), ← zpow_natCast, P.artin_galois_eq_zero_lem_668, ← zpow_natCast, P.artin_galois_eq_zero_lem_668, h_tendsto_hyp_40] at o
  have h_step_hyp_12358 := (P.val_eq_zero_lem_16 _).2 (artin_galois_le_lem_358 P hP.1
    (artin_galois_le_lem_34 P matrix_linear_eq_lem_8968.monic matrix_linear_eq_lem_8968.aeval_eq_zero hP.1)
    (N.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))))
  have hU := ArtinGaloisNs3078.artin_galois_eq_zero_lem_84 hP matrix_linear_eq_lem_8968.monic matrix_linear_eq_lem_8968.aeval_eq_zero matrix_linear_eq_lem_8968.artin_galois_eq_lem_5068
  have matrix_linear_le_lem_250 := congrArg (· P) (artin_galois_eq_lem_1198 h_eq_hyp_2474 hsep)
  simp only [Finsupp.coe_add, Pi.add_apply, supp_eq_lem_4, artin_galois_ne_zero_lem_34 h_eq_hyp_2474, artin_galois_ne_zero_lem_34 hsep, hU] at matrix_linear_le_lem_250
  have hD : P.nat_deg_exists_lem (matrixLinearDef_196 X.convex_measure_eq_lem_122 (algebraMap X.K X.L X.x) (algebraMap X.K X.L (artinGaloisDef_278 (artinGaloisDef_1340 e la)))) =
      -artinGaloisDef_216 X.convex_measure_eq_lem_122 (algebraMap X.K X.L X.x) P := by omega
  rw [hD] at o
  linarith

theorem matrix_linear_mem_lem_2102 (h : X.PolynomialRingsNs2092 e la G) (h' : X.PolynomialRingsNs2092 e la' G')
    (hcov : X.CoreArithmeticNs150 e la la' G G') {k : ℕ} {s : X.K} {N N' : X.F[X][Y]}
    (hN : X.DerivInjStruct2 (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) G k s N)
    (hN' : X.DerivInjStruct2 (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) G' k s N') : s ∈ X.SchemesCurvesStruct118 k := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact zero_mem _
  have h_eq_hyp_2474 := artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L X.transcendental
  rw [artin_galois_iff_lem_2, submoduleDef_316, artin_galois_iff_lem_658 ((_root_.map_ne_zero _).2 hs), Finsupp.le_def]
  intro P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul,
    supp_eq_lem_4, artin_galois_ne_zero_lem_34 h_eq_hyp_2474]
  rcases hcov P with hP | hP
  · exact h.matrix_linear_le_lem_1904 hN hs hP
  · exact h'.matrix_linear_le_lem_1904 hN' hs hP

omit [Fintype α] in
theorem matrix_linear_eq_of_submodule_lem_38 (hg : 2 ≤ g) (he : Submodule.span X.F (Set.range e) = X.SchemesCurvesStruct118 4) {s₀ s : X.K}
    (hs₀ : s₀ ≠ 0) (h : ∀ a, s * (e a / s₀) ∈ X.SchemesCurvesStruct118 4) : ∃ t : X.F, s = t • s₀ := by
  have h_mem_hyp_2074 := submodule_eq_lem_48 (k := X.convex_measure_eq_lem_122) (L := X.L) X.transcendental he
  have IsPolyCoeffNatDegLePred6 : 2 * (genus X.convex_measure_eq_lem_122 X.L : ℤ) ≤ X.abelian_heights_exists_lem_138.degree := by
    rw [deg_eq_lem_48 hg, X.finrank_mem_lem_8]
    omega
  set f := s / s₀
  have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : s = f * s₀ := (div_mul_cancel₀ s hs₀).symm
  have h_step_hyp_59630 (P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L) : 0 ≤ P.nat_deg_exists_lem (algebraMap X.K X.L f) := by
    rcases eq_or_ne f 0 with hf | hf
    · simp [hf, CoreArithmeticNs226.nat_deg_exists_lem]
    obtain ⟨ε, hε, hε0, h_step_hyp_23330⟩ := artin_galois_exists_of_deg_lem_2 IsPolyCoeffNatDegLePred6 {P}
    have h_eq_hyp_8280 := h_step_hyp_23330 P (Finset.mem_singleton_self P)
    obtain ⟨a, ha⟩ : ∃ a, algebraMap X.K X.L (e a) ∉ matrixDef_200 (X.abelian_heights_exists_lem_138 - IsConvexMeasureExistsPred2 P) := by
      by_contra! core_arithmetic_eq_lem_7230
      have hle : matrixDef_200 X.abelian_heights_exists_lem_138 ≤ matrixDef_200 (X.abelian_heights_exists_lem_138 - IsConvexMeasureExistsPred2 P) := by
        change submoduleDef_316 _ _ 4 ≤ _
        rw [← h_mem_hyp_2074]
        exact Submodule.span_le.2 (Set.range_subset_iff.2 core_arithmetic_eq_lem_7230)
      have := Finsupp.le_def.1 ((artin_galois_iff_lem_658 hε0).1 (hle hε)) P
      simp [supp_eq_lem_4, h_eq_hyp_8280] at this
    have hmem : algebraMap X.K X.L (e a) ∈ matrixDef_200 X.abelian_heights_exists_lem_138 := by
      change _ ∈ submoduleDef_316 _ _ 4
      rw [← h_mem_hyp_2074]
      exact Submodule.subset_span ⟨a, rfl⟩
    have h_step_hyp_15346 : algebraMap X.K X.L (e a) ≠ 0 := fun h0 => ha (h0 ▸ zero_mem _)
    have h_dvd_hyp_70 : P.nat_deg_exists_lem (algebraMap X.K X.L (e a)) ≤ -X.abelian_heights_exists_lem_138 P := by
      by_contra! hlt
      apply ha
      rw [artin_galois_iff_lem_658 h_step_hyp_15346, Finsupp.le_def]
      intro Q
      have := Finsupp.le_def.1 ((artin_galois_iff_lem_658 h_step_hyp_15346).1 hmem) Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          supp_eq_lem_4, Finsupp.single_eq_same] at this ⊢
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          supp_eq_lem_4] at this ⊢
        have matrix_linear_exists_lem_288 : (IsConvexMeasureExistsPred2 P) Q = 0 := Finsupp.single_eq_of_ne hQ
        omega
    have mvpoly_poly_tot_deg_le_lem_206 : algebraMap X.K X.L (f * e a) ∈ matrixDef_200 X.abelian_heights_exists_lem_138 := by
      have := h a
      rw [show s * (e a / s₀) = f * e a by ring] at this
      exact this
    have h_le_hyp_8228 : algebraMap X.K X.L f ≠ 0 := (_root_.map_ne_zero _).2 hf
    rw [map_mul] at mvpoly_poly_tot_deg_le_lem_206
    have := Finsupp.le_def.1 ((artin_galois_iff_lem_658 (mul_ne_zero h_le_hyp_8228 h_step_hyp_15346)).1 mvpoly_poly_tot_deg_le_lem_206) P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, supp_eq_lem_4,
      P.artin_galois_ne_zero_lem_4 h_le_hyp_8228 h_step_hyp_15346] at this
    omega
  have h_step_hyp_42908 : val_iff_lem_160 X.convex_measure_eq_lem_122 (algebraMap X.K X.L f) = 0 :=
    (artin_galois_eq_of_deg_lem_12 (Finsupp.le_def.2 fun P => by simpa [supp_eq_lem_4] using h_step_hyp_59630 P)
      (by rw [deriv_deg_le_of_mvpoly_poly_lem]; simp)).symm
  obtain ⟨c, hc⟩ := artin_galois_iff_lem_718.1 h_step_hyp_42908
  have hmem : f ∈ Submodule.span X.F (Set.range fun _ : Unit => (1 : X.K)) := by
    refine submodule_mem_lem_246 (k := X.convex_measure_eq_lem_122) (L := X.L) ?_
    have hc1 : algebraMap X.convex_measure_eq_lem_122 X.L c = c • algebraMap X.K X.L 1 := by
      rw [map_one, Algebra.algebraMap_eq_smul_one]
    rw [← hc, hc1]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span (Set.mem_range_self (f := fun _ : Unit => algebraMap X.K X.L 1) ()))
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1140, ← ht, smul_one_mul]⟩

end SchemesCurvesNs262

end Arithmetic2.CurveReduction
