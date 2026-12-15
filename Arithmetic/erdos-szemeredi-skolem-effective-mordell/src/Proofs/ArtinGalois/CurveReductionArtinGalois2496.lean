module
public import Proofs.ArtinGalois.CurveReductionArtinGalois754
public import Proofs.ArtinGalois.CurveReductionDerivCoeffEq
public import Proofs.ArtinGalois.CurveReductionDetCardEq

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

private theorem Frame.artin_galois_prop_lem_2496 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.LinearRecurrenceNs y) (P : F[X][Y]) : η.LinearRecurrenceNs (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (hy.pow n)
    have hmem : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : Algebra.adjoin F {η.T}))

theorem Frame.LinearRecurrenceNs.deriv_deg_nat_deg_lt_lem_2 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {η : Frame F K} {y : K} {G : F[X][Y]} (h : ArtinGaloisNs1122 η.T y G) {u : K} (hu : η.LinearRecurrenceNs u) :
    ∃ N : F[X][Y], N.degree < G.natDegree ∧ aevalAeval η.T y N = u * aevalAeval η.T y (derivative G) := by
  have hy : η.LinearRecurrenceNs y := Frame.polynomial_rings_iff_of_coeff_lem.2 ⟨G, h.monic, h.aeval_eq_zero⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Algebra.IsSeparable F⟮η.T⟯ K := Algebra.IsSeparable.of_integral _ _
  have key := deriv_nat_deg_sum_mem_lem (K := F⟮η.T⟯) h.artin_galois_eq_lem_5842 u
  rw [h.matrix_linear_eq_of_lin_indep_nat_deg_lem, h.monic.natDegree_map] at key
  have hw : ∀ j, η.LinearRecurrenceNs (u * aevalAeval η.T y (coeffDef_54 G j)) := fun j =>
    IsIntegral.mul hu (Frame.artin_galois_prop_lem_2496 hy _)
  refine ⟨∑ j ∈ Finset.range G.natDegree,
    monomial j (η.artinGaloisDef_116 (u * aevalAeval η.T y (coeffDef_54 G j))), ?_, ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.1 hj
    exact coeff_monomial_of_ne _ (by omega)
  · rw [← artin_galois_eq_lem_234 η.T y (derivative G), ← derivative_map, key, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [artin_galois_eq_lem_2144, artin_galois_eq_lem_234, Frame.LinearRecurrenceNs.prod_mem_lem_156 (hw j),
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    congr 1
    rw [← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]

private theorem inj_prop_lem_130 {F K : Type} [Field F] [Field K] [Algebra F K] {x : K}
    (hx : Transcendental F x) : Function.Injective (aeval (R := F) (AdjoinSimple.gen F x)) := by
  refine Function.Injective.of_comp (f := algebraMap F⟮x⟯ K) ?_
  convert transcendental_iff_injective.1 hx using 1
  ext p
  rw [Function.comp_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e) (A B : s.σ.Γ)

private theorem artin_galois_eq_lem_3658 (c : s.σ.Γ) : ArtinGaloisNs1122 (C.artinGaloisDef_1550 c) (C.artinGaloisDef_428 c) (C.G c) :=
  (C.schemes_curves_mem_lem_198 c).artin_galois_eq_lem_3658

private theorem nat_deg_exists_lem_14 (c : s.σ.Γ) : (C.G c).natDegree = s.σ.coreArithmeticDef_362 :=
  (C.schemes_curves_mem_lem_198 c).coeff_nat_deg_eq_lem s.σ.two_le

theorem artin_galois_exists_lem_272 (j : Fin 3) :
    ∃ N, C.ArtinGaloisNs666 A N (C.artinGaloisDef_1590 A B j * C.matrixDef_20 A) ∧ ArtinGaloisNs2758 s.σ.coreArithmeticDef_362 N := by
  have hB : ArtinGaloisNs2528 _ _ _ := C.schemes_curves_mem_lem_198 B
  have hs : artinGaloisDef_1340 e (la B) j ∈ X.SchemesCurvesStruct118 4 := hB.mem j
  obtain ⟨N, hN, hT, he⟩ := (C.schemes_curves_mem_lem_198 A).mvpoly_poly_exists_lem_32 s.σ.two_le hs
  exact ⟨N, ⟨hN, he.symm⟩, hT⟩

theorem ArtinGaloisNs666.convex_measure_mem_lem_14 {N N' : X.F[X][Y]} {u : X.K} (h : C.ArtinGaloisNs666 A N u)
    (h' : C.ArtinGaloisNs666 A N' u) : N = N' := by
  refine sub_eq_zero.1 ((C.artin_galois_eq_lem_3658 A).artin_galois_eq_zero_of_deg_nat_deg_lem_2 ?_ (by rw [map_sub, h.eq, h'.eq, sub_self]))
  rw [C.nat_deg_exists_lem_14 A]
  exact (degree_sub_le _ _).trans_lt (max_lt h.degree_lt h'.degree_lt)

theorem artin_galois_prop_lem_1964 (N : X.F[X][Y]) :
    C.ArtinGaloisNs666 A (N %ₘ C.G A) (aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) N) := by
  have hp := C.artin_galois_eq_lem_3658 A
  refine ⟨?_, ?_⟩
  · rw [← C.nat_deg_exists_lem_14 A]
    exact (degree_modByMonic_lt N hp.monic).trans_eq (degree_eq_natDegree hp.monic.ne_zero)
  · conv_rhs => rw [← modByMonic_add_div N (C.G A)]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]

theorem artin_galois_eq_lem_4608 : algebraMap X.K X.L (C.artinGaloisDef_350 A B) =
    derivNatDegDef (fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la B) i))
      ((C.G B).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) /
        algebraMap X.K X.L (artinGaloisDef_1340 e (la A) 0) ^ s.σ.coreArithmeticDef_362 := by
  rw [derivNatDegDef, natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective),
    C.nat_deg_exists_lem_14 B, derivative_map, MatrixLinearNs112.artin_galois_eq_lem_8688, artinGaloisDef_278, artinGaloisDef_1564, ← map_div₀, ← map_div₀,
    ← MatrixLinearNs112.artin_galois_eq_lem_4080, artinGaloisDef_350, artinGaloisDef_1590, map_mul, map_pow, map_div₀, div_pow,
    div_mul_eq_mul_div]
  rfl

theorem artin_galois_eq_lem_9900 : (C.matrixDef_10 (.inl A)).MatrixLinearNs102 s.σ.coreArithmeticDef_362 (C.artinGaloisDef_350 A B) := by
  refine Frame.artin_galois_prop_lem_1390 X.convex_measure_eq_lem_122 X.L fun P => ?_
  have hA : ArtinGaloisNs2528 _ _ _ := C.schemes_curves_mem_lem_198 A
  have hB : ArtinGaloisNs2528 _ _ _ := C.schemes_curves_mem_lem_198 B
  have hmem := hB.nat_deg_mem_lem_4
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective),
    C.nat_deg_exists_lem_14 B] at hmem
  have h2 := (hA.matrix_linear_iff_lem_174 s.σ.coreArithmeticDef_362 _).1 hmem
  rw [← C.artin_galois_eq_lem_4608 A B, artinGaloisDef_278, ← map_div₀] at h2
  change algebraMap X.K X.L (C.artinGaloisDef_350 A B) ∈
    matrixDef_200 ((s.σ.coreArithmeticDef_362 : ℤ) • (val_iff_lem_160 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (C.matrixDef_10 (.inl A)).T))⁻) at h2
  set a := P.nat_deg_exists_lem (algebraMap X.K X.L (C.matrixDef_10 (.inl A)).T)
  have artin_galois_exists_of_submodule_matrix_lem : min 0 a = -max (-a) 0 := by omega
  rcases eq_or_ne (algebraMap X.K X.L (C.artinGaloisDef_350 A B)) 0 with h0 | h0
  · rw [h0, CoreArithmeticNs226.nat_deg_exists_lem, map_zero, WithZero.log_zero, neg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (min_le_left _ _)
  · have h3 := (artin_galois_iff_lem_798 h0).1 h2 P
    rw [Finsupp.smul_apply, smul_eq_mul, negPart_def, Finsupp.sup_apply, Finsupp.neg_apply,
      Finsupp.zero_apply, supp_eq_lem_4] at h3
    rw [artin_galois_exists_of_submodule_matrix_lem]
    linarith

theorem coeff_eq_lem_850 {N : X.F[X][Y]} (hN : C.ArtinGaloisNs666 A N (C.artinGaloisDef_350 A B * C.matrixDef_20 A)) :
    (-1) ^ s.σ.coreArithmeticDef_362 * (C.artinGaloisDef_1290 A B).coeff 0 * C.matrix_linear_eq_lem_10600 A =
      resultant (C.G A) N s.σ.coreArithmeticDef_362 s.σ.coreArithmeticDef_362 := by
  have hp := C.artin_galois_eq_lem_3658 A
  have hreg : (C.matrixDef_10 (.inl A)).LinearRecurrenceNs (C.artinGaloisDef_350 A B) := (C.artin_galois_eq_lem_9900 A B).1
  have IsPolyCoeffNatDegLePred6 : (C.matrixDef_10 (.inl A)).degree_2 = s.σ.coreArithmeticDef_362 := by
    rw [witt_subspace_le_lem_918, ArtinGaloisNs502.coreArithmeticDef_238, Sum.elim_inl, mul_one]
  have hnorm : Algebra.norm X.F⟮C.artinGaloisDef_1550 A⟯ (C.artinGaloisDef_350 A B) =
      (-1) ^ s.σ.coreArithmeticDef_362 * aeval (AdjoinSimple.gen X.F (C.artinGaloisDef_1550 A)) ((C.artinGaloisDef_1290 A B).coeff 0) := by
    have := hreg.det_sum_eq_of_poly_finrank_lem
    rw [IsPolyCoeffNatDegLePred6] at this
    exact this
  have hres := hp.nat_deg_eq_lem_178 N (natDegree_le_of_degree_le hN.degree_lt.le)
  have hdisc := hp.nat_deg_eq_lem_178 (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.nat_deg_exists_lem_14 A] at hres hdisc
  rw [hN.eq, map_mul, hnorm] at hres
  apply inj_prop_lem_130 hp.transcendental
  rw [map_mul, map_mul, map_pow, map_neg, map_one, hres]
  rw [← hdisc]
  rfl

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 : C.matrix_linear_eq_lem_10600 A ≠ 0 := by
  intro h0
  have hp := C.artin_galois_eq_lem_3658 A
  have := hp.matrix_linear_eq_lem_48
  have hdisc := hp.nat_deg_eq_lem_178 (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.nat_deg_exists_lem_14 A] at hdisc
  change aeval _ (C.matrix_linear_eq_lem_10600 A) = _ at hdisc
  rw [h0, map_zero] at hdisc
  exact Algebra.norm_ne_zero_iff.2 (C.schemes_curves_mem_lem_198 A).matrix_linear_ne_zero_lem_18.2.1 hdisc.symm

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
