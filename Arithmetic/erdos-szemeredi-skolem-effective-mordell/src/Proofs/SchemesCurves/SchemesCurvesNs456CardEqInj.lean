import Proofs.SchemesCurves.ArtinGaloisNs790MatrixLinearDefs
import Proofs.TensorLiouville.SchemesCurvesNs456CoreArithmeticNs42

namespace ArtinGaloisNs790.SchemesCurvesNs456

open CategoryTheory AlgebraicGeometry MonObj Filter ArtinGaloisNs2322 Algebra.TensorProduct
open scoped TensorProduct
variable {M : AlgClosureLoc10} [NumberField M] {A : SchemesCurvesNs602 M} (C : ComplexAnalyticNs64 A.X.hom) {C₀ : ComplexAnalyticNs64 A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = coreArithmeticDef_62 ε ≫ C₀.ι) {o : C₀.R →ₐ[M] AlgebraicNumbers} (h1 : CoreArithmeticNs42 C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M AlgebraicNumbers (ε a))
include hε h2

theorem card_eq_of_inj_zmod_lem : ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, CoreArithmeticNs3750 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', CoreArithmeticNs42 C P w → CoreArithmeticNs42 C P' w' → CoreArithmeticNs3040 C.x e r w w' → ∃ u, CoreArithmeticNs42 C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := deriv_sum_eq_of_mvpoly_poly_lem_86 C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((norm_le_lem_1112 C.x C.gen f).core_arithmetic_eq_lem_264 (CoreArithmeticNs3750.all fun l => norm_le_lem_1112 C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r abelianHeightsDef_526 r1 P P' w w' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 => ?_⟩
  have h5 := (h.1 r abelianHeightsDef_526 _ _ _ _ (linear_recurrence_eq_lem_320.core_arithmetic_eq_lem_114 abelianHeightsDef_526) linear_recurrence_eq_lem_320.symm).2.1
  obtain ⟨u, core_arithmetic_eq_lem_23628, h7⟩ := h4 P P' w w' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, core_arithmetic_eq_lem_23628, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r abelianHeightsDef_526 _ _ _ _ (linear_recurrence_eq_lem_320.core_arithmetic_eq_lem_114 abelianHeightsDef_526) linear_recurrence_eq_lem_320.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem schemes_curves_exists_lem_222 : CoreArithmeticNs3750 fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w', CoreArithmeticNs42 C P w → CoreArithmeticNs42 C P' w' →
    CoreArithmeticNs3040 C.x e r w w' → ∃ u, CoreArithmeticNs42 C₀ (P / P') u ∧ CoreArithmeticNs3040 C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := card_eq_of_inj_zmod_lem C hε h2
  refine (h3.core_arithmetic_eq_lem_264 ((CoreArithmeticNs3750.all fun l => norm_le_lem_1112 C.x C.gen (H l)).core_arithmetic_eq_lem_264
    (CoreArithmeticNs3750.all fun l => prime_norm_le_lem_18 (ε (C₀.x l))))).mono fun p _ e h r abelianHeightsDef_526 r1 P P' w w' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 => ?_
  obtain ⟨u, h4, h5⟩ := h.1 r abelianHeightsDef_526 r1 P P' w w' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  obtain ⟨u', core_arithmetic_eq_lem_23628, h7⟩ := h.1 r abelianHeightsDef_526 r1 P P w w linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_320.core_arithmetic_eq_lem_114 abelianHeightsDef_526)
  obtain rfl := h1.convex_measure_mem_lem_14 (div_self' P ▸ core_arithmetic_eq_lem_23628)
  have h_dvd_hyp_98 : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have linear_recurrence_eq_lem_844 := (h.2.1 l r abelianHeightsDef_526 _ _ _ _ (linear_recurrence_eq_lem_320.core_arithmetic_eq_lem_114 abelianHeightsDef_526) linear_recurrence_eq_lem_320.symm).2.1
    have linear_recurrence_eq_lem_372 : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [norm_sum_le_lem_46 (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, linear_recurrence_eq_lem_372,
      _root_.mul_one] at linear_recurrence_eq_lem_844
  have h_eq_hyp_32 : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by simpa using log_le_lem_14 ((h_dvd_hyp_98 l).trans r1.le) (h_eq_hyp_32 l), h_eq_hyp_32, h_dvd_hyp_98⟩

omit C in
theorem norm_le_lem_322 : CoreArithmeticNs3750 fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w' u, CoreArithmeticNs42 C₀ P w →
    CoreArithmeticNs42 C₀ P' w' → CoreArithmeticNs42 C₀ (P / P') u → CoreArithmeticNs3040 C₀.x e r w o → CoreArithmeticNs3040 C₀.x e r w' o →
    CoreArithmeticNs3040 C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := card_eq_of_inj_zmod_lem C₀ hε h2
  refine (h3.core_arithmetic_eq_lem_264 (CoreArithmeticNs3750.all fun l => norm_le_lem_1112 C₀.x C₀.gen (H l))).mono
    fun p _ e h r abelianHeightsDef_526 r1 P P' w w' u linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 core_arithmetic_le_of_matrix_zmod_lem l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r abelianHeightsDef_526 r1 P P' w w' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (linear_recurrence_eq_lem_844.trans linear_recurrence_eq_lem_372.symm)
  obtain ⟨_, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h.1 r abelianHeightsDef_526 r1 P 1 w o linear_recurrence_eq_lem_486 h1 linear_recurrence_eq_lem_844
  obtain ⟨_, c1, c2⟩ := h.1 r abelianHeightsDef_526 r1 P' 1 w' o linear_recurrence_eq_lem_500 h1 linear_recurrence_eq_lem_372
  obtain ⟨_, d1, d2⟩ := h.1 r abelianHeightsDef_526 r1 P' P' w' w' linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_500 (linear_recurrence_eq_lem_372.core_arithmetic_eq_lem_114 abelianHeightsDef_526)
  obtain rfl := linear_recurrence_eq_lem_320.convex_measure_mem_lem_14 a1
  obtain rfl := linear_recurrence_eq_lem_486.convex_measure_mem_lem_14 (div_one P ▸ mvpoly_poly_eq_lem_1986)
  obtain rfl := linear_recurrence_eq_lem_500.convex_measure_mem_lem_14 (div_one P' ▸ c1)
  obtain rfl := h1.convex_measure_mem_lem_14 (div_self' P' ▸ d1)
  have s1 := (h.2 l r abelianHeightsDef_526 _ _ _ _ linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372).2.2
  have s2 := (h.2 l r abelianHeightsDef_526 _ _ _ _ linear_recurrence_eq_lem_372 linear_recurrence_eq_lem_372).2.2
  convert combinatorics_graph_le_lem_32 (log_le_lem_14 (combinatorics_graph_le_lem_32 (combinatorics_graph_le_lem_32 s1 s2) (mul_le' (core_arithmetic_le_of_matrix_zmod_lem.sub l) (a2 l).1))
    (mul_le' (linear_recurrence_eq_lem_844.sub l) (polynomial_rings_eq_lem_4406 l).1)) (mul_le' (linear_recurrence_eq_lem_372.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (polynomial_rings_eq_lem_4406 l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem coprime_eq_lem_44 : CoreArithmeticNs3750 fun p _ e => ∀ Q u, CoreArithmeticNs42 C₀ Q u → ∀ r < 1, CoreArithmeticNs3040 C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((schemes_curves_exists_lem_222 C₀ hε h1 h2).core_arithmetic_eq_lem_264 (norm_le_lem_322 hε h1 h2)).mono
    fun p hp e h Q u linear_recurrence_eq_lem_486 r₀ r1 linear_recurrence_eq_lem_500 N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have abelianHeightsDef_526 : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (linear_recurrence_eq_lem_500.sub l).trans_lt r1
  have linear_recurrence_eq_lem_320 : CoreArithmeticNs3040 C₀.x e r u o := ⟨linear_recurrence_eq_lem_500.left, linear_recurrence_eq_lem_500.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, CoreArithmeticNs42 C₀ (Q⁻¹ ^ n) v ∧ CoreArithmeticNs3040 C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, linear_recurrence_eq_lem_320.symm.core_arithmetic_eq_lem_114 abelianHeightsDef_526, fun l => by simpa using mul_nonneg abelianHeightsDef_526 abelianHeightsDef_526⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h.1 r abelianHeightsDef_526 r2 _ _ _ _ a1 linear_recurrence_eq_lem_486 (a2.trans linear_recurrence_eq_lem_320.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], polynomial_rings_eq_lem_4406, fun l => ?_⟩
      convert log_le_lem_14 (h.2 r abelianHeightsDef_526 r2 _ _ _ _ _ a1 linear_recurrence_eq_lem_486 mvpoly_poly_eq_lem_1986 a2 linear_recurrence_eq_lem_320 polynomial_rings_eq_lem_4406 l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.convex_measure_mem_lem_14 a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k => hp.out.coprime_iff_not_dvd.1 hN.symm (norm_iff_lem_72.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg abelianHeightsDef_526 abelianHeightsDef_526)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact linear_recurrence_eq_lem_486.eq h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ linear_recurrence_eq_lem_320.sub l)))

omit C hε h1 h2 in
theorem schemes_curves_eq_lem_3272 : IsPrimeCoprimeExistsPred16 := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := schemes_curves_eq_lem_1968 A.X.hom
  obtain ⟨j₀, ε, hε⟩ := tensor_liouville_exists_lem_96 C hC
  obtain ⟨o, h1, h2⟩ := artin_galois_eventually_lem_120 hε
  obtain ⟨m, hm⟩ := ((norm_exists_lem_190 C hC).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3750.all fun j => schemes_curves_exists_lem_222 (C j) hε h1 h2).core_arithmetic_eq_lem_264
    (coprime_eq_lem_44 hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := linear_recurrence_eq_lem_486 P
  obtain ⟨w', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := a1.arithmeticAction ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [polynomial_rings_eq_lem_4406] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := linear_recurrence_eq_lem_500 j _ (norm_nonneg _) c2 _ _ _ _ mvpoly_poly_eq_lem_1986 a1
    ⟨fun l => by simpa using log_le_lem_14 (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (SchemesCurvesNs52.prime_iff_lem_42 ⟨ψ, hψ⟩).2 (div_eq_one.1 (linear_recurrence_eq_lem_320 _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end ArtinGaloisNs790.SchemesCurvesNs456
