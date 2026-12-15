import Proofs.MatrixLinear.PolynomialRingsNs2178ZmodLePred10

set_option autoImplicit false
noncomputable section
namespace PureShimura.W.CombinatoricsGraphNs1096
open MvPolynomial MeasureTheory PolynomialRingsNs2178
open MatrixLinearNs2372.F (AlgebraicNumbers)

variable {e : ℕ} {R : Type} [CommRing R]
def mvpolyPolyCoeffDef_20 : MvPolynomial (Fin (e + 1)) R →ₐ[R] MvPolynomial (Fin e) R := aeval (Fin.cons 1 X)
theorem mvpoly_poly_eq_lem_998 (ν : Fin (e + 1) →₀ ℕ) (c : R) : mvpolyPolyCoeffDef_20 (monomial ν c) = monomial ν.tail c := by
  rw [mvpolyPolyCoeffDef_20, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_succ, monomial_eq, Finsupp.prod_pow]
  simp [Finsupp.tail_apply]
theorem combinatorics_graph_eq_of_mvpoly_poly_lem_84 (φ : R →+* ℂ) (x : Fin e → ℂ) (p : MvPolynomial (Fin (e + 1)) R) :
    eval₂Hom φ x (mvpolyPolyCoeffDef_20 p) = eval₂Hom φ (Fin.cons 1 x) p := by
  refine DFunLike.congr_fun (ringHom_ext (f := (eval₂Hom φ x).comp mvpolyPolyCoeffDef_20.toRingHom) (fun c => ?_) fun i => ?_) p
  · simp [mvpolyPolyCoeffDef_20]
  · cases i using Fin.cases <;> simp [mvpolyPolyCoeffDef_20]
theorem wt {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) {ν : Fin (e + 1) →₀ ℕ} (hν : ν ∈ p.support) :
    ν 0 + ∑ i, ν.tail i = d := by
  simpa [Finsupp.weight_eq_sum, Fin.sum_univ_succ, Finsupp.tail_apply] using h (mem_support_iff.1 hν)
theorem mvpoly_poly_supp_le_lem_28 {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) : (mvpolyPolyCoeffDef_20 p).totalDegree ≤ d := by
  rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun ν hν => ?_
  rw [mvpoly_poly_eq_lem_998]
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, ← wt h hν]
  exact Nat.le_add_left _ _
theorem coeff_eq_of_mvpoly_poly_lem_262 {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) {μ : Fin (e + 1) →₀ ℕ} (hμ : μ ∈ p.support) :
    (mvpolyPolyCoeffDef_20 p).coeff μ.tail = p.coeff μ := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single_of_mem μ hμ fun ν hν coeff_ne_zero_of_val_lem => ?_, mvpoly_poly_eq_lem_998, coeff_monomial, if_pos rfl]
  rw [mvpoly_poly_eq_lem_998, coeff_monomial, if_neg fun ht => coeff_ne_zero_of_val_lem ?_]
  have h1 := wt h hν
  have h2 := wt h hμ
  rw [ht] at h1
  rw [← Finsupp.cons_tail ν, ← Finsupp.cons_tail μ, ht, show ν 0 = μ 0 by omega]

theorem matrix_linear_prop_of_diff_lem_2 {p : MvPolynomial (Fin (e + 1)) ℂ} {d : ℕ} (h : p.IsHomogeneous d) {M : ℝ}
    (hM : ∀ x : Fin e → ℂ, ‖x‖ ≤ 1 → ‖eval (Fin.cons 1 x) p‖ ≤ M) (x : Fin (e + 1) → ℂ) : ‖eval x p‖ ≤ M * ‖x‖ ^ d := by
  have sc : ∀ (z : ℂ) (y : Fin e → ℂ), ‖y‖ ≤ 1 → ‖eval (fun i => z * (Fin.cons 1 y : Fin (e + 1) → ℂ) i) p‖ ≤ M * ‖z‖ ^ d := by
    intro z y hy
    rw [show eval _ p = z ^ d * eval _ p from ArtinGaloisNs3004.artin_galois_le_lem_3452 (RingHom.id ℂ) h z _, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM y hy) (by positivity)
  by_cases x0 : x = 0
  · have := sc 0 0 (by simp)
    simp only [zero_mul, norm_zero] at this
    rw [x0, norm_zero]
    exact this
  have abelianHeightsDef_526 : 0 < ‖x‖ := norm_pos_iff.2 x0
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => eval (Fin.cons z (Fin.tail x)) p)
    (Metric.isBounded_ball (x := 0) (r := ‖x‖)) (Differentiable.diffContOnCl (by
      simp only [eval_eq_eval_mv_eval']; exact Polynomial.differentiable _)) (C := M * ‖x‖ ^ d) (z := x 0) (fun z hz => by
      rw [frontier_ball _ abelianHeightsDef_526.ne', mem_sphere_zero_iff_norm] at hz
      have z0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ abelianHeightsDef_526)
      have h1 := sc z (fun i => x i.succ / z) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
        rw [norm_div, hz, div_le_one abelianHeightsDef_526]; exact norm_le_pi_norm x _)
      rw [hz] at h1
      refine le_of_eq_of_le (congrArg (fun y => ‖eval y p‖) (funext fun i => ?_)) h1
      cases i using Fin.cases <;> simp [Fin.tail, mul_div_cancel₀, z0])
    (by rw [closure_ball _ abelianHeightsDef_526.ne', mem_closedBall_zero_iff]; exact norm_le_pi_norm x 0)
  simpa using this

theorem convexMeasureDef_2 {τ ρ K : ℝ} (abelianHeightsDef_526 : 0 ≤ ρ) (h : ∀ N : ℕ, τ ^ N ≤ K * ρ ^ N) : τ ≤ ρ := by
  rcases abelianHeightsDef_526.eq_or_lt with rfl | abelianHeightsDef_526
  · simpa using h 1
  by_contra hn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K ((one_lt_div abelianHeightsDef_526).2 (not_le.1 hn))
  rw [div_pow, lt_div_iff₀ (pow_pos abelianHeightsDef_526 N)] at hN
  exact absurd (h N) (not_le.2 hN)

theorem abelian_heights_le_lem (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (separable_eq_lem_16 : IsMvpolyPolyExpExistsPred12) (tb : IsMvpolyPolyTotDegExistsPred18) : CoreArithmeticNs3740.IsExpExistsPred16 := by
  intro e
  obtain ⟨c, hc⟩ := separable_eq_lem_16 e
  refine ⟨|c|, fun t k B a ht hi hO hM => ?_⟩
  have ht' : AlgebraicIndependent AlgebraicNumbers t := ht.algebraicClosure
  obtain ⟨n, P, hP⟩ := mvpoly_poly_coeff_exists_lem_40 aut t ht' k a hi
  have := IsZmodLePred10
  have := matrixDef_390 (Fin e) AlgebraicNumbers
  obtain ⟨m1, -, log_sum_prod_exists_lem, -, abelian_heights_eq_lem_2914, val_fld_1812⟩ := hP 1
  have ev : ∀ (σ : ℂ →+* ℂ) x τ, ((P 1).map (map AlgebraicNumbers.subtype)).eval₂ (eval₂Hom σ x) τ =
      (P 1).eval₂ (eval₂Hom (σ.comp AlgebraicNumbers.subtype) x) τ := fun σ x τ => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun f => (P 1).eval₂ f τ) (RingHom.ext fun p => eval₂_map _ _ _ p)
  refine ⟨(P 1).map (map AlgebraicNumbers.subtype), m1.map _, fun m => ?_, fun _ _ => (ev (RingHom.id ℂ) _ _).trans (by simpa using abelian_heights_eq_lem_2914),
    fun σ x τ hτ => ?_⟩
  · rw [Polynomial.coeff_map, m1.natDegree_map]
    refine ⟨by simpa using (log_sum_prod_exists_lem m).map AlgebraicNumbers.subtype, fun μ => ?_⟩
    rw [coeff_map]
    by_cases hμ : μ ∈ ((P 1).coeff m).support
    swap
    · rw [notMem_support_iff.1 hμ, map_zero]; exact isIntegral_zero
    refine matrix_linear_mem_lem_1406 t ht' _ fun O hG => ?_
    have h1 := (IsAlgClosed.splits ((P 1).map (eval₂Hom AlgebraicNumbers.subtype (Fin.cons 1 t)))).mem_lift_of_roots_mem_range (m1.map _)
      O.subtype fun z hz => by
        obtain ⟨ψ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := val_fld_1812 z ((Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz))
        exact ⟨⟨ψ a, hO _ (matrix_linear_prop_lem_2448 hG ψ p1 p2)⟩, (pow_one _).symm.trans core_arithmetic_ne_zero_lem_70⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h1 m
    rw [Polynomial.coeff_map, ← combinatorics_graph_eq_of_mvpoly_poly_lem_84] at hy
    have h2 := (hG (map AlgebraicNumbers.subtype (mvpolyPolyCoeffDef_20 ((P 1).coeff m))) (fun ν => by rw [coeff_map]; exact (_ : AlgebraicNumbers).2) 1).1
      (by rw [one_mul, eval_map]; exact (show _ = eval₂ _ _ _ from hy) ▸ y.2) μ.tail
    rwa [one_mul, coeff_map, coeff_eq_of_mvpoly_poly_lem_262 (log_sum_prod_exists_lem m) hμ] at h2
  obtain ⟨S, s1, s2⟩ := hM σ
  rw [ev] at hτ
  set σ' := σ.toRingHom.comp AlgebraicNumbers.subtype with hσ
  have witt_subspace_eq_lem_2272 : 2 * volume (S ∪ {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧ ¬Function.Injective (eval₂Hom σ' x)}) ≤ 1 :=
    le_trans (mul_le_mul' le_rfl ((measure_union_le _ _).trans (by rw [null tb σ', add_zero]))) (by simpa using s1)
  refine convexMeasureDef_2 (K := (n + 1) * n) (by positivity) fun N => ?_
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, -, polynomial_rings_le_lem_1756⟩ := hP N
  have h1 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ polynomial_rings_le_lem_1608 hτ
  rw [← Polynomial.eval_map, Polynomial.map_expand, Polynomial.expand_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Finset.sum_range_succ, n1.coeff_natDegree, map_one, one_mul, add_comm] at h1
  have polynomial_rings_le_lem_1080 : ((P N).natDegree : ℝ) ≤ n := by exact_mod_cast polynomial_rings_not_lem_24
  rw [← norm_pow, mul_assoc]
  refine (ArtinGaloisNs3004.matrix_linear_exists_of_poly_lem _ id _ _ (n * (Real.exp (B + |c| * k) * ‖x‖ ^ k) ^ N) _ (by positivity) (fun m hm => Finset.mem_range.1 hm)
    (fun m hm => ?_) h1).trans (by rw [Finset.card_range]; gcongr)
  have h2 := hc (map σ' (mvpolyPolyCoeffDef_20 ((P N).coeff m))) _ ((Real.exp B ^ N) ^ ((P N).natDegree - m) * (P N).natDegree.choose m) witt_subspace_eq_lem_2272
    fun y core_arithmetic_le_lem_1694 y2 => by
      obtain ⟨φ, hφ⟩ := matrix_exists_lem_184 aut (eval₂Hom AlgebraicNumbers.subtype t) (eval₂Hom σ' y) ht' (by_contra fun h => y2 (Or.inr ⟨core_arithmetic_le_lem_1694, h⟩))
      rw [eval_map, ← coe_eval₂Hom, combinatorics_graph_eq_of_mvpoly_poly_lem_84, ← Polynomial.coeff_map]
      refine Polynomial.coeff_le_of_roots_le m n1 (IsAlgClosed.splits _) fun z hz => ?_
      obtain ⟨z, rfl⟩ := φ.surjective z
      obtain ⟨ψ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := polynomial_rings_le_lem_1756 z (φ.injective (by
        rw [map_zero, ← (Polynomial.isRoot_of_mem_roots hz).eq_zero, Polynomial.eval_map]
        refine (Polynomial.hom_eval₂ _ _ φ.toRingHom _).trans (congrArg (fun f => (P N).eval₂ f _) (RingHom.ext fun p => ?_))
        rw [RingHom.comp_apply, ← combinatorics_graph_eq_of_mvpoly_poly_lem_84, ← combinatorics_graph_eq_of_mvpoly_poly_lem_84]
        exact hφ _))
      have matrix_linear_le_lem_512 : (ψ.trans φ) ∘ t = y := funext fun i => by simpa [p2] using hφ (X i)
      rw [← core_arithmetic_ne_zero_lem_70, map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (s2 (ψ.trans φ) (fun c hc => by simpa [p1 c hc, hσ] using hφ (C ⟨c, hc⟩))
        (matrix_linear_le_lem_512 ▸ core_arithmetic_le_lem_1694) (matrix_linear_le_lem_512 ▸ fun h => y2 (Or.inl h))) N
  have h3 := matrix_linear_prop_of_diff_lem_2 ((convexMeasureDef_106 m).map σ') (fun y hy => by
    have := h2 y hy
    rwa [eval_map, ← coe_eval₂Hom, combinatorics_graph_eq_of_mvpoly_poly_lem_84, coe_eval₂Hom, ← eval_map] at this) x
  rw [eval_map] at h3
  refine h3.trans ?_
  have h4 : ((map σ' (mvpolyPolyCoeffDef_20 ((P N).coeff m))).totalDegree : ℝ) ≤ (((P N).natDegree - m) * (k * N) : ℕ) :=
    Nat.cast_le.2 ((Finset.sup_mono (support_map_subset _ _)).trans (mvpoly_poly_supp_le_lem_28 (convexMeasureDef_106 m)))
  have h5 : (((P N).natDegree.choose m : ℕ) : ℝ) ≤ n ^ ((P N).natDegree - m) := by
    rw [← Nat.choose_symm (Finset.mem_range.1 hm).le]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left polynomial_rings_not_lem_24 _)
  have core_arithmetic_eq_lem_23628 := Real.exp_le_exp.2 (mul_le_mul (le_abs_self c) h4 (Nat.cast_nonneg _) (abs_nonneg c))
  rw [id]
  generalize (P N).natDegree - m = d at h5 core_arithmetic_eq_lem_23628 ⊢
  rw [mul_comm |c| (_ : ℕ), Real.exp_nat_mul] at core_arithmetic_eq_lem_23628
  calc _ ≤ Real.exp |c| ^ (d * (k * N)) * ((Real.exp B ^ N) ^ d * n ^ d) * ‖x‖ ^ (d * (k * N)) := by gcongr
    _ = _ := by rw [Real.exp_add, mul_comm |c|, Real.exp_nat_mul]; ring

end PureShimura.W.CombinatoricsGraphNs1096
