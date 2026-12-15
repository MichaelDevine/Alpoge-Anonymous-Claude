import Proofs.ComplexAnalytic.PolynomialRingsNs120ContInjCard
import Proofs.PolynomialRings.PolynomialRingsNs328MatrixLinearNs2450
import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.TensorLiouville.CMatrixLinearEq
import Proofs.CoreArithmetic.CCoreArithmeticEqPart7
import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.MatrixLinear.AMatrixZmodMem

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.CombinatoricsGraphNs490
open PureShimura Matrix MvPolynomial Filter Topology
open PureShimura.N.PolynomialRingsNs328 (matrixDef matrix_linear_prop_lem_2074 artin_galois_prop_lem_1672)
variable {n q a a' c : ℕ}

theorem polynomial_rings_eq_lem_3886 {P : matrixDef_346 n a} {Q : matrixDef_346 n a'} (h : ∀ u, ∃ u', Q *ᵥ u' = P *ᵥ u) {Y : matrixDef_346 c n} (e : Y * Q = 0) : Y * P = 0 :=
  Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨u, k⟩ := h (Pi.single i 1)
    rw [← mulVec_mulVec, ← k, mulVec_mulVec, e, zero_mulVec, zero_mulVec]
theorem IsCoreArithmeticEqPred2 {κ P P' Q v : CombinatoricsGraphNs978 n} {Y : matrixDef_346 n a} {Y' : matrixDef_346 n a'} (u : κ.det ≠ 0) (e : κ * P = P'ᵀ * κ)
    (h1 : ∀ Z : CombinatoricsGraphNs978 n, Z * Q = 0 ↔ Z * Y = 0) (h2 : ∀ Z : matrixDef_346 a n, Z * P' = 0 ↔ Z * Y' = 0) : (κ * v * Y)ᵀ * Y' = 0 ↔ P * v * Q = 0 := by
  have k : ((κ * v * Y)ᵀ * P')ᵀ = κ * (P * v * Y) := by
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e]
    simp only [Matrix.mul_assoc]
  rw [h1, ← h2, ← transpose_eq_zero, k]
  exact ⟨fun h => by rw [← nonsing_inv_mul_cancel_left κ (P * v * Y) u.isUnit, h, Matrix.mul_zero], fun h => by rw [h, Matrix.mul_zero]⟩
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (κ : CombinatoricsGraphNs978 n) (S : matrixDef_346 q a) (i : Fin n) (j : Fin a) : ∃ P : MvPolynomial (Fin n × Fin q) ℂ, P.IsHomogeneous 1 ∧
    ∀ G : matrixDef_346 n q, eval (fun p => G p.1 p.2) P = (κ * (G * S)) i j :=
  ⟨∑ p, C (κ i p.1 * S p.2 j) * X p, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun G => by
    simp only [map_sum, map_mul, eval_C, eval_X, mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩
theorem matrix_linear_eq_lem_10708 (κ : CombinatoricsGraphNs978 n) (S : matrixDef_346 q a) (S' : matrixDef_346 q a') : ∃ k : Fin a × Fin a' → Fin n × Fin n → MvPolynomial (Fin n × Fin q) ℂ,
    (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ (G : matrixDef_346 n q) d, (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔
      (κ * matrixDef d * (G * S))ᵀ * (G * S') = 0 := by
  choose P p1 p2 using matrix_linear_prop_of_mvpoly_poly_lem_16 (1 : CombinatoricsGraphNs978 n) S
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using matrix_linear_prop_of_mvpoly_poly_lem_16 κᵀ S'
  refine ⟨fun l p => P p.2 l.1 * Q p.1 l.2, fun l p => ((p1 _ _).mul (witt_subspace_eq_lem_336 _ _)).totalDegree_le, fun G d => ?_⟩
  rw [← Matrix.ext_iff, Prod.forall, transpose_mul, transpose_mul κ, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [map_mul, p2, core_arithmetic_exists_lem_182, Matrix.one_mul]
  generalize κᵀ * (G * S') = W
  generalize G * S = Y
  refine forall₂_congr fun i j => Eq.congr ?_ rfl
  simp only [mul_apply, transpose_apply, Finset.mul_sum, Fintype.sum_prod_type, matrixDef, of_apply]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
theorem core_arithmetic_prop_of_tendsto_lem_2 (D : PolynomialRingsNs280) (S₀ : CombinatoricsGraphNs978 q) (S₁ : matrixDef_346 q D.n) : ∃ k : (Fin q × Fin D.n) ⊕ Fin D.n × Fin q → Fin D.n × Fin D.n →
    MvPolynomial (Fin D.n × Fin q) ℂ, (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ y ∈ D.X, ∀ G, CoreArithmeticNs2402 D S₀ S₁ y G → ∀ d,
      (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔ D.WittSubspacePointsNs4 (matrixDef d) y := by
  obtain ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, k', linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := And.intro (matrix_linear_eq_lem_10708 (matrix_linear_mem_lem_2370 D.L ℂ) S₀ S₁) (matrix_linear_eq_lem_10708 (matrix_linear_mem_lem_2370 D.L ℂ) S₁ S₀)
  refine ⟨Sum.elim k k', Sum.rec linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320, fun y h G f d => Sum.forall.trans ?_⟩
  have mm : D.pm y * D.pm y = D.pm y := N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_696 (N.CoreArithmeticNs322.convexMeasureDef_696 h)
  have matrix_linear_eq_lem_6526 : D.mvpoly_poly_coeff_ne_zero_lem y * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem y := N.CoreArithmeticNs322.core_arithmetic_eq_lem_3660 (N.CoreArithmeticNs322.matrix_eq_lem_502 (N.CoreArithmeticNs322.convexMeasureDef_696 h))
  have t : (D.pm y)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * D.mvpoly_poly_coeff_ne_zero_lem y := N.CoreArithmeticNs322.core_arithmetic_eq_lem_13730 _
  have t' := congrArg transpose t
  rw [transpose_mul, transpose_mul, transpose_transpose, L.matrix_eq_zero_lem_248] at t'
  have abelianHeightsDef_526 : ∀ {c} (Z : matrixDef_346 c D.n), Z * (1 - D.pm y) = 0 ↔ Z * (G * S₀) = 0 := fun Z =>
    ⟨polynomial_rings_eq_lem_3886 fun u => ⟨(G * S₀) *ᵥ u, by rw [sub_mulVec, one_mulVec, (f.2.2 _).2 ⟨u, rfl⟩, sub_zero]⟩,
      polynomial_rings_eq_lem_3886 fun u => (f.2.2 _).1 (by rw [mulVec_mulVec, mul_sub, mul_one, mm, sub_self, zero_mulVec])⟩
  have r1 : ∀ {c} (Z : matrixDef_346 c D.n), Z * D.mvpoly_poly_coeff_ne_zero_lem y = 0 ↔ Z * (G * S₁) = 0 := fun Z =>
    ⟨polynomial_rings_eq_lem_3886 fun u => ⟨_, (f.2.1 _).2 ⟨u, rfl⟩⟩, polynomial_rings_eq_lem_3886 fun u => (f.2.1 _).1 (by rw [mulVec_mulVec, matrix_linear_eq_lem_6526])⟩
  exact and_congr ((linear_recurrence_eq_lem_500 G d).trans (IsCoreArithmeticEqPred2 (L.det_ne_zero_lem_14 D.mem) t' abelianHeightsDef_526 r1)) ((linear_recurrence_eq_lem_844 G d).trans (IsCoreArithmeticEqPred2 (L.det_ne_zero_lem_14 D.mem)
    (by rw [transpose_sub, transpose_one, mul_sub, sub_mul, t, mul_one, one_mul]) r1 abelianHeightsDef_526))
theorem inj_card_abs_le_lem (k x : ℕ) : absDef_436 k x = CoreArithmeticNs1418.absDef_436 k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (2 ^ ·) ih
theorem abelian_heights_le_lem_14 {b : ℕ} (δ e : ℕ) (B : ContainsSpecialLinear b) (h : n ≤ b) : ∃ x, n * n + b ≤ x ∧ 2 * (δ * b) ≤ x ∧ 1 + 2 * b + (1 + 2 * b) ≤ x ∧ e ≤ x ∧
    MatrixLinearNs2726.absDef_436 (n * n + 14 + 11) x ≤ absDef_436 (n ^ 2 + 40) (δ + e + b) := by
  obtain ⟨x, hx⟩ : ∃ x, δ + e + b = x := ⟨_, rfl⟩
  have mvpoly_poly_eq_lem_1986 : 65536 ≤ b := B
  have h1 := Nat.mul_le_mul (show n ≤ x by omega) (show n ≤ x by omega)
  have h2 := Nat.mul_le_mul (show δ ≤ x by omega) (show b ≤ x by omega)
  have h3 := Nat.mul_le_mul_right x (show 4 ≤ x by omega)
  have h4 : CoreArithmeticNs1418.Le 2 x (2 * (x * x)) := .mul .abelian_heights_le_lem_14 (.mul (.coreArithmeticDef_56 le_rfl) (.coreArithmeticDef_56 le_rfl))
  refine ⟨2 * (x * x), by omega, by omega, by omega, by omega, ?_⟩
  rw [hx, inj_card_abs_le_lem, ← CoreArithmeticNs1418.inj_card_abs_le_lem, sq]
  exact ((CoreArithmeticNs1418.abs_le_lem_1406 _ (h4 (show 65536 ≤ x by omega))).trans (CoreArithmeticNs1418.abs_le_lem_1250 _ 2 x).le).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by omega) x)

theorem artin_galois_exists_lem_220 (h_step_hyp_3546 : CoreArithmeticNs1418.NormStruct40) (mvpolyPolyDef_574 : ArtinGaloisNs1714.IsCardLePred72) : IsIdealNcardEventuallyPred := by
  classical
  rintro D κ _ θ M b a m q y T g ι G S₀ S₁ B hn convex_measure_exists_lem_240 complex_analytic_eq_lem_432 aG hz ⟨J, _, _, L, K, ζ, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ δ e _ he ⟨𝒢, CoreArithmeticNs3954, rfl⟩ Y S v hT hS hc
  have al := MatrixLinearNs2726.A.matrix_linear_eq_lem_5176
  obtain ⟨F, f1, f2⟩ := CoreArithmeticNs1418.C.mvpoly_poly_eq_zero_lem_160 𝒢
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := core_arithmetic_prop_of_tendsto_lem_2 D S₀ S₁
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382⟩ := abelian_heights_le_lem_14 δ e B hn
  have cd : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have artin_galois_eq_lem_2998 : ∀ t, ζ t ∈ MatrixLinearNs2108 a := fun t => combinatoricsGraphDef_290.le ⟨t, rfl⟩
  have artin_galois_le_lem_2234 : MatrixLinearNs2108 a ⊆ IsPolynomialRingsExistsPred124 1 a := fun z h j => lt_trans (by norm_num) (h j).2
  have op : IsOpen (MatrixLinearNs2108 a) := by
    rw [MatrixLinearNs2108, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  choose r linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 using fun P : F => (CoreArithmeticNs3954 P.1 (f1 P.2)).1
  have polynomial_rings_mem_lem_312 : ∀ z ∈ MatrixLinearNs2108 a, (∀ P : F, eval (fun i => g z (ι i)) P.1 = 0) ↔ ∀ P ∈ 𝒢, eval (θ (y z)) P = 0 := fun z h => by
    obtain ⟨s, s0, u⟩ := (hz z h).1
    have : ∀ P : F, eval (θ (y z)) P.1 = 0 ↔ eval (fun i => g z (ι i)) P.1 = 0 := fun P => by
      rw [show θ (y z) = _ from funext u, CoreArithmeticNs1418.C.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (linear_recurrence_eq_lem_844 P), mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
    exact ⟨fun w => f2 _ fun P => (this P).2 (w P), fun w P => (this P).1 (w _ (f1 P.2))⟩
  have abs_ne_zero_lem_140 := fun z h => linear_recurrence_eq_lem_500 _ (convex_measure_exists_lem_240.2.1 (artin_galois_le_lem_2234 h)) _ (hz z h).2.1
  choose! tt ht using fun p hp => show ∃ t, y (ζ t) = p from let ⟨_, u, w⟩ := (hS p hp).2.1; let ⟨t, o⟩ := combinatoricsGraphDef_290.ge u; ⟨t, (congrArg y o).trans w⟩
  obtain ⟨_, a1, _, a2, d, η, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := CoreArithmeticNs1418.C.count_2 (φ := fun (P : F) z => eval (fun i => g z (ι i)) P.1)
    (cf := fun l p z => eval (fun r : Fin D.n × Fin q => G z r.1 r.2) (k l p)) CoreArithmeticNs1418.C.core_arithmetic_eq_lem_23974 al mvpolyPolyDef_574 K matrix_linear_eq_lem_12938 combinatoricsGraphDef_634
    (fun P t => (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 (complex_analytic_eq_lem_432 _ (artin_galois_eq_lem_2998 t)) (ι i)))
    (fun l p t => (AnalyticOnNhd.eval_mvPolynomial (k l p) _ trivial).comp (analyticAt_pi_iff.2 fun r => aG r.1 r.2 _ (artin_galois_eq_lem_2998 t)))
    (u := ∑ P : F, fun t => ‖eval (fun i => g (ζ t) (ι i)) P.1‖ ^ 2) (sum_mem fun P _ => (al.1 J L 0 _).1 x core_arithmetic_le_lem_5742
      ((h_step_hyp_3546 J L _ 0 _ 0).2.2.1 ((h_step_hyp_3546 J L b δ 0 0).2.2.2.1 _ (fun i t => g (ζ t) (ι i)) P.1 (fun i => polynomial_rings_prop_lem_1164 (.inl (ι i)))
        ((linear_recurrence_eq_lem_844 P).totalDegree_le.trans (linear_recurrence_eq_lem_320 P)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      exact forall_congr' fun P => by simp)
    (fun l p => (h_step_hyp_3546 J L b 2 0 0).2.2.2.1 _ (fun (r : Fin D.n × Fin q) t => G (ζ t) r.1 r.2) (k l p) (fun r => polynomial_rings_prop_lem_1164 (.inr r)) (linear_recurrence_eq_lem_486 l p)) core_arithmetic_le_lem_5916
    (c2 _ .inr x (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t p => v (y (ζ t)) p.1 p.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [polynomial_rings_mem_lem_312 _ (artin_galois_eq_lem_2998 _), abs_ne_zero_lem_140 _ (artin_galois_eq_lem_2998 _), ht p hp]
      exact ⟨(hS p hp).1.2, (hS p hp).2.2.1, fun _ => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp p' hp' h => (ht p hp).symm.trans ((congrArg (fun t => y (ζ t)) h).trans (ht p' hp')), cd]
      exact (mul_le_mul (Nat.cast_le.2 core_arithmetic_le_lem_2382) (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 core_arithmetic_le_lem_306))) (Real.rpow_nonneg (zero_le_one.trans hT) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 a1) (Finset.mem_image.1 a2)
  choose H H0 hH using h7
  rw [← h3] at h5
  have matrix_linear_eq_lem_4104 : η 0 ∈ MatrixLinearNs2108 a := h3 ▸ artin_galois_eq_lem_2998 _
  have mvpoly_poly_eq_lem_1986 : AnalyticAt ℂ (fun s => D.co D.y₀ (y (η s))) 0 :=
    AnalyticAt.comp (g := fun z => D.co D.y₀ (y z)) (f := η) (convex_measure_exists_lem_240.2.2.1 _ (artin_galois_le_lem_2234 matrix_linear_eq_lem_4104)) h2
  obtain ⟨ρ, r1, r2⟩ := matrix_linear_prop_lem_2074 (mvpoly_poly_eq_lem_1986.eventually_analyticAt.and (h1.eventually_analyticAt.and ((h2.continuousAt.eventually
    ((op.eventually_mem matrix_linear_eq_lem_4104).and (eventually_nhdsWithin_iff.1 (hz _ matrix_linear_eq_lem_4104).2.2))).and
      (core_arithmetic_eq_lem_23628.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have mvpolyPolyProdDef_8 := fun t ht => convex_measure_exists_lem_240.2.1 (artin_galois_le_lem_2234 (r1 t ht).2.2.1.1)
  refine ⟨p, hp, p', hp', fun t => y (η (ρ * t)), fun t => matrixDef (d (ρ * t)), ⟨artin_galois_prop_lem_1672 fun t ht => (r1 t ht).1, mvpolyPolyProdDef_8,
    by_contra fun o => h5 (r2 (fun s => η s = η 0) fun t ht => by_contra fun w =>
      o ⟨t, ht, by simpa only [mul_zero] using (r1 t ht).2.2.1.2 w⟩)⟩, artin_galois_prop_lem_1672 (f := d) fun t ht => (r1 t ht).2.1, ?_, ?_,
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨⟨mvpolyPolyProdDef_8 t ht, (polynomial_rings_mem_lem_312 _ (r1 t ht).2.2.1.1).1 (r1 t ht).2.2.2.1.1⟩,
      (abs_ne_zero_lem_140 _ (r1 t ht).2.2.1.1 _).1 (r1 t ht).2.2.2.1.2⟩⟩
  · change y (η (ρ * 0)) = p
    rw [mul_zero, h3, ht p hp]
  · change matrixDef (d (ρ * 0)) = _
    rw [mul_zero, h4, ht p' hp']
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl
end PureShimuraBounds.PolynomialRingsNs120.CombinatoricsGraphNs490
