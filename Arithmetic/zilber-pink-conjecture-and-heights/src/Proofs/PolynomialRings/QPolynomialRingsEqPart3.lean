import Proofs.PolynomialRings.QArtinGaloisNe
import Proofs.LinearRecurrence.LinearRecurrenceNs124LinearRecurrenceMvpoly
import Proofs.WittSubspace.ArtinGaloisNs3004TensorLiouville6
import Proofs.MatrixLinear.AMatrixLinearEqPart4
import Proofs.MatrixLinear.LMatrixLinearMemPart3
set_option autoImplicit false
noncomputable section

namespace PureShimura.MatrixLinearNs1772.Q
open Matrix Complex Filter Topology
open MvPolynomial hiding funext
open W (CombinatoricsGraphNs12 CombinatoricsGraphNs186 coreArithmeticDef_224)
open W.ArtinGaloisNs3004
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.CombinatoricsGraphNs1064.P (polynomial_rings_iff_lem_422 cont_deriv_eq_lem_2 mvpoly_poly_coeff_le_lem_62)
open PureShimura.MatrixLinearNs806.Ab (lam matrix_linear_exists_lem)
open MatrixLinearNs2372.F (AlgebraicNumbers)

theorem polynomial_rings_eq_of_matrix_lem_22 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) {D₀ D : PolynomialRingsNs280} (c₀ : ComplexAnalyticNs30 D₀) (c : ComplexAnalyticNs30 D) {g : Matrix (Fin D.n) (Fin D₀.n) ℝ}
    (a : ∀ x, g * ad D₀.L ℝ x = ad D.L ℝ (g *ᵥ x) * g) (b : ∀ y ∈ D₀.X, g *ᵥ y ∈ D.X) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : D.ComplexAnalyticNs154 f) :
    D₀.ComplexAnalyticNs154 fun x => f (g *ᵥ x) := by
  have m := fun x (hx : x ∈ c₀.Ω) => b _ (c₀.bij.1 x hx).1
  refine (polynomial_rings_iff_lem_422 c₀).2 ((((polynomial_rings_iff_lem_422 c).1 h).comp (f := fun v => c.cd (g *ᵥ c₀.pt v)) (fun v h => ?_)
    fun v core_arithmetic_eq_lem_15176 => (c.bij.2 _ (m v core_arithmetic_eq_lem_15176)).1).congr fun v core_arithmetic_eq_lem_15176 => congrArg f (c.bij.2 _ (m v core_arithmetic_eq_lem_15176)).2.1.symm)
  obtain ⟨G, e, -⟩ := matrix_linear_exists_lem c hc ce (m v h)
  obtain ⟨F, -, hF⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c
  have ga : g.map ofReal * D₀.artinGaloisDef_152 (c₀.pt v) = D.artinGaloisDef_152 (g *ᵥ c₀.pt v) * g.map ofReal := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, L.matrix_eq_lem_400, L.matrix_eq_lem_400]
    exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofRealHom) (a _)).trans Matrix.map_mul)
  have gp : g.map ofReal * D₀.pm (c₀.pt v) = D.pm (g *ᵥ c₀.pt v) * g.map ofReal := by
    simp only [PolynomialRingsNs280.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, ← Matrix.mul_assoc, ga]
    simp only [Matrix.mul_assoc, ga]
  have o := c₀.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c₀.matrix_linear_eq_lem_6810.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c₀.pt v) v ((ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 (F.restrictScalars ℝ) _).comp
      (ComplexAnalyticNs6.ComplexAnalyticNs144.tensor_liouville_eq_lem_346 hc ce mvpoly_poly_coeff_le_lem_62 (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := c.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c₀.pt v)) v
    (c.matrix_linear_eq_lem_6810.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c.bij.2 _ (m x hx)).2.1))
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := LinearMap.toContinuousLinearMap (G * (g.map ofReal *
    (D₀.pm (c₀.pt v) * c₀.B))).mulVecLin) d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
  have e2 : fderiv ℝ c.pt (c.cd (g *ᵥ c₀.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v w) = g *ᵥ fderiv ℝ c₀.pt v w :=
    congrArg (· w) e1
  have l := lam c hc ce m1 (fderiv ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v w)
  rw [e2, log_sum_prod_exists_lem, show ∀ u, mvpoly_poly_eq_lem_10 (g *ᵥ u) = g.map ofReal *ᵥ mvpoly_poly_eq_lem_10 u from fun u => funext (RingHom.map_mulVec ofRealHom g u),
    mulVec_mulVec, ← gp, ← mulVec_mulVec, lam c₀ hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]
theorem polynomial_rings_eq_lem_2402 {A A' κ : Type} [Fintype κ] {X : Set A} {X' : Set A'} {B k a} {b : A → κ → ℂ} (h : CombinatoricsGraphNs12 X B k a b) {g : A' → A}
    (m : ∀ y ∈ X', g y ∈ X) : CombinatoricsGraphNs12 X' B k (fun y => a (g y)) fun y => b (g y) :=
  h.imp fun _ q => ⟨q.1, q.2.1, fun y e => q.2.2.1 _ (m y e), q.2.2.2⟩
theorem artin_galois_eq_lem_3634 {A κ : Type} [Fintype κ] {X : Set A} {B B' k a a'} {b : A → κ → ℂ} (h : CombinatoricsGraphNs12 X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : CombinatoricsGraphNs12 X B' k a' b := h.imp fun _ q => ⟨q.1, q.2.1, fun y m => e y m ▸ q.2.2.1 y m, fun σ x t z =>
  (q.2.2.2 σ x t z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (by positivity))⟩

theorem pull (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsMatrixLePred6 := by
  rintro D₀ D inf_place_fld_8 κ _ _ θ z α w w' B ⟨hm, polynomial_rings_lt_lem_158, abelianHeightsDef_260, constantZero, j, hj, ideal_zmod_eventually_lem, d⟩
  refine ⟨fun x hx η val_fld_3528 n ⟨_, s, s0, h⟩ => ?_, fun k B' F hF polynomial_rings_eq_lem_3844 => ?_⟩
  · obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w' * j x) polynomial_rings_lt_lem_158
    exact ⟨n, t, ne_zero_pow polynomial_rings_lt_lem_158.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ s0) (ideal_zmod_eventually_lem x hx))), fun i => polynomial_rings_prop_of_mvpoly_poly_lem_1076 polynomial_rings_lt_lem_158 (by positivity) (by
      rw [mul_pow, e, mul_assoc]; exact exp_ne_zero_lem_2 (polynomial_rings_prop_lem_1936 (d i) hx) h)⟩
  obtain ⟨c₀, -⟩ := matrix_linear_le_lem_368 D₀
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have f : D₀.ComplexAnalyticNs154 fun x => F (coreArithmeticDef_224 α x) := polynomial_rings_eq_of_matrix_lem_22 hc ce c₀ c (L.submodule_abs_mem_lem_16 hm) hm.2 hF
  have d1 := (W.LinearRecurrenceNs124.exp_norm_le_lem_38 _ _ κ _ _ 0 _ _ _ _ 0 polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem_2402 (g := coreArithmeticDef_224 α) polynomial_rings_eq_lem_3844 hm.2)).2.1
  have d2 := (W.LinearRecurrenceNs124.exp_norm_le_lem_38 _ _ κ _ _ 0 _ _ _ _ 0 polynomial_rings_lt_lem_158 d1).2.2.2.2 j
  refine ⟨_, (polynomial_rings_iff_lem_422 c₀).2 ((((polynomial_rings_iff_lem_422 c₀).1 hj).pow k).mul (((polynomial_rings_iff_lem_422 c₀).1 f).pow w)),
    (W.LinearRecurrenceNs124.exp_norm_le_lem_38 _ _ _ _ _ B _ _ _ _ θ abelianHeightsDef_260 d2).1 d, fun x hx => ⟨fun e => eq_zero_of_pow_eq_zero
      ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (ideal_zmod_eventually_lem x hx))), fun m o => ?_⟩⟩
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 polynomial_rings_lt_lem_158
  exact (artin_galois_ne_zero_lem_4 (polynomial_rings_eq_of_matrix_lem_98 _ hm.2 o) (artin_galois_eq_zero_lem_4 (((cont_deriv_eq_lem_2 c₀ hj x hx).pow k).mul ((cont_deriv_eq_lem_2 c₀ f x hx).pow w)))).congr_left
    fun y => (mul_left_comm _ _ _).trans (congrArg _ (pow_succ' _ _).symm)

theorem mvpoly_poly_coeff_le_lem_2 {κ : Type} [Fintype κ] {q : MvPolynomial κ ℂ} {j : ℕ} (h : q.IsHomogeneous j) (z : q ∈ ZilberPinkHolds κ) :
    ∃ A : ℝ, ∀ (σ : ℂ ≃+* ℂ) x, ‖eval₂Hom σ.toRingHom x q‖ ≤ A * ‖x‖ ^ j := by
  choose A hA using fun μ => (((minpoly ℤ (q.coeff μ)).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨∑ μ ∈ q.support, A μ, fun σ x => ?_⟩
  rw [coe_eval₂Hom, eval₂_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun μ m => ?_
  have := hA μ ⟨σ (q.coeff μ), (minpoly.monic (coeff_eq_of_mvpoly_poly_lem_402 z μ)).mem_rootSet.2 ((Polynomial.aeval_algHom_apply
    σ.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])), rfl⟩
  rw [norm_mul, norm_prod, h.degree_eq_sum_deg_support m, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul this (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _)) (by positivity) ((norm_nonneg _).trans this)

open Z.A in
theorem polynomial_rings_eq_lem_5512 : CoreArithmeticStruct138 := by
  rintro A κ _ Y k a b ⟨P, mvpolyPolyDef_182, ho, z⟩ st
  classical
  obtain ⟨B, s, hB⟩ := matrix_linear_ne_zero_lem_374 ((Finset.range P.natDegree).biUnion fun m => (P.coeff m).coeffs).finite_toSet
  obtain ⟨φ, -⟩ := hB 1 one_ne_zero
  choose! G hG using fun m (q : m ∈ Finset.range P.natDegree) => coeff_exists_lem_90 B (a := P.coeff m) fun c e =>
    s (Finset.mem_biUnion.2 ⟨m, q, e⟩)
  have key : ∀ x ∈ Y, a x ^ P.natDegree + ∑ m ∈ Finset.range P.natDegree,
      aeval (b x) (map (φ : B →+* AlgebraicNumbers) (G m)) * a x ^ m = 0 := fun x hx => by
    have := artin_galois_prop_of_mvpoly_poly_lem_384 B φ (η := fun o : Option κ => o.elim (a x) (b x)) (G := X none ^ P.natDegree +
      ∑ m ∈ Finset.range P.natDegree, rename some (G m) * X none ^ m) (matrix_linear_eq_lem_6230 _ _ _ fun σ c => by
        obtain ⟨x', q, t, e1, e2⟩ := st σ c x hx
        have := (W.PolynomialRingsNs2178.nat_deg_eq_of_mvpoly_poly_lem_12 (RingHom.id ℂ) (fun n => (ho n).1) t _ _).trans (mul_eq_zero_of_right _ (z x' q))
        rw [← e2, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ_comm, mvpolyPolyDef_182.coeff_natDegree, map_one, one_mul] at this
        simp only [map_add, map_sum, map_mul, map_pow, map_X, eval_X, map_rename, eval_rename]
        exact (congrArg _ (Finset.sum_congr rfl fun m q => congrArg (· * _) (congrArg₂ (fun u p => eval u p) e1 (hG m q)))).trans
          this)
    simp only [map_add, map_sum, map_mul, map_pow, map_X, aeval_X, map_rename, aeval_rename] at this
    exact this
  have : Algebra.IsAlgebraic ℤ AlgebraicNumbers := ⟨fun c => (isAlgebraic_algebraMap_iff (algebraMap AlgebraicNumbers ℂ).injective).1
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (ideal_mem_lem_20 c))⟩
  obtain ⟨N, MatrixLinearNs996, hN⟩ := Algebra.IsAlgebraic.exists_integral_multiples (R := ℤ)
    ((Finset.range P.natDegree).biUnion fun m => (map (φ : B →+* AlgebraicNumbers) (G m)).coeffs)
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (mul_self_nonneg N)
  have discrDef_14 : (d : ℂ) = N * N := by exact_mod_cast hd.symm
  have hq : ∀ m ∈ Finset.range P.natDegree, (C ((d : ℂ) ^ (P.natDegree - m)) * map (algebraMap AlgebraicNumbers ℂ)
      (map (φ : B →+* AlgebraicNumbers) (G m))).IsHomogeneous ((P.natDegree - m) * k) ∧ C ((d : ℂ) ^ (P.natDegree - m)) *
        map (algebraMap AlgebraicNumbers ℂ) (map (φ : B →+* AlgebraicNumbers) (G m)) ∈ ZilberPinkHolds κ := fun m q => ⟨((((hG m q ▸ (ho m).1 :
      (map (algebraMap B ℂ) (G m)).IsHomogeneous _).of_map Subtype.val_injective).map _).map _).C_mul _, polynomial_rings_prop_of_mvpoly_poly_lem_966 fun μ => by
    obtain ⟨i, e⟩ := Nat.exists_eq_add_one.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 q))
    rw [coeff_C_mul, coeff_map, e, pow_succ, mul_assoc]
    refine ((isIntegral_natCast d).pow i).mul ?_
    by_cases n : (map (φ : B →+* AlgebraicNumbers) (G m)).coeff μ = 0
    · rw [n, map_zero, mul_zero]; exact isIntegral_zero
    · have := map_isIntegral_int (algebraMap AlgebraicNumbers ℂ) (hN _ (Finset.mem_biUnion.2 ⟨m, q, coeff_mem_coeffs μ n⟩))
      rw [zsmul_eq_mul, map_mul, map_intCast] at this
      rw [discrDef_14, mul_assoc]
      exact (isIntegral_intCast N).mul this⟩
  choose! H hH using fun m q => mvpoly_poly_coeff_le_lem_2 (hq m q).1 (hq m q).2
  have c1 : 1 ≤ 1 + ∑ m ∈ Finset.range P.natDegree, |H m| := le_add_of_nonneg_right (by positivity)
  refine ⟨d, _, Int.natCast_pos.1 (hd ▸ mul_self_pos.2 MatrixLinearNs996), schemes_curves_prop_of_scheme_lem_40 Y _ _ k _ _ b _ id _ (fun m => Finset.mem_range.1) hq
    (fun x hx => ?_) (zero_le_one.trans c1) (fun σ x m q => (hH m q σ x).trans ?_)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩
  · rw [← mul_zero ((d : ℂ) ^ P.natDegree), ← key x hx, mul_add, mul_pow, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun m q => ?_)
    rw [map_mul, eval_C, eval_map, ← aeval_def, id, mul_pow, mul_mul_mul_comm, ← pow_add,
      Nat.sub_add_cancel (Finset.mem_range.1 q).le]
  · rw [mul_pow, ← pow_mul, mul_comm k]
    exact mul_le_mul_of_nonneg_right ((((le_abs_self _).trans (Finset.single_le_sum (f := fun m => |H m|)
      (fun _ _ => abs_nonneg _) q)).trans (le_add_of_nonneg_left zero_le_one)).trans
        (le_self_pow₀ c1 (Nat.sub_pos_of_lt (Finset.mem_range.1 q)).ne')) (by positivity)

end PureShimura.MatrixLinearNs1772.Q
