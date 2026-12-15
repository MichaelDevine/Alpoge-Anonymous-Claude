import Proofs.ComplexAnalytic.QComplexAnalyticExists
import Proofs.PolynomialRings.CoreArithmeticNs170MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.K PureShimura.L Filter Topology PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.CoreArithmeticNs170
open PolynomialRingsNs1684 (PolynomialRingsNs232 val_iff_lem_8 ConvexMeasureSitesNs matrixMatrixDef_106)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ}

section
variable {s : PolynomialRingsNs1658} {E E' : MatrixLinearNs718 s D} {q : CoreArithmeticNs1920 s.s.N ℂ} {Z : IsPolynomialRingsEqPred490 s.s.N ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_eq_lem_4890 (a : PolynomialRingsNs8 s E 0 y) (b : PolynomialRingsNs8 s (q * E) 0 y) : Lie.MatrixLinearNs34 s.H.L q ∧ CoreArithmeticNs3732 s.H s.μ q := by
  obtain ⟨q', c, d, e⟩ := complex_analytic_exists_lem_66 a b
  obtain ⟨-, ⟨S, h⟩, -⟩ := mvpoly_poly_eq_lem_294.1 a
  obtain rfl : q = q' := ext_iff_mulVec.2 fun z => by
    rw [← h.sum_eq_lem_1098 z, mulVec_mulVec (S *ᵥ z), mulVec_mulVec (S *ᵥ z)]; exact congrArg (· *ᵥ _) e
  exact ⟨c, d⟩
theorem matrix_eq_lem_2598 {d α} (a : PolynomialRingsNs8 s E Z y) (k : ArtinGaloisNs3002 D D d α) (e : E' * coeff_deg_sum_mem_lem α = E) : PolynomialRingsNs8 s E' Z (mvpoly_poly_eq_lem_4 α y) :=
  matrix_iff_lem_108.1 (complex_analytic_eq_lem_962 (matrix_iff_lem_108.2 a) k ((Matrix.mul_assoc _ _ _).trans (congrArg _ e)))
theorem matrix_linear_eq_lem_7112 (a : PolynomialRingsNs8 s E Z y) (b : Lie.MatrixLinearNs34 s.H.L q) (f : CoreArithmeticNs3732 s.H s.μ q) : PolynomialRingsNs8 s (q * E) (q *ᵥ Z) y := by
  have := complex_analytic_eq_lem_24 (matrix_iff_lem_108.2 a) b f
  rwa [← Matrix.mul_assoc, show q * ex s.H (-Z) = ex s.H (q *ᵥ -Z) * q by
    simp only [ex, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, b.2, (SemiconjBy.pow_right (b.2 (-Z)) 2).eq, mul_one,
      one_mul], mulVec_neg, Matrix.mul_assoc, matrix_iff_lem_108] at this
end

theorem matrix_linear_exists_of_mvpoly_poly_lem_6 (pd : ArtinGaloisNs40) (matrixLinearDef_1292 : IsMatrixLinearExistsPred392) (lp : IsMatrixLinearIffPred88) (mvpoly_poly_le_of_submodule_lem : IsMatrixLinearExistsPred224) (val_fld_3346 : F.PolynomialRingsNs1912) {d M α x x'} (b : ArtinGaloisNs3002 D D d α) (m : 0 < M) (h3 : 3 ∣ M)
    (IsMatrixLinearLePred76 : x ∈ D.X) (h_step_hyp_25772 : x' ∈ D.X) (h : ∀ j (P : MvPolynomial (Fin (C.r M) × Fin (C.r M)) ℂ), P.IsHomogeneous j →
      (∀ z ∈ D.X, MvPolynomial.eval (fun a => C.θ M z a.1 * C.θ M (mvpoly_poly_eq_lem_4 α z) a.2) P = 0) →
      MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P = 0) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, x' = arithmeticAction γ' (mvpoly_poly_eq_lem_4 α (arithmeticAction γ x)) := by
  obtain ⟨D₂, ι, val_fld_4360⟩ := pd D D
  obtain ⟨V, -, v1, v2⟩ := (val_fld_3346 D ⊤ x).1 ⟨IsMatrixLinearLePred76, fun _ _ _ _ => trivial, fun _ _ => CoreArithmeticNs1734.matrix_linear_mem_lem_2534 _⟩
  obtain ⟨G, hG⟩ := (matrixLinearDef_1292 D D D₂ ι val_fld_4360).1 V α
  have artinGaloisDef_1108 := ((matrixLinearDef_1292 D D D₂ ι val_fld_4360).2.2 V α G hG).2.1
  obtain ⟨T, t1, t2⟩ := (mvpoly_poly_le_of_submodule_lem D D D₂ ι val_fld_4360 C C M V α G x (submoduleMatrixMatrixDef_2 α *ᵥ x) m h3 ⟨v1, b.2.1.2 x IsMatrixLinearLePred76, fun a _ => ⟨fun a' _ =>
    (linear_recurrence_mem_lem_16 b.2.1 a a').symm, by rw [← matrix_eq_lem_1592]; exact (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (submodule_abs_mem_lem_16 b.2.1) _ _).symm⟩⟩ hG).1.1
  have sg : ∀ x x', artin_galois_exists_lem_240 ι (C.θ M) (C.θ M) (card_abs_prod_le_lem ι x x') = fun a => C.θ M x a.1 * C.θ M x' a.2 := fun x x' =>
    funext fun a => by simp only [artin_galois_exists_lem_240, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056]
  obtain ⟨γ, g1, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := t2.ge (show card_abs_prod_le_lem ι x x' ∈ _ from ⟨(val_fld_4360.2.1 x x').2 ⟨IsMatrixLinearLePred76, h_step_hyp_25772⟩, fun _ u => by
    obtain ⟨j, P, mvpolyPolyDef_950, -, rfl⟩ := t1 u
    simp only [sg]
    refine h j P mvpolyPolyDef_950 fun z c => ?_
    rw [← sg]
    exact (t2.le ⟨1, one_mem _, _, ⟨(val_fld_4360.2.1 _ _).2 ⟨c, b.2.1.2 _ c⟩, by
      rw [convex_measure_ne_of_zmod_lem_2, artinGaloisDef_1108]; exact ⟨(v2.ge ⟨c, CoreArithmeticNs1734.matrix_linear_mem_lem_2534 _⟩).2, (mulVec_sub _ _ _).symm⟩⟩, (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 _).symm⟩).2 _ u⟩)
  obtain ⟨γ₁, a1, γ₂, a2, a3⟩ := ((lp D D D₂ ι val_fld_4360).1 M γ h3).1 g1
  obtain ⟨z₁, z₂, rfl⟩ := abs_exists_lem_418 (e := ι) z
  rw [arithmeticAction, a3, matrix_eq_lem_2328 _ Int.cast_zero, abs_eq_lem_874, schemes_curves_eq_of_inj_lem_14] at matrix_linear_ne_zero_lem_38
  have matrix_linear_mem_lem_616 := matrix_linear_mem_lem_1776.2
  rw [convex_measure_ne_of_zmod_lem_2, artinGaloisDef_1108, mulVec_sub, sub_left_inj] at matrix_linear_mem_lem_616
  refine ⟨_, inv_mem a1, γ₂, a2, matrix_linear_ne_zero_lem_38.2.trans (congrArg (arithmeticAction γ₂) ?_)⟩
  rw [show x = arithmeticAction γ₁ z₁ from matrix_linear_ne_zero_lem_38.1, ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248]
  exact matrix_linear_mem_lem_616.2
theorem matrix_linear_eq_lem_14132 (pd : ArtinGaloisNs40) (matrixLinearDef_1292 : IsMatrixLinearExistsPred392) (lp : IsMatrixLinearIffPred88) (mvpoly_poly_le_of_submodule_lem : IsMatrixLinearExistsPred224) (val_fld_3346 : F.PolynomialRingsNs1912) : IsPolynomialRingsEqPred1476 := fun ln norm_sum_eq_lem_28 IsMvpolyPolySumEqZeroPred pos li D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c₁, h, pos⟩ := pos D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₂, -, li⟩ := li D C g IsCoreArithmeticExistsPred526
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have IsMatrixLinearLePred76 := ((p2 _ _ (((p2 U h l).2 _ (matrix_linear_eventually_of_submodule_lem (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have h_step_hyp_25772 := ((p2 _ _ (((p2 U' h' l').2 _ (matrix_linear_eventually_of_submodule_lem (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := complex_analytic_exists_lem_68 (j := 1) s
  obtain ⟨Z', s', z⟩ := complex_analytic_exists_lem_68 (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)) z
  subst e1
  have mvpolyPolyIdealDef_138 := (p2 U h l).1 M k y E a
  have matrix_linear_eq_lem_9940 : h⁻¹ * E' * coeff_deg_sum_mem_lem α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have matrix_linear_eq_lem_662 : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := matrix_linear_eq_lem_4890 (q := h'⁻¹ * h) (complex_analytic_eq_lem_962 mvpolyPolyIdealDef_138 b matrix_linear_eq_lem_9940) (by rw [matrix_linear_eq_lem_662]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := complex_analytic_exists_lem_36 ln mvpolyPolyIdealDef_138 s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : CoreArithmeticNs1946 e.toPolynomialRingsNs1658 (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => mvpoly_poly_eq_lem_4 α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (PolynomialRingsNs8 e.toPolynomialRingsNs1658 · · (mvpoly_poly_eq_lem_4 α (w z))) matrix_linear_eq_lem_662 (mulVec_smul _ z Z)).mp (matrix_linear_eq_lem_7112 (matrix_eq_lem_2598 u b matrix_linear_eq_lem_9940) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, linear_recurrence_eq_lem_96, f1⟩ := (norm_sum_eq_lem_28 D C p e.v k₀ M wt m.1 m.2.1).2.1 x IsMatrixLinearLePred76
  obtain ⟨κ', f', h_ne_zero_hyp_328, h_log_le_hyp_674⟩ := (norm_sum_eq_lem_28 D C p e.v k₀ M wt m.1 m.2.1).2.1 x' h_step_hyp_25772
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (h_log_le_hyp_674 a)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := complex_analytic_eq_lem_1012 IsMvpolyPolySumEqZeroPred e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [core_arithmetic_eq_lem_15176]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [core_arithmetic_eq_lem_15176]) r'
  refine matrix_linear_exists_of_mvpoly_poly_lem_6 (C := C) pd matrixLinearDef_1292 lp mvpoly_poly_le_of_submodule_lem val_fld_3346 b m.1 m.2.1 IsMatrixLinearLePred76 h_step_hyp_25772 fun j P mvpolyPolyDef_950 u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1266 mvpolyPolyDef_950]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (mvpoly_poly_eq_lem_4 α (w z)) * C.θ M (mvpoly_poly_eq_lem_4 α (w z)) a.2 /
    C.θ 3 (mvpoly_poly_eq_lem_4 α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact coeff_eq_lem_286 (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x IsMatrixLinearLePred76)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero linear_recurrence_eq_lem_96 (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero h_ne_zero_hyp_328 (pow_ne_zero _ (s2' a).1.2.1))))

theorem artin_galois_exists_of_submodule_lem (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (c2 : F.ArtinGaloisNs674) {U y} (o : D.ArtinGaloisNs1668 U y) {γ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3)
    (e : arithmeticAction γ '' D.submoduleAbsDef U y = D.submoduleAbsDef U y) : (∀ z ∈ D.cen U, submoduleDef_162 γ *ᵥ z = z) ∧ ∀ a ∈ U, submoduleDef_162 γ *ᵥ a ∈ U := by
  obtain ⟨V, l, t, w⟩ := (val_fld_3346 D U y).1 o
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := c2 D V y γ g t (w.symm ▸ e)
  refine ⟨fun z m => linear_recurrence_eq_lem_500 z (matrix_linear_iff_lem_1120.2 fun x a => matrix_linear_iff_lem_1120.1 m x (l a)), fun z k => ?_⟩
  have q : matrixLinearDef_666 V ⊓ D.pp y = matrixLinearDef_666 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 l)) (by
    rw [finrank_eq_lem_152 o, finrank_eq_lem_152 t.1]; exact Nat.mul_le_mul_left 2 ((val_fld_3436 D U y o).2.1 V t.1 w.ge).1)
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complex_analytic_exists_of_submodule_lem V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (complex_analytic_eq_zero_lem_56 t.1 _ (submodule_iff_lem_144 a) (complex_analytic_eq_zero_lem_58 k)) j)) z
  have c := sub_mem k (l mvpoly_poly_eq_lem_1986)
  rw [← add_sub_cancel b z, mulVec_add]
  generalize z - b = u at polynomial_rings_eq_lem_4406 c
  have n : ∀ x, (∀ r ∈ matrixLinearDef_666 V, ad D.L ℝ x *ᵥ r ∈ matrixLinearDef_666 V) → ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 u ∈ matrixLinearDef_666 U ⊓ D.pp y → ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 u = 0 :=
    fun x a m => complex_analytic_eq_zero_lem_56 t.1 _ (q.ge m).1 fun r d => by rw [matrix_eq_lem_1636, complex_analytic_eq_zero_lem_58 polynomial_rings_eq_lem_4406 _ (a r d), neg_zero]
  have h := n y (matrix_linear_mem_of_submodule_lem_232 t.1.2.2) ⟨o.2.2 _ c, _, rfl⟩
  rw [linear_recurrence_eq_lem_500 u (matrix_linear_iff_lem_1120.2 fun x a => (matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 (t.2 ((⊥ : MatrixLinearNs1520 D.n).comap (ad D.L ℚ u).mulVecLin)
    (fun a (m : _ = 0) b (m' : _ = 0) => (matrix_linear_eq_lem_128 u a b).trans (by
      rw [show ad D.L ℚ u *ᵥ a = 0 from m, show ad D.L ℚ u *ᵥ b = 0 from m', sum_eq_zero_lem_176]; simp)) (fun x ⟨a, v, e⟩ =>
        submodule_matrix_iff_lem_6.2 (by
          rw [← matrix_eq_lem_2154, matrix_eq_lem_1910, n x (matrix_linear_iff_lem_510 t.1.2.1 x a) ⟨matrix_linear_iff_lem_510 o.2.1 x (matrix_linear_iff_lem_238.2 l a) _ (submodule_iff_lem_144 c), ad D.L ℝ v *ᵥ matrix_linear_prop_of_prime_lem_26 u, by
            rw [← e, mulVecLin_apply, mulVecLin_apply, matrix_linear_eq_lem_128, h, mulVec_zero, add_zero]⟩, neg_zero]
          exact zero_mem _)) a)))]
  exact add_mem (l (linear_recurrence_eq_lem_486.le ⟨b, mvpoly_poly_eq_lem_1986, rfl⟩)) c
theorem mvpoly_poly_exists_lem_2 {α : Type} {T : Set α} (f : T.Finite) (R : ℕ → α → Prop) (h3 : ConvexMeasureSitesNs p 3) (h : ∀ M, ConvexMeasureSitesNs p M → ∃ a ∈ T, R M a) :
    ∃ a, ∀ M, ConvexMeasureSitesNs p M → ∃ M', ConvexMeasureSitesNs p M' ∧ M ∣ M' ∧ R M' a := by
  by_contra! c
  choose M m k using c
  have l : ConvexMeasureSitesNs p (3 * ∏ a ∈ f.toFinset, M a) := ⟨mul_pos three_pos (Finset.prod_pos fun a _ => (m a).1), dvd_mul_right _ _,
    h3.2.2.mul_left (Nat.Coprime.prod_left fun a _ => (m a).2.2)⟩
  obtain ⟨a, t, r⟩ := h _ l
  exact k a _ l ((Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 t)).mul_left _) r
theorem artin_galois_le_lem_914 {j M M' : ℕ} {k : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} (h : M ∣ M') : CoreArithmeticNs1650 D j M' k ⊆ CoreArithmeticNs1650 D j M k := fun _ a =>
  ⟨a.1, norm_le_lem_270.2 fun q => (norm_le_lem_270.1 a.2 q).mono (ideal_dvd_lem_2 q h)⟩
theorem matrix_linear_eq_lem_12406 (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (c2 : F.ArtinGaloisNs674) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) : IsPrimeExistsPred170 := by
  intro D p _ U t y j z k hk h3 G h
  have o := abelian_heights_eq_lem_404 G.1
  have core_arithmetic_le_lem_1308 : ConvexMeasureSitesNs p 3 := ⟨three_pos, dvd_rfl, matrix_linear_eq_lem_12938 h3⟩
  obtain ⟨T, hT⟩ := (polynomial_rings_exists_lem_730 D (p ^ j) 3 three_pos).1
  obtain ⟨⟨β, Y⟩, r⟩ := mvpoly_poly_exists_lem_2 ((T.finite_toSet.sep fun β => mvpoly_poly_eq_lem_4 β z ∈ D.X).biUnion fun β b => ((matrix_linear_le_lem_842 D U y o).1 {mvpoly_poly_eq_lem_4 β z}
    (Set.singleton_subset_iff.2 b.2) isCompact_singleton).image (Prod.mk β)) (fun M a => ∃ x ∈ D.submoduleAbsDef U y, ∃ β ∈ CoreArithmeticNs1650 D j M k,
      z = mvpoly_poly_eq_lem_4 β x ∧ ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β * (submoduleDef_162 δ * a.1) = 1 ∧ arithmeticAction δ⁻¹ '' D.submoduleAbsDef U y = a.2) core_arithmetic_le_lem_1308 fun M m => by
    obtain ⟨x, a, β, b, rfl⟩ := h M m
    obtain ⟨β', b', δ, d, e⟩ := hT _ (core_arithmetic_eq_lem_25606 b.1)
    have u : arithmeticAction δ⁻¹ x = mvpoly_poly_eq_lem_4 β' (mvpoly_poly_eq_lem_4 β x) := by
      rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 (mvpoly_poly_eq_lem_4 β' _), ← inv_mul_cancel δ, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, ← core_arithmetic_eq_lem_4192 δ, ← core_arithmetic_eq_lem_9512, ← e, ← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 b.1, matrix_linear_ne_zero_lem_240]
    have i := (core_arithmetic_iff_lem_334.1 (inv_mem d)).1
    exact ⟨(β', _), Set.mem_biUnion (x := β') ⟨b', u ▸ CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 i a.1⟩ ⟨_, ⟨⟨_, i, rfl⟩, _, ⟨x, a, u⟩, rfl⟩, rfl⟩,
      x, a, β, b, rfl, δ, d, e ▸ core_arithmetic_eq_lem_13728 b.1, rfl⟩
  obtain ⟨M₀, -, m0, x, a, β₀, b, e, δ₀, d, u, v⟩ := r 3 core_arithmetic_le_lem_1308
  have : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ w ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction w '' D.submoduleAbsDef U y = D.submoduleAbsDef U y ∧ ∃ β ∈ CoreArithmeticNs1650 D j M k, β * submoduleDef_162 w = β₀ :=
    fun M m c => by
      obtain ⟨M', -, m', -, -, β₁, b', -, δ, d', u', v'⟩ := r (3 * M) ⟨by omega, dvd_mul_right _ _, core_arithmetic_le_lem_1308.2.2.mul_left c⟩
      refine ⟨δ * δ₀⁻¹, mul_mem d' (inv_mem d), ?_, β₁, artin_galois_le_lem_914 ((dvd_mul_left _ _).trans m') b',
        (IsUnit.of_mul_eq_one_right _ u).mul_right_cancel ?_⟩
      · simpa only [Set.image_image, ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, mul_inv_cancel, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248, Set.image_id'] using
          congrArg (arithmeticAction δ '' ·) (v.trans v'.symm)
      · rw [u, mul_assoc, ← mul_assoc (submoduleDef_162 _), ← core_arithmetic_eq_lem_18252, inv_mul_cancel_right, u']
  choose! w abelianHeightsDef_260 complexAnalyticDef_38 β₁ complexAnalyticDef_128 complexAnalyticDef_66 using this
  refine ⟨x, a, w, β₀, artin_galois_le_lem_914 m0 b, e, fun M m c => norm_le_lem_270.2 fun q => ?_, fun M m => ?_⟩
  · have := ((core_arithmetic_le_lem_1774 (norm_nonneg _)).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 (complexAnalyticDef_128 M m c).2 q).symm (norm_nonneg _) (K.core_arithmetic_mem_lem_518 (coprime_exists_lem_14 h3 hk))
      (core_arithmetic_exists_lem_394 combinatorics_graph_prop_lem_2 (complexAnalyticDef_128 M m c).1)).mul (core_arithmetic_mem_lem_976 (w M)) (norm_nonneg _) one_pos.le
    rwa [mul_one, core_arithmetic_mem_lem_1310 h3 hk.1, sub_mul, one_mul, mul_assoc, ← matrix_eq_lem_1392, complexAnalyticDef_66 M m c] at this
  obtain ⟨s1, s2⟩ := artin_galois_exists_of_submodule_lem val_fld_3436 val_fld_3346 c2 o (abelianHeightsDef_260 M m.1 m.2.2) (complexAnalyticDef_38 M m.1 m.2.2)
  exact ⟨⟨abelianHeightsDef_260 M m.1 m.2.2, funext fun i => Int.cast_injective (α := ℚ) (((Int.castRingHom ℚ).map_mulVec _ t i).trans
    (congrFun (s1 (submoduleDef_248 t) (matrix_linear_iff_lem_1120.2 fun a b => by rw [matrix_eq_lem_1910, G.2.2.1 a b, neg_zero])) i)), s2⟩, _, complexAnalyticDef_128 M m.1 m.2.2, by
      rw [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_9512, complexAnalyticDef_66 M m.1 m.2.2, e]⟩

end PureShimura.CoreArithmeticNs1968.Q
