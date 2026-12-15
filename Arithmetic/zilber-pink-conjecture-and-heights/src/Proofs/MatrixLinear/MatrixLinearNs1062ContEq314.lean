import Proofs.MatrixLinear.MatrixLinearNs1062PolyExists24
import Proofs.MatrixLinear.LMatrixLinearMem
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs1062
open Matrix Filter Topology PureShimura.L NormedSpace
variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {r : ℝ}
theorem cont_eq_lem_314 (x : IsPolynomialRingsEqPred490 D.n ℝ) : Continuous (suppSumProdDef D.L x) := (N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762.2 D).1.matrix_mulVec continuous_const
theorem complex_analytic_mem_lem_36 : Continuous (matrixDef_210 (R := ℝ) D.L) := continuous_const.add (((N.CoreArithmeticNs1438.cont_eq_lem_14 D).pow 2).const_smul (2 : ℝ))
theorem cont_mem_lem_10 (x : IsPolynomialRingsEqPred490 D.n ℝ) : Continuous (deriv_mem_lem_36 D.L x) := (continuous_const.mul complex_analytic_mem_lem_36).matrix_trace
theorem matrix_linear_iff_lem_522 {g : CoreArithmeticNs1920 D.n ℚ} (m : g ∈ CoreArithmeticNs3954 D) : PolynomialRingsNs2040 D g := by
  have k : ∀ {g : CoreArithmeticNs1920 D.n ℚ}, g.rank = D.n ↔ IsUnit g := fun {g} => ⟨fun e => mulVec_surjective_iff_isUnit.1
    (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit g u).trans (Fintype.card_fin _)⟩
  induction m using Submonoid.closure_induction with
  | mem g m => exact m.elim fun _ m => m.elim fun _ m => m.1
  | one => exact ⟨⟨k.2 isUnit_one, rfl, fun x => by rw [one_mulVec, one_mul, mul_one], fun y hy =>
      ((congrArg (· *ᵥ y) matrix_eq_lem_870).trans (one_mulVec y)).symm ▸ hy⟩, fun x _ => one_mulVec x⟩
  | mul a b _ _ p q => exact ⟨⟨k.2 ((k.1 p.1.1).mul (k.1 q.1.1)), rfl, MatrixLinearNs2814.mul p.1.2.2.1 q.1.2.2.1, fun y hy =>
      ((congrArg (· *ᵥ y) (matrix_eq_lem_2850 a b)).trans (mulVec_mulVec y _ _).symm).symm ▸ p.1.2.2.2 _ (q.1.2.2.2 y hy)⟩,
      fun x h => by rw [← mulVec_mulVec, q.2 x h, p.2 x h]⟩
def AnalyticSubmoduleStruct : Prop := ∀ (D : PolynomialRingsNs280) y, D.CombinatoricsGraphNs366 y → exp (ad D.L ℝ (Real.pi • y)) ∈ closure (submoduleMatrixMatrixDef_2 '' {a | PolynomialRingsNs2040 D a})
theorem schemes_curves_eq_lem_1218 (e : IsMatrixLinearExistsPred272) : AnalyticSubmoduleStruct := fun D y m => (e D y m).2.elim fun _ k =>
  closure_mono (Set.image_mono fun _ i => matrix_linear_iff_lem_522 (k.1 i)) (k.2.2.2.1 _)
variable (h : x ∈ D.X)
include h
theorem abs_iff_lem_40 (sp : AnalyticSubmoduleStruct) : matrixDef_210 D.L x ∈ closure (submoduleMatrixMatrixDef_2 '' {a | PolynomialRingsNs2040 D a}) := closure_closure.le (map_mem_closure complex_analytic_mem_lem_36
  ((finrank_submodule_eq_lem_24 matrix_linear_eq_lem_10916 submodule_eq_lem_448 D).2.2 ⊤ x ⟨h, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩) fun y m =>
    mulVec_injective (funext (matrix_linear_eq_lem_8948 (matrix_linear_mem_lem_2604 m.2.1))) ▸ sp D y m.2)
theorem abs_mem_lem_30 : y ∈ matrixLinearDef_486 D x r ↔ y ∈ D.X ∧ deriv_mem_lem_36 D.L x y < r := by
  rw [deriv_mem_lem_36, ← nonsing_inv_mul_cancel_left _ (matrixDef_210 D.L x * matrixDef_210 D.L y) (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 h)).det_pos.ne'.isUnit, primeDef (matrix_linear_mem_lem_2604 h)]
  rfl
theorem matrix_linear_eq_of_mvpoly_poly_lem_274 (hy : y ∈ D.X) : ∃ Y, MatrixLinearNs2128 D.L x Y ∧ y = suppSumProdDef D.L x Y := by
  obtain ⟨b, q, rfl⟩ := (closed_eq_lem_2 (matrix_linear_mem_lem_2604 h)).1.le (matrix_linear_iff_lem_1008 h ▸ hy)
  exact (matrix_linear_exists_lem_1332 (matrix_linear_mem_lem_2604 h) q).imp fun _ k => ⟨k.1, k.2.1⟩
theorem compact_abs_le_lem_6 (r : ℝ) : IsCompact {Y | MatrixLinearNs2128 D.L x Y ∧ deriv_mem_lem_36 D.L x (suppSumProdDef D.L x Y) ≤ r} :=
  matrix_linear_exists_lem_198 (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 h)) (r - D.n) ((isClosed_eq (by fun_prop) continuous_neg).inter
    (isClosed_le ((cont_mem_lem_10 x).comp (cont_eq_lem_314 x)) continuous_const)) fun _ m => le_sub_iff_add_le'.2 ((low (matrix_linear_mem_lem_2604 h) m.1).trans m.2)
theorem compact_abs_le_lem_4 (r : ℝ) : IsCompact {y ∈ D.X | deriv_mem_lem_36 D.L x y ≤ r} := by
  convert (compact_abs_le_lem_6 h r).image (cont_eq_lem_314 x) using 1
  refine Set.ext fun y => ⟨fun m => ?_, ?_⟩
  · obtain ⟨Y, p, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 h m.1
    exact ⟨Y, ⟨p, m.2⟩, rfl⟩
  · rintro ⟨Y, m, rfl⟩
    exact ⟨cont_mem_lem_18 Y h, m.2⟩
theorem convex_measure_le_lem_46 {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (a : S ⊆ D.X) (b : x ∈ S)
    (c : ∀ Y, MatrixLinearNs2128 D.L x Y → suppSumProdDef D.L x Y ∈ S → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → suppSumProdDef D.L x (t • Y) ∈ S) : ContractibleSpace S := by
  have h0 := matrix_linear_mem_lem_2604 h
  have c1 : Continuous fun Y : D.pp x => suppSumProdDef D.L x Y := (cont_eq_lem_314 x).comp continuous_subtype_val
  have e : IsClosedEmbedding fun Y : D.pp x => suppSumProdDef D.L x Y := .of_continuous_injective_isClosedMap c1
    (fun Y Y' e => Subtype.ext (inj h0 ((matrix_linear_iff_lem_1196 h0).1 Y.2) ((matrix_linear_iff_lem_1196 h0).1 Y'.2) e))
    (isProperMap_iff_isCompact_preimage.2 ⟨c1, fun K hK => by
      obtain ⟨r, hr⟩ := (hK.image (cont_mem_lem_10 x)).bddAbove
      exact ((D.pp x).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
        (compact_abs_le_lem_6 h r)).of_isClosed_subset (hK.isClosed.preimage c1) fun Y m => ⟨(matrix_linear_iff_lem_1196 h0).1 Y.2, hr ⟨_, m, rfl⟩⟩⟩).isClosedMap
  have := (starConvex_zero_iff.2 fun Y m t t0 t1 => c _ ((matrix_linear_iff_lem_1196 h0).1 Y.2) m t t0 t1 :
    StarConvex ℝ 0 ((fun Y : D.pp x => suppSumProdDef D.L x Y) ⁻¹' S)).contractibleSpace ⟨0, show suppSumProdDef D.L x 0 ∈ S from artin_galois_iff_lem_36.symm ▸ b⟩
  exact (e.isEmbedding.homeomorphOfSubsetRange fun y m => (matrix_linear_eq_of_mvpoly_poly_lem_274 h (a m)).elim fun Y k =>
    ⟨⟨Y, (matrix_linear_iff_lem_1196 h0).2 k.1⟩, k.2.symm⟩).symm.contractibleSpace
theorem den (sp : AnalyticSubmoduleStruct) (hy : y ∈ D.X) : y ∈ closure ((fun a => submoduleMatrixMatrixDef_2 a *ᵥ x) '' {a | PolynomialRingsNs2040 D a}) := by
  obtain ⟨Y, p, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 h hy
  have q := (artin_galois_mem_lem_944 p 2⁻¹).ex (matrix_linear_mem_lem_2604 h)
  have := map_mem_closure (f := (· *ᵥ x)) (t := (fun a => submoduleMatrixMatrixDef_2 a *ᵥ x) '' {a | PolynomialRingsNs2040 D a}) (by fun_prop)
    (abs_iff_lem_40 (cont_mem_lem_18 ((2⁻¹ : ℝ) • Y) h) sp) (by
      rintro _ ⟨a, m, rfl⟩
      exact ⟨a, m, rfl⟩)
  beta_reduce at this
  rwa [q.1.matrixDef_210 (matrix_exp_eq_lem _), mul_assoc, ← q.2.1, ← mul_assoc, ← mulVec_mulVec, matrix_eq_lem_2460,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← matrix_linear_eq_lem_7480, ← add_smul, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num,
    one_smul] at this
theorem matrix_linear_eq_lem_3770 (l : D.n < r) : ContractibleSpace (matrixLinearDef_486 D x r) :=
  have k := (card_eq_lem_616 (matrix_linear_mem_lem_2604 h)).trans_lt l
  convex_measure_le_lem_46 h (fun _ m => m.1) ((abs_mem_lem_30 h).2 ⟨h, k⟩) fun _ p m _ t0 t1 =>
    (abs_mem_lem_30 h).2 ⟨cont_mem_lem_18 _ h, conv (matrix_linear_mem_lem_2604 h) p (matrix_linear_mem_lem_2604 h) k ((abs_mem_lem_30 h).1 m).2 t0 t1⟩
omit h
theorem core_arithmetic_mem_lem_4 (sp : AnalyticSubmoduleStruct) : IsMatrixLinearExistsPred546 := fun D c h => by
  have h0 := matrix_linear_mem_lem_2604 h
  refine ⟨fun r l => matrix_linear_eq_lem_3770 h (by exact_mod_cast l),
    convex_measure_le_lem_46 h le_rfl h fun Y _ _ _ _ _ => cont_mem_lem_18 _ h, fun c' h' r => isPreconnected_of_forall_pair fun x m y m' => ?_,
    fun U hU => ?_⟩
  · obtain ⟨Y, p, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 m.1.1 m'.1.1
    have k : ∀ {c}, c ∈ D.X → x ∈ matrixLinearDef_486 D c r → suppSumProdDef D.L x Y ∈ matrixLinearDef_486 D c r → ∀ t ∈ Set.Icc (0 : ℝ) 1, suppSumProdDef D.L x (t • Y) ∈ matrixLinearDef_486 D c r :=
      fun h a b t i => (abs_mem_lem_30 h).2 ⟨cont_mem_lem_18 _ a.1, conv (matrix_linear_mem_lem_2604 a.1) p (matrix_linear_mem_lem_2604 h) ((abs_mem_lem_30 h).1 a).2 ((abs_mem_lem_30 h).1 b).2 i.1 i.2⟩
    exact ⟨(fun t : ℝ => suppSumProdDef D.L x (t • Y)) '' Set.Icc 0 1, Set.image_subset_iff.2 fun t i => ⟨k h m.1 m'.1 t i, k h' m.2 m'.2 t i⟩,
      ⟨0, Set.left_mem_Icc.2 zero_le_one, (congrArg _ (zero_smul _ _)).trans artin_galois_iff_lem_36⟩,
      ⟨1, Set.right_mem_Icc.2 zero_le_one, congrArg _ (one_smul _ _)⟩,
      isPreconnected_Icc.image _ ((cont_eq_lem_314 x).comp (by fun_prop)).continuousOn⟩
  obtain ⟨r₀, convexMeasureDef_642, sub⟩ : ∃ r₀ : ℝ, D.n < r₀ ∧ matrixLinearDef_486 D c r₀ ⊆ U := by
    obtain ⟨V, o, m, sub⟩ := mem_nhdsWithin.1 hU
    obtain ⟨r, l, k⟩ := ((compact_abs_le_lem_4 h (D.n + 1)).diff o).exists_forall_le' (cont_mem_lem_10 c).continuousOn (a := D.n) fun y i => by
      obtain ⟨Y, p, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 h i.1.1
      exact (lt_add_of_pos_right _ ((matrix_linear_eq_lem_5762 h0).dotProduct_mulVec_pos fun e => i.2 (by rwa [e, artin_galois_iff_lem_36]))).trans_le (low h0 p)
    refine ⟨min r (D.n + 1), lt_min l (lt_add_one _), fun y i => sub ⟨by_contra fun j => ?_, i.1⟩⟩
    have := lt_min_iff.1 ((abs_mem_lem_30 h).1 i).2
    exact this.1.not_ge (k y ⟨⟨i.1, this.2.le⟩, j⟩)
  obtain ⟨r₁, l1, sqrtNormIntegralDef⟩ := exists_between convexMeasureDef_642
  obtain ⟨l, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ : ∃ l : ℝ, l ^ 2 * D.n < r₁ ∧ 1 < l :=
    ((((by fun_prop : Continuous fun l : ℝ => l ^ 2 * D.n).tendsto' 1 D.n (by simp)).eventually_lt_const l1).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := Set.Ioi 1))).exists
  have matrix_linear_prop_of_prime_lem_26 : Continuous (matrixMatrixDef_250 D.L) := (continuous_const.mul complex_analytic_mem_lem_36).neg
  have k : ∀ x ∈ {y ∈ D.X | deriv_mem_lem_36 D.L c y ≤ r₁}, ∃ a, (PolynomialRingsNs2040 D a ∧ submoduleMatrixMatrixDef_2 a *ᵥ c ∈ matrixLinearDef_486 D c r₀) ∧
      ∀ᶠ z in 𝓝 x, z ∈ D.X → (l • matrixMatrixDef_250 D.L z - matrixMatrixDef_250 D.L (submoduleMatrixMatrixDef_2 a *ᵥ c)).PosDef := fun x m => by
    have he : ∀ {z w}, z ∈ D.X → w ∈ D.X → (l • matrixMatrixDef_250 D.L z - matrixMatrixDef_250 D.L w).IsHermitian := fun a b =>
      ((matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 a)).smul (zero_lt_one.trans core_arithmetic_le_lem_2090)).1.sub (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 b)).1
    obtain ⟨_, ⟨a, q, rfl⟩, a1, a2⟩ := ((mem_closure_iff_frequently.1 (den h sp m.1)).and_eventually
      ((((cont_mem_lem_10 c).tendsto x).eventually_lt_const (m.2.trans_lt sqrtNormIntegralDef)).and (matrix_linear_eventually_of_cont_lem_8 (M := fun w => l • matrixMatrixDef_250 D.L x - matrixMatrixDef_250 D.L w)
        (continuous_const.sub matrix_linear_prop_of_prime_lem_26) (by
          convert (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 m.1)).smul (sub_pos.2 core_arithmetic_le_lem_2090) using 1
          rw [sub_smul, one_smul])))).exists
    have a3 := q.1.2.2.2 c h
    exact ⟨a, ⟨q, (abs_mem_lem_30 h).2 ⟨a3, a1⟩⟩, (matrix_linear_eventually_of_cont_lem_8 (M := fun z => l • matrixMatrixDef_250 D.L z - matrixMatrixDef_250 D.L (submoduleMatrixMatrixDef_2 a *ᵥ c))
      ((matrix_linear_prop_of_prime_lem_26.const_smul l).sub continuous_const) (a2 (he m.1 a3))).mono fun z i j => i (he j a3)⟩
  choose! a a1 a2 using k
  obtain ⟨t, t1, t2⟩ := (compact_abs_le_lem_4 h r₁).elim_nhds_subcover _ a2
  refine ⟨r₀, l, convexMeasureDef_642, core_arithmetic_le_lem_2090, sub, insert 1 (a '' t), (t.finite_toSet.image _).insert _, Set.mem_insert _ _, ?_, fun r hr y m => ?_⟩
  · rintro _ (rfl | ⟨x, m, rfl⟩)
    exacts [⟨matrix_linear_iff_lem_522 (one_mem _), by rw [matrix_eq_lem_870, one_mulVec]; exact (abs_mem_lem_30 h).2 ⟨h, (card_eq_lem_616 h0).trans_lt convexMeasureDef_642⟩⟩, a1 x (t1 x m)]
  obtain ⟨hy, m⟩ := (abs_mem_lem_30 h).1 m
  rcases lt_or_ge (deriv_mem_lem_36 D.L c y) r with i | i
  · exact Set.mem_biUnion (Set.mem_insert _ _) ⟨y, (abs_mem_lem_30 h).2 ⟨hy, i⟩, by rw [matrix_eq_lem_870, one_mulVec]⟩
  obtain ⟨z, hz, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ z ∈ D.X, deriv_mem_lem_36 D.L c z = r₁ ∧ r₁ * deriv_mem_lem_36 D.L z y ≤ D.n * deriv_mem_lem_36 D.L c y := by
    obtain ⟨Y, p, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 h hy
    obtain ⟨s, j, e⟩ := intermediate_value_Icc zero_le_one (f := fun s : ℝ => deriv_mem_lem_36 D.L c (suppSumProdDef D.L c (s • Y)))
      ((cont_mem_lem_10 c).comp ((cont_eq_lem_314 c).comp (by fun_prop))).continuousOn (show r₁ ∈ _ by
        simp only [zero_smul, one_smul, artin_galois_iff_lem_36, card_eq_lem_616 h0]
        exact ⟨l1.le, by linarith⟩)
    exact ⟨_, cont_mem_lem_18 _ h, e, e ▸ matrix_linear_le_lem_876 h0 p j.1 j.2⟩
  obtain ⟨x, j, e⟩ := Set.mem_iUnion₂.1 (t2 ⟨hz, matrix_linear_mem_lem_1776.le⟩)
  have q := (a1 x (t1 x j)).1.1
  obtain ⟨w, hw, rfl⟩ := (bij_subset_lem q).2 hy
  refine Set.mem_biUnion (Set.mem_insert_of_mem _ ⟨x, j, rfl⟩) ⟨w, (abs_mem_lem_30 h).2 ⟨hw, ?_⟩, rfl⟩
  obtain ⟨g, u⟩ := (mulVec_injective_iff_isUnit.1 (bij_subset_lem q).1.1).exists_right_inv
  have h1 := poly_exists_lem_24 (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hy)) (T := l • (matrixDef_210 D.L (submoduleMatrixMatrixDef_2 (a x) *ᵥ w) * matrixDef_210 D.L z) -
    matrixDef_210 D.L (submoduleMatrixMatrixDef_2 (a x) *ᵥ w) * matrixDef_210 D.L (submoduleMatrixMatrixDef_2 (a x) *ᵥ c)) (by
      rw [mul_sub, mul_smul_comm, primeDef (matrix_linear_mem_lem_2604 hy), primeDef (matrix_linear_mem_lem_2604 hy)]
      exact (e hz).posSemidef)
  have h2 : (matrixDef_210 D.L (submoduleMatrixMatrixDef_2 (a x) *ᵥ w) * matrixDef_210 D.L (submoduleMatrixMatrixDef_2 (a x) *ᵥ c)).trace = deriv_mem_lem_36 D.L c w := by
    rw [MatrixLinearNs2814.matrixDef_210 (submodule_abs_mem_lem_16 q.2.2) u, MatrixLinearNs2814.matrixDef_210 (submodule_abs_mem_lem_16 q.2.2) u, mul_assoc, ← mul_assoc g, ← mul_assoc g, mul_eq_one_comm.1 u,
      one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 u, one_mul, trace_mul_comm, deriv_mem_lem_36]
  rw [trace_sub, trace_smul, h2, trace_mul_comm, smul_eq_mul, ← deriv_mem_lem_36, sub_nonneg] at h1
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have core_arithmetic_le_lem_6338 := zero_le_one.trans core_arithmetic_le_lem_2090.le
  refine lt_of_mul_lt_mul_left (a := r₁) ?_ (n0.trans l1.le)
  linarith [mul_le_mul_of_nonneg_left h1 (n0.trans l1.le), mul_le_mul_of_nonneg_left matrix_linear_ne_zero_lem_38 core_arithmetic_le_lem_6338,
    mul_le_mul_of_nonneg_left m.le (mul_nonneg core_arithmetic_le_lem_6338 n0), mul_lt_mul_of_pos_right core_arithmetic_le_lem_1308 (n0.trans_lt (convexMeasureDef_642.trans_le hr))]
end PureShimura.MatrixLinearNs826.MatrixLinearNs1062
