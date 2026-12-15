import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
noncomputable section
open Filter Topology UniformSpace
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs352
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
def contDef_44 : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S where
  toFun := matrix_linear_eq_lem_166
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
theorem mvpoly_poly_eq_lem_10 (x : S →L[ℂ] S) (s : S) : x.completion (s : Completion S) = (x s : S) := by simp
theorem matrix_det_eq_zero_lem_2 (x y : S →L[ℂ] S) (u : Completion S) : (x * y).completion u = x.completion (y.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (x * y).completion.continuous (x.completion.continuous.comp y.completion.continuous)
  | ih a => rw [mvpoly_poly_eq_lem_10, mvpoly_poly_eq_lem_10, mvpoly_poly_eq_lem_10]; rfl
theorem matrix_linear_prop_of_matrix_lem (pl : TensorLiouvilleStruct28) (matrix_linear_eq_lem_7212 : IsMatrixLinearMemPred6) (schemesCurvesDef_666 : IsMatrixLinearExistsPred76) (artin_galois_le_lem_818 : IsFinrankMemPred4) (P : MatrixLinearNs696 S) (core_arithmetic_ne_zero_lem_632 : P.IsMatrixLinearExistsPred410) {r : ℕ} {b : Fin r → Completion S}
    (fb : P.IsFrame b) {n k : ℕ} (cont_mem_lem_4 : IsTensorLiouvilleEqZeroPred2 n (P.N - P.h)) (matrix_linear_eq_of_cont_lem_18 : IsTensorLiouvilleEqZeroPred2 n (P.N + P.h)) {a : S} (ha : (a : Completion S) ∈ P.ConvexMeasureNs1628ᗮ)
    (h0 : P.IsPolynomialRingsExistsPred102 a = 0) (h1 : card_abs_prod_le_lem n 1 (P.N - P.h) a = a) (h2 : card_abs_prod_le_lem n k (P.N + P.h) a = a)
    (reg : ∀ u, MatrixLinearNs696.MatrixLinearNs2860 P.IsPolynomialRingsExistsPred102 u a → (card_abs_prod_le_lem n 0 (P.N - P.h)).completion u = u → ∃ s : S, (s : Completion S) = u ∧ P.IsPolynomialRingsExistsPred102 s = a) :
    ∃ s : S, (s : Completion S) ∈ P.ConvexMeasureNs1628ᗮ ∧ P.IsPolynomialRingsExistsPred102 s = a ∧ card_abs_prod_le_lem n 0 (P.N - P.h) s = s ∧ card_abs_prod_le_lem n k (P.N + P.h) s = s := by
  obtain ⟨integrable_deriv_eq_of_cont_lem, -, -, -, -, -, hm, -, h_mem_hyp_2182, -, mvpoly_poly_weighted_homog_le_lem_2, -⟩ := matrix_linear_eq_lem_7212 S P core_arithmetic_ne_zero_lem_632.1
  obtain ⟨-, -, m1, -, -, -, -, log_sum_prod_exists_lem, -⟩ := artin_galois_le_lem_818 S P core_arithmetic_ne_zero_lem_632 r b fb
  unfold ConvexMeasureNs1494 at h_mem_hyp_2182 mvpoly_poly_weighted_homog_le_lem_2
  have nm : P.N ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := Algebra.subset_adjoin (Set.mem_insert _ _)
  have abs_ne_zero_lem_140 : ∀ j, ∀ y ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, ∀ u ∈ P.ConvexMeasureNs1628ᗮ, (card_abs_prod_le_lem n j y).completion u ∈ P.ConvexMeasureNs1628ᗮ := fun j y hy u hu => (log_sum_prod_exists_lem _).2.2.1 (by
    rw [(m1 (card_abs_prod_le_lem n j y) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hy) (Polynomial.aeval_mem_adjoin_singleton ℂ y))).2 u, (log_sum_prod_exists_lem u).2.2.2 hu,
      Matrix.mulVec_zero])
  have tensor_liouville_eq_lem : ∀ j (y : S →L[ℂ] S), card_abs_prod_le_lem n j (matrix_linear_eq_lem_166 y) = matrix_linear_eq_lem_166 (card_abs_prod_le_lem n j y) := fun j y => Polynomial.aeval_algHom_apply contDef_44 y _
  have h_step_hyp_23128 : ConvexMeasureNs1494 (matrix_linear_eq_lem_166 (P.N - P.h)) P.IsPolynomialRingsExistsPred102 (-2) := by
    show (matrix_linear_eq_lem_166 P.N - matrix_linear_eq_lem_166 P.h) * P.IsPolynomialRingsExistsPred102 - P.IsPolynomialRingsExistsPred102 * (matrix_linear_eq_lem_166 P.N - matrix_linear_eq_lem_166 P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, h_mem_hyp_2182, mvpoly_poly_weighted_homog_le_lem_2, ← sub_smul]
    norm_num
  have h_step_hyp_51692 : matrix_linear_eq_lem_166 (P.N + P.h) * P.IsPolynomialRingsExistsPred102 = P.IsPolynomialRingsExistsPred102 * matrix_linear_eq_lem_166 (P.N + P.h) := sub_eq_zero.1 (by
    show (matrix_linear_eq_lem_166 P.N + matrix_linear_eq_lem_166 P.h) * P.IsPolynomialRingsExistsPred102 - P.IsPolynomialRingsExistsPred102 * (matrix_linear_eq_lem_166 P.N + matrix_linear_eq_lem_166 P.h) = _
    rw [add_mul, mul_add, add_sub_add_comm, h_mem_hyp_2182, mvpoly_poly_weighted_homog_le_lem_2, ← add_smul, neg_add_cancel, zero_smul])
  have h_step_hyp_17902 : IsTensorLiouvilleEqZeroPred2 n (matrix_linear_eq_lem_166 (P.N - P.h)) := (Polynomial.aeval_algHom_apply contDef_44 (P.N - P.h) _).trans ((congrArg contDef_44 cont_mem_lem_4).trans (map_zero _))
  have mvpoly_poly_card_le_lem_30 : ∀ s, card_abs_prod_le_lem n 1 (P.N - P.h) (P.IsPolynomialRingsExistsPred102 s) = P.IsPolynomialRingsExistsPred102 (card_abs_prod_le_lem n 0 (P.N - P.h) s) := fun s => by
    have := (((pl _ n _).2.2.1 h_step_hyp_17902).2.2.2.2.2.2.1 _ h_step_hyp_23128).2.1 0
    rw [tensor_liouville_eq_lem, tensor_liouville_eq_lem] at this
    exact LinearMap.congr_fun this s
  have core_arithmetic_le_lem_3520 : ∀ s, card_abs_prod_le_lem n k (P.N + P.h) (P.IsPolynomialRingsExistsPred102 s) = P.IsPolynomialRingsExistsPred102 (card_abs_prod_le_lem n k (P.N + P.h) s) := fun s => by
    have := ((pl _ n _).1 _ _ h_step_hyp_51692).1 k
    rw [tensor_liouville_eq_lem] at this
    exact LinearMap.congr_fun this s
  have combinatorics_graph_mem_lem_360 : Commute P.N P.h := core_arithmetic_ne_zero_lem_632.1.sl.prop_fld_2216 ▸ (core_arithmetic_ne_zero_lem_632.1.val_fld_682.mul_right core_arithmetic_ne_zero_lem_632.1.val_fld_3842).sub_right (core_arithmetic_ne_zero_lem_632.1.val_fld_3842.mul_right core_arithmetic_ne_zero_lem_632.1.val_fld_682)
  have matrixLinearDef_184 : Commute (P.N + P.h) (P.N - P.h) := ((Commute.refl _).sub_right combinatorics_graph_mem_lem_360).add_left (combinatorics_graph_mem_lem_360.symm.sub_right (Commute.refl _))
  have cm := ((pl _ n _).1 _ _ (((pl _ n _).1 _ _ matrixLinearDef_184.eq).1 k).symm).1 0
  have iA := (((pl _ n _).2.2.1 cont_mem_lem_4).1 0 0).trans (if_pos rfl)
  have abs_mem_lem_250 := (((pl _ n _).2.2.1 matrix_linear_eq_of_cont_lem_18).1 k k).trans (if_pos rfl)
  obtain ⟨u, hu, s, s1, s2⟩ := schemesCurvesDef_666 S P core_arithmetic_ne_zero_lem_632 a ha (P.IsPolynomialRingsExistsPred102, P.matrixLinearDef_476) (.tail _ (.tail _ (.head _))) fun s => by
    rw [Completion.inner_coe]
    exact (integrable_deriv_eq_of_cont_lem.adj.symm s a).trans (by rw [h0, inner_zero_right])
  obtain ⟨t, t1, t2⟩ := reg ((card_abs_prod_le_lem n 0 (P.N - P.h)).completion u) ⟨fun j => card_abs_prod_le_lem n 0 (P.N - P.h) (s j),
    (((card_abs_prod_le_lem n 0 (P.N - P.h)).completion.continuous.tendsto u).comp s1).congr fun j => mvpoly_poly_eq_lem_10 _ _, by
      have := ((card_abs_prod_le_lem n 1 (P.N - P.h)).completion.continuous.tendsto _).comp s2
      rw [mvpoly_poly_eq_lem_10, h1] at this
      exact this.congr fun j => (mvpoly_poly_eq_lem_10 _ _).trans (congrArg _ (mvpoly_poly_card_le_lem_30 _))⟩ (by rw [← matrix_det_eq_zero_lem_2, iA])
  have matrix_linear_le_lem_2088 : card_abs_prod_le_lem n 0 (P.N - P.h) t = t := Completion.coe_injective S (by rw [← mvpoly_poly_eq_lem_10, t1, ← matrix_det_eq_zero_lem_2, iA])
  refine ⟨card_abs_prod_le_lem n k (P.N + P.h) t, ?_, by rw [← core_arithmetic_le_lem_3520, t2, h2], ?_, ContinuousLinearMap.ext_iff.1 abs_mem_lem_250 t⟩
  · rw [← mvpoly_poly_eq_lem_10, t1]
    exact abs_ne_zero_lem_140 _ _ (add_mem nm hm) _ (abs_ne_zero_lem_140 _ _ (sub_mem nm hm) _ hu)
  · exact (ContinuousLinearMap.ext_iff.1 cm t).trans (congrArg (fun v => card_abs_prod_le_lem n k (P.N + P.h) v) matrix_linear_le_lem_2088)
end MatrixLinearNs352

theorem matrix_linear_eq_lem_922 : CoreArithmeticNs2628 → Regular2 → IsConvexMeasureEventuallyPred18 := by
  intro H reg n V _ _ _ G Z K k a ha ty loc
  obtain ⟨matrix_linear_le_lem_2040, -, -, -, -, -, polynomial_rings_le_lem_1078, -, core_arithmetic_le_lem_1400⟩ := H.CoreArithmeticNs2762 n V G Z K
  obtain ⟨g1, g2, coreArithmeticDef_2204, -⟩ := H.CombinatoricsGraphNs1000 n V G
  obtain ⟨core_arithmetic_ne_zero_lem_632, b, fb⟩ := (H.IsMvpolyPolyIdealExistsPred44 n V G Z).2 K
  have coreArithmeticDef_1432 : K.IsCoreArithmeticPropPred12 K.P.N fun _ => G.N := matrix_linear_le_lem_2040 _ ((H.MatrixLinearNs238 n V G Z).2.2.2.1 _ (.head _))
  have absSumDef_22 : K.IsCoreArithmeticPropPred12 K.P.h fun _ => G.h := matrix_linear_le_lem_2040 _ ((H.MatrixLinearNs238 n V G Z).2.2.2.1 _ (.tail _ (.head _)))
  have combinatorics_graph_le_lem_1364 : K.IsCoreArithmeticPropPred12 (K.P.N - K.P.h) fun _ => G.N - G.h := fun s x => by
    rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, coreArithmeticDef_1432, absSumDef_22, ContinuousLinearMap.sub_apply]
  have core_arithmetic_mem_lem_248 : K.IsCoreArithmeticPropPred12 (K.P.N + K.P.h) fun _ => G.N + G.h := fun s x => by
    rw [ContinuousLinearMap.add_apply, map_add, Pi.add_apply, coreArithmeticDef_1432, absSumDef_22, ContinuousLinearMap.add_apply]
  have matrixLinearDef_1292 : ∀ X (T : V →L[ℂ] V), K.IsCoreArithmeticPropPred12 X (fun _ => T) → IsTensorLiouvilleEqZeroPred2 n T → IsTensorLiouvilleEqZeroPred2 n X := fun X T h g =>
    ContinuousLinearMap.ext fun s => K.inj (funext fun x => (polynomial_rings_le_lem_1078 _ _ _ h s x).trans
      ((ContinuousLinearMap.ext_iff.1 g _).trans (congrFun (map_zero K.ι) x).symm))
  have h1 : card_abs_prod_le_lem n 1 (K.P.N - K.P.h) a = a := K.inj (funext fun x => (polynomial_rings_le_lem_1078 _ _ _ combinatorics_graph_le_lem_1364 a x).trans (ty x).1)
  have h0 : K.P.IsPolynomialRingsExistsPred102 a = 0 := K.inj (funext fun x => by
    obtain ⟨c, f, hc, hx, ev⟩ := loc x
    have e : fderiv ℝ (G.matrixLinearDef_544 f) (c x) = fderiv ℝ (G.rep (K.ι a) c) (c x) := EventuallyEq.fderiv_eq (ev.mono fun y h => h.2.2)
    have z := (H.CoreArithmeticNs3744 n V G f _ ev.self_of_nhds.1).2.2.2.1
    have e' : G.matrixLinearDef_544 (G.rep (K.ι a) c) (c x) = G.matrixLinearDef_544 (G.matrixLinearDef_544 f) (c x) := Finset.sum_congr rfl fun j _ => by rw [polynomialRingsDef_2, polynomialRingsDef_2, e]
    rw [(((H.D2 n V G Z).1 (K.ι (K.P.IsPolynomialRingsExistsPred102 a)) x).2 c ((H.D1 n Z).1 c hc).1 hx).1, (core_arithmetic_le_lem_1400 c a hc _ (c.map_source hx)).1, e', z, map_zero, map_zero]
    rfl)
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := MatrixLinearNs352.matrix_linear_prop_of_matrix_lem H.A1 H.WittSubspaceNs1172 H.MatrixLinearNs1630 H.MatrixLinearNs1214 K.P core_arithmetic_ne_zero_lem_632 fb (matrixLinearDef_1292 _ _ combinatorics_graph_le_lem_1364 g1) (matrixLinearDef_1292 _ _ core_arithmetic_mem_lem_248 g2) ha h0 h1
    (K.inj (funext fun x => (polynomial_rings_le_lem_1078 _ _ _ core_arithmetic_mem_lem_248 a x).trans (ty x).2)) fun u l p => reg n V G Z K u a l p h1 loc
  exact ⟨s, s1, s2, fun x => ⟨(coreArithmeticDef_2204 _).1 ((polynomial_rings_le_lem_1078 _ _ _ combinatorics_graph_le_lem_1364 s x).symm.trans (congrFun (congrArg K.ι witt_subspace_eq_lem_2272) x)),
    (polynomial_rings_le_lem_1078 _ _ _ core_arithmetic_mem_lem_248 s x).symm.trans (congrFun (congrArg K.ι witt_subspace_eq_lem_3180) x)⟩⟩
end ProjectiveVarieties.CoreArithmeticNs3214
