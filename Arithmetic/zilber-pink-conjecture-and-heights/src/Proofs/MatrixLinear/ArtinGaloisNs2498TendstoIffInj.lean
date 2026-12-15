import Proofs.MatrixLinear.MatrixLinearNs826MatrixDetPrime
import Proofs.MatrixLinear.MatrixLinearNs1062PolyExists24

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.ArtinGaloisNs2498
open Matrix Filter Topology PureShimura.L MatrixLinearNs1062
open NormedSpace (exp)

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
  [DecidableEq κ] {f : E → Matrix κ κ ℝ} {u : E → κ → ℝ} {x : E}
theorem tendsto_iff_of_inj_lem [CompleteSpace E] [FiniteDimensional ℝ F] {f : E × F → F} (matrix_linear_eq_lem_6810 : AnalyticAt ℝ f (x, 0)) (l : F →ₗ[ℝ] F)
    (i : Function.Injective l) (e : ∀ᶠ v in 𝓝 0, f (x, v) = l v) :
    ∃ ψ : E → F, Tendsto ψ (𝓝 x) (𝓝 0) ∧ ∀ᶠ p in 𝓝 (x, 0), f p = 0 ↔ ψ p.1 = p.2 := by
  have := FiniteDimensional.complete ℝ F
  have d := matrix_linear_eq_lem_6810.hasStrictFDerivAt
  have core_arithmetic_iff_lem_206 : (fderiv ℝ f (x, 0) ∘L .inr ℝ E F).IsInvertible := ⟨(LinearEquiv.ofInjectiveEndo l i).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => (DFunLike.congr_fun ((d.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right x 0)).unique
      (l.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq e)) v).symm⟩
  exact ⟨_, d.tendsto_implicitFunctionOfProdDomain core_arithmetic_iff_lem_206, (d.eventually_apply_eq_iff_implicitFunctionOfProdDomain core_arithmetic_iff_lem_206).mono
    fun p k => by rwa [e.self_of_nhds, map_zero] at k⟩
def MatrixLinearNs298 (f : E → Matrix κ κ ℝ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem MatrixLinearNs298.det (h : MatrixLinearNs298 f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem MatrixLinearNs298.core_arithmetic_eq_lem_90 (h : MatrixLinearNs298 f x) (d : (f x).det ≠ 0) : MatrixLinearNs298 (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℝ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (MatrixLinearNs298.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℝ) b)).congr (.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
omit [DecidableEq κ] in
theorem MatrixLinearNs298.matrix_linear_eq_lem_120 (h : MatrixLinearNs298 f x) (k : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun y => f y *ᵥ u y) x :=
  analyticAt_pi_iff.2 fun i => Finset.analyticAt_fun_sum _ fun j _ => (h i j).mul (analyticAt_pi_iff.1 k j)
omit [DecidableEq κ] [Fintype κ] in
theorem MatrixLinearNs298.matrix_linear_prop_of_mvpoly_poly_lem_16 [FiniteDimensional ℝ E] (A : Matrix κ κ ℝ) (l : E →ₗ[ℝ] Matrix κ κ ℝ) : MatrixLinearNs298 (fun y => A + l y) x := fun i j =>
  analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ l)).analyticAt x)
end

variable {D : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ}
theorem sum_ne_zero_of_abs_lem (h : c ∈ D.X) : ∀ᶠ y in 𝓝 c, y ∈ matrix_linear_nonempty_lem_12 D.L → y ∈ D.X := by
  have h0 := matrix_linear_mem_lem_2604 h
  have cp : Continuous (deriv_mem_lem_36 D.L c) := by unfold deriv_mem_lem_36 matrixDef_210; fun_prop
  have ce := (N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762.2 D).1
  have K : IsCompact {Y | Y ⬝ᵥ matrixMatrixDef_250 D.L c *ᵥ Y ≤ 1} := matrix_linear_exists_lem_198 (matrix_linear_eq_lem_5762 h0) 1 (isClosed_le (by fun_prop) continuous_const) fun _ => id
  have matrix_linear_le_lem_2040 : IsOpen {p : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ | deriv_mem_lem_36 D.L c p.1 < D.n + p.2 ⬝ᵥ matrixMatrixDef_250 D.L c *ᵥ p.2} :=
    isOpen_lt (cp.comp continuous_fst) (by fun_prop)
  have c2 : Continuous fun p : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ => exp (ad D.L ℝ (-p.2)) *ᵥ p.1 :=
    (ce.comp' continuous_snd.neg).matrix_mulVec continuous_fst
  have polynomial_rings_le_lem_1078 := IsOpen.preimage c2 (isOpen_ne_fun (f := fun z => (4 + (ad D.L ℝ c - ad D.L ℝ z) ^ 2).det) (by fun_prop)
    (continuous_const (y := 0)))
  have o := matrix_linear_le_lem_2040.union polynomial_rings_le_lem_1078
  generalize hO : (_ ∪ _ : Set (IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ)) = O at o
  filter_upwards [(cp.tendsto c).eventually_le_const ((card_eq_lem_616 h0).trans_lt (lt_add_one _)),
    K.eventually_forall_of_forall_eventually (x₀ := c) (P := fun y Y => (y, Y) ∈ O) fun Y _ => o.mem_nhds (hO.le <| by
      by_cases z : Y = 0
      · exact .inr (by simpa [z, sum_eq_zero_lem_176] using (PosDef.ofNat 4).det_pos.ne')
      · exact .inl ((card_eq_lem_616 h0).trans_lt (lt_add_of_pos_right _ ((matrix_linear_eq_lem_5762 h0).dotProduct_mulVec_pos z))))] with y a b m
  obtain ⟨Y, p, z, k, t, rfl⟩ := matrix_linear_le_lem_378 h0 m
  have := low h0 p
  rw [deriv_mem_lem_36, suppSumProdDef, p.cont_measurable_norm_eq_lem h0 rfl, ← p.cont_measurable_norm_eq_lem h0 t] at this
  have d := (hO.ge (b Y (le_of_add_le_add_left (this.trans a)))).resolve_left this.not_gt
  rw [Set.mem_preimage, mulVec_mulVec, matrix_linear_eq_lem_11984, mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 _), one_mulVec] at d
  rw [statement_type_bridge h0 k t d]
  exact cont_mem_lem_18 Y h

theorem IsAbsExistsPred256 {n : ℕ} {A : CoreArithmeticNs1920 n ℝ} {v : IsPolynomialRingsEqPred490 n ℝ} {t : ℝ} (p : A *ᵥ A *ᵥ v = -v) (e : exp (t • A) *ᵥ v = v)
    (e' : exp (t • A) *ᵥ A *ᵥ v = A *ᵥ v) (z : Complex.exp (t * Complex.I) ≠ 1) : v = 0 := by
  have k : Real.cos t • v - Real.sin t • A *ᵥ v = v := dotProduct_eq _ _ fun u => by
    have d := fun t => (((Real.hasDerivAt_cos t).fun_mul (CombinatoricsGraphNs1064.G.has_deriv_eq_of_matrix_lem_6 A u v t)).fun_sub ((Real.hasDerivAt_sin t).fun_mul
      (CombinatoricsGraphNs1064.G.has_deriv_eq_of_matrix_lem_6 A u (A *ᵥ v) t))).congr_deriv (g' := 0) (by rw [p, mulVec_neg, dotProduct_neg]; ring)
    simpa [e, e', dotProduct_comm _ u, -mulVec_mulVec] using
      is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  have k' := congrArg (A *ᵥ ·) k
  simp only [mulVec_sub, mulVec_smul, p] at k'
  have s := Real.sin_sq_add_cos_sq t
  refine (smul_eq_zero.1 (show ((Real.cos t - 1) ^ 2 + Real.sin t ^ 2) • v = 0 by
    linear_combination (norm := module) (Real.cos t - 1) • k + Real.sin t • k')).resolve_left fun q => z ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, show Real.cos t = 1 by nlinarith,
    show Real.sin t = 0 by nlinarith]
  simp

variable (c) in
def CoreArithmeticNs3660 (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℝ := (1 + ad D.L ℝ c ^ 2 - ad D.L ℝ c) + ad D.L ℝ y * ad D.L ℝ c ^ 2
variable (c) in
def artinGaloisDef_44 (y : IsPolynomialRingsEqPred490 D.n ℝ) : IsPolynomialRingsEqPred490 D.n ℝ := (CoreArithmeticNs3660 c y)⁻¹ *ᵥ (y - c)
theorem core_arithmetic_eq_lem_18940 {b y : IsPolynomialRingsEqPred490 D.n ℝ} (p : MatrixLinearNs2128 D.L c b) (e : (1 - ad D.L ℝ b) *ᵥ y = (1 + ad D.L ℝ b) *ᵥ c) (d : (CoreArithmeticNs3660 c y).det ≠ 0) :
    artinGaloisDef_44 c y = b := by
  rw [artinGaloisDef_44, show y - c = CoreArithmeticNs3660 c y *ᵥ b from ?_, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
  simp only [CoreArithmeticNs3660, add_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, matrix_linear_iff_lem_1210.1 p, mulVec_neg, matrix_eq_lem_1910 b] at e ⊢
  linear_combination (norm := module) e

theorem polynomial_rings_exists_lem : ArtinGaloisStruct484 := fun D c h t z => by
  have h0 := matrix_linear_mem_lem_2604 h
  have am : MatrixLinearNs298 (CoreArithmeticNs3660 c) c := MatrixLinearNs298.matrix_linear_prop_of_mvpoly_poly_lem_16 _ (LinearMap.mulRight ℝ _ ∘ₗ matrixDef_478 D.L ℝ)
  have d0 : (CoreArithmeticNs3660 c c).det ≠ 0 := by
    rw [show CoreArithmeticNs3660 c c = (1 - ad D.L ℝ c) * (1 - ad D.L ℝ c) by
      rw [CoreArithmeticNs3660]; linear_combination (norm := noncomm_ring) h0.1, det_mul]
    exact mul_self_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2)).symm.trans_ne (by
      rw [show (1 - ad D.L ℝ c) * (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2) = 1 + 1 by
        linear_combination (norm := noncomm_ring) -h0.1]
      exact (PosDef.one.add PosDef.one).det_pos.ne')))
  have d1 := am.det.continuousAt.eventually_ne d0
  have matrixLinearDef_184 : AnalyticAt ℝ (artinGaloisDef_44 c) c := (am.core_arithmetic_eq_lem_90 d0).matrix_linear_eq_lem_120 (analyticAt_id.sub analyticAt_const)
  have ap : AnalyticAt ℝ (absDef_232 D.L c) 0 := (((MatrixLinearNs298.matrix_linear_prop_of_mvpoly_poly_lem_16 1 (-matrixDef_478 D.L ℝ)).core_arithmetic_eq_lem_90 (by simp)).matrix_linear_eq_lem_120 ((MatrixLinearNs298.matrix_linear_prop_of_mvpoly_poly_lem_16 1 (matrixDef_478 D.L ℝ)).matrix_linear_eq_lem_120
    (analyticAt_const (v := c)))).congr (.of_forall fun b => by simp only [absDef_232, mulVec_mulVec, sub_eq_add_neg]; rfl)
  have hm := core_arithmetic_mem_lem_320 (L := D.L) (t • c)
  have g1 : exp (ad D.L ℝ (t • c)) *ᵥ c = c := ((N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762.1 _ _).1 0 c (by
    rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, matrix_linear_eq_zero_lem_986, smul_zero, zero_smul])).trans (by simp)
  have g2 := hm.matrix_linear_le_of_matrix_lem_2 c
  have IsMvpolyPolyCoeffNeZeroPred := fun v p e e' => IsAbsExistsPred256 (A := ad D.L ℝ c) (v := v) p e e' z
  rw [g1] at g2
  rw [← matrix_linear_eq_zero_lem_1314] at IsMvpolyPolyCoeffNeZeroPred
  generalize exp (ad D.L ℝ (t • c)) = g₀ at hm g1 g2 IsMvpolyPolyCoeffNeZeroPred
  obtain ⟨π, p1, p2⟩ : ∃ π : IsPolynomialRingsEqPred490 D.n ℝ →L[ℝ] IsPolynomialRingsEqPred490 D.n ℝ, (∀ v, MatrixLinearNs2128 D.L c (π v)) ∧ ∀ v, MatrixLinearNs2128 D.L c v → π v = v :=
    ⟨LinearMap.toContinuousLinearMap ((ad D.L ℝ c).mulVecLin ∘ₗ (-(ad D.L ℝ c).mulVecLin)), fun v => matrix_linear_eq_lem_5566 h0 _,
      fun v p => (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (matrix_linear_iff_lem_1210.1 p))⟩
  have core_arithmetic_ne_zero_lem_70 : ∀ v, MatrixLinearNs2128 D.L c (g₀ *ᵥ π v) := fun v => matrix_linear_iff_lem_1210.2 (by rw [← g2, ← g2, matrix_linear_iff_lem_1210.1 (p1 v), mulVec_neg])
  have a1 : AnalyticAt ℝ (fun v => absDef_232 D.L c (π v)) 0 := ap.comp_of_eq (π.analyticAt 0) (map_zero π)
  have e1 : absDef_232 D.L c (π 0) = c := by rw [map_zero]; exact (matrix_linear_mem_lem_954 h0).2.symm
  have a2 : AnalyticAt ℝ (fun p : (Fin D.n → Fin D.n → ℝ) × IsPolynomialRingsEqPred490 D.n ℝ => of p.1 *ᵥ absDef_232 D.L c (π p.2)) (g₀, 0) :=
    MatrixLinearNs298.matrix_linear_eq_lem_120 (fun i j => show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × IsPolynomialRingsEqPred490 D.n ℝ => y.1 i j) _ from
      analyticAt_pi_iff.1 (show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × IsPolynomialRingsEqPred490 D.n ℝ => y.1 i) _ from
        analyticAt_pi_iff.1 analyticAt_fst i) j) (a1.comp_of_eq analyticAt_snd rfl)
  have e2 : g₀ *ᵥ absDef_232 D.L c (π 0) = c := by rw [e1, g1]
  have d2 := (a2.continuousAt.tendsto.mono_right (congrArg 𝓝 e2).le).eventually (d1.and (sum_ne_zero_of_abs_lem h))
  have mvpoly_poly_eq_lem_1986 : ∀ᶠ v in 𝓝 0, π v ∈ L.matrixLinearDef_486 D.L c := ((π.continuous.tendsto' 0 0 (map_zero π)).eventually
    (abs_mem_lem_354 h0 (matrix_linear_mem_lem_954 h0).1)).mono fun v k => k (p1 v)
  obtain ⟨ψ, s1, s2⟩ := tendsto_iff_of_inj_lem (E := Fin D.n → Fin D.n → ℝ) (f := fun p : (Fin D.n → Fin D.n → ℝ) × IsPolynomialRingsEqPred490 D.n ℝ => artinGaloisDef_44 c (of p.1 *ᵥ absDef_232 D.L c (π p.2)) - p.2) (x := g₀)
    ((matrixLinearDef_184.comp_of_eq a2 e2).sub analyticAt_snd) (g₀.mulVecLin ∘ₗ π.toLinearMap - LinearMap.id)
    ((injective_iff_map_eq_zero _).2 fun v k => by
      have k : g₀ *ᵥ π v = v := sub_eq_zero.1 k
      have p := k ▸ core_arithmetic_ne_zero_lem_70 v
      rw [p2 v p] at k
      exact IsMvpolyPolyCoeffNeZeroPred v (matrix_linear_iff_lem_1210.1 p) k (by rw [g2, k]))
    ((mvpoly_poly_eq_lem_1986.and ((Continuous.prodMk_right g₀).continuousAt.eventually d2)).mono fun v k => congrArg (· - v) (core_arithmetic_eq_lem_18940 (core_arithmetic_ne_zero_lem_70 v) (by
      have := congrArg (g₀ *ᵥ ·) ((cont_iff_lem (z := c) k.1).1 rfl)
      simp only [add_mulVec, sub_mulVec, one_mulVec, mulVec_add, mulVec_sub, hm.matrix_linear_le_of_matrix_lem_2, g1] at this ⊢
      exact this) k.2.1))
  obtain ⟨A, u1, B, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := eventually_prod_iff.1 ((nhds_prod_eq (x := g₀) (y := (0 : IsPolynomialRingsEqPred490 D.n ℝ))).ge (s2.and d2))
  have mvpoly_poly_eq_lem_126 : ∀ y ∈ D.X, (CoreArithmeticNs3660 c y).det ≠ 0 → absDef_232 D.L c (π (artinGaloisDef_44 c y)) = y := fun y m d => by
    obtain ⟨b, q, rfl⟩ := (closed_eq_lem_2 h0).1.le ((matrix_linear_iff_lem_1008 h).ge m)
    rw [core_arithmetic_eq_lem_18940 q.1 ((cont_iff_lem q).1 rfl) d, p2 b q.1]
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (d1.and ((matrixLinearDef_184.continuousAt.tendsto.mono_right (congrArg 𝓝
    (show artinGaloisDef_44 c c = 0 by rw [artinGaloisDef_44, sub_self, mulVec_zero])).le).eventually core_arithmetic_eq_lem_20322))), fun O o => ?_⟩
  have mvpolyPolyProdDef_8 : ∀ v, π v ∈ L.matrixLinearDef_486 D.L c → absDef_232 D.L c (π v) ∈ D.X := fun v k => (matrix_linear_iff_lem_1008 h).le ((closed_eq_lem_2 h0).1.ge ⟨_, k, rfl⟩)
  filter_upwards [u1, s1.eventually (core_arithmetic_eq_lem_20322.and (mvpoly_poly_eq_lem_1986.and ((tendsto_nhdsWithin_iff.2
    ⟨a1.continuousAt.tendsto.mono_right (congrArg 𝓝 e1).le, mvpoly_poly_eq_lem_1986.mono mvpolyPolyProdDef_8⟩).eventually o)))] with g linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 a
  obtain ⟨v1, v2, v3⟩ := wittMvpolyPolyDef_84 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500.1
  refine ⟨_, linear_recurrence_eq_lem_500.2.2, (mvpoly_poly_eq_lem_126 _ (v3 (MatrixLinearNs2814.matrix_linear_nonempty_lem_12 a.2 (mul_nonsing_inv g a.1) (matrix_linear_mem_lem_2604 (mvpolyPolyProdDef_8 _ linear_recurrence_eq_lem_500.2.1)))) v2).symm.trans
    (congrArg (fun v => absDef_232 D.L c (π v)) (sub_eq_zero.1 (v1.2 rfl))), fun q m e => (mvpoly_poly_eq_lem_126 q m.1 m.2.1).symm.trans
    (congrArg (fun v => absDef_232 D.L c (π v)) ((wittMvpolyPolyDef_84 linear_recurrence_eq_lem_486 m.2.2).1.1 (sub_eq_zero.2 ?_)).symm)⟩
  exact congrArg (artinGaloisDef_44 c) ((congrArg (g *ᵥ ·) (mvpoly_poly_eq_lem_126 q m.1 m.2.1)).trans e)

end PureShimura.MatrixLinearNs826.ArtinGaloisNs2498
