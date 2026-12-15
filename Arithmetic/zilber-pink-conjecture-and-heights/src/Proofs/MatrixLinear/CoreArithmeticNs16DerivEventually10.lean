import Proofs.MatrixLinear.CoreArithmeticNs16PolynomialRingsNs782

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs16
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs826 PureShimura.MatrixLinearNs826.CoreArithmeticNs1408 Matrix Complex Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 CoreArithmeticNs1730)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)

section
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} (H : PolynomialRingsNs2228) {k w r M : ℕ} {θ θ' θ₂ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : IsPolynomialRingsEqPred490 D.n ℝ → IsPolynomialRingsEqPred490 D.n ℝ} {J J₂ f f' : IsMatrixDetPrimeExistsPred2 D}
  {x y : IsPolynomialRingsEqPred490 D.n ℝ} {z z' : ℂ × IsPolynomialRingsEqPred490 D.n ℂ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ} {d d₂ : CoreArithmeticNs3204 D} {g e : CoreArithmeticNs1920 D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : matrixLinearDef_768 D.n}
section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {V : ι → E → E} {Ψ : E → E} {q : E} {a b : ι} {F : E → ℂ}
theorem deriv_eventually_lem_10 (matrix_linear_eq_lem_6810 : AnalyticAt ℂ Ψ q) (h : AnalyticAt ℂ F (Ψ q)) :
    ∀ᶠ p in 𝓝 q, val_iff_lem_160 V a (F ∘ Ψ) p = fderiv ℂ F (Ψ p) (fderiv ℂ Ψ p (V a p)) :=
  (matrix_linear_eq_lem_6810.eventually_analyticAt.and (matrix_linear_eq_lem_6810.continuousAt.eventually h.eventually_analyticAt)).mono fun p m =>
    congrArg (· (V a p)) (fderiv_comp p m.2.differentiableAt m.1.differentiableAt)
theorem matrix_linear_eq_of_deriv_lem_2 (matrix_linear_eq_lem_6810 : AnalyticAt ℂ Ψ q) (r : ∀ᶠ p in 𝓝 q, fderiv ℂ Ψ p (V a p) = V b (Ψ p)) (h : AnalyticAt ℂ F (Ψ q)) :
    val_iff_lem_160 V a (F ∘ Ψ) =ᶠ[𝓝 q] val_iff_lem_160 V b F ∘ Ψ := ((deriv_eventually_lem_10 matrix_linear_eq_lem_6810 h).and r).mono fun _ m => m.1.trans (congrArg _ m.2)
end
include H
theorem matrix_linear_eq_zero_lem_594 (d : CoreArithmeticNs3204 D) (hy : y ∈ D.X) {s : ℂ} (h : (K.V z (s, K.cd y)).2 = 0) : D.pm y *ᵥ z.2 = 0 := by
  obtain ⟨t, t', -⟩ := ((H.ch D).1 _ mvpoly_poly_coeff_le_lem_62).2 y hy
  obtain ⟨a, a1, a2, rfl, polynomial_rings_le_lem_1128, -⟩ := (H.det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.2.2.2 _ ((H.artinGaloisDef_260 D).1 _ (witt_subspace_exists_lem_2 H.artinGaloisDef_260 t)) _ mvpoly_poly_coeff_le_lem_62 _ t'
  have := ((H.det_deriv_eq_lem_6 D K a).2.2.1 _).1.1 (a2 ▸ (core_arithmetic_eq_lem_22218 K _).symm.trans ((congrArg _ h).trans (mulVec_zero _)))
  rwa [CoreArithmeticNs3204.τ, a1, polynomial_rings_le_lem_1128, (K.bij.2 _ hy).2.2, show ∀ v : IsPolynomialRingsEqPred490 D.n ℂ, RingEquiv.refl ℂ ∘ v = v from fun _ => rfl, mulVec_mulVec _ (D.e2 _),
    mul_eq_one_comm.1 (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_zero_lem_140 D.mem (t ▸ ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_19226 D.mem _)), one_mulVec] at this
theorem core_arithmetic_eq_lem_13380 (d : CoreArithmeticNs3204 D) (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : ∀ᶠ x in 𝓝[D.X] y, K.V z (s, K.cd x) = 0) :
    z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := by
  have a := MatrixLinearNs1796.polyIdealPrimeDef matrix_linear_eq_lem_2184 hy (neg_ne_zero.2 I_ne_zero) (MatrixLinearNs1796.matrix_linear_mem_lem_1326 (y := y)) (fun w m => by exact Eventually.self_of_nhdsWithin (x := y) m hy) z.2
    ((h.and self_mem_nhdsWithin).mono fun x m => by
      have := matrix_linear_eq_zero_lem_594 H d m.2 (congrArg Prod.snd m.1)
      rw [ComplexAnalyticNs6.WittSubspaceNs1056.matrix_eq_lem_818, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
      rw [neg_smul, neg_add_eq_zero]; exact this)
  have b := (MatrixLinearNs1510 H (s, K.cd y)).map_add (z.1, K.B *ᵥ 0) (0, z.2)
  rw [show (z.1, K.B *ᵥ 0) + (0, z.2) = z by simp] at b
  have := ((h.self_of_nhdsWithin hy).symm.trans b).trans (congrArg₂ (· + ·) (diff_deriv_eq_zero_lem_2 K _ _ _) (matrix_linear_eq_zero_lem_172 matrix_linear_eq_lem_2184 a _))
  exact ⟨by simpa [n, Prod.ext_iff] using this, a⟩
theorem matrix_linear_eq_lem_8182 (d : CoreArithmeticNs3204 D) (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (B : ComplexAnalyticNs18 3 k θ) (l : PolynomialRingsNs2010 K k θ θ' ψ J x) (i : PolynomialRingsNs468 K k θ' x 1) (h : ∀ ξ, ∃ z, PolynomialRingsNs782 K k θ θ' ψ J x z ξ) :
    ∃ c : CoreArithmeticNs3204 D, c.σ = .refl ℂ ∧ c.y = x ∧ c.y' = ψ x ∧ ∀ w f, IsMatrixLinearEventuallyPred26 D f (ψ x) → K.J c w (matrix_det_eq_lem w ψ J f) f := by
  have matrix_linear_eq_lem_6810 := l.matrix_linear_eq_lem_6810 1
  have ho := matrix_linear_exists_lem_6 H B l.convex_measure_mem_lem_12
  have ha := fun i => l.val 1 ▸ polynomial_rings_eq_lem_1150 K (k := k) l.convex_measure_mem_lem_12 (ho i) (1 * J x)
  have mvpolyPolyAbsDef_78 := l.inj ho i
  let R : Submodule ℂ ((ℂ × IsPolynomialRingsEqPred490 D.n ℂ) × ℂ × IsPolynomialRingsEqPred490 D.n ℂ) := .ofLinearComb
    {a | ∀ᶠ p in 𝓝 (1, K.cd x), fderiv ℂ (PolynomialRingsNs8 K ψ J) p (MatrixLinearNs1510 H p a.1) = MatrixLinearNs1510 H (PolynomialRingsNs8 K ψ J p) a.2} ⟨0, by simp⟩
    fun _ u _ v a b => (Eventually.and u v).mono fun p m => by simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul, m]
  have abelianHeightsDef_526 : ∀ z z', (∀ i, val_iff_lem_160 K.V z (K.hat k (θ · i) ∘ PolynomialRingsNs8 K ψ J) =ᶠ[𝓝 (1, K.cd x)] val_iff_lem_160 K.V z' (K.hat k (θ · i)) ∘ PolynomialRingsNs8 K ψ J) → (z, z') ∈ R :=
    fun z z' u => by
      filter_upwards [eventually_all.2 u, eventually_all.2 fun i => deriv_eventually_lem_10 (V := K.V) (a := z) matrix_linear_eq_lem_6810 (ha i), (artin_galois_prop_lem_2418 l.m 1).eventually (l.sum_ne_zero_of_abs_lem H),
        (continuous_fst.tendsto (1, K.cd x)).eventually_ne one_ne_zero] with p a b c n
      exact sub_eq_zero.1 ((core_arithmetic_ne_zero_lem_536 H three_pos dvd_rfl B c.convex_measure_mem_lem_12).matrix_linear_eq_of_mvpoly_poly_lem_4 H c.convex_measure_mem_lem_12 (matrix_linear_exists_lem_6 H B c.convex_measure_mem_lem_12) one_ne_zero (mul_ne_zero n c.n) _ fun i =>
        (map_sub _ _ _).trans (sub_eq_zero.2 ((b i).symm.trans (a i))))
  have r1 : ∀ z z', (∀ i, idealDerivDef_2 K k (θ' · i) z =ᶠ[𝓝[D.X] x] matrix_det_eq_lem k ψ J (idealDerivDef_2 K k (θ · i) z')) → (z, z') ∈ R := fun z z' u => abelianHeightsDef_526 _ _ fun i =>
    ((ComplexAnalyticNs114.deriv_eq_lem_52 (l.hat 1).symm).trans (polynomial_rings_mem_lem_184 H l.m (l.artin_galois_prop_lem_1672 (ho i)) 1)).trans ((matrix_linear_eq_lem_8764 K l.m ((tendsto_mem_lem_14 (l.mvpolyPolyDef_720 i).symm).trans (u i)) 1).trans
      ((l.hat 1).trans ((l.val 1 ▸ (polynomial_rings_mem_lem_184 H l.convex_measure_mem_lem_12 (ho i) _).symm :).comp_tendsto matrix_linear_eq_lem_6810.continuousAt)))
  have norm_sum_le_lem_4 : ∀ a : ℂ, ((a, 0), (a, 0)) ∈ R := fun a => matrix_linear_eq_lem_6810.eventually_analyticAt.mono fun p m => by
    have v := fun p => (congrArg (K.V · p) (congrArg (a, ·) (mulVec_zero K.B))).symm.trans (diff_deriv_eq_zero_lem_2 K a 0 p)
    refine (congrArg _ (v p)).trans (.trans ?_ (v _).symm)
    refine (m.differentiableAt.hasFDerivAt.hasLineDerivAt _).unique ?_
    simp only [HasLineDerivAt, PolynomialRingsNs8, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_zero, add_zero, smul_eq_mul]
    exact (mul_right_comm p.1 a _ ▸ ((hasDerivAt_mul_const _).const_add _).mul_const _).prodMk (hasDerivAt_const _ _)
  have matrix_linear_le_of_matrix_lem_2 : ∀ a ∈ R, ∀ b ∈ R, ((0, ad D.L ℂ a.1.2 *ᵥ b.1.2), (0, ad D.L ℂ a.2.2 *ᵥ b.2.2)) ∈ R := fun a u b v => abelianHeightsDef_526 _ _ fun i => by
    have t := fun a (u : a ∈ R) b (v : b ∈ R) => (ComplexAnalyticNs114.deriv_eq_lem_52 (V := K.V) (x := a.1) (matrix_linear_eq_of_deriv_lem_2 (V := K.V) (a := b.1) (b := b.2) matrix_linear_eq_lem_6810 v (ha i))).trans
      (matrix_linear_eq_of_deriv_lem_2 (b := a.2) matrix_linear_eq_lem_6810 u (ComplexAnalyticNs114.cont_deriv_eq_lem_8 (core_arithmetic_eq_lem_13344 K) (ha i)))
    filter_upwards [t a u b v, t b v a u, ((ha i).comp matrix_linear_eq_lem_6810).eventually_analyticAt, matrix_linear_eq_lem_6810.continuousAt.eventually (ha i).eventually_analyticAt]
      with p p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512
    exact neg_injective ((((H.val_le_lem_110 D K).2.2.1 _ _ _ _ core_arithmetic_ne_zero_lem_70).symm.trans (congrArg₂ (· - ·) p1 p2)).trans ((H.val_le_lem_110 D K).2.2.1 _ _ _ _ matrix_linear_le_lem_512))
  have z0 : ∀ a b, e.map ofReal *ᵥ a = 0 → e.map ofReal *ᵥ b = 0 → ((0, a), (0, b)) ∈ R := fun a b u v => .of_forall fun p =>
    (congrArg _ (matrix_linear_eq_zero_lem_172 matrix_linear_eq_lem_2184 u p)).trans ((map_zero _).trans (matrix_linear_eq_zero_lem_172 matrix_linear_eq_lem_2184 v _).symm)
  have linear_recurrence_eq_lem_486 : ∀ z, (z, 0) ∈ R → z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := fun z u => core_arithmetic_eq_lem_13380 H d matrix_linear_eq_lem_2184 l.m one_ne_zero
    ((tendsto_const_nhds.prodMk_nhds (K.matrix_linear_eq_lem_6810.2 _ l.m)).eventually ((Eventually.and u (matrix_linear_eq_lem_6810.fderiv.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds mvpolyPolyAbsDef_78))).mono fun p m => m.2 (m.1.trans ((map_zero _).trans (map_zero _).symm))))
  have linear_recurrence_eq_lem_500 : ∀ z, (0, z) ∈ R → e.map ofReal *ᵥ z.2 = 0 := fun z u => (core_arithmetic_eq_lem_13380 H d matrix_linear_eq_lem_2184 l.convex_measure_mem_lem_12 l.n (l.val_lt_lem_294 mvpolyPolyAbsDef_78 (P := fun p => K.V z p = 0)
    (Eventually.mono u fun p m => m.symm.trans ((congrArg _ (map_zero _)).trans (map_zero _))))).2
  obtain ⟨T, hT⟩ := (LinearMap.snd ℂ _ _ ∘ₗ R.subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun a =>
    (h a.2).elim fun z p => ⟨⟨_, add_mem (r1 _ _ p) (norm_sum_le_lem_4 a.1)⟩, by simp⟩)
  let S := LinearMap.fst ℂ _ _ ∘ₗ R.subtype ∘ₗ T ∘ₗ LinearMap.inr ℂ _ _
  obtain ⟨u, hu⟩ : ∃ u : CoreArithmeticNs1920 D.n ℂ, ∀ v, u *ᵥ v = e.map ofReal *ᵥ (S v).2 + (v - e.map ofReal *ᵥ v) := ⟨LinearMap.toMatrix'
    ((e.map ofReal).mulVecLin ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ S + (.id - (e.map ofReal).mulVecLin)), LinearMap.toMatrix'_mulVec _⟩
  have s1 : ∀ v, (((S v).1, u *ᵥ v), (0, v)) ∈ R := fun v => by
    convert add_mem (sub_mem (T (0, v)).2 (z0 _ 0 (complexAnalyticDef_42 matrix_linear_eq_lem_2184 (S v).2) (mulVec_zero _))) (z0 _ 0 (complexAnalyticDef_42 matrix_linear_eq_lem_2184 v) (mulVec_zero _)) using 1
    have := LinearMap.congr_fun hT (0, v)
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    ext : 2 <;> simp [hu, S, this]
  have c := MatrixLinearNs1796.IsSumEqPred54 matrix_linear_eq_lem_2184
  have s2 : ∀ v, u *ᵥ v - e.map ofReal *ᵥ u *ᵥ v = v - e.map ofReal *ᵥ v := fun v => by
    rw [hu, mulVec_add, complexAnalyticDef_42 matrix_linear_eq_lem_2184, add_zero, ← sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (complexAnalyticDef_42 matrix_linear_eq_lem_2184 _)), add_sub_cancel_left]
  have witt_subspace_eq_lem_2272 : ∀ a b, ad D.L ℂ a *ᵥ b - e.map ofReal *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - e.map ofReal *ᵥ a) *ᵥ (b - e.map ofReal *ᵥ b) := fun a b => by
    rw [L.matrix_linear_eq_lem_7996, c.ad, sub_mulVec, ← c, ← mulVec_mulVec, complexAnalyticDef_42 matrix_linear_eq_lem_2184, mulVec_zero, sub_zero, mulVec_sub, mulVec_mulVec, mulVec_mulVec, c]
  have witt_subspace_eq_lem_3180 := fun a b => linear_recurrence_eq_lem_486 _ (by simpa [-mulVec_mulVec] using sub_mem (s1 (ad D.L ℂ a *ᵥ b)) (matrix_linear_le_of_matrix_lem_2 _ (s1 a) _ (s1 b)))
  have hm : L.MatrixLinearNs2814 D.L u := fun a => mulVec_injective (funext fun b => by
    have := (witt_subspace_eq_lem_3180 a b).2
    rw [mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_left_inj, s2, this, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_2272, s2, s2])
  replace s1 : ∀ v, ((0, u *ᵥ v), (0, v)) ∈ R := fun v => abs_eq_lem_542 (LinearMap.fst ℂ _ _ ∘ₗ S) (fun a b => (witt_subspace_eq_lem_3180 a b).1) v ▸ s1 v
  have un : IsUnit u.det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero u.mulVecLin).2
    fun v (o : u *ᵥ v = 0) => by
      have := s2 v
      rwa [linear_recurrence_eq_lem_500 (0, v) (o ▸ s1 v :), o, mulVec_zero, sub_zero, sub_zero, eq_comm] at this))
  have core_arithmetic_le_lem_4728 := mul_nonsing_inv u un
  have core_arithmetic_le_lem_2850 := nonsing_inv_mul u un
  have hi := hm.core_arithmetic_eq_lem_90 core_arithmetic_le_lem_4728
  let c : CoreArithmeticNs3204 D := ⟨.refl ℂ, x, ψ x, u⁻¹, 1 * J x, l.m, l.convex_measure_mem_lem_12, ⟨isUnit_nonsing_inv_det u un, hi⟩, mul_ne_zero one_ne_zero l.n,
    (mul_assoc _ _ _).trans ((det_sum_exists_lem (L.det_ne_zero_lem_14 D.mem) (core_arithmetic_eq_lem_15802 x) (core_arithmetic_eq_lem_15802 _) (g' := u) (by
      rw [← congrArg (· * u) (hi.matrix_linear_mem_lem_2370 core_arithmetic_le_lem_2850), mul_assoc, core_arithmetic_le_lem_2850, mul_one])).2 (mulVec_injective (funext fun v => ?_)))⟩
  · refine ⟨c, rfl, rfl, rfl, fun w f o => ComplexAnalyticNs114.ComplexAnalyticNs134.congr ((ComplexAnalyticNs114.complex_analytic_eq_lem_96 _ _ K.V (core_arithmetic_eq_lem_13344 K) (.refl ℂ) c.τ _ _).2.2.2.2 _ matrix_linear_eq_lem_6810 (l.val 1) (fun a => ?_) _
      (polynomial_rings_eq_lem_1150 K l.convex_measure_mem_lem_12 o _)) (l.hat 1).symm .rfl⟩
    have := add_mem (norm_sum_le_lem_4 a.1) (s1 (u⁻¹ *ᵥ a.2))
    rw [mulVec_mulVec, core_arithmetic_le_lem_4728, one_mulVec, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, zero_add, zero_add] at this
    exact this
  have p : D.pm (ψ x) *ᵥ (D.pm (ψ x) *ᵥ v - v) = 0 := by rw [mulVec_sub, mulVec_mulVec, L.matrix_linear_eq_lem_9066 (CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 l.convex_measure_mem_lem_12), sub_self]
  have q := (((H.val_le_lem_110 D K).2.2.2.2 _ l.convex_measure_mem_lem_12).2 (1 * J x)).1 _ p
  rw [← l.val] at q
  have := matrix_linear_eq_zero_lem_594 H d l.m ((congrArg Prod.snd (mvpolyPolyAbsDef_78 (((s1 _).self_of_nhds.trans q).trans (norm_sum_le_lem_4 _).self_of_nhds.symm))).trans (by simp [MatrixLinearNs1510, matrix_linear_eq_of_zmod_lem_94]))
  rwa [mulVec_mulVec, mulVec_sub, mulVec_mulVec, sub_eq_zero] at this
end

end PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs16
