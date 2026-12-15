import Mathlib.Algebra.Module.StablyFree.Basic
import Proofs.SchemesCurves.AbelianHeightsNs338SumMem168
import Proofs.ConvexMeasure.ConvexMeasureNs1662DiffDiffOn
import Proofs.WittSubspace.ArtinGaloisNs2366WittSubspaceEqPart2
import Proofs.ArtinGalois.ArtinGaloisNs2366Congr

section
open ExplicitBounds.SchemesCurvesNs14 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ConvexMeasureNs1662
namespace ExplicitBounds.ArtinGaloisNs2366

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : artinGaloisDef_782 →+* ℂ}
    {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ →
    ℂ}
  {K F : artinGaloisDef_1604}
section
open Filter Topology

theorem analytic_ne_zero_lem (h : SchemesCurvesNs270 e Λ f) : AnalyticOnNhd ℂ f Set.univ :=
  analytic_prop_of_diff_on_diff_lem isOpen_univ h.diff.differentiableOn

theorem schemes_curves_ne_zero_lem_102 (h : SchemesCurvesNs270 e Λ f) {z : E} {c : ℂ} {y : ι →
    ℂ} (k : f z = c • y) : c ≠ 0 := by
  rintro rfl
  exact h.ne z (k.trans (zero_smul _ _))

theorem schemes_curves_eq_lem_3388 (h : SchemesCurvesNs270 e Λ f) : DiscreteTopology Λ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne 0)
  have d := (h.diff 0).hasFDerivAt
  have d' := (d.const_smul (f 0 i)).sub ((hasFDerivAt_pi'.1 d i).smul_const (f 0))
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (f 0 i • fderiv ℂ f 0 -
    ((ContinuousLinearMap.proj i).comp (fderiv ℂ f 0)).smulRight (f 0) : E →L[ℂ] ι → ℂ).toLinearMap
      (LinearMap.ker_eq_bot'.2 fun t ht => h.core_arithmetic_eq_lem_19028 0 t (fderiv ℂ f 0 t i / f 0 i) (by
        have : f 0 i • fderiv ℂ f 0 t = fderiv ℂ f 0 t i • f 0 := sub_eq_zero.1 ht
        rw [div_eq_inv_mul, mul_smul, ← this, inv_smul_smul₀ hi]))
  have := eventually_nhdsWithin_iff.1 (d'.eventually_ne (c := 0) ⟨K, hK⟩)
  obtain ⟨V, v1, v2, v3⟩ := eventually_nhds_iff.1 this
  refine discreteTopology_of_isOpen_singleton_zero (isOpen_induced_iff.2 ⟨V, v2, ?_⟩)
  refine Set.eq_singleton_iff_unique_mem.2 ⟨v3, fun x hx => Subtype.ext (by_contra fun c => ?_)⟩
  obtain ⟨a, ha⟩ := (h.inj x 0).2 (by simp)
  refine v1 x hx c ?_
  simp [ha, smul_smul, mul_comm]

end

open Filter Topology

theorem SchemesCurvesNs270.sum_exists_lem (h : SchemesCurvesNs270 e Λ f) :
    ∃ b : Module.Basis (Fin (2 * Module.finrank ℂ E)) ℝ E,
    Λ = AddSubgroup.closure (Set.range b) := by
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := schemes_curves_eq_lem_3388 h
  have : IsZLattice ℝ L := ⟨by
    by_contra c
    obtain ⟨φ, p0, p1⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 c)
      inferInstance
    obtain ⟨C, c1, c2⟩ := h.matrix_linear_exists_lem_198
    obtain ⟨R, hR⟩ := c1.exists_bound_of_continuousOn φ.continuous_of_finiteDimensional.continuousOn
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := DFunLike.ne_iff.1 p0
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := c2 (((R + 1) / φ v) • v)
    have : φ (((R + 1) / φ v) • v - w) = 0 :=
      p1.le (Submodule.mem_map_of_mem (Submodule.subset_span complexAnalyticDef_38))
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ core_arithmetic_eq_lem_15176, sub_eq_zero] at this
    have := (le_abs_self _).trans (hR w abelianHeightsDef_260)
    linarith⟩
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  refine ⟨b.reindex (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans
    (finrank_real_of_complex E))), ?_⟩
  rw [b.range_reindex, ← Submodule.span_int_eq_addSubgroupClosure,
    Module.Basis.ofZLatticeBasis_span]
  rfl

theorem SchemesCurvesNs270.abs_exists_lem_46 (h : SchemesCurvesNs270 e Λ f) :
    Dense {z : E | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ} := by
  obtain ⟨C, c1, c2⟩ := h.matrix_linear_exists_lem_198
  obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
  refine fun z => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (R / ε))
  have n0 : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := c2 (n • z)
  refine ⟨z - (n : ℝ)⁻¹ • w, ⟨n, by exact_mod_cast n0.ne', ?_⟩, ?_⟩
  · rwa [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n (_ • w), smul_inv_smul₀ n0.ne']
  · rw [dist_self_sub_right, norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ n0]
    exact (hR w abelianHeightsDef_260).trans_lt ((div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hn))

theorem SchemesCurvesNs270.schemes_curves_eq_lem_3394 (h : SchemesCurvesNs270 e Λ f)
    (h' : SchemesCurvesNs270 e Λ' f') {J : Type} [Fintype J]
    (T : (J → E) →L[ℂ] E') (hT : ∀ z, (∀ j, z j ∈ Λ) → T z ∈ Λ') :
    ArtinGaloisNs2554 e (fun (z : J → E) j => f (z j)) fun z => f' (T z) := by
  have a1 : ∀ j, AnalyticOnNhd ℂ (fun z : J → E => f (z j)) Set.univ := fun j =>
    analytic_prop_of_diff_on_diff_lem isOpen_univ
      (h.diff.comp (differentiable_apply j)).differentiableOn
  have R := witt_subspace_eq_of_analytic_lem (U := Set.univ) (ι := fun _ : J => ι) (g := fun j (z : J →
    E) => f (z j))
    (f := fun z => f' (T z)) ⟨isOpen_univ, isPreconnected_univ, a1, fun u _ j => h.ne _, by
      obtain ⟨C, c1, c2⟩ := h.matrix_linear_exists_lem_198
      choose w abelianHeightsDef_260 complexAnalyticDef_38 using c2
      exact ⟨_, isCompact_univ_pi fun _ => c1, Set.subset_univ _, fun u _ =>
        ⟨fun j => w (u j), fun j _ => abelianHeightsDef_260 _, fun j => (h.inj _ _).2 (complexAnalyticDef_38 _)⟩⟩, fun u _ t k => by
      funext j
      obtain ⟨c, hc⟩ := k j
      rw [show fderiv ℂ (fun z : J → E => f (z j)) u = _ from
        ((h.diff (u j)).hasFDerivAt.comp u (hasFDerivAt_apply j u)).fderiv] at hc
      exact h.core_arithmetic_eq_lem_19028 _ _ c hc⟩
    (fun u _ u' _ k N hN => by
      have : Tendsto (fun w => w + (u - u')) (𝓝 u') (𝓝 u) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      refine (this.eventually hN).mono fun w hw => ⟨_, hw, fun j => (h.inj _ _).2 ?_⟩
      simpa using (h.inj _ _).1 (k j))
    (analytic_prop_of_diff_on_diff_lem isOpen_univ (h'.diff.comp T.differentiable).differentiableOn)
    (fun u _ => h'.ne _) fun u _ u' _ k => (h'.inj _ _).2 (by
      rw [← map_sub]
      exact hT _ fun j => (h.inj _ _).1 (k j))
  intro a₀
  obtain ⟨p, d, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := R ⟨a₀, trivial⟩
  obtain ⟨B, l, π, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ :=
    MvpolyPolyCoeffStruct28 (σ := Σ _ : J, ι) e
  obtain ⟨k₀, h₀⟩ := Function.ne_iff.1 p2
  obtain ⟨b, hb⟩ := not_forall.1 (mt (core_arithmetic_le_lem_2090 (p k₀) _) h₀)
  have witt_subspace_eq_lem_336 : ∀ k, IsWeightedHomogeneous (fun s : Σ _ : J, ι => Finsupp.single s.1 1) (π b (p k)) d :=
    fun k m hm => p1 k fun c => hm (by rw [sqrtNormIntegralDef, c, map_zero])
  refine ⟨fun k => π b (p k), d, witt_subspace_eq_lem_336, Function.ne_iff.2 ⟨k₀, hb⟩, fun a => ?_⟩
  have key : ∀ k k', eval₂ e (fun s => f (a s.1) s.2) (π b (p k)) * f' (T a) k' =
      eval₂ e (fun s => f (a s.1) s.2) (π b (p k')) * f' (T a) k := fun k k' => by
    have c1 : ∀ s : Σ _ : J, ι, Continuous fun a : J → E => f (a s.1) s.2 := fun s =>
      (continuous_apply s.2).comp (h.diff.continuous.comp (continuous_apply s.1))
    have c2 : ∀ k, Continuous fun a : J → E => f' (T a) k := fun k =>
      (continuous_apply k).comp (h'.diff.continuous.comp T.continuous)
    refine congrFun (((cont_eq_of_mvpoly_poly_lem_20 e c1 _).mul (c2 k')).ext_on
      (dense_pi Set.univ fun _ _ => h.abs_exists_lem_46)
      ((cont_eq_of_mvpoly_poly_lem_20 e c1 _).mul (c2 k)) fun a ha => ?_) a
    choose n n0 hn using fun j => ha j trivial
    choose c x hx using fun j => h.alg _ _ (n0 j) (hn j)
    obtain ⟨c', y, hy⟩ := h'.alg (T a) (∏ j, n j) (Finset.prod_ne_zero_iff.2 fun j _ => n0 j) (by
      rw [← map_nsmul]
      refine hT _ fun j => ?_
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ j)
      rw [hm, mul_comm, Pi.smul_apply, mul_smul]
      exact Λ.nsmul_mem (hn j) m)
    obtain ⟨r, hr⟩ := core_arithmetic_ne_zero_lem_70 ⟨a, trivial⟩
    have c0 := fun j => schemes_curves_ne_zero_lem_102 h (hx j)
    obtain ⟨t, t0, ht⟩ :=
      mvpoly_poly_weighted_homog_ne_zero_lem_6 (ι := fun _ => ι) (RingHom.id ℂ) c0 d
    obtain ⟨t', -, ht'⟩ := mvpoly_poly_weighted_homog_ne_zero_lem_6 (ι := fun _ => ι) e c0 d
    have e1 : ∀ k, t * eval (fun s => e (x s.1 s.2)) (p k) = r * (c' * e (y k)) := fun k => by
      have := congrFun hr k
      simp only [hx, hy, Pi.smul_apply, smul_eq_mul] at this
      rw [← this, ht _ _ (p1 k)]
      rfl
    have e2 : e (y k') * eval (fun s => e (x s.1 s.2)) (p k) =
        e (y k) * eval (fun s => e (x s.1 s.2)) (p k') :=
      mul_left_cancel₀ t0 (by linear_combination e (y k') * e1 k - e (y k) * e1 k')
    have matrix_linear_eq_lem_9940 := congrArg (fun z => e (l b z)) e2
    simp only [l1, ← core_arithmetic_le_lem_1308, map_mul] at matrix_linear_eq_lem_9940
    simp only [Pi.mul_apply, hx, hy, Pi.smul_apply, smul_eq_mul]
    rw [ht' _ _ (witt_subspace_eq_lem_336 k), ht' _ _ (witt_subspace_eq_lem_336 k'), schemes_curves_eq_of_mvpoly_poly_lem_156 e fun s : Σ _ : J, ι =>
      x s.1 s.2,
      schemes_curves_eq_of_mvpoly_poly_lem_156 e fun s : Σ _ : J, ι => x s.1 s.2]
    linear_combination t' * c' * matrix_linear_eq_lem_9940
  obtain ⟨k', hk⟩ := Function.ne_iff.1 (h'.ne (T a))
  exact ⟨eval₂ e (fun s => f (a s.1) s.2) (π b (p k')) / f' (T a) k', funext fun k => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ hk]⟩

theorem SchemesCurvesNs270.schemes_curves_exists_lem_276 (h : SchemesCurvesNs270 e Λ f)
    (h' : SchemesCurvesNs270 e Λ' f') {J : Type} [Fintype J]
    (T : (J → E) →L[ℂ] E') (hT : ∀ z, (∀ j, z j ∈ Λ) → T z ∈ Λ') {z : J → E}
    (hz : ∀ j, ∃ (c : ℂ) (y : ι → artinGaloisDef_782), f (z j) = c • fun i => e (y i)) :
    ∃ (c : ℂ) (y : κ → artinGaloisDef_782), f' (T z) = c • fun i => e (y i) := by
  obtain ⟨p, d, p1, p2, c', core_arithmetic_ne_zero_lem_70⟩ :=
    (h.schemes_curves_eq_lem_3394 h' T hT z).imp fun _ k => k.imp fun _ k =>
    And.intro k.1 (And.intro k.2.1 (k.2.2 z))
  choose c x hx using hz
  obtain ⟨t, -, ht⟩ :=
    mvpoly_poly_weighted_homog_ne_zero_lem_6 (ι := fun _ => ι) e (fun j =>
    schemes_curves_ne_zero_lem_102 h (hx j)) d
  have c0 : c' ≠ 0 := by
    rintro rfl
    exact p2 (core_arithmetic_ne_zero_lem_70.trans (zero_smul _ _))
  refine ⟨c'⁻¹ * t, fun k => eval (fun s => x s.1 s.2) (p k), funext fun k => ?_⟩
  have := congrFun core_arithmetic_ne_zero_lem_70 k
  simp only [hx, Pi.smul_apply, smul_eq_mul] at this
  rw [ht _ _ (p1 k), schemes_curves_eq_of_mvpoly_poly_lem_156 e fun s : Σ _ : J, ι => x s.1 s.2] at this
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, this, inv_mul_cancel_left₀ c0]

theorem SchemesCurvesNs270.schemes_curves_exists_of_mvpoly_poly_lem_12 (h : SchemesCurvesNs270 e Λ f) {y : ι →
    ℂ} (hy : y ≠ 0) (k : ∀ (p : MvPolynomial ι artinGaloisDef_782) d,
    p.IsHomogeneous d → (∀ z, eval₂ e (f z) p = 0) → eval₂ e y p = 0) :
    ∃ (z : E) (c : ℂ), y = c • f z := by
  have C : SchemesCurvesNs274 Set.univ f :=
    ⟨isOpen_univ, isPreconnected_univ, analytic_ne_zero_lem h, fun u _ => h.ne u, by
    obtain ⟨C, c1, c2⟩ := h.matrix_linear_exists_lem_198
    exact ⟨C, c1, Set.subset_univ _, fun u _ => (c2 u).imp fun w k => ⟨k.1, (h.inj _ _).2 k.2⟩⟩,
    fun u _ => h.core_arithmetic_eq_lem_19028 u⟩
  obtain ⟨B, l, π, -, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := MvpolyPolyCoeffStruct28 (σ := ι) e
  refine (C.complex_analytic_eq_of_mvpoly_poly_lem_58 hy fun P hP => ?_).imp fun _ k => k.2
  rw [← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun d hd => core_arithmetic_le_lem_2090 _ _ fun b => ?_
  have q0 := homogeneousComponent_isHomogeneous d P
  have witt_subspace_eq_lem_336 : (π b (homogeneousComponent d P)).IsHomogeneous d :=
    fun m hm => q0 fun c => hm (by rw [sqrtNormIntegralDef, c, map_zero])
  refine k _ d witt_subspace_eq_lem_336 fun z => congrFun ((cont_eq_of_mvpoly_poly_lem_20 e (fun i =>
    (continuous_apply i).comp
    h.diff.continuous) _).ext_on h.abs_exists_lem_46 continuous_const fun z ⟨n, n0, hn⟩ => ?_) z
  obtain ⟨c, x, hx⟩ := h.alg z n n0 hn
  have : ∑ i ∈ Finset.range (P.totalDegree + 1),
      Polynomial.monomial i (eval (f z) (homogeneousComponent i P)) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← hP z trivial t, Polynomial.eval_finsetSum]
      conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, mul_comm]
      exact (schemes_curves_eq_of_mvpoly_poly_lem_132 (RingHom.id ℂ) t _
        (homogeneousComponent_isHomogeneous i P)).symm
  have e1 := congrArg (Polynomial.coeff · d) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    ite_eq_left hd,
    Polynomial.coeff_zero] at e1
  have e2 := schemes_curves_eq_of_mvpoly_poly_lem_132 (RingHom.id ℂ) c (fun i => e (x i)) q0
  rw [← hx] at e2
  have matrix_linear_eq_lem_9940 : eval (fun i => e (x i)) (homogeneousComponent d P) = 0 :=
    (mul_eq_zero.1 (e2.symm.trans e1)).resolve_left
      (pow_ne_zero _ (schemes_curves_ne_zero_lem_102 h hx))
  change eval₂ e (f z) _ = 0
  rw [hx, schemes_curves_eq_of_mvpoly_poly_lem_132 e c _ witt_subspace_eq_lem_336, schemes_curves_eq_of_mvpoly_poly_lem_156, core_arithmetic_le_lem_1308, matrix_linear_eq_lem_9940,
    map_zero, map_zero, mul_zero]

end ExplicitBounds.ArtinGaloisNs2366

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.ArtinGaloisNs2366

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : artinGaloisDef_782 →+* ℂ}
    {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ →
    ℂ}
  {K F : artinGaloisDef_1604}

theorem SchemesCurvesNs270.pow (h : SchemesCurvesNs270 e Λ f) (n : ℕ) :
    SchemesCurvesNs270 e (AddSubgroup.pi Set.univ fun _ : Fin n => Λ)
    fun (z : Fin n → E) (x : Fin n → ι) => ∏ j, f (z j) (x j) :=
  prod_eq_lem_38 h

def IsSchemesCurvesExistsPred74 (f : E → ι → ℂ) (σ : RingAut ℂ) (z w : E) : Prop :=
  ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

theorem schemes_curves_ne_zero_lem_148 (h : SchemesCurvesNs270 e Λ f) {σ : RingAut ℂ} {z : E} {c : ℂ}
    {y : ι → ℂ}
    (k : (fun i => σ (f z i)) = c • y) : c ≠ 0 := by
  rintro rfl
  exact h.ne z (funext fun i => (map_eq_zero_iff σ σ.injective).1 (by simpa using congrFun k i))

theorem schemes_curves_iff_lem_186 (h : SchemesCurvesNs270 e Λ f) {σ : RingAut ℂ} {z w w' : E}
    (a : IsSchemesCurvesExistsPred74 f σ z w) :
    IsSchemesCurvesExistsPred74 f σ z w' ↔ w - w' ∈ Λ := by
  obtain ⟨c, hc⟩ := a
  rw [← h.inj]
  refine ⟨fun ⟨c', hc'⟩ => ⟨c⁻¹ * c', ?_⟩, fun ⟨c', hc'⟩ => ⟨c * c', ?_⟩⟩
  · rw [mul_smul, ← hc', hc, inv_smul_smul₀ (schemes_curves_ne_zero_lem_148 h hc)]
  · rw [hc, hc', mul_smul]

theorem schemes_curves_prop_lem_876 (h : SchemesCurvesNs270 e Λ f) {σ : RingAut ℂ} {Q : E → E →
    Prop} (h₁ : ∀ z, ∃ w, Q z w)
    (h₂ : ∀ z w z' w', Q z w → Q z' w' → Q (z + z') (w + w')) (h₃ : ∀ z w, Q z w →
      IsSchemesCurvesExistsPred74 f σ z w) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, IsSchemesCurvesPropPred30 f σ φ := by
  choose W hW using h₁
  let ψ : E →+ E ⧸ Λ := AddMonoidHom.mk' (fun z => W z) fun z z' =>
    QuotientAddGroup.eq_iff_sub_mem.2
      ((schemes_curves_iff_lem_186 h (h₃ _ _ (hW _))).1 (h₃ _ _ (h₂ _ _ _ _ (hW z) (hW z'))))
  refine ⟨QuotientAddGroup.lift Λ ψ fun z hz => ?_, fun z w k =>
    (schemes_curves_iff_lem_186 h (h₃ _ _ (hW z))).2 (QuotientAddGroup.eq_iff_sub_mem.1 k)⟩
  refine Eq.trans (QuotientAddGroup.eq_iff_sub_mem.2
    ((schemes_curves_iff_lem_186 h (h₃ _ _ (hW z))).1 ?_)) ψ.map_zero
  obtain ⟨c, hc⟩ := (h.inj z 0).2 (by rwa [sub_zero])
  obtain ⟨c', hc'⟩ := h₃ _ _ (hW 0)
  refine ⟨σ c * c', ?_⟩
  rw [mul_smul, ← hc', hc]
  exact funext fun i => map_mul σ _ _

theorem schemes_curves_prop_lem_638 (h : SchemesCurvesNs270 e Λ f) {T : E →L[ℂ] E} (hT : ∀ z ∈ Λ,
    T z ∈ Λ) {g : RingAut artinGaloisDef_782}
    {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x)) (k : ∀ w (n : ℕ), n ≠ 0 → n • w ∈ Λ →
      ∃ z, IsSchemesCurvesExistsPred74 f σ z w ∧
        IsSchemesCurvesExistsPred74 f σ (T z) (T w)) {z w : E} (a : IsSchemesCurvesExistsPred74 f σ z w) :
    IsSchemesCurvesExistsPred74 f σ (T z) (T w) := by
  obtain ⟨p, d, -, p1, p2⟩ :=
    (h.schemes_curves_eq_lem_3394 h (J := Unit) (T.comp (ContinuousLinearMap.proj ()))
    fun z hz => hT _ (hz ())).congr (β := ℂˣ × E) (x' := fun b _ => (b.1 : ℂ) • f b.2)
    (y' := fun b => f (T b.2)) (fun b => ⟨fun _ => b.2, fun _ => ⟨b.1, b.1.ne_zero, rfl⟩, 1,
      (one_smul _ _).symm⟩) (1, z)
  have val_lt_lem_128 : ∀ (y : (Σ _ : Unit, ι) → ℂ) i, σ (eval₂ e y (p i)) =
      eval₂ (e.comp g.toRingHom) (fun s => σ (y s)) (p i) := fun y i =>
    (eval₂_comp_left σ.toRingHom e y (p i)).trans (by
      rw [show σ.toRingHom.comp e = e.comp g.toRingHom from RingHom.ext hσ]; rfl)
  obtain ⟨c, hc⟩ := a
  have all : ∀ i j w, eval₂ (e.comp g.toRingHom) (fun s => c * f w s.2) (p i) * f (T w) j =
      eval₂ (e.comp g.toRingHom) (fun s => c * f w s.2) (p j) * f (T w) i := fun i j => by
    have matrix_linear_le_lem_368 : ∀ i, Continuous fun w =>
        eval₂ (e.comp g.toRingHom) (fun s : Σ _ : Unit, ι => c * f w s.2) (p i) := fun i => by
      simp only [eval₂_eq_eval_map]
      exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun s =>
        continuous_const.mul ((continuous_apply _).comp h.diff.continuous))
    have cf : ∀ i, Continuous fun w => f (T w) i := fun i =>
      (continuous_apply i).comp (h.diff.continuous.comp T.continuous)
    refine congrFun (Continuous.ext_on h.abs_exists_lem_46 ((matrix_linear_le_lem_368 i).mul (cf j)) ((matrix_linear_le_lem_368 j).mul (cf i)) ?_)
    rintro w ⟨n, n0, hn⟩
    obtain ⟨z, ⟨a, ha⟩, b, hb⟩ := k w n n0 hn
    have a0 := schemes_curves_ne_zero_lem_148 h ha
    obtain ⟨t, ht⟩ :=
      p2 (Units.mk0 _ ((map_ne_zero σ.symm).2 (div_ne_zero (schemes_curves_ne_zero_lem_148 h hc) a0)), z)
    have v : ∀ i, eval₂ (e.comp g.toRingHom) (fun s : Σ _ : Unit, ι => c * f w s.2) (p i) =
        σ t * (b * f (T w) i) := fun i => by
      have := (val_lt_lem_128 _ i).symm.trans (congrArg σ (congrFun ht i))
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Units.val_mk0, RingEquiv.apply_symm_apply,
        congrFun ha, congrFun hb, ← mul_assoc, div_mul_cancel₀ _ a0] at this
      rw [this, mul_assoc]
    simp only [v]
    ring
  obtain ⟨t, ht⟩ := p2 (1, z)
  have v : ∀ i, eval₂ (e.comp g.toRingHom) (fun s : Σ _ : Unit, ι => c * f w s.2) (p i) =
      σ t * σ (f (T z) i) := fun i => by
    simpa only [Pi.smul_apply, smul_eq_mul, map_mul, Units.val_one, map_one, one_mul, congrFun hc]
      using (val_lt_lem_128 _ i).symm.trans (congrArg σ (congrFun ht i))
  have t0 : σ t ≠ 0 := (map_ne_zero σ).2 (by
    rintro rfl
    exact p1 (ht.trans (zero_smul _ _)))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (T w))
  refine ⟨σ (f (T z) j) / f (T w) j, funext fun i => ?_⟩
  have := all i j w
  rw [v, v, mul_assoc, mul_assoc] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
  exact mul_left_cancel₀ t0 this

end ExplicitBounds.ArtinGaloisNs2366

end

section
open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.ArtinGaloisNs2366

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : artinGaloisDef_782 →+* ℂ}
    {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ →
    ℂ}
  {K F : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F} {c : SchemesCurvesNs208 A.X ι}
    {c' : SchemesCurvesNs208 B.X κ}
  {u : E →+ SchemesCurvesPointsNs2 A (e.comp (algebraMap K artinGaloisDef_782))} {u' : E' →+ SchemesCurvesPointsNs2 B
    (e.comp (algebraMap F artinGaloisDef_782))}
section
open Filter Topology

private theorem schemes_curves_ne_zero_lem_56 {σ : K →+* ℂ} {P : SchemesCurvesPointsNs2 A σ} {x : ι →
    ℂ} (h : c.SchemesCurvesNs540 P.schemesCurvesDef x) : x ≠ 0 := by
  obtain ⟨j, -, h, -⟩ := h
  rintro rfl
  exact h.ne_zero rfl

private theorem schemes_curves_eq_lem_674 {σ : K →+* ℂ} {P Q : SchemesCurvesPointsNs2 A σ} {x y : ι →
    ℂ} (h : c.SchemesCurvesNs540 P.schemesCurvesDef x) (k : c.SchemesCurvesNs540 Q.schemesCurvesDef y) :
    P = Q ↔ ∃ a : ℂ, x = a • y := by
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := (SchemesCurvesNs208.SchemesCurvesNs540.schemes_curves_eq_lem_2854 c k).1 (e ▸ h)
    exact ⟨a, ha⟩
  · have a0 : a ≠ 0 := fun z => schemes_curves_ne_zero_lem_56 h (by rw [e, z, zero_smul])
    exact SchemesCurvesPointsNs2.ext (congrArg (·.left) (SchemesCurvesNs208.SchemesCurvesNs540.ext c (P := P.schemesCurvesDef_356)
      (Q := Q.schemesCurvesDef_356) h
      ((SchemesCurvesNs208.SchemesCurvesNs540.schemes_curves_eq_lem_2854 c k).2 ⟨Units.mk0 a a0, e⟩)))

private theorem schemes_curves_eq_of_scheme_lem_294 {R : Type} [CommRing R] {Y : Scheme} {U : Y.Opens}
    (hU : IsAffineOpen U)
    {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) : ∃ Z : Γ(Y, U) →+* R,
      (∀ s, Z s = sectionValue P U s) ∧ P = schemesCurvesDef_794 Z ≫ hU.fromSpec := by
  refine ⟨(P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom, fun s => by
    rw [sectionValue, dite_eq_left h]; rfl, ?_⟩
  change P = Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp]
  simp

private theorem schemes_curves_prop_lem_1144 (h : SchemesCurvesNs270 e Λ f)
    (k : SchemesCurvesNs624 e A c Λ f u) :
    SchemesCurvesNs788 u := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
  have d : ∀ i, DifferentiableAt ℂ (fun z => f z i) 0 := differentiableAt_pi.1 (h.diff 0)
  have n : ∀ᶠ z in 𝓝 0, f z j ≠ 0 := (d j).continuousAt.eventually_ne hj
  have m : ∀ z, f z j ≠ 0 → ⊤ ≤ (u z).schemesCurvesDef ⁻¹ᵁ c.U j := fun z hz =>
    (SchemesCurvesNs208.SchemesCurvesNs540.artin_galois_eq_lem_7100 c (k.co z) j).1.2 hz.isUnit
  choose Z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using fun z hz => schemes_curves_eq_of_scheme_lem_294 (c.mvpolyPolyIdealDef_66 j) (m z hz)
  let Z' : E → Γ(A.X.left, c.U j) →+* ℂ := fun z => if hz : f z j ≠ 0 then Z z hz else Z 0 hj
  have e1 : ∀ᶠ z in 𝓝 0, (∀ s, Z' z s = sectionValue (u z).schemesCurvesDef (c.U j) s) ∧
      (u z).schemesCurvesDef = schemesCurvesDef_794 (Z' z) ≫ (c.mvpolyPolyIdealDef_66 j).fromSpec := n.mono fun z hz => by
    simp only [Z', dite_eq_left hz]
    exact ⟨matrix_linear_mem_lem_1776 z hz, matrix_linear_ne_zero_lem_38 z hz⟩
  have e2 : ∀ s, DifferentiableAt ℂ (fun z => Z' z s) 0 := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun z =>
      eval₂ (e.comp (algebraMap K artinGaloisDef_782))
      (fun i => f z i / f z j) p) ?_ ((n.and e1).mono fun z hz => ?_)
    · clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
      | mul_X p i hp =>
        simpa only [eval₂_mul, eval₂_X] using hp.fun_mul (diff_eq_lem_72 (d i) (d j) hj)
    · refine (hz.2.1 s).trans ((hp ℂ _ (u z).schemesCurvesDef_356 (m z hz.1)).trans ?_)
      congr 1
      funext i
      rw [(SchemesCurvesNs208.SchemesCurvesNs540.artin_galois_eq_lem_7100 c (k.co z) j).2 hz.1.isUnit i,
        mul_div_cancel_left₀ _ hz.1]
      rfl
  refine ⟨u.map_zero, fun W s hs => ?_⟩
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := diff_eventually_lem_6 (c.mvpolyPolyIdealDef_66 j).fromSpec e2 (e1.self_of_nhds.2 ▸ hs) s
  exact ⟨(linear_recurrence_eq_lem_486.and e1).mono fun x hx => hx.2.2 ▸ hx.1,
    linear_recurrence_eq_lem_500.congr_of_eventuallyEq (e1.mono fun x hx => congrArg (sectionValue · W s) hx.2)⟩

private theorem schemes_curves_exists_lem_110 {X : Type} [Countable X] (g : ℂ → X) :
    ∃ s t, s ≠ t ∧ g s = g t := by
  by_contra! h
  exact not_injective_uncountable_countable (fun x : ℝ => g x) fun s t e =>
    by_contra fun n => h s t (fun k => n (Complex.ofReal_injective k)) e

private theorem surj_prop_lem_18 {G : Type} [AddCommGroup G] {v : E' →+ G}
    (core_arithmetic_eq_lem_15176 : Countable v.ker)
    {M : E →L[ℂ] E'}
    (h : ∀ y, ∃ z, v (M z) = v y) : Function.Surjective M := fun y => by
  choose z hz using h
  obtain ⟨s, t, ne, k⟩ := schemes_curves_exists_lem_110 (fun s : ℂ =>
    (⟨M (z (s • y)) - s • y, by rw [AddMonoidHom.mem_ker, map_sub, hz, sub_self]⟩ : v.ker))
  refine ⟨(s - t)⁻¹ • (z (s • y) - z (t • y)), ?_⟩
  rw [map_smul, map_sub, sub_eq_sub_iff_sub_eq_sub.1 (congrArg Subtype.val k), ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 ne)]

private theorem schemes_curves_eq_lem_3700 (h : SchemesCurvesNs270 e Λ f) : Countable Λ := by
  obtain ⟨b, rfl⟩ := h.sum_exists_lem
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

private theorem surj_eq_lem_38 {σ : K →+* ℂ} {V : A.X.left.Opens}
    {t : Fin (schemesCurvesDef_874 A) → Γ(A.X.left, V)}
    {v : (Fin (schemesCurvesDef_874 A) → ℂ) →+ SchemesCurvesPointsNs2 A σ} (core_arithmetic_eq_lem_15176 : SchemesCurvesStruct122 t v)
      {w : E →+ SchemesCurvesPointsNs2 A σ} (hw : SchemesCurvesNs788 w)
    (s : Function.Surjective w) :
      ∃ M : E →L[ℂ] (Fin (schemesCurvesDef_874 A) → ℂ), Function.Surjective M ∧
      ∀ z, w z = v (M z) := by
  have k := (submodule_exists_lem_40 core_arithmetic_eq_lem_15176).2.2 _ w _ hw (hasFDerivAt_pi.2 fun i =>
    (hw.artin_galois_prop_lem_1672 _ (t i) (by
    rw [map_zero, ← v.map_zero]; exact core_arithmetic_eq_lem_15176.mem)).2.hasFDerivAt)
  have := (submodule_exists_lem_40 core_arithmetic_eq_lem_15176).1.1
  exact ⟨_, surj_prop_lem_18
    (TopologicalSpace.separableSpace_iff_countable.1 inferInstance) fun y =>
    (s (v y)).imp fun z hz => (k z).symm.trans hz, k⟩

private theorem schemes_curves_eq_lem_3984 (h : SchemesCurvesNs270 e Λ f)
    (k : SchemesCurvesNs624 e A c Λ f u) {V : A.X.left.Opens}
    {t : Fin (schemesCurvesDef_874 A) → Γ(A.X.left, V)}
    {v : (Fin (schemesCurvesDef_874 A) → ℂ) →+ SchemesCurvesPointsNs2 A (e.comp (algebraMap K artinGaloisDef_782))}
      (core_arithmetic_eq_lem_15176 : SchemesCurvesStruct122 t v) :
    ∃ M : E ≃L[ℂ] (Fin (schemesCurvesDef_874 A) → ℂ), ∀ z, u z = v (M z) := by
  obtain ⟨M, h1, h2⟩ := surj_eq_lem_38 core_arithmetic_eq_lem_15176 (schemes_curves_prop_lem_1144 h k) k.surj
  have := schemes_curves_eq_lem_3700 h
  refine ⟨(LinearEquiv.ofBijective M.toLinearMap ⟨(injective_iff_map_eq_zero M).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv, h2⟩
  obtain ⟨s, t, ne, e⟩ := schemes_curves_exists_lem_110 (fun s : ℂ => (⟨s • z, by
    rw [← k.ker, AddMonoidHom.mem_ker, h2, map_smul, hz, smul_zero, map_zero]⟩ : Λ))
  exact by_contra fun z0 => ne (smul_left_injective ℂ z0 (congrArg Subtype.val e))

end

theorem schemes_curves_eq_of_inj_lem_12 (A : SchemesCurvesPointsNs K) (e : artinGaloisDef_782 →+* ℂ) :
    Function.Injective fun P : SchemesCurvesStruct92 A => SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P :=
  inj_prop_lem_244 A e rfl

theorem SchemesCurvesNs624.schemes_curves_iff_lem_224 (k : SchemesCurvesNs624 e A c Λ f u) (z : E) :
    (∃ P : SchemesCurvesStruct92 A, SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P = u z) ↔
    ∃ (c : ℂ) (y : ι → artinGaloisDef_782), f z = c • fun i => e (y i) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨y, hy⟩ := c.matrix_linear_exists_lem_1376 P.schemesCurvesDef
    obtain ⟨a, ha⟩ :=
      (schemes_curves_eq_lem_674 (k.co z) (Q := SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P)
      (SchemesCurvesNs208.SchemesCurvesNs540.map c e hy)).1 hP.symm
    exact ⟨a, y, ha⟩
  · rintro ⟨a, y, h⟩
    have a0 : a ≠ 0 := fun z0 => schemes_curves_ne_zero_lem_56 (k.co z) (by rw [h, z0, zero_smul])
    obtain ⟨Q, -, h2⟩ :=
      SchemesCurvesNs208.SchemesCurvesNs540.core_arithmetic_prop_lem_28 c (algebraMap K artinGaloisDef_782) e (P := (u z).schemesCurvesDef_356) (x := y)
      ((SchemesCurvesNs208.SchemesCurvesNs540.schemes_curves_eq_lem_2854 c (k.co z)).2 ⟨(Units.mk0 a a0)⁻¹, by
        rw [h, eq_inv_smul_iff]; rfl⟩)
    exact ⟨Additive.ofMul Q, SchemesCurvesPointsNs2.ext h2⟩

theorem SchemesCurvesNs624.schemes_curves_eq_lem_2074 (k : SchemesCurvesNs624 e A c Λ f u) {g : primeDef_158 K}
    {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g.1 x))
    {P : SchemesCurvesStruct92 A} {z : E} (hP : SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P = u z) (w : E) :
    SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl (g • P) = u w ↔ ∃ c : ℂ, (fun i => σ (f z i)) = c • f w := by
  refine schemes_curves_eq_lem_674 ?_ (k.co w)
  have := SchemesCurvesNs208.SchemesCurvesNs540.map c (σ : ℂ →+* ℂ) (k.co z)
  rw [← hP, schemes_curves_eq_lem_3260, ← Category.assoc, schemes_curves_eq_lem_1108,
    show (σ : ℂ →+* ℂ).comp e = e.comp (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782) from RingHom.ext hσ,
      ← schemes_curves_eq_lem_1108,
    Category.assoc] at this
  exact this

theorem SchemesCurvesNs624.finrank_eq_lem_102 (h : SchemesCurvesNs270 e Λ f)
    (k : SchemesCurvesNs624 e A c Λ f u) : schemesCurvesDef_874 A = Module.finrank ℂ E := by
  obtain ⟨a⟩ := schemes_curves_eq_lem_2508 K A
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := a.exp (e.comp (algebraMap K artinGaloisDef_782))
  obtain ⟨M, -⟩ := schemes_curves_eq_lem_3984 h k core_arithmetic_eq_lem_15176
  simpa using M.toLinearEquiv.finrank_eq.symm

theorem SchemesCurvesNs624.schemes_curves_eq_lem_3046 (h : SchemesCurvesNs270 e Λ f)
    (k : SchemesCurvesNs624 e A c Λ f u) {I : Type} [Fintype I]
    {U : A.X.left.Opens} {t : I → Γ(A.X.left, U)}
    {w : (I → ℂ) →+ SchemesCurvesPointsNs2 A (e.comp (algebraMap K artinGaloisDef_782))} (hw : SchemesCurvesStruct122 t w) :
    ∃ T : (I → ℂ) ≃L[ℂ] E, ∀ z, w z = u (T z) := by
  obtain ⟨a⟩ := schemes_curves_eq_lem_2508 K A
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := a.exp (e.comp (algebraMap K artinGaloisDef_782))
  obtain ⟨M, hM⟩ := schemes_curves_eq_lem_3984 h k core_arithmetic_eq_lem_15176
  obtain ⟨N, h1, h2⟩ := surj_eq_lem_38 core_arithmetic_eq_lem_15176 (schemes_curves_prop_lem_1098 hw) hw.surj
  refine ⟨(LinearEquiv.ofBijective N.toLinearMap ⟨(injective_iff_map_eq_zero N).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv.trans M.symm, fun z => (h2 z).trans ?_⟩
  · have d := hw.deriv.comp_hasDerivAt_of_eq (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).smul_const z)
      (by simp)
    have e0 : ∀ s : ℂ, w (s • z) = 0 := fun s => by
      rw [h2, map_smul, hz, smul_zero, map_zero]
    simp only [Function.comp_def, e0] at d
    simpa using d.unique (hasDerivAt_const _ _)
  · rw [hM, ContinuousLinearEquiv.trans_apply, M.apply_symm_apply]
    rfl

end ExplicitBounds.ArtinGaloisNs2366

end
