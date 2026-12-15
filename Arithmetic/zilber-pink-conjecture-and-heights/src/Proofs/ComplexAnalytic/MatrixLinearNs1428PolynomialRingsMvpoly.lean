import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428SubmoduleMatrixMem
import Proofs.MatrixLinear.MatrixLinearNs1428SumEq434
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem polynomial_rings_prop_of_mvpoly_poly_lem_910 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {f : σ → τ}
    (hf : Function.Injective f) : Over K (MvPolynomial.rename f P) := fun d => by
  by_cases h0 : (MvPolynomial.rename f P).coeff d = 0
  · rw [h0]; exact K.zero_mem
  · obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero f P d h0
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact h u

theorem core_arithmetic_le_lem_10 {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {w : σ → ℂ} (hw : ∀ i, w i ∈ K) :
    MvPolynomial.eval w P ∈ K := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (h d) (prod_mem fun i _ => pow_mem (hw i) _)

theorem artin_galois_le_lem_2018 {K K' : Subfield ℂ} (h : K ≤ K') {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic K' t := by
  obtain ⟨p, hp, h0⟩ := ht
  exact ⟨p.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hp, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h0⟩

theorem linear_recurrence_mem_of_coeff_val_lem {K : Subfield ℂ} (hK : IsAlgClosed K) {p : Polynomial ℂ} (hp : p ≠ 0) (hc : ∀ n, p.coeff n ∈ K)
    {t : ℂ} (ht : p.eval t = 0) : t ∈ K := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts (f := algebraMap K ℂ) p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩)
  have hi : IsIntegral K t := IsAlgebraic.isIntegral
    ⟨q, fun h => hp (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at ht⟩
  obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one K t
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi))
  exact y.2

theorem complex_analytic_mem_lem_144 {K : Subfield ℂ} (hK : IsAlgClosed K) : Dense (K : Set ℂ) := by
  have hI : I ∈ K := linear_recurrence_mem_of_coeff_val_lem hK (p := Polynomial.X ^ 2 + Polynomial.C 1) (Polynomial.X_pow_add_C_ne_zero two_pos 1)
    (fun n => by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      exact add_mem (by split_ifs <;> simp) (by split_ifs <;> simp)) (by simp)
  refine Metric.dense_iff.2 fun z ε hε => ?_
  obtain ⟨p, hp⟩ := exists_rat_near z.re (half_pos hε)
  obtain ⟨q, hq⟩ := exists_rat_near z.im (half_pos hε)
  refine ⟨p + q * I, ?_, add_mem (SubfieldClass.ratCast_mem K p) (mul_mem (SubfieldClass.ratCast_mem K q) hI)⟩
  rw [mem_ball, dist_comm, dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [sub_re, add_re, ratCast_re, mul_re, I_re, mul_zero, ratCast_im, I_im, mul_one, sub_self, add_zero,
    sub_im, add_im, mul_im, zero_add]
  linarith

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_26 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (c • x) P = c ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = k := by
    have := h (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem artin_galois_eq_lem_1002 {G : ℕ} {ψ : complexAnalyticDef_90 G → ℂ} {v : complexAnalyticDef_90 G} (h : DifferentiableAt ℂ ψ v) (Δ : ArtinGaloisNs1088 G) :
    deriv (fun t : ℂ => ψ (mvpolyPolySuppDef_10 (sym v + t • Δ))) 0 = fderiv ℂ ψ v (mvpolyPolySuppDef_10 Δ) := by
  have h1 : ∀ t : ℂ, mvpolyPolySuppDef_10 (sym v + t • Δ) = v + t • mvpolyPolySuppDef_10 Δ := fun t => by
    conv_rhs => rw [← core_arithmetic_eq_lem_766 v]
    rfl
  have h2 : HasDerivAt (fun t : ℂ => v + t • mvpolyPolySuppDef_10 Δ) (mvpolyPolySuppDef_10 Δ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (mvpolyPolySuppDef_10 Δ)).const_add v
  simp only [h1]
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)).deriv

theorem core_arithmetic_eq_zero_lem_820 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    (a t : d → ℂ) : ∑ i, t i • artinGaloisDef_26 c i a = convexMeasureDef_96 ℂ c a t * (c a)⁻¹ := by
  conv_rhs => rw [pi_eq_sum_univ' t, sum_eq_of_matrix_lem_96, Finset.sum_mul]
  simp only [artinGaloisDef_26, Matrix.smul_mul]

theorem complex_analytic_eq_of_submodule_matrix_lem {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ}
    {D : Set (d → ℂ)} {a : d → ℂ} (hD : IsOpen D) (ha : a ∈ D) (hc : IsAnalyticMatrixMatrixEqPred ℂ c D) {A : Matrix n n ℂ} (hA : A.det ≠ 0)
    (h1 : LinearRecurrenceNs12 c a) (h2 : IsSubmoduleMatrixMemPred (Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a)))
    (h3 : ∀ w ∈ D, ∀ j, artinGaloisDef_26 c j w ∈ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a)) :
    (∀ i, artinGaloisDef_26 (fun w => A * c w) i a = A * artinGaloisDef_26 c i a * A⁻¹) ∧ LinearRecurrenceNs12 (fun w => A * c w) a ∧
      IsSubmoduleMatrixMemPred (Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 (fun w => A * c w) i a)) ∧
      ∀ w ∈ D, ∀ j, artinGaloisDef_26 (fun w => A * c w) j w ∈ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 (fun w => A * c w) i a) := by
  have e : ∀ w ∈ D, ∀ i, artinGaloisDef_26 (fun w => A * c w) i w = A * artinGaloisDef_26 c i w * A⁻¹ := fun w hw i => by
    simp only [artinGaloisDef_26, matrix_linear_eq_of_matrix_lem_930 A fun i j => hc i j w hw, Matrix.mul_inv_rev, Matrix.mul_assoc]
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.mulRight ℂ A⁻¹ ∘ₗ LinearMap.mulLeft ℂ A
  have hs : Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 (fun w => A * c w) i a) =
      (Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a)).map φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    simp only [e a ha]
    rfl
  refine ⟨e a ha, fun ψ p1 p2 core_arithmetic_ne_zero_lem_70 => h1 ψ p1 p2 ?_, ?_, fun w hw j => ?_⟩
  · filter_upwards [core_arithmetic_ne_zero_lem_70, hD.mem_nhds ha] with w hw h_mem_hyp_2902 z hz
    exact hw z (by rw [matrix_linear_eq_of_matrix_lem_930 A fun i j => hc i j w h_mem_hyp_2902, hz, Matrix.mul_zero])
  · rw [hs]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨_, h2 x hx y hy, ?_⟩
    show A * (x * y - y * x) * A⁻¹ = A * x * A⁻¹ * (A * y * A⁻¹) - A * y * A⁻¹ * (A * x * A⁻¹)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left A _ hA.isUnit]
  · rw [hs, e w hw]
    exact ⟨_, h3 w hw j, rfl⟩

theorem matrix_linear_le_lem_2348 {κ : Type} [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ) (c₀ : κ) :
    IsAbsExistsPred332 K (fun k => x k / x c₀) ≤ artinGaloisDef_56 K x :=
  csSup_le_csSup' ⟨Fintype.card κ, by
    rintro n ⟨c, j, h⟩
    simpa using Fintype.card_le_of_injective j
      (Function.Injective.of_comp (f := fun k => x k / x c) h.injective)⟩ fun n ⟨j, h⟩ => ⟨c₀, j, h⟩

theorem schemes_curves_eq_lem_3818 (s : Set ℂ) (hs : s.Countable) : ∃ k : Subfield ℂ, Countable k ∧ F.AlgebraicNumbers ≤ k ∧ s ⊆ k := by
  have h1 : ((F.AlgebraicNumbers : Set ℂ) ∪ s).Countable := ((Algebraic.countable ℚ ℂ).mono fun x hx =>
    mem_algebraicClosure_iff.1 hx).union hs
  refine ⟨Subfield.closure (F.AlgebraicNumbers ∪ s), Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.2 h1) le_rfl)), fun x hx => Subfield.subset_closure (Or.inl hx),
    fun x hx => Subfield.subset_closure (Or.inr hx)⟩

theorem complex_analytic_prop_of_mvpoly_poly_lem_16 (sqrtNormIntegralDef : ArtinGaloisNs94) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (core_arithmetic_iff_lem_756 : IsMatrixLinearIffPred122) (h_step_hyp_42168 : IsMatrixLinearIffPred6) (h_step_hyp_43216 : IsMatrixLinearMemPred62) (h_step_hyp_21946 : IsMatrixLinearIffPred28) (h_step_hyp_18844 : AnalyticStruct) (germ : IsMvpolyPolyAnalyticEventuallyPred)
    (least : IsComplexAnalyticLePred2) {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (WittSubspaceNs134 (g + r) d e)} {Γ Λ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))} {𝔩 𝔮 : Lie (g + r)} {𝔫 : Lie g} (hM : MvpolyPolyStruct162 h S Γ)
    (hn : SubmoduleStruct64 ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫) (hΛ : ∀ γ ∈ Λ, MatrixLinearNs1276 γ) {D : Set (d → ℂ)} {a : d → ℂ}
    {σ : (d → ℂ) → TensorLiouvilleUltraNs (g + r) e} (hD : IsOpen D) (hc : Convex ℝ D) (ha : a ∈ D) (hσ : AnalyticOnNhd ℂ σ D)
    (hS : ∀ w ∈ D, (w, σ w) ∈ S) {T₁ : ArtinGaloisNs1088 (g + r)} (hq : OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T₁)
    (core_arithmetic_prop_lem_2620 : ∀ w ∈ D, sym (σ w).1 ∈ abelian_heights_le_lem_94 Λ (OptimalSubvarieties.submoduleAbsDef 𝔮 T₁)) :
    ∃ γ ∈ Λ, ∃ h_step_hyp_35684, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_35684 ∧ h_step_hyp_35684 ≤ 𝔮 ∧ OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (arithmeticAction γ.1 (sym (σ a).1)) := by
  have hpq : ∀ γ ∈ Λ, IsMatrixLinearMemPred2 (combinatoricsGraphDef_32 γ.1) := fun γ hγ => ((core_arithmetic_iff_lem_756 g r).2.2.1 γ (hΛ γ hγ)).1
  have hact : ∀ γ : IsMultiplicativeSpectrumPoint (g + r), arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) := fun γ => funext ((sqrtNormIntegralDef _).1 γ.1)
  have matrix_linear_mem_lem_1702 : ∀ γ ∈ Λ, ∃ val_fld_1926, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔮 val_fld_1926 ∧ OptimalSubvarieties.ArtinGaloisNs1668 val_fld_1926 (arithmeticAction γ.1 T₁) ∧ OptimalSubvarieties.ConvexMeasureNs1540 val_fld_1926 (arithmeticAction γ.1 T₁) ∧
      arithmeticAction γ.1 '' OptimalSubvarieties.submoduleAbsDef 𝔮 T₁ = OptimalSubvarieties.submoduleAbsDef val_fld_1926 (arithmeticAction γ.1 T₁) := fun γ hγ => by
    obtain ⟨val_fld_1926, hC⟩ := (complex_analytic_eq_lem_634 _ _ (hpq γ hγ).1).1 𝔮
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -⟩ := ((h_step_hyp_43216 g r _ (hpq γ hγ)).2.2.2 _ _ hC).2.2 _ hq.1
    rw [hact]
    exact ⟨val_fld_1926, hC, linear_recurrence_eq_lem_486 (((h_step_hyp_42168 g r).2.2 _ hq.1).2.2.1 _ hq).1, linear_recurrence_eq_lem_500 hq, linear_recurrence_eq_lem_320⟩
  have : Countable (AbelianHeightsNs14 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hX⟩ := h_step_hyp_18844 g r d D (fun w => sym (σ w).1)
    ((fun γ : IsMultiplicativeSpectrumPoint (g + r) => arithmeticAction γ.1 '' OptimalSubvarieties.submoduleAbsDef 𝔮 T₁) '' Λ) hD ⟨⟨a, ha⟩, hc.isPreconnected⟩
    (fun i j w hw => cont_lt_lem_4 (analyticAt_fst.comp (hσ w hw)) i j) ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨val_fld_1926, -, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_320⟩ := matrix_linear_mem_lem_1702 γ hγ
      exact ⟨val_fld_1926, _, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320⟩) (by
      rintro _ ⟨w, hw, rfl⟩
      exact hM.mem _ (hS w hw)) ⟨a, ha, by
      filter_upwards [hD.mem_nhds ha] with w hw
      obtain ⟨γ, hγ, T', hT', h1⟩ := core_arithmetic_prop_lem_2620 w hw
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', hT', h1.symm⟩⟩
  obtain ⟨val_fld_1926, hC, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := matrix_linear_mem_lem_1702 γ hγ
  beta_reduce at hX
  rw [linear_recurrence_eq_lem_320] at hX
  have h1 := (germ g r val_fld_1926 _).1 d e h S Γ hM ⟨a, σ, (hσ a ha).continuousAt,
    Filter.mem_of_superset (hD.mem_nhds ha) fun w hw => ⟨hS w hw, hX ⟨w, hw, rfl⟩⟩⟩
  have hT := hX ⟨a, ha, rfl⟩
  have h2 := least g r _ Γ 𝔩 𝔫 hn _ ⟨_, hS a ha, rfl⟩ val_fld_1926 (by
    rw [((h_step_hyp_21946 g r _ _ linear_recurrence_eq_lem_486).2.1 _ hT).2.1]
    rintro _ ⟨q, hq, rfl⟩
    exact h1 q hq)
  have hγ' := Λ.inv_mem hγ
  obtain ⟨h_step_hyp_35684, hC'⟩ := (complex_analytic_eq_lem_634 _ _ (hpq _ hγ').1).1 𝔩
  have hk : ∀ (δ : IsMultiplicativeSpectrumPoint (g + r)) A, combinatoricsGraphDef_32 δ.1 * (combinatoricsGraphDef_32 δ⁻¹.1 * A * (combinatoricsGraphDef_32 δ⁻¹.1)⁻¹) * (combinatoricsGraphDef_32 δ.1)⁻¹ = A := fun δ A => by
    rw [matrix_mem_lem_264, matrix_mem_lem_264, inv_inv]
    simp only [← Matrix.mul_assoc, matrix_linear_eq_lem_10774, Matrix.one_mul]
    rw [Matrix.mul_assoc, matrix_linear_eq_lem_10774, Matrix.mul_one]
  refine ⟨γ⁻¹, hγ', h_step_hyp_35684, hC', fun A hA => (hC A).2 (h2 ((hC' _).2 ?_)), ?_⟩
  · have := hk γ⁻¹ A
    rw [inv_inv] at this
    rwa [this]
  · rw [hact]
    refine (((h_step_hyp_43216 g r _ (hpq _ hγ')).2.2.2 val_fld_1926 𝔮 fun A => by rw [hC, hk]).2.2 _ hT.1).2.1 ⟨hT.1, linear_recurrence_eq_lem_500.2.1, ?_⟩
    simpa using Submodule.add_mem _ hT.2 linear_recurrence_eq_lem_500.2.2

end OptimalSubvarieties.MatrixLinearNs1428
