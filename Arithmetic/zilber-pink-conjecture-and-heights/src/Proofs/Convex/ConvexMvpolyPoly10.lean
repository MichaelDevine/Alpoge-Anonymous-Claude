import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDetEq62
import Proofs.Matrix.MatrixDetSubmodule67
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem of_mvpoly_subfield_lem_7 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {f : σ → τ}
    (hf : Function.Injective f) : Over K (MvPolynomial.rename f P) := fun d => by
  by_cases h0 : (MvPolynomial.rename f P).coeff d = 0
  · rw [h0]; exact K.zero_mem
  · obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero f P d h0
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact h u

theorem aux_lem_80 {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {w : σ → ℂ} (hw : ∀ i, w i ∈ K) :
    MvPolynomial.eval w P ∈ K := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (h d) (prod_mem fun i _ => pow_mem (hw i) _)

theorem aux_lem_18200 {K K' : Subfield ℂ} (h : K ≤ K') {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic K' t := by
  obtain ⟨p, hp, h0⟩ := ht
  exact ⟨p.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hp, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h0⟩

theorem aux_lem_14276 {K : Subfield ℂ} (hK : IsAlgClosed K) {p : Polynomial ℂ} (hp : p ≠ 0) (hc : ∀ n, p.coeff n ∈ K)
    {t : ℂ} (ht : p.eval t = 0) : t ∈ K := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts (f := algebraMap K ℂ) p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩)
  have hi : IsIntegral K t := IsAlgebraic.isIntegral
    ⟨q, fun h => hp (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at ht⟩
  obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one K t
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi))
  exact y.2

theorem complex_of_subfield_lem_3 {K : Subfield ℂ} (hK : IsAlgClosed K) : Dense (K : Set ℂ) := by
  have hI : I ∈ K := aux_lem_14276 hK (p := Polynomial.X ^ 2 + Polynomial.C 1) (Polynomial.X_pow_add_C_ne_zero two_pos 1)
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

theorem aux_lem_5346 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (c • x) P = c ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = k := by
    have := h (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem aux_eq_lem_1735 {G : ℕ} {ψ : complexDef_360 G → ℂ} {v : complexDef_360 G} (h : DifferentiableAt ℂ ψ v) (Δ : aux_sym_3628 G) :
    deriv (fun t : ℂ => ψ (aux_sym_1184 (sym v + t • Δ))) 0 = fderiv ℂ ψ v (aux_sym_1184 Δ) := by
  have h1 : ∀ t : ℂ, aux_sym_1184 (sym v + t • Δ) = v + t • aux_sym_1184 Δ := fun t => by
    conv_rhs => rw [← aux_eq_lem_569 v]
    rfl
  have h2 : HasDerivAt (fun t : ℂ => v + t • aux_sym_1184 Δ) (aux_sym_1184 Δ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (aux_sym_1184 Δ)).const_add v
  simp only [h1]
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)).deriv

theorem aux_lem_25351 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    (a t : d → ℂ) : ∑ i, t i • aux_sym_165 c i a = aux_sym_1133 ℂ c a t * (c a)⁻¹ := by
  conv_rhs => rw [pi_eq_sum_univ' t, complex_sum_eq_of_matrix_lem_2, Finset.sum_mul]
  simp only [aux_sym_165, Matrix.smul_mul]

theorem submodule_complex_eq_of_matrix_lem_3 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ}
    {D : Set (d → ℂ)} {a : d → ℂ} (hD : IsOpen D) (ha : a ∈ D) (hc : matrixDef_329 ℂ c D) {A : Matrix n n ℂ} (hA : A.det ≠ 0)
    (h1 : AuxNs534 c a) (h2 : matrixSubmoduleComplexDef_5 (Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a)))
    (h3 : ∀ w ∈ D, ∀ j, aux_sym_165 c j w ∈ Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a)) :
    (∀ i, aux_sym_165 (fun w => A * c w) i a = A * aux_sym_165 c i a * A⁻¹) ∧ AuxNs534 (fun w => A * c w) a ∧
      matrixSubmoduleComplexDef_5 (Submodule.span ℂ (Set.range fun i => aux_sym_165 (fun w => A * c w) i a)) ∧
      ∀ w ∈ D, ∀ j, aux_sym_165 (fun w => A * c w) j w ∈ Submodule.span ℂ (Set.range fun i => aux_sym_165 (fun w => A * c w) i a) := by
  have e : ∀ w ∈ D, ∀ i, aux_sym_165 (fun w => A * c w) i w = A * aux_sym_165 c i w * A⁻¹ := fun w hw i => by
    simp only [aux_sym_165, complex_eq_of_matrix_analytic_lem A fun i j => hc i j w hw, Matrix.mul_inv_rev, Matrix.mul_assoc]
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.mulRight ℂ A⁻¹ ∘ₗ LinearMap.mulLeft ℂ A
  have hs : Submodule.span ℂ (Set.range fun i => aux_sym_165 (fun w => A * c w) i a) =
      (Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a)).map φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    simp only [e a ha]
    rfl
  refine ⟨e a ha, fun ψ p1 p2 aux_sym_838 => h1 ψ p1 p2 ?_, ?_, fun w hw j => ?_⟩
  · filter_upwards [aux_sym_838, hD.mem_nhds ha] with w hw h_step_37703 z hz
    exact hw z (by rw [complex_eq_of_matrix_analytic_lem A fun i j => hc i j w h_step_37703, hz, Matrix.mul_zero])
  · rw [hs]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨_, h2 x hx y hy, ?_⟩
    show A * (x * y - y * x) * A⁻¹ = A * x * A⁻¹ * (A * y * A⁻¹) - A * y * A⁻¹ * (A * x * A⁻¹)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left A _ hA.isUnit]
  · rw [hs, e w hw]
    exact ⟨_, h3 w hw j, rfl⟩

theorem le_of_subfield_complex_lem_7 {κ : Type} [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ) (c₀ : κ) :
    subfieldComplexDef_10 K (fun k => x k / x c₀) ≤ aux_sym_332 K x :=
  csSup_le_csSup' ⟨Fintype.card κ, by
    rintro n ⟨c, j, h⟩
    simpa using Fintype.card_le_of_injective j
      (Function.Injective.of_comp (f := fun k => x k / x c) h.injective)⟩ fun n ⟨j, h⟩ => ⟨c₀, j, h⟩

theorem aux_lem_31150 (s : Set ℂ) (hs : s.Countable) : ∃ k : Subfield ℂ, Countable k ∧ F.aux_sym_4014 ≤ k ∧ s ⊆ k := by
  have h1 : ((F.aux_sym_4014 : Set ℂ) ∪ s).Countable := ((Algebraic.countable ℚ ℂ).mono fun x hx =>
    mem_algebraicClosure_iff.1 hx).union hs
  refine ⟨Subfield.closure (F.aux_sym_4014 ∪ s), Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.2 h1) le_rfl)), fun x hx => Subfield.subset_closure (Or.inl hx),
    fun x hx => Subfield.subset_closure (Or.inr hx)⟩

theorem le_of_convex_mvpoly_lem (aux_sym_1247 : AuxNs459) (aux_sym_6849 : aux_sym_11004) (aux_sym_7937 : auxDef_12460) (h_step_37193 : finrankComplexIInfDef) (h_step_38166 : auxDef_8349) (h_step_19404 : auxDef_2417) (h_step_16648 : complexEventuallyNhdsDef_8) (germ : complexDef_459)
    (least : auxDef_2834) {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (aux_sym_953 (g + r) d e)} {Γ Λ : Subgroup (aux_sym_5458 (g + r))} {𝔩 𝔮 : Lie (g + r)} {𝔫 : Lie g} (hM : MvpolySubgroupComplexStruct2 h S Γ)
    (hn : SubmoduleSubgroupStruct ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫) (hΛ : ∀ γ ∈ Λ, AuxNs3229 γ) {D : Set (d → ℂ)} {a : d → ℂ}
    {σ : (d → ℂ) → AuxNs473 (g + r) e} (hD : IsOpen D) (hc : Convex ℝ D) (ha : a ∈ D) (hσ : AnalyticOnNhd ℂ σ D)
    (hS : ∀ w ∈ D, (w, σ w) ∈ S) {T₁ : aux_sym_3628 (g + r)} (hq : aux_sym_2832.aux_sym_7570 𝔮 T₁)
    (aux_sym_7472 : ∀ w ∈ D, sym (σ w).1 ∈ aux_sym_1032 Λ (aux_sym_2832.aux_sym_179 𝔮 T₁)) :
    ∃ γ ∈ Λ, ∃ h_step_31483, aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_31483 ∧ h_step_31483 ≤ 𝔮 ∧ aux_sym_2832.aux_sym_7570 𝔮 (aux_sym_47 γ.1 (sym (σ a).1)) := by
  have hpq : ∀ γ ∈ Λ, aux_decl_405 (aux_sym_345 γ.1) := fun γ hγ => ((aux_sym_7937 g r).2.2.1 γ (hΛ γ hγ)).1
  have hact : ∀ γ : aux_sym_5458 (g + r), aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) := fun γ => funext ((aux_sym_1247 _).1 γ.1)
  have aux_sym_6778 : ∀ γ ∈ Λ, ∃ h_step_15204, aux_sym_8668 (aux_sym_345 γ.1) 𝔮 h_step_15204 ∧ aux_sym_2832.aux_sym_5787 h_step_15204 (aux_sym_47 γ.1 T₁) ∧ aux_sym_2832.aux_sym_7570 h_step_15204 (aux_sym_47 γ.1 T₁) ∧
      aux_sym_47 γ.1 '' aux_sym_2832.aux_sym_179 𝔮 T₁ = aux_sym_2832.aux_sym_179 h_step_15204 (aux_sym_47 γ.1 T₁) := fun γ hγ => by
    obtain ⟨h_step_15204, hC⟩ := (aux_sym_6849 _ _ (hpq γ hγ).1).1 𝔮
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, -⟩ := ((h_step_38166 g r _ (hpq γ hγ)).2.2.2 _ _ hC).2.2 _ hq.1
    rw [hact]
    exact ⟨h_step_15204, hC, aux_sym_5336 (((h_step_37193 g r).2.2 _ hq.1).2.2.1 _ hq).1, aux_sym_5555 hq, aux_sym_3657⟩
  have : Countable (AuxNs196 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hX⟩ := h_step_16648 g r d D (fun w => sym (σ w).1)
    ((fun γ : aux_sym_5458 (g + r) => aux_sym_47 γ.1 '' aux_sym_2832.aux_sym_179 𝔮 T₁) '' Λ) hD ⟨⟨a, ha⟩, hc.isPreconnected⟩
    (fun i j w hw => complex_analytic_lem_51 (analyticAt_fst.comp (hσ w hw)) i j) ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨h_step_15204, -, aux_sym_5336, -, aux_sym_3657⟩ := aux_sym_6778 γ hγ
      exact ⟨h_step_15204, _, aux_sym_5336, aux_sym_3657⟩) (by
      rintro _ ⟨w, hw, rfl⟩
      exact hM.mem _ (hS w hw)) ⟨a, ha, by
      filter_upwards [hD.mem_nhds ha] with w hw
      obtain ⟨γ, hγ, T', hT', h1⟩ := aux_sym_7472 w hw
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', hT', h1.symm⟩⟩
  obtain ⟨h_step_15204, hC, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_6778 γ hγ
  beta_reduce at hX
  rw [aux_sym_3657] at hX
  have h1 := (germ g r h_step_15204 _).1 d e h S Γ hM ⟨a, σ, (hσ a ha).continuousAt,
    Filter.mem_of_superset (hD.mem_nhds ha) fun w hw => ⟨hS w hw, hX ⟨w, hw, rfl⟩⟩⟩
  have hT := hX ⟨a, ha, rfl⟩
  have h2 := least g r _ Γ 𝔩 𝔫 hn _ ⟨_, hS a ha, rfl⟩ h_step_15204 (by
    rw [((h_step_19404 g r _ _ aux_sym_5336).2.1 _ hT).2.1]
    rintro _ ⟨q, hq, rfl⟩
    exact h1 q hq)
  have hγ' := Λ.inv_mem hγ
  obtain ⟨h_step_31483, hC'⟩ := (aux_sym_6849 _ _ (hpq _ hγ').1).1 𝔩
  have hk : ∀ (δ : aux_sym_5458 (g + r)) A, aux_sym_345 δ.1 * (aux_sym_345 δ⁻¹.1 * A * (aux_sym_345 δ⁻¹.1)⁻¹) * (aux_sym_345 δ.1)⁻¹ = A := fun δ A => by
    rw [aux_eq_lem_16242, aux_eq_lem_16242, inv_inv]
    simp only [← Matrix.mul_assoc, aux_eq_lem_12640, Matrix.one_mul]
    rw [Matrix.mul_assoc, aux_eq_lem_12640, Matrix.mul_one]
  refine ⟨γ⁻¹, hγ', h_step_31483, hC', fun A hA => (hC A).2 (h2 ((hC' _).2 ?_)), ?_⟩
  · have := hk γ⁻¹ A
    rw [inv_inv] at this
    rwa [this]
  · rw [hact]
    refine (((h_step_38166 g r _ (hpq _ hγ')).2.2.2 h_step_15204 𝔮 fun A => by rw [hC, hk]).2.2 _ hT.1).2.1 ⟨hT.1, aux_sym_5555.2.1, ?_⟩
    simpa using Submodule.add_mem _ hT.2 aux_sym_5555.2.2

end aux_sym_2832.aux_sym_5475
