import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Core

section MatrixLinearNs1894
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {x : X}

private lemma MatrixLinearNs626.ComplexAnalyticNs154.comp {f : X → ℂ} (h : U.ComplexAnalyticNs154 f) : (U.comp x).ComplexAnalyticNs154 f :=
  fun O σ hσ => h O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨connectedComponentIn_subset _ _ (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

private lemma MatrixLinearNs626.MatrixLinearNs1264.comp {f : X → ℂ} (h : U.MatrixLinearNs1264 f) : (U.comp x).MatrixLinearNs1264 f := by
  obtain ⟨hf, a, C, hC⟩ := h
  exact ⟨MatrixLinearNs626.ComplexAnalyticNs154.comp hf, a, C, fun y hy => hC y (connectedComponentIn_subset _ _ hy)⟩

private lemma MatrixLinearNs626.MatrixLinearNs220.comp {B : X → ℝ} (h : U.MatrixLinearNs220 B) : (U.comp x).MatrixLinearNs220 B := by
  obtain ⟨r, W, hW, hB⟩ := h
  exact ⟨r, W, fun i => MatrixLinearNs626.MatrixLinearNs1264.comp (hW i), fun y hy => hB y (connectedComponentIn_subset _ _ hy)⟩

private lemma MatrixLinearNs626.ConvexMeasureAlgebraNs.comp {φ : X → ℝ} (h : U.ConvexMeasureAlgebraNs φ) : (U.comp x).ConvexMeasureAlgebraNs φ :=
  Submodule.span_mono (fun _ hB => MatrixLinearNs626.MatrixLinearNs220.comp hB) h

private lemma MatrixLinearNs626.MatrixLinearNs48.comp {φ : X → ℝ} (h : U.MatrixLinearNs48 φ) : (U.comp x).MatrixLinearNs48 φ := by
  obtain ⟨B, B', hB, hB', hφ⟩ := h
  exact ⟨B, B', MatrixLinearNs626.MatrixLinearNs220.comp hB, MatrixLinearNs626.MatrixLinearNs220.comp hB', hφ⟩

private lemma core_arithmetic_prop_lem_2168 {Z : Type*} [TopologicalSpace Z] {Ω W : Set Z}
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hW : IsOpen W) (h_subset_hyp_130 : W ⊆ Ω) (x : Z) : IsOpen (connectedComponentIn W x) := by
  rw [isOpen_iff_mem_nhds]
  intro v core_arithmetic_eq_lem_15176
  have h_step_hyp_192 : v ∈ W := connectedComponentIn_subset W x core_arithmetic_eq_lem_15176
  obtain ⟨N, h_eq_hyp_4796, hN, h_step_hyp_38658⟩ := hloc v (h_subset_hyp_130 h_step_hyp_192) W (hW.mem_nhds h_step_hyp_192)
  rw [connectedComponentIn_eq core_arithmetic_eq_lem_15176]
  exact Filter.mem_of_superset h_step_hyp_38658 (hN.subset_connectedComponentIn (mem_of_mem_nhds h_step_hyp_38658) h_eq_hyp_4796)

private lemma matrix_linear_prop_lem_2540 {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : Y → Z) (P : Set Y) (Ω : Set Z) (h_step_hyp_61992 : IsOpen Ω)
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hf : IsCoveringMapOn (P.domRestrict f) Ω) (h_mem_hyp_3864 : ∀ y ∈ P, f y ∈ Ω) (z : Y) :
    IsCoveringMapOn ((connectedComponentIn P z).domRestrict f) Ω := by
  set C := connectedComponentIn P z with hC
  set g : C → Z := C.domRestrict f with hg
  have h_le_hyp_1434 : C ⊆ P := connectedComponentIn_subset _ _
  have matrix_linear_mem_lem_2216 : Continuous g := continuous_iff_continuousAt.2 fun c =>
    (hf.continuousAt (h_mem_hyp_3864 _ (h_le_hyp_1434 c.2))).comp (continuous_inclusion h_le_hyp_1434).continuousAt
  intro x hx
  obtain ⟨inst, U, hxU, hU, -, H, hH⟩ := hf x hx
  set V := connectedComponentIn (U ∩ Ω) x
  have hVo : IsOpen V := core_arithmetic_prop_lem_2168 hloc (hU.inter h_step_hyp_61992) inter_subset_right x
  have hxV : x ∈ V := mem_connectedComponentIn ⟨hxU, hx⟩
  have hVU : V ⊆ U ∩ Ω := connectedComponentIn_subset _ _
  have h_step_hyp_34172 : IsPreconnected V := isPreconnected_connectedComponentIn
  let s : (P.domRestrict f ⁻¹' {x}) → V → P := fun j v => (H.symm (⟨v.1, (hVU v.2).1⟩, j)).1
  have h_step_hyp_3894 : ∀ j v, f (s j v).1 = v.1 := fun j v => by
    have := hH (H.symm (⟨v.1, (hVU v.2).1⟩, j))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have h_step_hyp_53010 : ∀ j v h, (H ⟨s j v, h⟩).2 = j := fun j v h => by
    change (H (H.symm (⟨v.1, (hVU v.2).1⟩, j))).2 = j
    rw [Homeomorph.apply_symm_apply]
  have h_cont_hyp_110 : ∀ j, Continuous fun v => (s j v).1 := fun j => continuous_subtype_val.comp
    (continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk
      ((continuous_subtype_val).subtype_mk _) continuous_const)))
  have deriv_sum_eq_of_analytic_lem : ∀ j (v w : V), (s j v).1 ∈ C → (s j w).1 ∈ C := by
    intro j v w core_arithmetic_eq_lem_15176
    have : PreconnectedSpace V := Subtype.preconnectedSpace h_step_hyp_34172
    have hR : IsPreconnected (range fun v => (s j v).1) := isPreconnected_range (h_cont_hyp_110 j)
    rw [hC, connectedComponentIn_eq core_arithmetic_eq_lem_15176]
    exact hR.subset_connectedComponentIn (mem_range_self v) (range_subset_iff.2 fun v => (s j v).2)
      (mem_range_self w)
  have det_eq_lem_56 : ∀ (y : P) (hy : f y ∈ V), s (H ⟨y, (hVU hy).1⟩).2 ⟨f y, hy⟩ = y := by
    intro y hy
    have h1 : H ⟨y, (hVU hy).1⟩ = (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2) :=
      Prod.ext (Subtype.ext (hH _)) rfl
    change (H.symm (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2)).1 = y
    rw [← h1, Homeomorph.symm_apply_apply]
  let J : Set (P.domRestrict f ⁻¹' {x}) := {j | (s j ⟨x, hxV⟩).1 ∈ C}
  have matrix_eq_zero_lem_168 : ∀ (c : C) (hc : f c.1 ∈ V), (H ⟨⟨c.1, h_le_hyp_1434 c.2⟩, (hVU hc).1⟩).2 ∈ J := fun c hc =>
    deriv_sum_eq_of_analytic_lem _ ⟨f c.1, hc⟩ ⟨x, hxV⟩
      ((congrArg (· ∈ C) (congrArg Subtype.val (det_eq_lem_56 ⟨c.1, h_le_hyp_1434 c.2⟩ hc))).mpr c.2)
  have : DiscreteTopology J := by have := inst; infer_instance
  let H' : g ⁻¹' V ≃ₜ V × J :=
    { toFun := fun c => (⟨g c.1, c.2⟩, ⟨(H ⟨⟨c.1.1, h_le_hyp_1434 c.1.2⟩, (hVU c.2).1⟩).2, matrix_eq_zero_lem_168 c.1 c.2⟩)
      invFun := fun p => ⟨⟨(s p.2.1 p.1).1, deriv_sum_eq_of_analytic_lem _ ⟨x, hxV⟩ p.1 p.2.2⟩,
        show f (s _ _).1 ∈ V by rw [h_step_hyp_3894]; exact p.1.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        apply Subtype.ext
        have h := congrArg Subtype.val (det_eq_lem_56 ⟨c.1.1, h_le_hyp_1434 c.1.2⟩ c.2)
        exact h
      right_inv := fun p => Prod.ext (Subtype.ext (h_step_hyp_3894 _ _)) (Subtype.ext (h_step_hyp_53010 _ _ _))
      continuous_toFun := by
        refine Continuous.prodMk ((matrix_linear_mem_lem_2216.comp continuous_subtype_val).subtype_mk _) ?_
        exact (continuous_snd.comp (H.continuous.comp
          (((continuous_inclusion h_le_hyp_1434).comp continuous_subtype_val).subtype_mk _))).subtype_mk _
      continuous_invFun := by
        refine ((continuous_subtype_val.comp (continuous_subtype_val.comp (H.symm.continuous.comp
          (Continuous.prodMk ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
            (continuous_subtype_val.comp continuous_snd))))).subtype_mk _).subtype_mk _ }
  exact (show IsEvenlyCovered g x J from
    ⟨inferInstance, V, hxV, hVo, hVo.preimage matrix_linear_mem_lem_2216, H', fun _ => rfl⟩).to_isEvenlyCovered_preimage

private lemma mvpoly_poly_abs_ne_zero_lem_4 (hU : U.IsMvpolyPolyAbsNeZeroPred2) (x : X) :
    IsCoveringMapOn ((U.comp x).Ω.domRestrict (U.comp x).p) {ξ | MvPolynomial.eval ξ (U.comp x).Δ ≠ 0} := by
  have hopen : IsOpen {ξ : Hyperbolic.Space2 n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  refine matrix_linear_prop_lem_2540 U.p U.Ω _ hopen (fun ξ _ N hN => ?_) hU.2.2.1 hU.2.1 x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  exact ⟨Metric.ball ξ ε, hball, (convex_ball ξ ε).isPreconnected, Metric.ball_mem_nhds ξ hε⟩

private lemma matrix_linear_subset_lem_78 (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hx : x ∈ U.Ω) : (U.comp x).IsMatrixLinearEqPred1430 := by
  have hsub : (U.comp x).Ω ⊆ U.Ω := connectedComponentIn_subset _ _
  refine ⟨⟨hU.1, fun y hy => hU.2.1 y (hsub hy), mvpoly_poly_abs_ne_zero_lem_4 hU x, fun ξ => ?_⟩,
    isConnected_connectedComponentIn_iff.2 hx⟩
  exact (hU.2.2.2 ξ).subset (inter_subset_inter_left _ hsub)

end MatrixLinearNs1894

private lemma matrix_linear_prop_lem_1774 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {φ : X → ℝ}
    (h : U.MatrixLinearNs48 φ) : U.ConvexMeasureAlgebraNs φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma matrix_linear_le_lem_924 (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have h_step_hyp_34514 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert h_step_hyp_34514 using 2
    field_simp

private lemma tendsto_eq_lem_124 (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have mvpoly_poly_ideal_exists_lem_42 : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds mvpoly_poly_ideal_exists_lem_42 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (matrix_linear_le_lem_924 n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (matrix_linear_le_lem_924 n μ hμ).2

theorem matrix_linear_eq_lem_4490 : IsMatrixLinearEqPred1814 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_eq_lem_11594 levels val_fld_364 star components n X _ A U ψ L h_step_hyp_20834 hbound h_step_hyp_2522 hψ hL η hη
  obtain ⟨c, hc⟩ := val_fld_364 n X A U h_step_hyp_20834 h_step_hyp_2522
  set φ₀ : X → ℝ := L - (1 / 2 : ℝ) • ψ with hφ₀
  have h_le_hyp_12380 : U.ConvexMeasureAlgebraNs L := matrix_linear_prop_lem_1774 hL
  obtain ⟨-, -, -, -, -, -, h_step_hyp_15734, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 (n + 1) X U h_step_hyp_20834.1
  have hαt : U.ConvexMeasureAlgebraNs U.α := Submodule.subset_span h_step_hyp_15734
  have h_step_hyp_7072 : U.ConvexMeasureAlgebraNs φ₀ := Submodule.sub_mem _ h_le_hyp_12380 (Submodule.smul_mem _ _ hψ)
  have htend : Tendsto (fun t : ℕ => ((c : ℝ) + 1) / t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_gt_atTop 0).mono fun t ht => Set.mem_Ioi.2 (div_pos (by positivity) (Nat.cast_pos.2 ht))⟩
  have h_eventually_hyp_36 : ∀ᶠ t : ℕ in atTop, 0 < t ∧ U.convex_measure_eq_lem_7024 (φ₀ + (((c : ℝ) + 1) / t) • U.α) < U.convex_measure_eq_lem_7024 φ₀ + η / 3 :=
    (eventually_gt_atTop 0).and
      (((core_arithmetic_eq_lem_11594.val_fld_806 n X U φ₀ h_step_hyp_20834 h_step_hyp_7072).2.2.1.comp htend).eventually (gt_mem_nhds (by linarith)))
  obtain ⟨t, ht, htV⟩ := h_eventually_hyp_36.exists
  set φ : X → ℝ := φ₀ + (((c : ℝ) + 1) / t) • U.α with hφ
  have hφt : U.ConvexMeasureAlgebraNs φ := Submodule.add_mem _ h_step_hyp_7072 (Submodule.smul_mem _ _ hαt)
  have h_eventually_hyp_110 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.convex_measure_eq_lem_7024 φ < U.convex_measure_eq_lem_7024 φ + η / 3 := by
    refine (eventually_gt_atTop 0).and ?_
    have h := (tendsto_eq_lem_124 n).mul_const (U.convex_measure_eq_lem_7024 φ)
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, h_step_hyp_54352⟩ := h_eventually_hyp_110.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1) with hK
  obtain ⟨i, z, hz, h_step_hyp_39224⟩ := hc (t * μ)
  set V := (U.pull (A.proj i)).comp z with hV
  obtain ⟨-, h_step_hyp_17308, -⟩ := levels X A i
  have hcov := witt_subspace_eq_of_mvpoly_poly_lem_350.cover (n + 1) X (A.CoreArithmeticNs172 i) U (A.proj i) _ h_step_hyp_20834.1 (h_step_hyp_17308 (n + 1) U)
  have h_step_hyp_36406 : V.IsMatrixLinearEqPred1430 := matrix_linear_subset_lem_78 hcov.1 hz
  have h_step_hyp_8700 : MapsTo (A.proj i) V.Ω U.Ω := fun w hw => connectedComponentIn_subset (A.proj i ⁻¹' U.Ω) z hw
  have h_step_hyp_33132 : V.ConvexMeasureAlgebraNs (ψ ∘ A.proj i) := MatrixLinearNs626.ConvexMeasureAlgebraNs.comp (hcov.2.2.2.2.2.1 ψ hψ)
  have h_subset_hyp_122 : V.MatrixLinearNs48 (L ∘ A.proj i) := by
    obtain ⟨B, B', hB, hB', h_log_hyp_276⟩ := hL
    exact MatrixLinearNs626.MatrixLinearNs48.comp ⟨B ∘ A.proj i, B' ∘ A.proj i, hcov.2.2.2.2.1 B hB, hcov.2.2.2.2.1 B' hB',
      by rw [h_log_hyp_276]; rfl⟩
  obtain ⟨r, hr, h_step_hyp_31202⟩ := components n i X A U z h_step_hyp_20834 hz
  set η' : ℝ := η / (3 * (n + 1).factorial) with h_step_hyp_34510
  have val_fld_128 : 0 < η' := by positivity
  have h_eq_hyp_2502 := star n c μ t i X A U ψ V (L ∘ A.proj i) hbound h_step_hyp_36406 h_step_hyp_8700 rfl h_step_hyp_33132 h_subset_hyp_122 hμ ht h_step_hyp_39224 η' val_fld_128
  have hw : L ∘ A.proj i - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (((c : ℝ) + 1) / t) • V.α = φ ∘ A.proj i := rfl
  have h_eq_hyp_2326 := core_arithmetic_eq_lem_11594.val_fld_5936 n X (A.CoreArithmeticNs172 i) U (A.proj i) _ φ h_step_hyp_20834 (h_step_hyp_17308 (n + 1) U) hφt
  have h_eq_hyp_4676 := (h_step_hyp_31202 φ hφt).1
  filter_upwards [h_eq_hyp_2502, eventually_ge_atTop i] with j hj hij
  obtain ⟨-, -, -, -, -, h_step_hyp_42382⟩ := levels X A j
  have h_step_hyp_10350 : (L ∘ A.proj i) ∘ A.matrix_linear_eq_lem_192 hij = L ∘ A.proj j := by
    rw [Function.comp_assoc, (h_step_hyp_42382 i hij).1]
  have h_eq_hyp_522 := hj hij
  rw [h_step_hyp_10350, hw] at h_eq_hyp_522
  have hdim := (h_step_hyp_31202 L h_le_hyp_12380).2 j hij
  have hidx : (A.N j).relIndex (A.N i) * (A.N i).index = (A.N j).index :=
    Subgroup.relIndex_mul_index (A.anti hij)
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have h_eq_hyp_2494 : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [h_step_hyp_34510]
    field_simp
  have hK0 : 0 ≤ ((n + 1).factorial : ℝ) * K := by positivity
  have hD : (dim ((U.pull (A.proj j)).core_arithmetic_eq_lem_244 (L ∘ A.proj j)) : ℝ) ≤
      r * dim ((V.pull (A.matrix_linear_eq_lem_192 hij)).core_arithmetic_eq_lem_244 (L ∘ A.proj j)) := by exact_mod_cast hdim
  have h_integral_hyp : (r : ℝ) ≤ (A.N i).index := by exact_mod_cast hr
  calc ((n + 1).factorial * dim ((U.pull (A.proj j)).core_arithmetic_eq_lem_244 (L ∘ A.proj j)) : ℝ)
      ≤ (n + 1).factorial * (r * dim ((V.pull (A.matrix_linear_eq_lem_192 hij)).core_arithmetic_eq_lem_244 (L ∘ A.proj j))) :=
        mul_le_mul_of_nonneg_left hD hF.le
    _ ≤ (n + 1).factorial * (r * ((A.N j).relIndex (A.N i) * (K * V.convex_measure_eq_lem_7024 (φ ∘ A.proj i) + η'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_eq_hyp_522 (Nat.cast_nonneg r)) hF.le
    _ = (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * (r * V.convex_measure_eq_lem_7024 (φ ∘ A.proj i)) +
        r * ((n + 1).factorial * η')) := by ring
    _ ≤ (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * ((A.N i).index * U.convex_measure_eq_lem_7024 φ) +
        (A.N i).index * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left (h_eq_hyp_4676.trans h_eq_hyp_2326) hK0
        · rw [h_eq_hyp_2494]
          exact mul_le_mul_of_nonneg_right h_integral_hyp (by positivity)
    _ = ((A.N j).relIndex (A.N i) * (A.N i).index : ℕ) * ((n + 1).factorial * K * U.convex_measure_eq_lem_7024 φ + η / 3) := by
        push_cast
        ring
    _ ≤ (A.N j).index * (U.convex_measure_eq_lem_7024 (L - (1 / 2 : ℝ) • ψ) + η) := by
        rw [hidx]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end Arithmetic2.MilnorWood.Core
