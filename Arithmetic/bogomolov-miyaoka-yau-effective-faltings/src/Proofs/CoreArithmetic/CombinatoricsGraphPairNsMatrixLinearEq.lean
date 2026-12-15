import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs

private theorem matrix_linear_eq_lem_11584 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a b : ℝ}
    (ha : IsLogNormAbsEventuallyPred σ φ a) (hb : IsLogNormAbsEventuallyPred σ φ b) : a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra hab
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have diff_on_diff_exists_lem_8 : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] 0) atBot := by
    have sumDef_264 : (fun s : ℂ => Real.log (‖s‖ ^ 2)) = fun s => 2 * Real.log ‖s‖ := by
      funext s
      rw [Real.log_pow]
      norm_num
    rw [sumDef_264]
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs, hs', polynomial_rings_eq_lem_5442⟩ :=
    (hc.and (hc'.and (diff_on_diff_exists_lem_8.eventually (eventually_le_atBot (-((c + c' + 1) / |a - b|)))))).exists
  have hcpos : 0 ≤ c := (abs_nonneg _).trans hs
  have h_le_hyp_2550 : 0 ≤ c' := (abs_nonneg _).trans hs'
  set L := Real.log (‖s‖ ^ 2)
  have hdiff : |(a - b) * L| ≤ c + c' := by
    have hsplit : (a - b) * L = (φ (σ s) - b * L) - (φ (σ s) - a * L) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul] at hdiff
  have hL : (c + c' + 1) / |a - b| ≤ |L| := by
    have := neg_abs_le L
    linarith
  rw [div_le_iff₀ hpos] at hL
  nlinarith

private theorem core_arithmetic_not_lem_20 {X : Type} [TopologicalSpace X] {m : ℕ} {U : MatrixLinearNs626 X m}
    (hU : U.Ω = ∅) (σ : ℂ → X) : ¬U.IsMvpolyPolyCoeffEqZeroPred2 σ := by
  intro hσ
  obtain ⟨s, -, hs⟩ := hσ.1.exists
  rw [hU] at hs
  exact hs

private theorem core_arithmetic_eq_lem_25508 {X : Type} [TopologicalSpace X] : IsCoveringMapOn (id : X → X) univ := by
  intro x _
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      (Homeomorph.setCongr (preimage_id)).trans (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

@[instance_reducible]
private def coreArithmeticDef_2512 (Z : Type) : MulAction Unit Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def coreArithmeticDef_2764 (X : Type) [TopologicalSpace X] : TowerConstants X where
  G := Unit
  Z := X
  act := coreArithmeticDef_2512 X
  π := id
  principal := by
    let := coreArithmeticDef_2512 X
    exact
      { covering := core_arithmetic_eq_lem_25508
        cont := fun _ => continuous_id
        inv := fun _ _ => rfl
        surj := fun x _ => ⟨x, rfl⟩
        trans := fun z z' _ h => ⟨(), h.symm, fun _ _ => rfl⟩ }
  N _ := ⊤
  residual := ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun g hg => (hg rfl).elim⟩
  anti _ _ _ := le_rfl
  free g _ _ _ := rfl
  T := Unit
  polynomial_rings_eq_of_mvpoly_poly_lem_238 := coreArithmeticDef_2512 Unit
  t₀ := ()
  c _ _ := 0
  val_fld_2056 := ⟨fun _ _ => by simp, fun _ _ _ => by simp [Order.coreArithmeticDef_2782], fun _ _ _ _ => by simp; positivity⟩
  matrix_eq_lem_1508 _ _ _ := rfl

theorem abs_eq_lem_366 : IsCoreArithmeticEqPred146 := by
  intro core_arithmetic_eq_lem_7248 val_fld_1718 val_fld_6720 val_fld_3834 m k d n X _ U y ψ θ hk abs_exists_lem_270 h_step_hyp_61992 hy h_step_hyp_58940 h_eq_hyp_3838
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨coreArithmeticDef_2764 X, fun σ _ hσ _ => (core_arithmetic_not_lem_20 hempty σ hσ).elim,
      fun σ _ hσ _ => (core_arithmetic_not_lem_20 hempty σ hσ).elim⟩
  let Q : LinearRecurrenceNs108 k d n := (val_fld_1718 k d n hk abs_exists_lem_270).some
  let coreArithmeticDef_826 : X → ConvexMeasureNs1206 k (d + 2) n := fun x => ⟨y x, h_step_hyp_58940 x⟩
  have h_step_hyp_23306 : Continuous coreArithmeticDef_826 := hy.subtype_mk _
  obtain ⟨A, Ω, h_mem_hyp_560, h_mem_hyp_2456⟩ := val_fld_6720 k d n Q (coreArithmeticDef_826 x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ coreArithmeticDef_826 ⁻¹' Ω := h_step_hyp_61992.subset_isClopen (h_mem_hyp_2456.1.preimage h_step_hyp_23306) ⟨x₀, hx₀, h_mem_hyp_560⟩
  have hmono := val_fld_3834 k d n Q A Ω ⟨0, hk⟩ h_mem_hyp_2456
  obtain ⟨A', hA'⟩ := core_arithmetic_eq_lem_7248.val_fld_1884 (ConvexMeasureNs1206 k (d + 2) n) X A coreArithmeticDef_826 h_step_hyp_23306
  have h_step_hyp_44144 : ∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (coreArithmeticDef_826 ∘ σ) s ∧ (coreArithmeticDef_826 ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨h_step_hyp_23306.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, absDef_164, hψ, -⟩ := (h_eq_hyp_3838 σ hσ).1
    rw [matrix_linear_eq_lem_11584 ha hψ]
    exact (hA' σ).1 _ (hmono (coreArithmeticDef_826 ∘ σ) N e u (h_step_hyp_44144 σ hσ) absDef_164).1
  · refine (hA' σ).2 (a = 0) ?_
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨N, u, absDef_164, hnormal⟩ := (h_eq_hyp_3838 σ hσ).2 ha
      have hiff : ((0 : ℤ) = 0 ∧ (u 0).PolynomialRingsNs74) = ((0 : ℝ) = 0) := propext ⟨fun _ => rfl, fun _ => ⟨rfl, hnormal⟩⟩
      have hbase := (hmono (coreArithmeticDef_826 ∘ σ) N 0 u (h_step_hyp_44144 σ hσ) absDef_164).2
      rwa [hiff] at hbase
    · obtain ⟨N, e, u, absDef_164, -, hθ⟩ := (h_eq_hyp_3838 σ hσ).1
      have hiff : (e = 0 ∧ (u 0).PolynomialRingsNs74) = (a = 0) :=
        propext ⟨fun h => matrix_linear_eq_lem_11584 ha (hθ h.1 h.2), fun h => (ha0 h).elim⟩
      have hbase := (hmono (coreArithmeticDef_826 ∘ σ) N e u (h_step_hyp_44144 σ hσ) absDef_164).2
      rwa [hiff] at hbase

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
