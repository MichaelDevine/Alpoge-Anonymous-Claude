import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140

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

private theorem core_arithmetic_not_lem_20 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}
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

theorem abs_eq_lem_446 : IsCoreArithmeticEqPred950 := by
  intro val_fld_3782 val_fld_2444 val_fld_3490 val_fld_1884 val_fld_476 val_fld_1012 n k d X _ U y ψ θ hk abs_exists_lem_270 h_step_hyp_61992 hy h_step_hyp_58940
    h_eq_hyp_3838
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨coreArithmeticDef_2764 X, fun σ _ hσ _ => (core_arithmetic_not_lem_20 hempty σ hσ).elim,
      fun σ _ hσ _ => (core_arithmetic_not_lem_20 hempty σ hσ).elim⟩
  choose ε hε using fun u => val_fld_3490 k d (val_fld_3782 (d + 2)).some (val_fld_2444 k (d + 2) hk).some u hk
  let Q : ArtinGaloisNs206 k (d + 2) := ⟨(val_fld_3782 (d + 2)).some, (val_fld_2444 k (d + 2) hk).some, ε, hε, hk, abs_exists_lem_270⟩
  let core_arithmetic_eq_lem_7248 : X → CoreArithmeticNs3170 k (d + 2) := fun x => ⟨y x, h_step_hyp_58940 x⟩
  have h_cont_hyp_262 : Continuous core_arithmetic_eq_lem_7248 := hy.subtype_mk _
  obtain ⟨A, Ω, h_mem_hyp_560, h_mem_hyp_2456⟩ := val_fld_476 k d Q (core_arithmetic_eq_lem_7248 x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ core_arithmetic_eq_lem_7248 ⁻¹' Ω := h_step_hyp_61992.subset_isClopen (h_mem_hyp_2456.1.preimage h_cont_hyp_262) ⟨x₀, hx₀, h_mem_hyp_560⟩
  have hmono := val_fld_1012 k d Q A Ω ⟨0, hk⟩ h_mem_hyp_2456
  obtain ⟨A', hA'⟩ := val_fld_1884 (CoreArithmeticNs3170 k (d + 2)) X A core_arithmetic_eq_lem_7248 h_cont_hyp_262
  have h_step_hyp_44144 : ∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (core_arithmetic_eq_lem_7248 ∘ σ) s ∧ (core_arithmetic_eq_lem_7248 ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨h_cont_hyp_262.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, absDef_164, hcusp, hψ, -⟩ := h_eq_hyp_3838 σ hσ
    rw [matrix_linear_eq_lem_11584 ha hψ]
    exact (hA' σ).1 _ (hmono (core_arithmetic_eq_lem_7248 ∘ σ) N e u (h_step_hyp_44144 σ hσ) absDef_164 hcusp).1
  · obtain ⟨N, e, u, absDef_164, hcusp, -, hθ⟩ := h_eq_hyp_3838 σ hσ
    have hiff : (e = 0 ∧ (u 0).PolynomialRingsNs74) ↔ a = 0 :=
      hθ.symm.trans ⟨fun h0 => matrix_linear_eq_lem_11584 ha h0, fun h => h ▸ ha⟩
    have analyticMatrixDef := (hA' σ).2 _ (hmono (core_arithmetic_eq_lem_7248 ∘ σ) N e u (h_step_hyp_44144 σ hσ) absDef_164 hcusp).2
    rwa [hiff] at analyticMatrixDef

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
