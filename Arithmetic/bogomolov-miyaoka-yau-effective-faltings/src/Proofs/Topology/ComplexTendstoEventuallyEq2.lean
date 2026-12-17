import Proofs.General.AuxDefs29

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449

private theorem aux_eq_lem_13673 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a b : ℝ}
    (ha : complexEventuallyNhdsDef_13 σ φ a) (hb : complexEventuallyNhdsDef_13 σ φ b) : a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra hab
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have aux_sym_5417 : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] 0) atBot := by
    have aux_sym_4336 : (fun s : ℂ => Real.log (‖s‖ ^ 2)) = fun s => 2 * Real.log ‖s‖ := by
      funext s
      rw [Real.log_pow]
      norm_num
    rw [aux_sym_4336]
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs, hs', aux_sym_8119⟩ :=
    (hc.and (hc'.and (aux_sym_5417.eventually (eventually_le_atBot (-((c + c' + 1) / |a - b|)))))).exists
  have hcpos : 0 ≤ c := (abs_nonneg _).trans hs
  have h_step_9338 : 0 ≤ c' := (abs_nonneg _).trans hs'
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

private theorem of_complex_lem_616 {X : Type} [TopologicalSpace X] {m : ℕ} {U : aux_sym_2191 X m}
    (hU : U.Ω = ∅) (σ : ℂ → X) : ¬U.auxDef_9398 σ := by
  intro hσ
  obtain ⟨s, -, hs⟩ := hσ.1.exists
  rw [hU] at hs
  exact hs

private theorem aux_lem_33088 {X : Type} [TopologicalSpace X] : IsCoveringMapOn (id : X → X) univ := by
  intro x _
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      (Homeomorph.setCongr (preimage_id)).trans (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

@[instance_reducible]
private def auxDef_12207 (Z : Type) : MulAction Unit Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def auxDef_13409 (X : Type) [TopologicalSpace X] : AuxStruct14 X where
  G := Unit
  Z := X
  act := auxDef_12207 X
  π := id
  principal := by
    let := auxDef_12207 X
    exact
      { covering := aux_lem_33088
        cont := fun _ => continuous_id
        inv := fun _ _ => rfl
        surj := fun x _ => ⟨x, rfl⟩
        trans := fun z z' _ h => ⟨(), h.symm, fun _ _ => rfl⟩ }
  N _ := ⊤
  residual := ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun g hg => (hg rfl).elim⟩
  anti _ _ _ := le_rfl
  free g _ _ _ := rfl
  T := Unit
  aux_sym_2198 := auxDef_12207 Unit
  t₀ := ()
  c _ _ := 0
  fld_912 := ⟨fun _ _ => by simp, fun _ _ _ => by simp [Order.aux_sym_10413], fun _ _ _ _ => by simp; positivity⟩
  aux_sym_5559 _ _ _ := rfl

theorem aux_lem_7327 : auxDef_847 := by
  intro aux_sym_3265 aux_sym_3012 aux_sym_10953 aux_sym_6398 m k d n X _ U y ψ θ hk aux_sym_5302 h_step_54887 hy h_step_52168 h_step_21725
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨auxDef_13409 X, fun σ _ hσ _ => (of_complex_lem_616 hempty σ hσ).elim,
      fun σ _ hσ _ => (of_complex_lem_616 hempty σ hσ).elim⟩
  let Q : AuxNs4706 k d n := (aux_sym_3012 k d n hk aux_sym_5302).some
  let aux_sym_3124 : X → AuxNs3805 k (d + 2) n := fun x => ⟨y x, h_step_52168 x⟩
  have h_step_20624 : Continuous aux_sym_3124 := hy.subtype_mk _
  obtain ⟨A, Ω, h_step_6873, h_step_31698⟩ := aux_sym_10953 k d n Q (aux_sym_3124 x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ aux_sym_3124 ⁻¹' Ω := h_step_54887.subset_isClopen (h_step_31698.1.preimage h_step_20624) ⟨x₀, hx₀, h_step_6873⟩
  have hmono := aux_sym_6398 k d n Q A Ω ⟨0, hk⟩ h_step_31698
  obtain ⟨A', hA'⟩ := aux_sym_3265.aux_sym_3278 (AuxNs3805 k (d + 2) n) X A aux_sym_3124 h_step_20624
  have h_step_38998 : ∀ σ, U.auxDef_9398 σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (aux_sym_3124 ∘ σ) s ∧ (aux_sym_3124 ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨h_step_20624.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, aux_sym_3024, hψ, -⟩ := (h_step_21725 σ hσ).1
    rw [aux_eq_lem_13673 ha hψ]
    exact (hA' σ).1 _ (hmono (aux_sym_3124 ∘ σ) N e u (h_step_38998 σ hσ) aux_sym_3024).1
  · refine (hA' σ).2 (a = 0) ?_
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨N, u, aux_sym_3024, hnormal⟩ := (h_step_21725 σ hσ).2 ha
      have hiff : ((0 : ℤ) = 0 ∧ (u 0).AuxNs285) = ((0 : ℝ) = 0) := propext ⟨fun _ => rfl, fun _ => ⟨rfl, hnormal⟩⟩
      have hbase := (hmono (aux_sym_3124 ∘ σ) N 0 u (h_step_38998 σ hσ) aux_sym_3024).2
      rwa [hiff] at hbase
    · obtain ⟨N, e, u, aux_sym_3024, -, hθ⟩ := (h_step_21725 σ hσ).1
      have hiff : (e = 0 ∧ (u 0).AuxNs285) = (a = 0) :=
        propext ⟨fun h => aux_eq_lem_13673 ha (hθ h.1 h.2), fun h => (ha0 h).elim⟩
      have hbase := (hmono (aux_sym_3124 ∘ σ) N e u (h_step_38998 σ hσ) aux_sym_3024).2
      rwa [hiff] at hbase

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
