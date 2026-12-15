import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2)

variable {n : ℕ}

private theorem cont_mem_of_convex_lem {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (Space2 n)} (hO : Convex ℝ O) {f : Space2 n → B}
    (hf : ContinuousOn f O) (matrix_eq_lem_1888 : MapsTo f O s) {h_step_hyp_11688 : Space2 n} (h₀ : h_step_hyp_11688 ∈ O) {e₀ : E} (he : p e₀ = f h_step_hyp_11688) :
    ∃ g : Space2 n → E, ContinuousOn g O ∧ g h_step_hyp_11688 = e₀ ∧ ∀ ζ ∈ O, p (g ζ) = f ζ := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨h_step_hyp_11688, h₀⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict f, hf.domRestrict⟩ (a₀ := ⟨h_step_hyp_11688, h₀⟩) he (fun a => matrix_eq_lem_1888 a.2)
  classical
  refine ⟨fun ζ => if h : ζ ∈ O then F ⟨ζ, h⟩ else e₀, ?_, by simp [h₀, hF₀], fun ζ hζ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    ext ⟨ζ, h⟩
    simp [h]
  · dsimp only
    split_ifs
    exact congrFun hF ⟨ζ, hζ⟩

private theorem polynomial_rings_prop_of_cont_convex_lem {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (Space2 n)} (hO : Convex ℝ O) {g₁ g₂ : Space2 n → E}
    (h₁ : ContinuousOn g₁ O) (h₂ : ContinuousOn g₂ O) (hs : ∀ ζ ∈ O, p (g₁ ζ) ∈ s)
    (hp₁₂ : ∀ ζ ∈ O, p (g₁ ζ) = p (g₂ ζ)) {ζ₁ : Space2 n} (hζ₁ : ζ₁ ∈ O) (h : g₁ ζ₁ = g₂ ζ₁) :
    EqOn g₁ g₂ O := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨ζ₁, hζ₁⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  have hf : ContinuousOn (fun ζ => p (g₁ ζ)) O := hp.continuousOn.comp h₁ (fun ζ hζ => hs ζ hζ)
  obtain ⟨F, -, hF⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict fun ζ => p (g₁ ζ), hf.domRestrict⟩ (a₀ := ⟨ζ₁, hζ₁⟩) (e₀ := g₁ ζ₁) rfl (fun a => hs a.1 a.2)
  have e₁ := hF ⟨O.domRestrict g₁, h₁.domRestrict⟩ ⟨rfl, rfl⟩
  have e₂ := hF ⟨O.domRestrict g₂, h₂.domRestrict⟩ ⟨h.symm, funext fun a => (hp₁₂ a.1 a.2).symm⟩
  intro ζ hζ
  exact congrArg (fun F : C(O, E) => F ⟨ζ, hζ⟩) (e₁.trans e₂.symm)

theorem polynomial_rings_eq_lem_4846 : IsConvexMeasureEqPred6 := by
  intro hconn n d e X X' _ _ V y π O ι Y h_step_hyp_11688 z₀ hcov hlift hO hconv h_exists_hyp_148 hY h_step_hyp_21248 h_norm_hyp_150 h_step_hyp_52592 hz₀
  obtain ⟨E, κ, hκ, h_log_hyp_244, hinj⟩ := hlift
  set O' := {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0}
  have h_eq_hyp_4800 : IsOpen O' := h_exists_hyp_148.1
  have h_subset_hyp_190 : O' ⊆ O := fun ζ h => h.1
  have hΔ : V.Δ ≠ 0 := fun h => h_step_hyp_52592 (by simp [h])
  have hpre : IsPreconnected O' := (hconn n O V.Δ hO hΔ).2.2 hconv
  have h₀' : h_step_hyp_11688 ∈ O' := ⟨h_norm_hyp_150, h_step_hyp_52592⟩
  have h_eq_hyp_5614 : ∀ ζ ∈ O', Y ζ = y (ι ζ) := fun ζ h => (h_step_hyp_21248 ζ h.1).2 h.2
  obtain ⟨Ŷ, h_step_hyp_19530, h_step_hyp_11844, h_step_hyp_26164⟩ := cont_mem_of_convex_lem E.covering hconv hY (fun ζ hζ => (h_step_hyp_21248 ζ hζ).1) h_norm_hyp_150
    (e₀ := κ z₀) (by rw [h_log_hyp_244, hz₀, h_eq_hyp_5614 h_step_hyp_11688 h₀'])
  have key : ∀ ζ₁ ∈ O', ∃ r > 0, ball ζ₁ r ⊆ O' ∧ ∀ ζ₂ ∈ ball ζ₁ r, ∀ z₂, π z₂ = ι ζ₂ → κ z₂ = Ŷ ζ₂ →
      ∃ σ : Space2 n → X', ContinuousOn σ (ball ζ₁ r) ∧ ∀ ζ ∈ ball ζ₁ r, π (σ ζ) = ι ζ ∧ κ (σ ζ) = Ŷ ζ := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, h_mem_hyp_3644⟩ := Metric.isOpen_iff.1 h_eq_hyp_4800 ζ₁ hζ₁
    refine ⟨r, hr, h_mem_hyp_3644, fun ζ₂ hζ₂ z₂ hπ hκ₂ => ?_⟩
    obtain ⟨σ, h_cont_hyp_160, h_lt_hyp_2044, hσ⟩ := cont_mem_of_convex_lem hcov.1 (convex_ball ζ₁ r) (h_exists_hyp_148.2.1.mono h_mem_hyp_3644)
      (fun ζ hζ => (h_exists_hyp_148.2.2 ζ (h_mem_hyp_3644 hζ)).1) hζ₂ hπ
    have heq : EqOn (fun ζ => κ (σ ζ)) Ŷ (ball ζ₁ r) := by
      refine polynomial_rings_prop_of_cont_convex_lem E.covering (convex_ball ζ₁ r) (hκ.comp_continuousOn h_cont_hyp_160)
        (h_step_hyp_19530.mono (h_mem_hyp_3644.trans h_subset_hyp_190)) (fun ζ hζ => ?_) (fun ζ hζ => ?_) hζ₂ (by simp [h_lt_hyp_2044, hκ₂])
      · rw [h_log_hyp_244, hσ ζ hζ, ← h_eq_hyp_5614 ζ (h_mem_hyp_3644 hζ)]
        exact (h_step_hyp_21248 ζ (h_subset_hyp_190 (h_mem_hyp_3644 hζ))).1
      · rw [h_log_hyp_244, hσ ζ hζ, h_step_hyp_26164 ζ (h_subset_hyp_190 (h_mem_hyp_3644 hζ)), h_eq_hyp_5614 ζ (h_mem_hyp_3644 hζ)]
    exact ⟨σ, h_cont_hyp_160, fun ζ hζ => ⟨hσ ζ hζ, heq hζ⟩⟩
  set S := {ζ | ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ}
  have h_finrank_le_hyp_142 : ∀ ζ₁ ∈ O', ∃ r > 0, (ball ζ₁ r ∩ S).Nonempty → ζ₁ ∈ interior S := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, -, hσ⟩ := key ζ₁ hζ₁
    refine ⟨r, hr, fun ⟨ζ₂, hζ₂, z₂, hπ, hκ₂⟩ => ?_⟩
    obtain ⟨σ, -, hσ'⟩ := hσ ζ₂ hζ₂ z₂ hπ hκ₂
    exact mem_interior.2 ⟨ball ζ₁ r, fun ζ hζ => ⟨σ ζ, hσ' ζ hζ⟩, isOpen_ball, mem_ball_self hr⟩
  have h_mem_hyp_3486 : O' ⊆ interior S := by
    refine hpre.subset_of_closure_inter_subset isOpen_interior ⟨h_step_hyp_11688, h₀', ?_⟩ ?_
    · obtain ⟨r, hr, h⟩ := h_finrank_le_hyp_142 h_step_hyp_11688 h₀'
      exact h ⟨h_step_hyp_11688, mem_ball_self hr, z₀, hz₀, h_step_hyp_11844.symm⟩
    · rintro ζ ⟨polynomial_rings_eq_lem_148, hζ⟩
      obtain ⟨r, hr, h⟩ := h_finrank_le_hyp_142 ζ hζ
      obtain ⟨ζ₂, h_step_hyp_4610, hζ₂⟩ := Metric.mem_closure_iff.1 polynomial_rings_eq_lem_148 r hr
      exact h ⟨ζ₂, by rw [mem_ball, dist_comm]; exact hζ₂, interior_subset h_step_hyp_4610⟩
  have hS : ∀ ζ ∈ O', ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ := fun ζ h => (interior_subset : interior S ⊆ S) (h_mem_hyp_3486 h)
  have huniq : ∀ ζ z z', π z = ι ζ → κ z = Ŷ ζ → π z' = ι ζ → κ z' = Ŷ ζ → z = z' :=
    fun ζ z z' h₁ h₂ h₁' h₂' => hinj (Prod.ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm))
  classical
  let τ : Space2 n → X' := fun ζ => if h : ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ then h.choose else z₀
  have hτ : ∀ ζ ∈ O', π (τ ζ) = ι ζ ∧ κ (τ ζ) = Ŷ ζ := fun ζ h => by
    simp only [τ]
    split_ifs with hh
    · exact hh.choose_spec
    · exact absurd (hS ζ h) hh
  have h_eq_hyp_2388 : ContinuousOn τ O' := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, h_mem_hyp_3644, hσ⟩ := key ζ₁ hζ₁
    obtain ⟨σ, h_cont_hyp_160, hσ'⟩ := hσ ζ₁ (mem_ball_self hr) (τ ζ₁) (hτ ζ₁ hζ₁).1 (hτ ζ₁ hζ₁).2
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : σ =ᶠ[𝓝 ζ₁] τ := by
      filter_upwards [ball_mem_nhds ζ₁ hr] with ζ hζ
      exact huniq ζ _ _ (hσ' ζ hζ).1 (hσ' ζ hζ).2 (hτ ζ (h_mem_hyp_3644 hζ)).1 (hτ ζ (h_mem_hyp_3644 hζ)).2
    exact ((h_cont_hyp_160.continuousAt (ball_mem_nhds ζ₁ hr)).congr matrix_linear_eq_of_mvpoly_poly_lem_12).continuousWithinAt
  refine ⟨τ, ⟨h_eq_hyp_4800, h_eq_hyp_2388, fun ξ hξ => ?_⟩, ?_, fun ζ hζ₁ hζ₂ => (hτ ζ ⟨hζ₁, hζ₂⟩).1⟩
  · have h_eq_hyp_7734 := (hτ ξ hξ).1
    refine ⟨?_, ?_⟩
    · show π (τ ξ) ∈ V.Ω
      rw [h_eq_hyp_7734]
      exact (h_exists_hyp_148.2.2 ξ hξ).1
    · show V.p (π (τ ξ)) = ξ
      rw [h_eq_hyp_7734]
      exact (h_exists_hyp_148.2.2 ξ hξ).2
  · exact huniq h_step_hyp_11688 _ _ (hτ h_step_hyp_11688 h₀').1 (hτ h_step_hyp_11688 h₀').2 hz₀ h_step_hyp_11844.symm

end Arithmetic2.MilnorWood.MatrixLinearNs110
