import Proofs.MvPolynomial.MvpolyMatrixDet28
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex
open Matrix hiding vec
open scoped ContDiff
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_7188
variable {n : ℕ} {Y Z Y₀ Z₀ : AuxNs6851 n}

theorem aux_iff_lem_1126 {Φ : Z₀.M ≃ₜ Z.M} {c : AuxStruct121 n Z.M} {x : Z₀.M} : x ∈ (aux_decl_16 Φ c).source ↔ Φ x ∈ c.source := by
  simp [aux_decl_16]
theorem aux_eq_lem_4282 (Φ : Z₀.M ≃ₜ Z.M) (c : AuxStruct121 n Z.M) (x : Z₀.M) : aux_decl_16 Φ c x = c (Φ x) := rfl
theorem up {π : Y.M → Z.M} {π₀ : Y₀.M → Z₀.M} {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} (h : ∀ y, π (Ψ y) = Φ (π₀ y))
    {c' : AuxStruct121 n Y.M} {c : AuxStruct121 n Z.M} (u : aux_sym_10408 π c' c) : aux_sym_10408 π₀ (aux_decl_16 Ψ c') (aux_decl_16 Φ c) := fun y hy => by
  have := u _ (aux_iff_lem_1126.1 hy)
  rw [h] at this
  exact ⟨aux_iff_lem_1126.2 this.1, this.2⟩
theorem eq_of_complex_lem_764 (C : AuxNs6112) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (aux_sym_3836 : AuxNs151 a Z Γ Y π Ω)
    {c' : AuxStruct121 n Y.M} {c : AuxStruct121 n Z.M} (u : aux_sym_10408 π c' c) {z : E n} (hz : z ∈ c'.target) : auxDef_9352 Y.g c' z = auxDef_9352 Z.g c z := by
  obtain ⟨-, e, t, -⟩ := ((C n a Z Γ Y π Ω aux_sym_3836).2.2.2.1 c' c u).2.1 z hz
  unfold auxDef_9352
  rw [aux_sym_3836.g, e, t]
theorem aux_sym_3103 (C : AuxNs6112) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (aux_sym_3836 : AuxNs151 a Z Γ Y π Ω)
    {c' : AuxStruct121 n Y.M} {c : AuxStruct121 n Z.M} (u : aux_sym_10408 π c' c) {y : Y.M} (hy : y ∈ c'.source) {θ : E n → Fin n → ℂ}
    (p : complexEventuallyNhdsDef_26 (auxDef_9352 Z.g c) θ (c (π y))) : complexEventuallyNhdsDef_26 (auxDef_9352 Y.g c') θ (c' y) := by
  rw [← (u y hy).2] at p
  unfold complexEventuallyNhdsDef_26 at p ⊢
  filter_upwards [p, c'.open_target.mem_nhds (c'.map_source hy)] with z aux_sym_874 hz
  rw [eq_of_complex_lem_764 C aux_sym_3836 u hz]
  exact aux_sym_874

theorem aux_sym_10934 (C : AuxNs6112) : auxDef_10383 := by
  intro n a Z Γ Y π Ω aux_sym_3836 Z₀ Γ₀ Y₀ π₀ Ω₀ Φ Ψ h_step_8759 h
  obtain ⟨-, -, ex, L, -⟩ := C n a Z Γ Y π Ω aux_sym_3836
  obtain ⟨-, -, h_step_3910, L₀, -⟩ := C n a Z₀ Γ₀ Y₀ π₀ Ω₀ h_step_8759
  refine ⟨fun b z => (L₀ _ _ (up h (aux_sym_3836.aux_sym_7565 z))).1 (b (π z)), fun ⟨η, hη⟩ => ⟨η ∘ π₀, fun y => ?_⟩, fun μ μ₀ l y => ?_⟩
  · obtain ⟨c₀, c, aux_sym_10320, θ, ψ, h₀, h₁, m₀, m₁, p₀, p₁, ev⟩ := hη (π₀ y)
    rw [← h] at m₁ p₁
    obtain ⟨h_step_49064, n₀, u₀⟩ := h_step_3910 c₀ y m₀
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) m₁
    refine ⟨h_step_49064, c', aux_sym_10320, θ, ψ, (L₀ _ _ u₀).1 h₀, (L _ _ u₁).1 h₁, n₀, n₁, aux_sym_3103 C h_step_8759 u₀ n₀ p₀, aux_sym_3103 C aux_sym_3836 u₁ n₁ p₁, ?_⟩
    rw [← (u₀ y n₀).2] at ev
    have nb := h_step_49064.open_target.mem_nhds (h_step_49064.map_source n₀)
    have t : Tendsto (fun z => Ψ (h_step_49064.symm z)) (𝓝 (h_step_49064 y)) (𝓝 (Ψ y)) :=
      (Ψ.continuous.tendsto y).comp (h_step_49064.tendsto_symm n₀)
    have e : (aux_decl_16 Ψ c' ∘ h_step_49064.symm) =ᶠ[𝓝 (h_step_49064 y)] (aux_decl_16 Φ c ∘ c₀.symm) := by
      filter_upwards [nb, t.eventually (c'.open_source.mem_nhds n₁)] with z hz hz'
      change c' (Ψ (h_step_49064.symm z)) = c (Φ (c₀.symm z))
      rw [(u₁ _ hz').2, h, ((L₀ _ _ u₀).2.1 z hz).2.1]
    filter_upwards [ev, nb, e.eventuallyEq_nhds] with z ⟨s, q⟩ hz aux_sym_3994
    obtain ⟨-, e1, e2, -⟩ := (L₀ _ _ u₀).2.1 z hz
    have aux_sym_7858 : complexDef_633 (η ∘ π₀) h_step_49064 z = complexDef_633 η c₀ z := by
      unfold complexDef_633
      rw [Function.comp_apply, e1, e2]
    have aux_sym_755 : c' (Ψ (h_step_49064.symm z)) = c (Φ (c₀.symm z)) := aux_sym_3994.self_of_nhds
    have aux_sym_6595 : aux_sym_79 h_step_49064 (aux_decl_16 Ψ c') z = aux_sym_79 c₀ (aux_decl_16 Φ c) z := aux_sym_3994.fderiv_eq
    rw [aux_sym_7858, aux_sym_755, aux_sym_6595]
    exact ⟨s, q⟩
  · obtain ⟨c, W, l₁, l₀⟩ := l (π₀ y)
    rw [← h] at l₁
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) l₁.2.1
    exact ⟨c', W, (L _ _ u₁).2.2 μ W _ n₁ l₁, (L₀ _ _ (up h u₁)).2.2 μ₀ W y (aux_iff_lem_1126.2 n₁) l₀⟩
end aux_sym_7188

theorem aux_lem_26617 : AuxStruct12 → AuxNs6112 → auxDef_10383 := fun _ C => aux_sym_7188.aux_sym_10934 C

end aux_sym_7646.aux_sym_8701
