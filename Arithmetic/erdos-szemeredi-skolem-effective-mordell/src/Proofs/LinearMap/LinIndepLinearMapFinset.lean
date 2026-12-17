module
public import Proofs.Derivation.DerivationMvpolyMatrix54

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open aux_sym_2482

theorem aux_lem_827 : auxDef_6239 := by
  intro hΨ h_step_19501 p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ 𝒟 μ ε δ₀ δ h_step_16134 ϖ y t e β
    ⟨ω, hω⟩ h₀ hs hε he hdiff
  obtain ⟨Ψ, h_step_49974, h_step_39156⟩ := hΨ p g n n' ι B S R K 𝒟
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin g → (L → A) →ₗ[A] A, ∀ b x, Λ b x = ∑ l, x l * e (Ψ b (ω l)) :=
    ⟨fun b =>
      { toFun := fun x => ∑ l, x l * e (Ψ b (ω l))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have aux_sym_1515 : ∀ b η, Λ b (μ.aux_sym_77 y η) = e (Ψ b η) := by
    intro b η
    conv_rhs => rw [hω η, map_sum, map_sum]
    simp [hΛ, aux_sym_5061.aux_sym_77, Algebra.smul_def, he]
  have hu : ∀ a b, Λ b (μ.aux_sym_77 y (h_step_16134 a) + ∑ s, t s • μ.aux_sym_77 y (ϖ s a)) =
      if a = b then y ε else 0 := by
    intro a b
    simp [map_sum, aux_sym_1515, h_step_39156 _ _ _ h₀, h_step_39156 _ _ _ (hs _), he, apply_ite y]
  have hd : ∀ b j, Λ b (μ.aux_sym_77 y (𝒟.linearMapDef_2 (μ.func (β j)))) = 0 := by
    intro b j
    rw [aux_sym_1515, h_step_49974, map_zero]
  have hli : LinearIndependent A (Sum.elim
      (fun a => μ.aux_sym_77 y (h_step_16134 a) + ∑ s, t s • μ.aux_sym_77 y (ϖ s a))
      fun j => μ.aux_sym_77 y (𝒟.linearMapDef_2 (μ.func (β j)))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hl : ∀ a, c (.inl a) = 0 := fun b => by
      have h := congrArg (Λ b) hc
      rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at h
      simp only [Sum.elim_inl, Sum.elim_inr, map_smul, hu, hd, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero,
        map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hε
    have hr := Fintype.linearIndependent_iff.mp hdiff (fun j => c (.inr j))
      (by simpa [Fintype.sum_sum_type, hl] using hc)
    rintro (a | j)
    exacts [hl a, hr j]
  obtain ⟨γ, hγ⟩ := h_step_19501 A (Fin g ⊕ Fin r) L _ hli
  exact ⟨γ, by rwa [aux_sym_5061.mvpoly_eval_of_ring_hom_lem]⟩

end aux_sym_5167.aux_sym_6953.AuxNs60
