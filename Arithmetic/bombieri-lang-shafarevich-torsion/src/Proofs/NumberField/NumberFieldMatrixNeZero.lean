import Proofs.NumberField.NumberFieldPlaceMvpoly9

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField

private lemma ne_zero_of_matrix_lem_2 (hD : AuxNs277) {F ι : Type} [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (i : Fin n) : (aux_decl_115 M τ).2 i i ≠ 0 := by
  unfold aux_decl_115
  split_ifs with h
  · obtain ⟨Y, B, h_step_49671⟩ := hD F ι n M τ h
    have hs : AuxNs169 M τ (Classical.epsilon fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        AuxNs169 M τ p.1 p.2).1 (Classical.epsilon fun p : Matrix ι (Fin n) F ×
        Matrix (Fin n) (Fin n) F => AuxNs169 M τ p.1 p.2).2 :=
      Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        AuxNs169 M τ p.1 p.2) ⟨(Y, B), h_step_49671⟩
    intro h0
    have hi := hs.2.2.1 i
    rw [h0, zero_mul] at hi
    exact h i.succ hi.symm
  · simp

private lemma aux_ne_zero_lem_335 {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : aux_sym_3910 F s r)
    (b : Bool) : d.aux_sym_9852 b ≠ 0 := by
  have aux_sym_3318 : d.aux_sym_226 ≠ 0 := (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  cases b <;> simp [aux_sym_3910.aux_sym_9852, aux_sym_3318]

theorem aux_lem_3449 : auxDef_11224 := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_31185, -, -, -, -, hK, -⟩ := hP
  refine ⟨fun l => h_step_31185.ne_zero l, fun a => ⟨(hK.1 a).1, aux_ne_zero_lem_335 d a⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hC.2.2.1 j
  · intro f i
    exact ne_zero_of_matrix_lem_2 hD _ _ i

end aux_sym_5167.AuxNs1036
