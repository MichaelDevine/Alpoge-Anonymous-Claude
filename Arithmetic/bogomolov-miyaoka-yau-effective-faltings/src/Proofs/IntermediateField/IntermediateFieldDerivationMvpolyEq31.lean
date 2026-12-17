import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone.AuxNs3759
open MvPolynomial Module aux_sym_5167.V.aux_sym_7037 AuxNs2938

private theorem sum_eq_of_derivation_lem_6 {K : Type} [Field K] [CharZero K] {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem aux_lem_33423 (hD : V.AuxNs5957.intermediateFieldDerivationDef_9) (hE : V.AuxNs5957.intermediateFieldDerivationDef_13)
    {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (hτ : IsTranscendenceBasis ℚ τ) :
    ∃ D : Basis (Fin n) K (Derivation ℚ K K), derivationDef_74 D τ := by
  have hτ' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) τ :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hτ
  obtain ⟨D, h_step_35436, h_step_35907⟩ := hD K ⊥ (Fin n) τ hτ'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun d : Derivation ℚ K K => d (τ j)) hc
    simpa [sum_eq_of_derivation_lem_6, h_step_35907] using this
  have aux_sym_2720 : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hd : d = ∑ i, d (τ i) • D i := by
      have h0 := hE K ⊥ K (Fin n) τ hτ' (d - ∑ i, d (τ i) • D i) ?_ ?_
      · exact sub_eq_zero.1 h0
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
        exact Derivation.map_algebraMap _ q
      · intro i
        simp [h_step_35907]
    rw [hd]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Basis.mk hli aux_sym_2720, fun i j => ?_⟩
  simp [Basis.mk_apply, h_step_35907]

end aux_sym_5167.aux_sym_7962.Cone.AuxNs3759
