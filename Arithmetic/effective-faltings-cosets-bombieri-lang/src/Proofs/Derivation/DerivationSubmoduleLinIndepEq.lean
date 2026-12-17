module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace24

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs370
theorem sum_eq_of_derivation_finset_lem_7 {K : Type} [Field K] [CharZero K] {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K)
    (x : K) : (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem lin_indep_lem_67 {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K) (D : Fin s → Derivation ℚ K K)
    (dual : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun E : Derivation ℚ K K => E (T j)) hg
  simp only [sum_eq_of_derivation_finset_lem_7, Derivation.smul_apply, dual, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Derivation.zero_apply] at h
  exact h

theorem AuxNs1544.aux_lem_11729 (expansion : intermediateFieldDerivationSumDef_2) {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) : X.derivationSubmoduleDef_10 X.D := by
  refine ⟨⟨X.vertical, lin_indep_lem_67 X.T X.D X.dual⟩, fun a b => ?_⟩
  have h_step_35907 : AuxNs5957.AuxNs1177 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have h_step_12634 : ∀ x ∈ X.κ, ⁅X.D a, X.D b⁆ x = 0 := by
    intro x hx
    rw [Derivation.commutator_apply, X.vertical b x hx, X.vertical a x hx, map_zero, map_zero, sub_zero]
  rw [expansion X.K X.κ X.s X.T X.D X.basis h_step_35907 _ h_step_12634]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem aux_lem_16598 : auxDef_9065 := by
  intro aux_sym_1777 h_step_18012 generated expansion 𝒮
  refine ⟨fun y => ?_, fun X => AuxNs1544.aux_lem_11729 expansion X⟩
  obtain ⟨κ, hκ⟩ := h_step_18012 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 𝒮.tendsto
  obtain ⟨K, aux_sym_4889, aux_sym_1123, ι, κ', s, T, hmem, hfg, hbasis, hrange⟩ := generated 𝒮.𝔸.L κ y
  obtain ⟨D, h_step_20501, h_step_35907⟩ := aux_sym_1777 K κ' s T hbasis
  have h_step_10179 : ((κ : Set 𝒮.𝔸.L) ∪ (y : Set 𝒮.𝔸.L)) = {x | 𝒮.𝔸.AuxNs296 x} ∪ (y : Set 𝒮.𝔸.L) := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, hκ]
  refine ⟨{ K := K, field := aux_sym_4889, charZero := aux_sym_1123, ι := ι, κ := κ'
            mem_iff := fun x => (hmem x).trans (hκ _)
            aux_sym_1139 := fun z hz => ?_
            fg := hfg, s := s, T := T, basis := hbasis, D := D, vertical := h_step_20501, dual := h_step_35907 }, ?_⟩
  · have hz' : z ∈ ι.fieldRange := by
      rw [hrange]
      exact Subfield.subset_closure (Or.inl ((hκ z).2 hz))
    exact RingHom.mem_fieldRange.1 hz'
  · show ι.fieldRange = _
    rw [hrange, h_step_10179]

end aux_sym_5167.V.aux_sym_6479.AuxNs370
