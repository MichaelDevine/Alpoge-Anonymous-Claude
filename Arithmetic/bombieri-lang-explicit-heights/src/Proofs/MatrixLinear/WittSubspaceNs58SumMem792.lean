module
public import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
theorem sum_mem_lem_792 {K : Type} [Field K] [CharZero K] {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K)
    (x : K) : (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem lin_indep_prop_lem_96 {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K) (D : Fin s → Derivation ℚ K K)
    (dual : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun E : Derivation ℚ K K => E (T j)) hg
  simp only [sum_mem_lem_792, Derivation.smul_apply, dual, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Derivation.zero_apply] at h
  exact h

theorem MatrixLinearNs598.matrix_linear_eq_lem_4904 (expansion : SumStruct56) {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) : X.IsSubmoduleMemPred18 X.D := by
  refine ⟨⟨X.vertical, lin_indep_prop_lem_96 X.T X.D X.dual⟩, fun a b => ?_⟩
  have h_sum_hyp_218 : MatrixLinearNs2526.TorusFourierNs6 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have h_step_hyp_14332 : ∀ x ∈ X.κ, ⁅X.D a, X.D b⁆ x = 0 := by
    intro x hx
    rw [Derivation.commutator_apply, X.vertical b x hx, X.vertical a x hx, map_zero, map_zero, sub_zero]
  rw [expansion X.K X.κ X.s X.T X.D X.basis h_sum_hyp_218 _ h_step_hyp_14332]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem matrix_linear_eq_lem_7102 : IsPolynomialRingsEqPred1058 := by
  intro core_arithmetic_eq_lem_3742 h_step_hyp_20356 generated expansion 𝒮
  refine ⟨fun y => ?_, fun X => MatrixLinearNs598.matrix_linear_eq_lem_4904 expansion X⟩
  obtain ⟨κ, hκ⟩ := h_step_hyp_20356 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 𝒮.tendsto
  obtain ⟨K, artinGaloisDef_710, IsTensorLiouvilleLePred, ι, κ', s, T, hmem, hfg, hbasis, hrange⟩ := generated 𝒮.𝔸.L κ y
  obtain ⟨D, h_step_hyp_23160, h_sum_hyp_218⟩ := core_arithmetic_eq_lem_3742 K κ' s T hbasis
  have h_closed_hyp_32 : ((κ : Set 𝒮.𝔸.L) ∪ (y : Set 𝒮.𝔸.L)) = {x | 𝒮.𝔸.ArtinGaloisNs60 x} ∪ (y : Set 𝒮.𝔸.L) := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, hκ]
  refine ⟨{ K := K, field := artinGaloisDef_710, charZero := IsTensorLiouvilleLePred, ι := ι, κ := κ'
            mem_iff := fun x => (hmem x).trans (hκ _)
            combinatorics_graph_eq_lem_462 := fun z hz => ?_
            fg := hfg, s := s, T := T, basis := hbasis, D := D, vertical := h_step_hyp_23160, dual := h_sum_hyp_218 }, ?_⟩
  · have hz' : z ∈ ι.fieldRange := by
      rw [hrange]
      exact Subfield.subset_closure (Or.inl ((hκ z).2 hz))
    exact RingHom.mem_fieldRange.1 hz'
  · show ι.fieldRange = _
    rw [hrange, h_closed_hyp_32]

end Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
