import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleLe

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.SubmoduleFinsetNs.C
open Set MvPowerSeries aux_sym_9017
theorem aux_sym_7325 (aux_sym_8814 : aux_sym_9017.auxDef_11301) : AuxNs2186.C.auxDef_8112 := by
  intro k K _ _ _ _ fg σ _ _ f D aux_sym_4243 N V θ aux_sym_517 h
  obtain ⟨⟨τ, ty⟩, e⟩ := aux_sym_8814.1 k K fg σ f D aux_sym_4243
  generalize hU : Submodule.span k (insert 1 (range f)) = U at h
  have x : ∀ i, (X i : MvPowerSeries σ K) ∈ aux_sym_4509 τ (U : Set K) := fun i => by
    have := AuxNs5970.aux_mem_lem_1439 (τ := τ) (S := (U : Set K)) (u := ![1, f i]) (Fin.forall_fin_two.2 ⟨hU.le (Submodule.subset_span (.inl rfl)), hU.le (Submodule.subset_span (.inr ⟨i, rfl⟩))⟩) ![f i, -1]
    simpa [aux_decl_349, e τ ty] using this
  have p : ∀ s : Finset σ, (∏ i ∈ s, X i : MvPowerSeries σ K) ∈ aux_sym_4509 τ ((U ^ s.card :) : Set K) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact AuxNs5970.aux_lem_21709 (AuxNs5970.aux_mem_lem_2103 U.zero_mem) 0
    | insert i s n ih =>
      rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, _root_.pow_succ, _root_.mul_comm (X i)]
      exact AuxNs5970.aux_lem_12812 ih (x i)
  have q := AuxNs5970.aux_lem_21709 (p Finset.univ) N
  rw [← _root_.pow_mul, ← Finset.prod_pow] at q
  simp only [X_pow_eq, prod_monomial, Finset.prod_const_one] at q
  obtain ⟨n, u, c, m, q⟩ := q
  have r : aux_decl_349 τ (fun j => θ * u j) c = C θ * monomial (∑ i, Finsupp.single i N) 1 := by
    rw [q]
    simp only [aux_decl_349, _root_.map_mul, Finset.mul_sum, _root_.mul_assoc]
  refine ⟨σ, inferInstance, inferInstance, f, D, τ, fun _ => 1, ∑ i, Finsupp.single i N, ty, fun i => ⟨one_pos, by simp [Finsupp.single_apply]⟩, aux_decl_349 τ (fun j => θ * u j) c, AuxNs5970.aux_mem_lem_1439 (fun j => h _ (m ⟨j, rfl⟩)) c, ?_, fun γ n z => (z ?_).elim⟩
  · rwa [r, coeff_C_mul, coeff_monomial_same, _root_.mul_one]
  · rw [r, coeff_C_mul, coeff_monomial_ne n, mul_zero]
end AuxNs2186.SubmoduleFinsetNs.C
