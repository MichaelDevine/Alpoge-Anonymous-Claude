import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.Valuation.ValuationDerivationMvpolyNeZero3
set_option autoImplicit false

namespace AuxNs2186.AuxNs1420
open Set

theorem aux_sym_6853 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_1508 : aux_sym_9017.auxDef_13631) : AuxNs2186.auxDef_3328 := by
  intro k K _ _ _ _ fg σ _ _ _ _ _ ι _ ξ top J Δ O u i aux_sym_783 tb mem v1 aux_sym_6357 hu
  obtain ⟨D, aux_sym_9992, -⟩ := (aux_sym_7649 k K fg σ _ tb).1
  obtain ⟨⟨aux_sym_3308, aux_sym_7136⟩, -, -, aux_sym_2698, -⟩ := aux_sym_1466 k K fg σ O u i aux_sym_6357
  obtain ⟨π, un, fac⟩ := aux_sym_3790 O
  have d' := aux_sym_2698 π un
  obtain ⟨E, aux_sym_9634, -⟩ := (aux_sym_7649 k K fg σ _ d'.1).1
  have aux_sym_4428 : ∀ δ : Derivation k K K, δ π ∈ O → (∀ j ≠ i, δ (u j) ∈ O) → ∀ a ∈ O, δ a ∈ O := fun δ h h' a m => by
    refine aux_sym_1508 k K fg σ O _ i (δ.restrictScalars ℤ) d' (by rwa [Function.update_self]) ?_ a trivial m
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) -
    · show δ _ ∈ O
      rw [δ.map_algebraMap]
      exact zero_mem O
    · show δ _ ∈ O
      rcases eq_or_ne j i with rfl | n
      · rwa [Function.update_self]
      · rw [Function.update_of_ne n]
        exact h' j n
  have aux_sym_10280 : E i π = 1 := by simpa using aux_sym_9634.dual i i
  have aux_sym_5432 : ∀ j ≠ i, E i (u j) = 0 := fun j n => by simpa [n, n.symm] using aux_sym_9634.dual i j
  have aux_sym_10271 : ∀ a ∈ Algebra.adjoin k (range ξ), a ∈ O := fun a m => by
    induction m using Algebra.adjoin_induction with
    | mem x m => exact m.elim fun l e => e ▸ mem l
    | algebraMap c => exact aux_sym_7136 c
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  refine ⟨fun a => mem _, D, aux_sym_9992, fun a x _ m => ?_⟩
  have st : ∀ y ∈ Algebra.adjoin k (range ξ), (Δ • D a) y ∈ Algebra.adjoin k (range ξ) := aux_sym_472 (D a) aux_sym_783.1 (by
    rintro _ ⟨b, rfl⟩
    have := aux_sym_9992.dual a b
    rcases eq_or_ne a b with rfl | n
    · rw [show D a (ξ (J a)) = 1 by simpa using this]
      exact one_mem _
    · rw [show D a (ξ (J b)) = 0 by simpa [n, n.symm] using this]
      exact zero_mem _) aux_sym_783.2
  have aux_sym_6786 : ∀ j ≠ i, (Δ • D a) (u j) ∈ O := fun j n => aux_sym_10271 _ (st _ (Algebra.subset_adjoin (hu j n)))
  have q := aux_sym_4428 _ (aux_sym_216 un.1 un.2.1 fac aux_sym_10271 (IntermediateField.mem_adjoin_iff_div.1 (top.ge (show π ∈ (⊤ : IntermediateField k K) from trivial))) (Δ • D a) st
    fun y my => ⟨E i y, aux_sym_4428 _ (aux_sym_10280 ▸ one_mem O) (fun j n => aux_sym_5432 j n ▸ zero_mem O) y my, aux_sym_4428 (Δ • D a - (Δ • D a) π • E i) (by
      show (Δ • D a) π - (Δ • D a) π * E i π ∈ O
      rw [aux_sym_10280, mul_one, sub_self]
      exact zero_mem O) (fun j n => by
      show (Δ • D a) (u j) - (Δ • D a) π * E i (u j) ∈ O
      rw [aux_sym_5432 j n, mul_zero, sub_zero]
      exact aux_sym_6786 j n) y my⟩) aux_sym_6786 x m
  rwa [← O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul, map_mul, v1, one_mul, O.valuation_le_one_iff] at q

end AuxNs2186.AuxNs1420
