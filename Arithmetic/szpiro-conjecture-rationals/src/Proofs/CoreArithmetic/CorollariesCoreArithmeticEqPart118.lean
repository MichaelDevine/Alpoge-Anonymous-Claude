module
public import Proofs.AbelianHeights.CorollariesCoreArithmetic444Part2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart121

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open CoreArithmeticNs2388 in
theorem core_arithmetic_eq_lem_3268 : IsAbelianHeightsEqPred196 := by
  intro C hC M w w' hM hw hw' hinv hinv' ι _ γ hsep
  set B : Set ℍ := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
    {τ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)} with h_step_hyp_21066
  have hB : B.Countable := Set.countable_iUnion fun i => Set.countable_iUnion fun j =>
    Set.countable_iUnion fun hij => hsep i j hij
  obtain ⟨t, ht⟩ : ∃ t : ℕ,
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ) + t * w' (γ i • τ)}.Countable := by
    by_contra! core_arithmetic_eq_lem_7230
    refine core_arithmetic_eq_lem_20 ((hB.union (Set.countable_iUnion core_arithmetic_eq_lem_7230)).mono fun τ _ => ?_)
    by_cases hτ : τ ∈ B
    · exact Or.inl hτ
    · obtain ⟨t, ht⟩ := inj_eq_lem_566 (fun i => w (γ i • τ))
        (fun i => w' (γ i • τ)) fun i j h h' => by
          by_contra hij
          exact hτ (by
            simp only [h_step_hyp_21066, Set.mem_iUnion, Set.mem_ofPred_eq]
            exact ⟨i, j, hij, h, h'⟩)
      exact Or.inr (Set.mem_iUnion.2 ⟨t, ht⟩)
  let e := Fintype.equivFin ι
  refine hC M (fun τ => w τ + t * w' τ) hM (core_arithmetic_eq_lem_22524 hw hw' t)
    (fun τ => by simp only [hinv, hinv']) (Fintype.card ι) (fun k => γ (e.symm k)) fun hc => ht ?_
  exact hc.mono fun τ hτ => (e.symm.injective_comp _).mpr hτ

end Corollaries
