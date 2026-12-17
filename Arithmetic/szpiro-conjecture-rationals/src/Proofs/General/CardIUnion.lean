module
public import Proofs.Weierstrass.MeasureWeierstrassComplex
public import Proofs.Complex.ComplexCardIUnion

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open AuxNs4070 in
theorem aux_lem_4266 : auxDef_2475 := by
  intro C hC M w w' hM hw hw' hinv hinv' ι _ γ hsep
  set B : Set ℍ := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
    {τ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)} with h_step_18648
  have hB : B.Countable := Set.countable_iUnion fun i => Set.countable_iUnion fun j =>
    Set.countable_iUnion fun hij => hsep i j hij
  obtain ⟨t, ht⟩ : ∃ t : ℕ,
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ) + t * w' (γ i • τ)}.Countable := by
    by_contra! aux_sym_3246
    refine aux_lem_45 ((hB.union (Set.countable_iUnion aux_sym_3246)).mono fun τ _ => ?_)
    by_cases hτ : τ ∈ B
    · exact Or.inl hτ
    · obtain ⟨t, ht⟩ := exists_of_complex_lem_48 (fun i => w (γ i • τ))
        (fun i => w' (γ i • τ)) fun i j h h' => by
          by_contra hij
          exact hτ (by
            simp only [h_step_18648, Set.mem_iUnion, Set.mem_ofPred_eq]
            exact ⟨i, j, hij, h, h'⟩)
      exact Or.inr (Set.mem_iUnion.2 ⟨t, ht⟩)
  let e := Fintype.equivFin ι
  refine hC M (fun τ => w τ + t * w' τ) hM (of_complex_lem_835 hw hw' t)
    (fun τ => by simp only [hinv, hinv']) (Fintype.card ι) (fun k => γ (e.symm k)) fun hc => ht ?_
  exact hc.mono fun τ hτ => (e.symm.injective_comp _).mpr hτ

end AuxNs3019
