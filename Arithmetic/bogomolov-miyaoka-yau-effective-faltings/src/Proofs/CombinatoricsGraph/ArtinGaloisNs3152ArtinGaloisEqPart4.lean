import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module
open scoped NNReal Classical

private theorem artin_galois_eq_zero_lem_6 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (cl : LinearRecurrenceNs64)
    (P : Place k F) : P.val 0 = 0 := (P.matrix_linear_iff_lem_4 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem combinatorics_graph_ne_zero_lem_260 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    {P : Place k F} {a : F} (h : P.nat_deg_exists_lem a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.artin_galois_eq_zero_lem_4

theorem combinatorics_graph_eq_lem_4358 : IsArtinGaloisEqPred1762 := by
  intro hC hG L Ω F _ _ _ _ _ _ b S V hb hV f R hf ⟨hreg, hap⟩
  have K := hC L Ω F b S V hb hV f hf
  let T : S.CoreArithmeticNs3758 → Finset S.CoreArithmeticNs3758 := fun β => (K.fin β).toFinset.erase β
  have mem : ∀ β γ, γ ∈ T β ↔ γ ≠ β ∧ V.CoreArithmeticNs3992 Ω f β γ := fun β γ => by simp [T]
  let π : S.CoreArithmeticNs3758 → S.CoreArithmeticNs3758 := fun γ => if h : ∃ β ∈ R, γ ∈ T β then h.choose else γ
  have := (hG L Ω F b S V hb hV f (R.biUnion T) π hf fun γ hγ => by
    have h := Finset.mem_biUnion.1 hγ
    have e : π γ = h.choose := dif_pos h
    obtain ⟨h1, h2⟩ := h.choose_spec
    rw [e]
    refine ⟨core_arithmetic_eq_lem_10634 ((mem _ _).1 h2).2, fun h3 => ?_⟩
    obtain ⟨β, hβ, h4⟩ := Finset.mem_biUnion.1 h3
    exact ((mem _ _).1 h4).1 (hap _ hβ _ h1 ((mem _ _).1 h4).2).symm).1
  rw [Finset.card_biUnion fun β hβ β' hβ' coeff_ne_zero_of_val_lem => Finset.disjoint_left.2 fun γ h h' =>
    coeff_ne_zero_of_val_lem (hap _ hβ _ hβ' (core_arithmetic_prop_lem_946 ((mem _ _).1 h).2 (core_arithmetic_eq_lem_10634 ((mem _ _).1 h').2)))] at this
  have e : ∑ β ∈ R, ((V.absDef Ω f β : ℤ) - 1) = ∑ β ∈ R, ((T β).card : ℤ) := Finset.sum_congr rfl fun β hβ => by
    have := Finset.card_erase_add_one ((K.fin β).mem_toFinset.2 (core_arithmetic_eq_lem_23088 V (hreg β hβ)))
    rw [CoreArithmeticNs3360.absDef, Set.ncard_eq_toFinset_card _ (K.fin β), ← this]
    push_cast
    ring
  rw [e]
  exact_mod_cast this

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
