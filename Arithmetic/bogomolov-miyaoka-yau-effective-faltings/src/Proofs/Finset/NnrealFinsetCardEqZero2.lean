import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module
open scoped NNReal Classical

private theorem aux_sym_290 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (cl : AuxNs2638)
    (P : aux_sym_9762 k F) : P.val 0 = 0 := (P.aux_iff_lem_8 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem aux_ne_zero_lem_585 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    {P : aux_sym_9762 k F} {a : F} (h : P.aux_sym_61 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.aux_sym_210

theorem aux_lem_23227 : auxDef_11293 := by
  intro hC hG L Ω F _ _ _ _ _ _ b S V hb hV f R hf ⟨hreg, hap⟩
  have K := hC L Ω F b S V hb hV f hf
  let T : S.aux_sym_10325 → Finset S.aux_sym_10325 := fun β => (K.fin β).toFinset.erase β
  have mem : ∀ β γ, γ ∈ T β ↔ γ ≠ β ∧ V.AuxNs6868 Ω f β γ := fun β γ => by simp [T]
  let π : S.aux_sym_10325 → S.aux_sym_10325 := fun γ => if h : ∃ β ∈ R, γ ∈ T β then h.choose else γ
  have := (hG L Ω F b S V hb hV f (R.biUnion T) π hf fun γ hγ => by
    have h := Finset.mem_biUnion.1 hγ
    have e : π γ = h.choose := dif_pos h
    obtain ⟨h1, h2⟩ := h.choose_spec
    rw [e]
    refine ⟨aux_lem_13780 ((mem _ _).1 h2).2, fun h3 => ?_⟩
    obtain ⟨β, hβ, h4⟩ := Finset.mem_biUnion.1 h3
    exact ((mem _ _).1 h4).1 (hap _ hβ _ h1 ((mem _ _).1 h4).2).symm).1
  rw [Finset.card_biUnion fun β hβ β' hβ' aux_sym_8036 => Finset.disjoint_left.2 fun γ h h' =>
    aux_sym_8036 (hap _ hβ _ hβ' (aux_lem_8169 ((mem _ _).1 h).2 (aux_lem_13780 ((mem _ _).1 h').2)))] at this
  have e : ∑ β ∈ R, ((V.aux_sym_5 Ω f β : ℤ) - 1) = ∑ β ∈ R, ((T β).card : ℤ) := Finset.sum_congr rfl fun β hβ => by
    have := Finset.card_erase_add_one ((K.fin β).mem_toFinset.2 (aux_lem_29850 V (hreg β hβ)))
    rw [AuxStruct285.aux_sym_5, Set.ncard_eq_toFinset_card _ (K.fin β), ← this]
    push_cast
    ring
  rw [e]
  exact_mod_cast this

end aux_sym_5167.AuxNs6291.AuxNs6813
