import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_sym_4161 : AuxNs6145 := by
  intro K hN h_step_52087 hH hT h_step_24630 L Ω F _ _ _ _ _ _ t hB hg C b
  have main : ∀ (n : ℕ) (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), S.n = n → AuxNs4937 b.1 M →
      ∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs4937 b.1 M' ∧ S'.auxDef_3918 ∧ ∀ j, aux_sym_7570 L b.1 j → M.AuxNs262 j → M'.AuxNs262 j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro S M rfl hM
    have hM' := K.fill L Ω F t hB C.X b S M hM
    have step : (∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs4937 b.1 M' ∧ S'.n < S.n ∧
        ∀ j, aux_sym_7570 L b.1 j → M.AuxNs262 j → M'.AuxNs262 j) →
        ∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs4937 b.1 M' ∧ S'.auxDef_3918 ∧ ∀ j, aux_sym_7570 L b.1 j → M.AuxNs262 j → M'.AuxNs262 j := by
      rintro ⟨S₁, M₁, h1, h2, h3⟩
      obtain ⟨S₂, M₂, h4, h5, aux_sym_10106⟩ := ih _ h2 S₁ M₁ rfl h1
      exact ⟨S₂, M₂, h4, h5, fun j hj h => aux_sym_10106 j hj (h3 j hj h)⟩
    by_cases hS : S.auxDef_162
    swap
    · exact step (hT L Ω F t hB hg C.X b S M hM' hS)
    by_cases hc : ∃ β ∈ S.aux_decl_114, S.d β.1 = 0 ∧ S.d (S.aux_sym_2786 β).1 = 0
    · exact step (h_step_24630 L Ω F t hB hg C.X b S M hM' hS hc)
    obtain ⟨E, S', M', e, new, hE, hq, h', R, hj⟩ := hH L Ω F t hB C.X b S M hM (· ≠ 0)
    obtain ⟨r1, -, r2⟩ := h_step_52087 L Ω F S S' M M' e E new hE R
    have aux_sym_1933 : S'.auxDef_162 := fun i' => by
      rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
      · rw [r1, e.aux_sym_2928]
        exact hS i
      · exact ⟨(r2 β hβ).1.ge, fun _ => (R.aux_sym_2695 β hβ).2.1⟩
    have aux_sym_6542 : ∀ β ∈ S.aux_decl_114, (S'.d (e.up β).1 = 0 ↔ S'.d (S'.aux_sym_2786 (e.up β)).1 ≠ 0) := by
      intro β hβ
      rw [e.fst, r1]
      by_cases h1 : β ∈ E
      · rw [(R.cut β h1).1, (r2 β h1).1]
        simpa using ((hq β hβ).mp (.inl h1)).1
      by_cases h2 : S.aux_sym_2786 β ∈ E
      · have := (R.cut _ h2).2
        rw [S.aux_sym_5386] at this
        rw [this, (r2 _ h2).1]
        simpa using ((hq β hβ).mp (.inr h2)).1
      · rw [R.keep β h1 h2, e.fst, r1]
        have h3 := (hq β hβ).not.mp (not_or.mpr ⟨h1, h2⟩)
        exact ⟨fun h h' => hc ⟨β, hβ, h, h'⟩, fun h => not_not.mp fun h' => h3 ⟨h', h⟩⟩
    refine ⟨S', M', h', ⟨aux_sym_1933, fun β' hβ' => ?_⟩, hj⟩
    refine Iff.trans ?_ ⟨fun h => lt_of_le_of_ne (aux_sym_1933 _).1 (Ne.symm h), ne_of_gt⟩
    rcases R.all β'.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.aux_sym_1139 β' i hi.symm
      exact aux_sym_6542 β ((R.nodes β).mp hβ')
    · rcases ((r2 β hβ).2 β' hβ').mp hi.symm with rfl | rfl <;> rw [S'.aux_sym_5386]
      · exact iff_not_comm.mp (aux_sym_6542 β (hE β hβ).1)
      · exact iff_not_comm.mp (aux_sym_6542 _ (S.aux_sym_1375.mpr (hE β hβ).1))
  obtain ⟨S, M, hM, hK⟩ := (hN L Ω F t hB hg C).1 b
  obtain ⟨S', M', h1, h2, h3⟩ := main _ S M rfl hM.pre
  refine ⟨S', M', K.fill L Ω F t hB C.X b S' M' h1, h2, fun γ hγ =>
    h3 ⟨C.ρ γ, γ.toRingEquiv, C.aux_sym_1933 γ⟩ ⟨fun c => ?_, fun c => (hγ c).symm⟩ (hK γ hγ)⟩
  exact γ.commutes ⟨algebraMap L Ω c, C.N.1.algebraMap_mem (algebraMap L _ c)⟩

end aux_sym_5167.AuxNs6291.AuxNs2339
