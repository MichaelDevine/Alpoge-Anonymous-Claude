import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_30765 : auxDef_2160 := by
  intro h L Ω F _ _ _ _ S S' M M' e E new hE R hS hq
  have nd : ∀ β, β ∈ E ∨ S.aux_sym_2786 β ∈ E → β ∈ S.aux_decl_114 := fun β hβ =>
    hβ.elim (fun h => (hE _ h).1) fun h => S.aux_sym_1375.mp (hE _ h).1
  have d0 : ∀ β, β ∈ E ∨ S.aux_sym_2786 β ∈ E → S.d β.1 = 0 := fun β hβ => ((hq β (nd β hβ)).mp hβ).1
  have v2 : ∀ β, β ∈ E ∨ S.aux_sym_2786 β ∈ E → S'.val (e.ι β.1) = 2 := fun β hβ => by
    have h1 := (h L S).1 β.1
    rw [d0 β hβ, (hS _).2 (d0 β hβ)] at h1
    rw [R.val]
    omega
  have nb : ∀ β, (∃ ε ∈ E, (β = ε ∨ β = S.aux_sym_2786 ε) ∧ (S'.aux_sym_2786 (e.up β)).1 = new ε) ∨
      (¬(β ∈ E ∨ S.aux_sym_2786 β ∈ E) ∧ (S'.aux_sym_2786 (e.up β)).1 = e.ι (S.aux_sym_2786 β).1) := by
    intro β
    by_cases h1 : β ∈ E
    · exact .inl ⟨β, h1, .inl rfl, (R.cut β h1).1⟩
    by_cases h2 : S.aux_sym_2786 β ∈ E
    · exact .inl ⟨_, h2, .inr (S.aux_sym_5386 β).symm, by simpa [S.aux_sym_5386] using (R.cut _ h2).2⟩
    · exact .inr ⟨not_or.mpr ⟨h1, h2⟩, by rw [R.keep β h1 h2, e.fst]⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨β, rfl, hβ⟩, rfl⟩
    exact ⟨(e.aux_sym_2928 _).trans ((hS _).2 (d0 β hβ)), .inr (v2 β hβ)⟩
  · rintro β' hn ⟨_, ⟨γ, rfl, hγ⟩, h1⟩ ⟨_, ⟨δ, rfl, hδ⟩, h2⟩
    obtain ⟨β, rfl⟩ := e.aux_sym_1139 β' _ h1.symm
    rcases nb β with ⟨ε, hε, -, h3⟩ | ⟨h3, h4⟩
    · exact (R.aux_sym_2695 ε hε).1 _ (h2.trans h3)
    · refine h3 ((hq β ((R.nodes β).mp hn)).mpr ⟨?_, ?_⟩)
      · rw [← e.ι.injective (h1.trans (e.fst β))]
        exact d0 γ hγ
      · rw [← e.ι.injective (h2.trans h4)]
        exact d0 δ hδ
  · rintro β' hn ⟨_, ⟨γ, rfl, hγ⟩, h1⟩ - hf
    obtain ⟨f1, f2, -, aux_sym_2616⟩ := (h L S').2.2.2.1 β' hn (h1 ▸ v2 γ hγ)
    have h2 := (aux_sym_2616 _ (S'.aux_sym_1375.mpr f1)).mpr (.inr rfl)
    obtain ⟨γ₁, g1⟩ := e.aux_sym_1139 _ _ h1.symm
    obtain ⟨γ₂, g2⟩ := e.aux_sym_1139 _ _ (h2.trans h1.symm)
    have ne : γ₂ ≠ γ₁ := fun h => f2 (S'.aux_sym_9172 (by rw [← g1, ← g2, h]))
    have aux_sym_1626 : γ₂.1 = γ₁.1 := e.ι.injective (by rw [← e.fst, ← e.fst, g1, g2, h2])
    have h3 := (aux_sym_2616 (e.up γ) ((R.nodes γ).mpr (nd γ hγ))).mp ((e.fst γ).trans h1)
    rw [← g1, ← g2] at h3
    have h4 : (S'.aux_sym_2786 (e.up γ₂)).1 = (S'.aux_sym_2786 (e.up γ₁)).1 := by rw [g1, g2, S'.aux_sym_5386, S'.aux_sym_5386, hf]
    rcases nb γ₁ with ⟨ε, hε, a1, a2⟩ | ⟨a1, a2⟩ <;> rcases nb γ₂ with ⟨ε', hε', aux_sym_8407, aux_sym_6691⟩ | ⟨aux_sym_8407, aux_sym_6691⟩
    · obtain rfl : ε' = ε := R.inj hε' hε (by rw [← a2, ← aux_sym_6691, h4])
      have aux_sym_2141 := S.other ε' (S.aux_iff_lem_1779.mp (hE _ hε).1)
      rcases a1 with rfl | rfl <;> rcases aux_sym_8407 with rfl | rfl
      exacts [ne rfl, aux_sym_2141 aux_sym_1626, aux_sym_2141 aux_sym_1626.symm, ne rfl]
    · exact (R.aux_sym_2695 ε hε).1 _ (by rw [← a2, ← aux_sym_6691, h4])
    · exact (R.aux_sym_2695 ε' hε').1 _ (by rw [← a2, ← aux_sym_6691, h4])
    · rcases h3 with h3 | h3
      exacts [a1 (e.up.injective h3 ▸ hγ), aux_sym_8407 (e.up.injective h3 ▸ hγ)]

end aux_sym_5167.AuxNs6291.AuxNs2339
