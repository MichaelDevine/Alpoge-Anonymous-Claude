import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_mem_lem_1236 : IsArtinGaloisEqPred318 := by
  intro h L Ω F _ _ _ _ S S' M M' e E new hE R hS hq
  have nd : ∀ β, β ∈ E ∨ S.matrix_linear_eq_lem_3368 β ∈ E → β ∈ S.convexMeasureDef_14 := fun β hβ =>
    hβ.elim (fun h => (hE _ h).1) fun h => S.artin_galois_ne_zero_lem_92.mp (hE _ h).1
  have d0 : ∀ β, β ∈ E ∨ S.matrix_linear_eq_lem_3368 β ∈ E → S.d β.1 = 0 := fun β hβ => ((hq β (nd β hβ)).mp hβ).1
  have v2 : ∀ β, β ∈ E ∨ S.matrix_linear_eq_lem_3368 β ∈ E → S'.val (e.ι β.1) = 2 := fun β hβ => by
    have h1 := (h L S).1 β.1
    rw [d0 β hβ, (hS _).2 (d0 β hβ)] at h1
    rw [R.val]
    omega
  have nb : ∀ β, (∃ ε ∈ E, (β = ε ∨ β = S.matrix_linear_eq_lem_3368 ε) ∧ (S'.matrix_linear_eq_lem_3368 (e.up β)).1 = new ε) ∨
      (¬(β ∈ E ∨ S.matrix_linear_eq_lem_3368 β ∈ E) ∧ (S'.matrix_linear_eq_lem_3368 (e.up β)).1 = e.ι (S.matrix_linear_eq_lem_3368 β).1) := by
    intro β
    by_cases h1 : β ∈ E
    · exact .inl ⟨β, h1, .inl rfl, (R.cut β h1).1⟩
    by_cases h2 : S.matrix_linear_eq_lem_3368 β ∈ E
    · exact .inl ⟨_, h2, .inr (S.prop_fld_1118 β).symm, by simpa [S.prop_fld_1118] using (R.cut _ h2).2⟩
    · exact .inr ⟨not_or.mpr ⟨h1, h2⟩, by rw [R.keep β h1 h2, e.fst]⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨β, rfl, hβ⟩, rfl⟩
    exact ⟨(e.genus _).trans ((hS _).2 (d0 β hβ)), .inr (v2 β hβ)⟩
  · rintro β' hn ⟨_, ⟨γ, rfl, hγ⟩, h1⟩ ⟨_, ⟨δ, rfl, hδ⟩, h2⟩
    obtain ⟨β, rfl⟩ := e.combinatorics_graph_eq_lem_462 β' _ h1.symm
    rcases nb β with ⟨ε, hε, -, h3⟩ | ⟨h3, h4⟩
    · exact (R.core_arithmetic_eq_lem_5888 ε hε).1 _ (h2.trans h3)
    · refine h3 ((hq β ((R.nodes β).mp hn)).mpr ⟨?_, ?_⟩)
      · rw [← e.ι.injective (h1.trans (e.fst β))]
        exact d0 γ hγ
      · rw [← e.ι.injective (h2.trans h4)]
        exact d0 δ hδ
  · rintro β' hn ⟨_, ⟨γ, rfl, hγ⟩, h1⟩ - hf
    obtain ⟨f1, f2, -, linear_recurrence_eq_lem_228⟩ := (h L S').2.2.2.1 β' hn (h1 ▸ v2 γ hγ)
    have h2 := (linear_recurrence_eq_lem_228 _ (S'.artin_galois_ne_zero_lem_92.mpr f1)).mpr (.inr rfl)
    obtain ⟨γ₁, g1⟩ := e.combinatorics_graph_eq_lem_462 _ _ h1.symm
    obtain ⟨γ₂, g2⟩ := e.combinatorics_graph_eq_lem_462 _ _ (h2.trans h1.symm)
    have ne : γ₂ ≠ γ₁ := fun h => f2 (S'.inj_bij_eq_lem_2 (by rw [← g1, ← g2, h]))
    have statement_type_bridge : γ₂.1 = γ₁.1 := e.ι.injective (by rw [← e.fst, ← e.fst, g1, g2, h2])
    have h3 := (linear_recurrence_eq_lem_228 (e.up γ) ((R.nodes γ).mpr (nd γ hγ))).mp ((e.fst γ).trans h1)
    rw [← g1, ← g2] at h3
    have h4 : (S'.matrix_linear_eq_lem_3368 (e.up γ₂)).1 = (S'.matrix_linear_eq_lem_3368 (e.up γ₁)).1 := by rw [g1, g2, S'.prop_fld_1118, S'.prop_fld_1118, hf]
    rcases nb γ₁ with ⟨ε, hε, a1, a2⟩ | ⟨a1, a2⟩ <;> rcases nb γ₂ with ⟨ε', hε', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ | ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩
    · obtain rfl : ε' = ε := R.inj hε' hε (by rw [← a2, ← polynomial_rings_eq_lem_4406, h4])
      have core_arithmetic_prop_lem_698 := S.other ε' (S.inj_iff_lem_34.mp (hE _ hε).1)
      rcases a1 with rfl | rfl <;> rcases mvpoly_poly_eq_lem_1986 with rfl | rfl
      exacts [ne rfl, core_arithmetic_prop_lem_698 statement_type_bridge, core_arithmetic_prop_lem_698 statement_type_bridge.symm, ne rfl]
    · exact (R.core_arithmetic_eq_lem_5888 ε hε).1 _ (by rw [← a2, ← polynomial_rings_eq_lem_4406, h4])
    · exact (R.core_arithmetic_eq_lem_5888 ε' hε').1 _ (by rw [← a2, ← polynomial_rings_eq_lem_4406, h4])
    · rcases h3 with h3 | h3
      exacts [a1 (e.up.injective h3 ▸ hγ), mvpoly_poly_eq_lem_1986 (e.up.injective h3 ▸ hγ)]

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
