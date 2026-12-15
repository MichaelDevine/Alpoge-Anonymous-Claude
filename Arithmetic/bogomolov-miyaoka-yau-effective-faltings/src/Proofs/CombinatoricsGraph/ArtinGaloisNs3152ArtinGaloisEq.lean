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

theorem combinatorics_graph_eq_lem_980 : IsArtinGaloisEqPred828 := by
  intro hC hA L Ω F _ _ _ _ _ _ b S V hb hV X B f hT
  obtain ⟨core_arithmetic_prop_of_prime_lem_8, R, ⟨hreg, hap⟩, hR⟩ := hA L Ω F b S V hb hV X B f hT
  have ex : ∀ β, ∃ β', (∀ γ, γ ≠ β → (V.CoreArithmeticNs3992 Ω f β γ ↔ γ = β')) ∧ (β' ≠ β → (S.coreArithmeticDef_352 β ≠ 0 ∨ S.coreArithmeticDef_352 β' ≠ 0) ∧
      ∃ a : Ω, V.MatrixLinearReductionNs β β' (V.ConvexMeasureGenNs b f β) (X.x - algebraMap Ω F a)) := fun β => by
    by_cases h : V.MatrixLinearNs2330 f β
    · rcases core_arithmetic_prop_of_prime_lem_8 β h with h | ⟨β', -, h1, h2⟩
      · exact ⟨β, fun γ hγ => ⟨h γ, fun e => absurd e hγ⟩, fun h => absurd rfl h⟩
      · exact ⟨β', fun γ hγ => by rw [h1]; simp [hγ], fun _ => h2⟩
    · exact ⟨β, fun γ hγ => ⟨fun hg => absurd hg.1 h, fun e => absurd e hγ⟩, fun h => absurd rfl h⟩
  choose o spec more using ex
  have glue : ∀ β, o β ≠ β → V.CoreArithmeticNs3992 Ω f β (o β) := fun β h => (spec β _ h).2 rfl
  have coreArithmeticDef_730 : ∀ β, o (o β) = β := fun β => by
    by_cases h : o β = β
    · rw [h, h]
    · exact ((spec _ _ (Ne.symm h)).1 (core_arithmetic_eq_lem_10634 (glue β h))).symm
  let W : Finset S.CoreArithmeticNs3758 := Finset.univ.sigma fun i => (S.X i).K.support
  have hW : ∀ γ, γ ∈ W ↔ S.coreArithmeticDef_352 γ ≠ 0 := fun γ => by simp [W, MatrixLinearNs2202.coreArithmeticDef_352]
  have fin : {β | o β ≠ β}.Finite := (W ∪ W.image o).finite_toSet.subset fun β h => by
    rcases (more β h).1 with h | h
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ ((hW _).2 h))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, (hW _).2 h, coreArithmeticDef_730 β⟩))
  have other : ∀ β, o β ≠ β → (o β).1 ≠ β.1 := fun β h e => by
    obtain ⟨a, -, ha⟩ := (more β h).2
    exact ha (by rw [e])
  let S' : MatrixLinearNs2202 L := { S with matrix_linear_eq_lem_3368 := o, prop_fld_1118 := coreArithmeticDef_730, fin := fin, other := other }
  have nodes : ∀ β : S.CoreArithmeticNs3758, β ∈ fin.toFinset ↔ o β ≠ β := fun β => fin.mem_toFinset
  refine ⟨S', ⟨V.v, V.red, V.z⟩, ⟨hV.ext, hV.inj, hV.zmod_le_lem_42, hV.zmod_le_lem_74, hV.val_iff_lem_208, hV.core_arithmetic_eq_zero_lem_196, hV.prop_fld_1048,
    hV.frame⟩, ⟨hT.full, fun β hβ => glue β ((nodes β).1 hβ), ?_⟩, rfl, fun β hβ => (more β ((nodes β).1 hβ)).2⟩
  change 2 * (genus Ω F + S.n) ≤ 2 * ∑ i, genus L (S.K i) + fin.toFinset.card + 2
  have h1 : ∑ β ∈ R, ((V.absDef Ω f β : ℤ) - 1) ≤ (R.filter fun β => o β ≠ β).card := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun β _ => ?_
    have : V.absDef Ω f β ≤ ({β, o β} : Finset S.CoreArithmeticNs3758).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun γ hγ => ?_) (Finset.finite_toSet _)
      by_cases h : γ = β
      · simp [h]
      · simp [(spec β γ h).1 hγ]
    by_cases h : o β = β
    · rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this
      rw [if_neg (not_not.2 h)]
      omega
    · have := this.trans Finset.card_le_two
      rw [if_pos h]
      omega
  have h2 : (R.filter fun β => o β ≠ β).card + (R.filter fun β => o β ≠ β).card ≤ fin.toFinset.card := by
    nth_rewrite 2 [← Finset.card_image_of_injective _ (Function.LeftInverse.injective coreArithmeticDef_730)]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun γ h h' => ?_)]
    · refine Finset.card_le_card fun γ hγ => (nodes γ).2 ?_
      rcases Finset.mem_union.1 hγ with h | h
      · exact (Finset.mem_filter.1 h).2
      · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h
        rw [coreArithmeticDef_730]
        exact (Finset.mem_filter.1 hβ).2.symm
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h'
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hβ
      exact h4 (hap _ h3 _ (Finset.mem_filter.1 h).1 (glue β h4)).symm
  rw [← Nat.cast_sum] at hR
  omega

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
