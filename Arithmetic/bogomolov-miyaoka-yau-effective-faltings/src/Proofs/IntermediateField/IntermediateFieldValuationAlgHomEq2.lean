import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

namespace IntermediateFieldValuationNs62

theorem aux_sym_1281 (L K : Type) [Field L] [Field K] [Algebra L K] [h : AuxNs699 L K] :
    ∃ s : Finset K, ∀ φ : K ≃ₐ[L] K, (∀ y ∈ s, φ y = y) → ∀ y, φ y = y := by
  obtain ⟨x, -, hx⟩ := h.aux_sym_1031
  let B := finBasis (IntermediateField.adjoin L {x}) K
  refine ⟨insert x (univ.image B), fun φ hφ y => ?_⟩
  have h1 : ∀ c ∈ IntermediateField.adjoin L {x}, φ c = c := fun c hc => by
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc => exact hφ c (mem_insert.2 (.inl hc))
    | algebraMap c => exact φ.commutes c
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | inv a _ ha => rw [map_inv₀, ha]
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]
  rw [← B.sum_repr y, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [IntermediateField.smul_def, smul_eq_mul, map_mul, h1 _ (B.repr y j).2,
    hφ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))]

theorem aux_sym_217 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} (C : AuxNs409 L F t)
    (s : Finset F) : ∃ N' : AuxNs345 L t, ∀ γ, (∀ a ∈ N'.1, γ a = a) → ∀ f ∈ s, C.ρ γ f = f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨C.N, by simp⟩
  | insert f s _ ih =>
    obtain ⟨⟨N₁, f1⟩, h1⟩ := ih
    obtain ⟨⟨N₂, f2⟩, h2⟩ := C.cont f
    refine ⟨⟨N₁ ⊔ N₂, inferInstance⟩, fun γ h g hg => ?_⟩
    rcases mem_insert.1 hg with rfl | hg
    · exact h2 γ fun a ha => h a (le_sup_right (a := N₁) ha)
    · exact h1 γ (fun a ha => h a (le_sup_left (b := N₂) ha)) g hg

end IntermediateFieldValuationNs62

theorem aux_lem_23039 : auxDef_7691 := by
  intro _ hM L Ω F _ _ _ _ _ _ t hb hg C b S M hm _ hk
  have hV := hm.toAuxStruct159
  have h1 : ∀ p : S.ι × S.ι, ∃ f, M.v p.1 f = M.v p.2 f → p.1 = p.2 := fun p => by
    by_contra h
    push Not at h
    exact (h 0).2 (hV.inj (Valuation.ext fun f => (h f).1))
  choose sep hsep using h1
  choose s hs using fun i => IntermediateFieldValuationNs62.aux_sym_1281 L (S.K i)
  choose up aux_sym_10764 using hV.fld_1338
  obtain ⟨N', hN⟩ := IntermediateFieldValuationNs62.aux_sym_217 C (univ.image sep ∪ univ.biUnion fun i => (s i).image (up i))
  refine ⟨N', fun γ hγ hfix => ?_⟩
  have aux_sym_6589 : ∀ i f, M.v i (C.ρ γ f) = M.v i f := fun i => by
    obtain ⟨j, hj⟩ := hk γ hγ i
    have := hj (sep (j, i))
    rw [hN γ hfix _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))] at this
    obtain rfl : j = i := hsep (j, i) this
    exact hj
  obtain ⟨⟨π, φ⟩, rfl, aux_sym_4725, -⟩ := hM.action L Ω F t hb C.X b S M hm.pre S M hm.pre (aux_sym_369 C γ)
    (fun x => γ.commutes ⟨_, C.N.1.algebraMap_mem (algebraMap L _ x)⟩) (fun c => (hγ c).symm) (.refl _) aux_sym_6589
  refine fun i f => ⟨aux_sym_6589 i f, fun hf => (hV.aux_iff_lem_1135 ((aux_sym_6589 i f).trans_le hf) hf).1 ((aux_sym_4725 i f hf).trans ?_)⟩
  refine hs i (φ i) (fun y hy => ?_) _
  have := aux_sym_4725 i _ (aux_sym_10764 i y).1
  rw [(aux_sym_10764 i y).2] at this
  refine this.symm.trans ?_
  change M.red i (C.ρ γ _) = y
  rw [hN γ hfix _ (mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hy⟩)), (aux_sym_10764 i y).2]

end aux_sym_5167.AuxNs6291.AuxNs3879
