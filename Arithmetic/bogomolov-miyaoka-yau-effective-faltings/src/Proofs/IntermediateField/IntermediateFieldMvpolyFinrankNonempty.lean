import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs1201

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

theorem aux_lem_24376 (hl : AuxNs3908) : Nonempty (aux_sym_9762 Ω F) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : AuxNs699 Ω F).aux_sym_1031
  have hm : AuxNs2755 Ω [x] := by
    intro u hu c e
    simp only [List.mem_singleton] at hu
    subst hu
    exact hx (e ▸ isAlgebraic_algebraMap c)
  have hd := ((hl Ω F).2.2 x hm).2
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : aux_sym_3308 Ω ({1, x} : Finset F) = 0 := Finsupp.ext fun P => (IsEmpty.false P).elim
  rw [h0] at hd
  simp [AuxNs84.aux_sym_377] at hd

theorem submodule_finset_eq_lem_2 (hb : Base) (hl : AuxNs3908) (E : AuxNs84 Ω F)
    (hE : 2 * (aux_sym_2928 Ω F : ℤ) ≤ E.aux_sym_377) :
    ∃ S₀ : Finset F, aux_sym_6166 S₀ ∧ Submodule.span Ω (S₀ : Set F) = aux_sym_2217 Ω E ∧
      aux_sym_3308 Ω S₀ = E := by
  have := hb.1.fld_1753 Ω F E
  have hiff := hb.1.aux_sym_3971 Ω F
  obtain ⟨P₀⟩ := aux_lem_24376 (Ω := Ω) (F := F) hl
  set b := Module.finBasis Ω (aux_sym_2217 Ω E)
  set S₀ : Finset F := Finset.univ.image fun i => ((b i : aux_sym_2217 Ω E) : F) with h_step_11691
  have hmem : ∀ s ∈ S₀, s ∈ aux_sym_2217 Ω E := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact (b i).2
  have h_step_26873 : Submodule.span Ω (S₀ : Set F) = aux_sym_2217 Ω E := by
    apply le_antisymm (Submodule.span_le.2 hmem)
    intro f hf
    have h1 : (⟨f, hf⟩ : aux_sym_2217 Ω E) ∈ Submodule.span Ω (Set.range b) := by
      rw [b.span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := (aux_sym_2217 Ω E).subtype) h1
    rw [← Submodule.span_image] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hrank := (hb.1.fld_2718 Ω F E P₀ hE)
  have hnz : aux_sym_6166 S₀ := by
    have hpos : 0 < Module.finrank Ω (aux_sym_2217 Ω E) := by omega
    let i : Fin (Module.finrank Ω (aux_sym_2217 Ω E)) := ⟨0, hpos⟩
    refine ⟨(b i : F), Finset.mem_image_of_mem _ (Finset.mem_univ i), fun h => b.ne_zero i ?_⟩
    exact Subtype.ext h
  refine ⟨S₀, hnz, h_step_26873, ?_⟩
  obtain ⟨h_step_14446, -, aux_sym_8976⟩ := (hl Ω F).1 S₀ hnz
  ext P
  apply le_antisymm
  · obtain ⟨s, hs, hs0, h_step_26621⟩ := (aux_sym_8976 P).2
    rcases (hiff E s).1 (hmem s hs) P with h | h
    · exact absurd h hs0
    · omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : ∀ s ∈ S₀, s ∈ aux_sym_2217 Ω (E - Finsupp.single P 1) := by
      intro s hs
      refine (hiff _ s).2 fun P' => ?_
      rcases eq_or_ne P' P with rfl | aux_sym_8036
      · rcases (hiff _ s).1 (h_step_14446 s hs) P' with h | h
        · exact Or.inl h
        · right
          simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
          omega
      · rcases (hiff E s).1 (hmem s hs) P' with h | h
        · exact Or.inl h
        · right
          simpa [Finsupp.single_apply, aux_sym_8036.symm] using h
    have := hb.1.fld_1753 Ω F (E - Finsupp.single P 1)
    have hle : aux_sym_2217 Ω E ≤ aux_sym_2217 Ω (E - Finsupp.single P 1) := h_step_26873 ▸ Submodule.span_le.2 hsub
    have h1 := Submodule.finrank_mono hle
    have h2 := hb.1.fld_2718 Ω F E P hE
    omega

end AuxNs1201

theorem AuxNs1201 : auxDef_14004 := by
  intro hb hl Ω F _ _ _ _ J _ S hS
  obtain ⟨P⟩ := AuxNs1201.aux_lem_24376 (Ω := Ω) (F := F) hl
  have hsum : 0 ≤ ∑ j, (aux_sym_3308 Ω (S j)).aux_sym_377 := Finset.sum_nonneg fun j _ => (hS j).2.le
  have hE : AuxNs84.aux_sym_377 (Finsupp.single P (2 * (aux_sym_2928 Ω F : ℤ) + ∑ j, (aux_sym_3308 Ω (S j)).aux_sym_377) :
      AuxNs84 Ω F) = 2 * (aux_sym_2928 Ω F : ℤ) + ∑ j, (aux_sym_3308 Ω (S j)).aux_sym_377 := finsupp_eq_lem_38 _ _
  obtain ⟨S₀, hnz, h_step_26873, h_step_37899⟩ := AuxNs1201.submodule_finset_eq_lem_2 hb hl _ (by rw [hE]; omega)
  refine ⟨S₀, fun j => ⟨hnz, (hS j).1, by rw [h_step_37899, h_step_26873], (hS j).2, ?_⟩⟩
  rw [h_step_37899, hE]
  have := Finset.single_le_sum (f := fun j => (aux_sym_3308 Ω (S j)).aux_sym_377)
    (fun j _ => (hS j).2.le) (Finset.mem_univ j)
  omega

end aux_sym_5167.AuxNs6225.AuxNs4727
