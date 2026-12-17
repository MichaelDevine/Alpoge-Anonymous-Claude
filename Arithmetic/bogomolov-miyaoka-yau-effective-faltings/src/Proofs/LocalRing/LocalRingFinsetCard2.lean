import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2651
open aux_sym_6463.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
  {Q : Fin m → aux_sym_360 K L}

theorem aux_lem_14824 (V : AuxNs5 L W) (s : Set (aux_sym_360 (ResidueField W) V.auxDef_206)) :
    Set.InjOn (fun P : aux_sym_360 (ResidueField W) V.auxDef_206 => (⟨V, P⟩ : AuxNs364 L W)) s := fun _ _ _ _ h => by simpa using h

def spec (ν : AuxNs6813 W f Q) (V : AuxNs5 L W) : Finset (aux_sym_360 (ResidueField W) V.auxDef_206) :=
  (ν.N ∪ Finset.univ.image ν.aux_sym_6215).preimage (fun P => (⟨V, P⟩ : AuxNs364 L W)) (aux_lem_14824 V _)

theorem aux_iff_lem_723 (ν : AuxNs6813 W f Q) {V : AuxNs5 L W} {P : aux_sym_360 (ResidueField W) V.auxDef_206} :
    P ∈ spec ν V ↔ ⟨V, P⟩ ∈ ν.N ∨ ⟨V, P⟩ ∈ Set.range ν.aux_sym_6215 := by
  rw [spec, Finset.mem_preimage]
  simp

theorem card_le_lem_238 (ν : AuxNs6813 W f Q) (V : AuxNs5 L W) : ((spec ν V).card : ℤ) ≤ ν.aux_sym_2069 V := by
  have h1 : (spec ν V).card ≤ ((ν.N ∪ Finset.univ.image ν.aux_sym_6215).filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => ⟨V, P⟩) (fun P hP => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨Finset.mem_preimage.1 (Finset.mem_coe.1 hP), trivial⟩) (aux_lem_14824 V _)
  have h2 : ((ν.N ∪ Finset.univ.image ν.aux_sym_6215).filter fun b => b.1 = V).card ≤
      (ν.N.filter fun b => b.1 = V).card + (Finset.univ.filter fun j => (ν.aux_sym_6215 j).1 = V).card := by
    rw [Finset.filter_union]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    rw [Finset.filter_image]
    exact Finset.card_image_le
  simp only [AuxNs6813.aux_sym_2069, AuxNs6813.aux_decl_114]
  omega

end aux_sym_5167.AuxNs99.AuxNs2651
