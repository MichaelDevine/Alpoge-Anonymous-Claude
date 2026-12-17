module
public import Proofs.Galois.GaloisNumberFieldEnnrealEq2
import Proofs.Measure.MeasurePolySubmodule2
import Proofs.Polynomial.PolySubmoduleFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249
namespace GaloisNumberFieldNs33

section Lattice
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_9130 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (x : α → M.W) :
    aux_sym_47 M.W (aux_sym_2775 K e) x = x ∘ e.symm := by
  funext k
  rw [aux_sym_9294, Finset.sum_eq_single (e.symm k)]
  · simp [aux_sym_2775]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [aux_sym_2775, this]
  · simp

theorem aux_eq_lem_14995 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (U : β → M.Sub Unit) :
    (aux_sym_10033.aux_sym_3244 (U ∘ e)).map (aux_sym_2775 K e) = aux_sym_10033.aux_sym_3244 U := by
  ext y
  rw [AuxStruct26.Sub.aux_sym_206, aux_sym_10033.aux_iff_lem_857]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    rw [aux_sym_10033.aux_iff_lem_857] at hx
    have := hx (e.symm j)
    simpa [aux_eq_lem_9130] using this
  · intro hy
    refine ⟨y ∘ e, ?_, ?_⟩
    · rw [aux_sym_10033.aux_iff_lem_857]
      intro a
      simpa using hy (e a)
    · rw [aux_eq_lem_9130]
      funext k
      simp

theorem aux_eq_lem_2148 {α β : Type} [Fintype α] [Fintype β] (U : α → M.Sub Unit) (V : β → M.Sub Unit) :
    aux_sym_10033.aux_sym_3244 (Sum.elim U V) = (aux_sym_10033.aux_sym_3244 U).aux_sym_6126 (aux_sym_10033.aux_sym_3244 V) := by
  ext x
  rw [aux_sym_10033.aux_iff_lem_857, AuxStruct26.Sub.aux_iff_lem_1132, aux_sym_10033.aux_iff_lem_857, aux_sym_10033.aux_iff_lem_857]
  constructor
  · intro h
    exact ⟨fun a => h (.inl a), fun b => h (.inr b)⟩
  · rintro ⟨h, h'⟩ (a | b)
    · exact h a
    · exact h' b

theorem aux_eq_lem_12864 (V : Unit → M.Sub Unit) : aux_sym_10033.aux_sym_3244 V = V () := by
  ext x
  rw [aux_sym_10033.aux_iff_lem_857]
  constructor
  · intro h
    have hx : (fun _ : Unit => x ()) = x := by funext u; rfl
    simpa [hx] using h ()
  · intro h u
    have hx : (fun _ : Unit => x u) = x := by funext v; rfl
    rw [hx]
    exact h

theorem aux_eq_lem_5876 {α : Type} [Fintype α] [IsEmpty α] (U : α → M.Sub Unit) : aux_sym_10033.aux_sym_3244 U = ⊥ := by
  ext x
  have hx : x = 0 := funext fun a => isEmptyElim a
  subst hx
  simp only [AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot, iff_true]
  exact Submodule.zero_mem _

end Lattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem aux_lem_5748 {α : Type} [Fintype α] (U : α → h.W.M.Sub Unit) (hU : ∀ j, h.W.AuxNs457 (U j)) :
    h.W.AuxNs457 (aux_sym_10033.aux_sym_3244 U) :=
  aux_sym_10033.AuxNs4932.aux_lem_25029 hU

theorem aux_eq_zero_lem_1412 {α : Type} [Fintype α] : h.auxDef_6549 (⊥ : h.W.M.Sub α) = 0 := by
  unfold Ext.auxDef_6549
  rw [map_bot, h.deg.aux_lem_32774, zero_div]

def sumDef_9 (α : Type) [Fintype α] : Prop :=
  ∀ U : α → h.W.M.Sub Unit, (∀ j, h.W.AuxNs457 (U j)) → h.auxDef_6549 (aux_sym_10033.aux_sym_3244 U) = ∑ j, h.auxDef_6549 (U j)

theorem aux_lem_14636 {α : Type} [Fintype α] [IsEmpty α] : sumDef_9 h α := by
  intro U _
  rw [aux_eq_lem_5876, aux_eq_zero_lem_1412, Finset.univ_eq_empty, Finset.sum_empty]

theorem aux_lem_28473 : sumDef_9 h Unit := by
  intro U _
  rw [aux_eq_lem_12864, Fintype.sum_unique]

theorem aux_lem_22849 {α β : Type} [Fintype α] [Fintype β] (ha : sumDef_9 h α) (hb : sumDef_9 h β) :
    sumDef_9 h (α ⊕ β) := by
  intro U hU
  have hw1 := aux_lem_5748 h (U ∘ Sum.inl) fun j => hU _
  have aux_sym_5848 := aux_lem_5748 h (U ∘ Sum.inr) fun j => hU _
  calc h.auxDef_6549 (aux_sym_10033.aux_sym_3244 U) = h.auxDef_6549 ((aux_sym_10033.aux_sym_3244 (U ∘ Sum.inl)).aux_sym_6126 (aux_sym_10033.aux_sym_3244 (U ∘ Sum.inr))) := by
        rw [← aux_eq_lem_2148, Sum.elim_comp_inl_inr]
    _ = ∑ a, h.auxDef_6549 (U (.inl a)) + ∑ b, h.auxDef_6549 (U (.inr b)) := by
        classical
        rw [Ext.aux_eq_lem_4939 h _ _ hw1 aux_sym_5848, ha (U ∘ Sum.inl) fun j => hU _, hb (U ∘ Sum.inr) fun j => hU _]
        rfl
    _ = ∑ j, h.auxDef_6549 (U j) := (Fintype.sum_sum_type fun j => h.auxDef_6549 (U j)).symm

theorem aux_lem_14764 {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (ha : sumDef_9 h α) :
    sumDef_9 h β := by
  intro U hU
  classical
  have hw := aux_lem_5748 h (U ∘ e) fun j => hU _
  calc h.auxDef_6549 (aux_sym_10033.aux_sym_3244 U) = h.auxDef_6549 ((aux_sym_10033.aux_sym_3244 (U ∘ e)).map (aux_sym_2775 L e)) := by rw [aux_eq_lem_14995]
    _ = h.auxDef_6549 (aux_sym_10033.aux_sym_3244 (U ∘ e)) := Ext.aux_eq_lem_12706 h e _ hw
    _ = ∑ a, h.auxDef_6549 (U (e a)) := ha (U ∘ e) fun j => hU _
    _ = ∑ b, h.auxDef_6549 (U b) := Equiv.sum_comp e (fun b => h.auxDef_6549 (U b))

theorem aux_lem_2374 : ∀ n : ℕ, sumDef_9 h (Fin n)
  | 0 => aux_lem_14636 h
  | n + 1 => aux_lem_14764 h ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)
      (aux_lem_22849 h (aux_lem_2374 n) (aux_lem_28473 h))

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem sum_eq_lem_453 (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.AuxNs457 (U j)) :
    h.auxDef_6549 (aux_sym_10033.aux_sym_3244 U) = ∑ j, h.auxDef_6549 (U j) :=
  aux_lem_14764 h (Fintype.equivFin κ).symm (aux_lem_2374 h _) U hU

end GaloisNumberFieldNs33
end aux_sym_9833.Field
