module

public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L}

theorem aux_lem_20924 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) (i : ν) : AuxNs2909 (X i) :=
  (aux_iff_lem_1763.mp hX).1 i

theorem finset_eq_of_option_lem {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) (y : Option ι → w.W.M.F) (hy : ∀ i, AuxNs3846 (y i))
    (hf : ∀ i, aux_sym_34 (X i) (y i)) :
    aux_sym_4518 Finset.univ y = y none ⊞₂ aux_sym_4518 Finset.univ (fun i => y (some i)) :=
  aux_sym_10207.AuxNs205.finset_eq_of_option_lem hX y hy hf

theorem finset_eq_zero_of_option_lem {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) (y y' : Option ι → w.W.M.F) (hy : ∀ i, AuxNs3846 (y i))
    (hy' : ∀ i, AuxNs3846 (y' i)) (hf : ∀ i, aux_sym_34 (X i) (y i)) (hf' : ∀ i, aux_sym_34 (X i) (y' i)) :
    aux_sym_6129 (y none) (aux_sym_4518 Finset.univ fun i => y' (some i)) = 0 := by
  have h0 : AuxNs3846 (0 : w.W.M.F) := fun p _ => by simp
  let u : Option ι → w.W.M.F := fun i => Option.elim i (y none) fun _ => 0
  let u' : Option ι → w.W.M.F := fun i => Option.elim i 0 fun j => y' (some j)
  have h_step_28530 : ∀ i, AuxNs3846 (u i) := by
    intro i; rcases i with _ | j
    · exact hy none
    · exact h0
  have h_step_51220 : ∀ i, AuxNs3846 (u' i) := by
    intro i; rcases i with _ | j
    · exact h0
    · exact hy' (some j)
  have huf : ∀ i, aux_sym_34 (X i) (u i) := by
    intro i; rcases i with _ | j
    · exact hf none
    · exact fun g _ => aux_sym_9332 g
  have h_step_49565 : ∀ i, aux_sym_34 (X i) (u' i) := by
    intro i; rcases i with _ | j
    · exact fun g _ => aux_sym_9332 g
    · exact hf' (some j)
  have hb : aux_sym_4518 Finset.univ u = y none :=
    AuxNs2796.aux_eq_lem_3505 (Finset.mem_univ none) fun i _ hi => by
      rcases i with _ | j
      · exact absurd rfl hi
      · rfl
  have hb' : aux_sym_4518 Finset.univ u' = aux_sym_4518 Finset.univ fun i => y' (some i) := by
    rw [aux_sym_10207.AuxNs205.finset_eq_of_option_lem hX u' h_step_51220 h_step_49565]
    show (0 : w.W.M.F) ⊞₂ aux_sym_4518 Finset.univ (fun i => y' (some i)) = _
    simp
  have key := aux_sym_10207.AuxNs205.sum_eq_lem_800 hX u u' h_step_28530 h_step_51220 huf h_step_49565
  rw [hb, hb'] at key
  rw [key]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases i with _ | j
  · show aux_sym_6129 (y none) 0 = 0
    simp
  · show aux_sym_6129 0 (y' (some j)) = 0
    simp

end aux_sym_10207.AuxNs3964.MeasureGaloisNs205

end
