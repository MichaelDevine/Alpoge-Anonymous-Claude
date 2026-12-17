module
public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberFieldEq78

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475

theorem eq_of_matrix_lem_927 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {aux_sym_4611 h_step_55642 : ι → ℕ}
    [∀ i, NeZero (aux_sym_4611 i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i))
    (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ aux_sym_4611 i)
    (hD : ∀ i, E.P ^ r ∣ h_step_55642 i) (i : ι) :
    E.aux_sym_81 r (matrixZmodSumDef_2 E G (aux_sym_1173 E G r D H) (fun l => aux_sym_840 (X l) (D l)) i) = E.matrixSumDef_18 G r X i :=
  AuxNs608.eq_of_matrix_lem_94 E G r X D H hr hX i

theorem of_matrix_det_lem_18 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {aux_sym_4611 h_step_55642 : ι → ℕ} [∀ i, NeZero (aux_sym_4611 i)] [∀ i, NeZero (h_step_55642 i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i))
    (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)) (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ h_step_55642 i) (hG : G.det = 1)
    (h : AuxNs2909 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω))))) :
    (∀ i, AuxNs2909 (aux_sym_840 (X i) (D i))) ∧ E.auxDef_4480 (matrixZmodSumDef_2 E G (aux_sym_1173 E G r D H) (fun l => aux_sym_840 (X l) (D l))) ∧
      AuxNs2909 (fun ω => ((fun i => aux_sym_840 (X i) (D i) ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
      AuxNs2909 (fun ω => ((fun i => aux_sym_840 (X i) (D i) ω),
        (fun i => matrixZmodSumDef_2 E G (aux_sym_1173 E G r D H) (fun l => aux_sym_840 (X l) (D l)) i ω))) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h1 := aux_sym_1069.aux_lem_17925 h
    (AuxNs608.zmodDef_143 (D := E.w.D) (aux_sym_4611 := aux_sym_4611) (h_step_55642 := h_step_55642) (Y := ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)))
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · have hb : AuxNs234 (((Pi.evalAddMonoidHom (fun l => aux_sym_8728 E.w.D (aux_sym_4611 l)) i).comp
        (AddMonoidHom.fst _ ((∀ l, aux_sym_8728 E.w.D (h_step_55642 l)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))))) :
        _ → aux_sym_8728 E.w.D (aux_sym_4611 i)) := by
      refine aux_lem_30302 _ fun c => ⟨(Pi.single i c, 0), ?_⟩
      simp
    exact h1.comp hb
  · let Φ := (AddMonoidHom.id (∀ l, aux_sym_8728 E.w.D (aux_sym_4611 l))).prodMap
      ((AuxNs608.aux_sym_5004 E G r hD).prodMap (AddMonoidHom.id (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((AuxNs608.aux_sym_1472 E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (aux_lem_30302 Φ hΦ)
    have h3 := aux_sym_1069.aux_lem_17925 h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (AuxNs608.aux_bijective_lem_51 E ι hr)))
    have h4 := aux_sym_1069.aux_lem_17925 h3 (AuxNs608.auxDef_671 (fun y : ∀ l, aux_sym_8728 E.w.D (aux_sym_4611 l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    have h5 := h4.comp (aux_lem_30302 (AddMonoidHom.snd _ _) Prod.snd_surjective)
    unfold AuxNs3964.auxDef_4480
    convert h5 using 1
    funext o i j
    simp only [matrixZmodSumDef_2, aux_sym_1173, AuxNs608.eq_of_matrix_lem_592 E G r hD]
    rfl
  · convert h1 using 1
    funext o
    rfl
  · let Φ := (AddMonoidHom.id (∀ l, aux_sym_8728 E.w.D (aux_sym_4611 l))).prodMap
      ((AuxNs608.aux_sym_5004 E G r hD).prodMap (AddMonoidHom.id (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((AuxNs608.aux_sym_1472 E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (aux_lem_30302 Φ hΦ)
    have h3 := aux_sym_1069.aux_lem_17925 h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (AuxNs608.aux_bijective_lem_51 E ι hr)))
    have h4 := aux_sym_1069.aux_lem_17925 h3 (AuxNs608.auxDef_671 (fun y : ∀ l, aux_sym_8728 E.w.D (aux_sym_4611 l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    convert h4 using 1
    funext o
    refine Prod.ext rfl ?_
    funext i j
    simp only [matrixZmodSumDef_2, aux_sym_1173, AuxNs608.eq_of_matrix_lem_592 E G r hD]
    rfl

end AuxNs4475

end aux_sym_10207.AuxNs3964

end
