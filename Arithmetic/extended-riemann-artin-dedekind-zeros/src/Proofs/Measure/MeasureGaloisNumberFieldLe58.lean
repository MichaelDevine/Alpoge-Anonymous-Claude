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

namespace MeasureGaloisNs96

theorem matrix_det_le_lem_24 : ∀ E : AuxNs3964 L,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (aux_sym_4611 h_step_55642 : ι → ℕ) [∀ i, NeZero (aux_sym_4611 i)]
      [∀ i, NeZero (h_step_55642 i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i))
      (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
      (r : ℝ) ≤ E.Z ^ 3 → G.det = 1 → (∀ i, E.P ^ r ∣ h_step_55642 i) →
      AuxNs2909 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      AuxNs2909 (aux_sym_352 (fun ω i => AuxNs4475.aux_sym_1173 E G r D H i ω) (fun ω i => AuxNs4475.aux_sym_840 (X i) (D i) ω)) := by
  intro E ι _ _ r G aux_sym_4611 h_step_55642 _ _ X D H h_step_19514 hG hD h
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hr : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
    have h' : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := h_step_19514.trans ((pow_le_pow_right₀ aux_sym_1266 (by norm_num)).trans (Nat.le_ceil _))
    exact_mod_cast h'
  have h1 := aux_sym_1069.aux_lem_17925 h
    (AuxNs4475.AuxNs608.zmodDef_143 (D := E.w.D) (aux_sym_4611 := aux_sym_4611) (h_step_55642 := h_step_55642) (Y := ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)))
  let Φ := (AddMonoidHom.id (∀ l, aux_sym_8728 E.w.D (aux_sym_4611 l))).prodMap
    ((AuxNs4475.AuxNs608.aux_sym_5004 E G r hD).prodMap (AddMonoidHom.id (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))))
  have hΦ : Function.Surjective Φ := by
    simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
    exact Function.surjective_id.prodMap
      ((AuxNs4475.AuxNs608.aux_sym_1472 E G r hD hG).prodMap Function.surjective_id)
  have h2 := h1.comp (aux_lem_30302 Φ hΦ)
  have h3 := aux_sym_1069.aux_lem_17925 h2
    (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (AuxNs4475.AuxNs608.aux_bijective_lem_51 E ι hr)))
  have h4 := aux_sym_1069.aux_lem_17925 h3 (Equiv.prodComm _ _)
  convert h4 using 1
  funext o
  refine Prod.ext ?_ rfl
  funext i j
  simp only [AuxNs4475.aux_sym_1173, AuxNs4475.AuxNs608.eq_of_matrix_lem_592 E G r hD]
  rfl

end MeasureGaloisNs96

end aux_sym_10207.AuxNs3964

end
