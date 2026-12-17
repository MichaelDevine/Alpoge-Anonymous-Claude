import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly40

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786

open Filter Topology MvPolynomial AuxNs3786.B
open aux_sym_2662.Z (aux_sym_10665 auxDef_1609)

noncomputable section

theorem aux_lem_15626 : auxDef_4593 → auxDef_5472 → auxDef_13449 := by
  intro hE hΦ
  unfold auxDef_13449
  intro n k x J T1 I hP
  classical
  obtain ⟨z, aux_sym_6739, hj, hrel, hcst, h_step_6322⟩ := mvpoly_complex_iff_of_intermediate_field_lem hΦ k x J T1 I hP
  choose! o c0 c1 c2 aux_sym_10146 ho hmo using h_step_6322
  have hdom : IsDomain aux_sym_10665 := aux_sym_2662.Z.DerivationMvpolyNs40.aux_lem_11662
  have h_step_34029 : aux_sym_2662.Z.derivationLocalizationAlgHomDef_3 := aux_sym_2662.Z.DerivationMvpolyNs40.aux_lem_30240
  obtain ⟨aux_sym_1531, hD0, aux_sym_5181⟩ := @h_step_34029 hdom
  obtain ⟨s0⟩ : Nonempty auxDef_1609 := ⟨⟨1 / 2, by norm_num [Set.mem_Ioo]⟩⟩
  let aux_sym_10943 : Fin n → Fin 4 → ℂ := fun i => ![c0 i, c1 i, c2 i, aux_sym_10146 i]
  obtain ⟨E, φ, D, y', l', -, hy, -⟩ := hE k (FractionRing aux_sym_10665) (aux_sym_6119 n) Empty (aux_sym_7006 z aux_sym_6739 aux_sym_10943)
    (fun j => aux_sym_1531 (aux_sym_7006 z aux_sym_6739 aux_sym_10943 j)) Empty.elim hP.aux_sym_4293 fun G hG => by rw [← mvpoly_aeval_eq_of_derivation_lem_23 aux_sym_1531 _ G, hG, map_zero]
  have hy1 : ∀ j, (y' j : FractionRing aux_sym_10665) = aux_sym_7006 z aux_sym_6739 aux_sym_10943 j := fun j => (hy j).1
  have aux_sym_2961 : ∀ j, (l' j : FractionRing aux_sym_10665) = aux_sym_1531 (aux_sym_7006 z aux_sym_6739 aux_sym_10943 j) := fun j => (hy j).2.1
  have hD : ∀ j, D (φ (y' j)) = φ (l' j) := fun j => (hy j).2.2
  refine ⟨D, fun i => φ (y' (.inl (i, 0))), fun i => φ (y' (.inl (i, 1))), fun i => φ (y' (.inl (i, 2))),
    fun i => φ (y' (.inl (i, 3))), fun q => φ (y' (aux_sym_7732 q)), o, fun i e => φ (y' (.inr (.inl (i, e)))),
    fun G => (complex_aeval_iff_of_intermediate_field_lem z aux_sym_6739 aux_sym_10943 hj φ y' hy1 s0 G).trans (hrel G), fun i =>
      ⟨of_intermediate_field_derivation_lem_4 z aux_sym_6739 aux_sym_10943 aux_sym_1531 hD0 φ D y' l' hy1 aux_sym_2961 hD s0 i, (complex_iff_of_intermediate_field_derivation_lem z aux_sym_6739 aux_sym_10943 aux_sym_1531 aux_sym_5181 φ D y' l' aux_sym_2961 hD i).trans (hcst i),
        of_complex_lem_259 z aux_sym_6739 aux_sym_10943 aux_sym_1531 φ D y' l' aux_sym_2961 hD i, fun hi =>
          ⟨ho i hi, ne_zero_of_intermediate_field_localization_lem z aux_sym_6739 aux_sym_10943 φ y' hy1 s0 i (o i) (hmo i hi)⟩⟩⟩

end

end AuxNs3786
