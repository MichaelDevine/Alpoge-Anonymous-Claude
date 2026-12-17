module

public import Proofs.Galois.GaloisNumberFieldFinrankLe3
public import Proofs.Integration.IntegralGaloisNumberFieldLe

@[expose] public section

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem aux_lem_31777 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) (hR : galoisNumberFieldExpDef L) (hC : AuxNs4586 (idealAlgHomPrimeDef L)) : algHomExpLogDef L := by
  intro w₀ β₀ h_step_45916 h_step_10953
  obtain ⟨K₀, Q, cH, h_step_51110⟩ := aux_le_lem_5106 hH hR hC
  refine ⟨K₀, Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q, 12, fun a => ?_⟩
  by_cases ha : 0 ≤ a
  · obtain ⟨c₀, h_step_7688⟩ := AuxNs3715.aux_decl_21 hH hR hC β₀ 12 a K₀ Q cH
    obtain ⟨aux_sym_10075, aux_sym_1105, c₁, h_step_53151⟩ := h_step_51110 β₀ 12 a h_step_45916 h_step_10953 le_rfl ha c₀
    refine ⟨c₁, fun B => ?_⟩
    obtain ⟨x₁, hx₁⟩ := h_step_53151 c₁ le_rfl B
    obtain ⟨x₂, hx₂⟩ := h_step_7688 c₀ le_rfl aux_sym_10075 aux_sym_1105 c₁ B
    refine ⟨max x₁ x₂, ?_⟩
    intro x hx η h_step_21851 h_step_29774 K hK w _ sc h hS q _ aux_sym_1386 aux_sym_5010 N I aux_sym_7739 hN hI h_step_26231 start num ψ hψ hnum h_step_43690 hst hap D J
      h_step_48060
    let AuxStruct101 : aux_sym_2318 L β₀ 12 a c₁ B :=
      { x := x, η := η, K := K, w := w, sc := sc, h := h, q := q, fld_337 := inferInstance, N := N, I := I,
        aux_sym_7739 := aux_sym_7739, start := start, num := num, ψ := ψ, D := D, J := J, fld_2507 := h_step_21851, fld_1681 := h_step_29774, aux_sym_8422 := hK,
        aux_sym_4392 := hS, log_fld_26 := aux_sym_1386, aux_sym_1894 := aux_sym_5010, aux_sym_9794 := hN, aux_sym_4974 := hI, finset_card_fld := h_step_26231, fld_838 := hψ,
        num_le := hnum, ψ_zero := h_step_43690, aux_sym_10469 := hst, aux_sym_6434 := hap, aux_sym_10807 := h_step_48060 }
    by_cases hI0 : I = 0
    · exact aux_sym_2318.alg_hom_exp_le_lem_6 AuxStruct101 hI0 K₀ _
    · obtain ⟨R⟩ := hx₁ AuxStruct101 (le_of_max_le_left hx) (Nat.one_le_iff_ne_zero.mpr hI0)
      exact hx₂ AuxStruct101 R (le_of_max_le_right hx)
  · refine ⟨0, fun B => ⟨1, ?_⟩⟩
    intro x hx η h_step_21851 h_step_29774
    have h1 : (1 : ℝ) ≤ x ^ (-a) := Real.one_le_rpow hx (by linarith)
    linarith

end aux_sym_10207
