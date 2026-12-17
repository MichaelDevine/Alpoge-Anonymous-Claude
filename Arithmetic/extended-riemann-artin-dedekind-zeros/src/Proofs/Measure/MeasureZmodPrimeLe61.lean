module
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurePolyPrime4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem aux_le_lem_5971 {Γ : Type} {Y : aux_sym_1797 → Γ} (hY : Loc Y) {ξ ζ : aux_sym_3096 p W.M}
    (hξ : ∀ s, aux_sym_34 Y (ξ.aux_sym_347 s)) (hζ : ∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) ζ) : 0 ≤ aux_sym_6129 ξ ζ := by
  haveI : Infinite (OnePoint (aux_sym_7932 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hlim := AuxNs4528.tendsto_nhds_lem_252 (ξ := ξ) (η := ζ)
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_)
  have h1 := AuxNs4528.aux_le_lem_412 (ξ := AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (ξ.aux_sym_347 s)) (η := ζ) (s := s)
  rw [AuxNs4528.aux_eq_lem_12057] at h1
  exact (hζ _ ((hξ s).aux_lem_32935 hY)).trans h1

end aux_sym_10207.AuxNs829.AuxNs6437
