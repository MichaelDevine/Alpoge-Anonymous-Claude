module

public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.Finset.FinsetCardIUnionNe
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.MeasureGaloisNs20

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_6343 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {r : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q₁ m : ℕ}
    [NeZero q₁] [NeZero m] (X : Fin (r + 1) × ν → aux_sym_1797 → aux_sym_8728 w.D q₁) (T : aux_sym_1797 → Fin (r + 1) × ν → aux_sym_8728 w.D m)
    (hU : AuxNs2909 (aux_sym_352 (fun o x => X x o) T)) {S : ℝ} (hH : H (aux_sym_352 (fun o x => X x o) T) ≤ S ^ 2) (B : aux_sym_788)
    (j : Fin (r + 1)) (hB : B.Is (aux_sym_352 T fun o (x : {x : Fin (r + 1) × ν // x.1 < j}) => X x o)) :
    aux_sym_2804 (B.top w.W) ^ 2 ≤ S ^ 2 := by
  rw [hB.top, aux_eq_lem_12804 hB.aux_decl_367]
  refine (aux_sym_9833.log_card_le_lem_38 hB.aux_decl_367).trans ?_
  have hsurj : Function.Surjective (fun p : (Fin (r + 1) × ν → aux_sym_8728 w.D q₁) ×
      (Fin (r + 1) × ν → aux_sym_8728 w.D m) =>
      (p.2, fun x : {x : Fin (r + 1) × ν // x.1 < j} => p.1 x.1)) := by
    rintro ⟨t, g⟩
    refine ⟨(fun x => if hx : x.1 < j then g ⟨x, hx⟩ else 0, t), Prod.ext rfl (funext fun x => ?_)⟩
    exact dif_pos x.2
  have hc := Fintype.card_le_of_surjective _ hsurj
  calc Real.log (Fintype.card ((Fin (r + 1) × ν → aux_sym_8728 w.D m) ×
        ({x : Fin (r + 1) × ν // x.1 < j} → aux_sym_8728 w.D q₁)))
      ≤ Real.log (Fintype.card ((Fin (r + 1) × ν → aux_sym_8728 w.D q₁) ×
        (Fin (r + 1) × ν → aux_sym_8728 w.D m))) :=
        Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
    _ = H (aux_sym_352 (fun o x => X x o) T) := (AuxNs2909.H hU).symm
    _ ≤ S ^ 2 := hH

end aux_sym_10207.AuxNs214.MeasureGaloisNs20
