module
public import Proofs.Measure.MeasureZmodPrime76
public import Proofs.Measure.MeasurePrimeNnreal5
public import Proofs.Measure.MeasurePrimeNnreal3
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureMatrixDet31

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1876
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem eq_of_nnreal_lem_77 (γ : ℝ → ℝ≥0) : auxDef_280 r 1 γ + auxDef_280 r 1 γ ∘ Fin.rev = aux_sym_10817 r 1 γ := by
  funext i j μ
  have hi := i.isLt
  simp only [auxDef_280, aux_sym_10817, Pi.add_apply, Function.comp_apply, Pi.smul_apply, Fin.val_rev]
  rw [← add_nsmul]
  congr 1
  omega

theorem aux_lem_28620 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) {u v : AuxNs269} (huv : AuxNs269.aux_sym_205 p u ≠ AuxNs269.aux_sym_205 p v) :
    aux_sym_6440.aux_sym_9799 (aux_sym_283 S U lam ι r u) (aux_sym_283 S U lam ι r v) := by
  have aux_sym_9255 : aux_sym_6440.aux_sym_9799 (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) :=
    (S.aux_lem_12406 h_step_6258 0 (r + 1)).1
  have aux_sym_5822 := aux_lem_14290 S (r := r) (ι := ι) hW hUo hUI h_step_6258 u
  have aux_sym_878 := aux_lem_14290 S (r := r) (ι := ι) hW hUo hUI h_step_6258 v
  have hsum : zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v ⊞₂ zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) u =
      (r : ℝ≥0) • S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
    obtain ⟨C, hC, e⟩ := aux_sym_10207.AuxNs829.matrix_det_eq_lem_83 S (aux_lem_3949 hW hUo hUI) (aux_lem_3949 hW hUo hUI)
      aux_lem_26106.1 aux_lem_26106.1 aux_lem_29704 huv
    rw [e, eq_of_nnreal_lem_77]
    exact MeasureMatrixNs15.nnreal_of_matrix_det_lem S hW hUo hUI h_step_6258 hC
  unfold aux_sym_6440.aux_sym_9799 aux_sym_283
  set N := S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1) with hN
  set Z := S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) with aux_sym_5944
  set A := zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) u with hA
  set B := zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v with hB
  set t : ℝ≥0 := (r : ℝ≥0) / 2 with ht
  have h' : aux_sym_6440.aux_sym_9799 (t • N) (t • Z) := aux_sym_9255.symm.smul t
  have h_step_13721 : aux_sym_6440.AuxNs5301 (t • N) (t • Z) A := aux_sym_6440.aux_sym_9799.of_nnreal_lem_149 aux_sym_9255.symm aux_sym_5822 t
  have h_step_25740 : aux_sym_6440.AuxNs5301 (t • N) (t • Z) B := aux_sym_6440.aux_sym_9799.of_nnreal_lem_149 aux_sym_9255.symm aux_sym_878 t
  have h_step_42282 : aux_sym_6440.AuxNs5301 (t • N) (t • Z) (t • N) := aux_sym_6440.aux_sym_9799.aux_sym_5519 h'
  calc A ⊞₂ t • N ⊞₂ (B ⊞₂ t • N) = A ⊞₂ t • N ⊞₂ B ⊞₂ t • N :=
        (aux_sym_6440.aux_sym_9799.aux_eq_lem_3409 h' (aux_sym_6440.aux_sym_9799.aux_lem_29127 h' h_step_13721 h_step_42282) h_step_25740).symm
    _ = B ⊞₂ A ⊞₂ t • N ⊞₂ t • N := by
        rw [aux_sym_10020.aux_sym_7494 (A ⊞₂ t • N) B, ← aux_sym_6440.aux_sym_9799.aux_eq_lem_3409 h' h_step_25740 h_step_13721]
    _ = B ⊞₂ A ⊞₂ (t • N ⊞₂ t • N) := aux_sym_6440.aux_sym_9799.aux_eq_lem_3409 h' (aux_sym_6440.aux_sym_9799.aux_lem_29127 h' h_step_25740 h_step_13721) h_step_42282
    _ = (r : ℝ≥0) • Z ⊞₂ (r : ℝ≥0) • N := by
        rw [hsum, aux_sym_10020.aux_sym_2792, ht, add_halves]
    _ = 0 := by
        rw [← aux_sym_10020.aux_sym_7451, show Z ⊞₂ N = 0 from aux_sym_9255, aux_sym_10020.eq_zero_of_nnreal_lem]

end aux_sym_10207.AuxNs829.AuxNs1876
