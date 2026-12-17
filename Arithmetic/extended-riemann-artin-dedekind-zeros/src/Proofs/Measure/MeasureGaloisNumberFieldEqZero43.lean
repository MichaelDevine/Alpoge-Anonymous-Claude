module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberFieldLe298

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs85
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_zero_of_zmod_nnreal_lem_5 (w : AuxNs1686 L) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, AuxNs5949 n (A i)) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o i => E i o) {Γ : Type}
    {Z : aux_sym_1797 → Γ} (h_step_26938 : Indep (fun o i => E i o) Z) :
    aux_sym_6129 (aux_sym_9505 (w.A.res P) Z) (w.aux_sym_345.aux_decl_413 P n A E) = 0 := by
  have h_step_14909 : w.aux_sym_345.aux_decl_413 P n A E =
      (w.aux_sym_345.core P).aux_decl_62 (aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P hP) n A fun o i => E i o) := by
    unfold aux_sym_9833.AuxNs1686.aux_decl_413 aux_sym_9833.Cone.aux_decl_413
    simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos hP]
    exact (aux_sym_4249.aux_sym_1256.AuxNs6342.eq_of_finset_lem_145 _ _ _ _).symm
  rw [h_step_14909]
  show aux_sym_6129 (aux_sym_9505 (w.aux_sym_345.A.res P) Z) _ = 0
  rw [← (w.aux_sym_345.core P).aux_eq_lem_12468 h_step_26938.2.1, ((w.aux_sym_345.core P).aux_eq_lem_14581 _ _).1, aux_sym_876]
  have h_step_50400 := aux_sym_9833.Cone.aux_lem_11819 (w.aux_sym_345.sys P hP) hA
  exact aux_eq_zero_lem_338 h_step_26938 (h_step_50400.aux_sym_3123 _ hE) (aux_sym_9833.Cone.aux_lem_11205 (w.aux_sym_345.sys P hP) hA hE) (aux_sym_9660 h_step_26938.2.1)

end aux_sym_10207.AuxNs205.MeasureGaloisNs85
