module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberField179
public import Proofs.Measure.MeasureGaloisNumberFieldNe
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs1073
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_of_alg_hom_lem_6 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n : ℕ) {q q' : ℕ} [NeZero q]
    [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ] (Y : aux_sym_1797 → aux_sym_8728 w.D q') (X : κ → aux_sym_1797 → aux_sym_8728 w.D q)
    (hU : AuxNs2909 (aux_sym_352 Y fun o k => X k o)) (k : κ) (τ : L ≃ₐ[ℚ] L) :
    aux_sym_297 (fun o => w.aux_sym_3555 P n (τ • w.algHomDef_175 1 (X k) o) ≠
      w.aux_sym_3555 P n (τ • aux_sym_1850 (w.aux_decl_33 1) (w.auxDef_6287 1 (X k) (fun o' => -w.algHomDef_175 1 Y o') o)) + w.aux_sym_3555 P n (τ • w.algHomDef_175 1 Y o)) ≤
      (Fintype.card w.D : ℝ) * q' / q := by
  classical
  set A : aux_sym_1797 → aux_sym_8728 w.D q := w.auxDef_6287 1 (X k) (fun o' => -w.algHomDef_175 1 Y o') with hA
  obtain ⟨hY, h_step_275, h_step_23585⟩ := aux_sym_4249.aux_sym_1256.aux_sym_3104.1 (aux_lem_29902 w Y X hU)
  have h_step_5159 : AuxNs2909 A :=
    ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := fun k o => w.auxDef_6287 1 (X k) (fun o' => -w.algHomDef_175 1 Y o') o)).1 h_step_275).1 k
  have h_step_32590 : Indep A Y :=
    (h_step_23585.mono (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 Y) (fun o o' h => congrFun h k)).symm
  have h_step_44914 : AuxNs2909 (aux_sym_352 A Y) := aux_sym_4249.aux_sym_1256.aux_sym_3104.2 ⟨h_step_5159, hY, h_step_32590⟩
  have hw := aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs194.card_le_lem_227 w h_step_44914 1
  have h_step_14939 : w.auxDef_6287 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.algHomDef_175 1 Y o) = X k := by
    funext o j
    show (X k o + zmodDef_268 (w.aux_decl_33 1) q (-aux_sym_1850 (w.aux_decl_33 1) (Y o))) j +
      zmodDef_268 (w.aux_decl_33 1) q (((1 : ℤ) : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (Y o)) j = X k o j
    simp only [zmodDef_268, Int.cast_one, one_mul, Pi.add_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
      Int.cast_neg]
    ring
  calc aux_sym_297 _ ≤ aux_sym_297 (fun o => w.algHomDef_175 1 (w.auxDef_6287 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.algHomDef_175 1 Y o)) o ≠
        w.algHomDef_175 1 A o + ((1 : ℤ) : 𝓞 L) * w.algHomDef_175 1 Y o) := by
        refine aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun o aux_sym_8036 heq => aux_sym_8036 ?_
        rw [h_step_14939] at heq
        simp only [Int.cast_one, one_mul] at heq
        rw [heq, smul_add, map_add]
    _ ≤ _ := by simpa using hw

end aux_sym_10207.AuxNs205.AuxNs1073
