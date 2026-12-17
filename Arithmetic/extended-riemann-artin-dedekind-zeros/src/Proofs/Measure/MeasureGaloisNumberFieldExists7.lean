module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldExists8
public import Proofs.Measure.MeasureGaloisNumberField179
public import Proofs.Measure.MeasureGaloisNumberField193
public import Proofs.Measure.MeasureGaloisNumberFieldLe4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs100
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_lem_126 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n q q' : ℕ} [NeZero q] [NeZero q']
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] (aux_sym_2075 : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (h_step_8840 : (P : ℕ) ^ n ≤ q')
    (X : aux_sym_1797 → aux_sym_8728 w.D q') (h_step_54834 : κ → aux_sym_1797 → aux_sym_8728 w.D q) (hU : AuxNs2909 (aux_sym_352 X fun o k => h_step_54834 k o)) :
    ∃ E' : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q') E' (fun _ => w.algHomDef_175 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o) ∧
      AuxNs2909 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.aux_sym_3555 P n (i.2 • aux_sym_1850 (w.aux_decl_33 1) (w.auxDef_6287 1 (h_step_54834 i.1) (fun o' => -w.algHomDef_175 1 X o') o))) ∧
      w.algHomZmodDef_5 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q)
        (fun i o => E' ((), i.2) o + w.aux_sym_3555 P n (i.2 • aux_sym_1850 (w.aux_decl_33 1) (w.auxDef_6287 1 (h_step_54834 i.1) (fun o' => -w.algHomDef_175 1 X o') o)))
        (fun k => w.algHomDef_175 1 (h_step_54834 k)) := by
  classical
  have hD := AuxNs1073.aux_lem_29902 w X h_step_54834 hU
  obtain ⟨hX, h_step_1139, h_step_27813⟩ := aux_sym_3104.1 hD
  obtain ⟨E', h_step_42058, hind⟩ := AuxNs1073.alg_hom_zmod_exists_lem w hP n h_step_8840 hX h_step_27813
  have h_step_311 := h_step_42058
  unfold aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomZmodDef_5 at h_step_311
  have h_step_5812 := AuxNs1073.alg_hom_of_zmod_card_lem w hP aux_sym_2075
    (fun k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o')) h_step_1139 E' (by convert h_step_311.1) hind
  refine ⟨E', h_step_42058, hind, by convert h_step_5812, ?_⟩
  unfold aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomZmodDef_5
  refine ⟨by convert h_step_5812, fun k τ' => ?_⟩
  dsimp only
  have h1 := h_step_311.2 () τ'
  have h2 := AuxNs1073.card_le_of_alg_hom_lem_6 w hP n X h_step_54834 hU k τ'
  refine le_trans (AuxNs325.aux_le_lem_2945 (B := fun o => E' ((), τ') o ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 X o))
    (C := fun o => w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (h_step_54834 k) o) ≠
      w.aux_sym_3555 P n (τ' • aux_sym_1850 (w.aux_decl_33 1) (w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) +
        w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 X o)) ?_) (add_le_add h1 h2)
  intro o hB hC hA
  apply hA
  push_neg at hB hC
  rw [hC, hB, add_comm]

end aux_sym_10207.AuxNs205.MeasureGaloisNs100
