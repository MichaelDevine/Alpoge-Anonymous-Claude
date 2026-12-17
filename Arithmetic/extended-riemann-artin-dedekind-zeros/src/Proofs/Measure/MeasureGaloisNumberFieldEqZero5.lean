module

public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberFieldEq111
public import Proofs.Measure.MeasureGaloisNumberField200
public import Proofs.Measure.MeasureGaloisNumberFieldLt10
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero36

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nnreal_eq_zero_lem_19 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      aux_sym_6129 (E.S.aux_sym_27 (F.aux_sym_3549 j)) (E.S.aux_sym_27 (F.aux_sym_4159 w)) ≤ (E.Z ^ k)⁻¹ ∧ -(E.Z ^ k)⁻¹ ≤ aux_sym_6129 (F.aux_sym_3549 j) (F.aux_sym_4159 w) := by
  intro κ k
  obtain ⟨k', c₁, h_step_16706⟩ := card_le_lem_402 (L := L) (κ + 1) k
  obtain ⟨c₂, h_step_29834⟩ := aux_exists_lem_144 hH k'
  obtain ⟨c₃, h_step_20527⟩ := aux_le_lem_6974 (L := L)
  obtain ⟨c₄, h_step_29593⟩ := nnreal_eq_zero_lem_7 (L := L) κ
  obtain ⟨h_step_17870, h_step_34781⟩ := AuxNs1486.aux_le_lem_4934 (L := L)
  obtain ⟨c₆, h_step_15150⟩ := AuxNs1486.aux_lem_33412 hH κ k
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max h_step_17870 c₆)))), ?_⟩
  intro E hE F hM w j hw1 h_step_10780
  refine ⟨?_, h_step_15150 E (AuxNs149.mono (by simp) hE) F hM w j hw1 h_step_10780⟩
  obtain ⟨h_step_34073, h_step_51285, -, -⟩ := h_step_20527 E (AuxNs149.mono (by simp) hE) F
  obtain ⟨h_step_38483, -⟩ := h_step_29834 E (AuxNs149.mono (by simp) hE) F
  obtain ⟨h_step_55425, -, h_step_14260⟩ := h_step_29593 E (AuxNs149.mono (by simp) hE) F hM w hw1
  obtain ⟨Ê, h_step_30576, h_step_11285⟩ := h_step_34781 E (AuxNs149.mono (by simp) hE) F j
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hm1 : (1 : ℝ) ≤ F.m := by exact_mod_cast F.fld_1701
  have hrm : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have h_step_38147 : (F.m : ℝ) ≤ E.Z := F.fld_90
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_unit, Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  have h_step_19514 : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h4 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h_step_52626 : 2 * E.Z ≤ E.Z ^ 3 := by
      have : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
      rw [this]
      nlinarith
    push_cast
    linarith
  have h_step_47659 : E.auxDef_4480 (fun _ : Unit => E.aux_sym_10502 F.X (F.aux_sym_2741 j)) :=
    aux_sym_1069.aux_lem_17925 ((aux_lem_6457 F).2.2.1 j) (Equiv.funUnique Unit _).symm
  have key := h_step_16706 E (AuxNs149.mono (by simp) hE) (ν := Unit) F.m (2 * F.r) (fun _ => F.c) (fun _ => F.q)
    (fun _ => E.aux_sym_10502 F.X (F.aux_sym_2741 j)) (fun _ => Ê) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.aux_sym_2741 i.1 ω))
    (F.aux_sym_4159 w) hcard h_step_38147 h_step_19514 (fun _ => h_step_34073 F.c (by simp) F.q (by simp)) (fun _ => h_step_38483)
    (fun _ => h_step_51285 F.q (by simp)) h_step_47659 h_step_30576 (fun _ => h_step_11285) h_step_55425 h_step_14260 (AuxNs1486.ne_of_nnreal_lem_3 E F w j h_step_10780)
  have hsum : E.finsetDef_88 (fun _ : Unit => F.c) (fun _ => F.q) (fun _ => E.aux_sym_10502 F.X (F.aux_sym_2741 j)) = F.aux_sym_3549 j := by
    simp only [finsetDef_88, Finset.univ_unique, aux_eq_lem_1467, AuxNs6642.aux_sym_3549]
  rw [hsum] at key
  exact key

end aux_sym_10207.AuxNs3964

end
