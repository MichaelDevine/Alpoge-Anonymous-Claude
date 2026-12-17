module

public import Proofs.Measure.MeasureGaloisNumberField121
public import Proofs.Measure.MeasureGaloisNumberFieldExists16
public import Proofs.Measure.MeasureGaloisNumberField17
public import Proofs.Measure.MeasureGaloisNumberFieldLe18
public import Proofs.Measure.MeasureGaloisNumberFieldEq111
public import Proofs.General.CardEq
public import Proofs.Measure.MeasurableMeasureGalois7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_lem_23048 {E : AuxNs3964 L} (F : E.AuxNs1635) (j : Fin F.S.r) : E.AuxNs421 F.m' F.r (F.S.N j) := by
  have hj := j.isLt
  have hr := F.r_eq
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have h_step_42166 : 1 ≤ E.Υ := Nat.one_le_pow _ _ hP0
  have h_step_40752 : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.aux_sym_7409
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.aux_sym_9979 P hP
    linarith [(E.sc.aux_sym_7862 P hP).2]
  have aux_sym_3331 : F.S.N F.r ≤ F.S.N j := by
    unfold aux_sym_141.AuxNs5544.AuxNs6424.N
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by rw [F.aux_sym_5281]; exact hP0) ?_)
    have : F.S.r - F.r ≤ F.S.r - (j : ℕ) := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  have hU := F.aux_sym_2393
  have h_step_11678 := F.aux_sym_9825
  have h_step_50477 : (1 : ℝ) ≤ (E.P : ℝ) ^ F.r := one_le_pow₀ (by exact_mod_cast hP0)
  have h_step_31370 : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ h_step_40752
  have h_step_51132 : (0 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by positivity
  have h_step_38269 : (F.S.aux_sym_3030 : ℝ) ≤ F.S.N j := by
    have h1 : F.S.aux_sym_3030 ≤ E.Υ * F.S.aux_sym_3030 := Nat.le_mul_of_pos_left _ h_step_42166
    exact_mod_cast h1.trans (hU.trans aux_sym_3331)
  have h_step_34892 : E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 ≤ F.S.N j := h_step_11678.trans h_step_38269
  refine ⟨?_, ?_, (F.side j (by omega)).2.2⟩
  · calc E.sc.Y ^ F.m' * (E.Υ : ℝ) ^ 2 = E.sc.Y ^ F.m' * 1 * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_50477 (by linarith)) h_step_51132
      _ ≤ F.S.N j := h_step_34892
  · have : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.N j := by
      push_cast
      calc (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 = 1 * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by ring
        _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_31370 (by positivity)) h_step_51132
        _ ≤ F.S.N j := h_step_34892
    exact_mod_cast this

theorem aux_sym_8686 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) → aux_sym_6129 (E.S.aux_sym_27 (u₀ F)) (E.S.aux_sym_27 (aux_sym_6227 F)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨κ, aux_sym_10075, hT⟩ := AuxNs3976.aux_le_lem_6244 (L := L)
  obtain ⟨k₁, h_step_42461, hO⟩ := card_le_lem_402 (L := L) (κ + 1) k
  obtain ⟨aux_sym_2847, hR⟩ := AuxNs3976.aux_exists_lem_258 (L := L) hH k₁
  obtain ⟨cH, h_step_33646⟩ := AuxNs3976.aux_sym_1041 (L := L)
  refine ⟨0, max (max aux_sym_10075 h_step_42461) (max aux_sym_2847 cH), fun E hE F _ => ?_⟩
  have h_step_25955 : E.AuxNs149 aux_sym_10075 := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_34371 : E.AuxNs149 h_step_42461 := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_6700 : E.AuxNs149 aux_sym_2847 := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_step_15213 : E.AuxNs149 cH := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hTi, hN, h_step_38548⟩ := hT E h_step_25955 F
  obtain ⟨Ê, h_step_47753, h_step_53101⟩ := h_step_33646 E h_step_15213 F
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have h_step_18502 : (F.m' : ℝ) ≤ E.Z := F.fld_2145
  have h_step_25315 : (F.r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.r_le) h_step_18502
  have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_fin, F.r_eq]
    exact h_step_25315.trans (le_self_pow₀ aux_sym_1266 (Nat.succ_ne_zero κ))
  have h_step_19514 : (F.r : ℝ) ≤ E.Z ^ 3 := h_step_25315.trans (le_self_pow₀ aux_sym_1266 (by norm_num))
  have hN' : aux_sym_2804 (aux_sym_6227 F) ≤ E.Z ^ (κ + 1) := hN.trans (pow_le_pow_right₀ aux_sym_1266 (Nat.le_succ κ))
  have h_step_20527 : ∀ j : Fin F.S.r, E.AuxNs2627 F.m' (F.e j) (F.S.N j) := fun j =>
    ⟨le_trans F.fld_1701 F.aux_sym_2600, F.fld_2649, h_step_18502, AuxNs2764.AuxNs1879.aux_lem_20776 F j,
      F.adm j (by have := j.isLt; have := F.r_eq; omega)⟩
  have aux_sym_5952 : E.auxDef_4480 (fun j : Fin F.S.r => F.X.X' j) := AuxNs2909.aux_decl_90 (F.X.aux_lem_18355 F.S.r le_rfl)
  exact hO E h_step_34371 F.m' F.r (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j) Ê
    (fun ω (j : Fin F.S.r) => aux_sym_9732 F j ω) (aux_sym_6227 F) hcard h_step_18502 h_step_19514 h_step_20527 (fun j => hR E h_step_6700 F j) (aux_lem_23048 F) aux_sym_5952 h_step_47753 h_step_53101
    hTi hN' h_step_38548

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336

end
