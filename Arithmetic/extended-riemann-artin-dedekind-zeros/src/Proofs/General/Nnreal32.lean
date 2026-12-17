module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.General.ExpLogSqrt5
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs259

theorem aux_lem_6523 {ce c c' : ℕ} {B x : ℝ} {sc : AuxStruct286} {h : ℝ} (hS : AuxNs4777.LogStruct9 ce c B x sc h)
    (hx : 0 ≤ x) (aux_sym_9572 : 1 ≤ sc.T) (hc : c' ≤ c) : AuxNs4777.LogStruct9 ce c' B x sc h := by
  have h_step_13241 : 1 ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_23650 : 1 ≤ h := h_step_13241.trans hS.fld_2143
  have h_step_36435 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have aux_sym_4939 : 1 ≤ sc.G := (one_le_pow₀ h_step_36435).trans hS.fld_2759
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  refine { hS with aux_sym_5686 := ?_, fld_2143 := ?_, aux_sym_4805 := ?_, fld_1990 := ?_, thin := ?_, fld_2759 := ?_, fld_1383 := ?_ }
  · rcases le_total x 1 with hx1 | hx1
    · exact (pow_le_one₀ hx hx1).trans aux_sym_9572
    · exact (pow_le_pow_right₀ hx1 hc).trans hS.aux_sym_5686
  · exact (pow_le_pow_right₀ aux_sym_9572 hc).trans hS.fld_2143
  · exact (pow_le_pow_right₀ h_step_36435 hc).trans hS.aux_sym_4805
  · exact (pow_le_pow_right₀ h_step_36435 hc).trans hS.fld_1990
  · have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos aux_sym_4786 c') (pow_le_pow_right₀ aux_sym_9572 hc)
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ h_step_36435 hc).trans hS.fld_2759
  · exact (pow_le_pow_right₀ aux_sym_4939 hc).trans hS.fld_1383

theorem AuxNs3334.mono {ce C c C' c' : ℕ} {B x : ℝ} {sc : AuxStruct286} {h η ε Θ : ℝ} {m κ kl aux_sym_2565 N R : ℕ}
    (hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R) (hx : 0 ≤ x) (hC : C' ≤ C) (hc : c' ≤ c) :
    AuxNs3334 ce C' c' B x sc h η ε Θ m κ kl aux_sym_2565 N R := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  have aux_sym_9572 : 1 ≤ sc.T := (one_le_pow₀ h_step_36657).trans hS.fld_2450
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  obtain ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768, aux_sym_2875, aux_sym_4409, aux_sym_1230⟩ := hS.wide
  have h_step_10953 : 1 ≤ (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β := (one_le_pow₀ aux_sym_9572).trans aux_sym_9490
  have h_step_45884 : 1 ≤ (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have hκ : 1 ≤ κ := by
    rw [hS.fld_690]
    exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2)
  have h_step_24126 : (1 : ℝ) ≤ (κ : ℝ) * m :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hκ) (Nat.one_le_cast.mpr hS.m_pos)
  have h_step_27643 : (C' : ℝ) ≤ C := Nat.cast_le.mpr hC
  refine
    { hS with
      aux_sym_4392 := aux_lem_6523 hS.aux_sym_4392 hx aux_sym_9572 hc
      wide := ?_
      aux_sym_8111 := ?_
      fld_2450 := ?_
      fld_1783 := ?_
      aux_sym_3267 := ?_
      fld_1518 := ?_ }
  · refine ⟨aux_sym_3055, aux_sym_2416, (pow_le_pow_right₀ aux_sym_9572 hc).trans aux_sym_9490, (pow_le_pow_right₀ h_step_45884 hc).trans aux_sym_4648,
      (pow_le_pow_right₀ h_step_45884 hc).trans h_step_39768, aux_sym_2875, ?_, aux_sym_1230⟩
    have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos aux_sym_4786 c') (pow_le_pow_right₀ aux_sym_9572 hc)
    intro P hP
    obtain ⟨h1, h2⟩ := aux_sym_4409 P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ h_step_45884 hc).trans hS.aux_sym_8111
  · exact (pow_le_pow_right₀ h_step_36657 hc).trans hS.fld_2450
  · exact h_step_27643.trans hS.fld_1783
  · refine le_trans ?_ hS.aux_sym_3267
    have hε := hS.ε_pos
    have h1 : ((C' : ℝ) / ε) ^ (2 * m) ≤ ((C : ℝ) / ε) ^ (2 * m) := by gcongr
    have h2 : ((κ : ℝ) * m) ^ C' ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ h_step_24126 hC
    have h3 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
    gcongr
  · refine le_trans ?_ hS.fld_1518
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_36657 hC) (NNReal.coe_nonneg _)

variable {w : aux_sym_9833.AuxNs1686}

theorem AuxNs5245.mono {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ}
    [NeZero q] [NeZero q₁] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e D' R' o' ν' lo' U' δ' h_step_32918 Λ' e' : ℝ}
    (I : AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e) (hD : D ≤ D') (hR : R ≤ R')
    (ho : o ≤ o') (hν : ν ≤ ν') (hlo : lo ≤ lo') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ h_step_32918)
    (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    ∃ I' : AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D' R' o' ν' lo' U' δ' h_step_32918 S Λ' e', I'.y = I.y := by
  refine
    ⟨{ fld_1735 := I.fld_1735
       fld_497 := I.fld_497
       fld_2099 := I.fld_2099
       fld_1798 := I.fld_1798
       y := I.y
       rat := AuxNs207.aux_lem_32701 I.rat hR hD ho
       aux_sym_9458 := I.aux_sym_9458.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => AuxNs207.aux_lem_29511 (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := AuxNs207.aux_lem_4921 I.mod hΛ he
       fld_1934 := I.fld_1934 }, rfl⟩
  intro Q _ hQ aux_sym_5417 J
  exact AuxNs207.aux_lem_29511 (I.abv Q hQ (fun α => ⟨hlo.trans (aux_sym_5417 α).1, (aux_sym_5417 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end aux_sym_10207.Base
