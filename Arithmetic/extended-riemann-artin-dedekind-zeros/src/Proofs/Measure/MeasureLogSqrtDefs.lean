module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasureZmodLog13
public import Proofs.General.AuxLemmas1411

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

structure AuxNs3481 (ce c C₀ : ℕ) (B x h_step_41925 Θ : ℝ) (sc : AuxStruct286) (h η : ℝ) (M : ℕ) : Prop where
  aux_sym_4392 : AuxNs4777.LogStruct9 ce c B x sc h
  step : AuxNs259.LogStruct c Θ sc h η M
  fld_1884 : 100 ≤ h_step_41925
  fld_583 : h_step_41925 ≤ Θ
  fld_2681 : 0 < η
  fld_1681 : η ≤ h_step_41925 ^ (-(C₀ : ℝ))
  aux_sym_4386 : sc.n * Real.log sc.Y ≤ h_step_41925
  hT : Real.log (h * sc.T) ≤ h_step_41925
  log_fld_44 : c * Real.log (h * sc.T) ≤ sc.n

theorem AuxNs3481.mono {ce c c' C₀ C₀' : ℕ} {B x h_step_41925 Θ : ℝ} {sc : AuxStruct286} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x)
    (hc : c' ≤ c) (hC : C₀' ≤ C₀) (hM : M' ≤ M) (s : AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η M) :
    AuxNs3481 ce c' C₀' B x h_step_41925 Θ sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.aux_sym_4392.fld_2143
  have h_step_36435 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have h_step_44881 : (1 : ℝ) ≤ h_step_41925 := le_trans (by norm_num) s.fld_1884
  refine ⟨AuxStruct21.aux_lem_30996 hx hc s.aux_sym_4392, { s.step with
      pow_le := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
      names := (Nat.cast_le.mpr hM).trans s.step.names }, s.fld_1884, s.fld_583, s.fld_2681, ?_, s.aux_sym_4386, s.hT, ?_⟩
  · refine s.fld_1681.trans (Real.rpow_le_rpow_of_exponent_le h_step_44881 ?_)
    have : (C₀' : ℝ) ≤ C₀ := Nat.cast_le.mpr hC
    linarith
  · have : (c' : ℝ) ≤ c := Nat.cast_le.mpr hc
    nlinarith [s.log_fld_44]

theorem AuxNs3481.pow {ce c C₀ j : ℕ} {B x h_step_41925 Θ : ℝ} {sc : AuxStruct286} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x) (hj : 1 ≤ j)
    (hM : (M' : ℝ) ≤ Θ ^ j) (s : AuxNs3481 ce (c * j) C₀ B x h_step_41925 Θ sc h η M) :
    AuxNs3481 ce c C₀ B x h_step_41925 (Θ ^ j) sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.aux_sym_4392.fld_2143
  have h_step_36435 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have h_step_12723 : Θ ≤ Θ ^ j := le_self_pow₀ hΘ (by omega)
  have hcj : c ≤ c * j := Nat.le_mul_of_pos_right c hj
  refine ⟨AuxStruct21.aux_lem_30996 hx hcj s.aux_sym_4392, { s.step with
      ge := s.step.ge.trans h_step_12723
      pow_le := by rw [← pow_mul, mul_comm]; exact s.step.pow_le
      names := hM
      eta := s.step.eta.trans h_step_12723
      aux_sym_4386 := s.step.aux_sym_4386.trans h_step_12723
      hT := s.step.hT.trans h_step_12723 }, s.fld_1884, s.fld_583.trans h_step_12723, s.fld_2681, s.fld_1681, s.aux_sym_4386, s.hT, ?_⟩
  have : (c : ℝ) ≤ ((c * j : ℕ) : ℝ) := Nat.cast_le.mpr hcj
  nlinarith [s.log_fld_44]

structure aux_decl_773 (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427) (k₀ : ℤ) (e e₂ : ℕ) (D R o S Λ em lo U δ δ₁ : ℝ) where
  u : AuxStruct302 w (Box fun _ : aux_sym_4585 Φ β r => 2 ^ e)
  rat : AuxNs243 u R D o
  mod : AuxNs462 u S Λ em
  abv : aux_sym_7357.AuxNs6750 sc (fun x : aux_sym_4585 Φ β r => (auxDef_6766 (β := β) h η h_step_51540 x).aux_sym_3831 h η) u lo U δ
  upper : ∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc (2 ^ e₂) ((auxDef_1082 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) →
    Le zmodDef_292 u (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302) (δ₁ * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))

structure LogSqrtNnrealStruct (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (θ : ℝ≥0)
    (K P : σ → aux_sym_2427) (e ex e₃ : ℕ) (D R o ε S Λ em lo U δ δ₁ : ℝ) where
  st : AuxStruct23 w sc h η (Sum.elim (nnrealDef_87 θ K) P) (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex)) D R o ε
  mod : AuxNs462 st.y S Λ em
  aux_sym_4773 : ∀ (aux_sym_10384 : σ → ℕ) [∀ i, NeZero (aux_sym_10384 i)], (∀ i, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ aux_sym_10384 i) →
    (∀ i, lo ≤ Real.log (aux_sym_10384 i) ∧ Real.log (aux_sym_10384 i) ≤ U) → ∀ J : ∀ i, w.AuxNs3805 sc (aux_sym_10384 i) (aux_sym_9581 h η P i),
      Le zmodDef_181 (AuxStruct302.aux_decl_151 fun i => (J i).toAuxStruct96.toAuxStruct302) st.y (δ * Real.sqrt (Fintype.card σ))
  upper : ∀ h_step_42203 : ∀ i, ZmodDistLogStruct2 w sc (2 ^ e₃) (aux_sym_9581 h η P i), (∀ i, aux_sym_7357.ZmodNnrealStruct (h_step_42203 i)) →
    Le zmodDef_193 st.y (AuxStruct302.aux_decl_151 fun i => (h_step_42203 i).toAuxStruct302) (δ₁ * Real.sqrt (Fintype.card σ))

end aux_sym_10207.AuxNs200.AuxNs1625
