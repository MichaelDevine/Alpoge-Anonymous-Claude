module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureZmodEventuallyEq6
public import Proofs.Measure.MeasureZmodNnrealLe2
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasureZmodDist39

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureZmodNs58

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

def nnrealDef_61 (β : ℝ) (r : ℕ) (l : Fin (aux_sym_637 β r + 1)) : ℝ≥0 :=
  ((aux_sym_637 β r - l + r : ℕ) : ℝ≥0) / (((aux_sym_637 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r)

def aux_sym_3884 {Φ : Type} (h η β : ℝ) (r : ℕ) (h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427) : aux_sym_4585 Φ β r → ℕ → ℝ → ℝ≥0 :=
  fun x => nnrealDef_61 β r x.2 • (h_step_51540 x.1).aux_sym_3831 h η

theorem log_sqrt_eq_zero_lem_4 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {Q : ℕ} [NeZero Q],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_51540 α j k : ℝ) ≤ r * ((h_step_51540 α j k : ℝ) - h_step_51540 α (j + 1) k)) →
    (∀ α j k, h_step_51540 α j k ≤ AuxNs259.auxDef_13334 r η k₀ α.2 j k) → (∀ α j k, ¬ AuxNs259.expDef_75 η k → h_step_51540 α j k = 0) →
    h_step_38513 ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.AuxNs3805 sc Q ((h_step_51540 α).aux_sym_3831 h η),
      ∃ aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q (aux_sym_3884 h η β r h_step_51540 x),
        aux_sym_7087 (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)))
          (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506)
          ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc h_step_51540 Q _ hN hR h_step_43154 hle _ hlo hhi J
  have h_step_29987 : ∀ l : Fin (aux_sym_637 β r + 1), nnrealDef_61 β r l ≤ 1 := fun l => by
    unfold nnrealDef_61
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (show aux_sym_637 β r - (l : ℕ) + r ≤ aux_sym_637 β r - (l : ℕ) + 2 * r by omega)
  have h_step_6258 : ∀ x : aux_sym_4585 Φ β r, (nnrealDef_61 β r x.2 • h_step_51540 x.1).AuxNs149 r k₀ (logDef_79 η) := fun x =>
    MeasureZmodNs44.of_nnreal_lem_173 hN (i := x.1.2) _ (h_step_29987 x.2) (h_step_43154 x.1) (hle x.1)
  have h_step_36052 : ∀ x : aux_sym_4585 Φ β r, Nonempty (w.AuxNs3805 sc Q (aux_sym_3884 h η β r h_step_51540 x)) := fun x => by
    have hs := (hR.aux_sym_8401 _ (h_step_6258 x)).1 Q hlo hhi
    rw [MeasureZmodNs44.of_nnreal_lem_3] at hs
    exact hs
  refine ⟨fun x => (h_step_36052 x).some, ?_⟩
  set aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q (aux_sym_3884 h η β r h_step_51540 x) := fun x => (h_step_36052 x).some
  set s : ℝ := Real.sqrt (100 * sc.e * sc.T) with hs
  have hr1 := hN.fld_2639
  have h_step_22640 : (aux_sym_3513 β r : ℝ≥0) ≠ 0 := by
    unfold aux_sym_3513; exact_mod_cast (show aux_sym_637 β r + 2 * r ≠ 0 by omega)
  have hc : ∀ l : Fin (aux_sym_637 β r + 1), (aux_sym_3513 β r : ℝ≥0) * nnrealDef_89 β r l = ((aux_sym_637 β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold nnrealDef_89; rw [mul_div_cancel₀ _ h_step_22640]
  have hd : ∀ l : Fin (aux_sym_637 β r + 1),
      (((aux_sym_637 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) * nnrealDef_61 β r l = ((aux_sym_637 β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold nnrealDef_61; rw [mul_div_cancel₀]; positivity
  have h_step_42453 : ∀ x : aux_sym_4585 Φ β r,
      aux_sym_7087 (AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0) * nnrealDef_89 β r x.2) (J x.1).toAuxStruct96.toAuxStruct302)
        (AuxStruct302.smul ((((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) (aux_sym_2506 x).toAuxStruct96.toAuxStruct302)
        (2 * (aux_sym_3513 β r : ℝ) * s) := fun x X hX => by
    have hcd : ((aux_sym_3513 β r : ℝ≥0) * nnrealDef_89 β r x.2) • (h_step_51540 x.1).aux_sym_3831 h η =
        ((((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) • aux_sym_3884 h η β r h_step_51540 x := by
      show _ = _ • (nnrealDef_61 β r x.2 • _)
      rw [smul_smul, hc, hd]
    refine (MeasureZmodNs44.dist_le_of_zmod_nnreal_lem_11 (J x.1) (aux_sym_2506 x) _ _ hcd hX).trans ?_
    have h1 : (((aux_sym_3513 β r : ℝ≥0) * nnrealDef_89 β r x.2 : ℝ≥0) : ℝ) ≤ aux_sym_3513 β r := by
      rw [hc]; unfold aux_sym_3513; push_cast; exact_mod_cast (show aux_sym_637 β r - (x.2 : ℕ) + r ≤ aux_sym_637 β r + 2 * r by omega)
    have h2 : ((((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r : ℝ≥0) : ℝ) ≤ aux_sym_3513 β r := by
      have h2' : ((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ) + 2 * r ≤ (aux_sym_3513 β r : ℝ) := by
        unfold aux_sym_3513; exact_mod_cast (show aux_sym_637 β r - (x.2 : ℕ) + 2 * r ≤ aux_sym_637 β r + 2 * r by omega)
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h2'
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hL : ∀ X : aux_sym_1797 → aux_sym_4585 Φ β r → ZMod Q, AuxNs2909 X →
      (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302))).Y X =
        (AuxStruct302.aux_decl_151 fun x : aux_sym_4585 Φ β r =>
          AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0) * nnrealDef_89 β r x.2) (J x.1).toAuxStruct96.toAuxStruct302).Y X := fun X hX => by
    show (aux_sym_3513 β r : ℝ≥0) • _ = _
    rw [AuxNs1530.of_zmod_lem_162 _ X hX]
    show (aux_sym_3513 β r : ℝ≥0) • aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
    rw [aux_sym_9833.aux_sym_670]
    refine aux_eq_lem_11186 fun x _ => ?_
    show (aux_sym_3513 β r : ℝ≥0) • (nnrealDef_89 β r x.2 • _) = ((aux_sym_3513 β r : ℝ≥0) * nnrealDef_89 β r x.2) • _
    rw [mul_smul]
  have h_step_1806 : 2 * s ≤ aux_sym_7357.aux_decl_302 sc 1 := by
    have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
    have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := hR.env.aux_sym_4140.2.2
    have h_step_16651 : (400 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (400 : ℝ) ≤ 10 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.aux_sym_4140.1
    have key : 400 * sc.e * sc.T ≤ sc.T ^ (-(2 / 3) : ℝ) := by
      have h_step_9170 : sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-19 : ℝ) := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add aux_sym_4786, Real.rpow_one]
      have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
        rw [← Real.rpow_add aux_sym_4786]; norm_num
      have h_step_34892 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
        calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := (Real.rpow_pos_of_pos aux_sym_4786 _).le
      calc 400 * sc.e * sc.T ≤ 400 * (sc.T ^ (-20 : ℝ) * sc.T) := by
            have := sc.aux_sym_1729; nlinarith
        _ = sc.T ^ (-19 : ℝ) * 400 := by rw [h_step_9170]; ring
        _ ≤ sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := mul_le_mul_of_nonneg_left (h_step_16651.trans h_step_34892) hpos
        _ = _ := hsplit.symm
    have h2s : 2 * s = Real.sqrt (400 * sc.e * sc.T) := by
      have hA : (0 : ℝ) ≤ 100 * sc.e * sc.T := by have := sc.aux_sym_1729; positivity
      rw [hs, show (400 : ℝ) * sc.e * sc.T = 2 ^ 2 * (100 * sc.e * sc.T) by ring,
        Real.sqrt_mul' (2 ^ 2) hA, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2s]
    unfold aux_sym_7357.aux_decl_302
    calc Real.sqrt (400 * sc.e * sc.T) ≤ Real.sqrt (sc.T ^ (-(2 / 3) : ℝ)) := Real.sqrt_le_sqrt key
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  intro X hX
  rw [hL X hX]
  refine (AuxNs207.aux_sym_7087.aux_decl_151 h_step_42453 X hX).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρ : (0 : ℝ) ≤ aux_sym_3513 β r := by positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rw [show (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * (2 * (aux_sym_3513 β r : ℝ) * s) ^ 2 =
      (2 * (aux_sym_3513 β r : ℝ) * s) ^ 2 * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hcard : 0 ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := Real.sqrt_nonneg _
  calc 2 * (aux_sym_3513 β r : ℝ) * s * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))
      = (aux_sym_3513 β r : ℝ) * (2 * s) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by ring
    _ ≤ (aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by gcongr

end aux_sym_10207.AuxNs200.MeasureZmodNs58
