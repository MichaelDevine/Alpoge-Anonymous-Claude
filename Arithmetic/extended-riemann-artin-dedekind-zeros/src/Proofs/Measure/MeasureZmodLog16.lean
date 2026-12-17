module

public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureNnrealLe5
public import Proofs.Measure.MeasureNnreal4
public import Proofs.Measure.MeasureZmodFilter40
public import Proofs.Measure.MeasureMatrixFilter23
public import Proofs.Measure.MeasureFilterLog6
public import Proofs.Measure.MeasureFilterNnrealLe9
public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1422.MeasureZmodNs49
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem of_zmod_lem_26 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : aux_sym_142.auxDef_258 sc τ' y yp e) (he : e ≤ e') : aux_sym_142.auxDef_258 sc τ' y yp e' :=
  fun X hX => AuxNs26.AuxNs6603.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem aux_le_lem_849 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (h_step_20833 : (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    20 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 1 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_9897.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_19903 : (27 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (3 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h_step_20833 3
    norm_num at this ⊢
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le] at h_step_19903
  have hle : sc.T ^ ((1 / 1000 : ℝ) * ((3 : ℕ) : ℝ)) ≤ sc.T ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have he : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (2 / 3 : ℝ) / sc.T := by
    unfold aux_sym_7357.aux_decl_302
    rw [show sc.T ^ (2 / 3 : ℝ) / sc.T = sc.T ^ (2 / 3 : ℝ) * sc.T ^ (-1 : ℝ) by
      rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add aux_sym_4786]
    norm_num
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) aux_sym_4786.le

end aux_sym_10207.AuxNs200.AuxNs1422.MeasureZmodNs49

namespace aux_sym_10207.AuxNs200.AuxNs1422

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.aux_sym_86.AuxNs4733

theorem aux_exists_lem_525 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q : ℕ} [NeZero aux_sym_3342] [NeZero Q],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 → AuxNs6424 β r sc h_step_38513 US aux_sym_3342 Q →
    ∀ (aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 (aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)),
      aux_sym_142.auxDef_258 sc (sc.τ / sc.T) (aux_sym_7739 h η β r k₀ Q aux_sym_2506 α) (fun P => zmodNnrealFinsetDef_2 h η β r k₀ w sc.n (α.2 : ℕ) P)
          (11 * aux_sym_7357.aux_decl_302 sc 6) ∧
        AuxNs207.AuxNs243 (aux_sym_7739 h η β r k₀ Q aux_sym_2506 α) (sc.G ^ 4) (sc.G ^ 30) (4 * aux_sym_7357.aux_decl_302 sc 5) := by
  obtain ⟨cS, hS⟩ := aux_sym_10207.AuxNs200.MeasureNnrealNs4.aux_sym_244
  refine ⟨max 1000 cS, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q _ _ hN hR hSd aux_sym_2506 α
  have hRS := hR.mono (le_max_right 1000 cS)
  obtain ⟨h_step_20833, h_step_23726, h_step_25335, h_step_29810, h_step_14040, h_step_7494, h2t, h_step_18935⟩ := hS hN hRS.env hRS.fld_2346 hRS.fld_472
  obtain ⟨h_step_31429, h_step_51858, h_step_42095, h_step_31031, h_step_30366⟩ := hSd
  have aux_sym_9897 : aux_sym_7357.auxDef_12108 sc := hR.env.aux_sym_4140
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_9897.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_9897.1
  obtain ⟨aux_sym_1800, h_step_46001, h_step_1258, -, -, -⟩ := aux_le_lem_1936 aux_sym_9897
  have h_step_40939 : aux_sym_7357.aux_decl_302 sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have h_step_24773 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_51316 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_43739 : aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 / 200 := le_trans (le_mul_of_one_le_left h_step_18935 h_step_51316) aux_sym_1800
  have h_step_10997 : (0 : ℝ) < aux_sym_3342 := Nat.cast_pos.mpr (NeZero.pos aux_sym_3342)
  have h_step_17208 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hr1 : (1 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (aux_sym_637 β r)]
  have h_step_40299 : (Q : ℝ) ≤ aux_sym_3342 := by
    refine le_trans ?_ h_step_31429
    have h4 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r := one_le_pow₀ (by norm_num)
    have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have h1 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this h_step_53901 zero_le_one (by linarith)
      linarith
    nlinarith
  have h_step_9732 : 0 ≤ Real.log aux_sym_3342 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne aux_sym_3342))
  have h_step_29463 : Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_9988 : Real.log Q ≤ Real.log aux_sym_3342 := Real.log_le_log h_step_17208 h_step_40299
  have h_step_11388 : Real.log aux_sym_3342 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_6634 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_step_1335 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · nlinarith
    · nlinarith [sc.aux_sym_3445]
  have aux_sym_9449 : 0 < aux_sym_8043 h β r := NNReal.coe_pos.mp (aux_sym_4786.trans_le h_step_23726)
  have h_step_22640 : (0 : ℝ) < aux_sym_3513 β r := Nat.cast_pos.mpr (by have := hN.fld_2639; unfold aux_sym_3513; omega)
  have h_step_46942 : 0 ≤ aux_sym_9400 h * aux_sym_3513 β r := mul_nonneg (by unfold aux_sym_9400; linarith [hN.h_pos]) h_step_22640.le
  have aux_sym_6778 : ((aux_sym_8043 h β r : ℝ≥0) : ℝ) = aux_sym_9400 h * aux_sym_3513 β r := Real.coe_toNNReal _ h_step_46942
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans (h_step_23726.trans h_step_25335)
  have aux_sym_2708 : (4 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) aux_sym_9897.1)
  have aux_sym_4670 : (4 : ℝ) ≤ sc.G := aux_sym_2708.trans (h_step_23726.trans h_step_25335)
  have aux_sym_2202 : auxDef_4804 auxDef_8627 (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [auxDef_8627]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (auxDef_8627 i) : AuxNs269) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [auxDef_8627] <;> norm_num
  have aux_sym_2965 : (∀ i, (|auxDef_8627 i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|(0 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|(1 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ⟨fun i => by fin_cases i <;> simp [auxDef_8627] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
  have hnm : (Fintype.card (Unit × Fin (aux_sym_637 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
    have h_step_27763 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    have hi : (0 : ℝ) ≤ (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith [h_step_14040, h_step_27763, hi, hr]
  have h_step_48140 : (3 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 ≤ aux_sym_3342 := by
    refine le_trans ?_ h_step_31429
    have aux_sym_4030 : (3 : ℝ) ^ aux_sym_637 β r ≤ 4 ^ aux_sym_637 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((aux_sym_637 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    have h := mul_le_mul_of_nonneg_right aux_sym_4030 hp
    calc (3 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10
        = 3 ^ aux_sym_637 β r * (((aux_sym_637 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := by ring
      _ ≤ 4 ^ aux_sym_637 β r * (((aux_sym_637 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := h
      _ = 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * (Q : ℝ) := by ring
  have hceil : aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 ≤ (auxDef_1987 h β r sc : ℝ) := by
    unfold auxDef_1987
    push_cast
    linarith [Nat.le_ceil (aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2)]
  have h_step_17170 : sc.G ^ 2 ≤ (auxDef_1987 h β r sc : ℝ) / ((aux_sym_8043 h β r : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr aux_sym_9449), aux_sym_6778]
    linarith
  have h_step_50127 : (auxDef_1987 h β r sc : ℝ) ≤ sc.G ^ 4 := by
    have hc := Nat.ceil_lt_add_one (mul_nonneg h_step_46942 (sq_nonneg sc.G))
    have h_step_15677 : aux_sym_9400 h * aux_sym_3513 β r ≤ sc.G := aux_sym_6778 ▸ h_step_25335
    have h3 : aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_step_15677 (sq_nonneg sc.G)
      exact this.trans_eq (by ring)
    have h4 : sc.G ^ 3 + 3 ≤ sc.G ^ 4 := by
      have hg3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ aux_sym_4939
      have h_step_53731 : 4 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right aux_sym_4670 (by positivity)
      have aux_sym_755 : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
      linarith
    unfold auxDef_1987
    push_cast
    linarith
  have ho : ∀ i : Fin 3, AuxNs5581 (AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (aux_sym_637 β r + 1) => Q)
      (some (auxDef_8627 i)) (2 * r : ℝ≥0) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) fun b : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_2506 (α, b.2))))
      ((auxDef_1987 h β r sc : ℝ) / ((aux_sym_8043 h β r : ℝ≥0) : ℝ)) (aux_sym_7357.aux_decl_302 sc 5) := fun i =>
    MeasureNnrealNs5.aux_lem_6665 (aux_sym_86.of_log_nnreal_lem_12 aux_sym_9897 (some (auxDef_8627 i)) (hnd i) (2 * r : ℝ≥0)
      ((aux_sym_3513 β r : ℝ≥0)⁻¹) h_step_14040 (fun b : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_2506 (α, b.2)) (Q' := fun _ => Q)
      (fun _ => h_step_1335) (fun _ => h_step_11388) hnm) h_step_17170
  have h_step_7438 := aux_sym_86.nnreal_finset_of_log_lem (k := 3) aux_sym_9897 aux_injective_lem_52 le_rfl (by push_cast; linarith) aux_sym_2202 aux_sym_2965
    (aux_sym_8043 h β r) h_step_23726 h_step_25335 (auxDef_1987 h β r sc) h_step_50127 h_step_29810 (fun i => some (auxDef_8627 i)) hnd
    (fun _ => (aux_sym_3513 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => h_step_14040)
    (g := fun _ b => aux_sym_8570 h η β r k₀ (α.2 : ℕ) (b.2 : ℕ)) (fun _ b => (aux_sym_2506 (α, b.2)).aux_sym_3831)
    (fun _ b => (aux_sym_2506 (α, b.2)).le_one) hnm (Q := fun _ _ => aux_sym_3342) (fun _ _ => h_step_29463) (Q' := fun _ => Q)
    (fun _ b => aux_sym_2506 (α, b.2)) (fun _ _ _ => h_step_48140) (fun _ => h_step_1335) (o := aux_sym_7357.aux_decl_302 sc 5) ho
  have h_step_25288 := of_nnreal_lem_438 aux_sym_9897 aux_injective_lem_52 le_rfl (by push_cast; linarith) aux_sym_2202 aux_sym_2965 (aux_sym_8043 h β r) h_step_23726 h_step_25335
    (auxDef_1987 h β r sc) h_step_50127 _ ho fun i => of_log_nnreal_lem_15 aux_sym_9897 (some (auxDef_8627 i)) (hnd i) ((aux_sym_3513 β r : ℝ≥0)⁻¹)
      (2 * r : ℝ≥0) h_step_14040 (fun b : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_2506 (α, b.2)) (Q' := fun _ => Q) (fun _ _ => h_step_48140)
      (fun _ => h_step_1335) (fun _ => h_step_29463) hnm
  have he1 := MeasureZmodNs49.aux_le_lem_849 aux_sym_9897 h_step_20833
  refine ⟨MeasureZmodNs49.of_zmod_lem_26 h_step_7438 ?_, AuxNs207.aux_lem_32701 h_step_25288 le_rfl le_rfl ?_⟩
  · linarith
  · linarith

end aux_sym_10207.AuxNs200.AuxNs1422
