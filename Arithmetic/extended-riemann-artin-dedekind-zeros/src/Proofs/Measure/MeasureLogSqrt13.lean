module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogSqrt18
public import Proofs.Measure.MeasureExpLog20
public import Proofs.Measure.MeasureLogSqrtLe3
public import Proofs.Measure.MeasureExpLogLe16
public import Proofs.Measure.MeasureDistLogLe16
public import Proofs.Measure.MeasureZmodFilter45
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodLog10
public import Proofs.Measure.MeasureDistExp
public import Proofs.General.ExpLogNnrealLe8
public import Proofs.Measure.MeasureZmodNnreal29
public import Proofs.Measure.MeasureSqrtNnrealLe3
public import Proofs.Measure.MeasureLogNnreal12
public import Proofs.Measure.MeasureNnreal4
public import Proofs.Finset.ExpLogNnrealLe10
public import Proofs.General.SqrtNnrealLe4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

variable {w : aux_sym_9833.AuxNs1686}

def logSqrtCardDef_7 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z : ℝ} {R₀ : ℕ} {Θ h_step_38513 US zc : ℝ},
    aux_sym_25 h η β r k₀ → aux_sym_7357.auxDef_12108 sc →
    ∀ s : AuxNs259.AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043 → Real.log q ≤ z → 1 ≤ z →
    aux_sym_9400 h * aux_sym_3513 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) + C * Real.sqrt (aux_sym_637 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * aux_sym_3513 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ S₁ → aux_sym_3513 β r * (aux_sym_637 β r + 1) ^ 2 * D ≤ aux_sym_1409 / 10 ^ 10 →
    AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    aux_sym_7357.AuxNs6750 sc (fun x : aux_sym_4585 Φ β r => (auxDef_6766 (β := β) h η h_step_51540 x).aux_sym_3831 h η)
      (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) lo (U - C * Real.log sc.T - 2 * aux_sym_637 β r)
      (δ + C * aux_sym_7357.aux_decl_302 sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (aux_sym_637 β r + 1) * o + C * h_step_27043)

theorem aux_lem_25205 : logSqrtCardDef_7 := by
  obtain ⟨aux_sym_2016, h_step_2373, hI⟩ := aux_lem_10786
  obtain ⟨aux_sym_2847, h_step_4125⟩ := AuxNs1530.log_nnreal_le_lem
  obtain ⟨C1, h_step_25861, h_step_50180⟩ := AuxNs1530.log_sqrt_le_lem_70
  refine ⟨aux_sym_2016 + aux_sym_2847 + 4000, 100 + 10 * |h_step_2373| + 20 * C1, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z R₀ Θ h_step_38513 US zc
    hN hT s h_step_55426 h_step_5398 h_step_10213 hqz hz hR₀ h_step_52922 hS₁ hD h_step_51115 hU
  unfold aux_sym_7357.AuxNs6750
  intro Q _ hQq h_step_18382 J
  rcases isEmpty_or_nonempty (aux_sym_4585 Φ β r) with hE | hNe
  · refine AuxNs207.aux_lem_29511 (AuxNs3143.of_zmod_lem_189 _ _) ?_
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
  obtain ⟨x₀⟩ := hNe
  have env := h_step_51115.env
  have h_step_42554 : (100 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h_step_49552 : (100 : ℝ) ≤ sc.T := h_step_42554.trans hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  clear h_step_42554
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_56170 : 4000 ≤ aux_sym_2016 + aux_sym_2847 + 4000 := by omega
  have h_step_53560 := abs_nonneg h_step_2373
  have h_step_8586 : h_step_2373 ≤ 100 + 10 * |h_step_2373| + 20 * C1 := by have := le_abs_self h_step_2373; linarith
  have h_step_33246 : C1 ≤ 100 + 10 * |h_step_2373| + 20 * C1 := by linarith
  have h_step_32845 : (20 : ℝ) ≤ 100 + 10 * |h_step_2373| + 20 * C1 := by linarith
  have hr1 : 1 ≤ r := hN.fld_2639
  have hrr' : r ≤ aux_sym_637 β r := by
    have hβ := hN.fld_2271
    have hβ' := hN.fld_1526
    have hle : (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]
      have h1 : (r : ℝ) * β ≤ r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (Nat.cast_nonneg r)
      have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    have := hle.trans (Nat.le_ceil _)
    unfold aux_sym_637
    exact_mod_cast this
  have h_step_36657 : (1 : ℝ) ≤ Θ := by
    have : (1 : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast (hr1.trans hrr')
    exact this.trans h_step_51115.fld_2346
  have aux_sym_7601 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans env.fld_1300
  have h_step_6880 : (aux_sym_3513 β r : ℝ) ≤ 3 * Θ := by
    unfold aux_sym_3513
    push_cast
    have h1 : (aux_sym_637 β r : ℝ) ≤ Θ := h_step_51115.fld_2346
    have h2 : (r : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast hrr'
    linarith
  have h_step_40245 : 3 * Θ ≤ sc.T := by
    rcases le_or_gt Θ 3 with h3 | h3
    · linarith only [h3, h_step_49552]
    · nlinarith only [h3, aux_sym_7601]
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by
    have : 1 ≤ aux_sym_3513 β r := by unfold aux_sym_3513; omega
    exact_mod_cast this
  have h_step_7732 : (aux_sym_637 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have : (aux_sym_637 β r : ℝ) + 2 * r = aux_sym_3513 β r := by unfold aux_sym_3513; push_cast; ring
    push_cast
    linarith
  have h_step_6216 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans env.aux_sym_10381
  have aux_sym_8602 : 0 < h := hN.h_pos
  have h_step_39571 : 0 < aux_sym_9400 h * aux_sym_3513 β r := by unfold aux_sym_9400; positivity
  have h_step_37184 : sc.T ^ 2 ≤ aux_sym_9400 h * aux_sym_3513 β r := by
    unfold aux_sym_9400
    nlinarith only [h_step_6216, mul_le_mul_of_nonneg_left h_step_36804 aux_sym_8602.le, aux_sym_8602]
  have h_step_31216 : sc.T ≤ aux_sym_9400 h * aux_sym_3513 β r := by nlinarith only [h_step_37184, aux_sym_9572]
  have h_step_1806 : ∀ k, 0 ≤ aux_sym_7357.aux_decl_302 sc k := fun k => by unfold aux_sym_7357.aux_decl_302; positivity
  have hcard : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (aux_sym_637 β r + 1)), Fintype.card_fin]
    push_cast
    ring
  have h_step_49943 : (1 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt h_step_49943
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1) =
      Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h_step_37944 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_step_51115.card_le.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have h_step_23455 : 0 ≤ U := by
    have := h_step_51115.aux_sym_9825
    have : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hUS : U ≤ US := by have := h_step_51115.log_fld_14; linarith
  have h_step_23366 : h_step_38513 ≤ lo := h_step_51115.fld_746
  obtain ⟨aux_sym_8863, -, hxm⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨x₀, Finset.mem_univ _⟩ Q
  have h_step_10494 : ∀ x, Q x ≤ Finset.univ.sup Q := fun x => Finset.le_sup (Finset.mem_univ x)
  have hM1 : 1 ≤ Finset.univ.sup Q := (Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q x₀))).trans (h_step_10494 x₀)
  have h_step_11176 : Real.log (Finset.univ.sup Q : ℕ) ≤ U - 20 * Real.log sc.T - 2 * aux_sym_637 β r := by
    rw [hxm]
    have := (h_step_18382 aux_sym_8863).2
    linarith only [this, mul_nonneg (sub_nonneg.2 h_step_32845) h_step_8625]
  obtain ⟨Q₀, aux_sym_3342, h_step_36099, h_step_10997, h_step_4391, h_step_36937, h_step_44305, h_step_14221, h_step_52157⟩ :=
    AuxNs1530.log_le_lem_170 h_step_56170 hN h_step_51115 hqz hz hM1 h_step_11176
  have : NeZero Q₀ := ⟨h_step_36099.ne'⟩
  have : NeZero aux_sym_3342 := ⟨h_step_10997.ne'⟩
  have aux_sym_2708 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
  have h_step_47569 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_53183 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_step_7158 : ∀ x, (0 : ℝ) < Q x := fun x => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q x))
  have h_step_7048 : ∀ x, (Q x : ℝ) * sc.T ^ 4 ≤ Q₀ := fun x =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_10494 x) (by positivity)).trans h_step_4391
  have h_step_46539 : ∀ x, (q' : ℝ) * sc.T ^ 4 ≤ Q x := fun x =>
    (mul_le_mul_of_nonneg_left h_step_47569 h_step_53183.le).trans (hQq x)
  have h_step_118 : ∀ x, (Q x : ℝ) ≤ Q₀ := fun x => by nlinarith only [h_step_7048 x, h_step_7158 x, aux_sym_2708]
  have h_step_4181 : (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := (h_step_46539 x₀).trans (h_step_118 x₀)
  have hfac : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 := by
    have h4 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r := one_le_pow₀ (by norm_num)
    have hr : (1 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ _)]
    have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have h_step_22870 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le h4 hr
    exact one_le_mul_of_one_le_of_one_le h_step_22870 h_step_53901
  have h_step_20239 : (0 : ℝ) < Q₀ := by exact_mod_cast h_step_36099
  have h_step_50522 : (Q₀ : ℝ) ≤ aux_sym_3342 := by nlinarith only [h_step_44305, hfac, h_step_20239]
  have h_step_52877 : lo ≤ Real.log Q₀ := (h_step_18382 x₀).1.trans (Real.log_le_log (h_step_7158 x₀) (h_step_118 x₀))
  have h_step_29463 : Real.log Q₀ ≤ Real.log aux_sym_3342 := Real.log_le_log h_step_20239 h_step_50522
  have h_step_53032 : lo ≤ Real.log aux_sym_3342 := h_step_52877.trans h_step_29463
  have h_step_52785 : 0 ≤ Real.log Q₀ := Real.log_nonneg (by exact_mod_cast h_step_36099)
  have h_step_9732 : 0 ≤ Real.log aux_sym_3342 := h_step_52785.trans h_step_29463
  have aux_sym_8200 : ∀ N : ℕ, Real.log (∏ _x : aux_sym_4585 Φ β r, (N : ℝ)) =
      Fintype.card (aux_sym_4585 Φ β r) * Real.log N := by
    intro N
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have h_step_38748 : Real.log (∏ _x : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [aux_sym_8200]
    calc (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * Real.log aux_sym_3342
        ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul h_step_51115.card_le (h_step_52157.trans hUT) h_step_9732 (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add aux_sym_4786 _ _).symm
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_43028 : Real.log (∏ _x : aux_sym_4585 Φ β r, (Q₀ : ℝ)) + Real.log (∏ _x : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [aux_sym_8200, aux_sym_8200]
    have h2 : Real.log Q₀ + Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    calc (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * Real.log Q₀ + Fintype.card (aux_sym_4585 Φ β r) * Real.log aux_sym_3342
        = (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * (Real.log Q₀ + Real.log aux_sym_3342) := by ring
      _ ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul h_step_51115.card_le h2 (by linarith) (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add aux_sym_4786 _ _).symm
      _ ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_40849 : (3 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    refine le_trans ?_ h_step_55426
    have aux_sym_4030 : (3 : ℝ) ^ aux_sym_637 β r ≤ 4 ^ aux_sym_637 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by positivity
    calc (3 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4
        ≤ 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aux_sym_4030 hr0) h_step_53183.le) h_step_47569
            (by positivity) (by positivity)
      _ = 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * q' := by ring
  have h_step_23179 : ∀ α, (h_step_51540 α).AuxNs149 r k₀ (logDef_79 η) := fun α =>
    AuxNs3143.aux_lem_19429 hr1 (AuxNs4322.aux_lem_29277 hN _) (s.fld_1735 α) (s.fld_497 α)
  let aux_sym_4873 : ∀ α, w.AuxNs3805 sc aux_sym_3342 ((h_step_51540 α).aux_sym_3831 h η) := fun α =>
    Classical.choice ((h_step_51115.aux_sym_8401 (h_step_51540 α) (h_step_23179 α)).1 aux_sym_3342 (h_step_23366.trans h_step_53032) (h_step_52157.trans hUS))
  let J₀ : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q₀ ((auxDef_6766 (β := β) h η h_step_51540 x).aux_sym_3831 h η) := fun x =>
    Classical.choice ((h_step_51115.aux_sym_8401 _ (aux_lem_12938 hN (h_step_23179 x.1) (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₀
      (h_step_23366.trans h_step_52877) ((h_step_29463.trans h_step_52157).trans hUS))
  have aux_sym_6035 : 0 ≤ δ := h_step_51115.fld_2500
  have hA := s.abv (fun _ => aux_sym_3342) (fun _ => h_step_14221) (fun _ => ⟨h_step_53032, h_step_52157⟩) aux_sym_4873
  have hW := MeasureSqrtNs2.aux_lem_8460 (β := β) (mul_nonneg aux_sym_6035 (Real.sqrt_nonneg _)) hA
  have h_step_17308 := AuxNs207.aux_lem_6993 hW (aux_sym_3513 β r : ℝ≥0)
  have hMod := AuxNs1530.sqrt_card_of_log_lem (S := sc.T ^ (1 / 2 : ℝ)) hT aux_sym_4873 h_step_37944 (h_step_52157.trans hUT)
    (by rw [← aux_sym_8200]; exact h_step_38748)
  have h_step_36373 := AuxNs207.of_nnreal_lem_76 (aux_sym_3513 β r : ℝ≥0) hMod
  have h_step_3829 : ∀ i : Fin 3, Le zmodDef_292
      (aux_sym_9018 (β := β) (some (auxDef_8627 i)) Q₀ (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (aux_sym_4873 α).toAuxStruct96.toAuxStruct302)))
      (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) s.y))
      (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1) +
        aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) +
        8 * aux_sym_406 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) + aux_sym_7357.aux_decl_302 sc 5) := by
    intro i
    have aux_sym_6589 : ∀ u : ℤ, some (auxDef_8627 i) = some u → |u| ≤ 2 := by
      intro u hu
      rw [Option.some.injEq] at hu
      subst hu
      fin_cases i <;> simp [auxDef_8627]
    have hE := aux_sym_86.of_zmod_log_lem_5 (Φ := Φ × Fin (r + 1)) (r := aux_sym_637 β r) (Q := fun _ => aux_sym_3342)
      (q := fun _ => q) (Q' := fun _ => Q₀) (q' := fun _ => q') hT (some (auxDef_8627 i)) aux_sym_6589 (2 * r : ℝ≥0)
      h_step_7732 _ _ h_step_17308 h_step_36373 h_step_38748 (fun _ => h_step_4181) (fun _ _ => h_step_40849) h_step_43028 h_step_37944
    have h2 := AuxNs207.aux_lem_6993 hE ((aux_sym_3513 β r : ℝ≥0)⁻¹)
    refine AuxNs207.aux_lem_29511 h2 ?_
    rw [NNReal.coe_inv]
    have hx : (0 : ℝ) < ((aux_sym_3513 β r : ℝ≥0) : ℝ) := by push_cast; linarith
    have hx1 : (1 : ℝ) ≤ ((aux_sym_3513 β r : ℝ≥0) : ℝ) := by push_cast; exact h_step_36804
    generalize ((aux_sym_3513 β r : ℝ≥0) : ℝ) = X at hx hx1 ⊢
    have h_step_46345 : X ≠ 0 := hx.ne'
    rw [mul_add, mul_add, mul_add, inv_mul_cancel_left₀ h_step_46345, inv_mul_cancel_left₀ h_step_46345, mul_assoc X 8,
      inv_mul_cancel_left₀ h_step_46345]
    have : X⁻¹ * aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 5 := by
      calc X⁻¹ * aux_sym_7357.aux_decl_302 sc 5 ≤ 1 * aux_sym_7357.aux_decl_302 sc 5 :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hx1) (h_step_1806 5)
        _ = aux_sym_7357.aux_decl_302 sc 5 := one_mul _
    linarith
  have h_step_12154 : 0 < Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) := Real.toNNReal_pos.mpr h_step_39571
  have aux_sym_6778 : ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ) = aux_sym_9400 h * aux_sym_3513 β r :=
    Real.coe_toNNReal _ h_step_39571.le
  obtain ⟨R₀', h_step_30779⟩ : ∃ n : ℕ, n = ⌈aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2⌉₊ + 2 := ⟨_, rfl⟩
  have h_step_41509 : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
  have h_step_16235 : aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [h_step_30779]
    push_cast
    linarith [Nat.le_ceil (aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2)]
  have h_step_53902 : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [h_step_30779]
    push_cast
    have hc := Nat.ceil_lt_add_one (mul_nonneg h_step_39571.le h_step_41509)
    have h_step_17128 : 1 ≤ h * sc.T := by nlinarith only [h_step_6216, aux_sym_9572]
    have hG : (h * sc.T) ^ 2 ≤ sc.G := (pow_le_pow_right₀ h_step_17128 (by omega)).trans env.fld_2759
    have aux_sym_4939 : 1 ≤ sc.G := by nlinarith only [hG, h_step_17128]
    have h_step_46942 : aux_sym_9400 h * aux_sym_3513 β r ≤ 7 / 5 * (h * sc.T) := by
      unfold aux_sym_9400
      linarith only [mul_le_mul_of_nonneg_left (h_step_6880.trans h_step_40245) aux_sym_8602.le]
    have h_step_23329 : sc.T ≤ h * sc.T := by nlinarith only [h_step_6216, aux_sym_9572]
    have hx : 100 ≤ h * sc.T := le_trans h_step_49552 h_step_23329
    have hx2 : 100 * (h * sc.T) ≤ (h * sc.T) ^ 2 := by nlinarith only [hx]
    have h_step_35702 : sc.G ≤ sc.G ^ 2 := by nlinarith only [aux_sym_4939]
    have h3 : aux_sym_9400 h * aux_sym_3513 β r + 3 ≤ sc.G ^ 2 := by linarith only [h_step_46942, hG, h_step_35702, hx2, hx]
    have h4 := mul_le_mul_of_nonneg_right h3 h_step_41509
    have aux_sym_7803 : 1 ≤ sc.G ^ 2 := le_trans aux_sym_4939 h_step_35702
    linarith only [hc, h4, aux_sym_7803]
  have h_step_6475 : 0 ≤ o := h_step_51115.fld_2075
  have h_step_52098 : 0 ≤ h_step_27043 := by
    have h1 := h_step_10213.fld_1423
    have h2 : 0 < 1 / S₁ := one_div_pos.2 (lt_of_lt_of_le (by norm_num) h_step_10213.fld_2679)
    linarith
  have h_step_48540 : aux_sym_7357.aux_decl_302 sc 6 ≤ aux_sym_7357.aux_decl_302 sc 6 + C1 * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o + h_step_27043) := by
    have : 0 ≤ C1 * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o + h_step_27043) := by positivity
    linarith
  have h_step_32928 : C1 * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o + h_step_27043) ≤
      aux_sym_7357.aux_decl_302 sc 6 + C1 * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o + h_step_27043) := by
    linarith [h_step_1806 6]
  have h_step_42760 : AuxNs1240 aux_sym_2847 Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 :=
    AuxNs1240.mono (by omega) (AuxNs3143.aux_lem_11142 h_step_51115)
  have h_step_31030 : AuxNs1240 aux_sym_2016 Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 :=
    AuxNs1240.mono (by omega) (AuxNs3143.aux_lem_11142 h_step_51115)
  have h_step_11889 := h_step_4125 hN h_step_42760 (h_step_52157.trans hUS) ((h_step_29463.trans h_step_52157).trans hUS) aux_sym_4873
  have h_step_39605 : ∀ i : Fin 3, AuxNs5581
      (aux_sym_9018 (β := β) (some (auxDef_8627 i)) Q₀ (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (aux_sym_4873 α).toAuxStruct96.toAuxStruct302)))
      ((R₀' : ℝ) / ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ))
      (aux_sym_7357.aux_decl_302 sc 6 + C1 * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o + h_step_27043)) := by
    intro i
    refine AuxNs3143.aux_lem_21213 (MeasureNnrealNs5.aux_lem_6665 (h_step_11889 i) ?_) h_step_48540
    rw [aux_sym_6778, le_div_iff₀ h_step_39571]
    linarith
  have h_step_22640 : (0 : ℝ) ≤ aux_sym_3513 β r := by positivity
  have hr0 : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by positivity
  have h_step_33277 : C1 * aux_sym_3513 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
      (aux_sym_637 β r + 1) ≤ S₁ := by
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hS₁ ⊢
    have hS0 : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) h_step_10213.fld_2679
    rcases le_or_gt 0 X with hX | hX
    · have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_33246 h_step_22640) hX) hr0
      linarith
    · have hp : 0 ≤ C1 * aux_sym_3513 β r * (aux_sym_637 β r + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, hS0]
  have h_step_3819 := h_step_50180 (q' := q') s.y hN h_step_10213 s.rat hqz hz h_step_33277 hD
  have h_step_4745 : ∀ i : Fin 3, AuxNs5581 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) s.y))
      ((R₀ : ℝ) / ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ))
      (aux_sym_7357.aux_decl_302 sc 6 + C1 * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o + h_step_27043)) := by
    intro i
    refine AuxNs3143.aux_lem_21213 (MeasureNnrealNs5.aux_lem_6665 (aux_sym_5838.aux_lem_11380 (h_step_3819 i)) ?_) h_step_32928
    rw [aux_sym_6778, le_div_iff₀ h_step_39571]
    have h_step_12352 : 0 ≤ (100 + 10 * |h_step_2373| + 20 * C1) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (o + 1) := by positivity
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hR₀ ⊢
    rcases le_or_gt 0 X with hX | hX
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_33246 hX) hr0
      have h2 := mul_le_mul_of_nonneg_left
        (show C1 * X * (aux_sym_637 β r + 1) ≤ (100 + 10 * |h_step_2373| + 20 * C1) * X * (aux_sym_637 β r + 1) +
          (100 + 10 * |h_step_2373| + 20 * C1) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (o + 1) by linarith) h_step_39571.le
      linarith only [h2, hR₀]
    · have hp : 0 ≤ C1 * (aux_sym_637 β r + 1) * (aux_sym_9400 h * aux_sym_3513 β r) := by positivity
      have h0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, h0]
  have h_step_25907 := AuxNs207.of_nnreal_lem_162 aux_injective_lem_52 aux_lem_33314 (by norm_num) h_step_12154 (R := R₀') (R' := R₀)
    (ξ := fun i => aux_sym_9018 (β := β) (some (auxDef_8627 i)) Q₀ (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (aux_sym_4873 α).toAuxStruct96.toAuxStruct302)))
    (y := fun i => aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) s.y)) h_step_3829 h_step_39605 h_step_4745
  have h_step_24469 : sc.T ^ h_step_2373 ≤ (Q₀ : ℝ) := by
    have h1 : sc.T ^ h_step_2373 ≤ sc.T ^ (100 + 10 * |h_step_2373| + 20 * C1) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 h_step_8586
    have h2 : (q' : ℝ) ≤ Q x₀ := by nlinarith only [h_step_46539 x₀, aux_sym_2708, h_step_53183]
    linarith [h_step_118 x₀]
  have h_step_55853 := hI (Q := aux_sym_3342) (Q' := Q₀) (R₀ := R₀') hN h_step_31030 s.fld_1735 s.fld_497 s.fld_2099 s.fld_1798
    h_step_44305 h_step_24469 (h_step_23366.trans h_step_53032) (h_step_52157.trans hUS) h_step_36937 (by linarith) h_step_16235 h_step_53902 aux_sym_4873 J₀
  have hL := AuxNs207.aux_lem_9056 h_step_25907 h_step_55853
  have hκ : aux_sym_406 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) ≤ 2 * aux_sym_7357.aux_decl_302 sc 7 := by
    have h1 := aux_sym_10207.aux_sym_86.SqrtNnrealNs.aux_le_lem_2080 aux_sym_9572
    have h2 : sc.T ^ (-(9 / 8) : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 7 := by
      unfold aux_sym_7357.aux_decl_302
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    linarith
  have hu : 100 / ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 7 := by
    rw [aux_sym_6778]
    refine le_trans ?_ (AuxNs3143.aux_le_lem_3070 aux_sym_9572)
    rw [div_le_iff₀ h_step_39571, le_inv_mul_iff₀ aux_sym_4786]
    nlinarith only [h_step_37184, h_step_49552, aux_sym_4786]
  have aux_sym_6589 : (aux_sym_9400 h * aux_sym_3513 β r)⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 7 :=
    (inv_anti₀ aux_sym_4786 h_step_31216).trans (AuxNs3143.aux_le_lem_3070 aux_sym_9572)
  have h_step_28023 : 1 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1) := hsq ▸ hs1
  have key := AuxNs3143.aux_lem_29263 (h_step_2373 := h_step_2373) h_step_28023 aux_sym_6035 (h_step_1806 1) (AuxNs3143.aux_le_lem_3757 aux_sym_9572 (by norm_num))
    (h_step_1806 5) (AuxNs3143.aux_le_lem_3757 aux_sym_9572 (by norm_num)) (h_step_1806 6) (AuxNs3143.aux_le_lem_3757 aux_sym_9572 (by norm_num)) hκ hu
    (inv_nonneg.2 h_step_39571.le) aux_sym_6589 (mul_nonneg hN.fld_2681.le (Real.sqrt_nonneg (r * Θ)))
    (Real.sqrt_nonneg ((aux_sym_637 β r : ℝ) + 1)) h_step_6475 h_step_52098 h_step_25861.le
  have hL2 := AuxNs207.aux_lem_29511 hL (le_trans (le_of_eq (by rw [← hsq]; ring)) key)
  rw [hsq] at hL2
  have hfin := aux_sym_7357.aux_lem_32676 hT h_step_37944 (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) (Q₀ := fun _ => Q₀) (Q := Q)
    (fun _ => (h_step_29463.trans h_step_52157).trans hUT) J₀ hL2 h_step_46539 h_step_7048 J
  refine AuxNs207.aux_lem_29511 hfin (le_of_eq ?_)
  ring

end aux_sym_10207.AuxNs200
