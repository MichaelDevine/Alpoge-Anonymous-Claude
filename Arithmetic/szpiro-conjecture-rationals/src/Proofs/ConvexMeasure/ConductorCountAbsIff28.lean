module

public import Proofs.ConvexMeasure.ConductorCountNcardAbsLe

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 MeasureTheory

private lemma abs_iff_lem_28 {Z : ℝ} (IsConvexMeasureExistsPred82 : 0 ≤ Z) (A : ℤ) :
    ((|A| ^ 3 : ℤ) : ℝ) ≤ Z ↔
      A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le,
    Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) IsConvexMeasureExistsPred82 (by norm_num)]
  norm_num

private lemma ncard_abs_sum_le_lem_4 {σ : ℤ} {V Z : ℝ} (IsConvexMeasureExistsPred82 : 0 ≤ Z) {m : ℕ} {a b : ℤ}
    (hfin : (IsAbsLePred184 σ V Z).Finite) :
    {q : ℤ × ℤ | q ∈ IsAbsLePred184 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard =
      ∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) with
          A ≡ a [ZMOD m],
        {B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * wittSubspaceDef_222 A B ∧
          ((σ * wittSubspaceDef_222 A B : ℤ) : ℝ) ≤ V}.ncard := by
  have h_prod_hyp_16 : {q : ℤ × ℤ | q ∈ IsAbsLePred184 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧
      q.2 ≡ b [ZMOD m]}.Finite := hfin.subset fun q hq => hq.1
  rw [Set.ncard_eq_toFinset_card _ h_prod_hyp_16, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨hA, hAa⟩ := Finset.mem_filter.mp hA
    rw [← Set.ncard_coe_finset]
    conv_rhs => rw [← Set.ncard_image_of_injective _ (Prod.mk_right_injective A)]
    refine congrArg Set.ncard ?_
    ext ⟨x, y⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, IsAbsLePred184, Set.mem_ofPred_eq,
      Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h₁, h₂, -⟩, -, h₃⟩, rfl⟩
      exact ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
      exact ⟨⟨⟨h₁, h₂, (abs_iff_lem_28 IsConvexMeasureExistsPred82 _).2 hA⟩, hAa, h₃⟩, rfl⟩
  · intro q hq
    obtain ⟨⟨-, -, h⟩, ha, -⟩ := h_prod_hyp_16.mem_toFinset.1 hq
    exact Finset.mem_filter.mpr ⟨(abs_iff_lem_28 IsConvexMeasureExistsPred82 q.1).1 h, ha⟩

private lemma abs_le_lem_1946 (nat_deg_eq_of_mvpoly_poly_lem_12 : IsConvexMeasureNePred4) (htail : IsAbsLePred158)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {V Z : ℝ} (hV : 0 < V) (h_step_hyp_43244 : V ≤ Z) :
    |(volume (IsAbsLePred96 σ V Z)).toReal - convexMeasureDef_480 σ * V ^ ((5 : ℝ) / 6)| ≤
      V * Z ^ (-(1 : ℝ) / 6) := by
  obtain ⟨-, hpos, -, h_step_hyp_51476⟩ := nat_deg_eq_of_mvpoly_poly_lem_12 σ hσ
  have h_le_hyp_1414 : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg hV.le (Real.rpow_nonneg (hV.le.trans h_step_hyp_43244) _)
  have h_step_hyp_2292 := h_step_hyp_51476 V hV
  have hfin : volume (IsAbsLePred182 σ V) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at h_step_hyp_2292
    have : 0 < convexMeasureDef_480 σ * V ^ ((5 : ℝ) / 6) := by positivity
    linarith
  have h_eq_hyp_4572 : IsAbsLePred96 σ V Z ⊆ IsAbsLePred182 σ V := fun p hp => hp.1
  have h_step_hyp_15144 : volume (IsAbsLePred96 σ V Z) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono h_eq_hyp_4572)
  have h_step_hyp_19300 : (volume (IsAbsLePred96 σ V Z)).toReal ≤ convexMeasureDef_480 σ * V ^ ((5 : ℝ) / 6) := by
    rw [← h_step_hyp_2292]
    exact ENNReal.toReal_mono hfin (measure_mono h_eq_hyp_4572)
  have h_step_hyp_51396 : convexMeasureDef_480 σ * V ^ ((5 : ℝ) / 6) ≤
      (volume (IsAbsLePred96 σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6) := by
    rw [← h_step_hyp_2292]
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg h_le_hyp_1414) ?_
    calc volume (IsAbsLePred182 σ V)
        ≤ volume (IsAbsLePred96 σ V Z ∪ {p : ℝ × ℝ | p ∈ IsAbsLePred182 σ V ∧ Z < |p.1| ^ 3}) := by
          refine measure_mono fun p hp => ?_
          rcases le_or_gt (|p.1| ^ 3) Z with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
      _ ≤ volume (IsAbsLePred96 σ V Z) + volume {p : ℝ × ℝ | p ∈ IsAbsLePred182 σ V ∧ Z < |p.1| ^ 3} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (volume (IsAbsLePred96 σ V Z)).toReal +
            ENNReal.ofReal (V * Z ^ (-(1 : ℝ) / 6)) := by
          rw [ENNReal.ofReal_toReal h_step_hyp_15144]
          exact add_le_add le_rfl (htail σ hσ V Z hV h_step_hyp_43244)
      _ = ENNReal.ofReal ((volume (IsAbsLePred96 σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6)) :=
          (ENNReal.ofReal_add ENNReal.toReal_nonneg h_le_hyp_1414).symm
  rw [abs_le]
  constructor <;> linarith

theorem convex_measure_le_lem_3316 : IsConvexMeasureEqPred230 := by
  intro h_step_hyp_24002 core_arithmetic_le_lem_4802 h_step_hyp_37278 h_step_hyp_6654 h_step_hyp_21286 h_step_hyp_16146 cardDef_78 σ hσ V Z hV h_step_hyp_43244 m hm a b
  have IsConvexMeasureExistsPred82 : 1 ≤ Z := hV.trans h_step_hyp_43244
  set R := ⌊Z ^ ((1 : ℝ) / 3)⌋₊ with h_eq_hyp_7114
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set S := ∑ A ∈ Finset.Icc (-(R : ℤ)) R, absDef_206 σ V A with h_step_hyp_43226
  set T := ∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m], absDef_206 σ V A with h_step_hyp_60652
  set C := (volume (IsAbsLePred96 σ V Z)).toReal with h_step_hyp_33144
  set D := convexMeasureDef_480 σ * V ^ ((5 : ℝ) / 6) with h_step_hyp_8568
  have val_fld_2826 : |∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m],
      (({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * wittSubspaceDef_222 A B ∧
        ((σ * wittSubspaceDef_222 A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - T / m| ≤ 2 * (2 * R + 1) := by
    rw [h_step_hyp_60652, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun A _ => h_step_hyp_24002 σ hσ V (by linarith) m hm A b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc (-(R : ℤ)) R).card : ℝ) = 2 * R + 1 := by
      rw [Int.card_Icc, show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
      push_cast
      ring
    have hle : ((({A ∈ Finset.Icc (-(R : ℤ)) R | A ≡ a [ZMOD m]}).card : ℕ) : ℝ) ≤ 2 * R + 1 :=
      hcard ▸ Nat.cast_le.mpr (Finset.card_filter_le _ _)
    linarith
  obtain ⟨hbound, c, hmono, hanti⟩ := core_arithmetic_le_lem_4802 σ hσ V (by linarith)
  have val_fld_1674 : |T - S / m| ≤ 4 * V ^ ((1 : ℝ) / 2) :=
    h_step_hyp_37278 (absDef_206 σ V) _ c hbound hmono hanti m hm a _ _
  have val_fld_2138 : |S - C| ≤ 4 * V ^ ((1 : ℝ) / 2) := h_step_hyp_6654 σ hσ V Z hV IsConvexMeasureExistsPred82
  have val_fld_2596 : |C - D| ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    abs_le_lem_1946 h_step_hyp_21286 h_step_hyp_16146 hσ (by linarith) h_step_hyp_43244
  have log_height_le_lem_26 : ∀ x : ℝ, |x / m| ≤ |x| := fun x => by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_self (abs_nonneg x) hm'
  have h_eq_hyp_1326 : |T / m - D / (m : ℝ) ^ 2| ≤
      4 * V ^ ((1 : ℝ) / 2) + 4 * V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by
    have e : T / m - D / (m : ℝ) ^ 2 = (T - S / m + (S - C) / m + (C - D) / m) / m := by
      field_simp
      ring
    rw [e]
    refine (log_height_le_lem_26 _).trans ((abs_add_three _ _ _).trans ?_)
    linarith [log_height_le_lem_26 (S - C), log_height_le_lem_26 (C - D)]
  have hR : (R : ℝ) ≤ Z ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have h_step_hyp_40950 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow IsConvexMeasureExistsPred82 (by norm_num)
  have h_step_hyp_53970 : 0 ≤ V ^ ((1 : ℝ) / 2) := by positivity
  have hT₀ : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  rw [ncard_abs_sum_le_lem_4 (by linarith) (cardDef_78 σ V Z), Nat.cast_sum]
  refine (abs_sub_le _ (T / m) _).trans ?_
  linarith

end Corollaries.ConductorCount
