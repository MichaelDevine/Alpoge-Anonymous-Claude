module

public import Proofs.Measure.MeasurePrimeCoprime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 MeasureTheory

private lemma finset_iff_lem {Z : ℝ} (aux_sym_5944 : 0 ≤ Z) (A : ℤ) :
    ((|A| ^ 3 : ℤ) : ℝ) ≤ Z ↔
      A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le,
    Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) aux_sym_5944 (by norm_num)]
  norm_num

private lemma finset_sum_le_lem_33 {σ : ℤ} {V Z : ℝ} (aux_sym_5944 : 0 ≤ Z) {m : ℕ} {a b : ℤ}
    (hfin : (auxDef_12425 σ V Z).Finite) :
    {q : ℤ × ℤ | q ∈ auxDef_12425 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard =
      ∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) with
          A ≡ a [ZMOD m],
        {B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * aux_sym_2112 A B ∧
          ((σ * aux_sym_2112 A B : ℤ) : ℝ) ≤ V}.ncard := by
  have h_step_30417 : {q : ℤ × ℤ | q ∈ auxDef_12425 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧
      q.2 ≡ b [ZMOD m]}.Finite := hfin.subset fun q hq => hq.1
  rw [Set.ncard_eq_toFinset_card _ h_step_30417, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨hA, hAa⟩ := Finset.mem_filter.mp hA
    rw [← Set.ncard_coe_finset]
    conv_rhs => rw [← Set.ncard_image_of_injective _ (Prod.mk_right_injective A)]
    refine congrArg Set.ncard ?_
    ext ⟨x, y⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, auxDef_12425, Set.mem_ofPred_eq,
      Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h₁, h₂, -⟩, -, h₃⟩, rfl⟩
      exact ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
      exact ⟨⟨⟨h₁, h₂, (finset_iff_lem aux_sym_5944 _).2 hA⟩, hAa, h₃⟩, rfl⟩
  · intro q hq
    obtain ⟨⟨-, -, h⟩, ha, -⟩ := h_step_30417.mem_toFinset.1 hq
    exact Finset.mem_filter.mpr ⟨(finset_iff_lem aux_sym_5944 q.1).1 h, ha⟩

private lemma measure_le_lem_13 (aux_sym_3318 : measureDef_14) (htail : measureEnnrealDef_2)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {V Z : ℝ} (hV : 0 < V) (h_step_38188 : V ≤ Z) :
    |(volume (auxDef_7385 σ V Z)).toReal - measureDef_10 σ * V ^ ((5 : ℝ) / 6)| ≤
      V * Z ^ (-(1 : ℝ) / 6) := by
  obtain ⟨-, hpos, -, h_step_45593⟩ := aux_sym_3318 σ hσ
  have h_step_5201 : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg hV.le (Real.rpow_nonneg (hV.le.trans h_step_38188) _)
  have h_step_1965 := h_step_45593 V hV
  have hfin : volume (auxDef_12146 σ V) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at h_step_1965
    have : 0 < measureDef_10 σ * V ^ ((5 : ℝ) / 6) := by positivity
    linarith
  have h_step_26491 : auxDef_7385 σ V Z ⊆ auxDef_12146 σ V := fun p hp => hp.1
  have h_step_13376 : volume (auxDef_7385 σ V Z) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono h_step_26491)
  have h_step_17066 : (volume (auxDef_7385 σ V Z)).toReal ≤ measureDef_10 σ * V ^ ((5 : ℝ) / 6) := by
    rw [← h_step_1965]
    exact ENNReal.toReal_mono hfin (measure_mono h_step_26491)
  have h_step_45524 : measureDef_10 σ * V ^ ((5 : ℝ) / 6) ≤
      (volume (auxDef_7385 σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6) := by
    rw [← h_step_1965]
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg h_step_5201) ?_
    calc volume (auxDef_12146 σ V)
        ≤ volume (auxDef_7385 σ V Z ∪ {p : ℝ × ℝ | p ∈ auxDef_12146 σ V ∧ Z < |p.1| ^ 3}) := by
          refine measure_mono fun p hp => ?_
          rcases le_or_gt (|p.1| ^ 3) Z with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
      _ ≤ volume (auxDef_7385 σ V Z) + volume {p : ℝ × ℝ | p ∈ auxDef_12146 σ V ∧ Z < |p.1| ^ 3} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (volume (auxDef_7385 σ V Z)).toReal +
            ENNReal.ofReal (V * Z ^ (-(1 : ℝ) / 6)) := by
          rw [ENNReal.ofReal_toReal h_step_13376]
          exact add_le_add le_rfl (htail σ hσ V Z hV h_step_38188)
      _ = ENNReal.ofReal ((volume (auxDef_7385 σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6)) :=
          (ENNReal.ofReal_add ENNReal.toReal_nonneg h_step_5201).symm
  rw [abs_le]
  constructor <;> linarith

theorem aux_lem_25439 : auxDef_13052 := by
  intro h_step_21275 aux_sym_7774 h_step_32912 h_step_5812 h_step_18817 h_step_14236 aux_sym_7634 σ hσ V Z hV h_step_38188 m hm a b
  have aux_sym_5944 : 1 ≤ Z := hV.trans h_step_38188
  set R := ⌊Z ^ ((1 : ℝ) / 3)⌋₊ with h_step_40938
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set S := ∑ A ∈ Finset.Icc (-(R : ℤ)) R, measureDef_7 σ V A with h_step_38171
  set T := ∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m], measureDef_7 σ V A with h_step_53689
  set C := (volume (auxDef_7385 σ V Z)).toReal with h_step_29206
  set D := measureDef_10 σ * V ^ ((5 : ℝ) / 6) with h_step_7547
  have aux_sym_4735 : |∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m],
      (({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * aux_sym_2112 A B ∧
        ((σ * aux_sym_2112 A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - T / m| ≤ 2 * (2 * R + 1) := by
    rw [h_step_53689, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun A _ => h_step_21275 σ hσ V (by linarith) m hm A b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc (-(R : ℤ)) R).card : ℝ) = 2 * R + 1 := by
      rw [Int.card_Icc, show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
      push_cast
      ring
    have hle : ((({A ∈ Finset.Icc (-(R : ℤ)) R | A ≡ a [ZMOD m]}).card : ℕ) : ℝ) ≤ 2 * R + 1 :=
      hcard ▸ Nat.cast_le.mpr (Finset.card_filter_le _ _)
    linarith
  obtain ⟨hbound, c, hmono, hanti⟩ := aux_sym_7774 σ hσ V (by linarith)
  have aux_sym_2947 : |T - S / m| ≤ 4 * V ^ ((1 : ℝ) / 2) :=
    h_step_32912 (measureDef_7 σ V) _ c hbound hmono hanti m hm a _ _
  have aux_sym_3652 : |S - C| ≤ 4 * V ^ ((1 : ℝ) / 2) := h_step_5812 σ hσ V Z hV aux_sym_5944
  have aux_sym_4384 : |C - D| ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    measure_le_lem_13 h_step_18817 h_step_14236 hσ (by linarith) h_step_38188
  have aux_sym_2075 : ∀ x : ℝ, |x / m| ≤ |x| := fun x => by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_self (abs_nonneg x) hm'
  have h_step_7688 : |T / m - D / (m : ℝ) ^ 2| ≤
      4 * V ^ ((1 : ℝ) / 2) + 4 * V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by
    have e : T / m - D / (m : ℝ) ^ 2 = (T - S / m + (S - C) / m + (C - D) / m) / m := by
      field_simp
      ring
    rw [e]
    refine (aux_sym_2075 _).trans ((abs_add_three _ _ _).trans ?_)
    linarith [aux_sym_2075 (S - C), aux_sym_2075 (C - D)]
  have hR : (R : ℝ) ≤ Z ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have h_step_36164 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow aux_sym_5944 (by norm_num)
  have h_step_47763 : 0 ≤ V ^ ((1 : ℝ) / 2) := by positivity
  have hT₀ : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  rw [finset_sum_le_lem_33 (by linarith) (aux_sym_7634 σ V Z), Nat.cast_sum]
  refine (abs_sub_le _ (T / m) _).trans ?_
  linarith

end AuxNs3019.AuxNs531
