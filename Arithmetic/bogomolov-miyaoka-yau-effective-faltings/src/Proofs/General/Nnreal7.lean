import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

namespace AuxNs2823

variable {A : AuxStruct6} {n : ℕ}

theorem aux_lem_33131 (U : A.M.Sub Unit) : aux_sym_10033.AuxNs2652 (aux_sym_6440.aux_sym_294 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, aux_sym_6440.aux_eq_lem_13615 U (by norm_num),
    aux_sym_6440.aux_eq_lem_12890 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [aux_sym_6440.aux_sym_4019, h₀, h₁]

theorem nnreal_eq_lem_43 (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.aux_sym_2338 (N : ℝ≥0) 0 y
  rw [aux_sym_6440.aux_eq_lem_6083] at e
  rw [e, NNReal.coe_natCast]

theorem aux_eq_lem_4066 (g : aux_sym_4202) (y : A.M.F) : aux_sym_2804 (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := by
  have e : (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 = A.toAuxStruct53.aux_sym_192 g y.aux_sym_2728 := by
    rw [aux_sym_6440.aux_sym_2728, A.toAuxStruct53.aux_eq_lem_14757]; rfl
  rw [e, aux_sym_10020.aux_sym_2804, aux_sym_10020.aux_sym_2804, ← (A.toAuxStruct53.aux_lem_11934 g).dist_eq y.aux_sym_2728 0,
    A.toAuxStruct53.aux_sym_4690]

end AuxNs2823

namespace aux_sym_190.AuxNs2514
variable {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (h : K.AuxNs2514)
include h

private theorem aux_le_lem_5033 : K.S.aux_sym_9945 ≤ K.D₀ :=
  h.aux_sym_9945.trans ((div_le_self h.aux_lt_lem_956.le (h.aux_le_lem_73 60)).trans h.low.2.2.1)

private theorem aux_lem_6341 {c : ℕ} {y : A.M.F} (hy : K.AuxNs1457 c y) (hc : c ≤ K.Q ^ 200) :
    K.S.AuxNs1402 y := by
  obtain ⟨aux_sym_10730, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have h_step_16186 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.aux_le_lem_9556
  refine ⟨aux_sym_10730, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.aux_lt_lem_780.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.aux_lt_lem_883 200).le h_step_16186) h.aux_lt_lem_780.le
    _ ≤ K.S.aux_sym_9049 := h.low.2.1

private theorem aux_lem_3564 {y : A.M.F} (hy : K.aux_sym_7899 y) : K.S.AuxNs1402 y := by
  obtain ⟨aux_sym_10730, hI, hD⟩ := hy
  have aux_sym_9724 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.fld_374; omega) (by norm_num)
  refine ⟨aux_sym_10730, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.aux_le_lem_42 (by norm_num)) aux_sym_9724)
          h.aux_lt_lem_780.le
    _ ≤ K.S.aux_sym_9049 := h.low.2.1

private theorem aux_lem_20950 (transfer : AuxNs228) : NnrealStruct3 K := by
  have aux_sym_1531 := h.aux_lt_lem_780
  have aux_sym_9724 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have h_step_16186 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.aux_le_lem_9556
  have aux_sym_9945 := h.aux_le_lem_5033
  refine ⟨fun c y hy hc => h.aux_lem_6341 hy hc, ?mid, fun y hy => h.aux_lem_3564 hy, ?mono, ?mv, ?box,
    ?smul, ?aux_sym_5339, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨aux_sym_10730, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' aux_sym_1531.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.aux_lt_lem_883 10).le h_step_16186) aux_sym_1531.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    exact ⟨aux_sym_10730, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) aux_sym_1531.le)⟩
  case mv =>
    intro g y aux_sym_10730
    have hD : A.D (g • y) = A.D y := A.aux_eq_lem_5493 g aux_sym_10730
    refine ⟨hD, AuxNs2823.aux_eq_lem_4066 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, h_step_12033⟩ := hy
      exact ⟨aux_sym_10730.aux_sym_192 g, AuxNs2793.aux_lem_1490 hI g, hD ▸ h_step_12033⟩
    · obtain ⟨-, hI, h_step_12033⟩ := hy
      exact ⟨aux_sym_10730.aux_sym_192 g, AuxNs2793.aux_lem_1490 hI g, hD ▸ h_step_12033⟩
    · obtain ⟨-, hI, h_step_12033⟩ := hy
      exact ⟨aux_sym_10730.aux_sym_192 g, AuxNs2793.aux_lem_1490 hI g, hD ▸ h_step_12033⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.fld_374; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.aux_lem_6341 hy hc) (h.aux_lem_6341 hy' hc')).1
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    obtain ⟨h_step_11047, hI', hD'⟩ := hy'
    refine ⟨aux_sym_10730.box h_step_11047, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    refine ⟨aux_sym_10730.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [AuxNs2823.nnreal_eq_lem_43, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case aux_sym_5339 =>
    intro y hy
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    refine ⟨aux_sym_10730.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, AuxNs2823.nnreal_eq_lem_43]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    exact ⟨aux_sym_10730.2 l, (K.S.aux_sym_8186.box.step y _ l aux_sym_10730 hI).trans hD⟩
  case ind =>
    intro N T x hT aux_sym_8921 hN hx
    have h_step_18414 := h.aux_lem_6341 hx (h.aux_le_lem_971 200)
    obtain ⟨fx, h_step_52395, h_step_14152⟩ := hx
    have aux_sym_4002 : A.AuxNs1526 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) := (AuxStruct6.AuxNs1526.aux_sym_294 hT).smul _
    have h_step_33445 : aux_sym_10033.AuxNs2652 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T : A.M.F) (N * 1) :=
      (AuxNs2823.aux_lem_33131 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_step_5413 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.aux_lt_lem_883 9).le aux_sym_1531.le
    have h_step_32482 : A.D ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [AuxNs2823.nnreal_eq_lem_43, A.aux_eq_lem_1792]
      calc (N : ℝ) * -A.aux_sym_377 T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left aux_sym_8921 (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_step_5413
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_step_43820 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.aux_le_lem_42 (by norm_num)) aux_sym_9724) aux_sym_1531.le
    have h_step_33051 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.aux_le_lem_7539 (i := 0) (j := 10) (by norm_num))
    have h_step_41978 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have h_step_19339 : K.aux_sym_7899 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) :=
      ⟨aux_sym_4002, h_step_33445.mono (by rw [mul_one]; exact hN.trans h_step_41978), h_step_32482.trans h_step_43820⟩
    refine ⟨h_step_19339, ?_⟩
    have hB := (transfer K.S x _ h_step_18414 (h.aux_lem_3564 h_step_19339)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_step_33051
    refine ⟨fx.box aux_sym_4002, (h_step_52395.box h_step_33445).mono (by omega), ?_⟩
    have aux_sym_918 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left aux_sym_1531.le (one_le_mul_of_one_le_of_one_le (h.aux_le_lem_73 9) h_step_16186)
    have h_step_46354 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.aux_le_lem_2126 (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e aux_sym_9724) aux_sym_1531.le
    rw [Nat.cast_one, one_mul] at h_step_14152
    linarith
  case zero =>
    refine ⟨AuxStruct6.AuxNs1526.aux_sym_256, by rw [zero_mul]; exact aux_sym_10033.AuxNs2652.aux_sym_256, ?_⟩
    rw [A.aux_lem_13119, Nat.cast_zero, zero_mul]

end aux_sym_190.AuxNs2514

theorem aux_lem_22661 : auxDef_13350 := fun transfer _ _ _ h => h.aux_lem_20950 transfer

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
