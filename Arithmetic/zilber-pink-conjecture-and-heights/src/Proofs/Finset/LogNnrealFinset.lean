import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ}

theorem aux_lem_33131 (U : A.M.Sub Unit) : aux_sym_10033.AuxNs2652 (aux_sym_6440.aux_sym_294 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, aux_sym_6440.aux_eq_lem_13615 U (by norm_num), aux_sym_6440.aux_eq_lem_12890 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [aux_sym_6440.aux_sym_4019, h₀, h₁]

theorem nnreal_eq_lem_43 (N : ℕ) (y : A.M.F) : d.D ((N : ℝ≥0) • y) = N * d.D y := by
  have e := d.aux_sym_2338 (N : ℝ≥0) 0 y
  rw [aux_sym_6440.aux_eq_lem_6083] at e
  rw [e, NNReal.coe_natCast]

theorem aux_le_lem_6019 {y : A.M.F} {R : ℕ} (aux_sym_10730 : A.AuxNs1526 y) (hy : aux_sym_10033.AuxNs2652 y R) (l : ℤ) :
    -d.deg (y.step l) ≤ d.D y := by
  have sum := d.finset_sum_eq_lem_72 (aux_sym_279.AuxNs3.triv A) aux_sym_10730 hy
  simp only [d.aux_eq_lem_2290, d.aux_eq_lem_12969] at sum
  rw [sum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (f := fun i : ℤ => -d.deg (y.step i))
      (fun i _ => neg_nonneg.2 (d.nonpos _ (aux_sym_10730.2 _))) hl
  · have zero : -d.deg (y.step l) = 0 := by
      rcases le_or_gt l (-(R : ℤ)) with hle | hgt
      · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
        rw [hy.2.1] at mono
        rw [top_le_iff.1 mono, d.aux_eq_zero_lem_858, neg_zero]
      · have hR : (R : ℤ) + 1 ≤ l := by
          by_contra hc
          exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
        have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
        rw [hy.2.2] at mono
        rw [le_bot_iff.1 mono, d.aux_lem_32774, neg_zero]
    rw [zero]
    exact Finset.sum_nonneg fun i _ => neg_nonneg.2 (d.nonpos _ (aux_sym_10730.2 _))

theorem aux_le_lem_10485 {C : ℝ} (hC : d.logDef_47 C) {y z : A.M.F} {R : ℕ} (hR : 1 ≤ R) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z)
    (hy : aux_sym_10033.AuxNs2652 y R) (hz : aux_sym_10033.AuxNs2652 z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  have h := d.log_le_lem_594 (aux_sym_279.AuxNs3.triv A) hC one_pos (by exact_mod_cast hR) aux_sym_10730 aux_sym_403 (aux_iff_lem_984.2 hy)
    (aux_iff_lem_984.2 hz)
  simpa only [d.aux_eq_lem_2290] using h

namespace aux_sym_190.AuxNs2514
variable {K : aux_sym_190 d n} (h : K.AuxNs2514)
include h

theorem aux_le_lem_7763 : K.S.c₀ * K.S.aux_sym_4644 * Real.log (2 * K.S.aux_sym_4644 / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.S.c₀ := K.S.hA.nonneg
  have aux_sym_6736 : (1 : ℝ) ≤ K.S.aux_sym_4644 := by exact_mod_cast K.S.one_le
  have aux_sym_6360 : Real.log (2 * K.S.aux_sym_4644 / 1) ≤ 2 * K.S.aux_sym_4644 := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_20754 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self h.aux_lt_lem_956.le (h.aux_le_lem_73 60)
  calc K.S.c₀ * K.S.aux_sym_4644 * Real.log (2 * K.S.aux_sym_4644 / 1) ≤ K.S.c₀ * K.S.aux_sym_4644 * (2 * K.S.aux_sym_4644) :=
        mul_le_mul_of_nonneg_left aux_sym_6360 (mul_nonneg c0 (Nat.cast_nonneg _))
    _ = 2 * K.S.c₀ * (K.S.aux_sym_4644 : ℝ) ^ 2 := by ring
    _ ≤ K.D₀ := h.aux_sym_9945.trans (h_step_20754.trans h.low.2.2.1)

theorem aux_lem_5502 {y : A.M.F} {c : ℕ} (hy : aux_sym_10033.AuxNs2652 y (c * K.ρ)) (hc : c ≤ K.Q ^ 60) : aux_sym_10033.AuxNs2652 y K.S.aux_sym_4644 :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

theorem aux_le_lem_1038 {c : ℕ} (hc : c ≤ K.Q ^ 60) : (c : ℝ) * K.D₀ ≤ K.S.aux_sym_9049 := by
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 60 := by exact_mod_cast hc
  have h_step_16186 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.aux_le_lem_9556
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.aux_lt_lem_780.le
    _ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.aux_lt_lem_883 60).le h_step_16186) h.aux_lt_lem_780.le
    _ ≤ K.S.aux_sym_9049 := h.low.2.1

theorem aux_lem_20950 : NnrealStruct3 K := by
  have aux_sym_1531 := h.aux_lt_lem_780
  have aux_sym_9724 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have h_step_16186 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.aux_le_lem_9556
  refine ⟨?low, ?mid, ?h_step_42373, ?mono, ?mv, ?box, ?smul, ?aux_sym_5339, ?step, ?ind, ?zero⟩
  case low =>
    intro c y hy hc
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    exact ⟨aux_sym_10730, h.aux_lem_5502 hI hc, hD.trans (h.aux_le_lem_1038 hc)⟩
  case mid =>
    intro c y hy hc
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨aux_sym_10730, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' aux_sym_1531.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.aux_lt_lem_883 10).le h_step_16186) aux_sym_1531.le
  case h_step_42373 =>
    intro y hy
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    have q : K.Q ^ 10 ≤ K.Q ^ 60 := Nat.pow_le_pow_right (by have := h.fld_374; omega) (by norm_num)
    refine ⟨aux_sym_10730, h.aux_lem_5502 hI q, hD.trans ?_⟩
    calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.aux_le_lem_42 (by norm_num)) aux_sym_9724) aux_sym_1531.le
      _ ≤ K.S.aux_sym_9049 := h.low.2.1
  case mono =>
    intro c c' y hy hcc
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    exact ⟨aux_sym_10730, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) aux_sym_1531.le)⟩
  case mv =>
    intro g y aux_sym_10730
    have hD : d.D (g • y) = d.D y := d.aux_eq_lem_5493 g aux_sym_10730
    refine ⟨hD, AuxNs549.aux_eq_lem_4066 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, h_step_12033⟩ := hy
      exact ⟨aux_sym_10730.aux_sym_192 g, AuxNs2793.aux_lem_1490 hI g, hD ▸ h_step_12033⟩
    · obtain ⟨hI, h_step_12033⟩ := hy
      exact ⟨AuxNs2793.aux_lem_1490 hI g, hD ▸ h_step_12033⟩
    · obtain ⟨-, hI, h_step_12033⟩ := hy
      exact ⟨aux_sym_10730.aux_sym_192 g, AuxNs2793.aux_lem_1490 hI g, hD ▸ h_step_12033⟩
  case box =>
    intro c c' y y' hy hy' hcc
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    obtain ⟨h_step_11047, hI', hD'⟩ := hy'
    have hc : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right _ _) hcc
    have hc' : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left _ _) hcc
    have hB := aux_le_lem_10485 K.S.hA.box K.S.one_le aux_sym_10730 h_step_11047 (h.aux_lem_5502 hI hc) (h.aux_lem_5502 hI' hc')
    refine ⟨aux_sym_10730.box h_step_11047, (hI.box hI').mono (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    have aux_sym_9945 := h.aux_le_lem_7763
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    refine ⟨aux_sym_10730.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [nnreal_eq_lem_43, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case aux_sym_5339 =>
    intro y aux_sym_10730 hy
    obtain ⟨hI, hD⟩ := hy
    refine ⟨aux_sym_10730.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, nnreal_eq_lem_43]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2
  case step =>
    intro c y l hy
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    exact ⟨aux_sym_10730.2 l, (aux_le_lem_6019 aux_sym_10730 hI l).trans hD⟩
  case ind =>
    intro N T x hT aux_sym_8921 hN hx
    obtain ⟨fx, h_step_52395, h_step_14152⟩ := hx
    have aux_sym_4002 : A.AuxNs1526 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) := (aux_sym_279.AuxNs1526.aux_sym_294 hT).smul _
    have h_step_33445 : aux_sym_10033.AuxNs2652 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T : A.M.F) (N * 1) := (aux_lem_33131 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_step_5413 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.aux_lt_lem_883 9).le aux_sym_1531.le
    have h_step_32482 : d.D ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [nnreal_eq_lem_43, d.aux_eq_lem_1792]
      calc (N : ℝ) * -d.deg T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_left aux_sym_8921 (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_step_5413
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_step_43820 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.aux_le_lem_42 (by norm_num)) aux_sym_9724) aux_sym_1531.le
    have h_step_33051 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (h.aux_le_lem_7539 (i := 0) (j := 10) (by norm_num))
    have h_step_41978 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨⟨aux_sym_4002, h_step_33445.mono (by rw [mul_one]; exact hN.trans h_step_41978), h_step_32482.trans h_step_43820⟩, ?_⟩
    have hq : (1 : ℕ) ≤ K.Q ^ 60 := h.aux_le_lem_971 60
    have h_step_51529 : K.ρ ≤ K.S.aux_sym_4644 := le_trans (Nat.le_mul_of_pos_left _ hq) h.low.1
    have hB := aux_le_lem_10485 K.S.hA.box K.S.one_le fx aux_sym_4002 (h_step_52395.mono (by rw [one_mul]; exact h_step_51529))
      (h_step_33445.mono (by rw [mul_one]; exact hN.trans h_step_51529))
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_step_33051
    refine ⟨fx.box aux_sym_4002, (h_step_52395.box h_step_33445).mono (by omega), ?_⟩
    have aux_sym_9945 := h.aux_le_lem_7763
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
    refine ⟨aux_sym_279.AuxNs1526.aux_sym_256, by rw [zero_mul]; exact aux_sym_10033.AuxNs2652.aux_sym_256, ?_⟩
    rw [d.aux_lem_13119, Nat.cast_zero, zero_mul]

end aux_sym_190.AuxNs2514

theorem aux_sym_2777 : AuxNs2823 := by
  intro A d n K h
  exact h.aux_lem_20950

theorem aux_lem_22661 : auxDef_13350 := fun _ => aux_sym_2777

end aux_sym_5167.E.AuxStruct286
