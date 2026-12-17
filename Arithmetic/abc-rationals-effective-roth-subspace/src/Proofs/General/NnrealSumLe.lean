import Proofs.Finset.NnrealFinsetCardLe15
import Proofs.Metric.DistExpNnreal
import Proofs.General.AuxLemmas1317

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs97
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : AuxNs97 K dep τ)

theorem le_of_nnreal_lem_145 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (N : ℕ)
    (s t : aux_sym_788 dep → ℝ≥0) (y : A.M.F) (hN : 0 < N) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hy : K.AuxNs6121 a.frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.auxDef_10380 50) 10 (K.Q ^ 10)) :
    N * (K.auxDef_8140 a.aux_sym_7746 (G.wt dep s t) - 3 * K.auxDef_10380 9 * K.auxDef_482 * K.J) ≤
      d.D y := by
  have h_step_9445 := a.aux_sym_5421 N s t y hN hst hy
  have h_step_17052 : AuxNs114.auxDef_12039 K.level a.frame y (N * K.auxDef_10380 50) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    simpa using hy.aux_sym_1785 h
  have htop := a.top y _ (hy.1.aux_lem_30855 h le_rfl)
    (mul_nonneg N.cast_nonneg (h.aux_lt_lem_1327 50).le) h_step_17052
  unfold AuxNs4466.logDef_98 at htop
  have aux_sym_9871 := (AuxNs3387.of_card_lem_104 (Z' := a.frame) h 1 a.aux_sym_662 (fun α => (a.size α).2)
    (card_le_lem_233 h hs).2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.aux_le_lem_8804 (show 10 < 59 by norm_num)
    omega
  have h_step_14260 := (abs_le.1 (hy.dist_eq_zero_of_nnreal_lem_4 h aux_sym_9871 hy le_rfl le_rfl hc).2.2.1).2
  have hgd := (nnreal_sum_le_lem_2 h hs N s t hst).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_5952 := h.aux_lt_lem_956
  have aux_sym_6910 := h.aux_le_lem_4513
  have hP : 0 ≤ (N : ℝ) * K.J * K.auxDef_482 := by positivity
  have aux_sym_1340 : K.Q * K.auxDef_10380 10 = K.auxDef_10380 9 := h.aux_eq_lem_12089 9
  have h_step_43925 := h.aux_eq_lem_4604 (a := 11) (i := 39) (j := 50) rfl
  have h_step_48083 : K.auxDef_10380 50 ≤ K.auxDef_482 := h.aux_le_lem_2386 (Nat.zero_le 50) |>.trans_eq
    K.aux_eq_lem_5984
  have aux_sym_6475 := h.aux_le_lem_731 (show 9 < 10 by norm_num)
  have h_step_43622 := h.aux_le_lem_731 (show 9 < 39 by norm_num)
  have h_step_44269 := h.aux_le_lem_731 (show 9 < 40 by norm_num)
  have h_step_6081 := h.aux_lt_lem_1327 10
  have h_step_21628 := h.aux_lt_lem_1327 40
  have a1 : K.auxDef_10380 10 * K.J * aux_sym_2804 y.aux_sym_2728 ≤
      9 / 10 * K.auxDef_10380 9 * (N * K.J * K.auxDef_482) +
        K.auxDef_10380 10 * (N * K.J * K.auxDef_482) :=
    calc K.auxDef_10380 10 * K.J * aux_sym_2804 y.aux_sym_2728
        ≤ K.auxDef_10380 10 * K.J * (N * (9 / 10 * K.Q * K.auxDef_482) + N * K.auxDef_482) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left h_step_48083 (N.cast_nonneg (α := ℝ))]
      _ = 9 / 10 * (K.Q * K.auxDef_10380 10) * (N * K.J * K.auxDef_482) +
          K.auxDef_10380 10 * (N * K.J * K.auxDef_482) := by ring
      _ = _ := by rw [aux_sym_1340]
  have a2 : (K.Q : ℝ) ^ 11 * K.auxDef_482 * K.J * (N * K.auxDef_10380 50) =
      K.auxDef_10380 39 * (N * K.J * K.auxDef_482) := by
    rw [← h_step_43925]; ring
  have a3 : K.auxDef_10380 40 * K.J ≤ K.auxDef_10380 40 * (N * K.J * K.auxDef_482) :=
    mul_le_mul_of_nonneg_left (by nlinarith [one_le_mul_of_one_le_of_one_le hN1 aux_sym_6910]) h_step_21628.le
  nlinarith [mul_le_mul_of_nonneg_right aux_sym_6475 hP, mul_le_mul_of_nonneg_right h_step_43622 hP,
    mul_le_mul_of_nonneg_right h_step_44269 hP, mul_nonneg (h.aux_lt_lem_1327 9).le hP]

theorem le_of_nnreal_lem_124 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ)
    (w : AuxStruct196 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ)
    (hx : K.AuxNs6121 a.frame w x (K.auxDef_10380 60) 100 1) (hn : aux_sym_2804 x.aux_sym_2728 ≤ K.Q * K.auxDef_482)
    (hD : AuxNs4466.logDef_98 d a.q a.Λ x ≤ 2 * K.auxDef_10380 9 * K.auxDef_482 * K.J) :
    ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.auxDef_10380 4 ∧
      -(K.auxDef_10380 4 * K.J) ≤ AuxNs4466.auxDef_9464 d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_step_30786, hComp⟩ :=
    AuxNs114.aux_lem_27620 aux_lem_26229 aux_lem_15950 AuxNs6801.aux_lem_16667
  obtain ⟨h_step_36575, hL2, h_step_25146, h_step_4030⟩ := h.aux_le_lem_1149
  set L : ℕ := ⌈K.auxDef_10380 4⌉₊
  obtain ⟨hfin, aux_sym_9320, h_step_14152⟩ := hx.1
  obtain ⟨hrf, h_step_32379, h_step_16192, hrn, -, c, hc1, aux_sym_514, h_step_26491⟩ :=
    AuxNs4466.aux_lem_27171.aux_sym_3612 A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.aux_sym_10069 hfin aux_sym_9320 h_step_25146
  set r := AuxNs6111.aux_sym_5108 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr : K.AuxNs1251 2 r :=
    ⟨hrf, h_step_32379.mono (by omega), by push_cast at h_step_14152 ⊢; linarith [h.aux_lt_lem_780]⟩
  have h_step_17052 : AuxNs114.auxDef_12039 K.level a.frame r (K.auxDef_10380 60) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine h_step_30786 K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (AuxNs6111.of_nnreal_lem_246 _ _) (AuxNs6111.of_nnreal_lem_459 _ _) (hx.aux_sym_1785 h)) le_rfl ?_ ?_
    · push_cast; linarith [h.aux_sym_10912.1]
    · push_cast; nlinarith [h.aux_le_lem_9047, h.aux_le_lem_4665 10]
  have htop := a.top r _ (hr.aux_lem_30855 h
    (le_trans (by norm_num) (h.fld_374.trans (Nat.le_self_pow (by norm_num) _))))
    (h.aux_lt_lem_1327 60).le h_step_17052
  have aux_sym_5952 := h.aux_lt_lem_956
  have aux_sym_6910 := h.aux_le_lem_4513
  have hP : 0 ≤ K.auxDef_482 * K.J := by positivity
  have aux_sym_1340 : K.Q * K.auxDef_10380 10 = K.auxDef_10380 9 := h.aux_eq_lem_12089 9
  have h_step_48599 := h.aux_eq_lem_4604 (a := 11) (i := 49) (j := 60) rfl
  have aux_sym_8291 : K.auxDef_10380 4 * K.auxDef_10380 4 = K.auxDef_10380 8 * K.auxDef_482 :=
    K.aux_eq_lem_9291 4 4
  have t1 : K.auxDef_10380 10 * K.J * aux_sym_2804 r.aux_sym_2728 ≤ K.auxDef_10380 9 * (K.auxDef_482 * K.J) :=
    calc K.auxDef_10380 10 * K.J * aux_sym_2804 r.aux_sym_2728 ≤ K.auxDef_10380 10 * K.J * (K.Q * K.auxDef_482) := by
          gcongr
          · exact mul_nonneg (h.aux_lt_lem_1327 10).le aux_sym_5952.le
          · exact hrn.trans hn
      _ = K.auxDef_10380 9 * (K.auxDef_482 * K.J) := by rw [← aux_sym_1340]; ring
  have t2 : (K.Q : ℝ) ^ 11 * K.auxDef_482 * K.J * K.auxDef_10380 60 =
      K.auxDef_10380 49 * (K.auxDef_482 * K.J) := by
    rw [← h_step_48599]; ring
  have aux_sym_9222 : K.auxDef_10380 40 * K.J ≤ K.auxDef_10380 40 * (K.auxDef_482 * K.J) := by
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_6910 (mul_nonneg (h.aux_lt_lem_1327 40).le aux_sym_5952.le)]
  have aux_sym_8421 := mul_le_mul_of_nonneg_right (h.aux_le_lem_731 (show 9 < 49 by norm_num)) hP
  have aux_sym_9739 := mul_le_mul_of_nonneg_right (h.aux_le_lem_731 (show 9 < 40 by norm_num)) hP
  have aux_sym_7625 := mul_le_mul_of_nonneg_right (h.aux_le_lem_731 (show 8 < 9 by norm_num)) hP
  refine ⟨c, ?_, ?_, ?_⟩
  · have : (⌊b⌋ : ℝ) + 1 ≤ c := by exact_mod_cast hc1
    linarith [Int.lt_floor_add_one b]
  · have : (c : ℝ) ≤ ⌊b⌋ + L := by exact_mod_cast aux_sym_514
    linarith [Int.floor_le b]
  · by_contra hlt
    push Not at hlt
    have h_step_14704 : (0 : ℝ) < L := by exact_mod_cast h_step_25146
    have h1 : (L : ℝ) * AuxNs4466.auxDef_9464 d a.q a.Λ (x.step c) ≤ -(K.auxDef_10380 8 * (K.auxDef_482
        * K.J)) :=
      calc (L : ℝ) * AuxNs4466.auxDef_9464 d a.q a.Λ (x.step c) ≤ L * -(K.auxDef_10380 4 * K.J) :=
          by gcongr
        _ ≤ K.auxDef_10380 4 * -(K.auxDef_10380 4 * K.J) :=
          mul_le_mul_of_nonpos_right h_step_36575 (by nlinarith [h.aux_lt_lem_1327 4])
        _ = -(K.auxDef_10380 4 * K.auxDef_10380 4 * K.J) := by ring
        _ = _ := by rw [aux_sym_8291]; ring
    unfold AuxNs4466.logDef_98 at htop hD h_step_26491
    linarith [mul_pos (h.aux_lt_lem_1327 9) (mul_pos h.aux_lt_lem_508 aux_sym_5952)]

private theorem aux_lem_93 (h : K.AuxNs1447) (hs : NnrealCardStruct K dep τ) (s t : aux_sym_788 dep → ℝ≥0) :
    ∃ y : A.M.F, A.AuxNs1526 y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.AuxNs1034 y ∧
      K.AuxNs6121 a.frame (G.wt dep s t) y (K.auxDef_10380 60) 100 1 ∧
      d.D y ≤ K.auxDef_8140 a.aux_sym_7746 (G.wt dep s t) + K.auxDef_10380 60 * K.auxDef_482 * K.J ∧
      aux_sym_2804 y.aux_sym_2728 ≤ K.Q * K.auxDef_482 ∧
      AuxNs4466.logDef_98 d a.q a.Λ y ≤ 2 * K.auxDef_10380 9 * K.auxDef_482 * K.J) := by
  have hK := h.aux_sym_3841
  by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
  swap
  · exact ⟨0, (AuxNs3387.aux_lem_14933 hK).1, fun h' => absurd h' hst⟩
  have hw := nnreal_sum_le_lem_2 hK hs 1 s t hst
  have h_step_42243 : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have := hK.aux_le_lem_5181 (show 1 < 28 by norm_num)
    rw [pow_one] at this
    linarith [hw.2, hK.aux_lt_lem_1298]
  have hcard := (card_le_lem_233 hK hs).2.2
  obtain ⟨y, h_step_10209, hy, hD⟩ := h.aux_sym_6509 a.frame a.aux_sym_7746 (G.wt dep s t)
    (fun α => ⟨(a.size α).1, aux_lem_26229.2.1 a.frame a.aux_sym_7746 0 a.aux_sym_662 α⟩) hcard h_step_42243
  have aux_sym_9871 := (AuxNs3387.of_card_lem_104 (Z' := a.frame) hK 1 a.aux_sym_662 (fun α => (a.size α).2)
    hcard).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := hK.aux_le_lem_8804 (show 0 < 59 by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have h_step_14260 := (abs_le.1 (hy.dist_eq_zero_of_nnreal_lem_4 hK aux_sym_9871 hy (by norm_num) (by norm_num) hc).2.2.1).2
  have hgd : AuxNs6801.nnrealDef_119 K.level (G.wt dep s t) 0 ≤ 9 / 10 * K.Q * K.auxDef_482 :=
      by simpa using hw.1
  have hy' : K.AuxNs6121 a.frame (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.auxDef_10380 50) 10
      (K.Q ^ 10) := by
    simpa using hy.mono hK (hK.aux_le_lem_2386 (show 50 ≤ 60 by norm_num)) (by norm_num)
      (hK.aux_le_lem_542 10)
  have h_step_9445 := a.aux_sym_5421 1 s t y one_pos hst hy'
  simp only [Nat.cast_one, one_mul] at h_step_9445
  have h_step_26710 : K.auxDef_10380 60 ≤ K.auxDef_482 :=
    (hK.aux_le_lem_2386 (Nat.zero_le 60)).trans_eq K.aux_eq_lem_5984
  have h_step_43598 : K.auxDef_10380 60 * K.auxDef_482 * K.J ≤ K.auxDef_10380 9 * K.auxDef_482 * K.J := by
    gcongr
    · exact hK.aux_lt_lem_956.le
    · exact hK.aux_lt_lem_508.le
    · exact hK.aux_le_lem_2386 (by norm_num)
  refine ⟨y, hy.1.1, fun _ => ⟨h_step_10209, hy, hD, ?_, ?_⟩⟩
  · nlinarith [hK.aux_le_lem_8344, hK.aux_lt_lem_508]
  · unfold AuxNs4466.logDef_98
    linarith

theorem aux_nonempty_lem_16 (h : K.AuxNs1447) (hs : NnrealCardStruct K dep τ) : Nonempty a.AuxNs117 := by
  choose x hxf hxr using a.aux_lem_93 h hs
  have hl : ∀ s t (b : ℝ), ∃ l : ℤ, b * K.auxDef_5095 ≤ l ∧
      l ≤ b * K.auxDef_5095 + 2 * K.auxDef_10380 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.auxDef_10380 4 * K.J) ≤ AuxNs4466.auxDef_9464 d a.q a.Λ ((x s
          t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hy, -, hn, hD⟩ := hxr s t hst
      obtain ⟨l, hl⟩ := a.le_of_nnreal_lem_124 h.aux_sym_3841 hs _ _ (b * K.auxDef_5095) hy hn hD
      exact ⟨l, hl.1, hl.2.1, fun _ => hl.2.2⟩
    · refine ⟨⌈b * K.auxDef_5095⌉, Int.le_ceil _, ?_, fun h' => absurd h' hst⟩
      linarith [Int.ceil_lt_add_one (b * K.auxDef_5095),
        h.aux_sym_3841.aux_le_lem_8925 (show 4 ≤ 60 by norm_num)]
  choose level h_step_13303 h_step_30873 h_step_55425 using hl
  exact ⟨⟨x, level, hxf, hxr, fun s t b => ⟨h_step_13303 s t b, h_step_30873 s t b⟩, h_step_55425⟩⟩

end AuxNs97

end aux_sym_4781.AuxStruct286
