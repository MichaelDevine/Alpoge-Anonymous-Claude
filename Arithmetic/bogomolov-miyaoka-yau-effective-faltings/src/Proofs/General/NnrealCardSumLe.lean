import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem le_of_nnreal_lem_168 (hR : nnrealDef_206) (hG : nnrealDef_226) (hK' : nnrealCardSumDef_6) (h_step_26370 : AuxNs5326)
    (hB : AuxNs2765) (hD : distNnrealDef) {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : AuxNs97 K dep τ) (hK : K.Std)
    (hS : AuxNs38 K dep τ) (s t : aux_sym_788 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.AuxNs1526 y ∧ K.AuxNs3690 y ∧ K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) (G.wt dep s t) y (K.aux_sym_5656 60) 100 1 ∧
      A.D y ≤ K.aux_decl_372 a.aux_sym_10777 (G.wt dep s t) + K.aux_sym_5656 60 * K.lam * K.J ∧ aux_sym_2804 y.aux_sym_2728 ≤ K.Q * K.lam ∧
      A.logDef_120 a.q a.Λ y ≤ 2 * K.aux_sym_5656 9 * K.lam * K.J := by
  have hN := hK.num
  have h_step_18731 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).nnreal_fld_5 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.aux_lt_lem_1298]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.aux_le_lem_2126 (by norm_num)
  obtain ⟨y, h_step_10209, hrp, h_step_9743⟩ := hK' K hK a.F a.aux_sym_10777 (G.wt dep s t) a.aux_sym_662
    (fun α => (a.size α).1) h_step_18731.card.2.2 hsum
  have aux_sym_9871 : K.S.AuxStruct302 a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.aux_sym_10777 a.aux_sym_662 h_step_18731.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have h_step_14260 := (hD K hN a.F (K.aux_sym_6674 (AuxStruct196 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.aux_sym_5656 60) (K.aux_sym_5656 60)
    100 100 1 1 aux_sym_9871 hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.aux_le_lem_7539 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have h_step_33099 : K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.aux_sym_5656 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (h_step_26370 K hN a.F (K.aux_sym_6674 (AuxStruct196 dep))).mono _ y _ _ _ _ _ _ hrp (hN.aux_le_lem_9100 (by norm_num))
      (by norm_num) (hN.aux_le_lem_971 10)
  have h_step_9445 := a.aux_sym_5421 1 s t y one_pos hst h_step_33099
  simp only [Nat.cast_one, one_mul] at h_step_9445
  have h_step_14821 : K.aux_sym_5656 60 ≤ K.lam := (hN.aux_le_lem_9100 (Nat.zero_le 60)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
  have aux_sym_6910 : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.aux_le_lem_3416, hN.aux_sym_9855]
  have h_step_15734 : K.aux_sym_5656 60 * K.lam * K.J ≤ K.aux_sym_5656 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.aux_le_lem_9100 (by norm_num)) hN.aux_sym_9855.le) hN.aux_lt_lem_956.le
  refine ⟨y, hrp.1.1, h_step_10209, hrp, h_step_9743, ?_, ?_⟩
  · have := (abs_le.1 h_step_14260).2
    linarith
  · unfold AuxStruct6.logDef_120
    linarith

theorem aux_lem_23877 : auxDef_10175 := by
  intro hR hG hK' h_step_26370 hB hD h_step_28517 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : aux_sym_788 dep → ℝ≥0, ∃ y : A.M.F, A.AuxNs1526 y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.AuxNs3690 y ∧ K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) (G.wt dep s t) y (K.aux_sym_5656 60) 100 1 ∧
      A.D y ≤ K.aux_decl_372 a.aux_sym_10777 (G.wt dep s t) + K.aux_sym_5656 60 * K.lam * K.J ∧ aux_sym_2804 y.aux_sym_2728 ≤ K.Q * K.lam ∧
      A.logDef_120 a.q a.Λ y ≤ 2 * K.aux_sym_5656 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := le_of_nnreal_lem_168 hR hG hK' h_step_26370 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (h_step_28517 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : aux_sym_788 dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.aux_sym_5656 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.aux_sym_5656 4 * K.J) ≤ A.AuxNs3026 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.aux_le_lem_8983 (i := 4) (by norm_num)
      linarith
  choose aux_sym_5807 h_step_21901 h_step_326 h_step_24405 using hl
  exact ⟨⟨x, aux_sym_5807, hxf, hxr, fun s t b => ⟨h_step_21901 s t b, h_step_326 s t b⟩, h_step_24405⟩⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
