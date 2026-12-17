import Proofs.Topology.ZmodFilterDistDefs3
import Proofs.Norm.ZmodPrimeNormLe3

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5582.AuxNs1686
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

private theorem aux_le_lem_1060 {J : ℝ} (aux_sym_5952 : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primeFinsetDef_13 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime :=
      Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

private theorem card_le_lem_123 (n k t J lam L aux_sym_10288 card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t)
    (aux_sym_5952 : 20 ≤ J)
    (h_step_22575 : t ^ 7 ≤ J) (hL : 0 ≤ L) (h_step_2181 : L ≤ lam)
    (h_step_29808 : |aux_sym_10288 - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (aux_sym_6142 : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * aux_sym_10288) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * aux_sym_10288) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤
        n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have aux_sym_9461 : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have aux_sym_5940 : 0 ≤ t⁻¹ ^ 2 := by positivity
  have h_step_17050 : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL h_step_2181 2
  rw [abs_le] at h_step_29808
  have h_step_44797 : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right h_step_17050 (sq_nonneg L)
  have aux_sym_4938 : 0 ≤ aux_sym_10288 := by nlinarith [sq_nonneg L]
  have h_step_43809 : aux_sym_10288 ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have aux_sym_2679 : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have aux_sym_9197 : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) aux_sym_9197 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with h_step_49587
  have aux_sym_9284 : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX aux_sym_2679 (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have h_step_2406 : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) aux_sym_5952 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have aux_sym_7858 : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right h_step_22575 (sq_nonneg J)
      nlinarith
    have aux_sym_755 : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have aux_sym_2105 : 0 ≤ n * lam ^ 2 := by positivity
  have h_step_55079 : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P =
      n * lam ^ 2 * (Q / P) := by
    rw [h_step_49587]; ring
  have aux_sym_10925 : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have aux_sym_1183 : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left aux_sym_10925 aux_sym_2105
  have T1 : t⁻¹ ^ 2 * (n * aux_sym_10288) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_43809 hn) aux_sym_5940
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) =
      n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have h_step_50766 : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg aux_sym_2105 (div_nonneg aux_sym_9284 P0.le)
  rw [h_step_55079]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * aux_sym_10288) := mul_nonneg aux_sym_5940 (mul_nonneg hn aux_sym_4938)
    linarith
  · linarith

theorem aux_lem_27320 : auxDef_5224 := by
  intro h_step_20556 A d n W
  have hB := W.aux_sym_9862
  have hT := W.aux_sym_7346
  have aux_sym_5952 : (0 : ℝ) ≤ W.J := by linarith [hB.aux_sym_1946]
  have hη := aux_lem_23256 hT.aux_sym_9646
  obtain ⟨𝒥, h_step_6528, -⟩ := hT.aux_sym_5969
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ aux_sym_1256.aux_sym_231 (aux_sym_36 W.t) x ≤ ((aux_sym_7722 W.b W.t : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast aux_le_lem_9632)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k aux_sym_8036 ha hk
    obtain ⟨hc, h1, h2⟩ := aux_le_lem_1060 aux_sym_5952 hP
    obtain ⟨h_step_12645, hζ⟩ := h_step_6528 P h1 h2
    have aux_sym_10693 : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := h_step_20556 aux_sym_8036 a ha k (P : ℕ) (A.res P) (aux_sym_36 W.t) W.Λ (𝒥 P h1 h2)
        ((aux_sym_7722 W.b W.t : ℕ) : ℝ) h_step_12645 hη.1 hη.2
      hl aux_sym_10693
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.aux_sym_1946; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((aux_sym_7722 W.b W.t : ℕ) : ℝ) ^ 2 := by positivity
    have aux_sym_2075 : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((aux_sym_7722 W.b W.t : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤
            2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((aux_sym_7722 W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.cardDef_123 k (∑ q, (a q : ℝ)) = aux_sym_36 W.t * (n * aux_sym_10288 W.t W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((aux_sym_7722 W.b W.t : ℕ) : ℝ) ^ 2 /
            (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl aux_sym_2075) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ W.t := hB.fld_360.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h_step_32704 : (20 : ℝ) ≤ W.t := by linarith
    have h_step_22575 : W.t ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.fld_723; omega)) hB.fld_24
    have hL : 0 < W.t ^ W.b := by positivity
    have hsq := sum_le_lem_276 (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * W.t ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := card_le_lem_123 n k W.t W.J ((aux_sym_7722 W.b W.t : ℕ) : ℝ) (W.t ^ W.b) (aux_sym_10288 W.t W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) h_step_32704 hB.aux_sym_1946 h_step_22575 hL.le aux_le_lem_9632 hsq
          (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end aux_sym_5167.E.AuxNs5582.AuxNs1686
