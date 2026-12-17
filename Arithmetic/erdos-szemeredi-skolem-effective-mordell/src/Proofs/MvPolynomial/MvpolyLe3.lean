module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

theorem aux_le_lem_9249 (h_step_53597 : auxDef_14188) {n d k r K h e t₀ : ℕ} {κ β aux_sym_9436 la lm aux_sym_6587 G J lam s : ℝ}
    (hG : auxDef_7718 n d k r K h e t₀ (κ + β) β) (hlH : 0 < aux_sym_9436) (aux_sym_5952 : J = 4 * ((d : ℝ) + 2) * aux_sym_9436)
    (aux_sym_6910 : lam = aux_sym_9436 / J) (hs : s = 1 / ((K : ℝ) + e)) (h_step_16797 : 0 ≤ la) (hla : 2 * k * la ≤ aux_sym_9436) (h_step_24082 : 0 ≤ lm)
    (hlm : lm ≤ d * (1 + s) * aux_sym_9436) (hlu : aux_sym_9436 - la ≤ aux_sym_6587) (h_step_46039 : lm - la - (d - κ) * aux_sym_9436 + 3 / 2 * β * aux_sym_9436 ≤ G) :
    0 ≤ lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / aux_sym_9436)) ∧
      lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / aux_sym_9436)) + 1 / k ≤
        (K * aux_sym_6587 + ((t₀ : ℝ) - 2) * G) / J := by
  obtain ⟨-, ht₀, aux_sym_5082, hn, -, -, h_step_15953, hdk, hrk, -, hdt, -, -, hnr, -, aux_sym_8976⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h_step_1181 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast aux_sym_5082
  have h_step_2960 : (K : ℝ) + e ≤ k := by exact_mod_cast h_step_15953
  have h_step_28154 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  have h_step_24512 : 2 * (r : ℝ) ^ 2 + 7 ≤ k := by exact_mod_cast hrk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_step_30439 : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hdt' : (d : ℝ) * ((t₀ : ℝ) - 1) ≤ K + e := by
    have h := hdt
    have h1 : 1 ≤ t₀ := by omega
    have : ((d * (t₀ - 1) : ℕ) : ℝ) ≤ ((K + e : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub h1] at this
    exact this
  have h_step_15765 : 0 < J := by rw [aux_sym_5952]; positivity
  have h_step_77 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [aux_sym_6910, aux_sym_5952]; field_simp
  have h_step_41741 : 0 ≤ lam := by rw [h_step_77]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsk : 1 / (k : ℝ) ≤ s := by
    rw [hs]; exact one_div_le_one_div_of_le (by linarith) h_step_2960
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_18945 : (r : ℝ) ≤ k := by nlinarith
  have h_step_51655 : 1 / (k : ℝ) ≤ β := by
    have h2 : 2 * (1 : ℝ) * 1 ≤ β * r := by
      have : 2 * (1 : ℝ) * 1 ≤ 2 * (n : ℝ) * ((d : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        nlinarith
      exact_mod_cast (le_trans this (by exact_mod_cast hnr))
    have h_step_45916 : 0 ≤ β := by
      by_contra hb; push_neg at hb; nlinarith
    rw [div_le_iff₀ aux_sym_6142]
    nlinarith
  have h_step_25833 : 0 ≤ la / aux_sym_9436 := div_nonneg h_step_16797 hlH.le
  have hη : la / aux_sym_9436 ≤ 1 / (2 * k) := by
    rw [div_le_div_iff₀ hlH (by positivity)]; linarith
  have h_step_18742 : la / aux_sym_9436 ≤ β / 2 := by
    calc la / aux_sym_9436 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ β / 2 := by linarith
  have h_step_50033 : la / aux_sym_9436 ≤ s / 2 := by
    calc la / aux_sym_9436 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ s / 2 := by linarith
  have aux_sym_7333 : 0 ≤ lm / aux_sym_9436 := div_nonneg h_step_24082 hlH.le
  have hM : lm / aux_sym_9436 ≤ (1 + s) * d := by
    rw [div_le_iff₀ hlH]; linarith
  have h_step_55305 : (1 - la / aux_sym_9436) * aux_sym_9436 ≤ aux_sym_6587 := by
    have : (1 - la / aux_sym_9436) * aux_sym_9436 = aux_sym_9436 - la := by field_simp
    rw [this]; exact hlu
  have hG' : (lm / aux_sym_9436 - la / aux_sym_9436 - (d - (κ + β)) + β / 2) * aux_sym_9436 ≤ G := by
    have : (lm / aux_sym_9436 - la / aux_sym_9436 - (d - (κ + β)) + β / 2) * aux_sym_9436 = lm - la - (d - κ) * aux_sym_9436 + 3 / 2 * β * aux_sym_9436 := by
      field_simp; ring
    rw [this]; exact h_step_46039
  have h_step_7688 := h_step_53597 d K e t₀ k (κ + β) β (la / aux_sym_9436) s aux_sym_9436 (lm / aux_sym_9436) aux_sym_6587 G (by omega) hs h_step_25833 h_step_18742 h_step_50033 hlH.le aux_sym_7333
    hM ht₀ (by exact_mod_cast aux_sym_6142) h_step_55305 hG' aux_sym_8976
  have aux_sym_4289 : (0 : ℝ) ≤ (1 + s) * d := by positivity
  refine ⟨mul_nonneg h_step_41741 ?_, ?_⟩
  · have h1 : ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / aux_sym_9436) ≤ ((t₀ : ℝ) - 1) * ((1 + s) * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((t₀ : ℝ) - 1) * ((1 + s) * d) ≤ (1 + s) * (K + e) := by
      have : ((t₀ : ℝ) - 1) * ((1 + s) * d) = (1 + s) * ((d : ℝ) * ((t₀ : ℝ) - 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hdt' (by linarith)
    linarith
  · rw [le_div_iff₀ h_step_15765]
    have h_step_7242 : lam * J = aux_sym_9436 := by rw [aux_sym_6910]; field_simp
    have h_step_27728 : 1 / (k : ℝ) * J = 4 * ((d : ℝ) + 2) * aux_sym_9436 / k := by rw [aux_sym_5952]; field_simp
    have : (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / aux_sym_9436)) + 1 / k) * J =
        (1 + s) * (K + e) * aux_sym_9436 - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / aux_sym_9436) * aux_sym_9436 + 4 * ((d : ℝ) + 2) * aux_sym_9436 / k := by
      rw [add_mul, h_step_27728]
      have : lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / aux_sym_9436)) * J =
          (lam * J) * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / aux_sym_9436)) := by ring
      rw [this, h_step_7242]; ring
    rw [this]
    exact h_step_7688

theorem aux_le_lem_3393 {n d k r K h e t₀ : ℕ} {κ β aux_sym_9436 lx ly J lam s : ℝ} (hG : auxDef_7718 n d k r K h e t₀ κ β)
    (hlH : 0 < aux_sym_9436) (h_step_13788 : aux_sym_9436 ≤ lx) (h_step_18595 : aux_sym_9436 ≤ ly) (aux_sym_5952 : J = 4 * ((d : ℝ) + 2) * aux_sym_9436) (aux_sym_6910 : lam = aux_sym_9436 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧
      lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h : ℕ) * (ly / J) := by
  obtain ⟨hh, -, aux_sym_5082, -, -, -, -, hdk, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h_step_1181 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast aux_sym_5082
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h_step_28154 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have h_step_15765 : 0 < J := by rw [aux_sym_5952]; positivity
  have h_step_77 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [aux_sym_6910, aux_sym_5952]; field_simp
  have h_step_41741 : 0 ≤ lam := by rw [h_step_77]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h_step_6837 : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) h_step_1181
  refine ⟨mul_nonneg h_step_41741 (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [aux_sym_6910]; exact div_le_div_of_nonneg_right h_step_13788 h_step_15765.le
  have hy : lam ≤ ly / J := by rw [aux_sym_6910]; exact div_le_div_of_nonneg_right h_step_18595 h_step_15765.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have h_step_40754 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  have aux_sym_8119 : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left h_step_6837 (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) h_step_28154
      _ = 1 * lam := by rw [h_step_77, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' h_step_41741
  push_cast at hx3 h_step_40754 ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end aux_sym_5167.AuxNs191
