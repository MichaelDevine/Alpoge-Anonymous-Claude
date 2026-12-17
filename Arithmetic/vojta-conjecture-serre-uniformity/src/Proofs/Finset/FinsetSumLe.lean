module
public import Proofs.WittVector.WittNumberFieldMvpoly23

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open Finset

private theorem sum_le_lem_445 (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have aux_sym_5406 : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [aux_sym_5406]
    nlinarith

private theorem aux_le_lem_10105 (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := sum_le_lem_445 d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem aux_le_lem_3852 (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * auxDef_2895 q m + 9 * d * q) ≤ auxDef_2581 s m κ d q t := by
  have hr : 1 ≤ auxDef_4097 q t ^ 4 := Nat.one_le_pow _ _ (by unfold auxDef_4097; positivity)
  have hE : 1 ≤ auxDef_9390 q s (auxDef_3824 s q t) m κ := by unfold auxDef_9390; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ auxDef_4798 d q s (auxDef_3824 s q t) m κ (d + 1) := by
    simp only [auxDef_4798]; nlinarith
  unfold auxDef_2581 aux_decl_644
  set X := auxDef_12073 s (auxDef_3824 s q t) m + auxDef_10147 q s (auxDef_3824 s q t) m
  set K' := auxDef_2895 q m
  set G := auxDef_4798 d q s (auxDef_3824 s q t) m κ (d + 1)
  set R := auxDef_4097 q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem aux_lem_16620 (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ) (w : AuxNs4792 (auxDef_4097 q t) → ℝ)
    (aux_sym_5952 : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ auxDef_3049 q (auxDef_4097 q t) (auxDef_10494 q (auxDef_4097 q t) h o A J w) ∧
      auxDef_3049 q (auxDef_4097 q t) (auxDef_10494 q (auxDef_4097 q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < auxDef_4097 q t := by unfold auxDef_4097; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [auxDef_3049, auxDef_10494]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (auxDef_4097 q t : ℝ) * ((q * h - A + o) / (auxDef_4097 q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) aux_sym_5952]
  nlinarith [mul_nonneg (mul_nonneg ho aux_sym_5952.le) (by linarith : (0 : ℝ) ≤ q - 2)]

theorem aux_lem_8415 : auxDef_12579 := by
  intro d q t s m κ h o A w hd hq hh ho h_step_12727 _ _ j hj1 h_step_4516
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have aux_sym_5952 : 0 < aux_decl_797 d q m h := by unfold aux_decl_797; positivity
  obtain ⟨h_step_10530, h_step_38512⟩ := aux_lem_16620 q t hq h o A (aux_decl_797 d q m h) w aux_sym_5952 hh ho
  have hk : 10 * (d : ℝ) * (2 * (auxDef_2895 q m : ℝ) + 9 * d * q) ≤ (auxDef_2581 s m κ d q t : ℝ) := by
    exact_mod_cast aux_le_lem_3852 s m κ d q t hd hq
  simp only [auxDef_13068, auxDef_4798, auxDef_9390]
  push_cast
  set J := aux_decl_797 d q m h with h_step_5234
  set χ := auxDef_3049 q (auxDef_4097 q t) (auxDef_10494 q (auxDef_4097 q t) h o A J w)
  set K := (auxDef_10147 q s (auxDef_3824 s q t) m : ℝ)
  set k := (auxDef_2581 s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := aux_le_lem_10105 d K κ hd' hK hκ i
  have aux_sym_9176 : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg aux_sym_9176 h_step_10530, ?_⟩
  have hG : 8 ≤ G := by
    have h_step_21241 : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have h_step_28526 : J ≤ h * k := by
    rw [h_step_5234, aux_decl_797]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have aux_sym_6142 : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (auxDef_2895 q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have h_step_27728 : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ aux_sym_6142 aux_sym_5952]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC h_step_38512 h_step_10530 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_12727 (by linarith : (0 : ℝ) ≤ G), mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize h_step_27728
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key aux_sym_5952.le
    _ = G * (d * (h - o) / J) := by ring

end aux_sym_5167.AuxNs477
