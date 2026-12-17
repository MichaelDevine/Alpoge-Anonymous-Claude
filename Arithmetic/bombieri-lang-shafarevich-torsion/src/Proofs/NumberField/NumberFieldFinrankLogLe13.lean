import Proofs.WittVector.WittNumberFieldPlaceDefs3
import Proofs.General.AuxLemmas524
import Proofs.General.AuxLemmas446
import Proofs.General.AuxLtLemmas9
import Proofs.NumberField.NumberFieldFinsetLe2
import Proofs.NumberField.NumberFieldFinrankLogLe3
import Proofs.General.AuxLeLemmas34
import Proofs.General.AuxLeLemmas15
import Proofs.General.AuxLeLemmas36
import Proofs.MvPolynomial.Mvpoly12
import Proofs.NumberField.NumberFieldFinsetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht finrankIdealLogDef_6)

namespace AuxNs4548

theorem aux_sym_5700 {k γ : Type} [Field k] [NumberField k] [Fintype γ] (c : γ → k) : 0 ≤ aux_decl_136 c := by
  have h : ∀ i, 0 ≤ ht (c i) := fun i => div_nonneg (Height.zero_le_logHeight₁ (c i)) (Nat.cast_nonneg _)
  unfold aux_decl_136
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
  linarith

theorem aux_le_lem_9458 (hG : auxDef_5624) (d n : ℕ) : ∀ s L, 1 ≤ auxDef_1145 d n s L
  | 0, L => Nat.one_le_two_pow.trans (hG d _)
  | s + 1, L => by
    rw [auxDef_1145]
    have h₁ : 1 ≤ 2 ^ 2 ^ auxDef_11820 d n L := Nat.one_le_two_pow
    have h₂ : 1 ≤ (auxDef_12947 d L + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc 1 = 1 * 1 * 1 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (aux_le_lem_9458 hG d n s (L + auxDef_10055 d))

theorem aux_lem_31061 (hS : numberFieldDef_42) (hG : auxDef_5624) (hO : AuxNs1782) (aux_sym_5944 : ∀ d, numberFieldSumDef_4 d (aux_sym_217 d 3))
    (hC : numberFieldMvpolyFinrankDef_15) : numberFieldFinrankDef_102 := by
  intro k F _ _ _ _ _ d n s
  induction s with
  | zero =>
    intro L x₀ 𝓛 c hd _ _ hs aux_sym_2965 hst _ _ aux_sym_5952
    have z := aux_sym_5944 d k d (2 ^ 2 ^ L) 𝓛 c (aux_sym_10132 k d x₀) le_rfl aux_sym_2965 hst hs
    have ch := (hC k F d x₀ hd).1
    have sl := ((hS k).2 (aux_sym_8960 d n 0 L)).1
    have hc0 := aux_sym_5700 c
    have : (aux_sym_217 d 3 (2 ^ 2 ^ L) : ℝ) * aux_decl_136 c ≤
        (auxDef_1145 d n 0 L : ℝ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (aux_sym_8960 d n 0 L) k) := by
      rw [auxDef_1145]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  | succ s ih =>
    intro L x₀ 𝓛 c hd h0 h1 hs aux_sym_2965 hst hL hX aux_sym_5952
    have h_step_31425 := ((hS k).2 (aux_sym_8960 d n (s + 1) L)).1
    have m₁ : numberFieldFinrankLogDef_10 (2 ^ auxDef_11820 d n L) k ≤ numberFieldFinrankLogDef_10 (aux_sym_8960 d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [aux_sym_8960]; exact le_max_left _ _)
    have m₂ : numberFieldFinrankLogDef_10 (aux_sym_8960 d n s (L + auxDef_10055 d)) k ≤ numberFieldFinrankLogDef_10 (aux_sym_8960 d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [aux_sym_8960]; exact le_max_right _ _)
    have hc0 := aux_sym_5700 c
    have A1 : (1 : ℝ) ≤ ((2 ^ 2 ^ auxDef_11820 d n L : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have aux_sym_10729 : (1 : ℝ) ≤ (((auxDef_12947 d L + 1) ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    have aux_sym_5369 : (1 : ℝ) ≤ (auxDef_1145 d n s (L + auxDef_10055 d) : ℝ) := by
      exact_mod_cast aux_le_lem_9458 hG d n s (L + auxDef_10055 d)
    rw [auxDef_1145, Nat.cast_mul, Nat.cast_mul] at aux_sym_5952
    set A : ℝ := ((2 ^ 2 ^ auxDef_11820 d n L : ℕ) : ℝ)
    set B : ℝ := (((auxDef_12947 d L + 1) ^ (d + 1) : ℕ) : ℝ)
    set Fs : ℝ := (auxDef_1145 d n s (L + auxDef_10055 d) : ℝ)
    set X : ℝ := aux_decl_136 c + numberFieldFinrankLogDef_10 (aux_sym_8960 d n (s + 1) L) k
    have aux_sym_2679 : 0 ≤ X := by linarith
    have aux_sym_1728 : 1 ≤ B * Fs := by nlinarith
    have step : A * (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ auxDef_11820 d n L) k) ≤ ht x₀ :=
      calc A * (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ auxDef_11820 d n L) k) ≤ A * X :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ A * X * (B * Fs) := le_mul_of_one_le_right (mul_nonneg (by linarith) aux_sym_2679) aux_sym_1728
        _ = A * B * Fs * X := by ring
        _ ≤ ht x₀ := aux_sym_5952
    obtain ⟨h_step_9654, c', hs', hsz', hst', hh'⟩ := hO k F d n L s x₀ 𝓛 c hd h0 h1 hs aux_sym_2965 hst hL hX step
    refine ih (L + auxDef_10055 d) x₀ h_step_9654 c' hd h0 h1 hs' hsz' hst' (by omega) hX ?_
    have hb : aux_decl_136 c' + numberFieldFinrankLogDef_10 (aux_sym_8960 d n s (L + auxDef_10055 d)) k ≤ B * X := by
      have e : B * X = B * aux_decl_136 c + B * numberFieldFinrankLogDef_10 (aux_sym_8960 d n (s + 1) L) k := by ring
      have : numberFieldFinrankLogDef_10 (aux_sym_8960 d n (s + 1) L) k ≤ B * numberFieldFinrankLogDef_10 (aux_sym_8960 d n (s + 1) L) k :=
        le_mul_of_one_le_left (by linarith) aux_sym_10729
      linarith
    calc Fs * (aux_decl_136 c' + numberFieldFinrankLogDef_10 (aux_sym_8960 d n s (L + auxDef_10055 d)) k) ≤ Fs * (B * X) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
      _ = 1 * (B * Fs * X) := by ring
      _ ≤ A * (B * Fs * X) := mul_le_mul_of_nonneg_right A1 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) aux_sym_2679)
      _ = A * B * Fs * X := by ring
      _ ≤ ht x₀ := aux_sym_5952

theorem aux_lem_32483 (hS : numberFieldDef_42) (aux_sym_10209 : numberFieldFinrankDef_102) : auxDef_12984 := by
  intro r n k F _ _ _ _ _ hd x h0 h1
  by_contra hlt
  rw [not_le] at hlt
  set D := auxDef_1145 r n r (r + n + 2)
  set E := aux_sym_8960 r n r (r + n + 2)
  have aux_sym_8119 : 1 ≤ numberFieldFinrankLogDef_10 E k := ((hS k).2 E).1
  have hY : (0 : ℝ) ≤ ((2 * D : ℕ) : ℝ) * numberFieldFinrankLogDef_10 E k := by positivity
  obtain ⟨h_step_36500, h_step_10406⟩ := aux_lem_25356 F n x _ hY hlt
  obtain ⟨𝓛, c, hs, h_step_36833, hc, h_step_37160⟩ := aux_lem_32647 k r
  have hsize : 𝓛.AuxNs32 (2 ^ 2 ^ (r + n + 2)) := aux_lem_2363 _ 0 𝓛 0 _ (Nat.zero_le _) h_step_36833
  refine aux_sym_10209 k F r n r (r + n + 2) x 𝓛 c hd h0 h1 hs hsize (h_step_37160 _) le_rfl h_step_36500 ?_
  rw [hc]
  push_cast at h_step_10406 ⊢
  have aux_sym_1531 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  nlinarith

theorem aux_le_lem_8808 {d n L L' : ℕ} (h : L ≤ L') : auxDef_11820 d n L ≤ auxDef_11820 d n L' := by
  unfold auxDef_11820 auxDef_4299
  gcongr

theorem aux_le_lem_7862 (hF : auxDef_7672) {r n : ℕ} (hr : 0 < r) :
    2 * auxDef_1145 r n r (r + n + 2) ≤ 2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) ∧
      aux_sym_8960 r n r (r + n + 2) ≤ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
  have hA := aux_lem_33353 r n hr
  set A := auxDef_11820 r n (r + n + 2 + (r + 1) * auxDef_10055 r)
  constructor
  · calc 2 * auxDef_1145 r n r (r + n + 2) ≤ 2 * 2 ^ 2 ^ (A + r + 2) := by gcongr; exact hF r n r (r + n + 2)
      _ = 2 ^ (2 ^ (A + r + 2) + 1) := by ring
      _ ≤ 2 ^ 2 ^ (A + r + 3) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hA)
  · calc aux_sym_8960 r n r (r + n + 2) ≤ 2 ^ auxDef_11820 r n (r + n + 2 + r * auxDef_10055 r) := aux_decl_993 _ _ _ _
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (aux_le_lem_8808 (by nlinarith))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

end AuxNs4548

open AuxNs4548 in
theorem aux_lem_4351 : AuxNs4548 := by
  intro hS hF hN aux_sym_5944 hC hD r n k F _ _ _ _ _ hd x h0 h1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact absurd hd (Module.finrank_pos).ne'
  have h_step_36181 := aux_lem_13939 hF
  have sizes := aux_lem_20151 hF
  have aux_sym_10209 := aux_lem_31061 hS h_step_36181 (aux_lem_18515 hS hN hD h_step_36181 sizes aux_lem_2363) aux_sym_5944 hC
  obtain ⟨hC', hB'⟩ := aux_le_lem_7862 (aux_lem_2266 (aux_lem_17987 hF) sizes) (n := n) hr
  have h := aux_lem_32483 hS aux_sym_10209 r n k F hd x h0 h1
  have l1 := ((hS k).2 (aux_sym_8960 r n r (r + n + 2))).1
  have aux_sym_1247 := ((hS k).2 (aux_sym_8960 r n r (r + n + 2))).2.2 _ hB'
  have c2 : ((2 * auxDef_1145 r n r (r + n + 2) : ℕ) : ℝ) ≤
      ((2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hC'
  have c0 : (0 : ℝ) ≤ ((2 * auxDef_1145 r n r (r + n + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : numberFieldFinrankLogDef_10 (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) k =
      Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
    simp only [numberFieldFinrankLogDef_10, numberFieldFinrankLogDef_102]; ring
  refine h.trans ?_
  rw [← e]
  gcongr

end aux_sym_5167.AuxNs1036
