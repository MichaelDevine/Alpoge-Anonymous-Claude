module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private theorem aux_le_lem_4900 (A B : ℤ) : 1 ≤ aux_sym_9248 A B := by
  refine Nat.succ_le_of_lt (Finset.prod_pos fun p hp => ?_)
  have := Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  split_ifs <;> positivity

private theorem aux_le_lem_3369 (A B : ℤ) :
    (aux_sym_2112 A B).natAbs ≤ 31 * aux_sym_3874 A B := by
  have h := Int.natAbs_add_le (4 * A ^ 3) (27 * B ^ 2)
  norm_num [Int.natAbs_mul, Int.natAbs_pow] at h
  have h₁ := le_max_left (A.natAbs ^ 3) (B.natAbs ^ 2)
  have h₂ := le_max_right (A.natAbs ^ 3) (B.natAbs ^ 2)
  rw [aux_sym_2112, aux_sym_3874]
  linarith

private theorem aux_le_lem_6289 {T : ℝ} {k : ℕ} (hk : k ≠ 0) (hT : 0 < T)
    (h_step_35489 : T ≤ 2 ^ k) : 1 / 2 ≤ T ^ (-(1 : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  calc (1 : ℝ) / 2 = ((2 : ℝ) ^ k) ^ (-(1 : ℝ) / k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hk',
          Real.rpow_neg_one, one_div]
    _ ≤ T ^ (-(1 : ℝ) / k) :=
        Real.rpow_le_rpow_of_nonpos hT h_step_35489 (div_nonpos_of_nonpos_of_nonneg (by norm_num)
          (Nat.cast_nonneg k))

private theorem aux_lem_9392 (hfac : primeDef_159) {X s : ℝ} (hX : 0 ≤ X)
    (hs : 0 < s) {A B : ℤ} (h_step_23599 : aux_sym_1463 A B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : aux_sym_2112 A B ≠ 0) (hN : (aux_sym_9248 A B : ℝ) ≤ X)
    (h_step_38299 : X / s < aux_sym_9248 A B) (aux_sym_5952 : s ^ 2 < auxDef_5920 A B) :
    auxDef_10215 X (X * s / 31) A B := by
  refine ⟨h_step_23599, hA, hB, hD, hN, ?_⟩
  have aux_sym_8200 : (aux_sym_9248 A B : ℝ) * auxDef_5920 A B = (aux_sym_2112 A B).natAbs := by
    exact_mod_cast (hfac A B hD).1
  have h_step_13691 : ((aux_sym_2112 A B).natAbs : ℝ) ≤ 31 * aux_sym_3874 A B := by
    exact_mod_cast aux_le_lem_3369 A B
  have hXs : X * s = X / s * s ^ 2 := by field_simp
  have hlt : X * s < (aux_sym_9248 A B : ℝ) * auxDef_5920 A B :=
    hXs ▸ mul_lt_mul'' h_step_38299 aux_sym_5952 (by positivity) (by positivity)
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem aux_lem_23288 : auxDef_13273 := by
  intro hfac h_step_48362 C₁ C₂ aux_sym_2965 h_step_25907 n X T hX hT S hS
  have h_step_54353 : 0 < X := by linarith
  have he : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hax : 0 ≤ (auxDef_1678 n : ℝ) * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) := by positivity
  have hC₁ : 0 ≤ (C₁ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) := by
    positivity
  have hC₂ : 0 ≤ (C₂ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by positivity
  by_cases aux_sym_2708 : T ≤ 4096
  · have hc : 1 / 2 ≤ T ^ (-(1 : ℝ) / 12) := by
      exact_mod_cast aux_le_lem_6289 (k := 12) (by norm_num) hT (by norm_num [aux_sym_2708])
    have h := h_step_25907 n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    nlinarith [mul_le_mul_of_nonneg_left hc hC₂]
  push Not at aux_sym_2708
  have hs : (64 : ℝ) < √T := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
  have hs0 : 0 < √T := by linarith
  have h_step_53037 : √T ^ (-(1 : ℝ) / 6) = T ^ (-(1 : ℝ) / 12) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
    norm_num
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0)
  have h_step_19651 := Finset.card_filter_add_card_filter_not
    (s := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0))
    (fun q : ℤ × ℤ => (aux_sym_9248 q.1 q.2 : ℝ) ≤ X / √T)
  set S₀ := S.filter fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0
  set R := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0)
  set S₁ := R.filter fun q : ℤ × ℤ => (aux_sym_9248 q.1 q.2 : ℝ) ≤ X / √T
  set S₂ := R.filter fun q : ℤ × ℤ => ¬ (aux_sym_9248 q.1 q.2 : ℝ) ≤ X / √T
  have hcard : (S.card : ℝ) = S₀.card + S₁.card + S₂.card := by
    exact_mod_cast (by omega : S.card = S₀.card + S₁.card + S₂.card)
  have h₀ := h_step_48362 n X hX S₀ fun q hq => by
    obtain ⟨h_step_32101, hq⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q h_step_32101).1, hq, (hS q h_step_32101).2.1, (hS q h_step_32101).2.2.1⟩
  have h₁ : (S₁.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    by_cases hXs : 1 ≤ X / √T
    · calc (S₁.card : ℝ) ≤ C₂ n * (X / √T) ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) :=
            h_step_25907 n (X / √T) hXs S₁ fun q hq => by
              obtain ⟨h_step_14299, hq⟩ := Finset.mem_filter.mp hq
              have hq' := hS q (Finset.mem_filter.mp h_step_14299).1
              exact ⟨hq'.1, hq'.2.1, hq⟩
        _ = C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
              √T ^ (-((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))) := by
            rw [Real.rpow_neg hs0.le, Real.div_rpow h_step_54353.le hs0.le, div_eq_mul_inv, mul_assoc]
        _ ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * √T ^ (-(1 : ℝ) / 6) := by
            gcongr
            exacts [by linarith, by linarith]
        _ = _ := by rw [h_step_53037]
    · push Not at hXs
      have hempty : S₁ = ∅ := Finset.filter_eq_empty_iff.mpr fun q _ hq => by
        have : (1 : ℝ) ≤ aux_sym_9248 q.1 q.2 := by
          exact_mod_cast aux_le_lem_4900 q.1 q.2
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have h₂ : (S₂.card : ℝ) ≤ 2 * C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    have aux_sym_5944 : 1 ≤ X * √T / 31 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have h31 : 1 / 2 ≤ (31 : ℝ) ^ (-(1 : ℝ) / 6) := by
      exact_mod_cast aux_le_lem_6289 (k := 6) (by norm_num) (by norm_num) (by norm_num)
    have hXe : X ^ (1 + 1 / ((n : ℝ) + 1)) * X ^ (-(1 : ℝ) / 6) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add h_step_54353]
      ring_nf
    calc (S₂.card : ℝ) ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X * √T / 31) ^ (-(1 : ℝ) / 6) :=
          aux_sym_2965 n X _ hX aux_sym_5944 S₂ fun q hq => by
            obtain ⟨h_step_14299, h_step_38299⟩ := Finset.mem_filter.mp hq
            obtain ⟨h_step_32101, hax⟩ := Finset.mem_filter.mp h_step_14299
            obtain ⟨h_step_23599, hD, hN, aux_sym_5952⟩ := hS q h_step_32101
            push Not at hax h_step_38299
            exact aux_lem_9392 hfac h_step_54353.le hs0 h_step_23599 hax.1 hax.2 hD hN h_step_38299
              (by rwa [Real.sq_sqrt hT.le])
      _ = C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) /
            31 ^ (-(1 : ℝ) / 6) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow h_step_54353.le hs0.le, h_step_53037,
            ← hXe]
          ring
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h31 hC₁]
  rw [hcard]
  nlinarith

end AuxNs3019.AuxNs531
