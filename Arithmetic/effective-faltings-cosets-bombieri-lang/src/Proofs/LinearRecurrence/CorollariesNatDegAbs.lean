module

public import Proofs.LinearRecurrence.CorollariesSeparableLePred6

public section

noncomputable section

namespace Corollaries

open Polynomial Finset Real Filter Topology

private theorem nat_deg_abs_exists_lem (f : ℤ[X]) (hf : f ≠ 0) (s : Finset ℤ) (l J : ℕ)
    [DecidablePred fun m : ℤ => ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0] :
    #{m ∈ s | ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0} ≤ f.natDegree * J := by
  classical
  calc _ ≤ #((f.roots.toFinset ×ˢ range J).image
          (fun x : ℤ × ℕ => x.1 - ((x.2 * l : ℕ) : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨-, i, hi, h0⟩ := mem_filter.mp hm
        rw [mem_image]
        refine ⟨(m + ((i * l : ℕ) : ℤ), i), ?_, by simp⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨by simpa using h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ f.natDegree * J :=
        Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' f))

private theorem linear_recurrence_le_of_abs_lem {C P X η t : ℝ} {k j : ℕ} (hP : X ^ (η / 2) ≤ P)
    (hX : 1 ≤ X) (hη : 0 ≤ η) (hj : 3 ≤ η / 2 * j) (hXC : 4 * |C| < X) (matrix_linear_exists_lem_1318 : 0 ≤ t)
    (ht : t ≤ 2 * X) (hk : P ^ k ≤ C * t ^ 2) : k ≤ j := by
  by_contra h
  push Not at h
  have hP1 : 1 ≤ P := (Real.one_le_rpow hX (by positivity)).trans hP
  have h1 : X ^ 3 ≤ P ^ j := by
    calc X ^ 3 = X ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast X 3).symm
      _ ≤ X ^ (η / 2 * j) := Real.rpow_le_rpow_of_exponent_le hX (by exact_mod_cast hj)
      _ = (X ^ (η / 2)) ^ j := by
          rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ P ^ j := pow_le_pow_left₀ (by positivity) hP j
  have h2 : P ^ j ≤ P ^ k := pow_le_pow_right₀ hP1 h.le
  have h3 : C * t ^ 2 ≤ |C| * (2 * X) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ matrix_linear_exists_lem_1318 ht 2) (abs_nonneg C))
  have hX2 : 0 < X ^ 2 := by positivity
  have h4 : |C| * (2 * X) ^ 2 < X ^ 3 := by nlinarith
  linarith

open scoped Classical in
theorem separable_eq_lem_26 : IsLinearRecurrenceEqPred114 := by
  intro h_step_hyp_30744 h_step_hyp_10188 h_eq_hyp_8100 h_step_hyp_1820 f hf η hη δ hδ
  have hf' : (f.map (algebraMap ℤ ℚ)).Separable := by
    have : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
    rwa [this]
  obtain ⟨u, v, D, hD, huv⟩ := h_step_hyp_30744 ℤ ℚ f hf'
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  obtain ⟨l, hl, matrix_eq_zero_lem_168⟩ := h_step_hyp_1820 f hf
  set r := f.natDegree with hr
  set ideal_zmod_eventually_lem : ℕ := ⌈6 / η⌉₊ with hj0
  set J : ℕ := ⌈4 * ideal_zmod_eventually_lem / δ⌉₊ + 1 with h_log_height_sum_hyp_2
  obtain ⟨C, hC⟩ := matrix_eq_zero_lem_168 J
  set z : ℕ := D.natAbs + ⌈12 * r / δ⌉₊ + 1 with h_step_hyp_5108
  have h_step_hyp_19028 : 3 ≤ η / 2 * ideal_zmod_eventually_lem := by
    have h := Nat.le_ceil (6 / η)
    rw [div_le_iff₀ hη] at h
    linarith
  have h_lt_hyp_600 : (0 : ℝ) < J := by positivity
  have h_step_hyp_45196 : 4 * (ideal_zmod_eventually_lem : ℝ) ≤ δ * J := by
    have h := Nat.le_ceil (4 * (ideal_zmod_eventually_lem : ℝ) / δ)
    rw [div_le_iff₀ hδ] at h
    have : (⌈4 * (ideal_zmod_eventually_lem : ℝ) / δ⌉₊ : ℝ) ≤ J := by
      exact_mod_cast (by omega : ⌈4 * (ideal_zmod_eventually_lem : ℝ) / δ⌉₊ ≤ J)
    nlinarith
  have matrix_linear_eq_lem_13028 : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast matrix_linear_eq_lem_13028
  have hzr : 12 * (r : ℝ) ≤ δ * z := by
    have h := Nat.le_ceil (12 * (r : ℝ) / δ)
    rw [div_le_iff₀ hδ] at h
    have : (⌈12 * (r : ℝ) / δ⌉₊ : ℝ) ≤ z := by
      exact_mod_cast (by omega : ⌈12 * (r : ℝ) / δ⌉₊ ≤ z)
    nlinarith
  have ev : ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ (J * l : ℝ) + 1 ≤ X ∧ 4 * |C| < X ∧
      (z : ℝ) ≤ X ^ (η / 2) ∧ 4 * (ideal_zmod_eventually_lem * l + r * J) / δ ≤ X ^ η :=
    (eventually_ge_atTop 1).and ((eventually_ge_atTop _).and ((eventually_gt_atTop _).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop hη).eventually_ge_atTop _))))
  obtain ⟨X₀, h_step_hyp_40824⟩ := eventually_atTop.mp ev
  refine ⟨z, X₀, fun X hX a H ha h_mem_hyp_4096 hH => ?_⟩
  obtain ⟨hX1, h_le_hyp_6646, hXC, h_eq_hyp_8498, h_mvpoly_poly_ne_zero_hyp_8⟩ := h_step_hyp_40824 X hX
  set P : ℝ := H / z with h_step_hyp_50862
  have h_step_hyp_5164 : X ^ η = X ^ (η / 2) * X ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    ring_nf
  have h_eq_hyp_7576 : X ^ (η / 2) ≤ P := by
    rw [h_step_hyp_50862, le_div_iff₀ hzpos]
    have h0 : 0 ≤ X ^ (η / 2) := by positivity
    nlinarith
  set WittSubspaceNs1172 := {m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
      (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hS
  have hsplit : #{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} ≤
      #WittSubspaceNs1172 + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, h_norm_lt_hyp_2, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      refine mem_filter.mpr ⟨hm, p, hp, h_norm_lt_hyp_2, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [h_step_hyp_50862, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have h_le_hyp_2738 : (#WittSubspaceNs1172 : ℝ) ≤ δ * H / 4 := by
    refine (h_step_hyp_10188 f u v D huv a H z matrix_linear_eq_lem_13028).trans ?_
    rw [div_le_iff₀ hzpos]
    have h_ne_zero_hyp_280 : (0 : ℝ) ≤ H := by positivity
    nlinarith
  have hE := h_eq_hyp_8100 S a H l J ideal_zmod_eventually_lem hl (filter_subset _ _)
  have h_le_hyp_8260 : #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
      ideal_zmod_eventually_lem < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    refine le_trans (card_le_card fun m hm => ?_) (nat_deg_abs_exists_lem f core_arithmetic_eq_zero_lem_46
      (Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ))) l J)
    obtain ⟨h_ne_zero_hyp_884, h_le_hyp_3750⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨h_ne_zero_hyp_884, ?_⟩
    by_contra witt_subspace_eq_zero_lem_174
    push Not at witt_subspace_eq_zero_lem_174
    obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := mem_Ioc.mp h_ne_zero_hyp_884
    have h_le_hyp_4530 : (a : ℝ) - J * l < m := by exact_mod_cast hm1
    have h_eq_hyp_7292 : (m : ℝ) ≤ a + H := by exact_mod_cast matrix_linear_eq_zero_lem_508
    have h_eq_hyp_2828 : |(m : ℝ)| + 1 ≤ 2 * X := by
      have h_eq_hyp_502 : (0 : ℝ) ≤ J * l := by positivity
      have : |(m : ℝ)| ≤ X + J * l := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hP1 : 1 ≤ P := (Real.one_le_rpow hX1 (by positivity)).trans h_eq_hyp_7576
    have hk := hC m P hP1 witt_subspace_eq_zero_lem_174
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have := linear_recurrence_le_of_abs_lem h_eq_hyp_7576 hX1 hη.le h_step_hyp_19028 hXC (by positivity) h_eq_hyp_2828 hk
    omega
  have h_le_hyp_13786 : (#S : ℝ) ≤ δ * H / 2 := by
    have h : (J : ℝ) * #S ≤ ideal_zmod_eventually_lem * (H + J * l) + J * (r * J) := by
      have h' : J * #S ≤ ideal_zmod_eventually_lem * (H + J * l) + J * (r * J) :=
        hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_le_hyp_8260) _)
      exact_mod_cast h'
    have h_cont_hyp_184 : 4 * (ideal_zmod_eventually_lem * l + r * J) / δ ≤ H := h_mvpoly_poly_ne_zero_hyp_8.trans hH
    rw [div_le_iff₀ hδ] at h_cont_hyp_184
    have h_ne_zero_hyp_280 : (0 : ℝ) ≤ H := by positivity
    have h_eq_hyp_322 : (J : ℝ) * #S ≤ J * (δ * H / 2) := by nlinarith
    exact le_of_mul_le_mul_left h_eq_hyp_322 h_lt_hyp_600
  calc (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #WittSubspaceNs1172 + #S := by exact_mod_cast hsplit
    _ ≤ δ * H / 4 + δ * H / 2 := add_le_add h_le_hyp_2738 h_le_hyp_13786
    _ ≤ δ * H := by nlinarith [show (0 : ℝ) ≤ H by positivity]

end Corollaries
