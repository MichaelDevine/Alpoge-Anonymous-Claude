module

public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableCoeffNat

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset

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

private theorem combinatorics_graph_le_lem_1840 {s L J j l d b : ℕ}
    (matrix_eq_zero_lem_168 : J = 12 * (j + 1) * (b + 1)) (hL : 12 * (b + 1) * (j * l + d * J) ≤ L)
    (hs : J * s ≤ j * (L + J * l) + J * (d * J)) : 6 * (b + 1) * s ≤ L := by
  have h_lt_hyp_1466 : 0 < J := by rw [matrix_eq_zero_lem_168]; positivity
  have h2 : J * (12 * (b + 1) * s) ≤ J * (2 * L) := by
    calc J * (12 * (b + 1) * s) = 12 * (b + 1) * (J * s) := by ring
      _ ≤ 12 * (b + 1) * (j * (L + J * l) + J * (d * J)) := Nat.mul_le_mul_left _ hs
      _ = 12 * (b + 1) * j * L + J * (12 * (b + 1) * (j * l + d * J)) := by ring
      _ ≤ 12 * (b + 1) * j * L + J * L := Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _
      _ ≤ J * (2 * L) := by
          have : 12 * (b + 1) * j * L ≤ J * L := by
            rw [matrix_eq_zero_lem_168]
            exact Nat.mul_le_mul_right _ (by nlinarith)
          linarith
  have h3 := Nat.le_of_mul_le_mul_left h2 h_lt_hyp_1466
  linarith

private theorem abs_le_lem_2296 {m : ℤ} {N L idealDef_86 : ℕ} (h_eq_hyp_502 : idealDef_86 ≤ N) (h_step_hyp_54414 : L ≤ N)
    (hN : 1 ≤ N) (hm1 : (N : ℤ) - (idealDef_86 : ℤ) < m) (matrix_linear_eq_zero_lem_508 : m ≤ (N : ℤ) + L) :
    (|(m : ℝ)| + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
  have h_le_hyp_3094 : (idealDef_86 : ℤ) ≤ N := by exact_mod_cast h_eq_hyp_502
  have h_step_hyp_12734 : (L : ℤ) ≤ N := by exact_mod_cast h_step_hyp_54414
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
  have hm : (m : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : m ≤ 2 * (N : ℤ))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [abs_of_nonneg hm0]
  nlinarith

private theorem combinatorics_graph_not_lem_10 {L N z C a : ℕ} (hz : 0 < z) (hL : 1 ≤ L)
    (h_ne_zero_hyp_354 : N ≤ L ^ (a + 1)) (h_ne_zero_hyp_828 : 9 * C * z ^ (4 * a + 5) < N)
    (h : ((L : ℝ) / z) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2)) : False := by
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have h1 : (L : ℝ) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2) * (z : ℝ) ^ (4 * a + 5) := by
    have := mul_le_mul_of_nonneg_right h (pow_nonneg hzr.le (4 * a + 5))
    rwa [← mul_pow, div_mul_cancel₀ _ hzr.ne'] at this
  have h2 : L ^ (4 * a + 5) ≤ C * (9 * N ^ 2) * z ^ (4 * a + 5) := by exact_mod_cast h1
  have h3 : N ^ 4 ≤ L ^ (4 * a + 5) :=
    calc N ^ 4 ≤ (L ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left h_ne_zero_hyp_354 4
      _ = L ^ (4 * a + 4) := by rw [← pow_mul]; ring_nf
      _ ≤ L ^ (4 * a + 5) := Nat.pow_le_pow_right hL (by omega)
  have hN1 : 1 ≤ N := by omega
  have h4 : 9 * C * z ^ (4 * a + 5) * N ^ 2 < N * N ^ 2 :=
    Nat.mul_lt_mul_of_pos_right h_ne_zero_hyp_828 (by positivity)
  have h5 : N * N ^ 2 ≤ N ^ 4 := by
    calc N * N ^ 2 = N ^ 3 := by ring
      _ ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
  have core_arithmetic_eq_lem_23628 : C * (9 * N ^ 2) * z ^ (4 * a + 5) = 9 * C * z ^ (4 * a + 5) * N ^ 2 := by ring
  omega

open scoped Classical in
theorem combinatorics_graph_eq_lem_3134 : IsLinearRecurrenceEqPred := by
  intro h_step_hyp_30744 h_step_hyp_10188 h_eq_hyp_8100 h_step_hyp_1820 K hK f hf H hH a b N L hN h_ne_zero_hyp_354 h_step_hyp_54414
  obtain ⟨u, v, D, hD, h_prod_le_hyp_10, huv⟩ := h_step_hyp_30744 f hf H hH
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  have hT : coreArithmeticDef_1402 f.natDegree H a b ^ (a + 1) ≤ N :=
    le_trans (by unfold coreArithmeticDef_652; omega) hN
  have h_le_hyp_5224 : coreArithmeticDef_336 a b * coreArithmeticDef_1138 H ≤ N :=
    le_trans (by unfold coreArithmeticDef_652; omega) hN
  have h_ne_zero_hyp_828 : 9 * coreArithmeticDef_1550 K f.natDegree H (coreArithmeticDef_336 a b) *
      coreArithmeticDef_1334 f.natDegree H b ^ (4 * a + 5) < N :=
    lt_of_lt_of_le (by unfold coreArithmeticDef_652; omega) hN
  have h_mem_hyp_3310 : coreArithmeticDef_1402 f.natDegree H a b ≤ L :=
    (Nat.pow_le_pow_iff_left (by omega)).mp (hT.trans h_ne_zero_hyp_354)
  have h_step_hyp_58444 : coreArithmeticDef_1334 f.natDegree H b ≤ L := le_trans (by unfold coreArithmeticDef_1402; omega) h_mem_hyp_3310
  have val_fld_5648 : 12 * (b + 1) * (coreArithmeticDef_2942 a * coreArithmeticDef_1138 H +
      f.natDegree * coreArithmeticDef_336 a b) ≤ L := le_trans (by unfold coreArithmeticDef_1402; omega) h_mem_hyp_3310
  have h_nat_deg_eq_hyp_38 : 18 * (f.natDegree + 1) * (b + 1) ≤ coreArithmeticDef_1334 f.natDegree H b := by
    unfold coreArithmeticDef_1334; omega
  have h_step_hyp_12788 : D.natAbs ≤ coreArithmeticDef_1334 f.natDegree H b := by
    have h1 : ((D.natAbs : ℕ) : ℤ) ≤ coreArithmeticDef_728 f.natDegree H := by
      rw [Int.natCast_natAbs]; exact h_prod_le_hyp_10
    have h2 : D.natAbs ≤ coreArithmeticDef_728 f.natDegree H := by exact_mod_cast h1
    unfold coreArithmeticDef_1334; omega
  have hj1 : coreArithmeticDef_2942 a + 1 = 4 * a + 5 := by unfold coreArithmeticDef_2942; ring
  set d := f.natDegree with hd
  set z := coreArithmeticDef_1334 d H b with hz
  set l := coreArithmeticDef_1138 H with hl
  set j := coreArithmeticDef_2942 a with hj
  set J := coreArithmeticDef_336 a b with matrix_eq_zero_lem_168
  set C := coreArithmeticDef_1550 K d H J with hC
  have h_ne_zero_hyp_608 : 0 < l := by rw [hl]; unfold coreArithmeticDef_1138; omega
  have h_step_hyp_61048 : J = 12 * (j + 1) * (b + 1) := by rw [matrix_eq_zero_lem_168, hj]; rfl
  have matrix_linear_eq_lem_13028 : 1 ≤ z := le_trans (Nat.succ_le_of_lt (by positivity)) h_nat_deg_eq_hyp_38
  have hN1 : 1 ≤ N := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast matrix_linear_eq_lem_13028
  set P : ℝ := (L : ℝ) / z with hP
  have hP1 : 1 ≤ P := by
    rw [hP, le_div_iff₀ hzpos, one_mul]
    exact_mod_cast h_step_hyp_58444
  set WittSubspaceNs1172 := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ L ∧
      ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m}
    with hS
  have hsplit : #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ f.eval m} ≤ #WittSubspaceNs1172 + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, h_norm_lt_hyp_2, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ L
    · left
      refine mem_filter.mpr ⟨hm, p, hp, h_norm_lt_hyp_2, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [hP, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have h_le_hyp_2738 : (#WittSubspaceNs1172 : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    refine (h_step_hyp_10188 f u v D huv N L z matrix_linear_eq_lem_13028).trans ?_
    rw [div_le_div_iff₀ hzpos (by positivity)]
    have h_step_hyp_41014 : (18 * ((d : ℝ) + 1) * ((b : ℝ) + 1)) ≤ z := by exact_mod_cast h_nat_deg_eq_hyp_38
    have h_le_hyp_4022 : (0 : ℝ) ≤ L := by positivity
    have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := by positivity
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_41014 h_le_hyp_4022, mul_nonneg polynomial_rings_eq_lem_496 h_le_hyp_4022]
  have hE := h_eq_hyp_8100 S N L l J j h_ne_zero_hyp_608 (filter_subset _ _)
  have h_le_hyp_8260 : #{m ∈ Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ)) |
      j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ d * J := by
    refine le_trans (card_le_card fun m hm => ?_) (nat_deg_abs_exists_lem f core_arithmetic_eq_zero_lem_46
      (Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ))) l J)
    obtain ⟨h_ne_zero_hyp_884, h_le_hyp_3750⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨h_ne_zero_hyp_884, ?_⟩
    by_contra witt_subspace_eq_zero_lem_174
    push Not at witt_subspace_eq_zero_lem_174
    obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := mem_Ioc.mp h_ne_zero_hyp_884
    have hk := h_step_hyp_1820 K hK f hf H hH J m P hP1 witt_subspace_eq_zero_lem_174
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have deriv_coeff_nat_deg_le_lem_6 : P ^ (4 * a + 5) ≤ P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} :=
      pow_le_pow_right₀ hP1 (by omega)
    have hsq := abs_le_lem_2296 h_le_hyp_5224 h_step_hyp_54414 hN1 hm1 matrix_linear_eq_zero_lem_508
    have val_fld_5594 : (0 : ℝ) ≤ C := by positivity
    exact combinatorics_graph_not_lem_10 (by omega) (by omega) h_ne_zero_hyp_354 h_ne_zero_hyp_828
      (deriv_coeff_nat_deg_le_lem_6.trans (hk.trans (mul_le_mul_of_nonneg_left hsq val_fld_5594)))
  have h_le_hyp_13786 : (#S : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    have h := combinatorics_graph_le_lem_1840 h_step_hyp_61048 val_fld_5648
      (hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_le_hyp_8260) _))
    rw [le_div_iff₀ (by positivity)]
    have h' : ((6 * (b + 1) * #S : ℕ) : ℝ) ≤ L := by exact_mod_cast h
    push_cast at h'
    linarith
  calc (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #WittSubspaceNs1172 + #S := by exact_mod_cast hsplit
    _ ≤ L / (6 * ((b : ℝ) + 1)) + L / (6 * ((b : ℝ) + 1)) := add_le_add h_le_hyp_2738 h_le_hyp_13786
    _ = L / (3 * ((b : ℝ) + 1)) := by field_simp; ring

end Corollaries.ArtinGaloisNs2296
