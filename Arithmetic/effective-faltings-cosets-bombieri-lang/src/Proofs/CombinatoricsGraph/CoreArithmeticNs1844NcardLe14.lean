module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844NcardAbsExists

@[expose] public section

noncomputable section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

namespace CombinatoricsGraphNs312

theorem ncard_le_lem_14 (hP : IsNcardAbsExistsPred6) (x N : ℕ) (S : Set ℕ)
    (hS : ∀ n ∈ S, ∃ a b c d : ℕ, n = a ^ 2 * b ^ 3 ∧ d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1 ∧
      1 ≤ a ∧ a ≤ x ∧ 1 ≤ b ∧ b ≤ N ∧ 1 ≤ d ∧ d ≤ N) :
    S.ncard ≤ N * N * (Nat.log 2 x + 1) := by
  classical
  let A : ℕ × ℕ → Finset ℕ := fun p =>
    (Finset.Icc 1 x).filter (fun a => ∃ c : ℕ, p.2 ^ 3 * c ^ 2 = p.1 ^ 3 * a ^ 2 + 1)
  let T : Finset ℕ := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).biUnion
    (fun p => (A p).image (fun a => a ^ 2 * p.1 ^ 3))
  have hST : S ⊆ (T : Set ℕ) := by
    intro n hn
    obtain ⟨a, b, c, d, rfl, hc, polynomial_rings_lt_lem_106, hax, hb1, h_le_hyp_5800, core_arithmetic_eq_lem_3242, h_le_hyp_7720⟩ := hS n hn
    simp only [T, A, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_image, Finset.mem_filter, exists_prop]
    exact ⟨(b, d), ⟨⟨hb1, h_le_hyp_5800⟩, core_arithmetic_eq_lem_3242, h_le_hyp_7720⟩, a, ⟨⟨polynomial_rings_lt_lem_106, hax⟩, c, hc⟩, rfl⟩
  have hA : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (A p).card ≤ Nat.log 2 x + 1 := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    have h := hP p.1 p.2 x (by omega) (by omega)
    have h_closed_hyp_32 : ((A p : Finset ℕ) : Set ℕ) =
        {a : ℕ | 1 ≤ a ∧ a ≤ x ∧ ∃ c : ℕ, p.2 ^ 3 * c ^ 2 = p.1 ^ 3 * a ^ 2 + 1} := by
      ext a
      simp [A, and_assoc]
    rw [← h_closed_hyp_32, Set.ncard_coe_finset] at h
    exact h
  calc S.ncard ≤ (T : Set ℕ).ncard := Set.ncard_le_ncard hST (Finset.finite_toSet T)
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, ((A p).image (fun a => a ^ 2 * p.1 ^ 3)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (Nat.log 2 x + 1) :=
      Finset.sum_le_sum fun p hp => Finset.card_image_le.trans (hA p hp)
    _ = N * N * (Nat.log 2 x + 1) := by simp

theorem log_le_lem_650 (δ : ℝ) (hδ : 0 < δ) (x : ℕ) (hx : 1 ≤ x) :
    ((Nat.log 2 x : ℕ) : ℝ) + 1 ≤ (1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ := by
  have hx0 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have deriv_coeff_nat_deg_le_lem_6 : ((2 ^ Nat.log 2 x : ℕ) : ℝ) ≤ x := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have diff_on_diff_exists_lem_8 : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) deriv_coeff_nat_deg_le_lem_6
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this
  have hle : Real.log x ≤ (x : ℝ) ^ δ / δ := Real.log_le_rpow_div (by positivity) hδ
  have h1 : (1 : ℝ) ≤ (x : ℝ) ^ δ := Real.one_le_rpow hx0 hδ.le
  have hL : (Nat.log 2 x : ℝ) ≤ 1 / (δ * Real.log 2) * (x : ℝ) ^ δ := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    have : (x : ℝ) ^ δ / δ * δ = (x : ℝ) ^ δ := div_mul_cancel₀ _ hδ.ne'
    nlinarith
  nlinarith

theorem combinatorics_graph_le_lem_1662 (δ y B : ℝ) (hδ : 0 ≤ δ) (hy : 1 ≤ y) (h : y ^ ((1 + δ) / 2) ≤ B) :
    y ≤ B ^ 2 := by
  have h1 : y ^ ((1 : ℝ) / 2) ≤ y ^ ((1 + δ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs : Real.sqrt y ≤ B := h1.trans h
  have hs0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  calc y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt (by linarith)).symm
    _ ≤ B * B := mul_le_mul hs hs hs0 (hs0.trans hs)
    _ = B ^ 2 := (sq B).symm

end CombinatoricsGraphNs312

open CombinatoricsGraphNs312 in
theorem combinatorics_graph_eq_lem_2374 : CombinatoricsGraphNs312 := by
  intro h_ideal_hyp_96 hP h_eq_hyp_5358 habc ε hε
  set δ : ℝ := ε / 5 with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := habc δ hδ
  refine ⟨K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1), fun x hx => ?_⟩
  set M : ℝ := (K * ((2 : ℝ) * x) ^ δ) ^ 2 with hM
  have prop_fld_1538 : 0 ≤ M := sq_nonneg _
  set N : ℕ := ⌊M⌋₊
  have hNM : (N : ℝ) ≤ M := Nat.floor_le prop_fld_1538
  have h_card_hyp_132 := ncard_le_lem_14 hP x N
    {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPrimeEqZeroPred22 n ∧ IsPrimeEqZeroPred22 (n + 1)} (by
      rintro n ⟨hn1, hnx, hpn, h_le_hyp_12224⟩
      obtain ⟨a, b, rfl⟩ := h_ideal_hyp_96 _ hpn
      obtain ⟨c, d, hcd⟩ := h_ideal_hyp_96 _ h_le_hyp_12224
      have ha : a ≠ 0 := by rintro rfl; simp at hn1
      have hb : b ≠ 0 := by rintro rfl; simp at hn1
      have hd : d ≠ 0 := by rintro rfl; simp at hcd
      have hab := h_eq_hyp_5358 δ K hδ hK (a ^ 2 * b ^ 3) a b c d (by omega) rfl hcd
      have hn2 : ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ≤ 2 * x := by
        have : a ^ 2 * b ^ 3 + 1 ≤ 2 * x := by omega
        exact_mod_cast this
      have h_step_hyp_43170 : (1 : ℝ) ≤ ((b * d : ℕ) : ℝ) := by
        have : 1 ≤ b * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hb hd)
        exact_mod_cast this
      have hpos : 0 < ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ^ δ := Real.rpow_pos_of_pos (by positivity) δ
      have hK0 : 0 ≤ K := by
        by_contra hK'
        replace hK' := lt_of_not_ge hK'
        have h1 : 0 < ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) := Real.rpow_pos_of_pos (by linarith) _
        nlinarith
      have hB : ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) ≤ K * ((2 : ℝ) * x) ^ δ :=
        hab.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hn2 hδ.le) hK0)
      have h_eq_hyp_5384 : ((b * d : ℕ) : ℝ) ≤ M := combinatorics_graph_le_lem_1662 δ _ _ hδ.le h_step_hyp_43170 hB
      have h_le_hyp_5800 : b ≤ N := by
        apply Nat.le_floor
        have : b ≤ b * d := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hd)
        exact (Nat.cast_le.mpr this).trans h_eq_hyp_5384
      have h_le_hyp_7720 : d ≤ N := by
        apply Nat.le_floor
        have : d ≤ b * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hb)
        exact (Nat.cast_le.mpr this).trans h_eq_hyp_5384
      have hax : a ≤ x := by
        have h1 : a ≤ a ^ 2 := by nlinarith [Nat.pos_of_ne_zero ha]
        have h2 : a ^ 2 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      exact ⟨a, b, c, d, rfl, by rw [mul_comm (d ^ 3), ← hcd]; ring, Nat.pos_of_ne_zero ha, hax,
        Nat.pos_of_ne_zero hb, h_le_hyp_5800, Nat.pos_of_ne_zero hd, h_le_hyp_7720⟩)
  have h_ncard_abs_le_hyp : (({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPrimeEqZeroPred22 n ∧ IsPrimeEqZeroPred22 (n + 1)}.ncard : ℕ) : ℝ) ≤
      (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := by exact_mod_cast h_card_hyp_132
  have diff_on_diff_exists_lem_8 := log_le_lem_650 δ hδ x hx
  have h_eq_hyp_2324 : ((x : ℝ) ^ δ) ^ 5 = (x : ℝ) ^ ε := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    rw [h_step_hyp_59250]
    push_cast
    ring
  have h_step_hyp_49394 : M = K ^ 2 * (2 ^ δ) ^ 2 * ((x : ℝ) ^ δ) ^ 2 := by
    rw [hM, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_le_hyp_4022 : (0 : ℝ) ≤ (Nat.log 2 x : ℕ) + 1 := by positivity
  calc _ ≤ (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := h_ncard_abs_le_hyp
    _ ≤ M * M * ((1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ) := by
      apply mul_le_mul (mul_le_mul hNM hNM val_fld_4070 prop_fld_1538) diff_on_diff_exists_lem_8 h_le_hyp_4022 (mul_nonneg prop_fld_1538 prop_fld_1538)
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
      rw [h_step_hyp_49394]; ring
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ ε := by rw [h_eq_hyp_2324]

end Arithmetic2.CoreArithmeticNs1844
