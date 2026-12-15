import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open NumberField Height Module

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open Genus

private lemma abelian_heights_prop_lem_554 {g r r' : ℕ} {ε B : ℝ} (h : PointHeightAt g r ε B) (hr : r' ≤ r) :
    PointHeightAt g r' ε B := fun F _ _ hF => h F (hF.trans hr)

private lemma abelian_heights_prop_lem_154 {δ r r' : ℕ} {ε ε' B B' : ℝ} (h : MvpolyPolyLogHeightStruct18 δ r ε B)
    (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : MvpolyPolyLogHeightStruct18 δ r' ε' B' := by
  intro F _ _ hF G x hG hs hx
  have h1 := h F (hF.trans hr) G x hG hs hx
  have h2 : 0 ≤ logHeight (fun m : G.support => G.coeff m) := logHeight_nonneg _
  have h3 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h4 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    exact_mod_cast h4
  nlinarith [mul_le_mul_of_nonneg_right hε h2, mul_le_mul_of_nonneg_right hε h3]

private lemma abelian_heights_le_lem_980 {x m n : ℕ} (h : x ≤ ack m n) : x ^ 2 < ack (m + 3) n :=
  lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h) two_ne_zero)
    (ack_add_one_sq_lt_ack_add_three m n)

private lemma abelian_heights_lt_lem_52 {s δ t : ℕ} (h3 : 3 ≤ δ) (hδ : δ ≤ s)
    (ht : t + 1 = 3 * (δ - 1) ^ 2 * (s + 1)) :
    t + 5 + s * (2 * (3 * δ) ^ 7 + 2 * small (genus δ)) < ack 18 (s + 4) := by
  have hu : ack 2 (s + 4) = 2 * s + 11 := by rw [ack_two]; ring
  set u := ack 2 (s + 4) with h_step_hyp_42056
  set W := ack 16 (s + 4) with h_eq_hyp_5796
  have h5 : u ^ 2 < ack 5 (s + 4) := abelian_heights_le_lem_980 le_rfl
  have h_dvd_hyp_98 : (u ^ 2) ^ 2 < ack 8 (s + 4) := abelian_heights_le_lem_980 h5.le
  have h_step_hyp_13094 : ((u ^ 2) ^ 2) ^ 2 < ack 11 (s + 4) := abelian_heights_le_lem_980 h_dvd_hyp_98.le
  have h_step_hyp_26670 : ack 8 (s + 4) ≤ W := ack_le_ack (by norm_num) le_rfl
  have hd : δ - 1 ≤ s := by omega
  have hg : genus δ ≤ s ^ 2 := by
    have h1 : genus δ ≤ (δ - 1) ^ 2 := by
      unfold genus
      rw [Nat.choose_two_right, pow_two]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact h1.trans (Nat.pow_le_pow_left hd 2)
  have hA : t + 5 < W := by
    have h1 : 3 * (δ - 1) ^ 2 * (s + 1) + 5 ≤ (u ^ 2) ^ 2 :=
      calc 3 * (δ - 1) ^ 2 * (s + 1) + 5 ≤ 3 * s ^ 2 * (s + 1) + 5 := by gcongr
        _ ≤ (u ^ 2) ^ 2 := by rw [hu]; nlinarith
    omega
  have hB : 2 * (3 * δ) ^ 7 < W := by
    have h1 : (3 * δ) ^ 7 ≤ (((u ^ 2) ^ 2) ^ 2) ^ 2 := by
      have h0 : 3 * δ ≤ u ^ 2 := by rw [hu]; nlinarith
      calc (3 * δ) ^ 7 ≤ (u ^ 2) ^ 7 := Nat.pow_le_pow_left h0 7
        _ ≤ (u ^ 2) ^ 8 := Nat.pow_le_pow_right (by rw [hu]; positivity) (by norm_num)
        _ = (((u ^ 2) ^ 2) ^ 2) ^ 2 := by ring
    have h_step_hyp_27294 : (((u ^ 2) ^ 2) ^ 2) ^ 2 < ack 14 (s + 4) := abelian_heights_le_lem_980 h_step_hyp_13094.le
    have h2 : 2 * (3 * δ) ^ 7 ≤ ack 2 (ack 14 (s + 4)) := by rw [ack_two]; omega
    have h4 : ack 2 (ack 14 (s + 4)) < ack 16 (s + 4) := ack_ack_lt_ack_max_add_two 2 14 (s + 4)
    omega
  have hC : small (genus δ) < W := by
    set P := (4 * genus δ + 2) ^ 4 with hP
    have hP1 : P ≤ ((u ^ 2) ^ 2) ^ 2 := by
      have h0 : 4 * genus δ + 2 ≤ u ^ 2 := by rw [hu]; nlinarith
      calc P = ((4 * genus δ + 2) ^ 2) ^ 2 := by rw [hP]; ring
        _ ≤ ((u ^ 2) ^ 2) ^ 2 := by gcongr
    have hP2 : P ^ 2 < ack 14 (s + 4) := abelian_heights_le_lem_980 (hP1.trans h_step_hyp_13094.le)
    have hf : small (genus δ) ≤ 2 ^ (P ^ 2) := by
      show P.factorial ≤ _
      calc P.factorial ≤ P ^ P := Nat.factorial_le_pow P
        _ ≤ (2 ^ P) ^ P := Nat.pow_le_pow_left Nat.lt_two_pow_self.le P
        _ = 2 ^ (P ^ 2) := by rw [← pow_mul, pow_two]
    have h_eq_hyp_9622 : 2 ^ (P ^ 2) ≤ ack 3 (ack 14 (s + 4)) := by
      rw [ack_three]
      have h0 : 2 ^ (P ^ 2) ≤ 2 ^ ack 14 (s + 4) := Nat.pow_le_pow_right (by norm_num) hP2.le
      have h1 : 2 ^ (ack 14 (s + 4) + 3) = 8 * 2 ^ ack 14 (s + 4) := by rw [pow_add]; ring
      have h2 : 1 ≤ 2 ^ ack 14 (s + 4) := Nat.one_le_two_pow
      omega
    have h4 : ack 3 (ack 14 (s + 4)) < ack 16 (s + 4) := ack_ack_lt_ack_max_add_two 3 14 (s + 4)
    omega
  have hs : s < W := by have := lt_ack_right 16 (s + 4); omega
  have hsum : t + 5 + s * (2 * (3 * δ) ^ 7 + 2 * small (genus δ)) ≤ ack 2 W ^ 2 := by
    have h1 : s * (2 * (3 * δ) ^ 7 + 2 * small (genus δ)) ≤ W * (3 * W) :=
      Nat.mul_le_mul hs.le (by omega)
    rw [ack_two]
    generalize s * (2 * (3 * δ) ^ 7 + 2 * small (genus δ)) = b at h1 ⊢
    nlinarith
  have h_lt_hyp_1242 : ack 2 W ^ 2 < ack 5 W := abelian_heights_le_lem_980 le_rfl
  have h_step_hyp_41014 : ack 5 W < ack 18 (s + 4) := ack_ack_lt_ack_max_add_two 5 16 (s + 4)
  omega

private lemma abelian_heights_le_lem_690 {s δ t : ℕ} (h3 : 3 ≤ δ) (hδ : δ ≤ s)
    (ht : t + 1 = 3 * (δ - 1) ^ 2 * (s + 1)) :
    ack 19 (t + 5) + s * (2 * (3 * δ) ^ 7 + 2 * small (genus δ)) ≤ ack 20 (s + 5) := by
  have hX := abelian_heights_lt_lem_52 h3 hδ ht
  generalize t + 5 = a at hX ⊢
  generalize s * (2 * (3 * δ) ^ 7 + 2 * small (genus δ)) = b at hX ⊢
  have h1 : ack 19 a ≤ ack 19 (a + b) := ack_mono_right 19 (by omega)
  have h2 : a + b < ack 19 (a + b) := lt_ack_right 19 (a + b)
  have e1 : ack 19 (a + b + 1) = ack 18 (ack 19 (a + b)) := ack_succ_succ 18 (a + b)
  have h_eq_hyp_9622 : ack 2 (ack 19 (a + b)) ≤ ack 18 (ack 19 (a + b)) := ack_le_ack (by norm_num) le_rfl
  have h4 : ack 18 (s + 4) ≤ ack 20 (s + 4) := ack_le_ack (by norm_num) le_rfl
  have h5 : ack 19 (a + b + 1) ≤ ack 19 (ack 20 (s + 4)) := ack_mono_right 19 (by omega)
  have e2 : ack 20 (s + 5) = ack 19 (ack 20 (s + 4)) := ack_succ_succ 19 (s + 4)
  rw [ack_two] at h_eq_hyp_9622
  omega

theorem abelian_heights_eq_lem_1902 : IsPolynomialRingsLePred92 := by
  intro h_eq_hyp_4406 h_step_hyp_35220
  have explicit : IsWittSubspaceLePred128 := by
    intro s δ h3 hδ
    have hsq : 4 ≤ (δ - 1) ^ 2 := by
      have : 2 ≤ δ - 1 := by omega
      nlinarith
    obtain ⟨t, ht⟩ : ∃ t, t + 1 = 3 * (δ - 1) ^ 2 * (s + 1) :=
      ⟨3 * (δ - 1) ^ 2 * (s + 1) - 1, Nat.sub_add_cancel (by nlinarith)⟩
    have hpos : 0 < genus δ := Nat.choose_pos (by omega)
    have hgt : genus δ ≤ t := by
      have h1 : genus δ ≤ (δ - 1) ^ 2 := by
        unfold genus
        rw [Nat.choose_two_right, pow_two]
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      nlinarith
    have primeSpectrumIdealPrimeDef : s ≤ t := by nlinarith
    have h_step_hyp_29500 := abelian_heights_prop_lem_554 (h_step_hyp_35220 t (genus δ) hpos hgt) primeSpectrumIdealPrimeDef
    have hε0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    have prop_fld_734 : 1 / ((t : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    have hP := h_eq_hyp_4406 δ s _ _ h3 hε0 prop_fld_734 h_step_hyp_29500
    refine abelian_heights_prop_lem_154 hP le_rfl (le_of_eq ?_) ?_
    · have h1 : ((δ - 1 : ℕ) : ℝ) = (δ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ δ)]; simp
      have h2 : (t : ℝ) + 1 = 3 * ((δ : ℝ) - 1) ^ 2 * ((s : ℝ) + 1) := by
        rw [← h1]; exact_mod_cast ht
      have h4 : (δ : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ δ := by exact_mod_cast h3
        linarith
      rw [h2]
      field_simp
    · rw [max_eq_left (Nat.cast_nonneg _)]
      exact_mod_cast abelian_heights_le_lem_690 h3 hδ ht
  refine ⟨explicit, ?_⟩
  intro δ r h3 ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨ack 20 (max (max r δ) k + 5),
    abelian_heights_prop_lem_154 (explicit (max (max r δ) k) δ h3 (by omega)) (by omega) ?_ le_rfl⟩
  have hk' : (k : ℝ) ≤ (max (max r δ) k : ℕ) := by exact_mod_cast le_max_right _ _
  have schemes_curves_mem_lem_272 : 1 < k * ε := by rwa [div_lt_iff₀ hε] at hk
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Arithmetic2.MilnorWood.PolynomialRingsNs482
