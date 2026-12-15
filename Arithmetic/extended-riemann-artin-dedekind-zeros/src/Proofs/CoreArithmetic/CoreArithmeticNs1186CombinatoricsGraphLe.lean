module

public import Proofs.CoreArithmetic.MatrixLinearNs116CoreArithmeticLt

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.CoreArithmeticNs1186

open ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

theorem combinatorics_graph_le_lem_650 (S : CoreArithmeticNs3722) (x y : ℕ → ℤ)
    (hx0 : ∃ v : ℤ, 0 ≤ v ∧ v < S.cardSumZmodDef ∧ x 0 = S.Ω * v) (hy0 : ∃ v : ℤ, 0 ≤ v ∧ v < S.cardSumZmodDef ∧ y 0 = S.Ω * v)
    (hx : ∀ j, 1 ≤ j → j ≤ S.r → 0 ≤ x j ∧ x j < S.N j) (hy : ∀ j, 1 ≤ j → j ≤ S.r → 0 ≤ y j ∧ y j < S.N j)
    (hH : ∀ j < S.r, ((x j / S.P + x (j + 1) : ℤ) : ZMod (S.IsSubmoduleIffPred60 j)) = ((y j / S.P + y (j + 1) : ℤ) : ZMod (S.IsSubmoduleIffPred60 j)))
    (hC : x S.r / S.w = y S.r / S.w) :
    ∀ j ≤ S.r, x j = y j := by
  have hP : (0 : ℤ) < S.P := by have := S.prop_fld_1298; omega
  have hw : (0 : ℤ) < S.w := by exact_mod_cast S.prop_fld_66
  have hr := S.prop_fld_2116
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (S.P : ℤ) ^ (S.r - 1) * S.w := ⟨_, rfl⟩
  have prop_fld_1538 : 0 < M := by rw [hM]; positivity
  have h_step_hyp_61992 : (S.Ω : ℤ) = S.P * M := by
    have e : S.r = S.r - 1 + 1 := by omega
    simp only [CoreArithmeticNs3722.Ω, hM]
    push_cast
    rw [e, pow_succ, Nat.add_sub_cancel]
    ring
  have h_dvd_hyp_256 : ∀ j, M ∣ (S.IsSubmoduleIffPred60 j : ℤ) := fun j =>
    ⟨(S.P : ℤ) ^ (S.a + (S.r - j) * (S.υ + 1)), by simp only [CoreArithmeticNs3722.IsSubmoduleIffPred60, hM]; push_cast; ring⟩
  have h_eq_hyp_4982 : (S.IsSubmoduleIffPred60 0 : ℤ) = M * S.cardSumZmodDef := by
    simp only [CoreArithmeticNs3722.IsSubmoduleIffPred60, CoreArithmeticNs3722.cardSumZmodDef, hM, Nat.sub_zero]
    push_cast
    ring
  have hN : ∀ j, (S.N j : ℤ) = S.P * S.IsSubmoduleIffPred60 j := fun j => by
    have e : S.r = S.r - 1 + 1 := by omega
    simp only [CoreArithmeticNs3722.N, CoreArithmeticNs3722.IsSubmoduleIffPred60, CoreArithmeticNs3722.Ω]
    push_cast
    rw [e, pow_succ, Nat.add_sub_cancel]
    ring
  have h_lt_hyp_1960 : ∀ j < S.r, (S.IsSubmoduleIffPred60 j : ℤ) ∣ (y j / S.P + y (j + 1)) - (x j / S.P + x (j + 1)) := fun j hj =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hH j hj)
  obtain ⟨valDef_38, h_step_hyp_3328, h_val_hyp_298, hvx⟩ := hx0
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_408, h_val_ne_zero_hyp_8, h_val_lt_hyp_12, hvy⟩ := hy0
  have polynomial_rings_eq_lem_1442 : x 0 / S.P = M * valDef_38 ∧ y 0 / S.P = M * polynomial_rings_eq_of_mvpoly_poly_lem_408 :=
    ⟨by rw [hvx, h_step_hyp_61992, mul_assoc]; exact Int.mul_ediv_cancel_left _ hP.ne',
      by rw [hvy, h_step_hyp_61992, mul_assoc]; exact Int.mul_ediv_cancel_left _ hP.ne'⟩
  have h_eq_hyp_310 : ∀ a b : ℤ, |a % S.P - b % S.P| < S.P := fun a b => by
    have h1 := Int.emod_nonneg a hP.ne'
    have h2 := Int.emod_lt_of_pos a hP
    have h3 := Int.emod_nonneg b hP.ne'
    have h4 := Int.emod_lt_of_pos b hP
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have mvpoly_poly_ideal_exists_lem_42 : ∀ k, 1 ≤ k → k ≤ S.r → ((S.P : ℤ) ^ (S.r - k) * S.w ∣ x k - y k) ∧
      ∀ i, 1 ≤ i → i < k → x i % S.P = y i % S.P := by
    intro k schemes_curves_mem_lem_272
    induction k, schemes_curves_mem_lem_272 using Nat.le_induction with
    | base =>
      intro _
      refine ⟨?_, fun i hi hi' => absurd hi' (by omega)⟩
      have h := (h_dvd_hyp_256 0).trans (h_lt_hyp_1960 0 (by omega))
      rw [polynomial_rings_eq_lem_1442.1, polynomial_rings_eq_lem_1442.2] at h
      have e : x 1 - y 1 = M * (polynomial_rings_eq_of_mvpoly_poly_lem_408 - valDef_38) - ((M * polynomial_rings_eq_of_mvpoly_poly_lem_408 + y (0 + 1)) - (M * valDef_38 + x (0 + 1))) := by ring
      rw [← hM, e]
      exact dvd_sub (dvd_mul_right _ _) h
    | succ k hk ih =>
      intro h_le_hyp_5810
      obtain ⟨h_step_hyp_6462, ihr⟩ := ih (by omega)
      obtain ⟨t, ht⟩ : ∃ t, S.r = k + 1 + t := ⟨S.r - (k + 1), by omega⟩
      have e1 : S.r - k = t + 1 := by omega
      have e2 : S.r - (k + 1) = t := by omega
      have matrix_linear_eq_lem_9940 : S.r - 1 = k + t := by omega
      rw [e1] at h_step_hyp_6462
      rw [e2]
      have hh := h_lt_hyp_1960 k (by omega)
      have ex := Int.emod_def (x k) S.P
      have mvpolyPolyMvpolyDef_202 := Int.emod_def (y k) S.P
      have key : (x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1)) =
          (x k - y k) + S.P * ((y k / S.P + y (k + 1)) - (x k / S.P + x (k + 1))) := by
        linear_combination ex - mvpolyPolyMvpolyDef_202
      have hQ : (S.P : ℤ) ^ (t + 1) * S.w ∣ (x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1)) := by
        rw [key]
        refine dvd_add h_step_hyp_6462 ?_
        have h_eq_hyp_5400 : (S.P : ℤ) ^ (t + 1) * S.w ∣ S.P * M :=
          ⟨(S.P : ℤ) ^ k, by rw [hM, matrix_linear_eq_lem_9940]; ring⟩
        exact h_eq_hyp_5400.trans (mul_dvd_mul_left _ ((h_dvd_hyp_256 k).trans hh))
      have hPQ : (S.P : ℤ) ∣ (S.P : ℤ) ^ (t + 1) * S.w := ⟨(S.P : ℤ) ^ t * S.w, by ring⟩
      have he : x k % S.P - y k % S.P = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd ?_ (h_eq_hyp_310 _ _)
        have h := hPQ.trans hQ
        have e : x k % S.P - y k % S.P =
            ((x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1))) + S.P * (x (k + 1) - y (k + 1)) := by
          ring
        rw [e]
        exact dvd_add h (dvd_mul_right _ _)
      refine ⟨?_, fun i hi hi' => ?_⟩
      · rw [he, zero_sub] at hQ
        have e : (S.P : ℤ) ^ (t + 1) * S.w = S.P * ((S.P : ℤ) ^ t * S.w) := by ring
        rw [e, dvd_neg] at hQ
        exact (mul_dvd_mul_iff_left hP.ne').1 hQ
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
        · exact ihr i hi h
        · subst h
          linarith
  obtain ⟨hdr, hres⟩ := mvpoly_poly_ideal_exists_lem_42 S.r hr le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hdr
  have htop : x S.r = y S.r := by
    have ex := Int.emod_def (x S.r) S.w
    have mvpolyPolyMvpolyDef_202 := Int.emod_def (y S.r) S.w
    have h1 := Int.emod_nonneg (x S.r) hw.ne'
    have h2 := Int.emod_lt_of_pos (x S.r) hw
    have h3 := Int.emod_nonneg (y S.r) hw.ne'
    have h4 := Int.emod_lt_of_pos (y S.r) hw
    have e : x S.r - y S.r = x S.r % S.w - y S.r % S.w := by
      rw [hC] at ex
      linarith
    have h0 := Int.eq_zero_of_abs_lt_dvd hdr (by rw [e]; exact abs_lt.2 ⟨by linarith, by linarith⟩)
    linarith
  have h_step_hyp_8128 : ∀ k ≤ S.r, x (S.r - k) = y (S.r - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using htop
    | succ k ih =>
      intro hk
      obtain ⟨j, hj⟩ : ∃ j, S.r - (k + 1) = j := ⟨_, rfl⟩
      have hj1 : S.r - k = j + 1 := by omega
      rw [hj]
      have hnext := ih (by omega)
      rw [hj1] at hnext
      have hh := h_lt_hyp_1960 j (by omega)
      rw [hnext, add_sub_add_right_eq_sub] at hh
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        rw [polynomial_rings_eq_lem_1442.1, polynomial_rings_eq_lem_1442.2, h_eq_hyp_4982, ← mul_sub] at hh
        have core_arithmetic_eq_lem_15176 := Int.eq_zero_of_abs_lt_dvd ((mul_dvd_mul_iff_left prop_fld_1538.ne').1 hh)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
        rw [hvx, hvy]
        have : valDef_38 = polynomial_rings_eq_of_mvpoly_poly_lem_408 := by linarith
        rw [this]
      · obtain ⟨hx1, hx2⟩ := hx j hpos (by omega)
        obtain ⟨hy1, hy2⟩ := hy j hpos (by omega)
        have h_abs_hyp_8 : (0 : ℤ) < S.IsSubmoduleIffPred60 j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (S.IsSubmoduleIffPred60 j))
        have artin_galois_eq_lem_2998 : x j / S.P < S.IsSubmoduleIffPred60 j := Int.ediv_lt_of_lt_mul hP (by rw [mul_comm, ← hN]; exact hx2)
        have h_eq_hyp_7280 : y j / S.P < S.IsSubmoduleIffPred60 j := Int.ediv_lt_of_lt_mul hP (by rw [mul_comm, ← hN]; exact hy2)
        have h_eq_hyp_9434 := Int.ediv_nonneg hx1 hP.le
        have h_step_hyp_19760 := Int.ediv_nonneg hy1 hP.le
        have hq := Int.eq_zero_of_abs_lt_dvd hh (abs_lt.2 ⟨by linarith, by linarith⟩)
        have hr' := hres j hpos (by omega)
        have ex := Int.emod_def (x j) S.P
        have mvpolyPolyMvpolyDef_202 := Int.emod_def (y j) S.P
        have hq' : x j / S.P = y j / S.P := by linarith
        rw [hq'] at ex
        linarith
  intro j hj
  have h := h_step_hyp_8128 (S.r - j) (by omega)
  rwa [Nat.sub_sub_self hj] at h

end ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.CoreArithmeticNs1186
