import Proofs.LinearRecurrence.OneDefsCoeffProdExists

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
open Polynomial Arithmetic2.One

namespace LinearRecurrenceRingNs

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem nat_deg_eq_lem_164 [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivDef_54 n g).Monic ∧ (derivDef_54 n g).natDegree = n := by
  have hc : ∀ m, (derivDef_54 n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [derivDef_54, coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (derivDef_54 n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (derivDef_54 n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have IsPolyCoeffNatDegLePred6 : (derivDef_54 n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, IsPolyCoeffNatDegLePred6, hn], IsPolyCoeffNatDegLePred6⟩

theorem nat_deg_eq_lem_214 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (coeffAbsDef_4 n k g).Monic ∧ (coeffAbsDef_4 n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [coeffAbsDef_4, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem coeff_mem_lem_144 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ coeffAbsDef m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [coeffAbsDef, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem linear_recurrence_mem_lem_154 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ coeffAbsDef n (derivDef_54 n g)) :
    s ∈ coeffAbsDef (n + 1) g := by
  simp only [coeffAbsDef, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem linear_recurrence_mem_lem_108 {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ coeffAbsDef n (coeffAbsDef_4 n k g)) : s ∈ coeffAbsDef (n + 1) g := by
  simp only [coeffAbsDef, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem coeff_eq_zero_of_nat_deg_lem [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ coeffAbsDef m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeff_mem_lem_144 P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coeff_eq_lem_724 {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * coeffDef_40 s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [coeffDef_40]
    field_simp

theorem coeff_eq_lem_710 (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) =
        PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_at_apply]

theorem deriv_coeff_mem_of_nat_deg_lem (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem card_sum_le_lem_156 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ)
    (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem linear_recurrence_eq_lem_952 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ}
    (h_finrank_le_hyp_74 : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h_finrank_le_hyp_74
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k =>
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by
    rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end LinearRecurrenceRingNs

theorem linear_recurrence_eq_lem_942 : LinearRecurrenceRingNs := by
  intro hCB h_ideal_hyp_70 h_eq_hyp_6846 h_ne_zero_hyp_828 h_le_hyp_1434 L _ _ _ w d n hnd hna artin_galois_eq_lem_6832 hB g hg IsPolyCoeffNatDegLePred6 hS x hx hx0
  have h_finrank_le_hyp_74 := LinearRecurrenceRingNs.nat_deg_eq_lem_164 hg IsPolyCoeffNatDegLePred6
  have h_step_hyp_42426 : IsCoeffEqZeroPred10 w n (derivDef_54 n g) :=
    fun s hs => hS s (LinearRecurrenceRingNs.linear_recurrence_mem_lem_154 hs)
  have hunit : ∀ s ∈ coeffAbsDef (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := IsPolyCoeffNatDegLePred6 ▸ hg.coeff_natDegree
  have h_coeff_ne_zero_hyp_2 : PowerSeries.coeff 0 x ≠ 0 :=
    h_ideal_hyp_70 L g x hg (LinearRecurrenceRingNs.coeff_eq_zero_of_nat_deg_lem hg IsPolyCoeffNatDegLePred6 hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, h_step_hyp_47996, hc, h_exp_le_hyp_16⟩ := h_le_hyp_1434 L w n g x hg IsPolyCoeffNatDegLePred6 hunit hx
  have h_ne_hyp_46 : w (coeffDef_40 a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, coeffDef_40]
    · exact hB _ h_finrank_le_hyp_74.1 h_finrank_le_hyp_74.2 h_step_hyp_42426 a (ha.resolve_left ha0) ha0
  have polynomial_rings_lt_lem_106 : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * coeffDef_40 a := by
    refine LinearRecurrenceRingNs.coeff_eq_lem_724 fun h0 => ?_
    by_contra ha0
    exact h_ideal_hyp_70 L _ a h_finrank_le_hyp_74.1 (LinearRecurrenceRingNs.coeff_eq_zero_of_nat_deg_lem h_finrank_le_hyp_74.1 h_finrank_le_hyp_74.2 fun s hs => (h_step_hyp_42426 s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy h_step_hyp_47996
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact h_ne_hyp_46
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (coeffDef_40 ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases matrix_linear_eq_lem_14132 : k = n + 1
    · subst matrix_linear_eq_lem_14132
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [coeffDef_40]
    have hk' : k ≤ n := by omega
    by_cases h_eq_hyp_9468 : (hasseDeriv k g).eval a = 0
    · rw [h_eq_hyp_9468]
      simp [coeffDef_40]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (LinearRecurrenceRingNs.coeff_mem_lem_144 g (by omega))).2
    · have abs_eq_lem_1044 := LinearRecurrenceRingNs.nat_deg_eq_lem_214 n k g
      exact hB _ abs_eq_lem_1044.1 abs_eq_lem_1044.2 (fun s hs => hS s (LinearRecurrenceRingNs.linear_recurrence_mem_lem_108 hk' hs)) _
        (h_exp_le_hyp_16 ha0 k hk') h_eq_hyp_9468
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [LinearRecurrenceRingNs.coeff_eq_lem_710, hx, map_zero]
  have coeff_ne_zero_of_val_lem : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨val_fld_2938, h_eq_hyp_7670, h_finrank_le_hyp_56, h_norm_le_hyp_172, h_cont_hyp_150⟩ := h_ne_zero_hyp_828 L w (g.map PowerSeries.constantCoeff) _ _ matrix_linear_eq_of_mvpoly_poly_lem_12 coeff_ne_zero_of_val_lem
    fun b hb => by rw [hsub]; exact h_step_hyp_47996 b hb
  rw [hsub] at val_fld_2938 h_eq_hyp_7670 h_norm_le_hyp_172 h_cont_hyp_150
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k =
      G.coeff k := by
    intro k
    rw [h_cont_hyp_150, hasseDeriv_map, LinearRecurrenceRingNs.coeff_eq_lem_710]
  have h_supp_le_hyp_2 : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [h_eq_hyp_7670]
    exact mul_ne_zero hy0 h_finrank_le_hyp_56
  have hfac : w ((n + 1).factorial : L) = 1 := LinearRecurrenceRingNs.linear_recurrence_eq_lem_952 w hna hnd artin_galois_eq_lem_6832
  have h_step_hyp_12788 : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k h_supp_le_hyp_2 val_fld_2938 h_norm_le_hyp_172).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := h_eq_hyp_6846 L g a y hx hy0 hc
  rw [IsPolyCoeffNatDegLePred6] at hT
  simp only [hz] at hT
  rw [← LinearRecurrenceRingNs.deriv_coeff_mem_of_nat_deg_lem G (n + 1) h_supp_le_hyp_2] at hT
  have h_step_hyp_25694 : w (coeffDef_40 y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * coeffDef_40 y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine LinearRecurrenceRingNs.card_sum_le_lem_156 w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (coeffDef_40 ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (h_step_hyp_12788 k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * coeffDef_40 y :=
      LinearRecurrenceRingNs.coeff_eq_lem_724 fun h => absurd h hy0
  have h_step_hyp_15620 : coeffDef_40 (a + y) =
      (PowerSeries.coeff 0 a * coeffDef_40 a + PowerSeries.coeff 0 y * coeffDef_40 y) / PowerSeries.coeff 0
          (a + y) := by
    rw [coeffDef_40, map_add, polynomial_rings_lt_lem_106, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos h_coeff_ne_zero_hyp_2
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [h_step_hyp_15620, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa h_ne_hyp_46 (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy h_step_hyp_25694 (w.nonneg _) hxpos.le).trans (mul_one _).le

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
open Polynomial Arithmetic2.One

private lemma nat_deg_sum_mem_lem {R : Type} [CommRing R] (g : R[X]) (a y : R) :
    g.eval (a + y) = ∑ k ∈ Finset.range (g.natDegree + 1), (hasseDeriv k g).eval a * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

private lemma coeff_eq_lem_370 {L : Type} [Field L] (c y : PowerSeries L) (k : ℕ)
    (hy : PowerSeries.coeff 0 y ≠ 0) (hc : PowerSeries.coeff 0 c = 0 → c = 0) :
    PowerSeries.coeff 1 (c * y ^ k) =
      (k : L) * (PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k) * coeffDef_40 y +
        PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k * coeffDef_40 c := by
  by_cases h0 : PowerSeries.coeff 0 c = 0
  · simp [hc h0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy h0
    simp only [coeffDef_40, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases k with _ | k
    · field_simp
      simp
    · field_simp
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem core_arithmetic_eq_lem_5814 : CoeffNatDegSumStruct4 := by
  intro L _ g a y hg hy hc
  have hsum := nat_deg_sum_mem_lem g a y
  rw [hg] at hsum
  constructor
  · have h := congrArg (PowerSeries.coeff 0) hsum
    simpa [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (PowerSeries.coeff 1) hsum
    rw [map_zero, map_sum] at h
    simp_rw [coeff_eq_lem_370 _ _ _ hy (hc _)] at h
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact h.symm

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138

open Finset

private theorem sum_lt_lem_46 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem core_arithmetic_ne_zero_of_sum_lem_4 {L : Type} [Field L] {w : AbsoluteValue L ℝ}
    (hna : IsNonarchimedean w) (N : ℕ)
    (t : ℕ → L) (hN : t N ≠ 0) (hsum : ∑ k ∈ range (N + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun k => w (t k)) ⟨N, by simp⟩
  have h_eq_hyp_1912 : w (t N) ≤ w (t m) := hmax N (by simp)
  have h_lt_hyp_2154 : 0 < w (t m) := lt_of_lt_of_le (w.pos hN) h_eq_hyp_1912
  have hm0 : t m ≠ 0 := fun h => by simp [h] at h_lt_hyp_2154
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (N + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (N + 1)).erase m, t k) < w (t m) :=
      sum_lt_lem_46 hna _ t h_lt_hyp_2154 fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have h_prod_mem_hyp_4 : ∑ k ∈ (range (N + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [h_prod_mem_hyp_4, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, artin_galois_eq_lem_8704⟩ := key
  have h_ne_hyp_406 : k ≠ m := ne_of_mem_erase hk
  have h_le_hyp_13218 : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have core_arithmetic_exists_lem_758 : t k ≠ 0 := fun h => by simp [h] at artin_galois_eq_lem_8704; linarith
  rcases lt_or_gt_of_ne h_ne_hyp_406 with h | h
  · exact ⟨k, m, h, hmN, core_arithmetic_exists_lem_758, hm0, artin_galois_eq_lem_8704⟩
  · exact ⟨m, k, h, h_le_hyp_13218, hm0, core_arithmetic_exists_lem_758, artin_galois_eq_lem_8704.symm⟩

private theorem core_arithmetic_dvd_of_prime_lem_34 {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den)
    (core_arithmetic_eq_lem_15176 : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) =
      Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact core_arithmetic_eq_lem_15176 h
  · exact hn h

theorem core_arithmetic_lt_lem_332 : PrimeSumStruct10 := by
  intro L _ w q N c e y hq h_dvd_hyp_224 hna hy h_le_hyp_2026 hsum zmodDef_48
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨a, b, hab, h_le_hyp_5800, ha0, polynomial_rings_eq_lem_496, heq⟩ :=
    core_arithmetic_ne_zero_of_sum_lem_4 hna N (fun k => c k * y ^ k) (mul_ne_zero h_le_hyp_2026 (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul polynomial_rings_eq_lem_496
  obtain ⟨hda, hwa⟩ := zmodDef_48 a (by omega) hca
  obtain ⟨hdb, hwb⟩ := zmodDef_48 (a + n + 1) h_le_hyp_5800 hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), core_arithmetic_dvd_of_prime_lem_34 hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have deriv_coeff_nat_deg_le_lem_6 : w y ^ (n + 1) = (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : (q : ℝ) ^ (-(e a : ℝ)) = (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : (q : ℝ) ^ (-(e a : ℝ)) * w y ^ a =
          ((q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) =
        (q : ℝ) ^ (-(e a : ℝ)) / (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hQ]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hQ _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hQ _).le (Nat.succ_ne_zero n), deriv_coeff_nat_deg_le_lem_6,
    ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  field_simp
  ring

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
open Polynomial

namespace CoreArithmeticNs572

variable {L : Type} [Field L]

theorem core_arithmetic_eq_of_coeff_lem_4 {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0)
    (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2
        ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end CoreArithmeticNs572

open CoreArithmeticNs572 in
theorem core_arithmetic_eq_lem_15892 : CoreArithmeticNs572 := by
  intro L _ P y hP hunit witt_subspace_prop_of_mvpoly_poly_lem_138 hy
  by_contra h0
  set m := y.order.toNat
  have h_step_hyp_56996 : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [h_step_hyp_56996, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have h_eq_hyp_4464 : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := core_arithmetic_eq_of_coeff_lem_4 (h_eq_hyp_4464 k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) h_step_hyp_56996 k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk coeff_ne_zero_of_val_lem
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm coeff_ne_zero_of_val_lem)
      apply PowerSeries.coeff_of_lt_order
      rw [core_arithmetic_eq_of_coeff_lem_4 (h_eq_hyp_4464 k hk) h_step_hyp_56996 k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [witt_subspace_prop_of_mvpoly_poly_lem_138, map_zero] at key
  exact key rfl

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138

end

end
