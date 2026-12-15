import Proofs.CoreArithmetic.CoreArithmeticNs138DefsCoeffEqZeroPart2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
open Polynomial PolynomialRingsNs1930.AbelianHeightsNs338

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

theorem coeff_mem_lem_144 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ AbelianHeightsNs338.coeffAbsDef m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [AbelianHeightsNs338.coeffAbsDef, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem linear_recurrence_mem_lem_154 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ AbelianHeightsNs338.coeffAbsDef n (derivDef_54 n g)) :
    s ∈ AbelianHeightsNs338.coeffAbsDef (n + 1) g := by
  simp only [AbelianHeightsNs338.coeffAbsDef, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem linear_recurrence_mem_lem_108 {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ AbelianHeightsNs338.coeffAbsDef n (coeffAbsDef_4 n k g)) : s ∈ AbelianHeightsNs338.coeffAbsDef (n + 1) g := by
  simp only [AbelianHeightsNs338.coeffAbsDef, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem coeff_eq_zero_of_nat_deg_lem [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ AbelianHeightsNs338.coeffAbsDef m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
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
    eval_map, eval₂_at_apply]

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
  have hunit : ∀ s ∈ AbelianHeightsNs338.coeffAbsDef (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 :=
      fun s hs => (hS s hs).1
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

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
