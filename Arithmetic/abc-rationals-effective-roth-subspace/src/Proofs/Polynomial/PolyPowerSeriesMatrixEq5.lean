import Proofs.Polynomial.PolyPowerSeriesPrime3

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs276
open Polynomial aux_sym_9190.AuxNs4048

namespace AuxNs2158

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem poly_eq_lem_153 [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (polyDef_59 n g).Monic ∧ (polyDef_59 n g).natDegree = n := by
  have hc : ∀ m, (polyDef_59 n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [polyDef_59, coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (polyDef_59 n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (polyDef_59 n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have aux_sym_8921 : (polyDef_59 n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, aux_sym_8921, hn], aux_sym_8921⟩

theorem poly_eq_lem_203 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (polyAevalDef_10 n k g).Monic ∧ (polyAevalDef_10 n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [polyAevalDef_10, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem coeff_mem_of_poly_lem_10 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ AuxNs4048.aux_decl_197 m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [AuxNs4048.aux_decl_197, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem mem_of_poly_lem_31 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ AuxNs4048.aux_decl_197 n (polyDef_59 n g)) :
    s ∈ AuxNs4048.aux_decl_197 (n + 1) g := by
  simp only [AuxNs4048.aux_decl_197, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem mem_of_poly_lem_18 {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ AuxNs4048.aux_decl_197 n (polyAevalDef_10 n k g)) : s ∈ AuxNs4048.aux_decl_197 (n + 1) g := by
  simp only [AuxNs4048.aux_decl_197, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem power_series_coeff_eq_zero_of_poly_lem [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ AuxNs4048.aux_decl_197 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeff_mem_of_poly_lem_10 P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coeff_eq_lem_142 {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * coeffDef_21 s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [coeffDef_21]
    field_simp

theorem power_series_coeff_lem_4 (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) =
        PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    eval_map, eval₂_at_apply]

theorem finset_coeff_eq_of_poly_lem_7 (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem sum_le_of_finset_lem_107 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ)
    (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem aux_eq_lem_15632 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ}
    (h_step_23904 : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h_step_23904
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k =>
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by
    rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end AuxNs2158

theorem aux_lem_31001 : AuxNs2158 := by
  intro hCB h_step_23503 h_step_39332 h_step_23429 h_step_5293 L _ _ _ w d n hnd hna aux_sym_7270 hB g hg aux_sym_8921 hS x hx hx0
  have h_step_23904 := AuxNs2158.poly_eq_lem_153 hg aux_sym_8921
  have h_step_37453 : powerSeriesCoeffDef_9 w n (polyDef_59 n g) :=
    fun s hs => hS s (AuxNs2158.mem_of_poly_lem_31 hs)
  have hunit : ∀ s ∈ AuxNs4048.aux_decl_197 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 :=
      fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := aux_sym_8921 ▸ hg.coeff_natDegree
  have h_step_3291 : PowerSeries.coeff 0 x ≠ 0 :=
    h_step_23503 L g x hg (AuxNs2158.power_series_coeff_eq_zero_of_poly_lem hg aux_sym_8921 hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, h_step_42453, hc, h_step_8070⟩ := h_step_5293 L w n g x hg aux_sym_8921 hunit hx
  have h_step_6138 : w (coeffDef_21 a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, coeffDef_21]
    · exact hB _ h_step_23904.1 h_step_23904.2 h_step_37453 a (ha.resolve_left ha0) ha0
  have aux_sym_4153 : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * coeffDef_21 a := by
    refine AuxNs2158.coeff_eq_lem_142 fun h0 => ?_
    by_contra ha0
    exact h_step_23503 L _ a h_step_23904.1 (AuxNs2158.power_series_coeff_eq_zero_of_poly_lem h_step_23904.1 h_step_23904.2 fun s hs => (h_step_37453 s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy h_step_42453
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact h_step_6138
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (coeffDef_21 ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases aux_sym_11025 : k = n + 1
    · subst aux_sym_11025
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [coeffDef_21]
    have hk' : k ≤ n := by omega
    by_cases h_step_54076 : (hasseDeriv k g).eval a = 0
    · rw [h_step_54076]
      simp [coeffDef_21]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (AuxNs2158.coeff_mem_of_poly_lem_10 g (by omega))).2
    · have aux_sym_7610 := AuxNs2158.poly_eq_lem_203 n k g
      exact hB _ aux_sym_7610.1 aux_sym_7610.2 (fun s hs => hS s (AuxNs2158.mem_of_poly_lem_18 hk' hs)) _
        (h_step_8070 ha0 k hk') h_step_54076
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have aux_sym_398 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [AuxNs2158.power_series_coeff_lem_4, hx, map_zero]
  have aux_sym_8036 : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨aux_sym_4939, h_step_43943, h_step_17117, h_step_54295, h_step_32086⟩ := h_step_23429 L w (g.map PowerSeries.constantCoeff) _ _ aux_sym_398 aux_sym_8036
    fun b hb => by rw [hsub]; exact h_step_42453 b hb
  rw [hsub] at aux_sym_4939 h_step_43943 h_step_54295 h_step_32086
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k =
      G.coeff k := by
    intro k
    rw [h_step_32086, hasseDeriv_map, AuxNs2158.power_series_coeff_lem_4]
  have h_step_53182 : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [h_step_43943]
    exact mul_ne_zero hy0 h_step_17117
  have hfac : w ((n + 1).factorial : L) = 1 := AuxNs2158.aux_eq_lem_15632 w hna hnd aux_sym_7270
  have h_step_11302 : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k h_step_53182 aux_sym_4939 h_step_54295).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := h_step_39332 L g a y hx hy0 hc
  rw [aux_sym_8921] at hT
  simp only [hz] at hT
  rw [← AuxNs2158.finset_coeff_eq_of_poly_lem_7 G (n + 1) h_step_53182] at hT
  have h_step_22707 : w (coeffDef_21 y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * coeffDef_21 y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine AuxNs2158.sum_le_of_finset_lem_107 w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (coeffDef_21 ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (h_step_11302 k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * coeffDef_21 y :=
      AuxNs2158.coeff_eq_lem_142 fun h => absurd h hy0
  have h_step_13788 : coeffDef_21 (a + y) =
      (PowerSeries.coeff 0 a * coeffDef_21 a + PowerSeries.coeff 0 y * coeffDef_21 y) / PowerSeries.coeff 0
          (a + y) := by
    rw [coeffDef_21, map_add, aux_sym_4153, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos h_step_3291
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [h_step_13788, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa h_step_6138 (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy h_step_22707 (w.nonneg _) hxpos.le).trans (mul_one _).le

end aux_sym_4781.aux_sym_9190.AuxNs276
