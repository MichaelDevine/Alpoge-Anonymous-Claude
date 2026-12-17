module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial
open scoped Polynomial

namespace MvpolyPolyNs82

theorem poly_coeff_eq_of_finset_lem_2 (g : aux_sym_3199) (lam ν : ℚ) (s : Finset (Fin 2 →₀ ℕ)) (hs : g.support ⊆ s) :
    aux_decl_391 g lam ν = ∑ m ∈ s, if wt lam m = ν then Polynomial.monomial (m 0) (g.coeff m) else 0 := by
  unfold aux_decl_391
  rw [Finset.sum_filter]
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  simp

theorem aux_eq_lem_1596 (g h : aux_sym_3199) (lam ν : ℚ) : aux_decl_391 (g + h) lam ν = aux_decl_391 g lam ν + aux_decl_391 h lam ν := by
  classical
  rw [poly_coeff_eq_of_finset_lem_2 (g + h) lam ν _ support_add, poly_coeff_eq_of_finset_lem_2 g lam ν _ Finset.subset_union_left,
    poly_coeff_eq_of_finset_lem_2 h lam ν _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

theorem poly_eq_lem_159 (n : Fin 2 →₀ ℕ) (c lam ν : ℚ) :
    aux_decl_391 (monomial n c) lam ν = if wt lam n = ν then Polynomial.monomial (n 0) c else 0 := by
  rw [poly_coeff_eq_of_finset_lem_2 _ lam ν {n} support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem aux_ne_zero_lem_486 (f : aux_sym_3199) (lam ν : ℚ) (h : ∃ m ∈ f.support, wt lam m = ν) :
    aux_decl_391 f lam ν ≠ 0 := by
  intro hE
  obtain ⟨m, hm, hw⟩ := h
  have hc := congrArg (fun p => Polynomial.coeff p (m 0)) hE
  simp only [Polynomial.coeff_zero] at hc
  rw [poly_coeff_eq_of_finset_lem_2 f lam ν f.support subset_rfl, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single m] at hc
  · simp only [hw, ↓reduceIte, Polynomial.coeff_monomial_same] at hc
    exact (mem_support_iff.mp hm) hc
  · intro m' _ aux_sym_8036
    split_ifs with hw'
    · rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro h0
      exfalso
      apply aux_sym_8036
      have h1 : (m' 1 : ℚ) = m 1 := by
        unfold wt at hw hw'
        rw [h0] at hw'
        linarith
      ext i
      fin_cases i
      · exact h0
      · exact_mod_cast h1
    · simp
  · intro h
    exact absurd hm h

theorem finsupp_le_of_mvpoly_lem_4 (i : Fin 2) (g : aux_sym_3199) (m : Fin 2 →₀ ℕ) (h : m ∈ (pderiv i g).support) :
    ∃ n ∈ g.support, 1 ≤ n i ∧ m = n - Finsupp.single i 1 := by
  classical
  rw [g.as_sum, map_sum] at h
  obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp (support_sum h)
  rw [pderiv_monomial, support_monomial] at hmn
  split_ifs at hmn with h0
  · simp at hmn
  · refine ⟨n, hn, ?_, Finset.mem_singleton.mp hmn⟩
    have h_step_51736 := mul_ne_zero_iff.mp h0
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h_step_51736.2)

theorem finsupp_eq_lem_84 (lam : ℚ) (n : Fin 2 →₀ ℕ) (h : 1 ≤ n 0) :
    wt lam (n - Finsupp.single 0 1) = wt lam n - lam := by
  simp [wt, Nat.cast_sub h]
  ring

theorem finsupp_eq_lem_145 (lam : ℚ) (n : Fin 2 →₀ ℕ) (h : 1 ≤ n 1) :
    wt lam (n - Finsupp.single 1 1) = wt lam n - 1 := by
  simp [wt, Nat.cast_sub h]
  ring

theorem mvpoly_poly_eq_lem_73 (g : aux_sym_3199) (lam ν : ℚ) :
    aux_decl_391 (pderiv 0 g) lam (ν - lam) = Polynomial.derivative (aux_decl_391 g lam ν) := by
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [pderiv_monomial, poly_eq_lem_159, poly_eq_lem_159]
    rcases Nat.eq_zero_or_pos (n 0) with h0 | h0
    · split_ifs <;> simp [h0]
    · rw [finsupp_eq_lem_84 lam n h0]
      by_cases hw : wt lam n = ν
      · simp [hw, Polynomial.derivative_monomial]
      · have hw' : wt lam n - lam ≠ ν - lam := fun h => hw (by linarith)
        simp [hw, hw']
  | add p q hp hq => rw [map_add, aux_eq_lem_1596, aux_eq_lem_1596, hp, hq, map_add]

theorem poly_lem_48 (j : ℕ) (b : ℚ) :
    Polynomial.X * Polynomial.derivative (Polynomial.monomial j b) =
      Polynomial.monomial j (b * j) := by
  cases j with
  | zero => simp
  | succ j => rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.X_mul_monomial]

theorem mvpoly_poly_eq_lem_72 (n : Fin 2 →₀ ℕ) (c lam ν : ℚ) :
    aux_decl_391 (pderiv 1 (monomial n c)) lam (ν - 1) =
      if wt lam n = ν then Polynomial.monomial (n 0) (c * n 1) else 0 := by
  rw [pderiv_monomial, poly_eq_lem_159]
  rcases Nat.eq_zero_or_pos (n 1) with h1 | h1
  · split_ifs <;> simp [h1]
  · rw [finsupp_eq_lem_145 lam n h1]
    by_cases hw : wt lam n = ν
    · simp [hw]
    · have hw' : wt lam n - 1 ≠ ν - 1 := fun h => hw (by linarith)
      simp [hw, hw']

theorem mvpoly_poly_eq_lem_58 (g : aux_sym_3199) (lam ν : ℚ) :
    aux_decl_391 (pderiv 1 g) lam (ν - 1) = Polynomial.C ν * aux_decl_391 g lam ν -
      Polynomial.C lam * (Polynomial.X * Polynomial.derivative (aux_decl_391 g lam ν)) := by
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [mvpoly_poly_eq_lem_72, poly_eq_lem_159]
    split_ifs with hw
    · rw [poly_lem_48, Polynomial.C_mul_monomial, Polynomial.C_mul_monomial,
        ← map_sub]
      congr 1
      unfold wt at hw
      linear_combination c * hw
    · simp
  | add p q hp hq =>
    rw [map_add, aux_eq_lem_1596, aux_eq_lem_1596, hp, hq, Polynomial.derivative_add]
    ring

theorem aux_sym_302 (a α : ℝ) (β G : ℝ[X]) (r : ℕ) (hβ : β.eval a ≠ 0) (hG : G.eval a ≠ 0) :
    ∃ G' : ℝ[X], Polynomial.C α * ((Polynomial.X - Polynomial.C a) ^ (r + 1) * G) +
        β * Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ (r + 1) * G) =
        (Polynomial.X - Polynomial.C a) ^ r * G' ∧ G'.eval a ≠ 0 := by
  refine ⟨Polynomial.C α * (Polynomial.X - Polynomial.C a) * G +
    β * (Polynomial.C (((r + 1 : ℕ) : ℝ)) * G +
      (Polynomial.X - Polynomial.C a) * Polynomial.derivative G),
    ?_, ?_⟩
  · rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C_pow, Nat.add_sub_cancel]
    ring
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, mul_zero, zero_add, add_zero]
    exact mul_ne_zero hβ (mul_ne_zero (by positivity) hG)

theorem mvpoly_le_lem_174 (f : aux_sym_3199) (lam μ : ℚ) (h : ∀ m ∈ f.support, wt lam m ≤ μ) (i : ℕ) :
    ∀ m ∈ ((pderiv 0)^[i] f).support, wt lam m ≤ μ - i * lam := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro m hm
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨n, hn, h1, rfl⟩ := finsupp_le_of_mvpoly_lem_4 0 _ m hm
    rw [finsupp_eq_lem_84 lam n h1]
    have := ih n hn
    push_cast
    linarith

theorem mvpoly_le_lem_219 (f : aux_sym_3199) (lam μ : ℚ) (h : ∀ m ∈ f.support, wt lam m ≤ μ) (i : ℕ) :
    ∀ m ∈ ((pderiv 1)^[i] f).support, wt lam m ≤ μ - i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro m hm
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨n, hn, h1, rfl⟩ := finsupp_le_of_mvpoly_lem_4 1 _ m hm
    rw [finsupp_eq_lem_145 lam n h1]
    have := ih n hn
    push_cast
    linarith

theorem aux_lem_21324 (f : aux_sym_3199) (lam μ : ℚ) (a : ℝ) (k : ℕ) (G : ℝ[X])
    (hE : (aux_decl_391 f lam μ).map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C a) ^ k * G)
    (hG : G.eval a ≠ 0) (i : ℕ) (hi : i ≤ k) :
    ∃ G' : ℝ[X], (aux_decl_391 ((pderiv 0)^[i] f) lam (μ - i * lam)).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C a) ^ (k - i) * G' ∧ G'.eval a ≠ 0 := by
  induction i with
  | zero => exact ⟨G, by simpa using hE, hG⟩
  | succ i ih =>
    obtain ⟨G', h1, h2⟩ := ih (by omega)
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    obtain ⟨G'', h3, h4⟩ := aux_sym_302 a 0 1 G' (k - (i + 1)) (by simp) h2
    refine ⟨G'', ?_, h4⟩
    rw [Function.iterate_succ_apply', show μ - ((i + 1 : ℕ) : ℚ) * lam = (μ - i * lam) - lam by
      push_cast; ring, mvpoly_poly_eq_lem_73, ← Polynomial.derivative_map, h1, hki, ← h3]
    simp

theorem mvpoly_poly_ne_zero_lem_24 (f : aux_sym_3199) (lam μ : ℚ) (a : ℝ) (aux_sym_6910 : 0 < lam) (ha : 0 < a) (k : ℕ) (G : ℝ[X])
    (hE : (aux_decl_391 f lam μ).map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C a) ^ k * G)
    (hG : G.eval a ≠ 0) (i : ℕ) (hi : i ≤ k) :
    ∃ G' : ℝ[X], (aux_decl_391 ((pderiv 1)^[i] f) lam (μ - i)).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C a) ^ (k - i) * G' ∧ G'.eval a ≠ 0 := by
  induction i with
  | zero => exact ⟨G, by simpa using hE, hG⟩
  | succ i ih =>
    obtain ⟨G', h1, h2⟩ := ih (by omega)
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    have hβ : (-(Polynomial.C (algebraMap ℚ ℝ lam) * Polynomial.X)).eval a ≠ 0 := by
      have : (algebraMap ℚ ℝ lam) ≠ 0 := by simpa using aux_sym_6910.ne'
      simpa using mul_ne_zero this ha.ne'
    obtain ⟨G'', h3, h4⟩ := aux_sym_302 a (algebraMap ℚ ℝ (μ - i)) _ G' (k - (i + 1)) hβ h2
    refine ⟨G'', ?_, h4⟩
    rw [Function.iterate_succ_apply', show μ - ((i + 1 : ℕ) : ℚ) = (μ - i) - 1 by push_cast; ring,
      mvpoly_poly_eq_lem_58, ← h3, ← hki, ← h1]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.derivative_map]
    ring

theorem aux_decl_171 (aux_sym_9478 : polyAevalDef_16) (g : aux_sym_3199) (lam ν : ℚ) (a : ℝ) (ha : 0 < a)
    (hw : ∀ m ∈ g.support, wt lam m ≤ ν)
    (hP : ((aux_decl_391 g lam ν).map (algebraMap ℚ ℝ)).eval a ≠ 0) :
    ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ,
      |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
        e * v ^ (ν : ℝ) ≤ |aeval ![u, v] g| := by
  set P := (aux_decl_391 g lam ν).map (algebraMap ℚ ℝ)
  have hPa : 0 < |P.eval a| := abs_pos.mpr hP
  obtain ⟨δ, hδ, h_step_27092⟩ := Metric.continuous_iff.mp P.continuous a (|P.eval a| / 2) (by linarith)
  set κ := min (δ / 2) (a / 4)
  have h_step_18868 : 0 < κ := lt_min (by linarith) (by linarith)
  have h_step_44076 : κ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h_step_21035 : κ < a / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨c, hc1, hc⟩ := aux_sym_9478 g lam ν (a + κ) (|P.eval a| / 4) hw (by linarith)
  refine ⟨κ, c, |P.eval a| / 4, h_step_18868, h_step_21035, hc1, by linarith, fun u v huv aux_sym_6589 => ?_⟩
  have aux_sym_10642 : 0 < v := by linarith
  have hs : 0 < v ^ (lam : ℝ) := Real.rpow_pos_of_pos aux_sym_10642 _
  have hV : 0 < v ^ (ν : ℝ) := Real.rpow_pos_of_pos aux_sym_10642 _
  have hu : |u| ≤ (a + κ) * v ^ (lam : ℝ) := by
    have := abs_sub_abs_le_abs_sub u (a * v ^ (lam : ℝ))
    rw [abs_of_pos (mul_pos ha hs)] at this
    nlinarith
  have key := hc u v hu aux_sym_6589
  have hwa : dist (u / v ^ (lam : ℝ)) a < δ := by
    rw [Real.dist_eq]
    have : u / v ^ (lam : ℝ) - a = (u - a * v ^ (lam : ℝ)) / v ^ (lam : ℝ) := by
      field_simp
    rw [this, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
    nlinarith
  have h_step_5868 := h_step_27092 _ hwa
  rw [Real.dist_eq] at h_step_5868
  have h_step_5313 : |P.eval a| / 2 ≤ |P.eval (u / v ^ (lam : ℝ))| := by
    have := abs_sub_abs_le_abs_sub (P.eval a) (P.eval (u / v ^ (lam : ℝ)))
    rw [abs_sub_comm] at h_step_5868
    linarith
  have h_step_20985 : Polynomial.aeval (u / v ^ (lam : ℝ)) (aux_decl_391 g lam ν) = P.eval (u / v ^ (lam : ℝ)) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [h_step_20985] at key
  have h1 := abs_sub_abs_le_abs_sub (v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ))) (aeval ![u, v] g)
  have h2 : |v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ)) - aeval ![u, v] g| =
      |aeval ![u, v] g - v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ))| := abs_sub_comm _ _
  rw [abs_mul, abs_of_pos hV] at h1
  nlinarith [mul_le_mul_of_nonneg_left h_step_5313 hV.le]

end MvpolyPolyNs82

open MvpolyPolyNs82 in
theorem aux_sym_2851 : auxDef_3840 := by
  intro aux_sym_9478 f lam μ a hTop aux_sym_6910 ha
  set k := aux_sym_199 f lam μ a
  have hE : (aux_decl_391 f lam μ).map (algebraMap ℚ ℝ) ≠ 0 :=
    Polynomial.map_ne_zero (aux_ne_zero_lem_486 f lam μ hTop.2)
  obtain ⟨G, hG, h_step_22107⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hE a
  have h_step_16401 : G.eval a ≠ 0 := fun h => h_step_22107 (Polynomial.dvd_iff_isRoot.mpr h)
  obtain ⟨aux_sym_4746, h_step_41509, h_step_23147⟩ := aux_lem_21324 f lam μ a k G hG h_step_16401 k le_rfl
  obtain ⟨aux_sym_10825, aux_sym_4939, h_step_1478⟩ := mvpoly_poly_ne_zero_lem_24 f lam μ a aux_sym_6910 ha k G hG h_step_16401 k le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h_step_41509 aux_sym_4939
  obtain ⟨h_step_15108, c0, e0, h_step_18868, h_step_55514, hc0, he0, h0⟩ :=
    aux_decl_171 aux_sym_9478 _ lam _ a ha (mvpoly_le_lem_174 f lam μ hTop.1 k) (by rw [h_step_41509]; exact h_step_23147)
  obtain ⟨h_step_29649, c1, e1, h_step_9480, -, -, he1, h1⟩ :=
    aux_decl_171 aux_sym_9478 _ lam _ a ha (mvpoly_le_lem_219 f lam μ hTop.1 k) (by rw [aux_sym_4939]; exact h_step_1478)
  refine ⟨min h_step_15108 h_step_29649, max c0 c1, min e0 e1, lt_min h_step_18868 h_step_9480, lt_of_le_of_lt (min_le_left _ _) h_step_55514,
    le_max_of_le_left hc0, lt_min he0 he1, fun u v huv aux_sym_6589 => ⟨?_, ?_⟩⟩
  · have aux_sym_10642 : 0 < v := by linarith [le_max_left c0 c1]
    have hs := Real.rpow_pos_of_pos aux_sym_10642 (lam : ℝ)
    have := h0 u v (huv.trans   (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le))
      (lt_of_le_of_lt (le_max_left _ _) aux_sym_6589)
    have hcast : (((μ - k *     lam : ℚ)) : ℝ) = (μ : ℝ) - k * lam := by push_cast; ring
    rw [hcast] at this
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos aux_sym_10642 _).le) this
  · have aux_sym_10642 : 0 < v := by linarith [le_max_left c0 c1]
    have hs := Real.rpow_pos_of_pos aux_sym_10642 (lam : ℝ)
    have := h1 u v (huv.trans   (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le))
      (lt_of_le_of_lt (le_max_right _ _) aux_sym_6589)
    have hcast : (((μ - k :     ℚ)) : ℝ) = (μ : ℝ) - k := by push_cast; ring
    rw [hcast] at this
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos aux_sym_10642 _).le) this

end aux_sym_5167.AuxNs288.AuxNs4518
