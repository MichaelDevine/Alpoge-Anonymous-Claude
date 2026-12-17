import Proofs.General.EnnrealNnreal3

open scoped NNReal
open Filter Topology
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_10020 AuxNs355

private theorem aux_lem_4296 {L : Type*} [aux_sym_7861 L] (u w : aux_sym_6440 L) : u.aux_sym_2728 ⊞₂ w.aux_sym_2728 =
    (u ⊞₂ w).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

theorem aux_le_lem_1807 {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N)
    (h_step_7475 : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (aux_sym_989 : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (aux_sym_7077 : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤
        2 * c := by
  have aux_sym_6804 : 0 < N := by linarith
  have aux_sym_9449 : 0 ≤ 1 / N := by positivity
  have aux_sym_799 : 1 / N ≤ 1 := by rw [div_le_one aux_sym_6804]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have h_step_44293 : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have h_step_5654 : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have aux_sym_8433 : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h_step_5654 h_step_44293 2
  have aux_sym_2090 : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hb2 : b ^ 2 ≤ ((N - 1) * r) ^ 2 := pow_le_pow_left₀ aux_sym_989 hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2 - 1 / N * (1 - 1 / N) *
      (N * r - c / r) ^ 2 =
      (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have step : d ^ 2 ≤ (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    rw [← key]
    have h1 := mul_le_mul_of_nonneg_left aux_sym_2090 hs
    have h2 := mul_le_mul_of_nonneg_left hb2 aux_sym_9449
    have h3 := mul_le_mul_of_nonneg_left aux_sym_8433 (mul_nonneg aux_sym_9449 hs)
    linarith
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

section aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem dist_le_lem_233 (y : aux_sym_6440 𝔏) (n n' : v.T.toAuxStruct262.X) : |v.b y n - v.b y n'| ≤
    aux_sym_2804 y.aux_sym_2728 * dist n n' :=
  (v.dist_nnreal_eq_zero_lem y y).2.2.1.dist_le_lem_211 n n'

theorem dist_le_lem_174 (x Θ : aux_sym_6440 𝔏) : dist (v.aux_sym_344 (x ⊞₂ Θ)) (v.aux_sym_344 x) ≤ aux_sym_2804 Θ.aux_sym_2728 := by
  refine ((v.dist_nnreal_eq_zero_lem _ _).1).trans_eq ?_
  rw [← aux_lem_4296, dist_comm, dist_eq_lem_127]

theorem aux_sym_2400 (x Θ T : aux_sym_6440 𝔏) :
    v.b T (v.aux_sym_344 x) + aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728 - aux_sym_2804 T.aux_sym_2728 * √(2 * (v.b Θ (v.aux_sym_344 x) - aux_sym_6129 x.aux_sym_2728 Θ.aux_sym_2728)) ≤
      v.b T (v.aux_sym_344 (x ⊞₂ Θ)) := by
  set r := aux_sym_2804 Θ.aux_sym_2728 with h_step_7004
  set c := v.b Θ (v.aux_sym_344 x) - aux_sym_6129 x.aux_sym_2728 Θ.aux_sym_2728
  have hc : 0 ≤ c := by
    have := (v.dist_eq_zero_lem_4 Θ x).1
    rw [aux_sym_876] at this
    linarith
  have aux_sym_4786 : 0 ≤ aux_sym_2804 T.aux_sym_2728 := dist_nonneg
  have hsq : 0 ≤ aux_sym_2804 T.aux_sym_2728 * √(2 * c) := mul_nonneg aux_sym_4786 (Real.sqrt_nonneg _)
  have aux_sym_3145 := dist_le_lem_174 v x Θ
  have h_step_38533 := dist_le_lem_233 v T (v.aux_sym_344 (x ⊞₂ Θ)) (v.aux_sym_344 x)
  have h_step_1232 := aux_le_lem_2748 T.aux_sym_2728 Θ.aux_sym_2728
  rw [← h_step_7004] at aux_sym_3145 h_step_1232
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at aux_sym_3145 h_step_1232
    have h0 : dist (v.aux_sym_344 (x ⊞₂ Θ)) (v.aux_sym_344 x) = 0 := le_antisymm aux_sym_3145 dist_nonneg
    rw [h0, mul_zero] at h_step_38533
    rw [mul_zero] at h_step_1232
    have := abs_le.1 h_step_38533
    have := abs_le.1 h_step_1232
    linarith
  set K := v.b T (v.aux_sym_344 x) - aux_sym_6129 T.aux_sym_2728 x.aux_sym_2728
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.aux_sym_344 x) + aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728 - aux_sym_2804 T.aux_sym_2728 * √(2 * c) - K / N ≤ v.b T (v.aux_sym_344 (x ⊞₂ Θ)) := by
    intro N hN h_step_7475
    have aux_sym_6804 : (0 : ℝ) < N := by linarith
    set p₀ := v.aux_sym_344 x
    set p₁ := v.aux_sym_344 (x ⊞₂ Θ)
    set aux_sym_1137 := v.aux_sym_344 (x ⊞₂ (N : ℝ≥0) • Θ)
    have h_step_3222 : (x ⊞₂ (N : ℝ≥0) • Θ).aux_sym_2728 = x.aux_sym_2728 ⊞₂ (N : ℝ≥0) • Θ.aux_sym_2728 := by
      rw [← aux_lem_4296, aux_sym_6440.eq_of_nnreal_lem_268]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one aux_sym_6804]; exact hN⟩
    set m := aux_sym_3431 p₀ aux_sym_1137 (1 / N)
    have h_step_23923 : dist p₁ aux_sym_1137 ≤ (N - 1) * r := by
      refine ((v.dist_nnreal_eq_zero_lem _ _).1).trans ?_
      rw [h_step_3222, ← aux_lem_4296]
      refine (dist_lem_19 _ _ _ _).trans ?_
      have aux_sym_7026 : dist Θ.aux_sym_2728 ((N : ℝ≥0) • Θ.aux_sym_2728) = aux_sym_2804 Θ.aux_sym_2728 * ((N : ℝ) - 1) := by
        have h := nnreal_lem_31 Θ.aux_sym_2728 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, aux_sym_7026, mul_comm]
    have h_step_48188 : aux_sym_6129 Θ.aux_sym_2728 x.aux_sym_2728 + N * r ^ 2 ≤ v.b Θ aux_sym_1137 := by
      refine le_trans ?_ (v.dist_eq_zero_lem_4 Θ _).1
      rw [h_step_3222]
      refine le_trans ?_ (aux_lem_27896 _ _ _)
      rw [eq_of_nnreal_lem_359, aux_sym_2604, NNReal.coe_natCast]
    have h_step_25897 : N * r ^ 2 - c ≤ r * dist p₀ aux_sym_1137 := by
      have := abs_le.1 (dist_le_lem_233 v Θ aux_sym_1137 p₀)
      rw [aux_sym_876] at h_step_48188
      rw [dist_comm]
      linarith
    have cn := dist_le_lem_306 p₀ aux_sym_1137 p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine aux_le_lem_1807 hr hc hN h_step_7475 dist_nonneg ?_ dist_nonneg h_step_23923 h_step_25897 cn
      exact aux_sym_3145
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have aux_sym_1205 := v.aux_sym_1938 T p₀ aux_sym_1137 (1 / N) ht
    have h_step_37502 : aux_sym_6129 T.aux_sym_2728 x.aux_sym_2728 + N * aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728 ≤ v.b T aux_sym_1137 := by
      refine le_trans ?_ (v.dist_eq_zero_lem_4 T _).1
      rw [h_step_3222]
      refine le_trans ?_ (aux_lem_27896 _ _ _)
      rw [eq_of_nnreal_lem_359, NNReal.coe_natCast]
    have hlip := abs_le.1 (dist_le_lem_233 v T m p₁)
    have h_step_25893 : aux_sym_2804 T.aux_sym_2728 * dist m p₁ ≤ aux_sym_2804 T.aux_sym_2728 * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' aux_sym_4786
    have h_step_7376 : 1 / N * (aux_sym_6129 T.aux_sym_2728 x.aux_sym_2728 + N * aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728) ≤ 1 / N * v.b T aux_sym_1137 :=
      mul_le_mul_of_nonneg_left h_step_37502 ht.1
    have e1 : 1 / N * (aux_sym_6129 T.aux_sym_2728 x.aux_sym_2728 + N * aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728) =
        aux_sym_6129 T.aux_sym_2728 x.aux_sym_2728 / N + aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728 := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - aux_sym_6129 T.aux_sym_2728 x.aux_sym_2728 / N := by
      simp only [K]; ring
    rw [e1] at h_step_7376
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T
      (v.aux_sym_344 x) + aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728 - aux_sym_2804 T.aux_sym_2728 * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.aux_sym_344 x) + aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728 - aux_sym_2804 T.aux_sym_2728 * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h

end aux_sym_9762

theorem aux_lem_5372 : aux_sym_10825 := fun A q x Θ T => aux_sym_2400 (A.pl q) x Θ T

end aux_sym_5167.E.AuxNs124
