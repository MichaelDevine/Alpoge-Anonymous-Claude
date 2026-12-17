import Mathlib
import Proofs.MvPolynomial.MvpolyComplexDistLe
import Proofs.General.AuxLemmas631
import Proofs.MvPolynomial.MvpolySubalgebraComplex

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H.AuxNs602

open Metric Finset

noncomputable section

variable {n : ℕ}

def AuxStruct10 (P : AuxStruct203 n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) : Prop :=
  (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ AuxNs14, P.β u k₀ = w) ∧ Indep P (AuxNs78 S i k i' k') ∧
    v1 ∈ S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧ v2 ∈ S ∧ (v2 = i' ∨ v2 = k')

def AuxNs327 (P : AuxStruct203 n) (S : Finset (Fin n)) (i k i' k' : Fin n) (aux_sym_4990 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (T : ℝ) : Prop :=
  (aux_sym_4990 : Set ℂ) ⊆ R ∧ (∀ u ∈ aux_sym_4990, matrixDetComplexDef_46 (matrixDef_264 0 (x u)) (P.β u i) (P.β u k)) ∧
    (∀ u ∈ aux_sym_4990, matrixDetComplexDef_46 (matrixDef_264 1 (x u)) (P.β u i') (P.β u k')) ∧
    (i = k → ∀ u ∈ aux_sym_4990, matrixDef_149 (matrixDef_264 0 (x u))) ∧ (i' = k' → ∀ u ∈ aux_sym_4990, matrixDef_149 (matrixDef_264 1 (x u))) ∧
    (∀ u ∈ aux_sym_4990, ∀ j, |(x u j : ℝ)| ≤ T) ∧
    ((∀ s ∈ AuxNs78 S i k i' k', P.e s = 0) ∨ ∀ u ∈ aux_sym_4990, u.im ≤ T)

theorem of_complex_finset_lem_13 {P : AuxStruct203 n} {S : Finset (Fin n)} {i k i' k' : Fin n} {aux_sym_4990 : Finset ℂ}
    {x : ℂ → Fin 8 → ℤ} {T : ℝ} (h : AuxNs327 P S i k i' k' aux_sym_4990 x T) {h_step_55156 : Finset ℂ} (hs : h_step_55156 ⊆ aux_sym_4990) :
    AuxNs327 P S i k i' k' h_step_55156 x T := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := h
  refine ⟨(Finset.coe_subset.2 hs).trans h1, fun u hu => h2 u (hs hu), fun u hu => h3 u (hs hu),
    fun e u hu => h4 e u (hs hu), fun e u hu => h5 e u (hs hu), fun u hu => aux_sym_10106 u (hs hu), ?_⟩
  rcases h7 with h | h
  · exact Or.inl h
  · exact Or.inr fun u hu => h u (hs hu)

theorem aux_sym_359 {P : AuxStruct203 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : AuxStruct10 P S i k i' k' v1 v2) {aux_sym_4990 : Finset ℂ} {x : ℂ → Fin 8 → ℤ} {T : ℝ}
    (h : AuxNs327 P S i k i' k' aux_sym_4990 x T) (z δ : ℕ) (hz2 : 2 ≤ z) (h_step_40277 : z ≤ 8) (hδ : 1 ≤ δ)
    (hst : AuxNs343 z δ (aux_sym_4990 : Set ℂ) x) :
    ∃ Q : finsetCardDef_90 (z - 1) → (Fin 8 → ℕ) → MvPolynomial (AuxNs78 S i k i' k') ℂ,
      (∀ J' : finsetCardDef_90 (z - 1), ∃ α ∈ finsetDef_62 J'.1 (8 * (2 ^ 39 * δ ^ 8)), Q J' α ≠ 0) ∧
      (∀ J' α s, (Q J' α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
      ∀ J' : finsetCardDef_90 (z - 1), ∀ u ∈ aux_sym_4990, ∑ α ∈ finsetDef_62 J'.1 (8 * (2 ^ 39 * δ ^ 8)),
        MvPolynomial.eval (fun s : AuxNs78 S i k i' k' => P.β u s) (Q J' α) * aux_decl_790 (x u) α = 0 := by
  obtain ⟨hc, -, h_step_20312, hv1, h_step_33785, h_step_28602, h_step_23446, aux_sym_3543⟩ := hs
  obtain ⟨hR, aux_sym_7333, hM1, aux_sym_6804, hN1, -, -⟩ := h
  have H := fun J' : finsetCardDef_90 (z - 1) => aux_sym_1422.H.aux_lem_15654 n P S i k i' k' v1 v2 aux_sym_4990 x z δ hc h_step_20312 hv1 h_step_33785
    h_step_28602 h_step_23446 aux_sym_3543 (hR.trans aux_subset_lem_185) aux_sym_7333 hM1 aux_sym_6804 hN1 hz2 h_step_40277 hδ hst J'.1 J'.2
  choose Q h_step_8187 h_step_21208 h_step_48140 using H
  exact ⟨Q, h_step_8187, h_step_21208, h_step_48140⟩

theorem eq_zero_of_mvpoly_complex_lem_11 (P : AuxStruct203 n) {S₀ : Finset (Fin n)} (d : ℕ)
    (Q : finsetCardDef_90 1 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) (x : ℂ → Fin 8 → ℤ) (u : ℂ)
    (hrel : ∀ J' : finsetCardDef_90 1, ∑ α ∈ finsetDef_62 J'.1 d,
      MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α) * aux_decl_790 (x u) α = 0)
    (U : Set ℂ) (aux_sym_446 : aux_sym_371 (aux_sym_5078 P d Q) (1 / 8) (1 / 8) U) (hu : u ∈ U) : x u = 0 := by
  obtain ⟨t, ch, ht, hd, hb, h0, happ⟩ := aux_sym_446
  funext aux_sym_3336
  let a : finsetCardDef_90 1 := ⟨{aux_sym_3336}, by simp⟩
  have htu : t u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith [ht u hu]
  have hmaps : Set.MapsTo (ch a) (ball 0 1) (closedBall (ch a 0) 3) := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm]
    calc ‖ch a q - ch a 0‖ ≤ ‖ch a q‖ + ‖ch a 0‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [h0 a]; linarith [hb a q hq]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd a) hmaps htu
  rw [dist_eq_norm, dist_zero_right] at hs
  have hs' : ‖ch a (t u) - ch a 0‖ ≤ 1 / 2 := by
    have := ht u hu
    linarith
  have aux_sym_8976 : 1 / 2 ≤ ‖ch a (t u)‖ := by
    have := norm_sub_norm_le (ch a 0) (ch a (t u))
    rw [h0 a, norm_sub_rev] at this
    linarith
  obtain ⟨l, hl⟩ := happ u hu a
  have aux_sym_8036 : aux_sym_5078 P d Q a u ≠ 0 := by
    intro h
    rw [h, smul_zero, zero_sub, norm_neg] at hl
    linarith
  obtain ⟨α, hα⟩ : ∃ α, aux_sym_5078 P d Q a u α ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_8036 (funext h)
  have hr := hrel a
  rw [Finset.sum_eq_single_of_mem α.1 α.2
    (fun b hb aux_sym_8036 => absurd (aux_eq_lem_5654 aux_sym_3336 d b hb α.1 α.2) aux_sym_8036)] at hr
  have hx : aux_decl_790 (x u) α.1 = 0 := (mul_eq_zero.1 hr).resolve_left hα
  unfold aux_decl_790 at hx
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hx
  obtain ⟨hxj, h_step_5462⟩ := pow_eq_zero_iff'.1 hj
  have h_step_34372 : j = aux_sym_3336 := by
    by_contra hne'
    have h_step_38509 := α.2
    simp only [finsetDef_62, Finset.mem_filter] at h_step_38509
    exact h_step_5462 (h_step_38509.2 j (by simp [a, hne']))
  subst h_step_34372
  simpa using hxj

theorem aux_sym_10209 {P : AuxStruct203 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : AuxStruct10 P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∀ w : ℕ, w ≤ 6 → ∀ δ : ℕ, 1 ≤ δ → ∃ C : ℝ, ∃ T1 : ℕ, ∀ (T : ℕ) (aux_sym_4990 : Finset ℂ)
      (x : ℂ → Fin 8 → ℤ), T1 ≤ T → AuxNs327 P S i k i' k' aux_sym_4990 x T → AuxNs343 (w + 2) δ (aux_sym_4990 : Set ℂ) x →
        (aux_sym_4990.card : ℝ) ≤ C * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
  classical
  intro w
  induction w with
  | zero =>
    intro _ δ hδ
    obtain ⟨aux_sym_2428, h_step_45135, hcov⟩ := AuxNs334 P (AuxNs78 S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    refine ⟨aux_sym_2428 * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2) * 3, 2, ?_⟩
    intro T aux_sym_4990 x hT h hst
    obtain ⟨Q, h_step_42869, h_step_21559, h_step_24317⟩ := aux_sym_359 hs h 2 δ le_rfl (by norm_num) hδ hst
    have aux_sym_10464 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    obtain ⟨m, W, hm, h_step_8070, hW⟩ := hcov (2 - 1) Q h_step_21559 h_step_42869 aux_sym_4990 T (1 / 8) (1 / 8) h.1 aux_sym_10464
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.2.2.2.2.2.2
    have hB : ∀ j, ((aux_sym_4990.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
      intro j
      rcases hW j with hc | hc
      · have hempty : aux_sym_4990.filter (fun u => u ∈ W j) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro u hu h_step_41661
          have h0 := eq_zero_of_mvpoly_complex_lem_11 P _ Q x u (fun J' => h_step_24317 J' u hu) _ hc ⟨h_step_41661, hu⟩
          have aux_sym_6395 := (h.2.1 u hu).1
          rw [h0] at aux_sym_6395
          simp [matrixDef_264, Matrix.det_fin_two] at aux_sym_6395
        rw [hempty]
        norm_num
      · exact hc
    have hcard := card_le_of_finset_lem_51 aux_sym_4990 m W h_step_8070 3 hB
    have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
    have aux_sym_5417 : Real.log (T / (1 / 8)) ^ 2 ≤ 16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε) := by
      have aux_sym_8291 : (T : ℝ) / (1 / 8) = 8 * T := by ring
      have h4 : Real.log ((T : ℝ) ^ 4) = 4 * Real.log T := by
        rw [Real.log_pow]; norm_num
      have h_step_21241 : Real.log (T / (1 / 8)) ≤ 4 * Real.log T := by
        rw [← h4, aux_sym_8291]
        apply Real.log_le_log (by positivity)
        have h_step_37326 : (8 : ℝ) ≤ (T : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) aux_sym_10464 3
          norm_num at this
          linarith
        have h_step_53731 : (T : ℝ) ^ 4 = T * T ^ 3 := by ring
        nlinarith
      have h0 : 0 ≤ Real.log (T / (1 / 8)) := Real.log_nonneg (by rw [aux_sym_8291]; linarith)
      have := aux_sym_469 T (3 * ε) aux_sym_9572 (by positivity)
      nlinarith
    calc (aux_sym_4990.card : ℝ) ≤ m * 3 := hcard
      _ ≤ (aux_sym_2428 * (1 / 8 : ℝ)⁻¹ ^ 2 * Real.log (T / (1 / 8)) ^ 2) * 3 :=
          mul_le_mul_of_nonneg_right hm (by norm_num)
      _ ≤ (aux_sym_2428 * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε))) * 3 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left aux_sym_5417 (mul_nonneg h_step_45135 (by positivity))
      _ = _ := by rw [Nat.cast_zero, zero_add, mul_one]; ring
  | succ w ih =>
    intro hw δ hδ
    have aux_sym_1538 : 1 ≤ 8 * (2 ^ 39 * δ ^ 8) := by
      have : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
      have : 1 ≤ 2 ^ 39 := Nat.one_le_two_pow
      nlinarith
    obtain ⟨h_step_16186, h_step_36804, aux_sym_8380, h_step_41152⟩ := aux_sym_1422.H.aux_lem_936 (8 * (2 ^ 39 * δ ^ 8))
      (Finset.Nat.antidiagonalTuple 8 (8 * (2 ^ 39 * δ ^ 8))).card ε aux_sym_1538 hε
    have hD1 : 1 ≤ auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε := by
      have hh : 1 ≤ auxDef_11217 ε := by
        unfold auxDef_11217
        exact Nat.one_le_iff_ne_zero.2 (by
          have : 0 < 16 / ε := by positivity
          exact (Nat.ceil_pos.2 this).ne')
      have hp : 1 ≤ (8 * (2 ^ 39 * δ ^ 8)) ^ 8 := Nat.one_le_pow _ _ aux_sym_1538
      have h2 : 2 ≤ 2 ^ 26 * (8 * (2 ^ 39 * δ ^ 8)) ^ 8 * auxDef_11217 ε := by
        have : 2 ≤ 2 ^ 26 := by norm_num
        calc 2 ≤ 2 ^ 26 * 1 * 1 := by norm_num
          _ ≤ _ := by gcongr
      unfold auxDef_8821 auxDef_11900
      omega
    obtain ⟨C', h_step_12128, h_step_11902⟩ := ih (by omega) (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε) hD1
    obtain ⟨aux_sym_2428, h_step_45135, hcov⟩ := AuxNs334 P (AuxNs78 S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    have h_step_53667 : 0 < min h_step_16186 (1 / 2) := lt_min h_step_36804 (by norm_num)
    refine ⟨aux_sym_2428 * (4 / (min h_step_16186 (1 / 2)) ^ 2) *
      ((2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|),
      max (max aux_sym_8380 h_step_12128) 2, ?_⟩
    intro T aux_sym_4990 x hT h hst
    have aux_sym_4786 : aux_sym_8380 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have h_step_50869 : h_step_12128 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have aux_sym_10464 : 2 ≤ T := le_trans (le_max_right _ _) hT
    have h_step_19766 : (2 : ℝ) ≤ T := by exact_mod_cast aux_sym_10464
    have h_step_41466 : (0 : ℝ) < T := by linarith
    obtain ⟨Q, h_step_42869, h_step_21559, h_step_24317⟩ := aux_sym_359 hs h (w + 1 + 2) δ (by omega) (by omega) hδ hst
    have h_step_15519 := Real.rpow_pos_of_pos h_step_41466 (-ε)
    have h_step_33029 : (T : ℝ) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hr0 : 0 < min h_step_16186 (1 / 2) * (T : ℝ) ^ (-ε) / 2 := by positivity
    have h_step_45546 : min h_step_16186 (1 / 2) * (T : ℝ) ^ (-ε) / 2 ≤ 1 / 4 := by
      have := min_le_right h_step_16186 (1 / 2 : ℝ)
      nlinarith
    have h_step_25833 : 0 < (T : ℝ) ^ (-(2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) :=
      Real.rpow_pos_of_pos h_step_41466 _
    have h_step_52513 : (T : ℝ) ^ (-(2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ 1 / 4 := by
      have h1 : (T : ℝ) ^ (-(2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ (T : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (0 : ℝ) ≤ (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) := Nat.cast_nonneg _
          linarith)
      have h2 : (T : ℝ) ^ (-(2 : ℝ)) = 1 / (T : ℝ) ^ 2 := by
        rw [Real.rpow_neg h_step_41466.le, Real.rpow_two, one_div]
      have h3 : 1 / (T : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ 1 / 4 := h3
    obtain ⟨m, W, hm, h_step_8070, hW⟩ := hcov (w + 1 + 2 - 1) Q h_step_21559 h_step_42869 aux_sym_4990 T
      (min h_step_16186 (1 / 2) * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
      h.1 h_step_19766 hr0 h_step_45546 h_step_25833 h_step_52513 h.2.2.2.2.2.2
    have hA1 : (1 : ℝ) ≤ (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hB : ∀ j, ((aux_sym_4990.filter (fun u => u ∈ W j)).card : ℝ) ≤
        (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      intro j
      rcases hW j with hc | hc
      · have hUs : ((aux_sym_4990.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) ⊆ W j ∩ aux_sym_4990 := by
          intro u hu
          have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
          exact ⟨hu'.2, hu'.1⟩
        have hc' := aux_sym_1422.A.aux_lem_4479 _ _ (aux_sym_5078 P (8 * (2 ^ 39 * δ ^ 8)) Q)
          (min h_step_16186 (1 / 2) * (T : ℝ) ^ (-ε) / 2) (h_step_16186 * (T : ℝ) ^ (-ε) / 2)
          ((T : ℝ) ^ (-(2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
          ((T : ℝ) ^ (-(2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) _ _
          (by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) h_step_15519.le)
          le_rfl hUs hc
        obtain ⟨t, ch, h_step_19795⟩ := (iff_of_complex_lem_125 _ _ _ _).1 hc'
        have hrel : auxDef_7513 (w + 1 + 2) (8 * (2 ^ 39 * δ ^ 8)) (aux_sym_5078 P (8 * (2 ^ 39 * δ ^ 8)) Q) x
            ((aux_sym_4990.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) := by
          intro J' u hu
          have hu' : u ∈ aux_sym_4990 := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1
          exact (Finset.sum_coe_sort (finsetDef_62 J'.1 (8 * (2 ^ 39 * δ ^ 8)))
            (fun α => MvPolynomial.eval (fun s : AuxNs78 S i k i' k' => P.β u s) (Q J' α) *
              aux_decl_790 (x u) α)).trans (h_step_24317 J' u hu')
        have hxb : ∀ u ∈ ((aux_sym_4990.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ), ∀ j',
            |(x u j' : ℝ)| ≤ (T : ℝ) :=
          fun u hu j' => h.2.2.2.2.2.1 u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1 j'
        have h_step_40882 := h_step_41152 (w + 1 + 2) x T _ (aux_sym_5078 P (8 * (2 ^ 39 * δ ^ 8)) Q) t ch (by omega)
          (by omega) (fun J' => finset_card_le_lem_64 J'.1 _) aux_sym_4786 hxb hrel h_step_19795
        have h_step_49187 := h_step_11902 T (aux_sym_4990.filter (fun u => u ∈ W j)) x h_step_50869
          (of_complex_finset_lem_13 h (Finset.filter_subset _ _)) h_step_40882
        calc _ ≤ C' * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := h_step_49187
          _ ≤ |C'| * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith
      · calc _ ≤ 3 := hc
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith [abs_nonneg C']
    have hcard := card_le_of_finset_lem_51 aux_sym_4990 m W h_step_8070 _ hB
    have hte := Real.rpow_pos_of_pos h_step_41466 ε
    have aux_sym_4352 : (min h_step_16186 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 =
        4 / (min h_step_16186 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε) := by
      have ht : (T : ℝ) ^ (-ε) = ((T : ℝ) ^ ε)⁻¹ := Real.rpow_neg h_step_41466.le ε
      have aux_sym_4050 : (T : ℝ) ^ (2 * ε) = ((T : ℝ) ^ ε) ^ 2 := by
        rw [show 2 * ε = ε * 2 by ring, Real.rpow_mul h_step_41466.le, Real.rpow_two]
      rw [ht, aux_sym_4050]
      have h1 : min h_step_16186 (1 / 2) ≠ 0 := h_step_53667.ne'
      have h2 : (T : ℝ) ^ ε ≠ 0 := hte.ne'
      field_simp
      ring
    have aux_sym_5417 : Real.log (T / (T : ℝ) ^ (-(2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) =
        (2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) * Real.log T := by
      rw [Real.log_div h_step_41466.ne' h_step_25833.ne', Real.log_rpow h_step_41466]
      ring
    have hls := aux_sym_469 T ε (by linarith) hε
    have aux_sym_4200 : (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) =
        (T : ℝ) ^ (3 * ε * (((w + 1 : ℕ) : ℝ) + 1)) := by
      rw [← Real.rpow_add h_step_41466, ← Real.rpow_add h_step_41466]
      congr 1
      push_cast
      ring
    have h_step_37854 : 0 ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      have := abs_nonneg C'
      positivity
    calc (aux_sym_4990.card : ℝ) ≤ m * ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := hcard
      _ ≤ (aux_sym_2428 * (min h_step_16186 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 *
            Real.log (T / (T : ℝ) ^ (-(2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hm h_step_37854
      _ = aux_sym_2428 * (4 / (min h_step_16186 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * Real.log T ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          rw [aux_sym_4352, aux_sym_5417]; ring
      _ ≤ aux_sym_2428 * (4 / (min h_step_16186 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * ((2 / ε) ^ 2 * (T : ℝ) ^ ε)) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          apply mul_le_mul_of_nonneg_right _ h_step_37854
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg h_step_45135 (by positivity))
          exact mul_le_mul_of_nonneg_left hls (by positivity)
      _ = (aux_sym_2428 * (4 / (min h_step_16186 (1 / 2)) ^ 2) *
            ((2 * (auxDef_8821 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|)) *
            ((T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by ring
      _ = _ := by rw [aux_sym_4200]

end

end aux_sym_1422.H.AuxNs602
