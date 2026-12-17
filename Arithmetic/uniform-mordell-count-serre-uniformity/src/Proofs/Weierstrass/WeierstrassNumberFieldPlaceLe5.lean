module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix34
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldNeZero3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 WeierstrassIntermediateFieldNs6 IsDedekindDomain NumberField Real Module
open scoped Classical

private theorem le_of_number_field_alg_hom_lem_2 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ)
    (hp : 13 ≤ p) (x y : F) (L : Type) [Field L] [NumberField L] [Algebra F L] (r : Fin 2 → L)
    (hr : ∀ i, r i ≠ 0) (hx : algebraMap F L x = r 0 + r 1) (hy : algebraMap F L y = r 0 * r 1)
    (hloc : ∀ (P : HeightOneSpectrum (𝓞 L)) (i : Fin 2),
        (0 ≤ aux_sym_7900 P (algebraMap F L (aux_sym_4971 W)) → aux_sym_7900 P (r i) ≤ 12 * (p - 1) * aux_sym_7900 P (6 : L)) ∧
        (aux_sym_7900 P (algebraMap F L (aux_sym_4971 W)) < 0 →
          aux_sym_7900 P (r i) ≤ (p - 1) * aux_sym_7900 P (algebraMap F L (aux_sym_4971 W)) ∨
          p * aux_sym_7900 P (r i) = -(p - 1) * aux_sym_7900 P (algebraMap F L (aux_sym_4971 W))))
    (h1 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (aux_sym_4971 W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (h2 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (aux_sym_4971 W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * aux_sym_7900 w (aux_sym_4971 W) ≤ 12 * aux_sym_7900 w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (w : HeightOneSpectrum (𝓞 F)) :
    aux_sym_7900 w y + ((p : ℤ) - 2) * max 0 (-aux_sym_7900 w (aux_sym_4971 W)) ≤
      24 * p * aux_sym_7900 w ((6 : ℕ) : F) + aux_sym_7900 w (p : F) := by
  obtain ⟨P, e, he, h_step_5868⟩ := of_number_field_lem_8 (L := L) w
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have hpz : (13 : ℤ) ≤ p := by exact_mod_cast hp
  have h_step_7548 : (0 : ℤ) < e := by exact_mod_cast he
  have aux_sym_10106 : 0 ≤ aux_sym_7900 w ((6 : ℕ) : F) := aux_le_lem_1106 w 6
  have hpo : 0 ≤ aux_sym_7900 w (p : F) := aux_le_lem_1106 w p
  set O := aux_sym_7900 w (aux_sym_4971 W) with hO
  set a := aux_sym_7900 P (r 0) with ha
  set b := aux_sym_7900 P (r 1) with hb
  have hab : (e : ℤ) * aux_sym_7900 w y = a + b := by
    rw [← (h_step_5868 y).2, hy, aux_eq_lem_4329 P (hr 0) (hr 1)]
  have h_step_2478 : aux_sym_7900 P (algebraMap F L (aux_sym_4971 W)) = e * O := (h_step_5868 _).2
  have h_step_19144 : aux_sym_7900 P (6 : L) = e * aux_sym_7900 w ((6 : ℕ) : F) := by
    rw [← (h_step_5868 _).2, map_natCast]
    norm_num
  rcases le_or_gt 0 O with h_step_6769 | h_step_6769
  · have hj0 : 0 ≤ aux_sym_7900 P (algebraMap F L (aux_sym_4971 W)) := by rw [h_step_2478]; positivity
    have ha' := (hloc P 0).1 hj0
    have hb' := (hloc P 1).1 hj0
    rw [h_step_19144, ← ha] at ha'
    rw [h_step_19144, ← hb] at hb'
    have hm : max 0 (-O) = 0 := max_eq_left (by linarith)
    rw [hm, mul_zero, add_zero]
    have key : (e : ℤ) * aux_sym_7900 w y ≤ e * (24 * (p - 1) * aux_sym_7900 w ((6 : ℕ) : F)) := by
      rw [hab]; nlinarith
    have := le_of_mul_le_mul_left key h_step_7548
    nlinarith
  · have h_step_3567 : aux_sym_7900 P (algebraMap F L (aux_sym_4971 W)) < 0 := by
      rw [h_step_2478]; exact mul_neg_of_pos_of_neg h_step_7548 h_step_6769
    have ha' := (hloc P 0).2 h_step_3567
    have hb' := (hloc P 1).2 h_step_3567
    rw [h_step_2478, ← ha] at ha'
    rw [h_step_2478, ← hb] at hb'
    set E := (e : ℤ) * O with hE
    have hm : max 0 (-O) = -O := max_eq_right (by linarith)
    rw [hm]
    have h_step_32639 : (e : ℤ) * O < 0 := mul_neg_of_pos_of_neg h_step_7548 h_step_6769
    have h_step_41736 : (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        w.valuation F x < 1 ∧ w.valuation F y < 1 := by
      rintro ⟨h0, h_step_48525⟩
      have hpa : 0 < a := by nlinarith
      have hpb : 0 < b := by nlinarith
      have v0 := (aux_iff_lem_1546 P (hr 0)).1 hpa
      have v1 := (aux_iff_lem_1546 P (hr 1)).1 hpb
      refine ⟨?_, ?_⟩
      · have hxv : P.valuation L (algebraMap F L x) < 1 := by
          rw [hx]; exact Valuation.map_add_lt _ v0 v1
        rw [(h_step_5868 x).1] at hxv
        exact (pow_lt_one_iff he.ne').mp hxv
      · have : 0 < aux_sym_7900 w y := by
          have : 0 < (e : ℤ) * aux_sym_7900 w y := by rw [hab]; linarith
          exact pos_of_mul_pos_right this h_step_7548.le
        exact (aux_iff_lem_1546 w hy0).1 this
    have h_step_9721 : 1 < w.valuation F (aux_sym_4971 W) := (aux_iff_lem_819 w _).1 h_step_6769
    have canon : ¬ (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        aux_sym_7900 w y + (p - 2) * -O ≤ 24 * p * aux_sym_7900 w ((6 : ℕ) : F) + aux_sym_7900 w (p : F) := by
      intro hnot
      have key : (p : ℤ) * (e * aux_sym_7900 w y) ≤ p * ((p - 2) * (e * O)) := by
        rw [hab]
        have hp0 : (0 : ℤ) ≤ p := by linarith
        rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
        · have s : a + b ≤ (p - 2) * E := by nlinarith
          exact mul_le_mul_of_nonneg_left s hp0
        · nlinarith [mul_le_mul_of_nonneg_left ha' hp0]
        · nlinarith [mul_le_mul_of_nonneg_left hb' hp0]
        · exact absurd ⟨ha', hb'⟩ hnot
      have aux_sym_5555 := le_of_mul_le_mul_left key (by linarith)
      have aux_sym_3657 : (e : ℤ) * aux_sym_7900 w y ≤ e * ((p - 2) * O) := by linarith
      have := le_of_mul_le_mul_left aux_sym_3657 h_step_7548
      nlinarith
    rcases (aux_sym_5099 w p).lt_or_eq with aux_sym_6589 | aux_sym_6589
    · rcases h2 w h_step_9721 aux_sym_6589 with h_step_26621 | hnc
      ·
        have aux_sym_5702 : a ≤ -(e * O) := by
          rcases ha' with ha' | ha'
          · nlinarith
          · nlinarith
        have aux_sym_1352 : b ≤ -(e * O) := by
          rcases hb' with hb' | hb'
          · nlinarith
          · nlinarith
        have aux_sym_3657 : (e : ℤ) * aux_sym_7900 w y ≤ e * (-2 * O) := by rw [hab]; linarith
        have aux_sym_9236 := le_of_mul_le_mul_left aux_sym_3657 h_step_7548
        have aux_sym_4183 : 12 * ((p : ℤ) * -O) ≤ 12 * aux_sym_7900 w (p : F) := by nlinarith
        nlinarith
      · exact canon (fun h => hnc (h_step_41736 h))
    · exact canon (fun h => h1 w h_step_9721 aux_sym_6589 (h_step_41736 h))
private theorem norm_log_le_of_ring_hom_lem_3 {F : Type} [Field F] (p : ℕ) (j x y : F)
    (hy : y ≠ 0)
    (φ : F →+* ℂ)
    (h3 : ∀ r : ℂ, r ^ 2 - φ x * r + φ y = 0 → -log (max 1 ‖φ j‖) - 24 * log p - 1000 ≤ log ‖r‖)
    (h4 : log (max 1 ‖φ j‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ j‖) - 10) ≤ log ‖r‖ + 20 * log p) :
    ((p : ℝ) - 2) * log (max 1 ‖φ j‖) - (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000) ≤
      log ‖φ y‖ := by
  have aux_sym_5952 : 0 ≤ log (max 1 ‖φ j‖) := Real.log_nonneg (le_max_left _ _)
  have hL : 0 ≤ log (p : ℝ) := Real.log_natCast_nonneg p
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hB : 0 ≤ 8 * (p : ℝ) * log p ^ 20 := by positivity
  have h_step_9063 : φ y ≠ 0 := (map_ne_zero φ).2 hy
  have split : ∀ s : ℂ, s ^ 2 - φ x * s + φ y = 0 →
      log ‖φ y‖ = log ‖s‖ + log ‖φ x - s‖ ∧ (φ x - s) ^ 2 - φ x * (φ x - s) + φ y = 0 := by
    intro s hs
    have e1 : φ y = s * (φ x - s) := by linear_combination hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e1
      exact h_step_9063 e1
    have hs1 : φ x - s ≠ 0 := by
      intro h
      rw [h, mul_zero] at e1
      exact h_step_9063 e1
    refine ⟨?_, by linear_combination hs⟩
    rw [e1, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hs0) (norm_ne_zero_iff.2 hs1)]
  rcases h4 with h_step_41736 | ⟨s, hs, h_step_34892⟩
  · obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 - φ x * s + φ y = 0 := by
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) (-φ x) (φ y))
      obtain ⟨s, hs⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨d, hd⟩
      exact ⟨s, by linear_combination hs⟩
    obtain ⟨e, hs'⟩ := split s hs
    have a1 := h3 s hs
    have a2 := h3 _ hs'
    have : (p : ℝ) * log (max 1 ‖φ j‖) ≤ p * (8 * log p ^ 20) :=
      mul_le_mul_of_nonneg_left h_step_41736 hp0
    nlinarith
  · obtain ⟨e, hs'⟩ := split s hs
    have a2 := h3 _ hs'
    nlinarith

private theorem log_eq_lem_29 {t : ℝ} (ht : 0 ≤ t) : log (max 1 t) = log⁺ t := by
  rcases le_total t 1 with h | h
  · rw [max_eq_left h, Real.log_one, Real.posLog, max_eq_left (Real.log_nonpos ht h)]
  · rw [max_eq_right h, Real.posLog, max_eq_right (Real.log_nonneg h)]

private theorem eq_of_place_lem_76 {F : Type} [Field F] (v : InfinitePlace F)
    (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem finrank_ideal_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : n ≠ 0) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 F), (aux_sym_7900 w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank ℚ F * log n := by
  rw [← place_ideal_of_number_field_lem (by exact_mod_cast hn : (n : F) ≠ 0)]
  simp_rw [eq_of_place_lem_76]
  rw [← Finset.sum_mul, place_finrank_eq_of_number_field_lem]

private theorem finrank_log_le_of_number_field_lem {F : Type} [Field F] [NumberField F] (j y : F) (hy : y ≠ 0)
    (c' k : ℤ)
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (B : ℝ)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 F),
      aux_sym_7900 w y + c' * max 0 (-aux_sym_7900 w j) ≤ k * aux_sym_7900 w (m : F) + aux_sym_7900 w (n : F))
    (hinf : ∀ v : InfinitePlace F, (c' : ℝ) * log⁺ (v j) - B ≤ log (v y)) :
    (c' : ℝ) * Height.logHeight₁ j ≤ finrank ℚ F * (B + k * log m + log n) := by
  have aux_sym_6804 : ∀ w : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
    fun w => Real.log_natCast_nonneg _
  have fin := (((of_number_field_lem_83 y).union (of_number_field_lem_83 j)).union
    ((of_number_field_lem_83 (m : F)).union (of_number_field_lem_83 (n : F))))
  set S := fin.toFinset with hS
  have out : ∀ (z : F) (w : HeightOneSpectrum (𝓞 F)), z = y ∨ z = j ∨ z = (m : F) ∨ z = (n : F) →
      w ∉ S → aux_sym_7900 w z = 0 := by
    intro z w hz hw
    by_contra h
    apply hw
    rw [hS, Set.Finite.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have toS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ w ∉ S, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ S, f w := by
    intro f hf
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h
    exact hw (hf w h)
  have aux_sym_5223 := place_ideal_of_number_field_lem hy
  rw [toS _ (fun w hw => by rw [out y w (Or.inl rfl) hw]; simp)] at aux_sym_5223
  have em := finrank_ideal_of_number_field_lem_2 (F := F) hm
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inl rfl))) hw]; simp)] at em
  have en := finrank_ideal_of_number_field_lem_2 (F := F) hn
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inr rfl))) hw]; simp)] at en
  have aux_sym_8600 := place_ideal_eq_of_number_field_lem j
  rw [toS _ (fun w hw => by rw [out j w (Or.inr (Or.inl rfl)) hw]; simp)] at aux_sym_8600
  have hsum : ∑ w ∈ S, ((aux_sym_7900 w y + c' * max 0 (-aux_sym_7900 w j) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) ≤
      ∑ w ∈ S, ((k * aux_sym_7900 w (m : F) + aux_sym_7900 w (n : F) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) :=
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hfin w) (aux_sym_6804 w)
  have l1 : ∑ w ∈ S, ((aux_sym_7900 w y + c' * max 0 (-aux_sym_7900 w j) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      ∑ w ∈ S, (aux_sym_7900 w y : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        (c' : ℝ) * ∑ w ∈ S, ((max 0 (-aux_sym_7900 w j) : ℤ) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have r1 : ∑ w ∈ S, ((k * aux_sym_7900 w (m : F) + aux_sym_7900 w (n : F) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      (k : ℝ) * ∑ w ∈ S, (aux_sym_7900 w (m : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        ∑ w ∈ S, (aux_sym_7900 w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have h_step_42457 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  have aux_sym_1247 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) =
      (c' : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v j) - B * finrank ℚ F := by
    rw [← place_finrank_eq_of_number_field_lem, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [l1, r1, em, en] at hsum
  rw [aux_sym_1247] at h_step_42457
  rw [aux_sym_8600, mul_add]
  have eq : (k : ℝ) * (finrank ℚ F * log m) + finrank ℚ F * log n + B * finrank ℚ F =
      finrank ℚ F * (B + k * log m + log n) := by ring
  linarith

private theorem aux_le_lem_2116 {P L : ℝ} (hP : 100 ≤ P) (hL : 100 ≤ L) (hLP : L ≤ P) :
    8 * P * L ^ 20 + 10 * P + 48 * L + 2000 + 24 * P * log 6 + L ≤ (P - 2) * L ^ 21 := by
  have ht : 100 ≤ L ^ 20 := le_trans hL (le_self_pow₀ (by linarith) (by norm_num))
  have h_step_7659 : log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have f1 : P * log 6 ≤ P * 5 := mul_le_mul_of_nonneg_left h_step_7659 (by linarith)
  have f2 : P * 100 ≤ P * L ^ 20 := mul_le_mul_of_nonneg_left ht (by linarith)
  have aux_sym_2616 : (P - 2) * 100 * L ^ 20 ≤ (P - 2) * L * L ^ 20 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by linarith)) (by positivity)
  have aux_sym_9157 : 0 ≤ L ^ 20 * (90 * P - 200) := mul_nonneg (by positivity) (by linarith)
  have aux_sym_2964 : L ^ 21 = L * L ^ 20 := by ring
  rw [aux_sym_2964]
  nlinarith

private def auxDef_9605 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem aux_eq_lem_6571 : auxDef_5059 = auxDef_9605 160 := rfl

private theorem aux_le_lem_8452 (k : ℕ) (hk : 8 ≤ k) : 2 ^ 200 ≤ auxDef_9605 k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private theorem aux_le_lem_673 {p : ℕ} (hp : auxDef_5059 ≤ p) :
    2 ^ 200 ≤ p ∧ (100 : ℝ) ≤ log p := by
  have h0 : 2 ^ 200 ≤ auxDef_5059 :=
    aux_eq_lem_6571 ▸ aux_le_lem_8452 160 (by norm_num)
  have h1 : 2 ^ 200 ≤ p := le_trans h0 hp
  refine ⟨h1, ?_⟩
  have h2 : (2 : ℝ) ^ 200 ≤ p := by exact_mod_cast h1
  have h3 : Real.exp 100 ≤ 2 ^ 200 := by
    have e : Real.exp 100 = Real.exp 1 ^ 100 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp 1 ^ 100 ≤ (3 : ℝ) ^ 100 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 100
      _ ≤ 2 ^ 200 := by norm_num
  calc (100 : ℝ) = log (Real.exp 100) := (Real.log_exp 100).symm
    _ ≤ log p := Real.log_le_log (Real.exp_pos 100) (h3.trans h2)

theorem aux_lem_17003 : auxDef_11530 := by
  intro hloc F _ _ W p T x y hΔ hp hpc h_step_3546 hxy h1 h2 h3 h4
  obtain ⟨h_step_9178, hL⟩ := aux_le_lem_673 hpc
  have h_step_39048 : 13 ≤ p := le_trans (by norm_num) h_step_9178
  have hP : (100 : ℝ) ≤ p := by
    have : (100 : ℕ) ≤ p := le_trans (by norm_num) h_step_9178
    exact_mod_cast this
  refine of_weierstrass_number_field_lem_13 W p T x y hΔ hp (by omega) h_step_3546.1 hxy hloc _ ?_
  intro L _ _ _ r hr hx hy hlr
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have key := finrank_log_le_of_number_field_lem (aux_sym_4971 W) y hy0 ((p : ℤ) - 2) (24 * p) 6 p (by norm_num)
    hp.ne_zero (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000)
    (fun w => le_of_number_field_alg_hom_lem_2 W p h_step_39048 x y L r hr hx hy hlr h1 h2 w)
    (fun v => by
      have := norm_log_le_of_ring_hom_lem_3 p (aux_sym_4971 W) x y hy0 v.embedding (h3 v.embedding) (h4 v.embedding)
      rw [log_eq_lem_29 (norm_nonneg _), InfinitePlace.norm_embedding_eq,
        InfinitePlace.norm_embedding_eq] at this
      push_cast
      exact this)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLP : log (p : ℝ) ≤ p := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < p)
    linarith
  have num := aux_le_lem_2116 hP hL hLP
  unfold ht
  rw [div_le_iff₀ hd]
  push_cast at key
  have hc : (0 : ℝ) < p - 2 := by linarith
  have : ((p : ℝ) - 2) * Height.logHeight₁ (aux_sym_4971 W) ≤
      ((p : ℝ) - 2) * (log p ^ 21 * finrank ℚ F) := by
    nlinarith
  exact le_of_mul_le_mul_left this hc

end AuxNs3019
