module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceValuationEq10

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module AuxNs3019.NumberFieldPlaceNs20

section AuxStruct209

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem eq_of_weierstrass_lem_87 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    aux_sym_4971 W - 1728 = W.c₆ ^ 2 / W.Δ := by
  rw [aux_sym_4971, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
  linear_combination -W.c_relation

private theorem log_le_lem_279 {p : ℕ} (h5 : 5 ≤ p) :
    log 6 ≤ 2 * log p ∧ log 1728 ≤ 5 * log p ∧ log 2 ≤ log p ∧ 0 ≤ log p := by
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨?_, ?_, ?_, Real.log_nonneg (by linarith)⟩
  · have h := Real.log_le_log (by norm_num) (show (6 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · have h_step_5302 : (5 : ℝ) ^ 5 ≤ (p : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hp 5
    have h := Real.log_le_log (by norm_num) (show (1728 : ℝ) ≤ (p : ℝ) ^ 5 by linarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · exact Real.log_le_log (by norm_num) (by linarith)

private theorem log_le_of_weierstrass_prime_lem (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (h_step_8279 : W.c₄ ≠ 0)
    (h_step_46974 : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p) :
    finrankIdealLogDef_6 (aux_sym_4971 W / 1728) ≤ 5 / 6 * ht (aux_sym_4971 W) + finrankIdealLogDef_4 (aux_sym_4971 W) + weierstrassNumberFieldFinrankDef_26 W p 2 +
      weierstrassNumberFieldFinrankDef_26 W p 3 + 20 * log p := by
  classical
  have hj : aux_sym_4971 W ≠ 0 := div_ne_zero (pow_ne_zero 3 h_step_8279) hΔ
  have hj1 : aux_sym_4971 W - 1728 ≠ 0 := by
    rw [eq_of_weierstrass_lem_87 W hΔ]; exact div_ne_zero (pow_ne_zero 2 h_step_46974) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_step_14477 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : aux_sym_4971 W / 1728 ≠ 0 := div_ne_zero hj h1728
  have h_step_30431 : aux_sym_4971 W / 1728 - 1 = (aux_sym_4971 W - 1728) / 1728 := by field_simp
  have hx1 : aux_sym_4971 W / 1728 - 1 ≠ 0 := by rw [h_step_30431]; exact div_ne_zero hj1 h1728
  set T := finsetDef_122 (aux_sym_4971 W) ∪ finsetDef_122 (aux_sym_4971 W - 1728) ∪ finsetDef_122 (6 * p : F) ∪
    finsetDef_122 W.Δ ∪ finsetDef_122 (1728 : F) with hT
  have aux_sym_5924 : ∀ v, (aux_sym_7900 v (aux_sym_4971 W) ≠ 0 ∨ aux_sym_7900 v (aux_sym_4971 W - 1728) ≠ 0 ∨
      aux_sym_7900 v (6 * p : F) ≠ 0 ∨ aux_sym_7900 v W.Δ ≠ 0 ∨ aux_sym_7900 v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, aux_iff_lem_416 hj, aux_iff_lem_416 hj1,
      aux_iff_lem_416 h_step_14477, aux_iff_lem_416 hΔ, aux_iff_lem_416 h1728, ne_eq,
      aux_iff_lem_38 v hj, aux_iff_lem_38 v hj1, aux_iff_lem_38 v h_step_14477,
      aux_iff_lem_38 v hΔ, aux_iff_lem_38 v h1728]
    tauto
  have aux_sym_5577 : ∀ v, aux_sym_7900 v (aux_sym_4971 W) = 3 * aux_sym_7900 v W.c₄ - aux_sym_7900 v W.Δ := fun v => by
    rw [aux_sym_4971, aux_eq_lem_766 v (pow_ne_zero 3 h_step_8279) hΔ, aux_eq_lem_16337 v h_step_8279]; push_cast; ring
  have h_step_7391 : ∀ v, aux_sym_7900 v (aux_sym_4971 W - 1728) = 2 * aux_sym_7900 v W.c₆ - aux_sym_7900 v W.Δ := fun v => by
    rw [eq_of_weierstrass_lem_87 W hΔ, aux_eq_lem_766 v (pow_ne_zero 2 h_step_46974) hΔ, aux_eq_lem_16337 v h_step_46974]; push_cast; ring
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have h_step_17229 : ∀ v, 0 ≤ l v := fun v => (ideal_log_lt_lem_2 v).le
  have key : ∀ v ∈ T,
      (if v.valuation F (aux_sym_4971 W / 1728) ≠ 1 ∨ v.valuation F (aux_sym_4971 W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (aux_sym_4971 W) then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ aux_sym_7900 v (aux_sym_4971 W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ aux_sym_7900 v W.Δ
        then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ aux_sym_7900 v (aux_sym_4971 W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ aux_sym_7900 v W.Δ
        then l v else 0) +
      (1 / 3 * (max 0 (aux_sym_7900 v (aux_sym_4971 W) : ℝ) * l v) +
        1 / 2 * (max 0 (aux_sym_7900 v (aux_sym_4971 W - 1728) : ℝ) * l v)) := by
    intro v _
    have hl := h_step_17229 v
    have aux_sym_8537 : 0 ≤ 1 / 3 * (max 0 (aux_sym_7900 v (aux_sym_4971 W) : ℝ) * l v) +
        1 / 2 * (max 0 (aux_sym_7900 v (aux_sym_4971 W - 1728) : ℝ) * l v) := by positivity
    have fin : v.valuation F (aux_sym_4971 W / 1728) ≠ 1 ∨ v.valuation F (aux_sym_4971 W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (aux_sym_4971 W) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ aux_sym_7900 v (aux_sym_4971 W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ aux_sym_7900 v W.Δ) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ aux_sym_7900 v (aux_sym_4971 W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ aux_sym_7900 v W.Δ) →
        l v ≤ 1 / 3 * (max 0 (aux_sym_7900 v (aux_sym_4971 W) : ℝ) * l v) +
          1 / 2 * (max 0 (aux_sym_7900 v (aux_sym_4971 W - 1728) : ℝ) * l v) := by
      intro hN hA hB aux_sym_2752 aux_sym_2909
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have h_step_45832 : 0 ≤ aux_sym_7900 v (aux_sym_4971 W) := by
        rw [← aux_iff_lem_41 v hj]; exact not_lt.mp hB
      have h_step_35657 : ((2 : ℕ) : ℤ) ∣ aux_sym_7900 v W.Δ := by by_contra h; exact aux_sym_2752 ⟨hA', h_step_45832, h⟩
      have h_step_52532 : ((3 : ℕ) : ℤ) ∣ aux_sym_7900 v W.Δ := by by_contra h; exact aux_sym_2909 ⟨hA', h_step_45832, h⟩
      have aux_sym_10425 := (aux_iff_lem_38 v h_step_14477).mp hA'
      obtain ⟨h_step_18033, -⟩ := aux_eq_zero_lem_619 v hp.ne_zero aux_sym_10425
      have hs := aux_le_lem_7125 v hj h1728 hj1
      rw [h_step_18033] at hs
      have hN' : aux_sym_7900 v (aux_sym_4971 W) ≠ 0 ∨ aux_sym_7900 v (aux_sym_4971 W - 1728) ≠ 0 := by
        rw [ne_eq, aux_iff_lem_38 v hx, aux_eq_lem_766 v hj h1728, h_step_18033, ne_eq,
          aux_iff_lem_38 v hx1, h_step_30431, aux_eq_lem_766 v hj1 h1728, h_step_18033] at hN
        omega
      have aux_sym_10106 : (6 : ℤ) ≤ 2 * aux_sym_7900 v (aux_sym_4971 W) + 3 * aux_sym_7900 v (aux_sym_4971 W - 1728) := by
        have := aux_sym_5577 v; have := h_step_7391 v
        push_cast at h_step_35657 h_step_52532
        omega
      have h_step_24127 : (6 : ℝ) ≤ 2 * max 0 (aux_sym_7900 v (aux_sym_4971 W) : ℝ) +
          3 * max 0 (aux_sym_7900 v (aux_sym_4971 W - 1728) : ℝ) := by
        have m1 : (aux_sym_7900 v (aux_sym_4971 W) : ℝ) ≤ max 0 (aux_sym_7900 v (aux_sym_4971 W) : ℝ) := le_max_right _ _
        have aux_sym_1112 : (aux_sym_7900 v (aux_sym_4971 W - 1728) : ℝ) ≤ max 0 (aux_sym_7900 v (aux_sym_4971 W - 1728) : ℝ) :=
          le_max_right _ _
        have : (6 : ℝ) ≤ 2 * (aux_sym_7900 v (aux_sym_4971 W) : ℝ) + 3 * (aux_sym_7900 v (aux_sym_4971 W - 1728) : ℝ) := by
          exact_mod_cast aux_sym_10106
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h_step_24127 hl]
    split_ifs <;> first
      | linarith
      | linarith [fin (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption)]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_1581 : finrankIdealLogDef_6 (aux_sym_4971 W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (aux_sym_4971 W / 1728) ≠ 1 ∨ v.valuation F (aux_sym_4971 W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [finrankIdealLogDef_6, div_mul_cancel₀ _ hd.ne']
    refine ideal_log_mem_of_finset_lem_2 _ T fun v h => aux_sym_5924 v ?_
    rw [ne_eq, aux_iff_lem_38 v hx, aux_eq_lem_766 v hj h1728, ne_eq,
      aux_iff_lem_38 v hx1, h_step_30431, aux_eq_lem_766 v hj1 h1728] at h
    omega
  have aux_sym_8803 : finrankIdealLogDef_4 (aux_sym_4971 W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (aux_sym_4971 W) then l v else 0) := by
    rw [finrankIdealLogDef_4, div_mul_cancel₀ _ hd.ne']
    refine ideal_log_mem_of_finset_lem_2 _ T fun v h => aux_sym_5924 v (Or.inl ?_)
    rw [aux_iff_lem_1389 v hj] at h; omega
  have aux_sym_4639 : ∀ e : ℕ, 0 < e → weierstrassNumberFieldFinrankDef_26 W p e * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ aux_sym_7900 v (aux_sym_4971 W) ∧ ¬ (e : ℤ) ∣ aux_sym_7900 v W.Δ
        then l v else 0) := by
    intro e _
    rw [weierstrassNumberFieldFinrankDef_26, div_mul_cancel₀ _ hd.ne']
    refine ideal_log_mem_of_finset_lem_2 _ T fun v h => aux_sym_5924 v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
  have aux_sym_10768 : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := finrank_ideal_le_of_finset_lem h_step_14477 T fun v h => aux_sym_5924 v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, aux_iff_lem_38 v h_step_14477] at h))))
    have h_step_15312 : ht (6 * p : F) = log (6 * p) := by
      have := aux_lem_21960 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [h_step_15312] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, aux_iff_lem_38 v h_step_14477] at h
      have := aux_le_lem_1106 v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (aux_sym_7900 v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ aux_sym_7900 v (6 * p : F)))
      have := h_step_17229 v; nlinarith
    · have := h_step_17229 v; positivity
  have h_step_29777 := finrank_ideal_le_of_finset_lem hj T fun v h => aux_sym_5924 v (Or.inl
    (by rwa [ne_eq, aux_iff_lem_38 v hj] at h))
  have h_step_52034 := finrank_ideal_le_of_finset_lem hj1 T fun v h => aux_sym_5924 v (Or.inr (Or.inl
    (by rwa [ne_eq, aux_iff_lem_38 v hj1] at h)))
  have hsub := log_le_lem_657 (aux_sym_4971 W) (1728 : F)
  have h_step_31307 : ht (1728 : F) = log 1728 := by
    have := aux_lem_21960 (K := F) 1728 (by norm_num); push_cast at this; exact this
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← aux_sym_1581, ← aux_sym_8803, ← aux_sym_4639 2 (by norm_num), ← aux_sym_4639 3 (by norm_num)] at hsum
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := log_le_lem_279 h5
  have h_step_37046 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := aux_sym_6339 (aux_sym_4971 W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, aux_sym_10768, h_step_29777, h_step_52034, hsub, h_step_31307]


end AuxStruct209

section Theta

variable {F : Type} [Field F] [NumberField F]

private theorem log_le_of_weierstrass_prime_lem_2 (W : WeierstrassCurve F) (p k : ℕ) (hk : k = 2 ∨ k = 10)
    (hΔ : W.Δ ≠ 0) (h_step_8279 : W.c₄ ≠ 0) (h_step_46974 : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hθ : weierstrassNumberFieldRingHomDef_6 W p k) :
    finrankIdealLogDef_6 (aux_sym_4971 W / 1728) ≤ 23 / 24 * ht (aux_sym_4971 W) + finrankIdealLogDef_4 (aux_sym_4971 W) +
      (if k = 10 then weierstrassNumberFieldFinrankDef_26 W p 3 else 0) + 40 * log p := by
  classical
  obtain ⟨L, iL, h_step_21163, iA, y, hcyc, hy, hfin, h_step_4221⟩ := hθ
  have : Fact p.Prime := ⟨hp⟩
  have hj : aux_sym_4971 W ≠ 0 := div_ne_zero (pow_ne_zero 3 h_step_8279) hΔ
  have hj1 : aux_sym_4971 W - 1728 ≠ 0 := by
    rw [eq_of_weierstrass_lem_87 W hΔ]; exact div_ne_zero (pow_ne_zero 2 h_step_46974) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_step_14477 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : aux_sym_4971 W / 1728 ≠ 0 := div_ne_zero hj h1728
  have h_step_30431 : aux_sym_4971 W / 1728 - 1 = (aux_sym_4971 W - 1728) / 1728 := by field_simp
  have hx1 : aux_sym_4971 W / 1728 - 1 ≠ 0 := by rw [h_step_30431]; exact div_ne_zero hj1 h1728
  set T := finsetDef_122 (aux_sym_4971 W) ∪ finsetDef_122 (aux_sym_4971 W - 1728) ∪ finsetDef_122 (6 * p : F) ∪
    finsetDef_122 W.Δ ∪ finsetDef_122 (1728 : F) with hT
  have aux_sym_5924 : ∀ v, (aux_sym_7900 v (aux_sym_4971 W) ≠ 0 ∨ aux_sym_7900 v (aux_sym_4971 W - 1728) ≠ 0 ∨
      aux_sym_7900 v (6 * p : F) ≠ 0 ∨ aux_sym_7900 v W.Δ ≠ 0 ∨ aux_sym_7900 v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, aux_iff_lem_416 hj, aux_iff_lem_416 hj1,
      aux_iff_lem_416 h_step_14477, aux_iff_lem_416 hΔ, aux_iff_lem_416 h1728, ne_eq,
      aux_iff_lem_38 v hj, aux_iff_lem_38 v hj1, aux_iff_lem_38 v h_step_14477,
      aux_iff_lem_38 v hΔ, aux_iff_lem_38 v h1728]
    tauto
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have h_step_17229 : ∀ v, 0 ≤ l v := fun v => (ideal_log_lt_lem_2 v).le
  set E : HeightOneSpectrum (𝓞 F) → Prop := fun v => v.valuation F (6 * p : F) = 1 ∧
    0 ≤ aux_sym_7900 v (aux_sym_4971 W) ∧ (aux_sym_7900 v (aux_sym_4971 W) ≠ 0 ∨ aux_sym_7900 v (aux_sym_4971 W - 1728) ≠ 0) ∧
    (k = 10 → (3 : ℤ) ∣ aux_sym_7900 v W.Δ) with hE
  have key : ∀ v ∈ T,
      (if v.valuation F (aux_sym_4971 W / 1728) ≠ 1 ∨ v.valuation F (aux_sym_4971 W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (aux_sym_4971 W) then l v else 0) +
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ aux_sym_7900 v (aux_sym_4971 W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ aux_sym_7900 v W.Δ) then l v else 0) +
      (if E v then l v else 0) := by
    intro v _
    have hl' := h_step_17229 v
    have fin : v.valuation F (aux_sym_4971 W / 1728) ≠ 1 ∨ v.valuation F (aux_sym_4971 W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (aux_sym_4971 W) →
        ¬ (k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ aux_sym_7900 v (aux_sym_4971 W) ∧
          ¬ ((3 : ℕ) : ℤ) ∣ aux_sym_7900 v W.Δ)) → E v := by
      intro hN hA hB aux_sym_2909
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have h_step_45832 : 0 ≤ aux_sym_7900 v (aux_sym_4971 W) := by
        rw [← aux_iff_lem_41 v hj]; exact not_lt.mp hB
      have aux_sym_10425 := (aux_iff_lem_38 v h_step_14477).mp hA'
      obtain ⟨h_step_18033, -⟩ := aux_eq_zero_lem_619 v hp.ne_zero aux_sym_10425
      refine ⟨hA', h_step_45832, ?_, fun h_step_42554 => ?_⟩
      · rw [ne_eq, aux_iff_lem_38 v hx, aux_eq_lem_766 v hj h1728, h_step_18033, ne_eq,
          aux_iff_lem_38 v hx1, h_step_30431, aux_eq_lem_766 v hj1 h1728, h_step_18033] at hN
        omega
      · by_contra h3
        exact aux_sym_2909 ⟨h_step_42554, hA', h_step_45832, by exact_mod_cast h3⟩
    split_ifs <;> first
      | linarith
      | (exfalso; (expose_names; exact (by assumption : ¬ E v) (fin (by assumption)
          (by assumption) (by assumption) (by assumption))))
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_1581 : finrankIdealLogDef_6 (aux_sym_4971 W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (aux_sym_4971 W / 1728) ≠ 1 ∨ v.valuation F (aux_sym_4971 W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [finrankIdealLogDef_6, div_mul_cancel₀ _ hd.ne']
    refine ideal_log_mem_of_finset_lem_2 _ T fun v h => aux_sym_5924 v ?_
    rw [ne_eq, aux_iff_lem_38 v hx, aux_eq_lem_766 v hj h1728, ne_eq,
      aux_iff_lem_38 v hx1, h_step_30431, aux_eq_lem_766 v hj1 h1728] at h
    omega
  have aux_sym_8803 : finrankIdealLogDef_4 (aux_sym_4971 W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (aux_sym_4971 W) then l v else 0) := by
    rw [finrankIdealLogDef_4, div_mul_cancel₀ _ hd.ne']
    refine ideal_log_mem_of_finset_lem_2 _ T fun v h => aux_sym_5924 v (Or.inl ?_)
    rw [aux_iff_lem_1389 v hj] at h; omega
  have h_step_52829 : (if k = 10 then weierstrassNumberFieldFinrankDef_26 W p 3 else 0) * finrank ℚ F = ∑ v ∈ T,
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ aux_sym_7900 v (aux_sym_4971 W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ aux_sym_7900 v W.Δ) then l v else 0) := by
    by_cases h_step_42554 : k = 10
    · simp only [h_step_42554, true_and, ↓reduceIte]
      rw [weierstrassNumberFieldFinrankDef_26, div_mul_cancel₀ _ hd.ne']
      refine ideal_log_mem_of_finset_lem_2 _ T fun v h => aux_sym_5924 v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
    · simp [h_step_42554]
  have aux_sym_10768 : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := finrank_ideal_le_of_finset_lem h_step_14477 T fun v h => aux_sym_5924 v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, aux_iff_lem_38 v h_step_14477] at h))))
    have h_step_15312 : ht (6 * p : F) = log (6 * p) := by
      have := aux_lem_21960 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [h_step_15312] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, aux_iff_lem_38 v h_step_14477] at h
      have := aux_le_lem_1106 v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (aux_sym_7900 v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ aux_sym_7900 v (6 * p : F)))
      have := h_step_17229 v; nlinarith
    · have := h_step_17229 v; positivity
  set S := T.filter E with hS
  have hSp : ∀ v ∈ S, v.valuation F (p : F) = 1 := by
    intro v aux_sym_6589
    have aux_sym_10106 := (aux_iff_lem_38 v h_step_14477).mp (Finset.mem_filter.mp aux_sym_6589).2.1
    exact (aux_iff_lem_38 v hp0).mpr (aux_eq_zero_lem_619 v hp.ne_zero aux_sym_10106).2
  have h_step_23817 : ∑ w ∈ numberFieldAlgHomFinsetDef_2 L S, log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * ∑ v ∈ S, l v := by
    rw [sum_eq_of_finset_lem_72, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v aux_sym_6589 => finrank_ideal_mem_of_prime_lem (p := p) v (hSp v aux_sym_6589)
  have aux_sym_5952 : algebraMap F L (aux_sym_4971 W) = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    rw [aux_sym_4971, map_div₀, map_pow]
  have hJ1 : algebraMap F L (aux_sym_4971 W) - 1728 = algebraMap F L W.c₆ ^ 2 / algebraMap F L W.Δ := by
    rw [← map_ofNat (algebraMap F L) 1728, ← map_sub, eq_of_weierstrass_lem_87 W hΔ, map_div₀, map_pow]
  have h_step_9445 := sum_le_lem_220 (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y
    (algebraMap F L (aux_sym_4971 W)) k p hp hk ((map_ne_zero _).mpr hΔ) ((map_ne_zero _).mpr h_step_8279)
    ((map_ne_zero _).mpr h_step_46974) hy aux_sym_5952 hJ1 (fun w => hfin w) (fun σ => h_step_4221 σ)
    (numberFieldAlgHomFinsetDef_2 L S) (by
      intro w hw
      obtain ⟨v, aux_sym_6589, hwv⟩ := alg_hom_comap_iff_of_finset_lem.mp hw
      obtain ⟨-, h_step_54047⟩ := Finset.mem_filter.mp aux_sym_6589
      obtain ⟨h_step_30948, h_step_9721, h_step_49765, h_step_43041⟩ := h_step_54047
      have he := ne_zero_of_alg_hom_comap_lem v w hwv
      have aux_sym_7719 : (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) ≠ 0 := by exact_mod_cast he
      have aux_sym_8197 : (6 * p : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
      have e1 : algebraMap F L (aux_sym_4971 W) - 1728 = algebraMap F L (aux_sym_4971 W - 1728) := by
        rw [map_sub, map_ofNat]
      rw [aux_sym_8197, aux_sym_1832 v w hwv h_step_14477, (aux_iff_lem_38 v h_step_14477).mp h_step_30948, mul_zero,
        aux_sym_1832 v w hwv hj, e1, aux_sym_1832 v w hwv hj1,
        aux_sym_1832 v w hwv hΔ]
      refine ⟨rfl, mul_nonneg (by positivity) h_step_9721, ?_, fun h_step_42554 => dvd_mul_of_dvd_right (h_step_43041 h_step_42554) _⟩
      rcases h_step_49765 with h | h
      · exact Or.inl (mul_ne_zero aux_sym_7719 h)
      · exact Or.inr (mul_ne_zero aux_sym_7719 h))
  rw [h_step_23817, alg_hom_eq_of_number_field_lem_2, ← Module.finrank_mul_finrank ℚ F L] at h_step_9445
  have hn : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have h_step_53826 : ∑ v ∈ S, l v = ∑ v ∈ T, (if E v then l v else 0) := by
    rw [hS, Finset.sum_filter]
  have h_step_34900 : 24 * ∑ v ∈ T, (if E v then l v else 0) ≤
      finrank ℚ F * (23 * ht (aux_sym_4971 W) + 12 * (log 1728 + log 2) + 444 * log p) := by
    rw [← h_step_53826]
    push_cast at h_step_9445
    have := h_step_9445
    nlinarith [hn]
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  rw [← aux_sym_1581, ← aux_sym_8803, ← h_step_52829] at hsum
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := log_le_lem_279 h5
  have h_step_37046 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := aux_sym_6339 (aux_sym_4971 W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, aux_sym_10768, h_step_34900]

end Theta

theorem aux_lem_5605 : AuxNs599 := by
  intro F _ _ W p hΔ h_step_8279 h_step_46974 hp h5
  refine ⟨log_le_of_weierstrass_prime_lem W p hΔ h_step_8279 h_step_46974 hp h5, fun hθ => ?_, fun hθ => ?_⟩
  · have := log_le_of_weierstrass_prime_lem_2 W p 2 (Or.inl rfl) hΔ h_step_8279 h_step_46974 hp h5 hθ
    simpa using this
  · have := log_le_of_weierstrass_prime_lem_2 W p 10 (Or.inr rfl) hΔ h_step_8279 h_step_46974 hp h5 hθ
    simpa using this

end AuxNs3019
