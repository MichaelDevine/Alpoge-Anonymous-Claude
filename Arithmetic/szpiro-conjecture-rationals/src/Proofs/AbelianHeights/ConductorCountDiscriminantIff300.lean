module
public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma val_iff_lem_300 {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma val_eq_lem_304 {x : ℤ_[p]} {k : ℕ} (h : (p : ℤ_[p]) ^ k ∣ x)
    (h' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) : x.valuation = k := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h' (dvd_zero _)
  rw [val_iff_lem_300 hx] at h h'
  omega

private lemma zmod_prop_of_prime_lem_16 {c : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ c) : IsUnit c := by
  by_contra hc
  exact h ((PadicInt.norm_lt_one_iff_dvd c).mp (PadicInt.not_isUnit_iff.mp hc))

private lemma abelian_heights_prop_lem_570 (hp : 5 ≤ p) (a b : ℕ) :
    IsUnit ((2 : ℤ_[p]) ^ a * 3 ^ b) := by
  refine zmod_prop_of_prime_lem_16 fun h => ?_
  have h' : (p : ℤ_[p]) ^ 1 ∣ ((2 ^ a * 3 ^ b : ℤ) : ℤ_[p]) := by simpa using h
  rw [PadicInt.pow_p_dvd_int_iff, pow_one] at h'
  have hpr : p.Prime := Fact.out
  have hdvd : p ∣ 2 ^ a * 3 ^ b := by exact_mod_cast h'
  rcases hpr.dvd_mul.mp hdvd with h₂ | h₃
  · have := Nat.le_of_dvd two_pos (hpr.dvd_of_dvd_pow h₂)
    omega
  · have := Nat.le_of_dvd three_pos (hpr.dvd_of_dvd_pow h₃)
    omega

private lemma abelian_heights_prop_lem_202 (hp : 5 ≤ p) {c : ℤ_[p]} (a b : ℕ) (h : c = 2 ^ a * 3 ^ b) :
    IsUnit c :=
  h ▸ abelian_heights_prop_lem_570 hp a b

private lemma abelian_heights_dvd_lem_76 {x y : ℤ_[p]} {a b : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x)
    (hy : (p : ℤ_[p]) ^ b ∣ y) : (p : ℤ_[p]) ^ (a + b) ∣ x * y :=
  pow_add (p : ℤ_[p]) a b ▸ mul_dvd_mul hx hy

private lemma abelian_heights_dvd_lem_124 {x : ℤ_[p]} {a : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * a) ∣ x ^ m := by
  rw [mul_comm, pow_mul]
  exact pow_dvd_pow_of_dvd hx m

private lemma abelian_heights_le_lem_454 {x : ℤ_[p]} {a n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (hn : n ≤ a) :
    (p : ℤ_[p]) ^ n ∣ x :=
  (pow_dvd_pow _ hn).trans hx

private lemma abelian_heights_dvd_lem_10 {x y : ℤ_[p]} {n : ℕ} (hx : ¬ (p : ℤ_[p]) ^ n ∣ x)
    (hy : (p : ℤ_[p]) ^ n ∣ y) : ¬ (p : ℤ_[p]) ^ n ∣ x + y :=
  fun h => hx ((dvd_add_left hy).mp h)

private lemma val_eq_lem_384 {x y : ℤ_[p]} {k : ℕ} (hx : (p : ℤ_[p]) ^ k ∣ x)
    (hx' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) (hy : (p : ℤ_[p]) ^ (k + 1) ∣ y) :
    (x + y).valuation = k :=
  val_eq_lem_304 (dvd_add hx (abelian_heights_le_lem_454 hy k.le_succ)) (abelian_heights_dvd_lem_10 hx' hy)

private lemma abelian_heights_dvd_lem_70 {b c : ℤ_[p]} {j : ℕ} (hc : IsUnit c)
    (hb : (p : ℤ_[p]) ^ j ∣ b) (hb' : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ b) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * j) ∣ c * b ^ m ∧ ¬ (p : ℤ_[p]) ^ (m * j + 1) ∣ c * b ^ m := by
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  refine ⟨dvd_mul_of_dvd_right (abelian_heights_dvd_lem_124 hb m) c, ?_⟩
  rw [hc.dvd_mul_left, val_iff_lem_300 (pow_ne_zero m polynomial_rings_eq_lem_496), PadicInt.valuation_pow,
    val_eq_lem_304 hb hb']
  omega

section IsDiffOnDiffMatrixEventuallyPred

variable {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ n : ℕ}

private lemma abelian_heights_dvd_lem_208 (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆) (h₁ : n ≤ 2 * i₁)
    (h₂ : n ≤ i₂) : (p : ℤ_[p]) ^ n ∣ W.b₂ := by
  obtain ⟨ha₁, ha₂, -, -, -⟩ := h
  rw [b₂]
  exact dvd_add (abelian_heights_le_lem_454 (abelian_heights_dvd_lem_124 ha₁ 2) h₁)
    (dvd_mul_of_dvd_right (abelian_heights_le_lem_454 ha₂ h₂) 4)

private lemma abelian_heights_dvd_lem_136 (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆) (h₄ : n ≤ i₄)
    (h₁₃ : n ≤ i₁ + i₃) : (p : ℤ_[p]) ^ n ∣ W.b₄ := by
  obtain ⟨ha₁, -, ha₃, h_eq_zero_hyp_52, -⟩ := h
  rw [b₄]
  exact dvd_add (dvd_mul_of_dvd_right (abelian_heights_le_lem_454 h_eq_zero_hyp_52 h₄) 2)
    (abelian_heights_le_lem_454 (abelian_heights_dvd_lem_76 ha₁ ha₃) h₁₃)

private lemma abelian_heights_dvd_lem_144 (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆) (h₃ : n ≤ 2 * i₃)
    (h₆ : n ≤ i₆) : (p : ℤ_[p]) ^ n ∣ W.b₆ := by
  obtain ⟨-, -, ha₃, -, h_ne_zero_hyp_1466⟩ := h
  rw [b₆]
  exact dvd_add (abelian_heights_le_lem_454 (abelian_heights_dvd_lem_124 ha₃ 2) h₃)
    (dvd_mul_of_dvd_right (abelian_heights_le_lem_454 h_ne_zero_hyp_1466 h₆) 4)

private lemma abelian_heights_dvd_lem_128 (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆) (h_le_hyp_13976 : n ≤ 2 * i₁ + i₆)
    (h_le_hyp_5086 : n ≤ i₂ + i₆) (h_le_hyp_4268 : n ≤ i₁ + i₃ + i₄) (h₂₃ : n ≤ i₂ + 2 * i₃) (h₄ : n ≤ 2 * i₄) :
    (p : ℤ_[p]) ^ n ∣ W.b₈ := by
  obtain ⟨ha₁, ha₂, ha₃, h_eq_zero_hyp_52, h_ne_zero_hyp_1466⟩ := h
  rw [b₈, mul_assoc 4]
  refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
  · exact abelian_heights_le_lem_454 (abelian_heights_dvd_lem_76 (abelian_heights_dvd_lem_124 ha₁ 2) h_ne_zero_hyp_1466) h_le_hyp_13976
  · exact dvd_mul_of_dvd_right (abelian_heights_le_lem_454 (abelian_heights_dvd_lem_76 ha₂ h_ne_zero_hyp_1466) h_le_hyp_5086) 4
  · exact abelian_heights_le_lem_454 (abelian_heights_dvd_lem_76 (abelian_heights_dvd_lem_76 ha₁ ha₃) h_eq_zero_hyp_52) h_le_hyp_4268
  · exact abelian_heights_le_lem_454 (abelian_heights_dvd_lem_76 ha₂ (abelian_heights_dvd_lem_124 ha₃ 2)) h₂₃
  · exact abelian_heights_le_lem_454 (abelian_heights_dvd_lem_124 h_eq_zero_hyp_52 2) h₄

private lemma abelian_heights_dvd_lem_204 {e f : ℕ} (h₂ : (p : ℤ_[p]) ^ (e + 1) ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ (f + 1) ∣ W.b₄) : (p : ℤ_[p]) ∣ W.c₄ := by
  rw [c₄]
  exact dvd_sub (dvd_pow ((dvd_pow_self _ e.succ_ne_zero).trans h₂) two_ne_zero)
    (dvd_mul_of_dvd_right ((dvd_pow_self _ f.succ_ne_zero).trans h₄) 24)

private lemma HasCuspAtOrigin.abelian_heights_prop_lem_728 (h : HasCuspAtOrigin W) :
    HasCoefficientOrders W 0 0 1 1 1 := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  simp only [HasCoefficientOrders, pow_zero, one_dvd, pow_one, true_and]
  exact ⟨h₃, h₄, h₆⟩

end IsDiffOnDiffMatrixEventuallyPred

section Discriminant

variable {W : WeierstrassCurve ℤ_[p]}

private lemma val_eq_lem_240 (hp : 5 ≤ p) {j e₂ e₄ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ e₄ ∣ W.b₄) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₆ : (p : ℤ_[p]) ^ j ∣ W.b₆) (h_log_le_hyp_170 : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₆)
    (h_dvd_hyp_236 : 2 * j + 1 ≤ 2 * e₂ + e₈) (h_dvd_hyp_162 : 2 * j + 1 ≤ 3 * e₄) (h₂₄ : 2 * j + 1 ≤ e₂ + e₄ + j) :
    W.Δ.valuation = 2 * j := by
  have hu : IsUnit (-27 : ℤ_[p]) := (abelian_heights_prop_lem_202 hp 0 3 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := abelian_heights_dvd_lem_70 hu h₆ h_log_le_hyp_170 2
  have hΔ : W.Δ = -27 * W.b₆ ^ 2 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine val_eq_lem_384 hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (abelian_heights_le_lem_454 (abelian_heights_dvd_lem_76 (abelian_heights_dvd_lem_76 h₂ h₄) h₆) h₂₄) 9
  · exact abelian_heights_le_lem_454 (abelian_heights_dvd_lem_76 (abelian_heights_dvd_lem_124 h₂ 2) h₈) h_dvd_hyp_236
  · exact dvd_mul_of_dvd_right (abelian_heights_le_lem_454 (abelian_heights_dvd_lem_124 h₄ 3) h_dvd_hyp_162) 8

private lemma val_eq_lem_18 (hp : 5 ≤ p) {j e₂ e₆ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₆ : (p : ℤ_[p]) ^ e₆ ∣ W.b₆) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₄ : (p : ℤ_[p]) ^ j ∣ W.b₄) (h_step_hyp_36200 : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₄)
    (h_dvd_hyp_236 : 3 * j + 1 ≤ 2 * e₂ + e₈) (h_dvd_hyp_44 : 3 * j + 1 ≤ 2 * e₆) (h_le_hyp_5086 : 3 * j + 1 ≤ e₂ + j + e₆) :
    W.Δ.valuation = 3 * j := by
  have hu : IsUnit (-8 : ℤ_[p]) := (abelian_heights_prop_lem_202 hp 3 0 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := abelian_heights_dvd_lem_70 hu h₄ h_step_hyp_36200 3
  have hΔ : W.Δ = -8 * W.b₄ ^ 3 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 27 * W.b₆ ^ 2) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine val_eq_lem_384 hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (abelian_heights_le_lem_454 (abelian_heights_dvd_lem_76 (abelian_heights_dvd_lem_76 h₂ h₄) h₆) h_le_hyp_5086) 9
  · exact abelian_heights_le_lem_454 (abelian_heights_dvd_lem_76 (abelian_heights_dvd_lem_124 h₂ 2) h₈) h_dvd_hyp_236
  · exact dvd_mul_of_dvd_right (abelian_heights_le_lem_454 (abelian_heights_dvd_lem_124 h₆ 2) h_dvd_hyp_44) 27

end Discriminant

private lemma abelian_heights_dvd_lem_132 {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  rw [val_iff_lem_300 (pow_ne_zero 2 hx), PadicInt.valuation_pow] at h
  rw [val_iff_lem_300 hx]
  omega

section Symbols

variable {W : WeierstrassCurve ℤ_[p]}

private lemma val_dvd_lem (hp : 5 ≤ p) (hW : IsAbsEqZeroPred26 W .val_fld_5436) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 2 := by
  obtain ⟨hc, h_ne_zero_hyp_1466⟩ := hW
  have h := hc.abelian_heights_prop_lem_728
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have h_ne_zero_hyp_388 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := abelian_heights_dvd_lem_136 h (by norm_num) (by norm_num)
  have h_eq_hyp_7738 : (p : ℤ_[p]) ^ 1 ∣ W.b₆ := abelian_heights_dvd_lem_144 h (by norm_num) (by norm_num)
  have h_eq_hyp_9462 : (p : ℤ_[p]) ^ 1 ∣ W.b₈ :=
    abelian_heights_dvd_lem_128 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_step_hyp_38040 : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine abelian_heights_dvd_lem_10 ?_ (abelian_heights_dvd_lem_124 h.2.2.1 2)
    rwa [(abelian_heights_prop_lem_202 hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨abelian_heights_dvd_lem_204 hb₂ h_ne_zero_hyp_388, val_eq_lem_240 hp (j := 1) hb₂ h_ne_zero_hyp_388 h_eq_hyp_9462 h_eq_hyp_7738 h_step_hyp_38040
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma val_dvd_lem_2 (hp : 5 ≤ p) (hW : IsAbsEqZeroPred26 W .val_fld_5670) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 3 := by
  obtain ⟨hc, h_ne_zero_hyp_1466, h_step_hyp_46608⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, h_eq_zero_hyp_52, -⟩ := hc.abelian_heights_prop_lem_728
  have h : HasCoefficientOrders W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, h_eq_zero_hyp_52, h_ne_zero_hyp_1466⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have h_ne_zero_hyp_388 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := abelian_heights_dvd_lem_136 h (by norm_num) (by norm_num)
  have h_eq_hyp_7738 : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := abelian_heights_dvd_lem_144 h (by norm_num) (by norm_num)
  have h_eq_hyp_9462 : (p : ℤ_[p]) ^ 2 ∣ W.b₈ :=
    abelian_heights_dvd_lem_128 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_not_hyp_188 : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    intro h₄
    apply h_step_hyp_46608
    rw [← (abelian_heights_prop_lem_202 hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left, b_relation]
    exact dvd_sub (abelian_heights_dvd_lem_76 hb₂ h_eq_hyp_7738) (abelian_heights_le_lem_454 (abelian_heights_dvd_lem_124 h₄ 2) (by norm_num))
  exact ⟨abelian_heights_dvd_lem_204 hb₂ h_ne_zero_hyp_388, val_eq_lem_18 hp (j := 1) hb₂ h_eq_hyp_7738 h_eq_hyp_9462 h_ne_zero_hyp_388 h_not_hyp_188
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma val_dvd_lem_12 (hp : 5 ≤ p) (hW : IsAbsEqZeroPred26 W .val_fld_2224) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 4 := by
  obtain ⟨hc, h_ne_zero_hyp_1466, h_eq_hyp_9462, h_step_hyp_38040⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, h_eq_zero_hyp_52, -⟩ := hc.abelian_heights_prop_lem_728
  have h : HasCoefficientOrders W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, h_eq_zero_hyp_52, h_ne_zero_hyp_1466⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have h_eq_hyp_7738 : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := abelian_heights_dvd_lem_144 h (by norm_num) (by norm_num)
  have h_ne_zero_hyp_388 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    refine abelian_heights_dvd_lem_132 ?_
    rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
    exact dvd_sub (abelian_heights_dvd_lem_76 hb₂ h_eq_hyp_7738) (dvd_mul_of_dvd_right h_eq_hyp_9462 4)
  exact ⟨abelian_heights_dvd_lem_204 hb₂ h_ne_zero_hyp_388, val_eq_lem_240 hp (j := 2) hb₂ h_ne_zero_hyp_388 h_eq_hyp_9462 h_eq_hyp_7738 h_step_hyp_38040
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma val_dvd_lem_10 (hp : 5 ≤ p) (hW : IsAbsEqZeroPred26 W (.val_fld_2836 0)) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 6 := by
  obtain ⟨h, hd⟩ := hW
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := id h
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := abelian_heights_dvd_lem_208 h (by norm_num) (by norm_num)
  have h_ne_zero_hyp_388 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := abelian_heights_dvd_lem_136 h (by norm_num) (by norm_num)
  have hcd : (p : ℤ_[p]) ^ 6 ∣ cubicDisc W :=
    ⟨c₂ ^ 2 * c₄ ^ 2 - 4 * c₄ ^ 3 - 4 * c₂ ^ 3 * c₆ + 18 * c₂ * c₄ * c₆ - 27 * c₆ ^ 2, by
      rw [cubicDisc, h₂, h₄, h₆]
      ring⟩
  have h_prod_mem_hyp_4 : (p : ℤ_[p]) ^ 7 ∣ W.Δ - 16 * cubicDisc W :=
    ⟨-c₁ ^ 6 * c₆ * p ^ 2 + c₁ ^ 5 * c₃ * c₄ * p ^ 2 - c₁ ^ 4 * c₂ * c₃ ^ 2 * p ^ 2
      - 12 * c₁ ^ 4 * c₂ * c₆ * p + c₁ ^ 4 * c₄ ^ 2 * p + 8 * c₁ ^ 3 * c₂ * c₃ * c₄ * p
      + c₁ ^ 3 * c₃ ^ 3 * p ^ 2 + 36 * c₁ ^ 3 * c₃ * c₆ * p - 8 * c₁ ^ 2 * c₂ ^ 2 * c₃ ^ 2 * p
      - 48 * c₁ ^ 2 * c₂ ^ 2 * c₆ + 8 * c₁ ^ 2 * c₂ * c₄ ^ 2 - 30 * c₁ ^ 2 * c₃ ^ 2 * c₄ * p
      + 72 * c₁ ^ 2 * c₄ * c₆ + 16 * c₁ * c₂ ^ 2 * c₃ * c₄ + 36 * c₁ * c₂ * c₃ ^ 3 * p
      + 144 * c₁ * c₂ * c₃ * c₆ - 96 * c₁ * c₃ * c₄ ^ 2 - 16 * c₂ ^ 3 * c₃ ^ 2
      + 72 * c₂ * c₃ ^ 2 * c₄ - 27 * c₃ ^ 4 * p - 216 * c₃ ^ 2 * c₆, by
      rw [Δ, b₂, b₄, b₆, b₈, cubicDisc, h₁, h₂, h₃, h₄, h₆]
      ring⟩
  obtain ⟨hx, hx'⟩ := abelian_heights_dvd_lem_70 (abelian_heights_prop_lem_202 hp 4 0 (by norm_num) : IsUnit (16 : ℤ_[p]))
    hcd hd 1
  rw [one_mul, pow_one] at hx hx'
  rw [← add_sub_cancel (16 * cubicDisc W) W.Δ]
  exact ⟨abelian_heights_dvd_lem_204 hb₂ h_ne_zero_hyp_388, val_eq_lem_384 hx hx' h_prod_mem_hyp_4⟩

private lemma val_dvd_lem_4 (hp : 5 ≤ p) (hW : IsAbsEqZeroPred26 W .val_fld_1134) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 8 := by
  obtain ⟨h, h_step_hyp_38040⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := abelian_heights_dvd_lem_208 h (by norm_num) (by norm_num)
  have h_ne_zero_hyp_388 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := abelian_heights_dvd_lem_136 h (by norm_num) (by norm_num)
  have h_eq_hyp_7738 : (p : ℤ_[p]) ^ 4 ∣ W.b₆ := abelian_heights_dvd_lem_144 h (by norm_num) (by norm_num)
  have h_eq_hyp_9462 : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    abelian_heights_dvd_lem_128 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨abelian_heights_dvd_lem_204 hb₂ h_ne_zero_hyp_388, val_eq_lem_240 hp (j := 4) hb₂ h_ne_zero_hyp_388 h_eq_hyp_9462 h_eq_hyp_7738 h_step_hyp_38040
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma val_dvd_lem_8 (hp : 5 ≤ p) (hW : IsAbsEqZeroPred26 W .val_fld_1782) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 9 := by
  obtain ⟨h, h_step_hyp_6208⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := abelian_heights_dvd_lem_208 h (by norm_num) (by norm_num)
  have h_ne_zero_hyp_388 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := abelian_heights_dvd_lem_136 h (by norm_num) (by norm_num)
  have h_eq_hyp_7738 : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := abelian_heights_dvd_lem_144 h (by norm_num) (by norm_num)
  have h_eq_hyp_9462 : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    abelian_heights_dvd_lem_128 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_not_hyp_188 : ¬ (p : ℤ_[p]) ^ 4 ∣ W.b₄ := by
    rw [b₄]
    refine abelian_heights_dvd_lem_10 ?_ (abelian_heights_dvd_lem_76 h.1 h.2.2.1)
    rwa [(abelian_heights_prop_lem_202 hp 1 0 (by norm_num) : IsUnit (2 : ℤ_[p])).dvd_mul_left]
  exact ⟨abelian_heights_dvd_lem_204 hb₂ h_ne_zero_hyp_388, val_eq_lem_18 hp (j := 3) hb₂ h_eq_hyp_7738 h_eq_hyp_9462 h_ne_zero_hyp_388 h_not_hyp_188
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma val_dvd_lem_6 (hp : 5 ≤ p) (hW : IsAbsEqZeroPred26 W .val_fld_6626) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 10 := by
  obtain ⟨h, h_step_hyp_692⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := abelian_heights_dvd_lem_208 h (by norm_num) (by norm_num)
  have h_ne_zero_hyp_388 : (p : ℤ_[p]) ^ 4 ∣ W.b₄ := abelian_heights_dvd_lem_136 h (by norm_num) (by norm_num)
  have h_eq_hyp_7738 : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := abelian_heights_dvd_lem_144 h (by norm_num) (by norm_num)
  have h_eq_hyp_9462 : (p : ℤ_[p]) ^ 7 ∣ W.b₈ :=
    abelian_heights_dvd_lem_128 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_step_hyp_38040 : ¬ (p : ℤ_[p]) ^ 6 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine abelian_heights_dvd_lem_10 ?_ (abelian_heights_dvd_lem_124 h.2.2.1 2)
    rwa [(abelian_heights_prop_lem_202 hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨abelian_heights_dvd_lem_204 hb₂ h_ne_zero_hyp_388, val_eq_lem_240 hp (j := 5) hb₂ h_ne_zero_hyp_388 h_eq_hyp_9462 h_eq_hyp_7738 h_step_hyp_38040
    (by norm_num) (by norm_num) (by norm_num)⟩

end Symbols

theorem abs_eq_lem_1410 : IsPrimeValNeZeroPred := by
  intro p _ hp W κ hI h_step_hyp_37748 _ hW
  cases κ with
  | val_fld_2236 n => exact absurd rfl (hI n)
  | val_fld_5436 => exact val_dvd_lem hp hW
  | val_fld_5670 => exact val_dvd_lem_2 hp hW
  | val_fld_2224 => exact val_dvd_lem_12 hp hW
  | val_fld_2836 n =>
    cases n with
    | zero => exact val_dvd_lem_10 hp hW
    | succ n => exact absurd rfl (h_step_hyp_37748 n)
  | val_fld_1134 => exact val_dvd_lem_4 hp hW
  | val_fld_1782 => exact val_dvd_lem_8 hp hW
  | val_fld_6626 => exact val_dvd_lem_6 hp hW

end Corollaries.ConductorCount
