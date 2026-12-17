module
public import Proofs.MvPolynomial.MvpolyFinsetCardLe14
public import Proofs.MvPolynomial.MvpolyFinsetCardLe13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs3094
open MvPolynomial

theorem finset_card_le_of_poly_lem_4 (a : ℝ) (ha : Irrational a) (aux_sym_8921 : (minpoly ℚ a).natDegree = 2)
    (h_step_55462 : polyFinsetCardDef) : ∃ aux_sym_10572 : ℝ, 0 ≤ aux_sym_10572 ∧ ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ aux_sym_10572 * (1 + l * (w + w)) := by
  obtain ⟨aux_sym_10572, aux_sym_8794⟩ := h_step_55462 a 1 ha (by rw [aux_sym_8921])
  have hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ aux_sym_10572 * (1 + l * (w + w)) := by
    intro s t w l T hw hl hT
    have h := aux_sym_8794 s t w l T hw hl hT
    simpa using h
  refine ⟨aux_sym_10572, ?_, hR⟩
  have h := hR 0 0 0 1 ∅ le_rfl le_rfl (by simp)
  simpa using h

theorem aux_le_lem_910 (a b κ B u v : ℝ) (aux_sym_6589 : v ≤ 2 * B) (hκ : 0 ≤ κ) (hu : |u - a * v| ≤ κ * v) :
    |u - a * v - b| ≤ 2 * κ * B + |b| := by
  have h1 : |u - a * v - b| ≤ |u - a * v| + |b| := abs_sub _ _
  nlinarith

theorem aux_decl_297 (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (a b a' b' κ aux_sym_8737 Γ : ℝ) (hk : 2 ≤ k)
    (ha : Irrational a) (aux_sym_8921 : (minpoly ℚ a).natDegree = 2) (aux_sym_5150 : a' ≠ a) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1 / 4) (h_step_53948 : κ ≤ |a' - a| / 4)
    (hsupp : ∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k))
    (htop : ∃ m ∈ F.support, m 0 = k ∧ m 1 = k) (aux_sym_903 : mvpolyEvalDef_41) (h_step_55462 : polyFinsetCardDef) :
    ∃ C : ℝ, ∀ (y B : ℝ) (T : Finset (ℤ × ℤ)), 1 ≤ y → 1 ≤ B →
      (∀ z ∈ T, B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B ∧ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧
        |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ aux_sym_8737 * y ^ 49 ∧
        |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
          Γ * B ^ (k - 2) * y ^ 49) →
      (T.card : ℝ) ≤ C * y ^ 42 := by
  obtain ⟨aux_sym_10572, h_step_6133, hR⟩ := finset_card_le_of_poly_lem_4 a ha aux_sym_8921 h_step_55462
  obtain ⟨K, B₀, aux_sym_2428, hK, hcc⟩ :=
    mvpoly_finset_le_lem_4 F k a b a' b' κ aux_sym_8737 Γ aux_sym_10572 hk aux_sym_5150 hκ hκ₁ h_step_53948 hsupp htop aux_sym_903 hR
  obtain ⟨C₄, h_step_30400⟩ := aux_le_lem_3353 (aux_sym_8737 / K) 17
  have h_step_17837 : 1 ≤ C₄ := by
    obtain ⟨J, -, aux_sym_5952⟩ := h_step_30400 1 le_rfl
    have : (0 : ℝ) ≤ J := J.cast_nonneg
    linarith
  set l₀ : ℝ := max 1 B₀ with hl₀
  set w₀ : ℝ := 2 * κ * l₀ + |b| with hw₀
  have h_step_38140 : 1 ≤ l₀ := le_max_left _ _
  have h_step_10277 : 0 ≤ w₀ := by positivity
  set A₁ : ℝ := aux_sym_10572 * (1 + l₀ * (w₀ + w₀))
  set A₂ : ℝ := aux_sym_10572 * (1 + 2 * K)
  set A₃ : ℝ := 2 * C₄ * max aux_sym_2428 0
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have h_step_6807 : 0 ≤ A₃ := by positivity
  refine ⟨A₁ + A₂ + A₃, fun y B T hy hB hT => ?_⟩
  have hy0 : 0 < y := by linarith
  have h_step_45695 : 1 ≤ y ^ 42 := one_le_pow₀ hy
  have hB0 : 0 < B := by linarith
  by_cases hBs : B < B₀
  · have h1 : (T.card : ℝ) ≤ A₁ := by
      refine hR b (3 * B / 2) w₀ l₀ T h_step_10277 h_step_38140 fun z hz => ?_
      obtain ⟨h1, h2, h3, -⟩ := hT z hz
      have hs := aux_le_lem_910 a b κ B z.1 z.2 h2 hκ.le h3
      have h_step_12468 : B ≤ l₀ := le_trans hBs.le (le_max_right _ _)
      refine ⟨by nlinarith, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  · push Not at hBs
    obtain ⟨J, hJ1, hJ2⟩ := h_step_30400 y hy
    have h_step_8206 : 0 < K * y ^ 32 := by positivity
    have h_step_36334 : 0 < K * y ^ 32 / B := by positivity
    have h_step_7688 := card_le_of_finset_lem_63 T (fun z => (z.1 : ℝ) - a * z.2 - b) (K * y ^ 32 / B)
      (aux_sym_10572 * (1 + 2 * K * y ^ 32)) (max aux_sym_2428 0 * y ^ 41) J h_step_36334 ?_ ?_ ?_
    · have aux_sym_5952 : ((J : ℝ) + 1) ≤ C₄ * y := hJ2
      have h_step_24203 : y ^ 32 ≤ y ^ 42 := pow_le_pow_right₀ hy (by norm_num)
      have hQ : 0 ≤ max aux_sym_2428 0 * y ^ 41 := by positivity
      have e1 : aux_sym_10572 * (1 + 2 * K * y ^ 32) ≤ A₂ * y ^ 42 := by
        have : 1 + 2 * K * y ^ 32 ≤ (1 + 2 * K) * y ^ 42 := by nlinarith
        calc aux_sym_10572 * (1 + 2 * K * y ^ 32) ≤ aux_sym_10572 * ((1 + 2 * K) * y ^ 42) :=
              mul_le_mul_of_nonneg_left this h_step_6133
          _ = A₂ * y ^ 42 := by ring
      have e2 : 2 * ((J : ℝ) + 1) * (max aux_sym_2428 0 * y ^ 41) ≤ A₃ * y ^ 42 := by
        calc 2 * ((J : ℝ) + 1) * (max aux_sym_2428 0 * y ^ 41) ≤ 2 * (C₄ * y) * (max aux_sym_2428 0 * y ^ 41) := by
              gcongr
          _ = A₃ * y ^ 42 := by ring
      have aux_sym_7858 : 0 ≤ A₁ * y ^ 42 := by positivity
      calc (T.card : ℝ) ≤ aux_sym_10572 * (1 + 2 * K * y ^ 32) + 2 * ((J : ℝ) + 1) * (max aux_sym_2428 0 * y ^ 41) := by
            exact_mod_cast h_step_7688
        _ ≤ (A₁ + A₂ + A₃) * y ^ 42 := by nlinarith
    · intro z hz
      obtain ⟨h1, -, -, h4, -⟩ := hT z hz
      have aux_sym_6589 : (0 : ℝ) < z.2 := by linarith
      have hCs : 0 ≤ aux_sym_8737 * y ^ 49 := le_trans (by positivity) h4
      rw [show K * y ^ 32 / B * 2 ^ (J + 1) = K * y ^ 32 * 2 ^ (J + 1) / B by ring, lt_div_iff₀ hB0]
      have e1 : |(z.1 : ℝ) - a * z.2 - b| * B ≤ aux_sym_8737 * y ^ 49 :=
        le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h4
      have e2 : aux_sym_8737 * y ^ 49 = aux_sym_8737 / K * y ^ 17 * (K * y ^ 32) := by
        field_simp
      have aux_sym_7858 : aux_sym_8737 / K * y ^ 17 * (K * y ^ 32) < 2 ^ (J + 1) * (K * y ^ 32) :=
        mul_lt_mul_of_pos_right hJ1 h_step_8206
      linarith
    · refine le_trans (hR b (3 * B / 2) (K * y ^ 32 / B) B _ h_step_36334.le hB fun z hz => ?_) (le_of_eq ?_)
      · rw [Finset.mem_filter] at hz
        obtain ⟨h1, h2, -⟩ := hT z hz.1
        refine ⟨hz.2.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith
      · congr 1
        field_simp
        ring
    · intro σ hσ
      constructor
      · refine le_trans (hcc y B σ 1 _ hy hBs hB hσ (Or.inl rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _
      · refine le_trans (hcc y B σ (-1) _ hy hBs hB hσ (Or.inr rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _

end AuxNs3094
end aux_sym_5167.AuxNs288.AuxNs4518
