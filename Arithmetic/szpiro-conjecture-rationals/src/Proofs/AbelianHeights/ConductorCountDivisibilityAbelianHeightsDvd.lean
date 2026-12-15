module
public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] (q : R)

private lemma abelian_heights_dvd_lem_114 {x y : R} {a b m : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y)
    (h : m ≤ a + b) : q ^ m ∣ x * y :=
  (pow_dvd_pow q h).trans <| by rw [pow_add]; exact mul_dvd_mul hx hy

private lemma abelian_heights_dvd_lem_152 {x : R} {a k m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a * k) :
    q ^ m ∣ x ^ k :=
  (pow_dvd_pow q h).trans <| by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx k

private lemma abelian_heights_le_lem_454 {x : R} {a m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a) : q ^ m ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma abelian_heights_dvd_lem_80 {W : WeierstrassCurve R} {k₂ k₄ h_step_hyp_1334 h_step_hyp_28790 m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ h_step_hyp_1334 ∣ W.b₆) (h₈ : q ^ h_step_hyp_28790 ∣ W.b₈)
    (h_le_hyp_5140 : m ≤ k₂ * 2 + h_step_hyp_28790) (h_le_hyp_3488 : m ≤ k₄ * 3) (h_le_hyp_12372 : m ≤ h_step_hyp_1334 * 2) (h_le_hyp_2424 : m ≤ k₂ + k₄ + h_step_hyp_1334) :
    q ^ m ∣ W.Δ := by
  have h_dvd_hyp_236 : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := abelian_heights_dvd_lem_114 q (abelian_heights_dvd_lem_152 q h₂ le_rfl) h₈ h_le_hyp_5140
  have h_dvd_hyp_228 : q ^ m ∣ W.b₄ ^ 3 := abelian_heights_dvd_lem_152 q h₄ h_le_hyp_3488
  have h_dvd_hyp_44 : q ^ m ∣ W.b₆ ^ 2 := abelian_heights_dvd_lem_152 q h₆ h_le_hyp_12372
  have h_dvd_hyp_112 : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    abelian_heights_dvd_lem_114 q (abelian_heights_dvd_lem_114 q h₂ h₄ le_rfl) h₆ h_le_hyp_2424
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 h_dvd_hyp_236) (h_dvd_hyp_228.mul_left 8)) (h_dvd_hyp_44.mul_left 27))
    (h_dvd_hyp_112.mul_left 9)

private lemma abelian_heights_dvd_lem_212 {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 1 ∣ W.a₂) (h₃ : q ^ 2 ∣ W.a₃) (h₄ : q ^ 2 ∣ W.a₄) (h₆ : q ^ 3 ∣ W.a₆) :
    q ^ 6 ∣ W.Δ := by
  refine abelian_heights_dvd_lem_80 q (k₂ := 1) (k₄ := 2) (h_step_hyp_1334 := 3) (h_step_hyp_28790 := 4) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (abelian_heights_dvd_lem_152 q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (abelian_heights_dvd_lem_114 q h₁ h₃ (by norm_num))
  · exact dvd_add (abelian_heights_dvd_lem_152 q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact abelian_heights_dvd_lem_114 q (abelian_heights_dvd_lem_152 q h₁ le_rfl) h₆ (by norm_num)
    · exact (abelian_heights_dvd_lem_114 q h₂ h₆ (by norm_num)).mul_left 4
    · exact abelian_heights_dvd_lem_114 q (abelian_heights_dvd_lem_114 q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact abelian_heights_dvd_lem_114 q h₂ (abelian_heights_dvd_lem_152 q h₃ le_rfl) (by norm_num)
    · exact abelian_heights_dvd_lem_152 q h₄ (by norm_num)

private lemma abelian_heights_dvd_lem_200 {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 2 ∣ W.a₂) (h₃ : q ^ 3 ∣ W.a₃) (h₄ : q ^ 3 ∣ W.a₄) (h₆ : q ^ 5 ∣ W.a₆) :
    q ^ 9 ∣ W.Δ := by
  refine abelian_heights_dvd_lem_80 q (k₂ := 2) (k₄ := 3) (h_step_hyp_1334 := 5) (h_step_hyp_28790 := 6) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (abelian_heights_dvd_lem_152 q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (abelian_heights_dvd_lem_114 q h₁ h₃ (by norm_num))
  · exact dvd_add (abelian_heights_dvd_lem_152 q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact abelian_heights_dvd_lem_114 q (abelian_heights_dvd_lem_152 q h₁ le_rfl) h₆ (by norm_num)
    · exact (abelian_heights_dvd_lem_114 q h₂ h₆ (by norm_num)).mul_left 4
    · exact abelian_heights_dvd_lem_114 q (abelian_heights_dvd_lem_114 q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact abelian_heights_dvd_lem_114 q h₂ (abelian_heights_dvd_lem_152 q h₃ le_rfl) (by norm_num)
    · exact abelian_heights_dvd_lem_152 q h₄ (by norm_num)

end Divisibility

variable {p : ℕ} [Fact p.Prime]

private lemma HasCuspAtOrigin.abelian_heights_dvd_lem_226 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma HasCoefficientOrders.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ h_step_hyp_6280 : ℕ}
    (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆) (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃)
    (h₄ : j₄ ≤ i₄) (h₆ : h_step_hyp_6280 ≤ i₆) : HasCoefficientOrders W j₁ j₂ j₃ j₄ h_step_hyp_6280 :=
  ⟨abelian_heights_le_lem_454 _ h.1 h₁, abelian_heights_le_lem_454 _ h.2.1 h₂, abelian_heights_le_lem_454 _ h.2.2.1 h₃,
    abelian_heights_le_lem_454 _ h.2.2.2.1 h₄, abelian_heights_le_lem_454 _ h.2.2.2.2 h₆⟩

private lemma HasCoefficientOrders.abelian_heights_dvd_lem_222 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 1 2 2 3) : (p : ℤ_[p]) ^ 6 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact abelian_heights_dvd_lem_212 _ h₁ h₂ h₃ h₄ h₆

private lemma HasCoefficientOrders.abelian_heights_dvd_lem_184 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 2 3 3 5) : (p : ℤ_[p]) ^ 9 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact abelian_heights_dvd_lem_200 _ h₁ h₂ h₃ h₄ h₆

private lemma val_le_lem_68 {x : ℤ_[p]} {n : ℕ} (hx : x ≠ 0)
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

theorem val_le_lem_16 : IsWittSubspaceEqPred1402 := by
  intro h_eq_hyp_2502 p _ W κ hΔ hκ
  have core_arithmetic_eq_lem_15176 {n : ℕ} (h : (p : ℤ_[p]) ^ n ∣ W.Δ) : n ≤ W.Δ.valuation := val_le_lem_68 hΔ h
  cases κ with
  | val_fld_2236 n => exact max_le ((core_arithmetic_eq_lem_15176 hκ.1).trans (Nat.le_succ _)) (Nat.le_add_left 1 _)
  | val_fld_5436 => exact Nat.le_add_left 1 _
  | val_fld_5670 =>
    obtain ⟨hc, -, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.abelian_heights_dvd_lem_226
    refine Nat.succ_le_succ (core_arithmetic_eq_lem_15176 (abelian_heights_dvd_lem_80 _ (k₂ := 1) (k₄ := 1) (h_step_hyp_1334 := 1) (h_step_hyp_28790 := 0)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) (by simp)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | val_fld_2224 =>
    obtain ⟨hc, -, h₈, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.abelian_heights_dvd_lem_226
    refine Nat.succ_le_succ (core_arithmetic_eq_lem_15176 (abelian_heights_dvd_lem_80 _ (k₂ := 1) (k₄ := 1) (h_step_hyp_1334 := 1) (h_step_hyp_28790 := 3)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) h₈
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | val_fld_2836 n =>
    cases n with
    | zero =>
      have := core_arithmetic_eq_lem_15176 hκ.1.abelian_heights_dvd_lem_222
      change 5 ≤ W.Δ.valuation + 1
      omega
    | succ n =>
      have := core_arithmetic_eq_lem_15176 (h_eq_hyp_2502 p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1
      change n + 1 + 5 ≤ W.Δ.valuation + 1
      omega
  | val_fld_1134 =>
    have h : HasCoefficientOrders W 1 1 2 2 3 :=
      hκ.1.mono le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    have := core_arithmetic_eq_lem_15176 h.abelian_heights_dvd_lem_222
    change 7 ≤ W.Δ.valuation + 1
    omega
  | val_fld_1782 =>
    have := core_arithmetic_eq_lem_15176 hκ.1.abelian_heights_dvd_lem_184
    change 8 ≤ W.Δ.valuation + 1
    omega
  | val_fld_6626 =>
    have h : HasCoefficientOrders W 1 2 3 3 5 := hκ.1.mono le_rfl le_rfl le_rfl (by norm_num) le_rfl
    have := core_arithmetic_eq_lem_15176 h.abelian_heights_dvd_lem_184
    change 9 ≤ W.Δ.valuation + 1
    omega

end Corollaries.ConductorCount
