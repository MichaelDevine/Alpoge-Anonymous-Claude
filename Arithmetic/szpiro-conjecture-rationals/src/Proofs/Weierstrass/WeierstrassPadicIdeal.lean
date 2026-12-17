module
public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] (q : R)

private lemma aux_lem_18551 {x y : R} {a b m : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y)
    (h : m ≤ a + b) : q ^ m ∣ x * y :=
  (pow_dvd_pow q h).trans <| by rw [pow_add]; exact mul_dvd_mul hx hy

private lemma aux_lem_23448 {x : R} {a k m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a * k) :
    q ^ m ∣ x ^ k :=
  (pow_dvd_pow q h).trans <| by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx k

private lemma aux_lem_11913 {x : R} {a m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a) : q ^ m ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma of_weierstrass_lem_30 {W : WeierstrassCurve R} {k₂ k₄ h_step_1136 h_step_25434 m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ h_step_1136 ∣ W.b₆) (h₈ : q ^ h_step_25434 ∣ W.b₈)
    (h_step_18461 : m ≤ k₂ * 2 + h_step_25434) (h_step_12671 : m ≤ k₄ * 3) (h_step_44411 : m ≤ h_step_1136 * 2) (h_step_8885 : m ≤ k₂ + k₄ + h_step_1136) :
    q ^ m ∣ W.Δ := by
  have h_step_49905 : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := aux_lem_18551 q (aux_lem_23448 q h₂ le_rfl) h₈ h_step_18461
  have h_step_48641 : q ^ m ∣ W.b₄ ^ 3 := aux_lem_23448 q h₄ h_step_12671
  have h_step_9782 : q ^ m ∣ W.b₆ ^ 2 := aux_lem_23448 q h₆ h_step_44411
  have h_step_23761 : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    aux_lem_18551 q (aux_lem_18551 q h₂ h₄ le_rfl) h₆ h_step_8885
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 h_step_49905) (h_step_48641.mul_left 8)) (h_step_9782.mul_left 27))
    (h_step_23761.mul_left 9)

private lemma of_weierstrass_lem_64 {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 1 ∣ W.a₂) (h₃ : q ^ 2 ∣ W.a₃) (h₄ : q ^ 2 ∣ W.a₄) (h₆ : q ^ 3 ∣ W.a₆) :
    q ^ 6 ∣ W.Δ := by
  refine of_weierstrass_lem_30 q (k₂ := 1) (k₄ := 2) (h_step_1136 := 3) (h_step_25434 := 4) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (aux_lem_23448 q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (aux_lem_18551 q h₁ h₃ (by norm_num))
  · exact dvd_add (aux_lem_23448 q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact aux_lem_18551 q (aux_lem_23448 q h₁ le_rfl) h₆ (by norm_num)
    · exact (aux_lem_18551 q h₂ h₆ (by norm_num)).mul_left 4
    · exact aux_lem_18551 q (aux_lem_18551 q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact aux_lem_18551 q h₂ (aux_lem_23448 q h₃ le_rfl) (by norm_num)
    · exact aux_lem_23448 q h₄ (by norm_num)

private lemma of_weierstrass_lem_61 {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 2 ∣ W.a₂) (h₃ : q ^ 3 ∣ W.a₃) (h₄ : q ^ 3 ∣ W.a₄) (h₆ : q ^ 5 ∣ W.a₆) :
    q ^ 9 ∣ W.Δ := by
  refine of_weierstrass_lem_30 q (k₂ := 2) (k₄ := 3) (h_step_1136 := 5) (h_step_25434 := 6) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (aux_lem_23448 q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (aux_lem_18551 q h₁ h₃ (by norm_num))
  · exact dvd_add (aux_lem_23448 q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact aux_lem_18551 q (aux_lem_23448 q h₁ le_rfl) h₆ (by norm_num)
    · exact (aux_lem_18551 q h₂ h₆ (by norm_num)).mul_left 4
    · exact aux_lem_18551 q (aux_lem_18551 q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact aux_lem_18551 q h₂ (aux_lem_23448 q h₃ le_rfl) (by norm_num)
    · exact aux_lem_23448 q h₄ (by norm_num)

end Divisibility

variable {p : ℕ} [Fact p.Prime]

private lemma HasCuspAtOriginInternal.of_weierstrass_lem_68 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOriginInternal W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma AuxNs631.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ h_step_5483 : ℕ}
    (h : AuxNs631 W i₁ i₂ i₃ i₄ i₆) (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃)
    (h₄ : j₄ ≤ i₄) (h₆ : h_step_5483 ≤ i₆) : AuxNs631 W j₁ j₂ j₃ j₄ h_step_5483 :=
  ⟨aux_lem_11913 _ h.1 h₁, aux_lem_11913 _ h.2.1 h₂, aux_lem_11913 _ h.2.2.1 h₃,
    aux_lem_11913 _ h.2.2.2.1 h₄, aux_lem_11913 _ h.2.2.2.2 h₆⟩

private lemma AuxNs631.of_weierstrass_lem_67 {W : WeierstrassCurve ℤ_[p]}
    (h : AuxNs631 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 6 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact of_weierstrass_lem_64 _ h₁ h₂ h₃ h₄ h₆

private lemma AuxNs631.of_weierstrass_lem_57 {W : WeierstrassCurve ℤ_[p]}
    (h : AuxNs631 W 1 2 3 3 5) : (p : ℤ_[p]) ^ 9 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact of_weierstrass_lem_61 _ h₁ h₂ h₃ h₄ h₆

private lemma aux_le_lem_2956 {x : ℤ_[p]} {n : ℕ} (hx : x ≠ 0)
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

theorem aux_lem_2002 : auxDef_12574 := by
  intro h_step_14244 p _ W κ hΔ hκ
  have aux_sym_6589 {n : ℕ} (h : (p : ℤ_[p]) ^ n ∣ W.Δ) : n ≤ W.Δ.valuation := aux_le_lem_2956 hΔ h
  cases κ with
  | ctor_4 n => exact max_le ((aux_sym_6589 hκ.1).trans (Nat.le_succ _)) (Nat.le_add_left 1 _)
  | ctor_8 => exact Nat.le_add_left 1 _
  | ctor_9 =>
    obtain ⟨hc, -, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.of_weierstrass_lem_68
    refine Nat.succ_le_succ (aux_sym_6589 (of_weierstrass_lem_30 _ (k₂ := 1) (k₄ := 1) (h_step_1136 := 1) (h_step_25434 := 0)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) (by simp)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | ctor_3 =>
    obtain ⟨hc, -, h₈, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.of_weierstrass_lem_68
    refine Nat.succ_le_succ (aux_sym_6589 (of_weierstrass_lem_30 _ (k₂ := 1) (k₄ := 1) (h_step_1136 := 1) (h_step_25434 := 3)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) h₈
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | ctor_5 n =>
    cases n with
    | zero =>
      have := aux_sym_6589 hκ.1.of_weierstrass_lem_67
      change 5 ≤ W.Δ.valuation + 1
      omega
    | succ n =>
      have := aux_sym_6589 (h_step_14244 p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1
      change n + 1 + 5 ≤ W.Δ.valuation + 1
      omega
  | ctor =>
    have h : AuxNs631 W 1 1 2 2 3 :=
      hκ.1.mono le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    have := aux_sym_6589 h.of_weierstrass_lem_67
    change 7 ≤ W.Δ.valuation + 1
    omega
  | ctor_2 =>
    have := aux_sym_6589 hκ.1.of_weierstrass_lem_57
    change 8 ≤ W.Δ.valuation + 1
    omega
  | ctor_10 =>
    have h : AuxNs631 W 1 2 3 3 5 := hκ.1.mono le_rfl le_rfl le_rfl (by norm_num) le_rfl
    have := aux_sym_6589 h.of_weierstrass_lem_57
    change 9 ≤ W.Δ.valuation + 1
    omega

end AuxNs3019.AuxNs531
