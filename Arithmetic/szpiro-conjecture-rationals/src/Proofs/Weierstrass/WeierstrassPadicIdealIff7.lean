module
public import Proofs.Weierstrass.WeierstrassPrime3

public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma aux_iff_lem_1241 {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma aux_eq_lem_10548 {x : ℤ_[p]} {k : ℕ} (h : (p : ℤ_[p]) ^ k ∣ x)
    (h' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) : x.valuation = k := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h' (dvd_zero _)
  rw [aux_iff_lem_1241 hx] at h h'
  omega

private lemma aux_sym_6528 {c : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ c) : IsUnit c := by
  by_contra hc
  exact h ((PadicInt.norm_lt_one_iff_dvd c).mp (PadicInt.not_isUnit_iff.mp hc))

private lemma aux_lem_25271 (hp : 5 ≤ p) (a b : ℕ) :
    IsUnit ((2 : ℤ_[p]) ^ a * 3 ^ b) := by
  refine aux_sym_6528 fun h => ?_
  have h' : (p : ℤ_[p]) ^ 1 ∣ ((2 ^ a * 3 ^ b : ℤ) : ℤ_[p]) := by simpa using h
  rw [PadicInt.pow_p_dvd_int_iff, pow_one] at h'
  have hpr : p.Prime := Fact.out
  have hdvd : p ∣ 2 ^ a * 3 ^ b := by exact_mod_cast h'
  rcases hpr.dvd_mul.mp hdvd with h₂ | h₃
  · have := Nat.le_of_dvd two_pos (hpr.dvd_of_dvd_pow h₂)
    omega
  · have := Nat.le_of_dvd three_pos (hpr.dvd_of_dvd_pow h₃)
    omega

private lemma aux_lem_9269 (hp : 5 ≤ p) {c : ℤ_[p]} (a b : ℕ) (h : c = 2 ^ a * 3 ^ b) :
    IsUnit c :=
  h ▸ aux_lem_25271 hp a b

private lemma aux_lem_13681 {x y : ℤ_[p]} {a b : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x)
    (hy : (p : ℤ_[p]) ^ b ∣ y) : (p : ℤ_[p]) ^ (a + b) ∣ x * y :=
  pow_add (p : ℤ_[p]) a b ▸ mul_dvd_mul hx hy

private lemma aux_lem_19328 {x : ℤ_[p]} {a : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * a) ∣ x ^ m := by
  rw [mul_comm, pow_mul]
  exact pow_dvd_pow_of_dvd hx m

private lemma aux_lem_11913 {x : ℤ_[p]} {a n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (hn : n ≤ a) :
    (p : ℤ_[p]) ^ n ∣ x :=
  (pow_dvd_pow _ hn).trans hx

private lemma aux_lem_2068 {x y : ℤ_[p]} {n : ℕ} (hx : ¬ (p : ℤ_[p]) ^ n ∣ x)
    (hy : (p : ℤ_[p]) ^ n ∣ y) : ¬ (p : ℤ_[p]) ^ n ∣ x + y :=
  fun h => hx ((dvd_add_left hy).mp h)

private lemma aux_eq_lem_13982 {x y : ℤ_[p]} {k : ℕ} (hx : (p : ℤ_[p]) ^ k ∣ x)
    (hx' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) (hy : (p : ℤ_[p]) ^ (k + 1) ∣ y) :
    (x + y).valuation = k :=
  aux_eq_lem_10548 (dvd_add hx (aux_lem_11913 hy k.le_succ)) (aux_lem_2068 hx' hy)

private lemma aux_lem_13019 {b c : ℤ_[p]} {j : ℕ} (hc : IsUnit c)
    (hb : (p : ℤ_[p]) ^ j ∣ b) (hb' : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ b) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * j) ∣ c * b ^ m ∧ ¬ (p : ℤ_[p]) ^ (m * j + 1) ∣ c * b ^ m := by
  have aux_sym_989 : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  refine ⟨dvd_mul_of_dvd_right (aux_lem_19328 hb m) c, ?_⟩
  rw [hc.dvd_mul_left, aux_iff_lem_1241 (pow_ne_zero m aux_sym_989), PadicInt.valuation_pow,
    aux_eq_lem_10548 hb hb']
  omega

section auxDef_10291

variable {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ n : ℕ}

private lemma aux_lem_30631 (h : AuxNs631 W i₁ i₂ i₃ i₄ i₆) (h₁ : n ≤ 2 * i₁)
    (h₂ : n ≤ i₂) : (p : ℤ_[p]) ^ n ∣ W.b₂ := by
  obtain ⟨ha₁, ha₂, -, -, -⟩ := h
  rw [b₂]
  exact dvd_add (aux_lem_11913 (aux_lem_19328 ha₁ 2) h₁)
    (dvd_mul_of_dvd_right (aux_lem_11913 ha₂ h₂) 4)

private lemma aux_lem_21942 (h : AuxNs631 W i₁ i₂ i₃ i₄ i₆) (h₄ : n ≤ i₄)
    (h₁₃ : n ≤ i₁ + i₃) : (p : ℤ_[p]) ^ n ∣ W.b₄ := by
  obtain ⟨ha₁, -, ha₃, h_step_19746, -⟩ := h
  rw [b₄]
  exact dvd_add (dvd_mul_of_dvd_right (aux_lem_11913 h_step_19746 h₄) 2)
    (aux_lem_11913 (aux_lem_13681 ha₁ ha₃) h₁₃)

private lemma aux_lem_22639 (h : AuxNs631 W i₁ i₂ i₃ i₄ i₆) (h₃ : n ≤ 2 * i₃)
    (h₆ : n ≤ i₆) : (p : ℤ_[p]) ^ n ∣ W.b₆ := by
  obtain ⟨-, -, ha₃, -, h_step_40617⟩ := h
  rw [b₆]
  exact dvd_add (aux_lem_11913 (aux_lem_19328 ha₃ 2) h₃)
    (dvd_mul_of_dvd_right (aux_lem_11913 h_step_40617 h₆) 4)

private lemma aux_lem_20134 (h : AuxNs631 W i₁ i₂ i₃ i₄ i₆) (h_step_50567 : n ≤ 2 * i₁ + i₆)
    (h_step_18293 : n ≤ i₂ + i₆) (h_step_15627 : n ≤ i₁ + i₃ + i₄) (h₂₃ : n ≤ i₂ + 2 * i₃) (h₄ : n ≤ 2 * i₄) :
    (p : ℤ_[p]) ^ n ∣ W.b₈ := by
  obtain ⟨ha₁, ha₂, ha₃, h_step_19746, h_step_40617⟩ := h
  rw [b₈, mul_assoc 4]
  refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
  · exact aux_lem_11913 (aux_lem_13681 (aux_lem_19328 ha₁ 2) h_step_40617) h_step_50567
  · exact dvd_mul_of_dvd_right (aux_lem_11913 (aux_lem_13681 ha₂ h_step_40617) h_step_18293) 4
  · exact aux_lem_11913 (aux_lem_13681 (aux_lem_13681 ha₁ ha₃) h_step_19746) h_step_15627
  · exact aux_lem_11913 (aux_lem_13681 ha₂ (aux_lem_19328 ha₃ 2)) h₂₃
  · exact aux_lem_11913 (aux_lem_19328 h_step_19746 2) h₄

private lemma aux_lem_30046 {e f : ℕ} (h₂ : (p : ℤ_[p]) ^ (e + 1) ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ (f + 1) ∣ W.b₄) : (p : ℤ_[p]) ∣ W.c₄ := by
  rw [c₄]
  exact dvd_sub (dvd_pow ((dvd_pow_self _ e.succ_ne_zero).trans h₂) two_ne_zero)
    (dvd_mul_of_dvd_right ((dvd_pow_self _ f.succ_ne_zero).trans h₄) 24)

private lemma HasCuspAtOriginInternal.aux_lem_32933 (h : HasCuspAtOriginInternal W) :
    AuxNs631 W 0 0 1 1 1 := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  simp only [AuxNs631, pow_zero, one_dvd, pow_one, true_and]
  exact ⟨h₃, h₄, h₆⟩

end auxDef_10291

section Discriminant

variable {W : WeierstrassCurve ℤ_[p]}

private lemma aux_eq_lem_8179 (hp : 5 ≤ p) {j e₂ e₄ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ e₄ ∣ W.b₄) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₆ : (p : ℤ_[p]) ^ j ∣ W.b₆) (h_step_8865 : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₆)
    (h_step_49905 : 2 * j + 1 ≤ 2 * e₂ + e₈) (h_step_38163 : 2 * j + 1 ≤ 3 * e₄) (h₂₄ : 2 * j + 1 ≤ e₂ + e₄ + j) :
    W.Δ.valuation = 2 * j := by
  have hu : IsUnit (-27 : ℤ_[p]) := (aux_lem_9269 hp 0 3 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := aux_lem_13019 hu h₆ h_step_8865 2
  have hΔ : W.Δ = -27 * W.b₆ ^ 2 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine aux_eq_lem_13982 hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (aux_lem_11913 (aux_lem_13681 (aux_lem_13681 h₂ h₄) h₆) h₂₄) 9
  · exact aux_lem_11913 (aux_lem_13681 (aux_lem_19328 h₂ 2) h₈) h_step_49905
  · exact dvd_mul_of_dvd_right (aux_lem_11913 (aux_lem_19328 h₄ 3) h_step_38163) 8

private lemma aux_eq_lem_871 (hp : 5 ≤ p) {j e₂ e₆ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₆ : (p : ℤ_[p]) ^ e₆ ∣ W.b₆) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₄ : (p : ℤ_[p]) ^ j ∣ W.b₄) (h_step_31931 : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₄)
    (h_step_49905 : 3 * j + 1 ≤ 2 * e₂ + e₈) (h_step_9782 : 3 * j + 1 ≤ 2 * e₆) (h_step_18293 : 3 * j + 1 ≤ e₂ + j + e₆) :
    W.Δ.valuation = 3 * j := by
  have hu : IsUnit (-8 : ℤ_[p]) := (aux_lem_9269 hp 3 0 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := aux_lem_13019 hu h₄ h_step_31931 3
  have hΔ : W.Δ = -8 * W.b₄ ^ 3 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 27 * W.b₆ ^ 2) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine aux_eq_lem_13982 hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (aux_lem_11913 (aux_lem_13681 (aux_lem_13681 h₂ h₄) h₆) h_step_18293) 9
  · exact aux_lem_11913 (aux_lem_13681 (aux_lem_19328 h₂ 2) h₈) h_step_49905
  · exact dvd_mul_of_dvd_right (aux_lem_11913 (aux_lem_19328 h₆ 2) h_step_9782) 27

end Discriminant

private lemma aux_lem_20810 {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  rw [aux_iff_lem_1241 (pow_ne_zero 2 hx), PadicInt.valuation_pow] at h
  rw [aux_iff_lem_1241 hx]
  omega

section Symbols

variable {W : WeierstrassCurve ℤ_[p]}

private lemma aux_eq_lem_1231 (hp : 5 ≤ p) (hW : weierstrassDef_58 W .ctor_8) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 2 := by
  obtain ⟨hc, h_step_40617⟩ := hW
  have h := hc.aux_lem_32933
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have h_step_11590 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := aux_lem_21942 h (by norm_num) (by norm_num)
  have h_step_44475 : (p : ℤ_[p]) ^ 1 ∣ W.b₆ := aux_lem_22639 h (by norm_num) (by norm_num)
  have h_step_54017 : (p : ℤ_[p]) ^ 1 ∣ W.b₈ :=
    aux_lem_20134 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_step_33588 : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine aux_lem_2068 ?_ (aux_lem_19328 h.2.2.1 2)
    rwa [(aux_lem_9269 hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨aux_lem_30046 hb₂ h_step_11590, aux_eq_lem_8179 hp (j := 1) hb₂ h_step_11590 h_step_54017 h_step_44475 h_step_33588
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma aux_eq_lem_3873 (hp : 5 ≤ p) (hW : weierstrassDef_58 W .ctor_9) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 3 := by
  obtain ⟨hc, h_step_40617, h_step_41179⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, h_step_19746, -⟩ := hc.aux_lem_32933
  have h : AuxNs631 W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, h_step_19746, h_step_40617⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have h_step_11590 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := aux_lem_21942 h (by norm_num) (by norm_num)
  have h_step_44475 : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := aux_lem_22639 h (by norm_num) (by norm_num)
  have h_step_54017 : (p : ℤ_[p]) ^ 2 ∣ W.b₈ :=
    aux_lem_20134 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_step_52062 : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    intro h₄
    apply h_step_41179
    rw [← (aux_lem_9269 hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left, b_relation]
    exact dvd_sub (aux_lem_13681 hb₂ h_step_44475) (aux_lem_11913 (aux_lem_19328 h₄ 2) (by norm_num))
  exact ⟨aux_lem_30046 hb₂ h_step_11590, aux_eq_lem_871 hp (j := 1) hb₂ h_step_44475 h_step_54017 h_step_11590 h_step_52062
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma aux_eq_lem_15411 (hp : 5 ≤ p) (hW : weierstrassDef_58 W .ctor_3) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 4 := by
  obtain ⟨hc, h_step_40617, h_step_54017, h_step_33588⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, h_step_19746, -⟩ := hc.aux_lem_32933
  have h : AuxNs631 W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, h_step_19746, h_step_40617⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have h_step_44475 : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := aux_lem_22639 h (by norm_num) (by norm_num)
  have h_step_11590 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    refine aux_lem_20810 ?_
    rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
    exact dvd_sub (aux_lem_13681 hb₂ h_step_44475) (dvd_mul_of_dvd_right h_step_54017 4)
  exact ⟨aux_lem_30046 hb₂ h_step_11590, aux_eq_lem_8179 hp (j := 2) hb₂ h_step_11590 h_step_54017 h_step_44475 h_step_33588
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma aux_eq_lem_6119 (hp : 5 ≤ p) (hW : weierstrassDef_58 W (.ctor_5 0)) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 6 := by
  obtain ⟨h, hd⟩ := hW
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := id h
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := aux_lem_30631 h (by norm_num) (by norm_num)
  have h_step_11590 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := aux_lem_21942 h (by norm_num) (by norm_num)
  have hcd : (p : ℤ_[p]) ^ 6 ∣ aux_sym_4929 W :=
    ⟨c₂ ^ 2 * c₄ ^ 2 - 4 * c₄ ^ 3 - 4 * c₂ ^ 3 * c₆ + 18 * c₂ * c₄ * c₆ - 27 * c₆ ^ 2, by
      rw [aux_sym_4929, h₂, h₄, h₆]
      ring⟩
  have h_step_12352 : (p : ℤ_[p]) ^ 7 ∣ W.Δ - 16 * aux_sym_4929 W :=
    ⟨-c₁ ^ 6 * c₆ * p ^ 2 + c₁ ^ 5 * c₃ * c₄ * p ^ 2 - c₁ ^ 4 * c₂ * c₃ ^ 2 * p ^ 2
      - 12 * c₁ ^ 4 * c₂ * c₆ * p + c₁ ^ 4 * c₄ ^ 2 * p + 8 * c₁ ^ 3 * c₂ * c₃ * c₄ * p
      + c₁ ^ 3 * c₃ ^ 3 * p ^ 2 + 36 * c₁ ^ 3 * c₃ * c₆ * p - 8 * c₁ ^ 2 * c₂ ^ 2 * c₃ ^ 2 * p
      - 48 * c₁ ^ 2 * c₂ ^ 2 * c₆ + 8 * c₁ ^ 2 * c₂ * c₄ ^ 2 - 30 * c₁ ^ 2 * c₃ ^ 2 * c₄ * p
      + 72 * c₁ ^ 2 * c₄ * c₆ + 16 * c₁ * c₂ ^ 2 * c₃ * c₄ + 36 * c₁ * c₂ * c₃ ^ 3 * p
      + 144 * c₁ * c₂ * c₃ * c₆ - 96 * c₁ * c₃ * c₄ ^ 2 - 16 * c₂ ^ 3 * c₃ ^ 2
      + 72 * c₂ * c₃ ^ 2 * c₄ - 27 * c₃ ^ 4 * p - 216 * c₃ ^ 2 * c₆, by
      rw [Δ, b₂, b₄, b₆, b₈, aux_sym_4929, h₁, h₂, h₃, h₄, h₆]
      ring⟩
  obtain ⟨hx, hx'⟩ := aux_lem_13019 (aux_lem_9269 hp 4 0 (by norm_num) : IsUnit (16 : ℤ_[p]))
    hcd hd 1
  rw [one_mul, pow_one] at hx hx'
  rw [← add_sub_cancel (16 * aux_sym_4929 W) W.Δ]
  exact ⟨aux_lem_30046 hb₂ h_step_11590, aux_eq_lem_13982 hx hx' h_step_12352⟩

private lemma aux_eq_lem_3978 (hp : 5 ≤ p) (hW : weierstrassDef_58 W .ctor) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 8 := by
  obtain ⟨h, h_step_33588⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := aux_lem_30631 h (by norm_num) (by norm_num)
  have h_step_11590 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := aux_lem_21942 h (by norm_num) (by norm_num)
  have h_step_44475 : (p : ℤ_[p]) ^ 4 ∣ W.b₆ := aux_lem_22639 h (by norm_num) (by norm_num)
  have h_step_54017 : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    aux_lem_20134 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨aux_lem_30046 hb₂ h_step_11590, aux_eq_lem_8179 hp (j := 4) hb₂ h_step_11590 h_step_54017 h_step_44475 h_step_33588
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma aux_eq_lem_5734 (hp : 5 ≤ p) (hW : weierstrassDef_58 W .ctor_2) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 9 := by
  obtain ⟨h, h_step_5415⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := aux_lem_30631 h (by norm_num) (by norm_num)
  have h_step_11590 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := aux_lem_21942 h (by norm_num) (by norm_num)
  have h_step_44475 : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := aux_lem_22639 h (by norm_num) (by norm_num)
  have h_step_54017 : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    aux_lem_20134 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_step_52062 : ¬ (p : ℤ_[p]) ^ 4 ∣ W.b₄ := by
    rw [b₄]
    refine aux_lem_2068 ?_ (aux_lem_13681 h.1 h.2.2.1)
    rwa [(aux_lem_9269 hp 1 0 (by norm_num) : IsUnit (2 : ℤ_[p])).dvd_mul_left]
  exact ⟨aux_lem_30046 hb₂ h_step_11590, aux_eq_lem_871 hp (j := 3) hb₂ h_step_44475 h_step_54017 h_step_11590 h_step_52062
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma aux_eq_lem_5125 (hp : 5 ≤ p) (hW : weierstrassDef_58 W .ctor_10) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 10 := by
  obtain ⟨h, h_step_562⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := aux_lem_30631 h (by norm_num) (by norm_num)
  have h_step_11590 : (p : ℤ_[p]) ^ 4 ∣ W.b₄ := aux_lem_21942 h (by norm_num) (by norm_num)
  have h_step_44475 : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := aux_lem_22639 h (by norm_num) (by norm_num)
  have h_step_54017 : (p : ℤ_[p]) ^ 7 ∣ W.b₈ :=
    aux_lem_20134 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_step_33588 : ¬ (p : ℤ_[p]) ^ 6 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine aux_lem_2068 ?_ (aux_lem_19328 h.2.2.1 2)
    rwa [(aux_lem_9269 hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨aux_lem_30046 hb₂ h_step_11590, aux_eq_lem_8179 hp (j := 5) hb₂ h_step_11590 h_step_54017 h_step_44475 h_step_33588
    (by norm_num) (by norm_num) (by norm_num)⟩

end Symbols

theorem aux_lem_30276 : weierstrassPrimeDef_8 := by
  intro p _ hp W κ hI h_step_33333 _ hW
  cases κ with
  | ctor_4 n => exact absurd rfl (hI n)
  | ctor_8 => exact aux_eq_lem_1231 hp hW
  | ctor_9 => exact aux_eq_lem_3873 hp hW
  | ctor_3 => exact aux_eq_lem_15411 hp hW
  | ctor_5 n =>
    cases n with
    | zero => exact aux_eq_lem_6119 hp hW
    | succ n => exact absurd rfl (h_step_33333 n)
  | ctor => exact aux_eq_lem_3978 hp hW
  | ctor_2 => exact aux_eq_lem_5734 hp hW
  | ctor_10 => exact aux_eq_lem_5125 hp hW

end AuxNs3019.AuxNs531
