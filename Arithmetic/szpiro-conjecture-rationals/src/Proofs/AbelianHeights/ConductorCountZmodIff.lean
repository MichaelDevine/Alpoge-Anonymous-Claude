module
public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

public section

namespace Corollaries.ConductorCount

open WeierstrassCurve PadicInt

variable {p : ℕ} [Fact p.Prime]

private def IsZmodIffPred {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2

private lemma ideal_zmod_iff_lem_6 {x : ℤ_[p]} : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

private lemma zmod_eq_zero_lem_26 : toZMod (p : ℤ_[p]) = 0 := ideal_zmod_iff_lem_6.2 dvd_rfl

private lemma abelian_heights_dvd_lem_224 {u v : ℤ_[p]} (k : ℕ)
    (h : (p : ℤ_[p]) ^ k * u = (p : ℤ_[p]) ^ (k + 1) * v) : (p : ℤ_[p]) ∣ u := by
  refine ⟨v, mul_left_cancel₀ (pow_ne_zero k ?_) (by rw [h]; ring)⟩
  exact_mod_cast (Fact.out : p.Prime).ne_zero

private lemma abelian_heights_dvd_lem_182 {a b c a' b' c' : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a - a')
    (hb : (p : ℤ_[p]) ∣ b - b') (hc : (p : ℤ_[p]) ∣ c - c') :
    (p : ℤ_[p]) ∣ IsZmodIffPred a b c - IsZmodIffPred a' b' c' := by
  rw [← ideal_zmod_iff_lem_6, map_sub] at ha hb hc ⊢
  rw [sub_eq_zero] at ha hb hc ⊢
  simp only [IsZmodIffPred, map_sub, map_add, map_mul, map_pow, map_ofNat, ha, hb, hc]

private lemma abelian_heights_eq_lem_3086 (W : WeierstrassCurve ℤ_[p]) (r s t : ℤ_[p]) :
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₁ = W.a₁ + 2 * s ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ = W.a₂ - s * W.a₁ + 3 * r - s ^ 2 ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₃ = W.a₃ + r * W.a₁ + 2 * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₄ =
      W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₆ =
      W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ := by
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul, and_self]

private lemma abelian_heights_dvd_lem_86 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : HasCoefficientOrders W 1 1 2 2 3)
    (hW' : HasCoefficientOrders ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3) :
    (p : ℤ_[p]) ∣ r ∧ (p : ℤ_[p]) ∣ s ∧ (p : ℤ_[p]) ^ 2 ∣ t := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := abelian_heights_eq_lem_3086 W r s t
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, h_exists_hyp_70⟩, ⟨A₄, h_step_hyp_28442⟩, ⟨h_step_hyp_17142, h_step_hyp_55728⟩⟩ := hW
  obtain ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, ⟨B₃, h_not_hyp_12⟩, ⟨B₄, h_step_hyp_41802⟩, ⟨h_step_hyp_57492, h_step_hyp_62860⟩⟩ := hW'
  rw [h₁, hA₁] at hB₁
  rw [h₂, hA₁, hA₂] at hB₂
  rw [h₃, hA₁, h_exists_hyp_70] at h_not_hyp_12
  rw [h₄, hA₁, hA₂, h_exists_hyp_70, h_step_hyp_28442] at h_step_hyp_41802
  rw [h₆, hA₁, hA₂, h_exists_hyp_70, h_step_hyp_28442, h_step_hyp_55728] at h_step_hyp_62860
  have e₁ := congrArg toZMod hB₁
  have e₃ := congrArg toZMod h_not_hyp_12
  have e₄ := congrArg toZMod h_step_hyp_41802
  have e₆ := congrArg toZMod h_step_hyp_62860
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, zmod_eq_zero_lem_26] at e₁ e₃ e₄ e₆
  have hr : (p : ℤ_[p]) ∣ r := by
    rw [← ideal_zmod_iff_lem_6, ← pow_eq_zero_iff (n := 4) (by norm_num)]
    linear_combination (3 * toZMod r ^ 2 + 2 * toZMod s * toZMod t) * e₄ +
      2 * toZMod s * toZMod t ^ 2 * e₁ - 8 * toZMod r * e₆ - 4 * toZMod r * toZMod t * e₃
  obtain ⟨x, rfl⟩ := hr
  have e₂ := congrArg toZMod hB₂
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, zmod_eq_zero_lem_26] at e₂ e₆
  have hs : (p : ℤ_[p]) ∣ s := by
    rw [← ideal_zmod_iff_lem_6, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₂
  have ht : (p : ℤ_[p]) ∣ t := by
    rw [← ideal_zmod_iff_lem_6, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₆
  obtain ⟨z, rfl⟩ := ht
  have hz : (p : ℤ_[p]) ∣ z ^ 2 := abelian_heights_dvd_lem_224 2
    (v := h_step_hyp_17142 + x * A₄ + x ^ 2 * A₂ + x ^ 3 - z * A₃ - x * z * A₁ - h_step_hyp_57492) (by linear_combination -h_step_hyp_62860)
  rw [← ideal_zmod_iff_lem_6, map_pow, pow_eq_zero_iff two_ne_zero,
    ideal_zmod_iff_lem_6] at hz
  exact ⟨dvd_mul_right _ _, hs, by rw [pow_two]; exact mul_dvd_mul_left _ hz⟩

private lemma abelian_heights_dvd_lem_92 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : HasCoefficientOrders W 1 1 2 2 3)
    (hW' : HasCoefficientOrders ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3)
    (h : (p : ℤ_[p]) ^ 7 ∣ cubicDisc W) :
    (p : ℤ_[p]) ^ 7 ∣ cubicDisc ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) := by
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := abelian_heights_dvd_lem_86 hW hW'
  obtain ⟨_, h₂, _, h₄, h₆⟩ := abelian_heights_eq_lem_3086 W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, h_exists_hyp_70⟩, ⟨A₄, h_step_hyp_28442⟩, ⟨h_step_hyp_17142, h_step_hyp_55728⟩⟩ := hW
  set π : ℤ_[p] := (p : ℤ_[p])
  have hD : cubicDisc W = π ^ 6 * IsZmodIffPred A₂ A₄ h_step_hyp_17142 := by
    rw [cubicDisc, IsZmodIffPred, hA₂, h_step_hyp_28442, h_step_hyp_55728]
    ring
  have hD' : cubicDisc ((⟨1, π * x, π * y, π ^ 2 * z⟩ : VariableChange ℤ_[p]) • W) =
      π ^ 6 * IsZmodIffPred (A₂ + 3 * x + π * (-(y * A₁) - y ^ 2))
        (A₄ + 2 * x * A₂ + 3 * x ^ 2 + π * (-(y * A₃) - (z + x * y) * A₁ - 2 * y * z))
        (h_step_hyp_17142 + x * A₄ + x ^ 2 * A₂ + x ^ 3 + π * (-(z * A₃) - z ^ 2 - x * z * A₁)) := by
    rw [cubicDisc, IsZmodIffPred, h₂, h₄, h₆, hA₁, hA₂, h_exists_hyp_70, h_step_hyp_28442, h_step_hyp_55728]
    ring
  have hT : IsZmodIffPred (A₂ + 3 * x) (A₄ + 2 * x * A₂ + 3 * x ^ 2)
      (h_step_hyp_17142 + x * A₄ + x ^ 2 * A₂ + x ^ 3) = IsZmodIffPred A₂ A₄ h_step_hyp_17142 := by
    simp only [IsZmodIffPred]
    ring
  have hp : (p : ℤ_[p]) ^ 6 ≠ 0 := pow_ne_zero 6 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [hD, pow_succ, mul_dvd_mul_iff_left hp] at h
  rw [hD', pow_succ]
  refine mul_dvd_mul_left _ ?_
  rw [← hT] at h
  refine (dvd_sub_left h).1 (abelian_heights_dvd_lem_182 ?_ ?_ ?_) <;>
    exact ⟨_, add_sub_cancel_left _ _⟩

private lemma abelian_heights_dvd_lem_44 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : HasCoefficientOrders W 1 1 2 3 4)
    (hW' : HasCoefficientOrders ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 3 4)
    (h : (p : ℤ_[p]) ^ 2 ∣ W.a₂) :
    (p : ℤ_[p]) ^ 2 ∣ ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ := by
  have weaken {V : WeierstrassCurve ℤ_[p]} (hV : HasCoefficientOrders V 1 1 2 3 4) :
      HasCoefficientOrders V 1 1 2 2 3 :=
    ⟨hV.1, hV.2.1, hV.2.2.1, (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.1,
      (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.2⟩
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := abelian_heights_dvd_lem_86 (weaken hW) (weaken hW')
  obtain ⟨_, h₂, _, h₄, h₆⟩ := abelian_heights_eq_lem_3086 W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, h_exists_hyp_70⟩, ⟨A₄, h_step_hyp_28442⟩, ⟨h_step_hyp_17142, h_step_hyp_55728⟩⟩ := hW
  obtain ⟨-, -, -, ⟨B₄, h_step_hyp_41802⟩, ⟨h_step_hyp_57492, h_step_hyp_62860⟩⟩ := hW'
  rw [h₄, hA₁, hA₂, h_exists_hyp_70, h_step_hyp_28442] at h_step_hyp_41802
  rw [h₆, hA₁, hA₂, h_exists_hyp_70, h_step_hyp_28442, h_step_hyp_55728] at h_step_hyp_62860
  have e₄ := abelian_heights_dvd_lem_224 2 (u := 2 * x * A₂ + 3 * x ^ 2)
    (v := B₄ - A₄ + y * A₃ + (z + x * y) * A₁ + 2 * y * z) (by linear_combination h_step_hyp_41802)
  have e₆ := abelian_heights_dvd_lem_224 3 (u := x ^ 2 * A₂ + x ^ 3)
    (v := h_step_hyp_57492 - h_step_hyp_17142 - x * A₄ + z * A₃ + z ^ 2 + x * z * A₁) (by linear_combination h_step_hyp_62860)
  rw [← ideal_zmod_iff_lem_6] at e₄ e₆
  simp only [map_add, map_mul, map_pow, map_ofNat] at e₄ e₆
  have hx : (p : ℤ_[p]) ∣ x := by
    rw [← ideal_zmod_iff_lem_6, ← pow_eq_zero_iff (n := 3) (by norm_num)]
    linear_combination toZMod x * e₄ - 2 * e₆
  obtain ⟨w, rfl⟩ := hx
  rw [h₂, hA₁, show ∀ a : ℤ_[p], a - p * y * (p ^ 1 * A₁) + 3 * (p * (p * w)) - (p * y) ^ 2 =
    a + p ^ 2 * (3 * w - y * A₁ - y ^ 2) from fun _ => by ring]
  exact dvd_add h (dvd_mul_right _ _)

theorem abelian_heights_eq_lem_2004 : IsPrimeDvdPred8 := by
  intro p _ W W' ⟨r, s, t, hW'⟩
  subst hW'
  exact ⟨abelian_heights_dvd_lem_92, abelian_heights_dvd_lem_44⟩

end Corollaries.ConductorCount
