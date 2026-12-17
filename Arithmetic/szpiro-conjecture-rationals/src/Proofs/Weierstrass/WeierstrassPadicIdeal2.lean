module
public import Proofs.Weierstrass.WeierstrassPrime3

public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve PadicInt

variable {p : ℕ} [Fact p.Prime]

private def auxDef_2612 {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2

private lemma aux_iff_lem_2096 {x : ℤ_[p]} : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

private lemma aux_eq_zero_lem_710 : toZMod (p : ℤ_[p]) = 0 := aux_iff_lem_2096.2 dvd_rfl

private lemma aux_lem_33169 {u v : ℤ_[p]} (k : ℕ)
    (h : (p : ℤ_[p]) ^ k * u = (p : ℤ_[p]) ^ (k + 1) * v) : (p : ℤ_[p]) ∣ u := by
  refine ⟨v, mul_left_cancel₀ (pow_ne_zero k ?_) (by rw [h]; ring)⟩
  exact_mod_cast (Fact.out : p.Prime).ne_zero

private lemma aux_lem_27067 {a b c a' b' c' : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a - a')
    (hb : (p : ℤ_[p]) ∣ b - b') (hc : (p : ℤ_[p]) ∣ c - c') :
    (p : ℤ_[p]) ∣ auxDef_2612 a b c - auxDef_2612 a' b' c' := by
  rw [← aux_iff_lem_2096, map_sub] at ha hb hc ⊢
  rw [sub_eq_zero] at ha hb hc ⊢
  simp only [auxDef_2612, map_sub, map_add, map_mul, map_pow, map_ofNat, ha, hb, hc]

private lemma eq_of_weierstrass_lem_92 (W : WeierstrassCurve ℤ_[p]) (r s t : ℤ_[p]) :
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₁ = W.a₁ + 2 * s ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ = W.a₂ - s * W.a₁ + 3 * r - s ^ 2 ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₃ = W.a₃ + r * W.a₁ + 2 * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₄ =
      W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₆ =
      W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ := by
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul, and_self]

private lemma of_weierstrass_lem_31 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : AuxNs631 W 1 1 2 2 3)
    (hW' : AuxNs631 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3) :
    (p : ℤ_[p]) ∣ r ∧ (p : ℤ_[p]) ∣ s ∧ (p : ℤ_[p]) ^ 2 ∣ t := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := eq_of_weierstrass_lem_92 W r s t
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, h_step_6807⟩, ⟨A₄, h_step_25145⟩, ⟨h_step_15126, h_step_49350⟩⟩ := hW
  obtain ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, ⟨B₃, h_step_1611⟩, ⟨B₄, h_step_36888⟩, ⟨h_step_50884, h_step_55643⟩⟩ := hW'
  rw [h₁, hA₁] at hB₁
  rw [h₂, hA₁, hA₂] at hB₂
  rw [h₃, hA₁, h_step_6807] at h_step_1611
  rw [h₄, hA₁, hA₂, h_step_6807, h_step_25145] at h_step_36888
  rw [h₆, hA₁, hA₂, h_step_6807, h_step_25145, h_step_49350] at h_step_55643
  have e₁ := congrArg toZMod hB₁
  have e₃ := congrArg toZMod h_step_1611
  have e₄ := congrArg toZMod h_step_36888
  have e₆ := congrArg toZMod h_step_55643
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aux_eq_zero_lem_710] at e₁ e₃ e₄ e₆
  have hr : (p : ℤ_[p]) ∣ r := by
    rw [← aux_iff_lem_2096, ← pow_eq_zero_iff (n := 4) (by norm_num)]
    linear_combination (3 * toZMod r ^ 2 + 2 * toZMod s * toZMod t) * e₄ +
      2 * toZMod s * toZMod t ^ 2 * e₁ - 8 * toZMod r * e₆ - 4 * toZMod r * toZMod t * e₃
  obtain ⟨x, rfl⟩ := hr
  have e₂ := congrArg toZMod hB₂
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aux_eq_zero_lem_710] at e₂ e₆
  have hs : (p : ℤ_[p]) ∣ s := by
    rw [← aux_iff_lem_2096, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₂
  have ht : (p : ℤ_[p]) ∣ t := by
    rw [← aux_iff_lem_2096, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₆
  obtain ⟨z, rfl⟩ := ht
  have hz : (p : ℤ_[p]) ∣ z ^ 2 := aux_lem_33169 2
    (v := h_step_15126 + x * A₄ + x ^ 2 * A₂ + x ^ 3 - z * A₃ - x * z * A₁ - h_step_50884) (by linear_combination -h_step_55643)
  rw [← aux_iff_lem_2096, map_pow, pow_eq_zero_iff two_ne_zero,
    aux_iff_lem_2096] at hz
  exact ⟨dvd_mul_right _ _, hs, by rw [pow_two]; exact mul_dvd_mul_left _ hz⟩

private lemma of_weierstrass_lem_35 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : AuxNs631 W 1 1 2 2 3)
    (hW' : AuxNs631 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3)
    (h : (p : ℤ_[p]) ^ 7 ∣ aux_sym_4929 W) :
    (p : ℤ_[p]) ^ 7 ∣ aux_sym_4929 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) := by
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := of_weierstrass_lem_31 hW hW'
  obtain ⟨_, h₂, _, h₄, h₆⟩ := eq_of_weierstrass_lem_92 W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, h_step_6807⟩, ⟨A₄, h_step_25145⟩, ⟨h_step_15126, h_step_49350⟩⟩ := hW
  set π : ℤ_[p] := (p : ℤ_[p])
  have hD : aux_sym_4929 W = π ^ 6 * auxDef_2612 A₂ A₄ h_step_15126 := by
    rw [aux_sym_4929, auxDef_2612, hA₂, h_step_25145, h_step_49350]
    ring
  have hD' : aux_sym_4929 ((⟨1, π * x, π * y, π ^ 2 * z⟩ : VariableChange ℤ_[p]) • W) =
      π ^ 6 * auxDef_2612 (A₂ + 3 * x + π * (-(y * A₁) - y ^ 2))
        (A₄ + 2 * x * A₂ + 3 * x ^ 2 + π * (-(y * A₃) - (z + x * y) * A₁ - 2 * y * z))
        (h_step_15126 + x * A₄ + x ^ 2 * A₂ + x ^ 3 + π * (-(z * A₃) - z ^ 2 - x * z * A₁)) := by
    rw [aux_sym_4929, auxDef_2612, h₂, h₄, h₆, hA₁, hA₂, h_step_6807, h_step_25145, h_step_49350]
    ring
  have hT : auxDef_2612 (A₂ + 3 * x) (A₄ + 2 * x * A₂ + 3 * x ^ 2)
      (h_step_15126 + x * A₄ + x ^ 2 * A₂ + x ^ 3) = auxDef_2612 A₂ A₄ h_step_15126 := by
    simp only [auxDef_2612]
    ring
  have hp : (p : ℤ_[p]) ^ 6 ≠ 0 := pow_ne_zero 6 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [hD, pow_succ, mul_dvd_mul_iff_left hp] at h
  rw [hD', pow_succ]
  refine mul_dvd_mul_left _ ?_
  rw [← hT] at h
  refine (dvd_sub_left h).1 (aux_lem_27067 ?_ ?_ ?_) <;>
    exact ⟨_, add_sub_cancel_left _ _⟩

private lemma of_weierstrass_lem_21 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : AuxNs631 W 1 1 2 3 4)
    (hW' : AuxNs631 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 3 4)
    (h : (p : ℤ_[p]) ^ 2 ∣ W.a₂) :
    (p : ℤ_[p]) ^ 2 ∣ ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ := by
  have weaken {V : WeierstrassCurve ℤ_[p]} (hV : AuxNs631 V 1 1 2 3 4) :
      AuxNs631 V 1 1 2 2 3 :=
    ⟨hV.1, hV.2.1, hV.2.2.1, (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.1,
      (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.2⟩
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := of_weierstrass_lem_31 (weaken hW) (weaken hW')
  obtain ⟨_, h₂, _, h₄, h₆⟩ := eq_of_weierstrass_lem_92 W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, h_step_6807⟩, ⟨A₄, h_step_25145⟩, ⟨h_step_15126, h_step_49350⟩⟩ := hW
  obtain ⟨-, -, -, ⟨B₄, h_step_36888⟩, ⟨h_step_50884, h_step_55643⟩⟩ := hW'
  rw [h₄, hA₁, hA₂, h_step_6807, h_step_25145] at h_step_36888
  rw [h₆, hA₁, hA₂, h_step_6807, h_step_25145, h_step_49350] at h_step_55643
  have e₄ := aux_lem_33169 2 (u := 2 * x * A₂ + 3 * x ^ 2)
    (v := B₄ - A₄ + y * A₃ + (z + x * y) * A₁ + 2 * y * z) (by linear_combination h_step_36888)
  have e₆ := aux_lem_33169 3 (u := x ^ 2 * A₂ + x ^ 3)
    (v := h_step_50884 - h_step_15126 - x * A₄ + z * A₃ + z ^ 2 + x * z * A₁) (by linear_combination h_step_55643)
  rw [← aux_iff_lem_2096] at e₄ e₆
  simp only [map_add, map_mul, map_pow, map_ofNat] at e₄ e₆
  have hx : (p : ℤ_[p]) ∣ x := by
    rw [← aux_iff_lem_2096, ← pow_eq_zero_iff (n := 3) (by norm_num)]
    linear_combination toZMod x * e₄ - 2 * e₆
  obtain ⟨w, rfl⟩ := hx
  rw [h₂, hA₁, show ∀ a : ℤ_[p], a - p * y * (p ^ 1 * A₁) + 3 * (p * (p * w)) - (p * y) ^ 2 =
    a + p ^ 2 * (3 * w - y * A₁ - y ^ 2) from fun _ => by ring]
  exact dvd_add h (dvd_mul_right _ _)

theorem aux_lem_20621 : weierstrassPrimeDef_10 := by
  intro p _ W W' ⟨r, s, t, hW'⟩
  subst hW'
  exact ⟨of_weierstrass_lem_35, of_weierstrass_lem_21⟩

end AuxNs3019.AuxNs531
