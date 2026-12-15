module

public import Proofs.WittSubspace.CorollariesWittSubspaceEqPart5

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

private theorem zmod_iff_lem_70 (n : ℕ) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ n ∣ x ↔ PadicInt.toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat]

private theorem zmod_iff_lem_10 (x : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ x ↔ PadicInt.toZModPow 1 x = 0 := by
  rw [← zmod_iff_lem_70, pow_one]

private theorem abelian_heights_exists_lem_110 (x : ℤ_[2]) :
    ∃ k, x = 2 * k ∨ x = 2 * k + 1 := by
  have h : ∀ z : ZMod (2 ^ 1), z = 0 ∨ z = 1 := by decide
  rcases h (PadicInt.toZModPow 1 x) with h | h
  · obtain ⟨k, hk⟩ := (zmod_iff_lem_10 x).2 h
    exact ⟨k, .inl hk⟩
  · obtain ⟨k, hk⟩ :=
      (zmod_iff_lem_10 (x - 1)).2 (by rw [map_sub, map_one, h, sub_self])
    exact ⟨k, .inr (by rw [← hk, sub_add_cancel])⟩

private theorem zmod_le_lem_94 (k : ℤ_[2]) : ¬ (2 : ℤ_[2]) ∣ 2 * k + 1 := by
  rw [zmod_iff_lem_10]
  simp only [map_add, map_mul, map_ofNat, map_one]
  generalize PadicInt.toZModPow 1 k = a
  revert a
  decide

private theorem abelian_heights_dvd_lem_178 {j k n : ℕ} {x : ℤ_[2]} (h : ¬ (2 : ℤ_[2]) ^ k ∣ x)
    (hn : j + k ≤ n) : ¬ (2 : ℤ_[2]) ^ n ∣ 2 ^ j * x := by
  intro hx
  have := (pow_dvd_pow 2 hn).trans hx
  rw [pow_add] at this
  exact h ((mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)).1 this)

private noncomputable def abelianHeightsDef_720 (A B C : ℤ_[2]) : ℤ_[2] :=
  A ^ 2 * B ^ 2 - 4 * B ^ 3 - 4 * A ^ 3 * C + 18 * A * B * C - 27 * C ^ 2

private theorem abelian_heights_eq_lem_1808 (W : WeierstrassCurve ℤ_[2]) {α γ : ℤ_[2]} (h₁ : W.a₁ = 2 * α)
    (h₃ : W.a₃ = 2 * γ) :
    W.Δ = 2 ^ 4 * abelianHeightsDef_720 (W.a₂ + α ^ 2) (W.a₄ + 2 * α * γ) (W.a₆ + γ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, abelianHeightsDef_720, h₁, h₃]
  ring

private theorem abelian_heights_eq_lem_1162 (W : WeierstrassCurve ℤ_[2]) {γ : ℤ_[2]} (h₃ : W.a₃ = 2 * γ) :
    W.b₆ = 4 * (W.a₆ + γ ^ 2) := by
  simp only [b₆, h₃]
  ring

private theorem abelian_heights_eq_lem_1306 (W : WeierstrassCurve ℤ_[2]) {α γ : ℤ_[2]} (h₁ : W.a₁ = 2 * α)
    (h₃ : W.a₃ = 2 * γ) :
    W.b₈ = 4 * (W.a₂ + α ^ 2) * (W.a₆ + γ ^ 2) - (W.a₄ + 2 * α * γ) ^ 2 := by
  simp only [b₈, h₁, h₃]
  ring

private theorem abelian_heights_dvd_lem_20 (A b c : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ^ 1 ∣ abelianHeightsDef_720 A (2 * b) (2 * c + 1) := by
  rw [zmod_iff_lem_70]
  simp only [abelianHeightsDef_720, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  generalize PadicInt.toZModPow 1 A = x
  generalize PadicInt.toZModPow 1 b = y
  generalize PadicInt.toZModPow 1 c = z
  revert x y z
  decide

private theorem abelian_heights_dvd_lem_130 (A b c : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ^ 4 ∣ abelianHeightsDef_720 A (2 * b) (2 * (2 * c + 1)) := by
  have h : abelianHeightsDef_720 A (2 * b) (2 * (2 * c + 1)) = 2 ^ 2 * (A ^ 2 * b ^ 2 - 8 * b ^ 3 -
      2 * A ^ 3 * (2 * c + 1) + 18 * A * b * (2 * c + 1) - 27 * (2 * c + 1) ^ 2) := by
    simp only [abelianHeightsDef_720]
    ring
  rw [h]
  refine abelian_heights_dvd_lem_178 (k := 2) ?_ le_rfl
  rw [zmod_iff_lem_70]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  generalize PadicInt.toZModPow 2 A = x
  generalize PadicInt.toZModPow 2 b = y
  generalize PadicInt.toZModPow 2 c = z
  revert x y z
  decide

private theorem abelian_heights_dvd_lem_176 (a s t u : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ^ 5 ∣ abelianHeightsDef_720 (a ^ 2 + 2 * s) (4 * (a + 2 * t)) (4 * (2 * u + 1)) := by
  have h : abelianHeightsDef_720 (a ^ 2 + 2 * s) (4 * (a + 2 * t)) (4 * (2 * u + 1)) =
      2 ^ 4 * ((a ^ 2 + 2 * s) ^ 2 * (a + 2 * t) ^ 2 - 16 * (a + 2 * t) ^ 3 -
        (a ^ 2 + 2 * s) ^ 3 * (2 * u + 1) + 18 * (a ^ 2 + 2 * s) * (a + 2 * t) * (2 * u + 1) -
        27 * (2 * u + 1) ^ 2) := by
    simp only [abelianHeightsDef_720]
    ring
  rw [h]
  refine abelian_heights_dvd_lem_178 (k := 1) ?_ le_rfl
  rw [zmod_iff_lem_70]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  generalize PadicInt.toZModPow 1 a = w
  generalize PadicInt.toZModPow 1 s = x
  generalize PadicInt.toZModPow 1 t = y
  generalize PadicInt.toZModPow 1 u = z
  revert w x y z
  decide

private theorem abelian_heights_dvd_lem_100 {W : WeierstrassCurve ℤ_[2]} (h : (2 : ℤ_[2]) ∣ W.b₂) :
    (2 : ℤ_[2]) ∣ W.a₁ := by
  obtain ⟨k, hk | hk⟩ := abelian_heights_exists_lem_110 W.a₁
  · exact ⟨k, hk⟩
  · refine absurd h ?_
    rw [show W.b₂ = 2 * (2 * k ^ 2 + 2 * k + 2 * W.a₂) + 1 by simp only [b₂, hk]; ring]
    exact zmod_le_lem_94 _

private theorem abelian_heights_eq_lem_3022 : IsPrimeDvdPred20 2 .val_fld_5436 9 := by
  rintro W ⟨⟨h₃, h₄, h₆, h₂⟩, hn⟩
  simp only [Nat.cast_ofNat] at h₃ h₄ h₆ h₂ hn ⊢
  obtain ⟨α, h₁⟩ := abelian_heights_dvd_lem_100 h₂
  obtain ⟨γ, h₃⟩ := h₃
  obtain ⟨δ, h₄⟩ := h₄
  obtain ⟨ε, h₆⟩ := h₆
  obtain ⟨e, he | he⟩ := abelian_heights_exists_lem_110 ε
  · exact absurd ⟨e, by rw [h₆, he]; ring⟩ hn
  rw [abelian_heights_eq_lem_1808 W h₁ h₃, h₄, h₆, he]
  obtain ⟨g, hg | hg⟩ := abelian_heights_exists_lem_110 γ
  · subst hg
    refine abelian_heights_dvd_lem_178 (k := 4) ?_ (by norm_num)
    convert abelian_heights_dvd_lem_130 (W.a₂ + α ^ 2) (δ + 2 * α * g) (e + g ^ 2) using 3 <;>
      ring
  · subst hg
    refine abelian_heights_dvd_lem_178 (k := 1) ?_ (by norm_num)
    convert abelian_heights_dvd_lem_20 (W.a₂ + α ^ 2) (δ + α * (2 * g + 1))
      (2 * e + 1 + 2 * g ^ 2 + 2 * g) using 3 <;> ring

private theorem abelian_heights_eq_lem_1624 : IsPrimeDvdPred20 2 .val_fld_2224 11 := by
  rintro W ⟨⟨h₃, -, -, h₂⟩, -, h₈, h₆⟩
  simp only [Nat.cast_ofNat] at h₃ h₂ h₈ h₆ ⊢
  obtain ⟨α, h₁⟩ := abelian_heights_dvd_lem_100 h₂
  obtain ⟨γ, h₃⟩ := h₃
  rw [abelian_heights_eq_lem_1162 W h₃] at h₆
  rw [abelian_heights_eq_lem_1306 W h₁ h₃] at h₈
  obtain ⟨c, hc | hc⟩ := abelian_heights_exists_lem_110 (W.a₆ + γ ^ 2)
  · exact absurd ⟨c, by rw [hc]; ring⟩ h₆
  obtain ⟨b, hb | hb⟩ := abelian_heights_exists_lem_110 (W.a₄ + 2 * α * γ)
  · rw [abelian_heights_eq_lem_1808 W h₁ h₃, hb, hc]
    exact abelian_heights_dvd_lem_178 (abelian_heights_dvd_lem_20 _ b c) (by norm_num)
  · refine absurd ((dvd_pow_self 2 three_ne_zero).trans h₈) ?_
    rw [hb, show 4 * (W.a₂ + α ^ 2) * (W.a₆ + γ ^ 2) - (2 * b + 1) ^ 2 =
      2 * (2 * (W.a₂ + α ^ 2) * (W.a₆ + γ ^ 2) - 2 * b ^ 2 - 2 * b - 1) + 1 by ring]
    exact zmod_le_lem_94 _

private theorem abs_eq_lem_1270 : IsPrimeDvdPred20 2 .val_fld_1134 15 := by
  rintro W ⟨⟨⟨α, h₁⟩, ⟨β, h₂⟩, ⟨γ, h₃⟩, ⟨δ, h₄⟩, ⟨ε, h₆⟩⟩, hb⟩
  simp only [Nat.cast_ofNat] at h₁ h₂ h₃ h₄ h₆ hb ⊢
  obtain ⟨g, hg | hg⟩ := abelian_heights_exists_lem_110 γ
  · refine absurd ⟨2 * g ^ 2 + 2 * ε, ?_⟩ hb
    simp only [b₆, h₃, h₆, hg]
    ring
  subst hg
  rw [abelian_heights_eq_lem_1808 W (α := α) (γ := 2 * (2 * g + 1)) (by rw [h₁, pow_one]) (by rw [h₃]; ring),
    h₂, h₄, h₆]
  refine abelian_heights_dvd_lem_178 (k := 5) ?_ (by norm_num)
  convert abelian_heights_dvd_lem_176 α (2 * β) (δ + α * g) (2 * ε + 2 * g ^ 2 + 2 * g)
    using 3 <;> ring

theorem abelian_heights_eq_lem_1964 : IsWittSubspaceEqPred1210 :=
  ⟨abelian_heights_eq_lem_3022, abelian_heights_eq_lem_1624, abs_eq_lem_1270⟩

end Corollaries
