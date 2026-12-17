module
public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma aux_lem_18551 {R : Type*} [CommRing R] {q x y : R} {k l m : ℕ}
    (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) : q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma norm_le_lem_172 {y : ℚ_[p]} {c r : ℤ_[p]}
    (h : y * (y + c) = r) : ‖y‖ ≤ 1 := by
  by_contra! hy
  have hc : ‖(c : ℚ_[p])‖ < ‖y‖ := c.2.trans_lt hy
  have hsum : ‖y + c‖ = ‖y‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hc.ne', max_eq_left hc.le]
  have hr := congrArg norm h
  rw [norm_mul, hsum] at hr
  nlinarith [r.2]

theorem aux_lem_2664 : auxDef_1338 := by
  intro h_step_30186 p _ W x y hW hodd hxy
  obtain ⟨-, h_step_34045, h_step_30172, -, h_step_2926⟩ := hW
  obtain ⟨k, hk⟩ := hodd
  by_contra! hx
  have hx1 : ‖x‖ ≤ 1 := by
    by_contra! h
    nlinarith [PadicInt.norm_le_one W.b₈]
  obtain ⟨X, rfl⟩ : ∃ X : ℤ_[p], (X : ℚ_[p]) = x := ⟨⟨x, hx1⟩, rfl⟩
  rw [Affine.equation_iff] at hxy
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, PadicInt.algebraMap_apply] at hxy
  have hy1 : ‖y‖ ≤ 1 := norm_le_lem_172 (c := W.a₁ * X + W.a₃)
    (r := X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) (by push_cast; linear_combination hxy)
  obtain ⟨Y, rfl⟩ : ∃ Y : ℤ_[p], (Y : ℚ_[p]) = y := ⟨⟨y, hy1⟩, rfl⟩
  have hXY : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆ :=
    Subtype.coe_injective (by push_cast; exact hxy)
  have h_step_24568 : (p : ℤ_[p]) ^ (2 * k + 1) ∣ W.b₈ :=
    Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation _ h_step_2926 _).2 hk.ge)
  have h_step_24319 := h_step_24568.trans h_step_34045
  have h_step_15161 := h_step_24568.trans h_step_30172
  have hX2 : (p : ℤ_[p]) ^ (2 * k + 1) ∣ X ^ 2 := by
    have hn : ‖W.b₈‖ = (p : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) := by
      rw [PadicInt.norm_eq_zpow_neg_valuation h_step_2926, hk]
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, norm_pow,
      PadicInt.norm_def, ← hn]
    exact hx
  have hX : (p : ℤ_[p]) ^ (k + 1) ∣ X := h_step_30186 p X 0 k (dvd_zero _) (by simpa [sq] using hX2)
  set A := 2 * Y + W.a₁ * X + W.a₃ with h_step_53407
  set B := 3 * X ^ 2 + 2 * W.a₂ * X + W.a₄ - W.a₁ * Y with h_step_18648
  have hA2 : A ^ 2 = 4 * X ^ 3 + W.b₂ * X ^ 2 + 2 * W.b₄ * X + W.b₆ := by
    simp only [h_step_53407, b₂, b₄, b₆]
    linear_combination 4 * hXY
  have hA : (p : ℤ_[p]) ^ (k + 1) ∣ A := by
    refine h_step_30186 p A 0 k (dvd_zero _) ?_
    rw [add_zero, ← sq, hA2]
    refine dvd_add (dvd_add (dvd_add ((hX2.trans (pow_dvd_pow X (by norm_num))).mul_left 4)
      (hX2.mul_left _)) ((h_step_24319.mul_left 2).mul_right X)) h_step_15161
  have hBA : B * (B + W.a₁ * A) = (W.a₂ + 3 * X) * A ^ 2 - W.b₈ -
      (3 * (X * W.b₆) + 3 * (X ^ 2 * W.b₄) + X * X ^ 2 * W.b₂ + 3 * (X ^ 2 * X ^ 2)) := by
    simp only [h_step_53407, h_step_18648, b₂, b₄, b₆, b₈]
    linear_combination (-12 * X - W.a₁ ^ 2 - 4 * W.a₂) * hXY
  have h_step_25448 : (p : ℤ_[p]) ^ (2 * k + 2) ∣ (W.a₂ + 3 * X) * A ^ 2 :=
    (aux_lem_18551 (by omega) hA hA).mul_left _ |>.trans (by rw [sq])
  have hR : (p : ℤ_[p]) ^ (2 * k + 2) ∣
      3 * (X * W.b₆) + 3 * (X ^ 2 * W.b₄) + X * X ^ 2 * W.b₂ + 3 * (X ^ 2 * X ^ 2) :=
    dvd_add (dvd_add (dvd_add ((aux_lem_18551 (by omega) hX h_step_15161).mul_left 3)
      ((aux_lem_18551 (by omega) hX2 h_step_24319).mul_left 3))
      ((aux_lem_18551 (by omega) hX hX2).mul_right _))
      ((aux_lem_18551 (by omega) hX2 hX2).mul_left 3)
  have aux_sym_8976 : ∀ {z : ℤ_[p]}, (p : ℤ_[p]) ^ (2 * k + 2) ∣ z → (p : ℤ_[p]) ^ (2 * k + 1) ∣ z :=
    fun h ↦ (pow_dvd_pow _ (by omega)).trans h
  have hB : (p : ℤ_[p]) ^ (k + 1) ∣ B :=
    h_step_30186 p B (W.a₁ * A) k (hA.mul_left _) (hBA ▸ dvd_sub (dvd_sub (aux_sym_8976 h_step_25448) h_step_24568) (aux_sym_8976 hR))
  have h_step_45557 : (p : ℤ_[p]) ^ (2 * k + 2) ∣ B * (B + W.a₁ * A) :=
    aux_lem_18551 (by omega) hB (dvd_add hB (hA.mul_left _))
  have h_step_21241 : (p : ℤ_[p]) ^ (2 * k + 2) ∣ W.b₈ := by
    convert dvd_sub (dvd_sub h_step_25448 hR) h_step_45557 using 1
    rw [hBA]
    ring
  have := (PadicInt.mem_span_pow_iff_le_valuation _ h_step_2926 _).1 (Ideal.mem_span_singleton.2 h_step_21241)
  omega

end AuxNs3019
