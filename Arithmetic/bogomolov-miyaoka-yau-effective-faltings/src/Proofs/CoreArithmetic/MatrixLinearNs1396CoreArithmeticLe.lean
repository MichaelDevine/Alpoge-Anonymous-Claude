module
public import Proofs.ArtinGalois.MatrixLinearNs1396DiscrFinrankStruct

public section

namespace Arithmetic2.CurveReduction.MatrixLinearNs1396

private lemma core_arithmetic_le_lem_780 (t e : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ((t : ℝ) * x) ^ e ≤ ((t ^ e + e : ℕ) : ℝ) * x ^ (t ^ e + e) := by
  rw [mul_pow]
  gcongr
  · push_cast
    linarith [show (0 : ℝ) ≤ e from e.cast_nonneg]
  · omega

private lemma convex_measure_le_lem_2408 {n x y : ℝ} {k a : ℕ} (hn : n ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 1 ≤ y) (hka : k < a) : n * x ^ k ≤ y ^ a :=
  calc n * x ^ k ≤ y * y ^ k := by gcongr
    _ = y ^ (k + 1) := by ring
    _ ≤ y ^ a := pow_le_pow_right₀ hy hka

theorem core_arithmetic_eq_lem_17736 : IsArtinGaloisExistsPred160 := by
  intro d m h_eq_hyp_3782 c'
  set a := h_eq_hyp_3782 + c' + 1
  set b := (a + 1) * (d + 1)
  set e := d + 2 * a + b + 3
  set t := 10 + h_eq_hyp_3782 + c' + m
  refine ⟨t ^ e + e, fun D hD κ C' h_le_hyp_2576 hκ val_fld_5610 hC => ?_⟩
  set x : ℝ := (D : ℝ)
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hD
  set y : ℝ := t * x
  have ht : (10 + h_eq_hyp_3782 + c' + m : ℝ) ≤ y := by
    have : ((10 + h_eq_hyp_3782 + c' + m : ℕ) : ℝ) * 1 ≤ t * x := by gcongr
    push_cast at this
    linarith
  have h_mem_hyp_1262 : (h_eq_hyp_3782 : ℝ) ≤ y := by linarith [(c' : ℕ).cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hc' : (c' : ℝ) ≤ y := by linarith [h_eq_hyp_3782.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hm : (m : ℝ) ≤ y := by linarith [h_eq_hyp_3782.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have h_le_hyp_7702 : 10 ≤ y := by linarith [h_eq_hyp_3782.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have hy : 1 ≤ y := by linarith
  have hxy : x ≤ y := by
    have : 1 * x ≤ t * x := by gcongr; push_cast [t]; linarith
    linarith
  have h_le_hyp_14452 : κ ≤ y ^ a := hκ.trans (convex_measure_le_lem_2408 h_mem_hyp_1262 (by linarith) hxy hy (by omega))
  have h_eq_hyp_934 : C' ≤ y ^ a := hC.trans (convex_measure_le_lem_2408 hc' (by linarith) hxy hy (by omega))
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by
    have : 0 < ⌈8 * κ⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
    exact_mod_cast Nat.one_le_pow _ _ this
  have h_step_hyp_38968 : (Q : ℝ) ≤ y ^ ((a + 1) * d) := by
    have hceil : (⌈8 * κ⌉₊ : ℝ) ≤ y ^ (a + 1) :=
      calc (⌈8 * κ⌉₊ : ℝ) ≤ 9 * κ := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * κ)]
        _ ≤ y * y ^ a := by gcongr; linarith
        _ = y ^ (a + 1) := by ring
    rw [pow_mul]
    push_cast [Q]
    gcongr
  have hW : 2 + 8 * Q * κ ≤ y ^ b :=
    calc 2 + 8 * Q * κ ≤ 10 * Q * κ := by nlinarith
      _ ≤ y * y ^ ((a + 1) * d) * y ^ a := by gcongr
      _ = y ^ b := by ring
  have h2 : (2 : ℝ) ^ d * x ≤ y ^ (d + 1) :=
    calc (2 : ℝ) ^ d * x ≤ y ^ d * y := by gcongr; linarith
      _ = y ^ (d + 1) := by ring
  have hy1 : ∀ k : ℕ, (1 : ℝ) ≤ y ^ k := fun k => one_le_pow₀ hy
  have val_fld_5594 : 0 ≤ C' := by linarith
  have h_prod_ne_zero_hyp_6 : 0 ≤ 2 + 8 * (Q : ℝ) * κ := by positivity
  have h_card_le_hyp_212 := core_arithmetic_le_lem_780 t e hx
  constructor
  · calc (2 : ℝ) ^ d * x * (1 + m * C' * ((2 + 8 * Q * κ) * C'))
        ≤ y ^ (d + 1) * (y ^ (2 * a + b + 1) + y ^ (2 * a + b + 1)) := by
          gcongr
          · exact hy1 _
          · calc (m : ℝ) * C' * ((2 + 8 * Q * κ) * C') ≤ y * y ^ a * (y ^ b * y ^ a) := by gcongr
              _ = y ^ (2 * a + b + 1) := by ring
      _ ≤ y ^ (d + 1) * (y * y ^ (2 * a + b + 1)) := by rw [← two_mul]; gcongr; linarith
      _ = y ^ e := by ring
      _ ≤ _ := h_card_le_hyp_212
  · calc (2 : ℝ) ^ d * x * (c' * x ^ c') ≤ y ^ (d + 1) * y ^ a := by
          gcongr
          exact convex_measure_le_lem_2408 hc' (by linarith) hxy hy (by omega)
      _ = y ^ (d + 1 + a) := by ring
      _ ≤ y ^ e := pow_le_pow_right₀ hy (by omega)
      _ ≤ _ := h_card_le_hyp_212

end Arithmetic2.CurveReduction.MatrixLinearNs1396
