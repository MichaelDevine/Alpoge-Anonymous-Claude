module
public import Proofs.Finset.FinsetCardSumLe8

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_3096.AuxNs3460

private lemma aux_le_lem_6297 (t e : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ((t : ℝ) * x) ^ e ≤ ((t ^ e + e : ℕ) : ℝ) * x ^ (t ^ e + e) := by
  rw [mul_pow]
  gcongr
  · push_cast
    linarith [show (0 : ℝ) ≤ e from e.cast_nonneg]
  · omega

private lemma aux_le_lem_8706 {n x y : ℝ} {k a : ℕ} (hn : n ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 1 ≤ y) (hka : k < a) : n * x ^ k ≤ y ^ a :=
  calc n * x ^ k ≤ y * y ^ k := by gcongr
    _ = y ^ (k + 1) := by ring
    _ ≤ y ^ a := pow_le_pow_right₀ hy hka

private def auxDef_9664 (d h_step_21435 c' : ℕ) : ℕ :=
  d + 2 * (h_step_21435 + c' + 1) + (h_step_21435 + c' + 1 + 1) * (d + 1) + 3

private def auxDef_1461 (d m h_step_21435 c' : ℕ) : ℕ :=
  (10 + h_step_21435 + c' + m) ^ auxDef_9664 d h_step_21435 c' + auxDef_9664 d h_step_21435 c'

private lemma aux_le_lem_8323 {d m h_step_21435 c' D : ℕ} {κ C' : ℝ} (hD : 1 ≤ D) (h_step_9480 : 1 ≤ κ)
    (hκ : κ ≤ h_step_21435 * (D : ℝ) ^ h_step_21435) (aux_sym_9197 : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (auxDef_1461 d m h_step_21435 c' : ℕ) * (D : ℝ) ^ auxDef_1461 d m h_step_21435 c' ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤
        (auxDef_1461 d m h_step_21435 c' : ℕ) * (D : ℝ) ^ auxDef_1461 d m h_step_21435 c' := by
  set a := h_step_21435 + c' + 1
  set b := (a + 1) * (d + 1)
  set e := d + 2 * a + b + 3 with he
  set t := 10 + h_step_21435 + c' + m
  have hc : auxDef_1461 d m h_step_21435 c' = t ^ e + e := rfl
  rw [hc]
  set x : ℝ := (D : ℝ)
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hD
  set y : ℝ := t * x
  have ht : (10 + h_step_21435 + c' + m : ℝ) ≤ y := by
    have : ((10 + h_step_21435 + c' + m : ℕ) : ℝ) * 1 ≤ t * x := by gcongr
    push_cast at this
    linarith
  have h_step_15435 : (h_step_21435 : ℝ) ≤ y := by linarith [(c' : ℕ).cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hc' : (c' : ℝ) ≤ y := by linarith [h_step_21435.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hm : (m : ℝ) ≤ y := by linarith [h_step_21435.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have h_step_27563 : 10 ≤ y := by linarith [h_step_21435.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have hy : 1 ≤ y := by linarith
  have hxy : x ≤ y := by
    have : 1 * x ≤ t * x := by gcongr; push_cast [t]; linarith
    linarith
  have h_step_52256 : κ ≤ y ^ a := hκ.trans (aux_le_lem_8706 h_step_15435 (by linarith) hxy hy (by omega))
  have h_step_5525 : C' ≤ y ^ a := hC.trans (aux_le_lem_8706 hc' (by linarith) hxy hy (by omega))
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d
  have h_step_8187 : (1 : ℝ) ≤ Q := by
    have : 0 < ⌈8 * κ⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
    exact_mod_cast Nat.one_le_pow _ _ this
  have h_step_34435 : (Q : ℝ) ≤ y ^ ((a + 1) * d) := by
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
  have aux_sym_9176 : 0 ≤ C' := by linarith
  have h_step_30850 : 0 ≤ 2 + 8 * (Q : ℝ) * κ := by positivity
  have h_step_26588 := aux_le_lem_6297 t e hx
  constructor
  · calc (2 : ℝ) ^ d * x * (1 + m * C' * ((2 + 8 * Q * κ) * C'))
        ≤ y ^ (d + 1) * (y ^ (2 * a + b + 1) + y ^ (2 * a + b + 1)) := by
          gcongr
          · exact hy1 _
          · calc (m : ℝ) * C' * ((2 + 8 * Q * κ) * C') ≤ y * y ^ a * (y ^ b * y ^ a) := by gcongr
              _ = y ^ (2 * a + b + 1) := by ring
      _ ≤ y ^ (d + 1) * (y * y ^ (2 * a + b + 1)) := by rw [← two_mul]; gcongr; linarith
      _ = y ^ e := by ring
      _ ≤ _ := h_step_26588
  · calc (2 : ℝ) ^ d * x * (c' * x ^ c') ≤ y ^ (d + 1) * y ^ a := by
          gcongr
          exact aux_le_lem_8706 hc' (by linarith) hxy hy (by omega)
      _ = y ^ (d + 1 + a) := by ring
      _ ≤ y ^ e := pow_le_pow_right₀ hy (by omega)
      _ ≤ _ := h_step_26588

private lemma aux_le_lem_10708 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b d m h_step_21435 c' : ℕ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (h_step_15435 : h_step_21435 ≤ G^[i] b) (hc' : c' ≤ G^[i] b) : auxDef_1461 d m h_step_21435 c' ≤ G^[i + 12] b := by
  have h1 : h_step_21435 + c' ≤ G^[i + 1] b := hG.aux_sym_266 h_step_15435 hc'
  have ha : h_step_21435 + c' + 1 ≤ G^[i + 2] b := hG.aux_le_lem_105 h1
  have aux_sym_4153 : h_step_21435 + c' + 1 + 1 ≤ G^[i + 3] b := hG.aux_le_lem_105 ha
  have aux_sym_1538 : d + 1 ≤ G^[i + 3] b := hG.up (hG.aux_le_lem_105 hd) (by omega)
  have hb : (h_step_21435 + c' + 1 + 1) * (d + 1) ≤ G^[i + 4] b := hG.aux_sym_351 aux_sym_4153 aux_sym_1538
  have h_step_30231 : 2 * (h_step_21435 + c' + 1) ≤ G^[i + 3] b := hG.aux_sym_351 (hG.aux_le_lem_107 (by norm_num)) ha
  have hda : d + 2 * (h_step_21435 + c' + 1) ≤ G^[i + 4] b := hG.aux_sym_266 (hG.up hd (by omega)) h_step_30231
  have h_step_53036 : d + 2 * (h_step_21435 + c' + 1) + (h_step_21435 + c' + 1 + 1) * (d + 1) ≤ G^[i + 5] b := hG.aux_sym_266 hda hb
  have he : auxDef_9664 d h_step_21435 c' ≤ G^[i + 6] b :=
    hG.aux_sym_266 h_step_53036 (hG.aux_le_lem_107 (i := i + 3) (by norm_num))
  have aux_sym_799 : 10 + h_step_21435 ≤ G^[i + 3] b := hG.aux_sym_266 (hG.aux_le_lem_107 (by norm_num)) (hG.up h_step_15435 (by omega))
  have aux_sym_4050 : 10 + h_step_21435 + c' ≤ G^[i + 4] b := hG.aux_sym_266 aux_sym_799 (hG.up hc' (by omega))
  have ht : 10 + h_step_21435 + c' + m ≤ G^[i + 5] b := hG.aux_sym_266 aux_sym_4050 (hG.up hm (by omega))
  have hp : (10 + h_step_21435 + c' + m) ^ auxDef_9664 d h_step_21435 c' ≤ G^[i + 7] b := hG.aux_sym_32 (hG.up ht (by omega)) he
  exact hG.up (hG.aux_sym_266 hp (hG.up he (by omega))) (by omega)

theorem aux_le_lem_8374 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b d m h_step_21435 c' D : ℕ} {κ C' : ℝ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (h_step_15435 : h_step_21435 ≤ G^[i] b) (hc' : c' ≤ G^[i] b) (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ ≤ h_step_21435 * (D : ℝ) ^ h_step_21435) (hC₁ : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤ (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
  obtain ⟨h₁, h₂⟩ := aux_le_lem_8323 hD hκ₁ hκ hC₁ hC
  have hc := aux_le_lem_10708 hG hd hm h_step_15435 hc'
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hmono : ((auxDef_1461 d m h_step_21435 c' : ℕ) : ℝ) * (D : ℝ) ^ auxDef_1461 d m h_step_21435 c' ≤
      (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
    gcongr
  exact ⟨h₁.trans hmono, h₂.trans hmono⟩

end aux_sym_5167.aux_sym_3096.AuxNs3460
