module
public import Proofs.CombinatoricsGraph.CurveReductionCardCardAbsLe

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm

namespace Arithmetic2.CurveReduction.MatrixLinearNs1396

private lemma core_arithmetic_le_lem_4102 (t e : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ((t : ℝ) * x) ^ e ≤ ((t ^ e + e : ℕ) : ℝ) * x ^ (t ^ e + e) := by
  rw [mul_pow]
  gcongr
  · push_cast
    linarith [show (0 : ℝ) ≤ e from e.cast_nonneg]
  · omega

private lemma core_arithmetic_le_lem_5546 {n x y : ℝ} {k a : ℕ} (hn : n ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 1 ≤ y) (hka : k < a) : n * x ^ k ≤ y ^ a :=
  calc n * x ^ k ≤ y * y ^ k := by gcongr
    _ = y ^ (k + 1) := by ring
    _ ≤ y ^ a := pow_le_pow_right₀ hy hka

private def mvpolyPolyDef_1000 (d h_eq_hyp_3782 c' : ℕ) : ℕ :=
  d + 2 * (h_eq_hyp_3782 + c' + 1) + (h_eq_hyp_3782 + c' + 1 + 1) * (d + 1) + 3

private def IsCoreArithmeticLePred36 (d m h_eq_hyp_3782 c' : ℕ) : ℕ :=
  (10 + h_eq_hyp_3782 + c' + m) ^ mvpolyPolyDef_1000 d h_eq_hyp_3782 c' + mvpolyPolyDef_1000 d h_eq_hyp_3782 c'

private lemma core_arithmetic_le_lem_5342 {d m h_eq_hyp_3782 c' D : ℕ} {κ C' : ℝ} (hD : 1 ≤ D) (h_le_hyp_2576 : 1 ≤ κ)
    (hκ : κ ≤ h_eq_hyp_3782 * (D : ℝ) ^ h_eq_hyp_3782) (val_fld_5610 : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (IsCoreArithmeticLePred36 d m h_eq_hyp_3782 c' : ℕ) * (D : ℝ) ^ IsCoreArithmeticLePred36 d m h_eq_hyp_3782 c' ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤
        (IsCoreArithmeticLePred36 d m h_eq_hyp_3782 c' : ℕ) * (D : ℝ) ^ IsCoreArithmeticLePred36 d m h_eq_hyp_3782 c' := by
  set a := h_eq_hyp_3782 + c' + 1
  set b := (a + 1) * (d + 1)
  set e := d + 2 * a + b + 3 with he
  set t := 10 + h_eq_hyp_3782 + c' + m
  have hc : IsCoreArithmeticLePred36 d m h_eq_hyp_3782 c' = t ^ e + e := rfl
  rw [hc]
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
  have h_le_hyp_14452 : κ ≤ y ^ a := hκ.trans (core_arithmetic_le_lem_5546 h_mem_hyp_1262 (by linarith) hxy hy (by omega))
  have h_eq_hyp_934 : C' ≤ y ^ a := hC.trans (core_arithmetic_le_lem_5546 hc' (by linarith) hxy hy (by omega))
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
  have h_card_le_hyp_212 := core_arithmetic_le_lem_4102 t e hx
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
          exact core_arithmetic_le_lem_5546 hc' (by linarith) hxy hy (by omega)
      _ = y ^ (d + 1 + a) := by ring
      _ ≤ y ^ e := pow_le_pow_right₀ hy (by omega)
      _ ≤ _ := h_card_le_hyp_212

private lemma core_arithmetic_le_lem_6842 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b d m h_eq_hyp_3782 c' : ℕ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (h_mem_hyp_1262 : h_eq_hyp_3782 ≤ G^[i] b) (hc' : c' ≤ G^[i] b) : IsCoreArithmeticLePred36 d m h_eq_hyp_3782 c' ≤ G^[i + 12] b := by
  have h1 : h_eq_hyp_3782 + c' ≤ G^[i + 1] b := hG.log_le_lem_14 h_mem_hyp_1262 hc'
  have ha : h_eq_hyp_3782 + c' + 1 ≤ G^[i + 2] b := hG.combinatorics_graph_le_lem_26 h1
  have polynomial_rings_lt_lem_106 : h_eq_hyp_3782 + c' + 1 + 1 ≤ G^[i + 3] b := hG.combinatorics_graph_le_lem_26 ha
  have core_arithmetic_eq_lem_3242 : d + 1 ≤ G^[i + 3] b := hG.up (hG.combinatorics_graph_le_lem_26 hd) (by omega)
  have hb : (h_eq_hyp_3782 + c' + 1 + 1) * (d + 1) ≤ G^[i + 4] b := hG.tensor_liouville_le_lem_8 polynomial_rings_lt_lem_106 core_arithmetic_eq_lem_3242
  have h_step_hyp_34306 : 2 * (h_eq_hyp_3782 + c' + 1) ≤ G^[i + 3] b := hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (by norm_num)) ha
  have hda : d + 2 * (h_eq_hyp_3782 + c' + 1) ≤ G^[i + 4] b := hG.log_le_lem_14 (hG.up hd (by omega)) h_step_hyp_34306
  have h_step_hyp_59926 : d + 2 * (h_eq_hyp_3782 + c' + 1) + (h_eq_hyp_3782 + c' + 1 + 1) * (d + 1) ≤ G^[i + 5] b := hG.log_le_lem_14 hda hb
  have he : mvpolyPolyDef_1000 d h_eq_hyp_3782 c' ≤ G^[i + 6] b :=
    hG.log_le_lem_14 h_step_hyp_59926 (hG.combinatorics_graph_le_lem_30 (i := i + 3) (by norm_num))
  have core_arithmetic_eq_lem_1284 : 10 + h_eq_hyp_3782 ≤ G^[i + 3] b := hG.log_le_lem_14 (hG.combinatorics_graph_le_lem_30 (by norm_num)) (hG.up h_mem_hyp_1262 (by omega))
  have polynomial_rings_eq_lem_2624 : 10 + h_eq_hyp_3782 + c' ≤ G^[i + 4] b := hG.log_le_lem_14 core_arithmetic_eq_lem_1284 (hG.up hc' (by omega))
  have ht : 10 + h_eq_hyp_3782 + c' + m ≤ G^[i + 5] b := hG.log_le_lem_14 polynomial_rings_eq_lem_2624 (hG.up hm (by omega))
  have hp : (10 + h_eq_hyp_3782 + c' + m) ^ mvpolyPolyDef_1000 d h_eq_hyp_3782 c' ≤ G^[i + 7] b := hG.artin_galois_le_of_nat_deg_lem (hG.up ht (by omega)) he
  exact hG.up (hG.log_le_lem_14 hp (hG.up he (by omega))) (by omega)

theorem core_arithmetic_le_lem_5376 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b d m h_eq_hyp_3782 c' D : ℕ} {κ C' : ℝ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (h_mem_hyp_1262 : h_eq_hyp_3782 ≤ G^[i] b) (hc' : c' ≤ G^[i] b) (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ ≤ h_eq_hyp_3782 * (D : ℝ) ^ h_eq_hyp_3782) (hC₁ : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤ (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
  obtain ⟨h₁, h₂⟩ := core_arithmetic_le_lem_5342 hD hκ₁ hκ hC₁ hC
  have hc := core_arithmetic_le_lem_6842 hG hd hm h_mem_hyp_1262 hc'
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hmono : ((IsCoreArithmeticLePred36 d m h_eq_hyp_3782 c' : ℕ) : ℝ) * (D : ℝ) ^ IsCoreArithmeticLePred36 d m h_eq_hyp_3782 c' ≤
      (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
    gcongr
  exact ⟨h₁.trans hmono, h₂.trans hmono⟩

end Arithmetic2.CurveReduction.MatrixLinearNs1396
