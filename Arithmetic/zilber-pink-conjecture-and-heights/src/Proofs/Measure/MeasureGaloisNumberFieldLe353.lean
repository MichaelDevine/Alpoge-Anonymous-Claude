module
public import Proofs.Measure.MeasureGaloisNumberField307
public import Proofs.Measure.MeasureGaloisNumberField320
public import Proofs.Measure.MeasurableMeasureGalois17
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberField321
public import Proofs.Measure.MeasureGaloisNumberField305
public import Proofs.Measure.MeasureExpLogLe22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.AuxNs38

set_option maxHeartbeats 800000 in
open aux_sym_9833.AuxNs1269 in
theorem aux_le_lem_2135 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : logSqrtDef_2 L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (g : aux_sym_6503) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd r : ℝ),
      w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd → r ∈ Set.Icc (1 / 2 : ℝ) 2 → AuxNs5372 κ ω m ℓ S wd (2 * m) q →
      w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd r μ i / logDef_8 (aux_sym_6783 m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := log_sqrt_le_lem_43 L hR
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd r h_step_35935 hr aux_sym_9862
  have h_step_51115 := h_step_35935.1
  have hreg := h_step_35935.aux_sym_2732
  have h_step_11378 := h_step_51115.aux_sym_2732
  have h_step_4953 : (100 : ℝ) ≤ S := h_step_11378.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_46769 : (10 : ℝ) ^ 6 ≤ m := h_step_51115.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_46769
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_19773 : ∀ j ≤ 40 * (c + 50), (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans h_step_51115.fld_1307
  have h_step_53419 : (m : ℝ) ≤ S := by simpa using h_step_19773 1 (by omega)
  have hℓ : (200 : ℝ) ≤ ℓ := h_step_51115.fld_1188
  have h_step_27957 : Real.log m ≤ ℓ := (Real.log_le_log hm0 h_step_53419).trans h_step_51115.log_fld_50
  have h_step_18002 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_step_42695 : (200 * ℓ) ^ (c + 50) ≤ m := h_step_51115.fld_581
  have h_step_20545 : ℓ ≤ m := by
    have : 200 * ℓ ≤ (200 * ℓ) ^ (c + 50) := by
      simpa using pow_le_pow_right₀ h_step_18002 (show 1 ≤ c + 50 by omega)
    linarith
  have h_step_15237 : ℓ ^ (c + 3) ≤ m := by
    have h1 : ℓ ^ (c + 3) ≤ (200 * ℓ) ^ (c + 3) := pow_le_pow_left₀ (by linarith) (by linarith) _
    exact h1.trans ((pow_le_pow_right₀ h_step_18002 (by omega)).trans h_step_42695)
  have h_step_51928 : 24000 * ℓ ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := by
    have h1 : (200 * ℓ) ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := pow_le_pow_right₀ h_step_18002 (by omega)
    have h2 : (200 : ℝ) ^ 4 ≤ 200 ^ (c + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 ≤ ℓ ^ (c + 4) := by positivity
    rw [mul_pow] at h1
    nlinarith
  have h_step_54072 : ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul h_step_15237 h_step_20545 (by linarith) (by linarith)
  have h_step_39414 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have aux_sym_6640 : (1 : ℝ) ≤ k := h_step_39414.trans h_step_51115.aux_sym_4204
  have h_step_46662 : 1 ≤ k := by exact_mod_cast aux_sym_6640
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  have h_step_52988 : (1 : ℝ) ≤ k * S := by nlinarith
  have aux_sym_1391 : g.β ≤ g.auxDef_4211 Lp := by
    unfold aux_sym_6503.auxDef_4211 aux_sym_6503.expDef_36
    have h1 : 1 ≤ Real.exp (Lp * g.η) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
    have := g.fld_2271
    nlinarith
  have h_step_15351 : 0 < g.auxDef_4211 Lp := lt_of_lt_of_le g.fld_2271 aux_sym_1391
  have h_step_55048 : g.β ≤ wd := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * (c + 50) + 2) := one_le_pow₀ hm1
    have h2 := h_step_51115.fld_1878
    nlinarith
  have h_step_15007 : (k : ℝ) * ((k : ℝ) * S) ^ (c + 50) ≤ wd := h_step_51115.fld_2382.trans h_step_55048
  have h_step_43666 : (1 : ℝ) ≤ ((k : ℝ) * S) ^ (c + 50) := one_le_pow₀ h_step_52988
  have h_step_24711 : ((k : ℝ) * S) ^ (c + 50) ≤ wd := by nlinarith
  have h_step_48174 : S ^ (c + 50) ≤ wd :=
    (pow_le_pow_left₀ hS0.le (by nlinarith) _).trans h_step_24711
  have h_step_36967 : (1 : ℝ) ≤ wd := h_step_39414.trans h_step_48174
  have h_step_45511 : (0 : ℝ) < wd := by linarith
  have h_step_45833 : 4 * S ^ 47 ≤ wd := by
    have h1 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
    have h2 : S ^ 50 = S ^ 3 * S ^ 47 := by ring
    have h3 : (4 : ℝ) ≤ S ^ 3 := (by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h_step_4953 3)
    have h4 : (0 : ℝ) ≤ S ^ 47 := by positivity
    nlinarith
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  have hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S := by
    have h1 : ((m : ℝ) ^ 4) ^ 2 ≤ S := by rw [← pow_mul]; exact h_step_19773 8 (by omega)
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have aux_sym_1236 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hm1 (by omega)
  have aux_sym_3668 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm1 (by omega)
  have h_step_44773 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h_step_5227 : (m : ℝ) ^ 2 ≤ S := h_step_19773 2 (by omega)
  have h_step_12161 : (m : ℝ) ^ 4 ≤ S := h_step_19773 4 (by omega)

  have h_step_590 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := h_step_51115.aux_sym_4136
  have hh := le_of_log_lem_65 hm1 h_step_590 h_step_27957
  have h_step_47644 : (h : ℝ) ≤ 14 * m := by linarith
  have h_step_37854 : (0 : ℝ) < 2 ^ h := by positivity
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  haveI : NeZero q₁ := ⟨Nat.mul_ne_zero (NeZero.ne q) (pow_ne_zero _ (by omega))⟩
  have h_step_25015 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by exact_mod_cast hceil
  have h_step_37686 : (q₁ : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * h) := by rw [hq₁]; push_cast; ring
  have h_step_6754 : (q : ℝ) ≤ q₁ := by
    rw [h_step_37686]; exact le_mul_of_one_le_right aux_sym_2439.le (one_le_pow₀ h_step_25015)
  have h_step_7959 : Real.log q ≤ m * ℓ ^ 2 := aux_sym_9862.2
  have h_step_47768 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 1 + 20 * ℓ := by
    have h1 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have := Real.log_two_lt_d9
    have := h_step_51115.log_fld_50
    push_cast at h2
    linarith
  have h_step_55529 : 0 ≤ Real.log (⌈S ^ 20⌉₊ : ℝ) := Real.log_nonneg h_step_25015
  have h_step_20303 : Real.log q₁ ≤ 2 * m * ℓ ^ 2 := by
    rw [h_step_37686, Real.log_mul aux_sym_2439.ne' (by positivity), Real.log_pow]
    have h1 : ((2 * h : ℕ) : ℝ) * Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) := by
      push_cast
      linarith [mul_le_mul hh h_step_47768 h_step_55529 (by linarith : (0 : ℝ) ≤ 2 + 12 * ℓ)]
    have h2 : 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) ≤ m * ℓ ^ 2 := by
      have : (10 : ℝ) ^ 6 * ℓ ^ 2 ≤ m * ℓ ^ 2 := mul_le_mul_of_nonneg_right h_step_46769 (sq_nonneg _)
      nlinarith
    linarith
  have h_step_44469 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_step_20545 2
  have h_step_21829 : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hz3 : 2 * m * ℓ ^ 2 ≤ 2 * (m : ℝ) ^ 3 := by
    calc 2 * m * ℓ ^ 2 ≤ 2 * m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_step_44469 (by positivity)
      _ = 2 * (m : ℝ) ^ 3 := by ring
  have h_step_3067 : 2 * m * ℓ ^ 2 ≤ Real.sqrt S := hz3.trans (h_step_21829.trans hsq)
  have h_step_32594 : 2 * m * ℓ ^ 2 ≤ S := hz3.trans (h_step_21829.trans h_step_12161)
  have h_step_23165 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ (by linarith)
  have h_step_24798 : (1 : ℝ) ≤ m * ℓ ^ 2 := by simpa using mul_le_mul hm1 h_step_23165 zero_le_one (by linarith)
  have aux_sym_10234 : (1 : ℝ) ≤ 2 * m * ℓ ^ 2 := by linarith
  have h_step_54565 : m * ℓ ^ 2 ≤ S := by linarith
  have h_step_9289 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_step_36967
  have h_step_15949 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    calc 4 * S = 4 * 1 * S := by ring
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by gcongr
  have h_step_1948 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by linarith
  have hX1 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := by
    have h2 : (4 * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) h_step_15949 _
    have h3 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) :=
      pow_le_pow_right₀ h_step_1948 (by omega)
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have h_step_24650 : (1 : ℝ) ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := one_le_pow₀ h_step_1948
  have h_step_8840 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ (2 * m) * S ^ 20 ≤ q := fun P hP => by
    have h1 := aux_sym_9862.1 P hP
    have h2 : (0 : ℝ) ≤ (P : ℝ) ^ (2 * m) := by positivity
    calc 4 * (P : ℝ) ^ (2 * m) * S ^ 20 = (P : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := mul_le_mul_of_nonneg_left hX1 h2
      _ ≤ q := h1
  have h_step_931 : (Fintype.card w.D : ℝ) ≤ ℓ := w.card_le_lem_138.trans h_step_35935.2.2
  have h_step_49658 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have h_step_40966 : 0 ≤ Real.log (q₁ : ℝ) := Real.log_natCast_nonneg q₁
  have h_step_7927 : ℓ * (m * ℓ ^ 2) ≤ (m : ℝ) ^ 4 := by
    have h1 := mul_le_mul h_step_20545 (mul_le_mul_of_nonneg_left h_step_44469 hm0.le) (by positivity) hm0.le
    nlinarith
  have h_step_14232 : 2 * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 := by
    calc 2 * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 5 := by ring
  have h_step_45456 : (m : ℝ) ^ 5 ≤ S := h_step_19773 5 (by omega)
  have h_step_49406 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul h_step_931 h_step_7959 h_step_49658 (by linarith)).trans (h_step_7927.trans h_step_12161)
  have h_step_53207 : (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S := by
    have h1 := mul_le_mul h_step_931 h_step_20303 h_step_40966 (by linarith)
    linarith
  have h_step_41471 : w.AuxNs2627 ω S (2 * m) (fun _ : Fin (2 ^ h) => q) := fun _ => ⟨h_step_49406, h_step_8840⟩
  have h_step_40412 : w.AuxNs2627 ω S (2 * m) (fun _ : Unit => q₁) :=
    fun _ => ⟨h_step_53207, fun P hP => (h_step_8840 P hP).trans h_step_6754⟩
  have h_step_40752 : (1 : ℝ) ≤ Y := h_step_24650.trans h_step_51115.fld_68
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.aux_sym_7409]; norm_num)
  have h_step_8188 : Real.log Y ≤ ℓ := by
    have h1 := (h_step_51115.thin P₀ hP₀).1
    have h2 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h1.le
    exact (Real.log_le_log (by linarith) h2).trans (h_step_51115.log_fld_18 P₀ hP₀)
  have h_step_12496 : w.AuxNs1736 ω Y (S ^ c)⁻¹ :=
    AuxNs1686.AuxNs1736.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) h_step_35935.2.1
  have h_step_34874 : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_52988 (by omega : c ≤ c + 50)) aux_sym_6142.le).trans h_step_15007
  have h_step_13682 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y := (pow_le_pow_right₀ h_step_1948 (by omega)).trans h_step_51115.fld_68
  have hper := fun B hB => log_sqrt_le_of_finset_lem_2 (Y := Y) (c := c) (k := k) (G := G) (r := r) (B := B) h_step_46769 hr h_step_36967 hℓ h_step_27957
    h_step_20545 h_step_15237 hB hsq h_step_12161 hS1 aux_sym_6142 h_step_34874 h_step_13682 h_step_51115.fld_46
  have h_step_16388 : ∀ B : ℕ, (((Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal : ℝ≥0) : ℝ) =
      Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B := fun B =>
    Real.coe_toNNReal _ (log_le_lem_284 B)
  obtain ⟨hs1, aux_sym_4074⟩ := log_finset_le_lem_10 h_step_46769 hr h_step_45511 hℓ h_step_27957
  have hcard : ((Finset.Icc 2 (aux_sym_6783 m)).card : ℝ) ≤ m := by
    have : (Finset.Icc 2 (aux_sym_6783 m)).card ≤ m := by rw [Nat.card_Icc]; unfold aux_sym_6783; omega
    exact_mod_cast this
  have h_step_32434 : 910 * ℓ * m ≤ S := by
    have h1 := mul_le_mul_of_nonneg_right h_step_20545 hm0.le
    have h2 := mul_le_mul_of_nonneg_right (show (910 : ℝ) ≤ m by linarith) (sq_nonneg (m : ℝ))
    linarith
  have h_step_22641 : ∑ B ∈ Finset.Icc 2 (aux_sym_6783 m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal : ℝ≥0) : ℝ) * (aux_sym_5742 B : ℝ) ≤ S := by
    simp only [h_step_16388]; linarith
  have h_step_55718 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg (by linarith) c
  have h_step_54640 : ∑ B ∈ Finset.Icc 2 (aux_sym_6783 m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal : ℝ≥0) : ℝ) *
        ((aux_sym_5742 B : ℝ) * auxDef_8941 m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) =
      (∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B *
        (aux_sym_5742 B : ℝ) * auxDef_8941 m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) := by
    simp only [h_step_16388]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h_step_12536 : (∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B *
        (aux_sym_5742 B : ℝ) * auxDef_8941 m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) ≤ 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by
    have aux_sym_1439 : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 * ℓ ^ c := mul_nonneg (by positivity) h_step_55718
    calc _ ≤ (6000 * ℓ ^ 2 * m * wd) * (2 * m * ℓ ^ 2 * ℓ ^ c) := mul_le_mul_of_nonneg_right hs1 aux_sym_1439
      _ = 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by ring
  have h_step_41943 : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ G / 2 := by
    have s1 := mul_le_mul_of_nonneg_left h_step_54072 (by positivity : (0 : ℝ) ≤ 12000 * (m : ℝ) ^ 2 * wd)
    have hB : (100 : ℝ) ≤ (m : ℝ) ^ 4 * wd ^ 3 := by
      have := mul_le_mul (show (100 : ℝ) ≤ (m : ℝ) ^ 4 by linarith) (one_le_pow₀ h_step_36967 : (1 : ℝ) ≤ wd ^ 3)
        (by norm_num) (by positivity)
      linarith
    have s2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd)
    have e1 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * ((m : ℝ) ^ 4 * wd * ((m : ℝ) ^ 4 * wd ^ 3)) := by ring
    have e2 : 12000 * (m : ℝ) ^ 2 * wd * (m : ℝ) ^ 2 = 12000 * ((m : ℝ) ^ 4 * wd) := by ring
    have hG := h_step_51115.fld_46
    have h_step_54353 : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd := by positivity
    linarith
  have h_step_44532 : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ (c + 50) / 2 := by
    have := mul_le_mul_of_nonneg_left h_step_51928 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd)
    linarith
  have he₀ : ∑ B ∈ Finset.Icc 2 (aux_sym_6783 m),
      ((((Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (aux_sym_5742 B : ℝ) / S) + 1 / S) + 1 / S ≤ 9200 * (m : ℝ) ^ 2 / S := by
    simp only [h_step_16388]
    have hsplit : ∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), (Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) *
        auxDef_7040 B * (10 * (aux_sym_5742 B : ℝ) / S) + 1 / S) = (10 / S) * ∑ B ∈ Finset.Icc 2 (aux_sym_6783 m),
        Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B * (aux_sym_5742 B : ℝ) +
        ((Finset.Icc 2 (aux_sym_6783 m)).card : ℝ) * (1 / S) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsplit]
    have e1 : 10 / S * (∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) *
        auxDef_7040 B * (aux_sym_5742 B : ℝ)) + ((Finset.Icc 2 (aux_sym_6783 m)).card : ℝ) * (1 / S) + 1 / S =
        (10 * (∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) *
        auxDef_7040 B * (aux_sym_5742 B : ℝ)) + ((Finset.Icc 2 (aux_sym_6783 m)).card : ℝ) + 1) / S := by ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ hS0.le
    have h1 := mul_le_mul_of_nonneg_right h_step_20545 hm0.le
    linarith
  have h_step_38314 : ((2 * m : ℕ) : ℝ) ≤ Real.sqrt S := by push_cast; linarith
  have h_step_19594 : w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (aux_sym_6783 m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal •
          aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (auxDef_8941 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (aux_sym_5742 B)) β (fun _ => q₁)
      (∑ B ∈ Finset.Icc 2 (aux_sym_6783 m),
        (((Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal : ℝ≥0) : ℝ) *
          ((aux_sym_5742 B : ℝ) * auxDef_8941 m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) + S ^ 30)
      (∑ B ∈ Finset.Icc 2 (aux_sym_6783 m),
        ((((Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal : ℝ≥0) : ℝ) *
          (10 * (aux_sym_5742 B : ℝ) / S) + 1 / S) + 1 / S) :=
    hc w ω β S G ℓ (2 * m * ℓ ^ 2) Y (2 * m) k q₁ (Finset.Icc 2 (aux_sym_6783 m)) (fun B => auxDef_8941 m wd r B)
      (fun B => B + 5) aux_sym_5742 (fun B => (Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal)
      hreg h_step_35935.2.2 h_step_12496 (by linarith) h_step_51115.log_fld_50 h_step_51115.log_fld_64 h_step_8188 h_step_38314
      ((pow_le_pow_right₀ hS1 (by omega)).trans h_step_51115.aux_sym_4204) h_step_40412 aux_sym_10234 h_step_20303 h_step_3067 (hcard.trans h_step_53419) hper h_step_22641
      (by rw [h_step_54640]; have : (0 : ℝ) < S ^ 50 := by positivity
          linarith [h_step_11378.2.1])
  have h_step_55675 : (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (aux_sym_6783 m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal •
          aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (auxDef_8941 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (aux_sym_5742 B)) =
      fun (_ : Nat.Primes) (_ : Unit) => fun i μ => (logFinsetSumDef_17 m k wd r μ i).toNNReal := by
    funext P u i μ
    apply NNReal.coe_injective
    rw [log_finset_mem_lem_3 (m := m) (k := k) (wd := wd) (r := r) i μ,
      Real.coe_toNNReal _ (aux_le_lem_7427 m k wd r μ i)]
  rw [h_step_55675] at h_step_19594
  have h_step_35697 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ (c + 50) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ h_step_18002)
  exact aux_sym_9833.Field.AuxNs305.AuxNs1269.aux_lem_24632 hreg h_step_46769 h_step_46662 h_step_45511 hr0 hq₁ h_step_41471 h_step_40412 h_step_590 h_step_47644 (h_step_19773 50 (by omega))
    (by rw [h_step_54640]) (h_step_12536.trans h_step_44532) (h_step_12536.trans h_step_41943) h_step_45833 h_step_35697 he₀ h_step_19594

end aux_sym_9833.Field.AuxNs305
