module
public import Proofs.Measure.MeasurableMeasureZmod67
public import Proofs.Measure.MeasureZmodDistLe71
public import Proofs.Measure.MeasureZmodDistLe75
public import Proofs.Metric.ZmodDistLogEq8
public import Proofs.Finset.ExpNnrealFinsetLt4
public import Proofs.Measure.MeasureExpNnreal4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem AuxStruct286.aux_le_lem_7825 (sc : AuxStruct286) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra aux_sym_8036
    have h1 := sc.ω.aux_sym_7409
    rw [Finset.not_nonempty_iff_eq_empty.1 aux_sym_8036, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.aux_sym_9979 P hP) (sc.aux_sym_7862 P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.log_fld_46
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  nlinarith

theorem nonempty_of_exp_log_lem_2 {C : ℕ} (hC : ∀ (w : AuxNs1686) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ)
    (ω : AuxNs26) (q : ℕ) [NeZero q], (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi →
    hi < 1.09 * lam → ω.AuxNs381 (lam ^ C) Y → ω.AuxNs397 Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ →
    Y ^ n * lam ^ C ≤ q → (q : ℝ) ≤ Real.exp T →
    Nonempty (w.AuxStruct96 ω q n (aux_sym_55 j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (hW : aux_sym_4585 c sc g sc.T)
    (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q) (h_step_38262 : (q : ℝ) ≤ Real.exp sc.T)
    (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.AuxStruct96 sc.ω q sc.n (aux_sym_55 (j + 1) (g.aux_sym_2084 i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨hK, h_step_27655, hβ, hlo, hΛ, -, h_step_12496, -⟩ := hW
  obtain ⟨h7, h_step_5984, h_step_29166⟩ := sc.aux_le_lem_7825
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_45916 := g.fld_2271
  have hη := g.fld_2681
  have h_step_43568 : C ≤ c := by nlinarith
  have aux_sym_7198 : k * C ≤ c := by omega
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hβ
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with aux_sym_6910
  have h_step_32984 : g.β ≤ lam := le_mul_of_one_le_right h_step_45916.le (Real.one_le_exp (by positivity))
  have h_step_24759 : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) h_step_27655) h_step_45916.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by omega))
  have h_step_8002 : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ aux_sym_9572 aux_sym_7198) (le_trans hβ h_step_32984)
  have h_step_42100 : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) h_step_24759 C) (pow_le_pow_right₀ h_step_45884 h_step_43568)
  have aux_sym_4200 : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.fld_1681])
    have h2 := g.fld_1681
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [aux_sym_6910, mul_assoc, ← Real.exp_add]; ring_nf
  have h_step_41741 : 0 < lam := by positivity
  have h_step_8625 : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
    nlinarith [sc.log_fld_46]
  have J := hC w (sc.T ^ k) aux_sym_10464 sc.n (j + 1) lam lam (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans h_step_29166 (le_self_pow₀ aux_sym_9572 (by omega))) j.2 h_step_8002 (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right h_step_41741 (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans h_step_42100 hlo) (sc.aux_sym_7862 P hP).1, (sc.aux_sym_7862 P hP).2⟩)
    (fun P hP => ⟨(h_step_12496 P hP).1, le_trans (h_step_12496 P hP).2 (by
      have h_step_33655 : (0 : ℝ) ≤ ⌊sc.lo⌋₊ := Nat.cast_nonneg _
      refine mul_le_mul_of_nonneg_left ?_ h_step_33655
      have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
        rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 aux_sym_7198)
      linarith)⟩)
    (le_trans h_step_8625 (le_self_pow₀ aux_sym_9572 (by omega)))
    (le_trans h_step_42100 hΛ)
    (le_trans (mul_le_mul_of_nonneg_left h_step_42100 (by positivity)) hq)
    (le_trans h_step_38262 (Real.exp_le_exp.2 (le_self_pow₀ aux_sym_9572 (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := AuxNs1686.AuxStruct96.mono w J le_rfl (mul_le_mul_of_nonneg_right h_step_24759 (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩


theorem log_le_lem_334 {T X R₀ β aux_sym_3296 K n : ℝ} (hT : 100 ≤ T) (hX : aux_sym_3296 * T ^ 3 = X) (h_step_13241 : 1 ≤ aux_sym_3296) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hK : 0 ≤ K) (hK' : K ≤ T) (hn : 0 ≤ n) (hn' : n ≤ T) :
    2 * ((K * n + 1) * (R₀ + 2)) ≤ T ^ 3 * R₀ ∧
    (K * n + 1) * (β * T * R₀) + 2000 * (K * n + 1) * ((K * n + 1) * (R₀ + 2)) *
        Real.log (2 * ((K * n + 1) * (R₀ + 2)) / X⁻¹) ≤ β * T ^ 10 * R₀ ^ 2 * X ∧
    30 * (K * n + 1) * X⁻¹ + aux_sym_3296⁻¹ / 10 ≤ 7 / 10 * aux_sym_3296⁻¹ ∧
    (K * n + 1) * X⁻¹ + aux_sym_3296⁻¹ / 10 ≤ aux_sym_3296⁻¹ := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have hN1 : (1 : ℝ) ≤ K * n + 1 := by nlinarith
  have hN : K * n + 1 ≤ 2 * T ^ 2 := by nlinarith
  have hS : (K * n + 1) * (R₀ + 2) ≤ 6 * T ^ 2 * R₀ := by nlinarith
  have hS0 : 0 < (K * n + 1) * (R₀ + 2) := by positivity
  have h_step_54353 : 0 < X := by rw [← hX]; positivity
  have h_step_33693 : X⁻¹ = aux_sym_3296⁻¹ * (T ^ 3)⁻¹ := by rw [← hX, mul_inv]
  have hNX : (K * n + 1) * X⁻¹ ≤ 1 / 50 * aux_sym_3296⁻¹ := by
    rw [h_step_33693]
    have h3 : (K * n + 1) * (T ^ 3)⁻¹ ≤ 1 / 50 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    calc (K * n + 1) * (aux_sym_3296⁻¹ * (T ^ 3)⁻¹) = (K * n + 1) * (T ^ 3)⁻¹ * aux_sym_3296⁻¹ := by ring
      _ ≤ 1 / 50 * aux_sym_3296⁻¹ := by gcongr
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · set S := (K * n + 1) * (R₀ + 2)
    set N := K * n + 1
    have aux_sym_5417 : Real.log (2 * S / X⁻¹) ≤ 2 * S * X := by
      rw [div_inv_eq_mul]; exact Real.log_le_self (by positivity)
    have h1 : N * (β * T * R₀) ≤ 2 * β * T ^ 3 * R₀ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ β) (by linarith : (0:ℝ) ≤ T)) (by linarith : (0:ℝ) ≤ R₀)]
    have h2 : 2000 * N * S * Real.log (2 * S / X⁻¹) ≤ 2000 * N * S * (2 * S * X) :=
      mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
    have h3 : 2000 * N * S * (2 * S * X) ≤ 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) := by
      gcongr
    have h4 : 2 * β * T ^ 3 * R₀ + 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤
        β * T ^ 10 * R₀ ^ 2 * X := by
      have h_step_6786 : (288000 : ℝ) + 2 ≤ T ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
        norm_num at this ⊢; linarith
      have hX1 : 1 ≤ X := by nlinarith
      have h_step_2433 : R₀ ≤ R₀ ^ 2 := by nlinarith
      have e1 : 2 * β * T ^ 3 * R₀ ≤ 2 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have a1 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
        have a2 : T ^ 3 * R₀ ≤ T ^ 6 * R₀ ^ 2 := mul_le_mul a1 h_step_2433 (by positivity) (by positivity)
        have a3 : T ^ 6 * R₀ ^ 2 ≤ T ^ 6 * R₀ ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
        have aux_sym_6438 : β * (T ^ 3 * R₀) ≤ β * (T ^ 6 * R₀ ^ 2 * X) :=
          mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith)
        nlinarith
      have e2 : 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤ 288000 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have : T ^ 6 * R₀ ^ 2 * X ≤ β * T ^ 6 * R₀ ^ 2 * X := by
          have : 0 ≤ T ^ 6 * R₀ ^ 2 * X := by positivity
          nlinarith
        nlinarith
      have aux_sym_7858 : (288000 + 2) * (β * T ^ 6 * R₀ ^ 2 * X) ≤ β * T ^ 10 * R₀ ^ 2 * X := by
        have : β * T ^ 10 * R₀ ^ 2 * X = T ^ 4 * (β * T ^ 6 * R₀ ^ 2 * X) := by ring
        rw [this]; gcongr
      linarith
    linarith
  · have hk := hNX
    have hy : 0 < aux_sym_3296⁻¹ := by positivity
    nlinarith
  · have hk := hNX
    have hy : 0 < aux_sym_3296⁻¹ := by positivity
    nlinarith

theorem aux_le_lem_906 {T aux_sym_3296 : ℝ} (hT : 100 ≤ T) (h_step_13241 : 1 ≤ aux_sym_3296) :
    4 * aux_sym_406 (2 * (aux_sym_3296 ^ 4 * T ^ 4)⁻¹) T ≤ 3 / 10 * aux_sym_3296⁻¹ := by
  have hy0 : 0 < aux_sym_3296⁻¹ := by positivity
  have hy1 : aux_sym_3296⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_step_13241
  have hu0 : 0 < T⁻¹ := by positivity
  have hu1 : T⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have h_step_3958 : T⁻¹ * T = 1 := inv_mul_cancel₀ (by positivity)
  set y := aux_sym_3296⁻¹ with hy
  set u := T⁻¹ with hu
  have ht : 2 * (aux_sym_3296 ^ 4 * T ^ 4)⁻¹ = 2 * y ^ 4 * u ^ 4 := by
    rw [hy, hu, mul_inv, inv_pow, inv_pow]; ring
  rw [ht]
  have h_step_8918 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h_step_14865 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  set t := 2 * y ^ 4 * u ^ 4 with h_step_40009
  have aux_sym_9449 : 0 < t := by positivity
  have aux_sym_799 : t ≤ 1 := by
    have aux_sym_8407 : y ^ 4 * u ^ 4 ≤ y ^ 2 * u ^ 2 := mul_le_mul h_step_8918 h_step_14865 (by positivity) (by positivity)
    have aux_sym_6691 : y ^ 2 * u ^ 2 ≤ 1 * (1 / 10000) := mul_le_mul hy2 hu2 (by positivity) (by norm_num)
    rw [h_step_40009]; nlinarith
  have hr : t ^ ((3 : ℝ) / 4) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge aux_sym_9449 aux_sym_799 (by norm_num)
  have hs : Real.sqrt t ≤ 2 * y ^ 2 * u ^ 2 := by
    have h0 : 0 ≤ 2 * y ^ 2 * u ^ 2 := by positivity
    calc Real.sqrt t ≤ Real.sqrt ((2 * y ^ 2 * u ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [h_step_40009]; nlinarith [pow_pos hy0 4, pow_pos hu0 4])
      _ = 2 * y ^ 2 * u ^ 2 := Real.sqrt_sq h0
  have htT : t * T = 2 * y ^ 4 * u ^ 3 := by
    rw [show t * T = 2 * y ^ 4 * u ^ 3 * (u * T) by rw [h_step_40009]; ring, h_step_3958, mul_one]
  have aux_sym_7472 : 3 * t ^ ((3 : ℝ) / 4) + t * T ≤ (3 / 40 * y) ^ 2 := by
    rw [htT]
    have a1 : y ^ 4 * u ^ 3 ≤ y ^ 2 * u ^ 2 :=
      mul_le_mul h_step_8918 hu3 (by positivity) (by positivity)
    have a2 : y ^ 2 * u ^ 2 ≤ y ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    nlinarith
  unfold aux_sym_406
  have : Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ 3 / 40 * y := by
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ Real.sqrt ((3 / 40 * y) ^ 2) := Real.sqrt_le_sqrt aux_sym_7472
      _ = 3 / 40 * y := Real.sqrt_sq (by positivity)
  linarith

theorem aux_le_lem_9391 {T X R₀ β aux_sym_3296 N S B : ℝ} (hT : 100 ≤ T) (hX : aux_sym_3296 * T ^ 3 = X) (h_step_13241 : 1 ≤ aux_sym_3296) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ 6 * T ^ 2 * R₀) (hB0 : 0 ≤ B)
    (hB : B ≤ β * T ^ 10 * R₀ ^ 2 * X) :
    8 * S * N ^ 3 * B / (aux_sym_3296⁻¹ / 10) ^ 3 ≤ β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_13817 : aux_sym_3296 ≤ X := by
    rw [← hX]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ aux_sym_9572)
  have aux_sym_2075 : 8 * S * N ^ 3 * B / (aux_sym_3296⁻¹ / 10) ^ 3 = 8 * S * N ^ 3 * B * (1000 * aux_sym_3296 ^ 3) := by
    have : aux_sym_3296 ≠ 0 := by positivity
    field_simp; ring
  rw [aux_sym_2075]
  have h1 : 8 * S * N ^ 3 * B * (1000 * aux_sym_3296 ^ 3) ≤
      8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) := by
    have h_step_54353 : 0 ≤ X := by rw [← hX]; positivity
    have h_step_12408 : 0 ≤ R₀ := by linarith
    have h_step_45916 : 0 ≤ β := by linarith
    gcongr
  have h2 : 8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) =
      384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by ring
  have h3 : 384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) ≤ T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by
    have : (384000 : ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
      norm_num at this ⊢; linarith
    have h_step_54353 : 0 < X := by rw [← hX]; positivity
    gcongr
  have h4 : T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) = β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by ring
  linarith

end aux_sym_9833
