module
public import Proofs.Measure.MeasureGaloisNumberFieldLe402
public import Proofs.Measure.MeasurableMeasureIntegrableEq59
public import Proofs.Measure.MeasureGaloisNumberFieldEq135
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldLe312
public import Proofs.Measure.MeasureGaloisNumberFieldLe407
public import Proofs.Measure.MeasureZmodDistLe76

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L}

private theorem aux_le_lem_3320 {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (aux_sym_3326 : 1 ≤ e * r)
    (hΛ : r ^ 20 ≤ Λ) (hN : N ≤ 10 ^ 5 * r ^ 7) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have hK : r ^ 16 / 96 ≤ 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) := by
    have h1 : 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) = (e * r) ^ 2 * Λ / (96 * r ^ 4) := by
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h_step_48525 : 1 ≤ (e * r) ^ 2 := one_le_pow₀ aux_sym_3326
    have h2 : r ^ 20 ≤ (e * r) ^ 2 * Λ :=
      calc r ^ 20 ≤ 1 * Λ := by linarith
        _ ≤ (e * r) ^ 2 * Λ := mul_le_mul_of_nonneg_right h_step_48525 h_step_24673.le
    have h3 : r ^ 16 * (96 * r ^ 4) = 96 * r ^ 20 := by ring
    nlinarith only [h2, h3]
  have h3 : 10 ^ 5 * r ^ 7 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have h_step_256 : (10 : ℝ) ^ 36 ≤ r ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ r ^ 9 := pow_le_pow_left₀ (by norm_num) hr _
    have : r ^ 16 = r ^ 7 * r ^ 9 := by ring
    rw [this]
    nlinarith [pow_pos hr0 7]
  linarith

private theorem log_le_lem_810 {d c G aux_sym_4259 e r : ℝ} (hr : 10 ^ 4 ≤ r) (he : 0 < e) (hinv : 1 / e ≤ r)
    (hdr : d ≤ r) (hc0 : 0 ≤ c) (h_step_36781 : c ≤ r) (h_step_41509 : 0 ≤ G) (h_step_44704 : G ≤ r) (h_step_55467 : G ≤ r ^ 2)
    (h_step_31964 : 0 ≤ aux_sym_4259) (h_step_50592 : aux_sym_4259 ≤ r ^ 2) :
    d * (G + (G + c * (G + 1) + 10 * c * (G + aux_sym_4259 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) ≤ 10 ^ 5 * r ^ 7 := by
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have h_step_23593 : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have h_step_37280 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  have hA1 : c * (G + 1) ≤ r * (r + 1) := mul_le_mul h_step_36781 (by linarith) (by linarith) hr0.le
  have h_step_47078 : c * (G + aux_sym_4259 + 1) ≤ r * (3 * r ^ 2) := mul_le_mul h_step_36781 (by linarith) (by linarith) hr0.le
  have hA2 : 10 * c * (G + aux_sym_4259 + 1) * Real.log (r ^ 2) ≤ 60 * r ^ 4 := by
    have h1 := mul_le_mul h_step_47078 h_step_23593 h_step_37280 (by positivity)
    have e1 : 10 * c * (G + aux_sym_4259 + 1) * Real.log (r ^ 2) = 10 * (c * (G + aux_sym_4259 + 1) * Real.log (r ^ 2)) := by ring
    have e2 : r * (3 * r ^ 2) * (2 * r) = 6 * r ^ 4 := by ring
    linarith
  have aux_sym_5044 : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 18 * r ^ 6 := by
    have aux_sym_7858 : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) = 18 * r ^ 4 * (c * (1 / e)) := by
      field_simp
      ring
    have h1 : c * (1 / e) ≤ r * r := mul_le_mul h_step_36781 hinv (by positivity) hr0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18 * r ^ 4)
    have aux_sym_755 : 18 * r ^ 4 * (r * r) = 18 * r ^ 6 := by ring
    linarith
  have hp1 : r ≤ r ^ 6 := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have hp2 : r ^ 2 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have h_step_24319 : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have t1 : 0 ≤ c * (G + 1) := mul_nonneg hc0 (by linarith)
  have t2 : 0 ≤ 10 * c * (G + aux_sym_4259 + 1) * Real.log (r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) h_step_37280
  have aux_sym_9222 : 0 ≤ c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) :=
    mul_nonneg (mul_nonneg hc0 (by positivity)) (by positivity)
  have h_step_37854 : 0 ≤ G + (G + c * (G + 1) + 10 * c * (G + aux_sym_4259 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) := by linarith
  have hA : G + (G + c * (G + 1) + 10 * c * (G + aux_sym_4259 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 100 * r ^ 6 := by
    have aux_sym_6595 : r * (r + 1) = r ^ 2 + r := by ring
    linarith
  calc _ ≤ r * (G + (G + c * (G + 1) + 10 * c * (G + aux_sym_4259 + 1) * Real.log (r ^ 2)) +
        c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) := mul_le_mul_of_nonneg_right hdr h_step_37854
    _ ≤ r * (100 * r ^ 6) := mul_le_mul_of_nonneg_left hA hr0.le
    _ = 100 * r ^ 7 := by ring
    _ ≤ 10 ^ 5 * r ^ 7 := by have := pow_pos hr0 7; linarith

set_option maxHeartbeats 800000 in
private theorem AuxNs1686.le_of_zmod_dist_lem_3 {q aux_sym_2186 : ℕ} [NeZero q] [NeZero aux_sym_2186] {b a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q b)
    (hc : w.aux_sym_9065 ≤ sc.T) (aux_sym_2264 : w.AuxNs3805 sc β aux_sym_2186 a) {Z X : aux_sym_1797 → aux_sym_8728 w.D q} {U₀ : aux_sym_1797 → aux_sym_8728 w.D aux_sym_2186}
    (hZU : AuxNs2909 (aux_sym_352 Z U₀)) (hX : AuxNs2909 X) {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4)
    (h_step_9461 : aux_sym_297 (fun o => w.algHomDef_175 β X o ≠ w.algHomDef_175 β Z o + w.algHomDef_175 β U₀ o) ≤ τ₀)
    (aux_sym_5024 : ∀ {aux_sym_7712 aux_sym_886 wz : w.W.M.F}, dist aux_sym_7712 (aux_sym_2264.Y U₀) ≤ sc.e →
      dist wz (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z) ≤ 3 * sc.e → ∀ {P : Nat.Primes}, P ∈ sc.ω.S →
      (∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n sc.τ E (w.algHomDef_175 β X) →
        dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n b E) ≤ sc.e) →
      (∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n sc.τ E (w.algHomDef_175 β U₀) →
        dist (w.aux_sym_27 P (aux_sym_2264.Y U₀)) (w.aux_sym_345.aux_decl_194 P sc.n a E) ≤ sc.e) →
      dist (w.aux_sym_27 P wz) (w.aux_sym_27 P aux_sym_7712 ⊞₂ w.aux_sym_27 P aux_sym_886) ≤ sc.e →
      dist (w.aux_sym_27 P aux_sym_886) (aux_sym_9505 (w.A.res P) Z) ≤ sc.e →
      dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z)) ^ 2 ≤
        aux_sym_2804 (J.Y X) ^ 2 + aux_sym_2804 (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z) ^ 2 - 2 * integralNnrealFinsetDef sc.n b a +
          2 * (sc.e * aux_sym_2804 (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z) +
            (7 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) * (aux_sym_2804 (J.Y X) + sc.e))) :
    integralNnrealFinsetDef sc.n b a - 1000 * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      aux_sym_6129 (J.Y X) (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z) := by
  obtain ⟨h_step_18853, h_step_4437, -⟩ := aux_sym_3104.1 hZU
  have aux_sym_5944 : Loc Z := h_step_18853.1
  have hω : w.AuxStruct101 sc.ω := J.aux_sym_1790
  have he := sc.aux_sym_1729
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have hτ := sc.aux_sym_3445
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.fld_2523
    have h_step_48525 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_step_48525 (by norm_num)
    have h_step_54981 : sc.e / sc.T ≤ sc.e := div_le_self he.le (by linarith)
    linarith
  have h_step_36499 : 0 ≤ τ₀ := (AuxNs325.aux_sym_9130 _).trans h_step_9461
  set h_step_34083 := √sc.T with h_step_2282
  have h_step_3028 : h_step_34083 ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_step_53037 : 10 ≤ h_step_34083 := by
    rw [h_step_2282, show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set φ := aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T with h_step_39452
  have h_step_1004 : 0 ≤ φ := Real.sqrt_nonneg _
  have h_step_39044 : φ ≤ 2 * h_step_34083 := by
    have hb := Real.binEntropy_le_log_two (p := 2 * τ₀ + 2 * sc.τ)
    have hl := Real.log_two_lt_d9
    have h4 : Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T ≤ (2 * h_step_34083) ^ 2 := by
      have : (2 * τ₀ + 2 * sc.τ) * sc.T ≤ 1 * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    rw [h_step_39452, aux_sym_2300]
    calc √(Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T) ≤ √((2 * h_step_34083) ^ 2) :=
          Real.sqrt_le_sqrt h4
      _ = 2 * h_step_34083 := Real.sqrt_sq (by linarith)
  set x := J.Y X with h_step_20676
  set z := aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z with h_step_16160
  have hx2 : aux_sym_2804 x ≤ 2 * h_step_34083 := J.aux_sym_9458 w hX
  have aux_sym_2090 : aux_sym_2804 (aux_sym_2264.Y U₀) ≤ 2 * h_step_34083 := aux_sym_2264.aux_sym_9458 w h_step_4437
  have h_step_29535 : H Z ≤ sc.T := by
    rw [AuxNs2909.H h_step_18853, w.card_eq_lem_11, Nat.cast_pow, Real.log_pow]
    exact J.log_fld_15
  have hf : aux_sym_2804 (aux_sym_9505 w.W Z) ≤ h_step_34083 := by
    rw [← Real.sqrt_sq (show 0 ≤ aux_sym_2804 (aux_sym_9505 w.W Z) from dist_nonneg), aux_eq_lem_12804 aux_sym_5944]
    exact Real.sqrt_le_sqrt h_step_29535
  have hz3 : aux_sym_2804 z ≤ 3 * h_step_34083 := by
    have h := AuxNs3948.dist_lem_19 (aux_sym_2264.Y U₀) (aux_sym_9505 w.W Z) 0 0
    rw [AuxNs3948.aux_sym_4274] at h
    show dist z 0 ≤ _
    unfold aux_sym_2804 at aux_sym_2090 hf
    linarith
  have hx0 : 0 ≤ aux_sym_2804 x := dist_nonneg
  have h_step_18726 : 0 ≤ aux_sym_2804 z := dist_nonneg
  obtain ⟨hr, h_step_36314, h_step_55467, h_step_50592, hBf, hδ, h_step_40367⟩ := log_le_lem_756 (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [h_step_29535, h_step_41943, hT]
  have h_step_20192 : sc.G ≤ sc.G / sc.e / 100 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ he]
    nlinarith only [he1, h_step_41943, hT]
  have h_step_21815 : w.aux_sym_9065 ≤ sc.G / sc.e / 100 := hc.trans (h_step_41943.trans h_step_20192)
  have h_step_35407 : 0 ≤ w.aux_sym_9065 := le_trans (Nat.cast_nonneg _) w.card_le_lem_138
  have h_step_4459 : w.aux_sym_9065 * (sc.G + 1) ≤ (sc.G / sc.e) ^ 2 := by
    have h1 : w.aux_sym_9065 * (sc.G + 1) ≤ sc.G / sc.e / 100 * (sc.G / sc.e / 100 + 1) :=
      mul_le_mul h_step_21815 (by linarith) (by linarith) (by linarith)
    nlinarith only [h1, hr]
  have h_step_13127 : w.aux_sym_9065 ≤ (sc.G / sc.e) ^ 2 := by nlinarith only [h_step_21815, hr]
  obtain ⟨aux_sym_886, hyf, aux_sym_7270, h_step_53218⟩ := aux_sym_9833.Field.AuxNs305.dist_log_le_lem_12 w aux_sym_5944 (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨aux_sym_7712, hya, hda⟩ := aux_sym_2264.approx U₀ h_step_4437
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.fld_1990
  obtain ⟨wz, hwz, h_step_36806, h_step_50292⟩ := aux_sym_9833.Field.AuxNs305.dist_log_le_lem_26 w sc.ω hω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) h_step_40367 h_step_13127
    hδ (by linarith) h_step_55467 h_step_50592 h_step_55467 h_step_4459 hΛ hya hyf
  have h_step_8221 : dist wz z ≤ 3 * sc.e := by
    have h := AuxNs3948.dist_lem_19 aux_sym_7712 aux_sym_886 (aux_sym_2264.Y U₀) (aux_sym_9505 w.W Z)
    linarith [dist_triangle wz (aux_sym_7712 ⊞₂ aux_sym_886) z]
  have h_step_19002 : w.aux_sym_49 z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + w.aux_sym_9065 * (sc.G + 1) + 10 * w.aux_sym_9065 * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, h_step_8221⟩
  set ρ := sc.e * aux_sym_2804 z + (7 * sc.e + 4 * φ) * (aux_sym_2804 x + sc.e) with h_step_16157
  set Q := aux_sym_2804 x ^ 2 + aux_sym_2804 z ^ 2 - 2 * integralNnrealFinsetDef sc.n b a + 2 * ρ with h_step_15839
  have hN := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (J.names X hX) (aux_sym_2264.names U₀ h_step_4437)) h_step_50292
  have h_step_8220 : ∀ P ∈ sc.ω.S, ((∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n sc.τ E (w.algHomDef_175 β X) →
      dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_194 P sc.n b E) ≤ sc.e) ∧ (∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.AuxNs4512 P sc.n sc.τ E (w.algHomDef_175 β U₀) → dist (w.aux_sym_27 P (aux_sym_2264.Y U₀)) (w.aux_sym_345.aux_decl_194 P sc.n a E) ≤ sc.e)) ∧
      (dist (w.aux_sym_27 P wz) (w.aux_sym_27 P aux_sym_7712 ⊞₂ w.aux_sym_27 P aux_sym_886) ≤ sc.e ∧
        dist aux_sym_7712 aux_sym_886 ≤ dist (w.aux_sym_27 P aux_sym_7712) (w.aux_sym_27 P aux_sym_886) + sc.e) →
      dist (w.aux_sym_27 P x) (w.aux_sym_27 P z) ^ 2 ≤ Q := fun P hP h =>
    aux_sym_5024 hda h_step_8221 hP h.1.1 h.1.2 h.2.1 (h_step_53218 P (hω hP))
  have hN' : sc.ω.AuxNs6603 (sc.e + sc.e + sc.e) fun P => dist (w.aux_sym_27 P x) (w.aux_sym_27 P z) ≤ √Q :=
    AuxNs26.AuxNs6603.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (h_step_8220 P hP h)
  have h_step_17208 : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := AuxNs26.AuxNs6603.exists sc.ω hN (by linarith)
    have := h_step_8220 P hP hPQ
    nlinarith [sq_nonneg (dist (w.aux_sym_27 P x) (w.aux_sym_27 P z))]
  set r := sc.G / sc.e with h_step_7004
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have h_step_23593 : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have h_step_37280 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set aux_sym_4259 := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with h_step_16493
  have h_step_31964 : 0 ≤ aux_sym_4259 := by
    have : 0 ≤ Real.log r := Real.log_nonneg h1r
    rw [h_step_16493]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + aux_sym_4259 + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have h_step_44704 : sc.G ≤ r := by linarith
  have h_step_9140 : w.aux_sym_9065 ≤ r := by linarith
  have hdr : (Fintype.card w.D : ℝ) ≤ r := w.card_le_lem_138.trans h_step_9140
  have aux_sym_8366 := log_le_lem_810 hr he hinv hdr h_step_35407 h_step_9140 (by linarith) h_step_44704 h_step_55467 h_step_31964 h_step_50592
  have h_step_47222 : r ^ 20 ≤ sc.ω.Λ := sc.fld_1990
  have h_step_3340 := aux_le_lem_3320 he hr h_step_36314 h_step_47222 aux_sym_8366
  have hd := w.dist_sqrt_le_lem_4 (J.approx X hX) h_step_19002 he hS hS' hK sc.ω hω hN' (by linarith)
  have h_step_21241 : √(8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2))) = sc.e := by
    rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h_step_21241] at hd
  have hd' : dist x z ≤ √Q + 17 * sc.e := by linarith
  have h_step_41509 := le_of_nnreal_lem_14 sc.n b a
  have h_step_36804 : sc.e * aux_sym_2804 z ≤ sc.e * (3 * h_step_34083) := mul_le_mul_of_nonneg_left hz3 he.le
  have h_step_18911 : (7 * sc.e + 4 * φ) * (aux_sym_2804 x + sc.e) ≤ (7 * sc.e + 4 * φ) * (2 * h_step_34083 + sc.e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hρ : ρ ≤ 17 * (sc.e * h_step_34083) + 7 * sc.e ^ 2 + 8 * (φ * h_step_34083) + 4 * (sc.e * φ) := by
    have : (7 * sc.e + 4 * φ) * (2 * h_step_34083 + sc.e) =
        14 * (sc.e * h_step_34083) + 7 * sc.e ^ 2 + 8 * (φ * h_step_34083) + 4 * (sc.e * φ) := by ring
    linarith
  have h_step_14050 : sc.e * h_step_34083 ≤ h_step_34083 / 100 := by nlinarith only [he1, h_step_53037]
  have aux_sym_5187 : sc.e ^ 2 ≤ sc.e * h_step_34083 := by nlinarith only [he, he1, h_step_53037]
  have h_step_7308 : sc.e * φ ≤ φ * h_step_34083 := by nlinarith only [he1, h_step_53037, h_step_1004]
  have h_step_22458 : φ * h_step_34083 ≤ 2 * h_step_34083 ^ 2 := by nlinarith only [h_step_39044, h_step_53037]
  have h_step_44820 : h_step_34083 ≤ h_step_34083 ^ 2 / 10 := by nlinarith only [h_step_53037]
  have h_step_28230 : aux_sym_2804 x ^ 2 ≤ 4 * h_step_34083 ^ 2 := by nlinarith only [hx2, hx0]
  have h_step_12278 : aux_sym_2804 z ^ 2 ≤ 9 * h_step_34083 ^ 2 := by nlinarith only [hz3, h_step_18726]
  have h_step_17433 : Q ≤ (7 * h_step_34083) ^ 2 := by
    rw [h_step_15839]
    nlinarith only [h_step_28230, h_step_12278, hρ, h_step_41509, h_step_14050, aux_sym_5187, h_step_7308, h_step_22458, h_step_44820, h_step_53037]
  have hsq : √Q ≤ 7 * h_step_34083 := (Real.sqrt_le_sqrt h_step_17433).trans_eq (Real.sqrt_sq (by linarith))
  have h_step_28296 : dist x z ^ 2 ≤ (√Q + 17 * sc.e) ^ 2 := pow_le_pow_left₀ dist_nonneg hd' 2
  have aux_sym_4200 : (√Q + 17 * sc.e) ^ 2 = Q + 34 * (sc.e * √Q) + 289 * sc.e ^ 2 := by
    have := Real.sq_sqrt h_step_17208
    nlinarith only [this]
  have h_step_284 : sc.e * √Q ≤ 7 * (sc.e * h_step_34083) := by nlinarith only [hsq, he]
  have hip : aux_sym_6129 x z = (aux_sym_2804 x ^ 2 + aux_sym_2804 z ^ 2 - dist x z ^ 2) / 2 := rfl
  rw [hip]
  have hgoal : 1000 * h_step_34083 * (sc.e + φ) = 1000 * (sc.e * h_step_34083) + 1000 * (φ * h_step_34083) := by ring
  rw [hgoal]
  have aux_sym_1038 : 0 ≤ sc.e * h_step_34083 := by positivity
  have h_step_36529 : 0 ≤ φ * h_step_34083 := mul_nonneg h_step_1004 (by linarith)
  linarith only [h_step_15839, h_step_28296, aux_sym_4200, h_step_284, hρ, aux_sym_5187, h_step_7308, aux_sym_1038, h_step_36529]

theorem AuxNs1686.le_of_nnreal_lem_51 {q aux_sym_2186 : ℕ} [NeZero q] [NeZero aux_sym_2186] {b a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q b)
    (hc : w.aux_sym_9065 ≤ sc.T) (aux_sym_2264 : w.AuxNs3805 sc β aux_sym_2186 a) {Z X : aux_sym_1797 → aux_sym_8728 w.D q} {U₀ : aux_sym_1797 → aux_sym_8728 w.D aux_sym_2186}
    (hZU : AuxNs2909 (aux_sym_352 Z U₀)) (hX : AuxNs2909 X) {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4)
    (h_step_9461 : aux_sym_297 (fun o => w.algHomDef_175 β X o ≠ w.algHomDef_175 β Z o + w.algHomDef_175 β U₀ o) ≤ τ₀) :
    integralNnrealFinsetDef sc.n b a - 1000 * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      aux_sym_6129 (J.Y X) (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z) := by
  exact w.le_of_zmod_dist_lem_3 J hc aux_sym_2264 hZU hX h_step_13602 h_step_9461 @fun _ _ _ hda h_step_36806 _ hP h1 h2 h3 h4 =>
    w.dist_le_of_zmod_nnreal_lem_24 J aux_sym_2264 hZU hX ((AuxNs325.aux_sym_9130 _).trans h_step_9461) h_step_13602 h_step_9461 hda h_step_36806 hP h1 h2 h3 h4

end aux_sym_9833.Field.AuxNs305
