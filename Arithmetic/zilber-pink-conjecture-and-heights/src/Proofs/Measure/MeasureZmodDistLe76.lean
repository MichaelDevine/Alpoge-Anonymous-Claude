module
public import Proofs.Measure.MeasureZmodDistLe81
public import Proofs.Measure.MeasureDistLogLe20
public import Proofs.Measure.MeasureDistExpLe6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686) {sc : AuxStruct286}

theorem le_of_nnreal_lem_14 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ integralNnrealFinsetDef n a b :=
  Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) (le_of_lt hμ)

theorem aux_le_lem_9987 {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (aux_sym_3326 : 1 ≤ e * r) (hΛ : r ^ 20 ≤ Λ)
    (hN : N ≤ 10 ^ 5 * r ^ 5) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have h_step_11541 : (10 : ℝ) ^ 44 ≤ r ^ 11 := by
    calc (10 : ℝ) ^ 44 = (10 ^ 4) ^ 11 := by norm_num
      _ ≤ r ^ 11 := pow_le_pow_left₀ (by norm_num) hr _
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
  have h3 : 10 ^ 5 * r ^ 5 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have : r ^ 16 = r ^ 5 * r ^ 11 := by ring
    rw [this]
    nlinarith [pow_pos hr0 5]
  linarith

theorem log_le_lem_756 {G e : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) :
    10 ^ 4 ≤ G / e ∧ 1 ≤ e * (G / e) ∧ G ≤ (G / e) ^ 2 ∧ 20 * G * (1 + Real.log (G / e)) ≤ (G / e) ^ 2 ∧
      2000 * (G + 1) ≤ (G / e) ^ 2 ∧ 1 / (G / e) ^ 2 ≤ e ∧ 100 ≤ (G / e) ^ 2 := by
  have aux_sym_3326 : e * (G / e) = G := by field_simp
  set r := G / e
  have hr : 10 ^ 4 ≤ r := by
    have : 10 ^ 4 * e ≤ G := by linarith
    calc (10 : ℝ) ^ 4 = 10 ^ 4 * e / e := by field_simp
      _ ≤ G / e := div_le_div_of_nonneg_right this he.le
  have hr0 : 0 < r := by linarith
  have h_step_44704 : G ≤ r / 100 := by
    have := mul_le_mul_of_nonneg_right he1 hr0.le
    linarith
  have h_step_12771 : r ≤ r ^ 2 / 10 ^ 4 := by nlinarith only [hr, hr0]
  have h_step_23593 : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
  have h_step_37280 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hR : 20 * G * (1 + Real.log r) ≤ 20 * (r / 100) * (2 * r) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨hr, by rw [aux_sym_3326]; linarith, by nlinarith only [h_step_44704, h_step_12771, hr], by nlinarith only [hR, hr], ?_, ?_,
    by nlinarith only [hr]⟩
  · nlinarith only [h_step_44704, h_step_12771, hr]
  · rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ e * r := by rw [aux_sym_3326]; linarith
    nlinarith only [this, hr]

theorem AuxNs1686.le_of_nnreal_lem_51 {q aux_sym_2186 : ℕ} [NeZero q] [NeZero aux_sym_2186] {b a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q b)
    (aux_sym_2264 : w.AuxNs3805 sc aux_sym_2186 a) {Z X : aux_sym_1797 → ZMod q} {U₀ : aux_sym_1797 → ZMod aux_sym_2186} (hZU : AuxNs2909 (aux_sym_352 Z U₀)) (hX : AuxNs2909 X)
    {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4) (h_step_9461 : aux_sym_297 (fun ω => aux_sym_1850 X ω ≠ aux_sym_1850 Z ω + aux_sym_1850 U₀ ω) ≤ τ₀) :
    integralNnrealFinsetDef sc.n b a - 1000 * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      aux_sym_6129 (J.Y X) (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) := by
  obtain ⟨h_step_18853, h_step_4437, -⟩ := aux_sym_3104.1 hZU
  have aux_sym_5944 : Loc Z := h_step_18853.1
  have h_step_36499 : 0 ≤ τ₀ := (AuxNs325.aux_sym_9130 _).trans h_step_9461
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
  set z := aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z with h_step_16160
  have hx2 : aux_sym_2804 x ≤ 2 * h_step_34083 := J.aux_sym_9458 w hX
  have aux_sym_2090 : aux_sym_2804 (aux_sym_2264.Y U₀) ≤ 2 * h_step_34083 := aux_sym_2264.aux_sym_9458 w h_step_4437
  have h_step_29535 : H Z ≤ sc.T := by
    rw [AuxNs2909.H h_step_18853, ZMod.card]
    exact J.log_fld_15
  have hf : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) ≤ h_step_34083 := by
    rw [← Real.sqrt_sq (show 0 ≤ aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) from dist_nonneg), aux_eq_lem_12804 aux_sym_5944]
    exact Real.sqrt_le_sqrt h_step_29535
  have hz3 : aux_sym_2804 z ≤ 3 * h_step_34083 := by
    have h := AuxNs3948.dist_lem_19 (aux_sym_2264.Y U₀) (aux_sym_9505 w.A.toAuxStruct53 Z) 0 0
    rw [AuxNs3948.aux_sym_4274] at h
    show dist z 0 ≤ _
    unfold aux_sym_2804 at aux_sym_2090 hf
    linarith
  have hx0 : 0 ≤ aux_sym_2804 x := dist_nonneg
  have h_step_18726 : 0 ≤ aux_sym_2804 z := dist_nonneg
  obtain ⟨hr, h_step_36314, h_step_55467, h_step_50592, hBf, hδ, h_step_40367⟩ := log_le_lem_756 (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [h_step_29535, h_step_41943, hT]
  obtain ⟨aux_sym_886, hyf, aux_sym_7270, h_step_53218⟩ := dist_log_le_lem_12 w.aux_sym_8186 aux_sym_5944 (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨aux_sym_7712, hya, hda⟩ := aux_sym_2264.approx U₀ h_step_4437
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.fld_1990
  obtain ⟨wz, hwz, h_step_36806, h_step_50292⟩ := dist_log_le_lem_26 w.aux_sym_8186 sc.ω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) h_step_40367 hδ
    (by linarith) h_step_55467 h_step_50592 h_step_55467 hBf hΛ hya hyf
  have h_step_8221 : dist wz z ≤ 3 * sc.e := by
    have h := AuxNs3948.dist_lem_19 aux_sym_7712 aux_sym_886 (aux_sym_2264.Y U₀) (aux_sym_9505 w.A.toAuxStruct53 Z)
    linarith [dist_triangle wz (aux_sym_7712 ⊞₂ aux_sym_886) z]
  have h_step_19002 : w.aux_sym_49 z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, h_step_8221⟩
  set ρ := sc.e * aux_sym_2804 z + (7 * sc.e + 4 * φ) * (aux_sym_2804 x + sc.e) with h_step_16157
  set Q := aux_sym_2804 x ^ 2 + aux_sym_2804 z ^ 2 - 2 * integralNnrealFinsetDef sc.n b a + 2 * ρ with h_step_15839
  have hN := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (J.names X hX) (aux_sym_2264.names U₀ h_step_4437)) h_step_50292
  have aux_sym_5024 : ∀ P ∈ sc.ω.S, ((∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 X) →
      dist (w.A.auxDef_6224 P x) (w.aux_decl_194 P sc.n b E) ≤ sc.e) ∧ (∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 U₀) →
      dist (w.A.auxDef_6224 P (aux_sym_2264.Y U₀)) (w.aux_decl_194 P sc.n a E) ≤ sc.e)) ∧
      (dist (w.A.auxDef_6224 P wz) (w.A.auxDef_6224 P aux_sym_7712 ⊞₂ w.A.auxDef_6224 P aux_sym_886) ≤ sc.e ∧
        dist aux_sym_7712 aux_sym_886 ≤ dist (w.A.auxDef_6224 P aux_sym_7712) (w.A.auxDef_6224 P aux_sym_886) + sc.e) →
      dist (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P z) ^ 2 ≤ Q := fun P hP h =>
    w.dist_le_of_zmod_nnreal_lem_24 J aux_sym_2264 hZU hX h_step_36499 h_step_13602 h_step_9461 hda h_step_8221 hP h.1.1 h.1.2 h.2.1 (h_step_53218 P)
  have hN' : sc.ω.AuxNs6603 (sc.e + sc.e + sc.e) fun P => dist (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P z) ≤ √Q :=
    AuxNs26.AuxNs6603.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (aux_sym_5024 P hP h)
  have h_step_17208 : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := AuxNs26.AuxNs6603.exists sc.ω hN (by linarith)
    have := aux_sym_5024 P hP hPQ
    nlinarith [sq_nonneg (dist (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P z))]
  set r := sc.G / sc.e with h_step_7004
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have h_step_23593 : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have h_step_37280 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set aux_sym_4259 := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with h_step_16493
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + aux_sym_4259 + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have aux_sym_5204 : sc.G + (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + aux_sym_4259 + 1) * Real.log (r ^ 2)) +
      2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) ≤ 10 ^ 5 * r ^ 5 := by
    have h1 : 10 ^ 4 * (sc.G + aux_sym_4259 + 1) * Real.log (r ^ 2) ≤ 10 ^ 4 * (3 * r ^ 2) * (2 * r) :=
      mul_le_mul (by linarith) h_step_23593 h_step_37280 (by positivity)
    have h2 : 2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) = 36000 * r ^ 4 * (1 / sc.e) := by
      field_simp
      ring
    have h3 : r ^ 4 * (1 / sc.e) ≤ r ^ 4 * r := mul_le_mul_of_nonneg_left hinv (by positivity)
    have h4 : r ^ 2 ≤ r ^ 5 / 10 ^ 12 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 12 ≤ r ^ 3 := by
        calc (10 : ℝ) ^ 12 = (10 ^ 4) ^ 3 := by norm_num
          _ ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, hr1]
    have h5 : r ^ 3 ≤ r ^ 5 / 10 ^ 8 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 8 ≤ r ^ 2 := by
        calc (10 : ℝ) ^ 8 = (10 ^ 4) ^ 2 := by norm_num
          _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, pow_pos hr0 3]
    have aux_sym_10106 : 10 ^ 4 * (3 * r ^ 2) * (2 * r) = 60000 * r ^ 3 := by ring
    have h7 : r ^ 4 * r = r ^ 5 := by ring
    linarith
  have h_step_47222 : r ^ 20 ≤ sc.ω.Λ := sc.fld_1990
  have h_step_3340 := aux_le_lem_9987 he hr h_step_36314 h_step_47222 aux_sym_5204
  have hd := w.dist_sqrt_le_lem_4 (J.approx X hX) h_step_19002 he hS hS' hK sc.ω hN' (by linarith)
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
  linarith [h_step_15839, h_step_28296, aux_sym_4200, h_step_284, hρ, aux_sym_5187, h_step_7308]

end aux_sym_9833
