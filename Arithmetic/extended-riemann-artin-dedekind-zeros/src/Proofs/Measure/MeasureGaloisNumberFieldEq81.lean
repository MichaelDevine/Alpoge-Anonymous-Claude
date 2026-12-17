module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureGaloisNumberFieldLe131
public import Proofs.Measure.MeasureGaloisNumberFieldLt7
public import Proofs.General.Nnreal42
public import Proofs.Prime.PrimeLogNnrealEq
public import Proofs.Measure.MeasureIntegrableGalois
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Measure.MeasureGaloisNumberFieldLe266
public import Proofs.Measure.MeasureGaloisNumberFieldLe43
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasurableMeasureEnnreal3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_6590 {w : AuxNs1686 L} (g : auxDef_4947) (y : w.W.M.F) : aux_sym_2804 (g • y) = aux_sym_2804 y := by
  have h := aux_sym_5245 g y y
  rw [aux_sym_2604, aux_sym_2604] at h
  exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 h

theorem aux_le_lem_934 {c aux_sym_5128 S X M : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ S) (h_step_14704 : 0 ≤ aux_sym_5128) (hL : aux_sym_5128 ≤ 2 * S)
    (hX : X + 1 ≤ M) (hM : 0 ≤ M) : 10 * c * (X + 1) * aux_sym_5128 ≤ 20 * S ^ 2 * M := by
  have h0 : 0 ≤ c * aux_sym_5128 := mul_nonneg hc0 h_step_14704
  have h1 : c * aux_sym_5128 ≤ S * (2 * S) := mul_le_mul hc hL h_step_14704 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h1 hM]

theorem log_le_lem_649 {S : ℝ} (hS1 : 1 ≤ S) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ∧ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ≤ 320 * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have aux_sym_10652 : S / S⁻¹ ^ 14 = S ^ 15 := by
    rw [inv_pow, div_inv_eq_mul]; ring
  rw [aux_sym_10652, Real.log_pow]
  have h0 := Real.log_nonneg hS1
  have h1 := Real.log_le_sub_one_of_pos hS0
  push_cast
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left h1 hS0.le]

set_option maxHeartbeats 800000 in
theorem exists_of_nnreal_lem_3 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : AuxNs5183 w ω y x e δ) (aux_sym_8534 : aux_sym_788) (h_step_23733 : aux_sym_2804 (aux_sym_8534.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (h_step_2350 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      AuxNs5183 w ω y' (fun P => aux_sym_10207.AuxNs214.aux_sym_314 (w.A.res P) aux_sym_8534 ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  obtain ⟨⟨hS, h_step_50900, h_step_46111, hΛ⟩, hω, aux_sym_10160⟩ := hreg
  have h_step_49417 : (100 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have h_step_33617 : w.aux_sym_9065 ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans aux_sym_10160
  have h_step_51472 : (10 : ℝ) ^ 20 ≤ S := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_left₀ (by norm_num) h_step_49417 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_35407 : 0 ≤ w.aux_sym_9065 := by linarith
  have h_step_41078 : (0 : ℝ) ≤ ϱ := ϱ.2
  have aux_sym_4939 : 1 ≤ G := (one_le_pow₀ hS1).trans h_step_50900
  have aux_sym_6639 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_step_3110 : 1 ≤ S ^ 7 := one_le_pow₀ hS1
  have h_step_17420 : 20000 * S ^ 9 ≤ G := by
    have h1 : S ^ 50 = S ^ 9 * S ^ 41 := by ring
    have h2 : 20000 ≤ S ^ 41 := (by linarith : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have h3 : 0 ≤ S ^ 9 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have h_step_1348 : S ^ 7 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_step_42014 : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_step_9417 : Real.log (2 * G) ≤ 2 * S := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have h_step_46171 : 0 ≤ Real.log (2 * G) := Real.log_nonneg (by linarith)
  have htop : aux_sym_2804 (aux_sym_8534.top w.W) ≤ S := (pow_le_pow_iff_left₀ (aux_sym_6881 _) hS0.le two_ne_zero).1 h_step_23733
  have h_step_39879 : aux_sym_2804 (aux_sym_9505 w.W (aux_sym_9859 aux_sym_8534.I)) ≤ S := by
    rw [aux_sym_788.aux_sym_155 (W := w.W) aux_sym_8534, aux_eq_lem_6590] at htop
    exact htop
  have h_step_43938 : aux_sym_2804 (finsetDef_215 w.W aux_sym_8534.I) ≤ S := by
    rw [(dist_eq_lem_16 (of_finset_lem_244 (W := w.W) aux_sym_8534.I)).1]
    exact h_step_39879
  have hu : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 ≤ S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have h_step_14865 : S⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have h_step_30213 : 0 < S⁻¹ ^ 14 := by positivity
  have h_step_44959 : S⁻¹ ^ 14 ≤ 1 := pow_le_one₀ hu0 hu1
  have h_step_10168 : S * S⁻¹ ^ 14 = S⁻¹ ^ 13 := by
    calc S * S⁻¹ ^ 14 = S⁻¹ ^ 13 * (S * S⁻¹) := by ring
      _ = S⁻¹ ^ 13 := by rw [hu, mul_one]
  have h_step_32035 : S⁻¹ ^ 13 ≤ 1 := pow_le_one₀ hu0 hu1
  have h_step_19304 : 1 / (2 * G) ≤ S⁻¹ ^ 13 := by
    rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : S ^ 13 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_step_20352 : 4 * S⁻¹ ^ 13 ≤ S⁻¹ ^ 12 := by
    have : S⁻¹ ^ 13 = S⁻¹ ^ 12 * S⁻¹ := pow_succ _ _
    rw [this]
    have := mul_le_mul_of_nonneg_left h_step_14865 (pow_nonneg hu0 12)
    linarith
  obtain ⟨h_step_39931, h_step_26370⟩ := log_le_lem_649 hS1
  have h_step_1290 : (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) ≤ 320 * S ^ 3 := by
    have := mul_le_mul h_step_2350 h_step_26370 h_step_39931 hS0.le
    have e : S * (320 * S ^ 2) = 320 * S ^ 3 := by ring
    linarith
  have h_step_27283 : 0 ≤ (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) := mul_nonneg h_step_41078 h_step_39931
  have h_step_44554 : w.aux_sym_9065 * (S + 1) ≤ 2 * S ^ 2 := by
    have := mul_le_mul h_step_33617 (by linarith : S + 1 ≤ 2 * S) (by linarith) hS0.le
    have e : S * (2 * S) = 2 * S ^ 2 := by ring
    linarith
  have h_step_26036 : (ϱ : ℝ) * (w.aux_sym_9065 * (S + 1)) ≤ 2 * S ^ 3 := by
    have := mul_le_mul h_step_2350 h_step_44554 (by positivity) hS0.le
    have e : S * (2 * S ^ 2) = 2 * S ^ 3 := by ring
    linarith
  have h_step_17213 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans h_step_50900
  have h_step_17538 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
  have aux_sym_2784 : 1000 * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1000 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 3)
    have e : S * S ^ 3 = S ^ 4 := by ring
    linarith
  obtain ⟨t0, h_step_39536, -, h_step_21755⟩ := aux_sym_9833.Field.AuxNs305.dist_log_le_lem_31 w (aux_lem_15041 (aux_sym_1069.of_finset_lem_390 aux_sym_8534.I)) hS1 h_step_30213 h_step_44959 h_step_39879
  obtain ⟨n0, h_step_29813, -, h_step_22926⟩ := aux_sym_9833.Field.AuxNs305.dist_log_le_of_finset_lem_3 w aux_sym_8534.I hS1 h_step_30213 h_step_44959 h_step_43938
  have ht := (AuxNs1686.IsRat.g w h_step_39536 aux_sym_8534.g).smul ϱ
  have hn := (AuxNs1686.IsRat.g w h_step_29813 aux_sym_8534.g).smul ϱ
  have h_step_52736 : w.aux_sym_9065 ≤ 2 * G := by linarith
  have h_step_5508 : (2 * G) ^ 10 ≤ ω.Λ := by
    have h1 : 2 * G ≤ G ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by linarith : (0 : ℝ) ≤ G)
      rw [pow_two]; exact this
    have h2 : (2 * G) ^ 10 ≤ (G ^ 2) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
    have h3 : (G ^ 2) ^ 10 ≤ G ^ 1000 := by rw [← pow_mul]; exact pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    linarith
  have h_step_40367 : (100 : ℝ) ≤ 2 * G := by linarith
  obtain ⟨v1, h_step_33874, -, h_step_8853⟩ := aux_sym_9833.Field.AuxNs305.dist_log_le_lem_26 w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) h_step_40367 h_step_52736 h_step_19304 h_step_32035
    (by linarith) (by linarith) (by linarith) (by linarith) h_step_5508 hy ht
  have hX1 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 322 * S ^ 7 := by linarith
  have h_step_6656 := aux_le_lem_934 h_step_35407 h_step_33617 h_step_46171 h_step_9417 hX1 (by positivity)
  have e1 : 20 * S ^ 2 * (322 * S ^ 7) = 6440 * S ^ 9 := by ring
  obtain ⟨v2, h_step_2637, -, h_step_17865⟩ := aux_sym_9833.Field.AuxNs305.dist_log_le_lem_26 w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) h_step_40367 h_step_52736 h_step_19304 h_step_32035
    (by linarith) (by linarith) (by linarith) (by linarith) h_step_5508 h_step_33874 hn
  have hX2 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + S⁻¹ ^ 13 +
      (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 643 * S ^ 7 := by linarith
  have h_step_43708 := aux_le_lem_934 h_step_35407 h_step_33617 h_step_46171 h_step_9417 hX2 (by positivity)
  have e2 : 20 * S ^ 2 * (643 * S ^ 7) = 12860 * S ^ 9 := by ring
  refine ⟨v2, h_step_2637.mono ?_ ?_, ?_⟩
  · linarith
  · have h_step_38790 : S ^ 30 = S ^ 9 * S ^ 21 := by ring
    have h21 : 20000 ≤ S ^ 21 := (by linarith     : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have := mul_le_mul_of_nonneg_left h21 (by     positivity : (0 : ℝ) ≤ S ^ 9)
    linarith
  · obtain ⟨g, hg0, aux_sym_1561, hm⟩ := h
    refine ⟨g, hg0, aux_sym_1561, ?_⟩
    have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 ω hm (AuxNs26.AuxNs6603.aux_decl_400 ω h_step_8853 h_step_17865)
    refine AuxNs26.AuxNs6603.mono ω aux_sym_3246 (by have := pow_nonneg hu0 13; linarith) fun P hP hQ => ?_
    obtain ⟨h_step_17208, ⟨h_step_8187, -⟩, ⟨h_step_21208, -⟩⟩ := hQ
    have hPs : P ∈ w.aux_sym_5458 := hω (Finset.mem_coe.2 hP)
    have aux_sym_1417 : w.aux_sym_27 P (ϱ • (aux_sym_8534.g • t0)) = ϱ • (aux_sym_8534.g • w.aux_sym_27 P t0) := by
      rw [w.aux_sym_925 P ϱ, w.aux_eq_lem_7466 hPs aux_sym_8534.g t0]
    have hrn : w.aux_sym_27 P (ϱ • (aux_sym_8534.g • n0)) = ϱ • (aux_sym_8534.g • w.aux_sym_27 P n0) := by
      rw [w.aux_sym_925 P ϱ, w.aux_eq_lem_7466 hPs aux_sym_8534.g n0]
    have dt : dist (w.aux_sym_27 P (ϱ • (aux_sym_8534.g • t0))) (ϱ • aux_sym_8534.top (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [aux_sym_1417, aux_sym_788.aux_sym_155 (W := w.A.res P) aux_sym_8534, aux_sym_10020.dist_eq_of_nnreal_lem, _root_.dist_smul]
      have := mul_le_mul h_step_2350 (show dist (w.aux_sym_27 P t0) (aux_sym_9505 (w.A.res P) (aux_sym_9859 aux_sym_8534.I)) ≤ S⁻¹ ^ 14 from h_step_21755 P hPs)
        dist_nonneg hS0.le
      linarith
    have aux_sym_9054 : dist (w.aux_sym_27 P (ϱ • (aux_sym_8534.g • n0))) (ϱ • aux_sym_8534.aux_sym_191 (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [hrn, aux_sym_788.aux_sym_191, aux_sym_10020.dist_eq_of_nnreal_lem, _root_.dist_smul]
      have := mul_le_mul h_step_2350 (h_step_22926 P hPs) dist_nonneg hS0.le
      linarith
    show dist (w.aux_sym_27 P v2) ((x P ⊞₂ ϱ • aux_sym_8534.top (w.A.res P)) ⊞₂ ϱ • aux_sym_8534.aux_sym_191 (w.A.res P)) ≤ g P + (δ + S⁻¹ ^ 12)
    have e1 := dist_triangle (w.aux_sym_27 P v2) (w.aux_sym_27 P v1 ⊞₂ w.aux_sym_27 P (ϱ • (aux_sym_8534.g • n0)))
      ((x P ⊞₂ ϱ • aux_sym_8534.top (w.A.res P)) ⊞₂ ϱ • aux_sym_8534.aux_sym_191 (w.A.res P))
    have e2 := dist_lem_19 (w.aux_sym_27 P v1) (w.aux_sym_27 P (ϱ • (aux_sym_8534.g • n0))) (x P ⊞₂ ϱ • aux_sym_8534.top (w.A.res P))
      (ϱ • aux_sym_8534.aux_sym_191 (w.A.res P))
    have aux_sym_7858 := dist_triangle (w.aux_sym_27 P v1) (w.aux_sym_27 P y ⊞₂ w.aux_sym_27 P (ϱ • (aux_sym_8534.g • t0))) (x P ⊞₂ ϱ • aux_sym_8534.top (w.A.res P))
    have aux_sym_755 := dist_lem_19 (w.aux_sym_27 P y) (w.aux_sym_27 P (ϱ • (aux_sym_8534.g • t0))) (x P) (ϱ • aux_sym_8534.top (w.A.res P))
    linarith

end aux_sym_10207.AuxNs214
