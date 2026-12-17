module

public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero7
public import Proofs.Measure.MeasureGaloisNumberField208
public import Proofs.Measure.MeasureGaloisNumberFieldMem6
public import Proofs.Measure.MeasureGaloisNumberFieldEq68
public import Proofs.Measure.MeasureGaloisNumberFieldEq70
public import Proofs.Measure.MeasureGaloisNumberFieldLe209
public import Proofs.Measure.MeasurableMeasureNumberField4
public import Proofs.Galois.GaloisNumberFieldMatrix10
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasureGaloisNumberField158
public import Proofs.Measure.MeasureGaloisNumberField249

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem aux_sym_5632 (w₀ : AuxNs1686 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (aux_sym_10268 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : AuxNs1686 L, w.toAuxStruct6 = w₀.toAuxStruct6 →
    ∀ {ω : AuxNs26} {S G : ℝ}, w.AuxNs6363 ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, AuxNs6111 ω n k f β₀ h η → S ^ 12 ≤ h → h / c₀ ≤ G →
    ∀ {q₂ : ℕ} [NeZero q₂], aux_sym_6058 ω S n q₂ →
    w.AuxNs2627 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    ∀ {R B e δ ν : ℝ}, 1 ≤ R → R ≤ S ^ 5 → B ≤ G → 0 ≤ e → e ≤ 1 → 0 ≤ δ → δ ≤ S⁻¹ ^ 10 → 0 ≤ ν →
    (∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)),
      AuxNs2909 (fun o i => E i o) → aux_sym_2804 (algHomZmodNnrealDef w P n (fun β i => c₀ • aux_sym_3673 (n := k) f h η r β i) (fun _ => s) E) ≤ ν) →
    (∀ v : ℤ, 1 ≤ v → v ≤ 3 →
      aux_sym_7087 w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • aux_sym_3673 (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
        R B e δ) →
    ∀ τ : L ≃ₐ[ℚ] L,
      aux_sym_7087 w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • auxDef_8707 (n := k) f h η r h β i) (fun P _ => w.aux_sym_3555 P n (τ • ϖ))
        (3 * R + 20) (B + C * (h / c₀ * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * h * R / c₀))) (e + 1 / S)
        (3 * δ + S⁻¹ ^ 11) := by
  obtain ⟨C₁, h_step_12040, hC₁⟩ := AuxNs6437.alg_hom_le_lem_7 aux_sym_10268
  obtain ⟨aux_sym_4240, hHs⟩ := GaloisNumberFieldNs86.number_field_alg_hom_le_lem_5 ϖ
  obtain ⟨aux_sym_1951, h_step_31440, aux_sym_10051⟩ := aux_sym_7961.aux_lem_6367 w₀.toAuxStruct6 3 3 aux_sym_4240
  have hCf : 4 * aux_sym_1951 + 1 ≤ max C₁ (4 * aux_sym_1951 + 1) := le_max_right _ _
  refine ⟨max C₁ (4 * aux_sym_1951 + 1) + 8, by linarith, ?_⟩
  intro w hw ω S G hreg h_step_5293 n N k M r f h η c₀ hc₀ h_step_19800 hcard h_step_29253 β₀ h_step_3053 h_step_54327 h_step_41708 q₂ _ h_step_34892 h_step_34073 R B e δ ν
    hR1 hRS h_step_27561 he0 he1 aux_sym_6035 h_step_21803 h_step_12390 hν h_step_42453 τ
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1.1
  have h_step_50900 : S ^ 50 ≤ G := hreg.1.2.1
  have h_step_29810 : G ^ 1000 ≤ ω.Λ := hreg.1.2.2.2
  have hIn : w.AuxStruct101 ω := hreg.2.1
  have aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ S := hreg.2.2
  have h_step_18879 : (1 : ℝ) ≤ w.aux_sym_9065 := le_trans (by norm_num) w.fld_2853.hundred
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_step_28365 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have h_step_33623 : S ≤ G := h_step_28365.trans h_step_50900
  have h_step_298 : (100 : ℝ) ≤ G := h_step_4953.trans h_step_33623
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have h_step_33617 : w.aux_sym_9065 ≤ S := (le_self_pow₀ h_step_18879 (by norm_num)).trans aux_sym_10160
  have h_step_21983 : (1 : ℝ) ≤ S ^ 12 := one_le_pow₀ hS1
  have h_step_23650 : (1 : ℝ) ≤ h := h_step_3053.2.2.2.2.2.2.1
  have h_step_7459 : 0 < h := by linarith
  have hn1 : 1 ≤ n := h_step_3053.2.2.1
  have h_step_16350 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have h_step_40676 : (c₀ : ℝ) ≤ 1 := by exact_mod_cast h_step_19800
  have hδ1 : δ ≤ 1 / 2 := by
    have h1 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) h_step_4953
    have h2 : S⁻¹ ^ 10 ≤ S⁻¹ := pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)
    linarith [show (100 : ℝ)⁻¹ ≤ 1 / 2 by norm_num]
  set t : ℝ≥0 := ⟨h / c₀, div_nonneg h_step_7459.le h_step_16350.le⟩ with ht
  set t' : ℝ≥0 := ⟨c₀ / (3 * h), div_nonneg h_step_16350.le (by linarith)⟩ with ht'
  set a : ℝ≥0 := ⟨h, h_step_7459.le⟩ with ha
  have aux_sym_6778 : (t : ℝ) = h / c₀ := rfl
  have h_step_3167 : (t' : ℝ) = c₀ / (3 * h) := rfl
  have aux_sym_9696 : (a : ℝ) = h := rfl
  have h_step_39571 : 0 < a := NNReal.coe_pos.mp h_step_7459
  have h_step_38605 : t * c₀ = a := NNReal.eq (by push_cast [aux_sym_6778, aux_sym_9696]; field_simp)
  have h_step_14235 : t' * (3 * a) = c₀ := NNReal.eq (by push_cast [h_step_3167, aux_sym_9696]; field_simp)
  have htt' : (t' : ℝ) * t = 1 / 3 := by rw [aux_sym_6778, h_step_3167]; field_simp; try ring
  have h_step_43670 : h ≤ (t : ℝ) := by rw [aux_sym_6778]; exact le_div_self h_step_7459.le h_step_16350 h_step_40676
  have h_step_20814 : (100 : ℝ) ≤ S ^ 12 := le_trans h_step_4953 (le_self_pow₀ hS1 (by norm_num))
  have aux_sym_4050 : (2 : ℝ) ≤ t := by linarith
  have h_step_25335 : (t : ℝ) ≤ G := h_step_41708
  have h_step_40046 : (t' : ℝ) ≤ 1 / 3 := by
    rw [h_step_3167, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  intro Z aux_sym_5944
  have h_step_1733 : ∀ v : Fin 3, ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.algHomZmodDef_5 P n (aux_sym_358 S) (E P) fun ν => w.algHomDef_175 1 (Z ν)) →
          AuxNs5183 w ω y (fun P => algHomZmodNnrealDef w P n (fun β i => c₀ • aux_sym_3673 (n := k) f h η r β i)
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)) e δ := fun v =>
    h_step_42453 ((v.val + 1 : ℕ) : ℤ) (by omega) (by have := v.isLt; omega) Z aux_sym_5944
  choose y hyR h_step_32025 using h_step_1733
  have h_step_4308 : ∀ P ∈ ω.S, ∃ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n (aux_sym_358 S) E fun ν => w.algHomDef_175 1 (Z ν) := by
    intro P hP
    have hPs : P ∈ w.aux_sym_5458 := hIn hP
    have h_step_22959 : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₂ := h_step_34892 P hP
    have h_step_51406 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have h_step_48765 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h_step_50907 : ((P : ℕ) : ℝ) ^ n ≤ q₂ := le_trans (le_mul_of_one_le_right h_step_51406 h_step_48765) h_step_22959
    have hPQ : (P : ℕ) ^ n ≤ q₂ := by exact_mod_cast h_step_50907
    have hq : (0 : ℝ) < q₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q₂))
    have hd : (Fintype.card w.D : ℝ) ≤ S := w.card_le_lem_138.trans h_step_33617
    have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have h_step_1806 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ aux_sym_358 S := by
      show _ ≤ S⁻¹ ^ 20
      rw [div_le_iff₀ hq]
      push_cast
      have h_step_18322 : S ≤ S⁻¹ ^ 20 * S ^ 80 := by
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc S * S ^ 20 = S ^ 21 := by ring
          _ ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right hd h_step_51406
        _ ≤ (S⁻¹ ^ 20 * S ^ 80) * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right h_step_18322 h_step_51406
        _ = S⁻¹ ^ 20 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
        _ ≤ S⁻¹ ^ 20 * q₂ := mul_le_mul_of_nonneg_left h_step_22959 (by positivity)
    obtain ⟨E, hE⟩ := w.alg_hom_zmod_exists_lem_4 hPs n (q := fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) q₂ hPQ
      (fun _ => le_rfl) Z (by convert aux_sym_5944)
    exact ⟨E, by convert AuxNs4125.of_alg_hom_zmod_lem_7 w hE h_step_1806⟩
  let E₀ : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n) :=
    fun P => if hP : P ∈ ω.S then (h_step_4308 P hP).choose else fun _ _ => 0
  have h_step_35869 : ∀ P ∈ ω.S, w.algHomZmodDef_5 P n (aux_sym_358 S) (E₀ P) fun ν => w.algHomDef_175 1 (Z ν) := fun P hP => by
    simp only [E₀, dif_pos hP]; exact (h_step_4308 P hP).choose_spec
  have h_step_14260 : ∀ v, aux_sym_2804 (y v) ≤ ν + 3 * e + δ := fun v =>
    AuxNs6437.aux_le_lem_977 w hIn (hyR v) (h_step_32025 v E₀ h_step_35869) hδ1 (fun P hP => hν P hP _ _ (by convert (h_step_35869 P hP).1))
  let aux_sym_9587 : Fin 3 → Matrix (Fin 2) (Fin 2) (𝓞 L) := GaloisNumberFieldNs86.aux_sym_439
  have hoff : ∀ v, aux_sym_9587 v 0 0 * (τ • ϖ) + aux_sym_9587 v 0 1 ≠ 0 := GaloisNumberFieldNs86.aux_ne_zero_lem_396 (aux_sym_10268 τ)
  have h_step_52978 : aux_sym_7961.numberFieldLogSumDef_4 w.toAuxStruct6 3 3 aux_sym_4240 aux_sym_1951 := by rw [hw]; exact aux_sym_10051
  have aux_sym_7114 : (100 : ℝ) ≤ G ^ 3 := le_trans h_step_298 (le_self_pow₀ aux_sym_4939 (by norm_num))
  have h_step_50127 : R ≤ G := le_trans hRS (le_trans (pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 50)) h_step_50900)
  have h_step_41314 : (t : ℝ) * R ≤ G * G := mul_le_mul h_step_25335 h_step_50127 (by linarith) (by linarith)
  have h_step_35702 : 9 ≤ G * G := by nlinarith
  have h_step_9872 : 4 * (G * G) ≤ G ^ 3 := by
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ G by linarith) (mul_nonneg (by linarith : (0:ℝ) ≤ G) (by linarith : (0:ℝ) ≤ G))
    calc 4 * (G * G) ≤ G * (G * G) := this
      _ = G ^ 3 := by ring
  have hρ : ((3 : ℕ) : ℝ) * ((t : ℝ) * R + 3) ≤ G ^ 3 := by push_cast; linarith
  have h_step_20935 : (t : ℝ) * B ≤ G * G :=
    le_trans (mul_le_mul_of_nonneg_left h_step_27561 t.2) (mul_le_mul_of_nonneg_right h_step_25335 (by linarith))
  have hBs : ∑ _v : Fin 3, (t : ℝ) * B ≤ G ^ 3 := by simp only [Fin.sum_univ_three]; linarith
  have h_step_49929 : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) h_step_29810
  have h_step_17757 : Real.log ((3 : ℕ) : ℝ) ≤ G ^ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((3 : ℕ) : ℝ) by norm_num)
    push_cast at this ⊢; linarith
  have h_step_52163 : w.aux_sym_9065 ≤ G ^ 3 := by linarith [le_self_pow₀ aux_sym_4939 (show 3 ≠ 0 by norm_num)]
  obtain ⟨x, hx, h_step_50292⟩ := AuxNs6437.dist_log_eq_zero_of_number_field_lem_2 w ω (S := G ^ 3) (δ := (G ^ 3)⁻¹) (by linarith) hIn
    h_step_52163 (by rw [one_div]) (inv_le_one_of_one_le₀ (by linarith)) aux_sym_9587 GaloisNumberFieldNs86.det_lem_46 GaloisNumberFieldNs86.aux_ne_zero_lem_845 GaloisNumberFieldNs86.number_field_le_lem_12 (by norm_num) h_step_17757 (τ • ϖ)
    (hHs τ) hoff h_step_31440 h_step_52978 (y := fun v => t • y v) (R := (t : ℝ) * R) (B := fun _ => (t : ℝ) * B)
    (fun v => IsRat.aux_sym_7795 (hyR v) t) (by positivity) hρ hBs h_step_49929
  refine ⟨t' • x, ?_, ?_⟩
  · have hx' := IsRat.aux_sym_7795 hx t'
    refine MeasureIntegrableNs25.mono hx' ?_ ?_
    · push_cast
      have e1 : (t' : ℝ) * (3 * ((t : ℝ) * R + 3) + 2 * 3) = 3 * ((t' : ℝ) * t) * R + 15 * t' := by ring
      rw [e1, htt']; linarith
    · set aux_sym_2554 := max C₁ (4 * aux_sym_1951 + 1) + 8 with h_step_2377
      have h_step_7021 : aux_sym_1951 ≤ aux_sym_2554 := by linarith
      have h_step_5362 : 8 / 3 * aux_sym_1951 ≤ aux_sym_2554 := by linarith
      have h_step_54353 : 0 ≤ (ν + 3 * e + 2) ^ 2 := sq_nonneg _
      have aux_sym_2955 : ∀ v, aux_sym_2804 (t • y v) = (t : ℝ) * aux_sym_2804 (y v) := fun v => by
        have h1 := AuxNs6437.dist_eq_lem_125 (y v) 0 t
        first
          | rw [aux_sym_10020.eq_zero_of_nnreal_lem] at h1
          | rw [_root_.eq_zero_of_nnreal_lem] at h1
        exact h1
      have h_step_12338 : ∀ v, (aux_sym_2804 (t • y v) + 2) ^ 2 ≤ ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := fun v => by
        rw [aux_sym_2955]
        have h0 : 0 ≤ aux_sym_2804 (y v) := dist_nonneg
        have h1 := h_step_14260 v
        have h2 : (t : ℝ) * aux_sym_2804 (y v) ≤ t * (ν + 3 * e + δ) := mul_le_mul_of_nonneg_left h1 t.2
        have h3 : (t : ℝ) * δ ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 t.2
        have h4 : (0 : ℝ) ≤ t * aux_sym_2804 (y v) := mul_nonneg t.2 h0
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h_step_10244 : ∑ v : Fin 3, (aux_sym_2804 ((fun v => t • y v) v) + 2) ^ 2 ≤ 3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := by
        simp only [Fin.sum_univ_three]; linarith [h_step_12338 0, h_step_12338 1, h_step_12338 2]
      have h_step_34021 : (2 : ℝ) ≤ t * R := by
        have := mul_le_mul aux_sym_4050 hR1 (by norm_num) (by positivity : (0 : ℝ) ≤ t); linarith
      have aux_sym_5417 : Real.log (2 * ((t : ℝ) * R + 3)) ≤ 2 * Real.log (2 * t * R) := by
        have h1 := Real.log_pow (2 * (t : ℝ) * R) 2
        push_cast at h1
        rw [← h1]
        apply Real.log_le_log (by positivity)
        have hq := mul_le_mul_of_nonneg_right h_step_34021 (by linarith : (0 : ℝ) ≤ t * R)
        linarith
      have h_step_46413 : 0 ≤ Real.log (2 * ((t : ℝ) * R + 3)) := Real.log_nonneg (by linarith)
      have aux_sym_8385 : ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3)) ≤ (4 * t * R) * (2 * Real.log (2 * t * R)) :=
        mul_le_mul (by linarith) aux_sym_5417 h_step_46413 (by positivity)
      have h_step_37358 : ∑ _v : Fin 3, (t : ℝ) * B = 3 * (t * B) := by simp only [Fin.sum_univ_three]; ring
      rw [h_step_37358]
      have hA := mul_le_mul_of_nonneg_left h_step_10244 h_step_31440
      have hA' := mul_le_mul_of_nonneg_left aux_sym_8385 h_step_31440
      have aux_sym_5024 : (t' : ℝ) * (3 * (t * B) + aux_sym_1951 * ∑ v : Fin 3, (aux_sym_2804 ((fun v => t • y v) v) + 2) ^ 2 +
          aux_sym_1951 * ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3))) ≤
          (t' : ℝ) * (3 * (t * B) + aux_sym_1951 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            aux_sym_1951 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) := by
        apply mul_le_mul_of_nonneg_left _ t'.2
        linarith
      have heq : (t' : ℝ) * (3 * (t * B) + aux_sym_1951 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            aux_sym_1951 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) =
          B + aux_sym_1951 * (t * (ν + 3 * e + 2) ^ 2) + 8 / 3 * aux_sym_1951 * (R * Real.log (2 * t * R)) := by
        have e2 : (t' : ℝ) * (3 * (t * B) + aux_sym_1951 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            aux_sym_1951 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) = 3 * ((t' : ℝ) * t) * B +
            3 * ((t' : ℝ) * t) * (aux_sym_1951 * (t * (ν + 3 * e + 2) ^ 2)) + 8 * ((t' : ℝ) * t) * (aux_sym_1951 * (R * Real.log (2 * t * R))) := by
          ring
        rw [e2, htt']; ring
      have aux_sym_755 : 2 * h * R / c₀ = 2 * t * R := by rw [aux_sym_6778]; ring
      rw [aux_sym_755, ← aux_sym_6778]
      have h_step_28299 : 0 ≤ Real.log (2 * (t : ℝ) * R) := Real.log_nonneg (by linarith)
      have hc1 := mul_le_mul_of_nonneg_right h_step_7021 (mul_nonneg t.2 h_step_54353)
      have aux_sym_514 := mul_le_mul_of_nonneg_right h_step_5362 (mul_nonneg (by linarith : (0 : ℝ) ≤ R) h_step_28299)
      beta_reduce at aux_sym_5024
      have hfin : B + aux_sym_1951 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) + 8 / 3 * aux_sym_1951 * (R * Real.log (2 * t * R)) ≤
          B + aux_sym_2554 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * t * R)) := by
        have h_step_43986 : aux_sym_1951 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) ≤ aux_sym_2554 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) := hc1
        have h_step_41168 : 8 / 3 * aux_sym_1951 * (R * Real.log (2 * (t : ℝ) * R)) ≤ aux_sym_2554 * (R * Real.log (2 * (t : ℝ) * R)) := aux_sym_514
        linarith only [h_step_43986, h_step_41168]
      exact (aux_sym_5024.trans_eq heq).trans hfin
  · intro E hE
    choose g hg0 hgs hgm using fun v : Fin 3 => h_step_32025 v E hE
    have hS0 : (0 : ℝ) < S := by linarith
    have h_step_14751 : 100 * S ≤ h := by
      have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h_step_4953 hS0.le
      linarith
    have h_step_11361 : 7 * (t' : ℝ) ≤ 1 / S := by
      rw [h_step_3167]
      have h_step_13127 := mul_le_mul_of_nonneg_right h_step_40676 hS0.le
      calc 7 * (c₀ / (3 * h)) = 7 * c₀ / (3 * h) := by ring
        _ ≤ 1 / S := by
          rw [div_le_div_iff₀ (by positivity) hS0]; linarith
    have h_step_49030 : (G ^ 3)⁻¹ ≤ S⁻¹ ^ 11 := by
      rw [inv_pow]
      apply inv_anti₀ (by positivity)
      calc S ^ 11 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
        _ ≤ G := h_step_50900
        _ ≤ G ^ 3 := le_self_pow₀ aux_sym_4939 (by norm_num)
    have h_step_35970 : (G ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨fun P => (1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ), fun P =>
      add_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hg0 0 P) (hg0 1 P)) (hg0 2 P)))
        (by positivity), ?_, ?_⟩
    · have hsplit : ∑ P ∈ ω.S, ω.w P * ((1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ)) =
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 0 P) + (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 1 P) +
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 2 P) + 7 * (t' : ℝ) * ∑ P ∈ ω.S, ω.w P := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P _ => by ring
      refine (le_of_eq hsplit).trans ?_
      rw [ω.aux_sym_7409]
      linarith [hgs 0, hgs 1, hgs 2]
    · refine AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω (AuxNs26.AuxNs6603.aux_decl_400 ω (AuxNs26.AuxNs6603.aux_decl_400 ω h_step_50292 (hgm 0))
        (hgm 1)) (hgm 2)) (by linarith) ?_
      rintro P hP ⟨⟨⟨hQ, h_step_17208⟩, h_step_8187⟩, h_step_21208⟩
      beta_reduce
      have hP' : P ∈ w.aux_sym_5458 := hIn hP
      have h_step_37782 := h_step_5293 P hP
      have h_step_54988 := le_max_right C₁ (4 * aux_sym_1951 + 1)
      have h_step_6846 := le_max_left C₁ (4 * aux_sym_1951 + 1)
      have h_step_33286 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      have h_step_7542 : 7 ≤ (P : ℕ) := by exact_mod_cast h_step_33286
      have h_step_7876 : C₁ ≤ ((P : ℕ) : ℝ) := by linarith
      have hU : AuxNs2909 (fun o i => E P i o) := by convert (hE P hP).1
      have hrp := h_step_29253 P hP
      have hb : ∀ β : Fin N × Fin k × Fin M, AuxNs5949 n (aux_sym_9270 f h η β) := fun β => AuxNs6437.aux_lem_16932 h_step_3053 β
      have hc : ∀ β : Fin N × Fin k × Fin M, AuxNs5949 n (nnrealSumDef_2 (n := k) f h η β.1) :=
        fun β => AuxNs6437.aux_lem_13792 h_step_3053 β.1
      have hbs : ∀ (β : Fin N × Fin k × Fin M) j μ, aux_sym_9270 f h η β j μ ≠ 0 →
          μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * (a : ℝ) :=
        fun β j μ aux_sym_8036 => AuxNs6437.aux_le_lem_8368 w.aux_sym_545 h_step_3053 hP β j μ aux_sym_8036
      have h_step_36312 : ∀ (β : Fin N × Fin k × Fin M) j μ, aux_sym_9270 f h η β j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * (a : ℝ) :=
        fun β j μ aux_sym_8036 => by
          obtain ⟨-, h1, h2⟩ := hbs β j μ aux_sym_8036
          rw [aux_sym_9696] at h1 h2 ⊢
          exact ⟨by linarith, by linarith⟩
      let T : Fin 3 → (w.A.res P).M.F := fun v => algHomZmodNnrealDef w P n (fun β i => c₀ • aux_sym_3673 (n := k) f h η r β i)
        (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)
      have hst : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)), AuxNs5949 n (c₀ • aux_sym_3673 (n := k) f h η r β i) :=
        fun β i => AuxNs6437.of_nnreal_lem_302 (AuxNs6437.of_nnreal_lem_35 (hb β) (hc β) i) c₀
      have h_step_18244 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          AuxNs5949 n ((a • nnrealDef_146 r (aux_sym_9270 f h η β) (nnrealSumDef_2 (n := k) f h η β.1)) i) :=
        fun β i => AuxNs6437.of_nnreal_lem_302 (AuxNs6437.of_nnreal_lem_35 (hb β) (hc β) i) a
      have hT' : ∀ v : Fin 3, algHomZmodNnrealDef w P n (fun β i => (a • nnrealDef_146 r (aux_sym_9270 f h η β) (nnrealSumDef_2 (n := k) f h η β.1)) i)
          (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) = t • T v := by
        intro v
        rw [show t • T v = algHomZmodNnrealDef w P n (fun β i => t • (c₀ • aux_sym_3673 (n := k) f h η r β i))
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) from
          (AuxNs6437.eq_of_alg_hom_zmod_lem_5 w P h_step_7542 n (fun β i => c₀ • aux_sym_3673 (n := k) f h η r β i) hst t _ (E P) (by convert hU)).symm]
        congr 1
        funext β i
        rw [← h_step_38605, mul_smul]
        rfl
      let nd : Fin 3 → OnePoint (aux_sym_7243 P) := fun v => ((((v.val + 1 : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))
      have hnd : Function.Injective nd := GaloisNumberFieldNs86.aux_injective_lem_112 (P : ℕ) (by omega)
      have h_step_21853 : ∀ v, w.ι P hP' (aux_sym_9587 v 0 0) * (aux_sym_10033.aux_sym_283 (nd v)).1 + w.ι P hP' (aux_sym_9587 v 0 1) * (aux_sym_10033.aux_sym_283 (nd v)).2 = 0 := by
        intro v
        simp [aux_sym_9587, GaloisNumberFieldNs86.aux_sym_439, nd, aux_sym_10033.aux_sym_283, map_intCast]
      let s : OnePoint (aux_sym_7243 P) := ((((w.aux_sym_3555 P n (τ • ϖ)).val : ℕ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))
      have hs : s ∉ Set.range nd := by
        rintro ⟨v, aux_sym_6589⟩
        have h1 : (((v.val + 1 : ℕ) : ℤ) : aux_sym_7243 P) = (((w.aux_sym_3555 P n (τ • ϖ)).val : ℕ) : aux_sym_7243 P) :=
          OnePoint.coe_injective aux_sym_6589
        rw [← AuxNs6437.aux_eq_lem_441 w hP' hn1] at h1
        have h_step_756 := v.isLt
        exact hC₁ w P hP' h_step_7876 τ ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega) h1.symm
      have aux_sym_2202 : (aux_sym_10033.aux_sym_283 s).1 = (aux_sym_10033.aux_sym_283 s).2 * w.ι P hP' (τ • ϖ) := by
        have e1 : aux_sym_10033.aux_sym_283 s = ((((w.aux_sym_3555 P n (τ • ϖ)).val : ℕ) : aux_sym_7243 P), 1) := by simp [s, aux_sym_10033.aux_sym_283]
        rw [e1, AuxNs6437.aux_eq_lem_441 w hP' hn1, one_mul]
      let z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun p =>
        if p = nd 0 then t • T 0 else if p = nd 1 then t • T 1 else t • T 2
      have aux_sym_6080 : ∀ v, z (nd v) = t • T v := by
        intro v
        simp only [z]
        split_ifs with h0 h1
        · rw [hnd h0]
        · rw [hnd h1]
        · revert h0 h1
          fin_cases v
          exacts [fun h0 _ => (h0 rfl).elim, fun _ h1 => (h1 rfl).elim, fun _ _ => rfl]
      have h_step_2225 := AuxNs6437.finset_of_alg_hom_zmod_lem_2 w P h_step_7542 hn1 hrp (E P) (by convert hU) h_step_39571 (fun β => aux_sym_9270 f h η β)
        (fun β => nnrealSumDef_2 (n := k) f h η β.1) hb hc (fun β j μ => AuxNs6437.aux_sym_3905 f h η β j μ) hbs
        (fun β j μ => AuxNs6437.aux_le_lem_7375 h_step_3053 β j μ) z (fun v => (aux_sym_6080 v).trans (hT' v).symm)
        (w.aux_sym_3555 P n (τ • ϖ))
      have hH : aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s = algHomZmodNnrealDef w P n
          (fun β i => ((3 * a) • nnrealDef_140 r (a : ℝ) (aux_sym_9270 f h η β) (nnrealSumDef_2 (n := k) f h η β.1)) i)
          (fun _ => w.aux_sym_3555 P n (τ • ϖ)) (E P) := h_step_2225
      have h_step_12117 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          AuxNs5949 n (((3 * a) • nnrealDef_140 r (a : ℝ) (aux_sym_9270 f h η β) (nnrealSumDef_2 (n := k) f h η β.1)) i) :=
        fun β i => AuxNs6437.of_nnreal_lem_302 (AuxNs6437.of_nnreal_lem_413 h_step_7459 (hb β) (hc β) (h_step_36312 β) i) (3 * a)
      have h_step_431 : algHomZmodNnrealDef w P n (fun β i => c₀ • auxDef_8707 (n := k) f h η r h β i) (fun _ => w.aux_sym_3555 P n (τ • ϖ)) (E P) =
          t' • algHomZmodNnrealDef w P n (fun β i => ((3 * a) • nnrealDef_140 r (a : ℝ) (aux_sym_9270 f h η β) (nnrealSumDef_2 (n := k) f h η β.1)) i)
            (fun _ => w.aux_sym_3555 P n (τ • ϖ)) (E P) := by
        rw [← AuxNs6437.eq_of_alg_hom_zmod_lem_5 w P h_step_7542 n
          (fun β i => ((3 * a) • nnrealDef_140 r (a : ℝ) (aux_sym_9270 f h η β) (nnrealSumDef_2 (n := k) f h η β.1)) i) h_step_12117 t' _ (E P) (by convert hU)]
        congr 1
        funext β i
        rw [← h_step_14235, mul_smul]
        rfl
      have hm : ∀ v, (z (nd v)).aux_sym_181 = 0 := fun v => by
        rw [aux_sym_6080 v, ← hT' v]
        exact AuxNs6437.eq_zero_of_alg_hom_zmod_lem w P h_step_7542 n _ h_step_18244 _ (E P) (by convert hU)
      have h_step_37899 : ∀ v, dist (w.aux_sym_27 P (t • y v)) (z (nd v)) = (t : ℝ) * dist (w.aux_sym_27 P (y v)) (T v) := fun v => by
        rw [aux_sym_6080 v, w.aux_sym_925, AuxNs6437.dist_eq_lem_125]
      have hQx := hQ hP' nd hnd h_step_21853 s hs aux_sym_2202 z
      beta_reduce at hQx
      simp only [Fin.sum_univ_three, hm, add_zero, abs_zero, h_step_37899] at hQx
      have hD : dist (w.aux_sym_27 P x) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
          (t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹ := by
        have e0 := mul_le_mul_of_nonneg_left h_step_17208 (NNReal.coe_nonneg t)
        have e1 := mul_le_mul_of_nonneg_left h_step_8187 (NNReal.coe_nonneg t)
        have e2 := mul_le_mul_of_nonneg_left h_step_21208 (NNReal.coe_nonneg t)
        push_cast at hQx
        linarith
      rw [h_step_431, w.aux_sym_925, AuxNs6437.dist_eq_lem_125, ← hH]
      have h1 := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg t')
      have e : (t' : ℝ) * ((t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹) =
          ((t' : ℝ) * t) * (g 0 P + g 1 P + g 2 P) + 3 * ((t' : ℝ) * t) * δ + 6 * t' + t' * (G ^ 3)⁻¹ := by ring
      rw [e, htt'] at h1
      have h2 : (t' : ℝ) * (G ^ 3)⁻¹ ≤ t' := mul_le_of_le_one_right (NNReal.coe_nonneg t') h_step_35970
      have h3 : (0 : ℝ) ≤ S⁻¹ ^ 11 := by positivity
      linarith

end aux_sym_10207.AuxNs214
