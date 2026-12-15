module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.ArtinGalois.ConvexMeasureNs2076ArtinGaloisMatrix
public import Proofs.ArtinGalois.ConvexMeasureNs2076ArtinGaloisPrime
public import Proofs.ArtinGalois.ConvexMeasureNs2076SumMem1888
public import Proofs.ArtinGalois.ConvexMeasureNs2076ArtinGaloisEq
public import Proofs.ArtinGalois.ConvexMeasureNs2076ArtinGaloisEqPart2
public import Proofs.ArtinGalois.ConvexMeasureNs2076ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasureEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs2154Matrix26
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ArtinGalois.ArtinGaloisNs1880ConvexMeasureMem
public import Proofs.ArtinGalois.QuantitativeConvexMeasure1232

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem polynomial_rings_mem_of_has_deriv_deriv_lem (w₀ : CombinatoricsGraphNs232 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (coreArithmeticDef_2740 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : CombinatoricsGraphNs232 L, w.toConvexMeasureReductionNs = w₀.toConvexMeasureReductionNs →
    ∀ {ω : ConvexMeasureNs10} {S G : ℝ}, w.ConvexMeasureNs2052 ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, ConvexMeasureNs1968 ω n k f β₀ h η → S ^ 12 ≤ h → h / c₀ ≤ G →
    ∀ {q₂ : ℕ} [NeZero q₂], ContainsSpecialLinear ω S n q₂ →
    w.ArtinGaloisNs1154 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    ∀ {R B e δ ν : ℝ}, 1 ≤ R → R ≤ S ^ 5 → B ≤ G → 0 ≤ e → e ≤ 1 → 0 ≤ δ → δ ≤ S⁻¹ ^ 10 → 0 ≤ ν →
    (∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)),
      MatrixLinearNs1134 (fun o i => E i o) → norm_integral_eq_of_measurable_lem (primeZmodDef_52 w P n (fun β i => c₀ • CoreArithmeticNs1442 (n := k) f h η r β i) (fun _ => s) E) ≤ ν) →
    (∀ v : ℤ, 1 ≤ v → v ≤ 3 →
      MatrixLinearExpansionNs w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • CoreArithmeticNs1442 (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
        R B e δ) →
    ∀ τ : L ≃ₐ[ℚ] L,
      MatrixLinearExpansionNs w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • artinGaloisDef_1022 (n := k) f h η r h β i) (fun P _ => w.matrix_linear_exists_lem_470 P n (τ • ϖ))
        (3 * R + 20) (B + C * (h / c₀ * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * h * R / c₀))) (e + 1 / S)
        (3 * δ + S⁻¹ ^ 11) := by
  obtain ⟨C₁, h_le_hyp_3296, hC₁⟩ := ConvexMeasureNs2076.prime_ne_lem coreArithmeticDef_2740
  obtain ⟨CoreArithmeticNs1650, hHs⟩ := ArtinGaloisNs2154.artin_galois_le_lem_1824 ϖ
  obtain ⟨CoreArithmeticNs782, h_le_hyp_8794, prop_fld_2190⟩ := MatrixLinearNs2048.core_arithmetic_exists_lem_282 w₀.toConvexMeasureReductionNs 3 3 CoreArithmeticNs1650
  have hCf : 4 * CoreArithmeticNs782 + 1 ≤ max C₁ (4 * CoreArithmeticNs782 + 1) := le_max_right _ _
  refine ⟨max C₁ (4 * CoreArithmeticNs782 + 1) + 8, by linarith, ?_⟩
  intro w hw ω S G hreg h_le_hyp_1434 n N k M r f h η c₀ hc₀ h_le_hyp_5498 hcard h_poly_hyp_56 β₀ h_le_hyp_860 h_eq_hyp_9522 h_step_hyp_47188 q₂ _ h_eq_hyp_6070 h_eq_hyp_5914 R B e δ ν
    hR1 hRS h_le_hyp_7698 he0 he1 prop_fld_1244 h_le_hyp_6056 h_lt_hyp_468 hν h_step_hyp_47996 τ
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hreg.1.1
  have h_step_hyp_57512 : S ^ 50 ≤ G := hreg.1.2.1
  have h_le_hyp_8320 : G ^ 1000 ≤ ω.Λ := hreg.1.2.2.2
  have hIn : w.ArtinGaloisNs846 ω := hreg.2.1
  have prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ S := hreg.2.2
  have h_ne_hyp_148 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := le_trans (by norm_num) w.val_fld_6436.hundred
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_hyp_7924 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have h_le_hyp_9450 : S ≤ G := h_le_hyp_7924.trans h_step_hyp_57512
  have h_le_hyp_64 : (100 : ℝ) ≤ G := h_le_hyp_1344.trans h_le_hyp_9450
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h_le_hyp_9446 : w.artinGaloisDef_1328 ≤ S := (le_self_pow₀ h_ne_hyp_148 (by norm_num)).trans prop_fld_2202
  have h_step_hyp_24836 : (1 : ℝ) ≤ S ^ 12 := one_le_pow₀ hS1
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := h_le_hyp_860.2.2.2.2.2.2.1
  have h_le_hyp_2020 : 0 < h := by linarith
  have hn1 : 1 ≤ n := h_le_hyp_860.2.2.1
  have h_lt_hyp_626 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have h_le_hyp_11344 : (c₀ : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_5498
  have hδ1 : δ ≤ 1 / 2 := by
    have h1 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) h_le_hyp_1344
    have h2 : S⁻¹ ^ 10 ≤ S⁻¹ := pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)
    linarith [show (100 : ℝ)⁻¹ ≤ 1 / 2 by norm_num]
  set t : ℝ≥0 := ⟨h / c₀, div_nonneg h_le_hyp_2020.le h_lt_hyp_626.le⟩ with ht
  set t' : ℝ≥0 := ⟨c₀ / (3 * h), div_nonneg h_lt_hyp_626.le (by linarith)⟩ with ht'
  set a : ℝ≥0 := ⟨h, h_le_hyp_2020.le⟩ with ha
  have matrix_linear_mem_lem_1702 : (t : ℝ) = h / c₀ := rfl
  have h_iff_hyp_12 : (t' : ℝ) = c₀ / (3 * h) := rfl
  have matrix_linear_eq_zero_lem_1486 : (a : ℝ) = h := rfl
  have h_card_lt_hyp_24 : 0 < a := NNReal.coe_pos.mp h_le_hyp_2020
  have h_step_hyp_43700 : t * c₀ = a := NNReal.eq (by push_cast [matrix_linear_mem_lem_1702, matrix_linear_eq_zero_lem_1486]; field_simp)
  have h_step_hyp_16144 : t' * (3 * a) = c₀ := NNReal.eq (by push_cast [h_iff_hyp_12, matrix_linear_eq_zero_lem_1486]; field_simp)
  have htt' : (t' : ℝ) * t = 1 / 3 := by rw [matrix_linear_mem_lem_1702, h_iff_hyp_12]; field_simp; try ring
  have h_eq_hyp_7622 : h ≤ (t : ℝ) := by rw [matrix_linear_mem_lem_1702]; exact le_div_self h_le_hyp_2020.le h_lt_hyp_626 h_le_hyp_11344
  have h_le_hyp_5796 : (100 : ℝ) ≤ S ^ 12 := le_trans h_le_hyp_1344 (le_self_pow₀ hS1 (by norm_num))
  have polynomial_rings_eq_lem_2624 : (2 : ℝ) ≤ t := by linarith
  have h_le_hyp_7066 : (t : ℝ) ≤ G := h_step_hyp_47188
  have h_le_hyp_11178 : (t' : ℝ) ≤ 1 / 3 := by
    rw [h_iff_hyp_12, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  intro Z IsConvexMeasureExistsPred82
  have h_step_hyp_2006 : ∀ v : Fin 3, ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.IsPrimeZmodPropPred2 P n (tau_2 S) (E P) fun ν => w.artinGaloisDef_1058 1 (Z ν)) →
          CoreArithmeticNs3040 w ω y (fun P => primeZmodDef_52 w P n (fun β i => c₀ • CoreArithmeticNs1442 (n := k) f h η r β i)
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)) e δ := fun v =>
    h_step_hyp_47996 ((v.val + 1 : ℕ) : ℤ) (by omega) (by have := v.isLt; omega) Z IsConvexMeasureExistsPred82
  choose y hyR h_step_hyp_36306 using h_step_hyp_2006
  have h_step_hyp_4904 : ∀ P ∈ ω.S, ∃ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n (tau_2 S) E fun ν => w.artinGaloisDef_1058 1 (Z ν) := by
    intro P hP
    have hPs : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
    have h_step_hyp_25968 : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₂ := h_eq_hyp_6070 P hP
    have h_ne_zero_hyp_1918 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have h_le_hyp_13516 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h_le_hyp_14084 : ((P : ℕ) : ℝ) ^ n ≤ q₂ := le_trans (le_mul_of_one_le_right h_ne_zero_hyp_1918 h_le_hyp_13516) h_step_hyp_25968
    have hPQ : (P : ℕ) ^ n ≤ q₂ := by exact_mod_cast h_le_hyp_14084
    have hq : (0 : ℝ) < q₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q₂))
    have hd : (Fintype.card w.D : ℝ) ≤ S := w.finrank_card_le_lem_22.trans h_le_hyp_9446
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have h_sum_hyp_8 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ tau_2 S := by
      show _ ≤ S⁻¹ ^ 20
      rw [div_le_iff₀ hq]
      push_cast
      have h_le_hyp_5094 : S ≤ S⁻¹ ^ 20 * S ^ 80 := by
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc S * S ^ 20 = S ^ 21 := by ring
          _ ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right hd h_ne_zero_hyp_1918
        _ ≤ (S⁻¹ ^ 20 * S ^ 80) * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right h_le_hyp_5094 h_ne_zero_hyp_1918
        _ = S⁻¹ ^ 20 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
        _ ≤ S⁻¹ ^ 20 * q₂ := mul_le_mul_of_nonneg_left h_step_hyp_25968 (by positivity)
    obtain ⟨E, hE⟩ := w.card_zmod_eq_of_prime_lem_6 hPs n (q := fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) q₂ hPQ
      (fun _ => le_rfl) Z (by convert IsConvexMeasureExistsPred82)
    exact ⟨E, by convert ArtinGaloisNs1880.artin_galois_prop_of_prime_zmod_lem_10 w hE h_sum_hyp_8⟩
  let E₀ : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n) :=
    fun P => if hP : P ∈ ω.S then (h_step_hyp_4904 P hP).choose else fun _ _ => 0
  have h_step_hyp_40588 : ∀ P ∈ ω.S, w.IsPrimeZmodPropPred2 P n (tau_2 S) (E₀ P) fun ν => w.artinGaloisDef_1058 1 (Z ν) := fun P hP => by
    simp only [E₀, dif_pos hP]; exact (h_step_hyp_4904 P hP).choose_spec
  have h_step_hyp_16176 : ∀ v, norm_integral_eq_of_measurable_lem (y v) ≤ ν + 3 * e + δ := fun v =>
    ConvexMeasureNs2076.artin_galois_le_of_prime_lem_6 w hIn (hyR v) (h_step_hyp_36306 v E₀ h_step_hyp_40588) hδ1 (fun P hP => hν P hP _ _ (by convert (h_step_hyp_40588 P hP).1))
  let submoduleZmodDef_2 : Fin 3 → Matrix (Fin 2) (Fin 2) (𝓞 L) := ArtinGaloisNs2154.matrixDef_26
  have hoff : ∀ v, submoduleZmodDef_2 v 0 0 * (τ • ϖ) + submoduleZmodDef_2 v 0 1 ≠ 0 := ArtinGaloisNs2154.artin_galois_ne_zero_lem_286 (coreArithmeticDef_2740 τ)
  have h_eq_hyp_9254 : MatrixLinearNs2048.IsLogSumExistsPred8 w.toConvexMeasureReductionNs 3 3 CoreArithmeticNs1650 CoreArithmeticNs782 := by rw [hw]; exact prop_fld_2190
  have val_fld_4290 : (100 : ℝ) ≤ G ^ 3 := le_trans h_le_hyp_64 (le_self_pow₀ val_fld_2938 (by norm_num))
  have h_eq_hyp_8782 : R ≤ G := le_trans hRS (le_trans (pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 50)) h_step_hyp_57512)
  have h_norm_le_hyp_128 : (t : ℝ) * R ≤ G * G := mul_le_mul h_le_hyp_7066 h_eq_hyp_8782 (by linarith) (by linarith)
  have h_step_hyp_40434 : 9 ≤ G * G := by nlinarith
  have h_le_hyp_2670 : 4 * (G * G) ≤ G ^ 3 := by
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ G by linarith) (mul_nonneg (by linarith : (0:ℝ) ≤ G) (by linarith : (0:ℝ) ≤ G))
    calc 4 * (G * G) ≤ G * (G * G) := this
      _ = G ^ 3 := by ring
  have hρ : ((3 : ℕ) : ℝ) * ((t : ℝ) * R + 3) ≤ G ^ 3 := by push_cast; linarith
  have h_step_hyp_23630 : (t : ℝ) * B ≤ G * G :=
    le_trans (mul_le_mul_of_nonneg_left h_le_hyp_7698 t.2) (mul_le_mul_of_nonneg_right h_le_hyp_7066 (by linarith))
  have hBs : ∑ _v : Fin 3, (t : ℝ) * B ≤ G ^ 3 := by simp only [Fin.sum_univ_three]; linarith
  have h_step_hyp_56418 : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)) h_le_hyp_8320
  have h_log_le_hyp_354 : Real.log ((3 : ℕ) : ℝ) ≤ G ^ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((3 : ℕ) : ℝ) by norm_num)
    push_cast at this ⊢; linarith
  have h_le_hyp_14426 : w.artinGaloisDef_1328 ≤ G ^ 3 := by linarith [le_self_pow₀ val_fld_2938 (show 3 ≠ 0 by norm_num)]
  obtain ⟨x, hx, h_step_hyp_56812⟩ := ConvexMeasureNs2076.artin_galois_prop_of_matrix_det_lem_24 w ω (S := G ^ 3) (δ := (G ^ 3)⁻¹) (by linarith) hIn
    h_le_hyp_14426 (by rw [one_div]) (inv_le_one_of_one_le₀ (by linarith)) submoduleZmodDef_2 ArtinGaloisNs2154.det_inj_ne_zero_lem_2 ArtinGaloisNs2154.artin_galois_eq_lem_7338 ArtinGaloisNs2154.artin_galois_prop_lem_2200 (by norm_num) h_log_le_hyp_354 (τ • ϖ)
    (hHs τ) hoff h_le_hyp_8794 h_eq_hyp_9254 (y := fun v => t • y v) (R := (t : ℝ) * R) (B := fun _ => (t : ℝ) * B)
    (fun v => IsRat.convex_measure_prop_lem_1232 (hyR v) t) (by positivity) hρ hBs h_step_hyp_56418
  refine ⟨t' • x, ?_, ?_⟩
  · have hx' := IsRat.convex_measure_prop_lem_1232 hx t'
    refine ConvexMeasureBasicNs2.mono hx' ?_ ?_
    · push_cast
      have e1 : (t' : ℝ) * (3 * ((t : ℝ) * R + 3) + 2 * 3) = 3 * ((t' : ℝ) * t) * R + 15 * t' := by ring
      rw [e1, htt']; linarith
    · set MatrixLinearNs730 := max C₁ (4 * CoreArithmeticNs782 + 1) + 8 with h_step_hyp_2768
      have h_le_hyp_1892 : CoreArithmeticNs782 ≤ MatrixLinearNs730 := by linarith
      have h_le_hyp_1446 : 8 / 3 * CoreArithmeticNs782 ≤ MatrixLinearNs730 := by linarith
      have h_step_hyp_61424 : 0 ≤ (ν + 3 * e + 2) ^ 2 := sq_nonneg _
      have supp_deg_mem_lem : ∀ v, norm_integral_eq_of_measurable_lem (t • y v) = (t : ℝ) * norm_integral_eq_of_measurable_lem (y v) := fun v => by
        have h1 := ConvexMeasureNs2076.abs_le_lem_2030 (y v) 0 t
        first
          | rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_2] at h1
          | rw [_root_.convex_measure_eq_zero_lem_2] at h1
        exact h1
      have h_abs_hyp_36 : ∀ v, (norm_integral_eq_of_measurable_lem (t • y v) + 2) ^ 2 ≤ ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := fun v => by
        rw [supp_deg_mem_lem]
        have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (y v) := dist_nonneg
        have h1 := h_step_hyp_16176 v
        have h2 : (t : ℝ) * norm_integral_eq_of_measurable_lem (y v) ≤ t * (ν + 3 * e + δ) := mul_le_mul_of_nonneg_left h1 t.2
        have h3 : (t : ℝ) * δ ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 t.2
        have h4 : (0 : ℝ) ≤ t * norm_integral_eq_of_measurable_lem (y v) := mul_nonneg t.2 h0
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h_eq_hyp_1790 : ∑ v : Fin 3, (norm_integral_eq_of_measurable_lem ((fun v => t • y v) v) + 2) ^ 2 ≤ 3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := by
        simp only [Fin.sum_univ_three]; linarith [h_abs_hyp_36 0, h_abs_hyp_36 1, h_abs_hyp_36 2]
      have h_le_hyp_9560 : (2 : ℝ) ≤ t * R := by
        have := mul_le_mul polynomial_rings_eq_lem_2624 hR1 (by norm_num) (by positivity : (0 : ℝ) ≤ t); linarith
      have diff_on_diff_exists_lem_8 : Real.log (2 * ((t : ℝ) * R + 3)) ≤ 2 * Real.log (2 * t * R) := by
        have h1 := Real.log_pow (2 * (t : ℝ) * R) 2
        push_cast at h1
        rw [← h1]
        apply Real.log_le_log (by positivity)
        have hq := mul_le_mul_of_nonneg_right h_le_hyp_9560 (by linarith : (0 : ℝ) ≤ t * R)
        linarith
      have h_log_le_hyp_998 : 0 ≤ Real.log (2 * ((t : ℝ) * R + 3)) := Real.log_nonneg (by linarith)
      have matrixLinearDef_1242 : ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3)) ≤ (4 * t * R) * (2 * Real.log (2 * t * R)) :=
        mul_le_mul (by linarith) diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
      have h_sum_hyp_226 : ∑ _v : Fin 3, (t : ℝ) * B = 3 * (t * B) := by simp only [Fin.sum_univ_three]; ring
      rw [h_sum_hyp_226]
      have hA := mul_le_mul_of_nonneg_left h_eq_hyp_1790 h_le_hyp_8794
      have hA' := mul_le_mul_of_nonneg_left matrixLinearDef_1242 h_le_hyp_8794
      have core_arithmetic_exists_lem_630 : (t' : ℝ) * (3 * (t * B) + CoreArithmeticNs782 * ∑ v : Fin 3, (norm_integral_eq_of_measurable_lem ((fun v => t • y v) v) + 2) ^ 2 +
          CoreArithmeticNs782 * ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3))) ≤
          (t' : ℝ) * (3 * (t * B) + CoreArithmeticNs782 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            CoreArithmeticNs782 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) := by
        apply mul_le_mul_of_nonneg_left _ t'.2
        linarith
      have heq : (t' : ℝ) * (3 * (t * B) + CoreArithmeticNs782 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            CoreArithmeticNs782 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) =
          B + CoreArithmeticNs782 * (t * (ν + 3 * e + 2) ^ 2) + 8 / 3 * CoreArithmeticNs782 * (R * Real.log (2 * t * R)) := by
        have e2 : (t' : ℝ) * (3 * (t * B) + CoreArithmeticNs782 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            CoreArithmeticNs782 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) = 3 * ((t' : ℝ) * t) * B +
            3 * ((t' : ℝ) * t) * (CoreArithmeticNs782 * (t * (ν + 3 * e + 2) ^ 2)) + 8 * ((t' : ℝ) * t) * (CoreArithmeticNs782 * (R * Real.log (2 * t * R))) := by
          ring
        rw [e2, htt']; ring
      have matrix_linear_eq_lem_662 : 2 * h * R / c₀ = 2 * t * R := by rw [matrix_linear_mem_lem_1702]; ring
      rw [matrix_linear_eq_lem_662, ← matrix_linear_mem_lem_1702]
      have h_log_hyp_282 : 0 ≤ Real.log (2 * (t : ℝ) * R) := Real.log_nonneg (by linarith)
      have hc1 := mul_le_mul_of_nonneg_right h_le_hyp_1892 (mul_nonneg t.2 h_step_hyp_61424)
      have norm_le_lem_26 := mul_le_mul_of_nonneg_right h_le_hyp_1446 (mul_nonneg (by linarith : (0 : ℝ) ≤ R) h_log_hyp_282)
      beta_reduce at core_arithmetic_exists_lem_630
      have hfin : B + CoreArithmeticNs782 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) + 8 / 3 * CoreArithmeticNs782 * (R * Real.log (2 * t * R)) ≤
          B + MatrixLinearNs730 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * t * R)) := by
        have h_ne_zero_hyp_1604 : CoreArithmeticNs782 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) ≤ MatrixLinearNs730 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) := hc1
        have h_le_hyp_11460 : 8 / 3 * CoreArithmeticNs782 * (R * Real.log (2 * (t : ℝ) * R)) ≤ MatrixLinearNs730 * (R * Real.log (2 * (t : ℝ) * R)) := norm_le_lem_26
        linarith only [h_ne_zero_hyp_1604, h_le_hyp_11460]
      exact (core_arithmetic_exists_lem_630.trans_eq heq).trans hfin
  · intro E hE
    choose g hg0 hgs hgm using fun v : Fin 3 => h_step_hyp_36306 v E hE
    have hS0 : (0 : ℝ) < S := by linarith
    have h_le_hyp_4036 : 100 * S ≤ h := by
      have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h_le_hyp_1344 hS0.le
      linarith
    have h_step_hyp_12864 : 7 * (t' : ℝ) ≤ 1 / S := by
      rw [h_iff_hyp_12]
      have h_mem_hyp_1054 := mul_le_mul_of_nonneg_right h_le_hyp_11344 hS0.le
      calc 7 * (c₀ / (3 * h)) = 7 * c₀ / (3 * h) := by ring
        _ ≤ 1 / S := by
          rw [div_le_div_iff₀ (by positivity) hS0]; linarith
    have h_le_hyp_13572 : (G ^ 3)⁻¹ ≤ S⁻¹ ^ 11 := by
      rw [inv_pow]
      apply inv_anti₀ (by positivity)
      calc S ^ 11 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
        _ ≤ G := h_step_hyp_57512
        _ ≤ G ^ 3 := le_self_pow₀ val_fld_2938 (by norm_num)
    have h_le_hyp_10110 : (G ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨fun P => (1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ), fun P =>
      add_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hg0 0 P) (hg0 1 P)) (hg0 2 P)))
        (by positivity), ?_, ?_⟩
    · have hsplit : ∑ P ∈ ω.S, ω.w P * ((1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ)) =
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 0 P) + (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 1 P) +
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 2 P) + 7 * (t' : ℝ) * ∑ P ∈ ω.S, ω.w P := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P _ => by ring
      refine (le_of_eq hsplit).trans ?_
      rw [ω.artin_galois_eq_of_sum_lem_26]
      linarith [hgs 0, hgs 1, hgs 2]
    · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω h_step_hyp_56812 (hgm 0))
        (hgm 1)) (hgm 2)) (by linarith) ?_
      rintro P hP ⟨⟨⟨hQ, h_ne_zero_hyp_604⟩, h_step_hyp_9322⟩, h_le_hyp_5894⟩
      beta_reduce
      have hP' : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
      have h_le_hyp_10592 := h_le_hyp_1434 P hP
      have h_step_hyp_62116 := le_max_right C₁ (4 * CoreArithmeticNs782 + 1)
      have h_eq_hyp_1194 := le_max_left C₁ (4 * CoreArithmeticNs782 + 1)
      have h_le_hyp_9342 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      have h_step_hyp_8564 : 7 ≤ (P : ℕ) := by exact_mod_cast h_le_hyp_9342
      have h_le_hyp_2148 : C₁ ≤ ((P : ℕ) : ℝ) := by linarith
      have hU : MatrixLinearNs1134 (fun o i => E P i o) := by convert (hE P hP).1
      have hrp := h_poly_hyp_56 P hP
      have hb : ∀ β : Fin N × Fin k × Fin M, ConvexMeasureNs1910 n (artinGaloisDef_1354 f h η β) := fun β => ConvexMeasureNs2076.artin_galois_prop_lem_1652 h_le_hyp_860 β
      have hc : ∀ β : Fin N × Fin k × Fin M, ConvexMeasureNs1910 n (sumDef_150 (n := k) f h η β.1) :=
        fun β => ConvexMeasureNs2076.artin_galois_prop_lem_1358 h_le_hyp_860 β.1
      have hbs : ∀ (β : Fin N × Fin k × Fin M) j μ, artinGaloisDef_1354 f h η β j μ ≠ 0 →
          μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * (a : ℝ) :=
        fun β j μ coeff_ne_zero_of_val_lem => ConvexMeasureNs2076.log_le_lem_1288 w.matrix_linear_mem_lem_64 h_le_hyp_860 hP β j μ coeff_ne_zero_of_val_lem
      have h_step_hyp_41130 : ∀ (β : Fin N × Fin k × Fin M) j μ, artinGaloisDef_1354 f h η β j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * (a : ℝ) :=
        fun β j μ coeff_ne_zero_of_val_lem => by
          obtain ⟨-, h1, h2⟩ := hbs β j μ coeff_ne_zero_of_val_lem
          rw [matrix_linear_eq_zero_lem_1486] at h1 h2 ⊢
          exact ⟨by linarith, by linarith⟩
      let T : Fin 3 → (w.A.res P).M.F := fun v => primeZmodDef_52 w P n (fun β i => c₀ • CoreArithmeticNs1442 (n := k) f h η r β i)
        (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)
      have hst : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)), ConvexMeasureNs1910 n (c₀ • CoreArithmeticNs1442 (n := k) f h η r β i) :=
        fun β i => ConvexMeasureNs2076.convex_measure_eq_lem_4526 (ConvexMeasureNs2076.convex_measure_prop_lem_170 (hb β) (hc β) i) c₀
      have h_step_hyp_20624 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          ConvexMeasureNs1910 n ((a • coreArithmeticDef_1914 r (artinGaloisDef_1354 f h η β) (sumDef_150 (n := k) f h η β.1)) i) :=
        fun β i => ConvexMeasureNs2076.convex_measure_eq_lem_4526 (ConvexMeasureNs2076.convex_measure_prop_lem_170 (hb β) (hc β) i) a
      have hT' : ∀ v : Fin 3, primeZmodDef_52 w P n (fun β i => (a • coreArithmeticDef_1914 r (artinGaloisDef_1354 f h η β) (sumDef_150 (n := k) f h η β.1)) i)
          (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) = t • T v := by
        intro v
        rw [show t • T v = primeZmodDef_52 w P n (fun β i => t • (c₀ • CoreArithmeticNs1442 (n := k) f h η r β i))
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) from
          (ConvexMeasureNs2076.artin_galois_eq_of_prime_zmod_lem_30 w P h_step_hyp_8564 n (fun β i => c₀ • CoreArithmeticNs1442 (n := k) f h η r β i) hst t _ (E P) (by convert hU)).symm]
        congr 1
        funext β i
        rw [← h_step_hyp_43700, mul_smul]
        rfl
      let nd : Fin 3 → OnePoint (PrimeZmodPrimeStruct P) := fun v => ((((v.val + 1 : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))
      have hnd : Function.Injective nd := ArtinGaloisNs2154.inj_eq_lem_146 (P : ℕ) (by omega)
      have h_step_hyp_24692 : ∀ v, w.ι P hP' (submoduleZmodDef_2 v 0 0) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).1 + w.ι P hP' (submoduleZmodDef_2 v 0 1) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).2 = 0 := by
        intro v
        simp [submoduleZmodDef_2, ArtinGaloisNs2154.matrixDef_26, nd, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, map_intCast]
      let s : OnePoint (PrimeZmodPrimeStruct P) := ((((w.matrix_linear_exists_lem_470 P n (τ • ϖ)).val : ℕ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))
      have hs : s ∉ Set.range nd := by
        rintro ⟨v, core_arithmetic_eq_lem_15176⟩
        have h1 : (((v.val + 1 : ℕ) : ℤ) : PrimeZmodPrimeStruct P) = (((w.matrix_linear_exists_lem_470 P n (τ • ϖ)).val : ℕ) : PrimeZmodPrimeStruct P) :=
          OnePoint.coe_injective core_arithmetic_eq_lem_15176
        rw [← ConvexMeasureNs2076.artin_galois_eq_of_prime_lem_6 w hP' hn1] at h1
        have h_step_hyp_914 := v.isLt
        exact hC₁ w P hP' h_le_hyp_2148 τ ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega) h1.symm
      have matrix_linear_exists_lem_288 : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * w.ι P hP' (τ • ϖ) := by
        have e1 : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s = ((((w.matrix_linear_exists_lem_470 P n (τ • ϖ)).val : ℕ) : PrimeZmodPrimeStruct P), 1) := by simp [s, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
        rw [e1, ConvexMeasureNs2076.artin_galois_eq_of_prime_lem_6 w hP' hn1, one_mul]
      let z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun p =>
        if p = nd 0 then t • T 0 else if p = nd 1 then t • T 1 else t • T 2
      have witt_subspace_prop_lem_538 : ∀ v, z (nd v) = t • T v := by
        intro v
        simp only [z]
        split_ifs with h0 h1
        · rw [hnd h0]
        · rw [hnd h1]
        · revert h0 h1
          fin_cases v
          exacts [fun h0 _ => (h0 rfl).elim, fun _ h1 => (h1 rfl).elim, fun _ _ => rfl]
      have h_step_hyp_2576 := ConvexMeasureNs2076.artin_galois_prop_of_prime_zmod_lem_18 w P h_step_hyp_8564 hn1 hrp (E P) (by convert hU) h_card_lt_hyp_24 (fun β => artinGaloisDef_1354 f h η β)
        (fun β => sumDef_150 (n := k) f h η β.1) hb hc (fun β j μ => ConvexMeasureNs2076.artin_galois_eq_zero_lem_304 f h η β j μ) hbs
        (fun β j μ => ConvexMeasureNs2076.artin_galois_prop_lem_2168 h_le_hyp_860 β j μ) z (fun v => (witt_subspace_prop_lem_538 v).trans (hT' v).symm)
        (w.matrix_linear_exists_lem_470 P n (τ • ϖ))
      have hH : convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s = primeZmodDef_52 w P n
          (fun β i => ((3 * a) • zmodDef_240 r (a : ℝ) (artinGaloisDef_1354 f h η β) (sumDef_150 (n := k) f h η β.1)) i)
          (fun _ => w.matrix_linear_exists_lem_470 P n (τ • ϖ)) (E P) := h_step_hyp_2576
      have h_step_hyp_13738 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          ConvexMeasureNs1910 n (((3 * a) • zmodDef_240 r (a : ℝ) (artinGaloisDef_1354 f h η β) (sumDef_150 (n := k) f h η β.1)) i) :=
        fun β i => ConvexMeasureNs2076.convex_measure_eq_lem_4526 (ConvexMeasureNs2076.convex_measure_prop_lem_1524 h_le_hyp_2020 (hb β) (hc β) (h_step_hyp_41130 β) i) (3 * a)
      have h_mem_hyp_44 : primeZmodDef_52 w P n (fun β i => c₀ • artinGaloisDef_1022 (n := k) f h η r h β i) (fun _ => w.matrix_linear_exists_lem_470 P n (τ • ϖ)) (E P) =
          t' • primeZmodDef_52 w P n (fun β i => ((3 * a) • zmodDef_240 r (a : ℝ) (artinGaloisDef_1354 f h η β) (sumDef_150 (n := k) f h η β.1)) i)
            (fun _ => w.matrix_linear_exists_lem_470 P n (τ • ϖ)) (E P) := by
        rw [← ConvexMeasureNs2076.artin_galois_eq_of_prime_zmod_lem_30 w P h_step_hyp_8564 n
          (fun β i => ((3 * a) • zmodDef_240 r (a : ℝ) (artinGaloisDef_1354 f h η β) (sumDef_150 (n := k) f h η β.1)) i) h_step_hyp_13738 t' _ (E P) (by convert hU)]
        congr 1
        funext β i
        rw [← h_step_hyp_16144, mul_smul]
        rfl
      have hm : ∀ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem = 0 := fun v => by
        rw [witt_subspace_prop_lem_538 v, ← hT' v]
        exact ConvexMeasureNs2076.artin_galois_eq_zero_of_prime_zmod_lem_8 w P h_step_hyp_8564 n _ h_step_hyp_20624 _ (E P) (by convert hU)
      have h_step_hyp_42908 : ∀ v, dist (w.zmodZmodDef P (t • y v)) (z (nd v)) = (t : ℝ) * dist (w.zmodZmodDef P (y v)) (T v) := fun v => by
        rw [witt_subspace_prop_lem_538 v, w.matrix_linear_eq_lem_886, ConvexMeasureNs2076.abs_le_lem_2030]
      have hQx := hQ hP' nd hnd h_step_hyp_24692 s hs matrix_linear_exists_lem_288 z
      beta_reduce at hQx
      simp only [Fin.sum_univ_three, hm, add_zero, abs_zero, h_step_hyp_42908] at hQx
      have hD : dist (w.zmodZmodDef P x) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
          (t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹ := by
        have e0 := mul_le_mul_of_nonneg_left h_ne_zero_hyp_604 (NNReal.coe_nonneg t)
        have e1 := mul_le_mul_of_nonneg_left h_step_hyp_9322 (NNReal.coe_nonneg t)
        have e2 := mul_le_mul_of_nonneg_left h_le_hyp_5894 (NNReal.coe_nonneg t)
        push_cast at hQx
        linarith
      rw [h_mem_hyp_44, w.matrix_linear_eq_lem_886, ConvexMeasureNs2076.abs_le_lem_2030, ← hH]
      have h1 := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg t')
      have e : (t' : ℝ) * ((t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹) =
          ((t' : ℝ) * t) * (g 0 P + g 1 P + g 2 P) + 3 * ((t' : ℝ) * t) * δ + 6 * t' + t' * (G ^ 3)⁻¹ := by ring
      rw [e, htt'] at h1
      have h2 : (t' : ℝ) * (G ^ 3)⁻¹ ≤ t' := mul_le_of_le_one_right (NNReal.coe_nonneg t') h_le_hyp_10110
      have h3 : (0 : ℝ) ≤ S⁻¹ ^ 11 := by positivity
      linarith

end ArtinDedekindLSeries.ArtinGaloisNs38
