module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.CoreArithmetic.CoreArithmeticNs2566LogAbsLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1432LogAbsLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

set_option maxHeartbeats 800000 in
theorem log_le_lem_286 : ∀ (C₃ c₂ : ℝ) (cG cS : ℕ), IsLogLePred (max C₃ 0) c₂ cG →
    ∀ (CP ϑ A' artinGaloisDef_152 h₀ : ℝ) (IsZmodLePred10 : ℕ), 0 < ϑ → 12 ≤ artinGaloisDef_152 → 2 * A' + 60 ≤ h₀ →
    1000 * (⌈A'⌉₊ + ⌈artinGaloisDef_152⌉₊ + cG + cS + 20) ≤ IsZmodLePred10 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h : ℝ), sc.n = n → x ^ IsZmodLePred10 ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → IsLogLePred54 w sc h η cS →
    ∀ (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (G e₀ side : ℕ),
      m ≤ n → ConvexMeasureNs1968 η f → (∀ ℓ k, f ℓ k ≤ m) → (Fintype.card Λ : ℝ) ≤ x ^ artinGaloisDef_152 →
      4 * c₂ / Real.log 2 * Real.log n ≤ G → (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 →
      (e₀ : ℝ) ≤ CP * n * Real.log n →
      (m + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (n : ℝ) * Real.log x ^ 3 / Real.log 2 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 →
      ConvexMeasureNs1330 cG ((n : ℝ) ^ 4) sc h η (Fintype.card Λ * (m + 1)) →
      IsConvexMeasurePropPred38 w sc h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) n (sc.T ^ (-(3 / 4 : ℝ)))
        ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3) (x ^ (-(A' + 1))) →
      ∃ E ρ o ε U δ : ℝ, 0 ≤ E ∧ E ≤ max CP 0 * n ^ 2 * Real.log n + 1 ∧ E ≤ (n : ℝ) ^ 3 ∧ ρ ≤ x ^ artinGaloisDef_152 ∧
        sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U ∧ ε ≤ (n : ℝ) ^ (-C₃) ∧ o ≤ sc.T ^ (-(7 / 10 : ℝ)) ∧ δ ≤ x ^ (-A') ∧
        IsConvexMeasurePropPred38 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ := by
  intro C₃ c₂ cG cS hG CP ϑ A' artinGaloisDef_152 h₀ IsZmodLePred10 val_fld_2606 matrix_linear_eq_lem_13314 hh₀ h_eq_hyp_6320 B
  obtain ⟨x₁, hx₁⟩ := CoreArithmeticNs1432.log_abs_le_lem_30 CP ϑ artinGaloisDef_152 A' h₀ B cG cS IsZmodLePred10 val_fld_2606 matrix_linear_eq_lem_13314 hh₀ h_eq_hyp_6320
  obtain ⟨x₂, hx₂⟩ := CoreArithmeticNs2566.core_arithmetic_le_of_abs_lem_50 c₂ CP ϑ val_fld_2606
  refine ⟨max x₁ x₂, ?_⟩
  intro x hx η hη h_le_hyp_13594 n hxn hnx w sc h hn hT h_mem_hyp_2608 hTY h_step_hyp_56102 hSup m Λ _ _ _ f G e₀ side hmn hW hfm hcard val_fld_2938 val_fld_4718 he₀
    hz hs1 det_eq_lem_132 h_le_hyp_8786 h_step_hyp_41950
  obtain ⟨hx1, h_step_hyp_15620, hn1, h_step_hyp_45944, h_eq_hyp_32, hb, hc, hB, hcs, val_fld_2864, h5, ho, he, val_fld_4958, polynomial_rings_le_lem_644, h_lt_hyp_20, hUT, hM, hρ, h_supp_eq_hyp_58, hδ⟩ :=
    hx₁ x (le_trans (le_max_left _ _) hx) n hxn hnx sc.T hT
  have absDef_164 := hx₂ x (le_trans (le_max_right _ _) hx) n hxn hnx m G e₀ hmn val_fld_4718 he₀
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_lt_hyp_20 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_norm_hyp_30 : 0 ≤ Real.log sc.T := le_trans (Real.log_nonneg (by norm_num)) h5
  have h_mem_hyp_1610 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_eq_hyp_1020 : 0 ≤ Real.log sc.Y := h_mem_hyp_2608.le
  have h_eq_hyp_7010 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h_step_hyp_31956 : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) h_step_hyp_45944
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := le_trans (pow_nonneg val_fld_2864.le _) h_le_hyp_8786.polynomial_rings_le_lem_1844
  have h_log_le_hyp_914 : (n : ℝ) * Real.log x ^ 2 ≤ side := by
    refine le_trans ?_ hs1
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ core_arithmetic_le_lem_1142
    refine le_trans (pow_le_pow_right₀ h_step_hyp_15620 (by norm_num : 2 ≤ 3)) ?_
    exact le_div_self (by positivity) polynomial_rings_mem_of_mvpoly_poly_lem_170 h_log_lt_hyp_20
  have h_lt_hyp_1252 : ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ side := le_trans absDef_164 h_log_le_hyp_914
  have h_step_hyp_800 : e₀ + (G + 1) * m ≤ side := by exact_mod_cast h_lt_hyp_1252
  have hsn : (side : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 := det_eq_lem_132
      _ = n * (2 * Real.log x ^ 3 / Real.log 2) := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_left hb core_arithmetic_le_lem_1142
      _ = (n : ℝ) ^ 2 := by ring
  have h_le_hyp_7958 : ∀ s, ((if s = 0 then e₀ else side : ℕ) : ℝ) ≤ side := by
    intro s
    split_ifs
    · exact le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) h_lt_hyp_1252
    · exact le_rfl
  obtain ⟨E₁, h_step_hyp_23638⟩ : ∃ E₁ : ℝ, E₁ = max CP 0 * n ^ 2 * Real.log n := ⟨_, rfl⟩
  have h_le_hyp_11132 : 0 ≤ E₁ := by rw [h_step_hyp_23638]; exact mul_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) h_eq_hyp_7010
  have hq : max CP 0 * Real.log n ≤ n - 1 := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_31956 (le_max_right CP 0); linarith
  have h_le_hyp_810 : E₁ ≤ (n : ℝ) ^ 2 * (n - 1) := by
    rw [h_step_hyp_23638]; have := mul_le_mul_of_nonneg_left hq (sq_nonneg (n : ℝ)); linarith
  have h_step_hyp_41780 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have h_le_hyp_8176 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (by linarith) 4
  have hinv : 1 / (n : ℝ) ^ 4 ≤ 1 := by rw [div_le_one h_le_hyp_8176]; exact one_le_pow₀ hn1
  have hD : logCardSumDef_2 h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) ≤
      logCardSumDef_2 h η m f (fun s => e₀ + (G + 1) * s) E₁ := by
    have hE : CP * n ^ 2 * Real.log n ≤ E₁ := by
      rw [h_step_hyp_23638]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) h_eq_hyp_7010
    simp only [logCardSumDef_2]
    have := mul_le_mul_of_nonneg_left hE (mul_nonneg infPlaceFinPlaceDiscrDef (Nat.cast_nonneg (Fintype.card (Λ × Fin (m + 1)))))
    linarith
  obtain ⟨S, hS⟩ := h_step_hyp_41950
  obtain ⟨S₁, hS₁⟩ := AbelianHeightsNs16.mono hD le_rfl le_rfl le_rfl S
  have h_step_hyp_46372 : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_884 h η m f) S₁.y (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
      (x ^ (-(A' + 1))) := by rw [hS₁]; exact hS
  have a1 : m ≤ sc.n := by rw [hn]; exact hmn
  have polynomial_rings_le_lem_1128 : ∀ s ≤ m, (fun s => e₀ + (G + 1) * s) s ≤ (fun s => if s = 0 then e₀ else side) s := by
    intro s hs
    dsimp only
    split_ifs with h0
    · subst h0; simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G + 1) hs) e₀) h_step_hyp_800
  have polynomial_rings_le_lem_1056 : (fun s => if s = 0 then e₀ else side) 0 = (fun s => e₀ + (G + 1) * s) 0 := by simp
  have polynomial_rings_exists_lem_148 : ((n : ℝ) ^ 4) ^ c₂ ≤ (2 : ℝ) ^ G := by
    have hnpos : (0 : ℝ) < n := by linarith
    have h' : 4 * c₂ * Real.log n ≤ G * Real.log 2 := by
      rw [← div_le_iff₀ polynomial_rings_mem_of_mvpoly_poly_lem_170, ← div_mul_eq_mul_div]; exact val_fld_2938
    rw [← Real.rpow_natCast_mul core_arithmetic_le_lem_1142, ← Real.rpow_natCast (2 : ℝ) G, Real.rpow_def_of_pos hnpos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have a7 : ∀ s < m, (fun s => e₀ + (G + 1) * s) s + G + 1 ≤ (fun s => e₀ + (G + 1) * s) (s + 1) := by
    intro s _
    exact le_of_eq (by ring)
  have core_arithmetic_le_lem_6554 : ((m : ℝ) + 1) * Real.log 5 + cG * Real.log sc.T ≤
      ((((fun s => e₀ + (G + 1) * s) 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    dsimp only
    simp only [mul_zero, add_zero]
    push_cast at hz
    linarith [mul_nonneg (Nat.cast_nonneg cS : (0 : ℝ) ≤ cS) h_norm_hyp_30]
  have artin_galois_le_lem_2288 : ∀ s ≤ m, (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
    intro s _
    calc (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hmn' 2) ((h_le_hyp_7958 s).trans hsn) (Nat.cast_nonneg _)
            (sq_nonneg _)
      _ = (n : ℝ) ^ 4 := by ring
  have h_step_hyp_32394 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1 (by norm_num)
  have h_step_hyp_1558 : E₁ ≤ (n : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left (show (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 by linarith) (sq_nonneg (n : ℝ))
    linarith
  have h_eq_hyp_1076 : (n : ℝ) ^ (-(4 * c₂)) ≤ ((n : ℝ) ^ 4) ^ (-c₂) := by
    rw [← Real.rpow_natCast_mul core_arithmetic_le_lem_1142]; push_cast; exact le_of_eq (by congr 1; ring)
  have h_le_hyp_8908 : 0 ≤ sc.T ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have h_log_le_hyp_224 : ∀ s ≤ m, Real.log ((2 : ℝ) ^ (fun s => if s = 0 then e₀ else side) s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    calc (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) * Real.log 2 ≤ side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (h_le_hyp_7958 s) polynomial_rings_mem_of_mvpoly_poly_lem_170.le
      _ ≤ 2 * n * Real.log x ^ 3 / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right det_eq_lem_132 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
      _ = 2 * n * Real.log x ^ 3 := div_mul_cancel₀ _ polynomial_rings_mem_of_mvpoly_poly_lem_170.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := he
  have h_le_hyp_11580 : ∀ s ≤ m, (m : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (fun s => e₀ + (G + 1) * s) s) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ (((fun s => e₀ + (G + 1) * s) s : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
    push_cast at hz
    linarith
  have h_log_le_hyp_322 : 2 * sc.n * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have polyCoeffSumDef_2 : (cG : ℝ) ≤ n := by linarith [(Nat.cast_nonneg cS : (0 : ℝ) ≤ cS)]
    have := mul_le_mul polyCoeffSumDef_2 hTY h_norm_hyp_30 core_arithmetic_le_lem_1142
    linarith
  have h_step_hyp_32994 : Real.log sc.Y ≤ (n : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith : (0 : ℝ) ≤ Real.log x)
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by norm_num)
    linarith
  have h_log_le_hyp_876 : 3 * sc.n * Real.log sc.Y ≤ 3 * (n : ℝ) ^ 4 := by
    rw [hn]
    have := mul_le_mul_of_nonneg_left h_step_hyp_32994 core_arithmetic_le_lem_1142
    have matrix_linear_eq_lem_662 : (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 := by ring
    linarith
  have h_le_hyp_738 : 0 ≤ x ^ (-(A' + 1)) := Real.rpow_nonneg (by linarith) _
  have h_step_hyp_54778 : 0 ≤ (m : ℝ) * Real.log 5 + cS * Real.log sc.T :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) h_mem_hyp_1610) (mul_nonneg (Nat.cast_nonneg _) h_norm_hyp_30)
  have h_le_hyp_34 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have p1 : (m : ℝ) * Real.log 5 ≤ n * Real.log sc.Y := mul_le_mul hmn' (h5.trans hTY) h_mem_hyp_1610 core_arithmetic_le_lem_1142
    have p2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y :=
      mul_le_mul (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) hTY h_norm_hyp_30 core_arithmetic_le_lem_1142
    have core_arithmetic_ne_zero_lem_70 : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg core_arithmetic_le_lem_1142 h_eq_hyp_1020
    linarith
  have h_step_hyp_4588 : ConvexMeasureNs848 w sc h η m 0 (logDef_38 η) (3 * sc.n * Real.log sc.Y)
      (sc.T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log sc.T) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) := by
    refine hSup m a1 _ _ ?_ hUT
    rw [hn]
    have witt_subspace_eq_lem_336 : (cS : ℝ) * Real.log sc.T ≤ cS * Real.log sc.Y := mul_le_mul_of_nonneg_left hTY (Nat.cast_nonneg _)
    have core_arithmetic_exists_lem_182 : ((cS : ℝ) + 2) * Real.log sc.Y ≤ 2 * n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) h_eq_hyp_1020
    linarith
  have h_card_le_hyp_60 : (Fintype.card Λ * (m + 1) : ℝ) * (4 * (n : ℝ) ^ 4) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hM
    have hxa : 0 ≤ x ^ artinGaloisDef_152 := Real.rpow_nonneg (by linarith) _
    refine mul_le_mul_of_nonneg_right (mul_le_mul hcard (by linarith) (by positivity) hxa) (by positivity)
  have key := hG ((n : ℝ) ^ 4) h_eq_hyp_32 w sc h η m Λ f (fun s => e₀ + (G + 1) * s) (fun s => if s = 0 then e₀ else side)
    G E₁ n (sc.T ^ (-(3 / 4 : ℝ))) ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
    (x ^ (-(A' + 1))) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) a1 hW hfm polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 artin_galois_le_lem_2288 h_step_hyp_32394 h_le_hyp_11132 h_step_hyp_1558 h_eq_hyp_1076 h_le_hyp_8908
    ho h_log_le_hyp_224 h_le_hyp_11580 h_log_le_hyp_322 h_log_le_hyp_876 val_fld_4958 h_le_hyp_738 polynomial_rings_le_lem_644 h_step_hyp_54778 h_le_hyp_34 h_step_hyp_4588 h_le_hyp_8786 h_card_le_hyp_60 S₁
  obtain ⟨S', hS'⟩ := key
  refine ⟨E₁ + 1 / (n : ℝ) ^ 4, ((n : ℝ) ^ 4) ^ 3, 2 * sc.T ^ (-(3 / 4 : ℝ)) + sc.T⁻¹, ((n : ℝ) ^ 4) ^ (-(max C₃ 0)),
    sc.T ^ (1 / 1000 : ℝ) / 3 - ((n : ℝ) ^ 4) ^ 3,
    2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (sc.T ^ (-(3 / 4 : ℝ)) + o₁ sc + Real.sqrt η),
    add_nonneg h_le_hyp_11132 (by positivity), ?_, ?_, hρ, ?_, ?_, h_supp_eq_hyp_58, hδ η hη h_le_hyp_13594, S', hS' h_step_hyp_46372⟩
  · rw [h_step_hyp_23638] at h_le_hyp_11132 ⊢; linarith
  · linarith
  · linarith
  · rw [← Real.rpow_natCast_mul core_arithmetic_le_lem_1142]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [le_max_left C₃ 0, le_max_right C₃ 0])

theorem log_le_lem_750 : ∀ (c₂ CP ϑ : ℝ), 0 < ϑ → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m G e₀ : ℕ, m ≤ n →
      (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 → (e₀ : ℝ) ≤ CP * n * Real.log n →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 :=
  fun c₂ CP ϑ val_fld_2606 => CoreArithmeticNs2566.core_arithmetic_le_of_abs_lem_50 c₂ CP ϑ val_fld_2606

end ArtinDedekindLSeries.ConvexMeasureNs1532
