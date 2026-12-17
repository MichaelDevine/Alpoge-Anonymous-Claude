import Proofs.NumberField.NumberFieldMvpolyFinrankDefs7
import Proofs.NumberField.NumberFieldPlaceFinrankLe82
import Proofs.NumberField.NumberFieldFinrankAlgHomLe2

section

noncomputable section

namespace aux_sym_4781.AuxNs3872

open _root_.NumberField Module
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

private theorem le_of_log_lem_7 {n : ℤ} (hn : n ≠ 0) {B : ℝ} (h : Real.log |(n : ℝ)| ≤ B) :
    aux_sym_5167.aux_sym_17 n ≤ B :=
  (log_eq_lem_35 n hn).trans_le h

private theorem aux_le_lem_10337 (a b c e f : ℤ) :
    aux_sym_5167.aux_sym_17 (a * b * c * e * f) ≤ aux_sym_5167.aux_sym_17 a + aux_sym_5167.aux_sym_17 b + aux_sym_5167.aux_sym_17 c + aux_sym_5167.aux_sym_17 e + aux_sym_5167.aux_sym_17 f := by
  linarith [aux_le_lem_10091 (a * b * c * e) f, aux_le_lem_10091 (a * b * c) e, aux_le_lem_10091 (a * b)
      c,
    aux_le_lem_10091 a b]

private theorem prod_ne_zero_of_number_field_lem {F : Type} [Field F] [NumberField F] {r : ℕ}
    {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) : ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  simp only [ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff',
    not_exists, not_and_or, not_not] at h ⊢
  exact fun j => (h j).imp id fun hj => by omega

theorem finrank_norm_ne_zero_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (δ : ℝ)
    (X : F) (R : AuxNs5025 F r) (hR : R.AuxNs377 X)
    (aux_sym_3898 : δ * aux_sym_4157.ht X - (7 * finrank ℚ F + 5) ≤ aux_sym_4157.ht X - aux_sym_4157.finrankIdealLogDef_6 X)
    (h_step_34892 : (auxDef_4765 (finrank ℚ F) r : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ aux_sym_4157.ht X) :
    auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.c ≠ 0 ∧ auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.m ≠ 0 ∧
      finrank ℚ F * (aux_sym_4157.ht X - auxDef_4765 (finrank ℚ F) r * aux_sym_5167.aux_sym_349.aux_sym_7133 F) ≤
        aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.c)) ∧
      finrank ℚ F * (aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275) + aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R
          aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389) + aux_sym_4157.ht X * (δ - 6 / r) -
          auxDef_4765 (finrank ℚ F) r * aux_sym_5167.aux_sym_349.aux_sym_7133 F) ≤ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (auxDef_2471 R
              aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18)) ∧
      aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18)) ≤ 10 * finrank ℚ F * aux_sym_4157.ht
          X := by
  obtain ⟨hna, hnb, hnc, hsa, aux_sym_8090, h_step_7816⟩ := R.hn
  have hL : 1 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F := le_of_number_field_lem_89 F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_50125 : 2 * (r : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hr'
  have h_step_21220 : 0 ≤ (r : ℝ)⁻¹ := by positivity
  have h_step_45546 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_56180 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hE : (auxDef_12330 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp [auxDef_12330]
  have hC : (auxDef_4765 (finrank ℚ F) r : ℝ) =
      100 * ((auxDef_12330 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp [auxDef_4765]
  have h_step_49484 : (r : ℝ) * (finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F) ≤ (r : ℝ) ^ 4 * (finrank ℚ F *
      aux_sym_5167.aux_sym_349.aux_sym_7133 F) :=
    mul_le_mul_of_nonneg_right h_step_45546 (by positivity)
  have h_step_36327 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F := le_mul_of_one_le_right
      (by positivity) hL
  have h_step_40507 : (finrank ℚ F : ℝ) ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F := le_mul_of_one_le_right
      (by positivity) hL
  have h_step_44691 : 0 ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F) := by positivity
  have h_step_54832 : (r : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ (r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
      mul_le_mul_of_nonneg_right h_step_45546 (by positivity)
  have h_step_47656 : 100 * ((finrank ℚ F : ℝ) + 1) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ auxDef_12330 (finrank ℚ F) *
      aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
    mul_le_mul_of_nonneg_right (by rw [hE]; linarith) (by linarith)
  have aux_sym_7773 : (auxDef_4765 (finrank ℚ F) r : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F = 100 * (auxDef_12330 (finrank ℚ
      F) * aux_sym_5167.aux_sym_349.aux_sym_7133 F) +
      100 * (finrank ℚ F * ((r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F)) + 100 * ((r : ℝ) ^ 4 *
          aux_sym_5167.aux_sym_349.aux_sym_7133 F) := by
    rw [hC]; ring
  have hM₁ : R.auxDef_5125 ≠ 0 := by
    simp only [AuxNs5025.auxDef_5125]; positivity
  have hμ : (R.aux_sym_226 : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero h_step_7816 hM₁)
  have h_step_40861 : (R.aux_sym_226 : 𝓞 F) * R.auxDef_5125 ≠ 0 := mul_ne_zero hμ (Int.cast_ne_zero.mpr hM₁)
  have zc : auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.c = (R.aux_sym_226 : 𝓞 F) * R.auxDef_5125 * R.c := rfl
  have aux_sym_3384 : auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 =
      ((R.aux_sym_226 * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833 : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have aux_sym_10896 : (R.aux_sym_2268 : 𝓞 F) * R.a = R.aux_decl_734 * R.a₂ := R.aux_sym_10896
    change (R.aux_sym_226 : 𝓞 F) * R.aux_decl_734 * R.auxDef_11349 = _
    simp only [AuxNs5025.auxDef_11349]; push_cast
    linear_combination (-((R.aux_sym_226 : 𝓞 F) * R.ζ ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.nb * R.aux_sym_6833)) * aux_sym_10896
  have aux_sym_10669 : auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 =
      ((R.aux_sym_226 * R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833 : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have aux_sym_8738 : (R.nb : 𝓞 F) * (R.c - R.a) = R.aux_decl_531 * R.b₂ := R.aux_sym_8738
    change (R.aux_sym_226 : 𝓞 F) * R.aux_decl_531 * R.auxDef_12474 = _
    simp only [AuxNs5025.auxDef_12474]; push_cast
    linear_combination (-((R.aux_sym_226 : 𝓞 F) * R.ξ ^ r * (R.aux_sym_6198 : 𝓞 F) ^ r * R.aux_sym_2268 * R.aux_sym_6833)) * aux_sym_8738
  have h_step_47513 : aux_sym_5167.aux_sym_17 R.M₀ ≤ ((finrank ℚ F : ℝ) + auxDef_12330 (finrank ℚ F)) * aux_sym_5167.aux_sym_349.aux_sym_7133
      F :=
    le_of_log_lem_7 h_step_7816 (by linarith [hR.aux_sym_9591, hR.gcd])
  have h_step_11023 := le_of_log_lem_7 hsa hR.aux_sym_5893.1
  have lsb := le_of_log_lem_7 aux_sym_8090 hR.aux_sym_6092.1
  have h_step_1863 := le_of_log_lem_7 hna hR.aux_sym_6198.1
  have h_step_19073 := le_of_log_lem_7 hnb hR.aux_sym_6682.1
  have h_step_6320 := le_of_log_lem_7 hnc hR.sc.1
  have aux_sym_6940 := mul_le_mul_of_nonneg_left h_step_11023 (Nat.cast_nonneg r)
  have h_step_18020 := mul_le_mul_of_nonneg_left lsb (Nat.cast_nonneg r)
  have h_step_14338 : aux_sym_5167.aux_sym_17 R.aux_sym_226 ≤
      aux_sym_5167.aux_sym_17 R.M₀ + aux_sym_5167.aux_sym_17 (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833) :=
    aux_le_lem_10091 _ _
  have h_step_29555 := aux_le_lem_10337 (R.aux_sym_6198 ^ r) (R.aux_sym_6682 ^ r) R.aux_sym_2268 R.nb R.aux_sym_6833
  have h_step_34206 := aux_le_lem_3017 R.aux_sym_6198 r
  have h_step_15534 := aux_le_lem_3017 R.aux_sym_6682 r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + auxDef_12330 (finrank ℚ F)) * aux_sym_5167.aux_sym_349.aux_sym_7133
      F +
      3 * r * finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F + 6 * (r : ℝ) ^ 4 * finrank ℚ F *
          aux_sym_5167.aux_sym_349.aux_sym_7133 F := ⟨_, rfl⟩
  have aux_sym_5717 : aux_sym_5167.aux_sym_17 (R.aux_sym_226 * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833) ≤ K := by
    have := aux_le_lem_10337 R.aux_sym_226 (R.aux_sym_6682 ^ r) R.aux_sym_2268 R.nb R.aux_sym_6833
    linarith
  have aux_sym_7932 : aux_sym_5167.aux_sym_17 (R.aux_sym_226 * R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833) ≤ K := by
    have := aux_le_lem_10337 R.aux_sym_226 (R.aux_sym_6198 ^ r) R.aux_sym_2268 R.nb R.aux_sym_6833
    linarith
  have ha₀ : aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275) ≤ K + aux_sym_5167.aux_sym_349.aux_sym_2211 (R.a * R.ζ ^ r) := by
    rw [aux_sym_3384]; linarith [aux_le_lem_1580 ((R.aux_sym_226 * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833 : ℤ) : 𝓞 F)
      (R.a * R.ζ ^ r), aux_sym_3995 (F := F) (R.aux_sym_226 * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833)]
  have hb₀ : aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389) ≤ K + aux_sym_5167.aux_sym_349.aux_sym_2211 ((R.c - R.a) * R.ξ ^ r) :=
      by
    rw [aux_sym_10669]; linarith [aux_le_lem_1580 ((R.aux_sym_226 * R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833 : ℤ) : 𝓞 F)
      ((R.c - R.a) * R.ξ ^ r), aux_sym_3995 (F := F) (R.aux_sym_226 * R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833)]
  have aux_sym_6653 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have aux_sym_4 : (finrank ℚ F : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_2211 (R.a * R.ζ ^ r) ≤ aux_sym_4393 R.a + finrank ℚ F * (r *
      aux_sym_5167.aux_sym_349.aux_sym_7133 F) := by
    have := mul_le_mul_of_nonneg_left hR.aux_sym_5893.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ aux_sym_6653] at this
  have aux_sym_6050 : (finrank ℚ F : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_2211 ((R.c - R.a) * R.ξ ^ r) ≤
      aux_sym_4393 (R.c - R.a) + finrank ℚ F * (r * aux_sym_5167.aux_sym_349.aux_sym_7133 F) := by
    have := mul_le_mul_of_nonneg_left hR.aux_sym_6092.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ aux_sym_6653] at this
  have aux_sym_692 : aux_sym_4393 R.a ≤ finrank ℚ F * (aux_sym_4157.ht X + aux_sym_5167.aux_sym_349.aux_sym_7133 F + (3 * finrank ℚ F +
      1)) :=
    (finrank_le_lem_39 _ hR.ha).2.trans (by gcongr; exact hR.aux_sym_10261)
  have ub : aux_sym_4393 (R.c - R.a) ≤
      finrank ℚ F * (aux_sym_4157.ht X + aux_sym_5167.aux_sym_349.aux_sym_7133 F + (3 * finrank ℚ F + 1) + 1) :=
    (finrank_le_lem_39 _ hR.hb).2.trans (by gcongr; exact hR.aux_sym_1749)
  have aux_sym_10152 : aux_sym_4393 R.c ≤ finrank ℚ F * (aux_sym_4157.ht X + aux_sym_5167.aux_sym_349.aux_sym_7133 F) :=
    (finrank_le_lem_39 _ R.hc).2.trans (by gcongr; exact hR.aux_sym_10091)
  have hU : R.aux_decl_734 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.a₂) ?_
    rw [AuxNs5025.aux_decl_734, ← R.aux_sym_10896]; exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha
  have hV : R.aux_decl_531 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.b₂) ?_
    rw [AuxNs5025.aux_decl_531, ← R.aux_sym_8738]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb
  have hW : R.prodDef_2 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.c₂) ?_
    rw [AuxNs5025.prodDef_2, ← R.aux_sym_4538]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc
  have hga := prod_ne_zero_of_number_field_lem hU
  have hgb := prod_ne_zero_of_number_field_lem hV
  have aux_sym_8786 := prod_ne_zero_of_number_field_lem hW
  have hφ : aux_sym_4393 R.prodDef_60 = aux_sym_4393 (∏ j, R.aux_sym_692 j ^ (ex r j - 1)) +
      aux_sym_4393 (∏ j, R.ub j ^ (ex r j - 1)) + aux_sym_4393 (∏ j, R.aux_sym_10152 j ^ (ex r j - 1)) := by
    rw [AuxNs5025.prodDef_60, aux_eq_lem_8673 _ _ (mul_ne_zero hga hgb) aux_sym_8786,
      aux_eq_lem_8673 _ _ hga hgb]
  have hψ : auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18 = R.prodDef_60 := rfl
  refine ⟨by rw [zc]; exact mul_ne_zero h_step_40861 R.hc, pow_ne_zero _ hμ, ?_, ?_, ?_⟩
  ·
    have h1 := log_le_lem_803 (Algebra.norm ℤ (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.c))
    change aux_sym_4393 _ ≤ _ at h1
    rw [zc, aux_eq_lem_8673 _ _ h_step_40861 R.hc] at h1
    rw [zc]
    have h2 : 3 * (finrank ℚ F : ℝ) + 1 ≤ auxDef_4765 (finrank ℚ F) r * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
        by linarith
    linarith [(finrank_le_lem_39 _ h_step_40861).1, hR.aux_sym_6833, mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 := log_le_lem_803 (Algebra.norm ℤ (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18))
    change aux_sym_4393 _ ≤ _ at h1
    rw [hψ] at h1 ⊢
    have aux_sym_10768 := hR.aux_sym_6198.2.2
    have aux_sym_1795 := hR.aux_sym_6682.2.2
    have aux_sym_8766 := hR.sc.2.2
    rw [div_eq_mul_inv] at aux_sym_10768 aux_sym_1795 aux_sym_8766 ⊢
    generalize (r : ℝ)⁻¹ = t at aux_sym_10768 aux_sym_1795 aux_sym_8766 h_step_50125 h_step_21220 ⊢
    have h_step_3470 := hR.aux_sym_6549
    have h_step_10260 := hR.aux_sym_6833
    have h_step_21505 := mul_le_mul_of_nonneg_left aux_sym_3898 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have aux_sym_9090 := mul_le_mul_of_nonneg_left ha₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have aux_sym_4528 := mul_le_mul_of_nonneg_left hb₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have ta := mul_le_mul_of_nonneg_left aux_sym_692 h_step_21220
    have tb := mul_le_mul_of_nonneg_left ub h_step_21220
    have aux_sym_6077 := mul_le_mul_of_nonneg_left aux_sym_10152 h_step_21220
    obtain ⟨aux_sym_1204, h_step_38681⟩ : ∃ aux_sym_1204 : ℝ, aux_sym_1204 = 2 * K + 2 * r * aux_sym_5167.aux_sym_349.aux_sym_7133 F + 10 * finrank ℚ F +
        6 +
        t * (6 * aux_sym_5167.aux_sym_349.aux_sym_7133 F + 12 * finrank ℚ F + 6) + 3 * aux_sym_5167.aux_sym_349.aux_sym_7133 F := ⟨_, rfl⟩
    have main : (finrank ℚ F : ℝ) * (aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275) + aux_sym_5167.aux_sym_349.aux_sym_2211
        (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389)) +
        finrank ℚ F * (δ * aux_sym_4157.ht X) - 6 * t * (finrank ℚ F * aux_sym_4157.ht X) -
        finrank ℚ F * aux_sym_1204 ≤ aux_sym_4393 R.prodDef_60 := by
      rw [h_step_38681]; linarith
    have tX : 0 ≤ (1 - 2 * t) * (6 * aux_sym_5167.aux_sym_349.aux_sym_7133 F + 12 * finrank ℚ F + 6) :=
      mul_nonneg (sub_nonneg.2 h_step_50125) (by positivity)
    have h_step_28870 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
      le_mul_of_one_le_right (by positivity) hL
    have h_step_26660 : aux_sym_1204 ≤ auxDef_4765 (finrank ℚ F) r * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
      rw [h_step_38681, hK]; linarith
    linarith [mul_le_mul_of_nonneg_left h_step_26660 (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18)) ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_2211
        R.prodDef_60 :=
      finrank_norm_le_of_number_field_lem_9 _
    have h2 : aux_sym_5167.aux_sym_349.aux_sym_2211 R.prodDef_60 ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 (∏ j, R.aux_sym_692 j ^ (ex r j - 1)) +
        aux_sym_5167.aux_sym_349.aux_sym_2211 (∏ j, R.ub j ^ (ex r j - 1)) + aux_sym_5167.aux_sym_349.aux_sym_2211 (∏ j, R.aux_sym_10152 j ^ (ex r j - 1)) := by
      rw [AuxNs5025.prodDef_60]
      linarith [aux_le_lem_1580 ((∏ j, R.aux_sym_692 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.aux_sym_10152 j ^ (ex r j - 1)), aux_le_lem_1580 (∏ j, R.aux_sym_692 j ^ (ex r j - 1))
        (∏ j, R.ub j ^ (ex r j - 1))]
    have aux_sym_1756 := hR.aux_sym_6198.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have aux_sym_9892 := hR.aux_sym_6682.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have aux_sym_2037 := hR.sc.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have Q : aux_sym_5167.aux_sym_349.aux_sym_2211 R.prodDef_60 ≤ 10 * aux_sym_4157.ht X := by
      linarith [hR.aux_sym_10261, hR.aux_sym_1749, hR.aux_sym_10091]
    calc _ ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_2211 R.prodDef_60 := h1
      _ ≤ finrank ℚ F * (10 * aux_sym_4157.ht X) := by gcongr
      _ = _ := by ring

end aux_sym_4781.AuxNs3872
