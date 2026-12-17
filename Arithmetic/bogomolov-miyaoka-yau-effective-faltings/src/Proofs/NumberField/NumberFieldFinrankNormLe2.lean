import Proofs.NumberField.NumberFieldPlaceMvpolyDefs2
import Proofs.NumberField.NumberFieldMvpolyMatrix6

noncomputable section
namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

namespace NumberFieldFinrankNs
variable {F : Type} [Field F] [NumberField F]

theorem log_le_lem_803 (n : ℤ) : Real.log |(n : ℝ)| ≤ aux_sym_17 n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [aux_sym_17]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem log_eq_lem_16 (n : ℤ) (h : n ≠ 0) : aux_sym_17 n = Real.log |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  unfold aux_sym_17; rw [max_eq_right h1]

theorem le_of_log_lem_10 (n : ℤ) (h : n ≠ 0) {B : ℝ} (hB : Real.log |(n : ℝ)| ≤ B) : aux_sym_17 n ≤ B := by
  rw [log_eq_lem_16 n h]; exact hB

theorem aux_le_lem_3017 (x : ℤ) (k : ℕ) : aux_sym_17 (x ^ k) ≤ k * aux_sym_17 x := by
  induction k with
  | zero => simp [aux_sym_17]
  | succ k ih =>
    rw [pow_succ]
    have := aux_le_lem_3195 (x ^ k) x
    push_cast
    linarith

theorem aux_le_lem_1275 (a b c e f : ℤ) : aux_sym_17 (a * b * c * e * f) ≤ aux_sym_17 a + aux_sym_17 b + aux_sym_17 c + aux_sym_17 e + aux_sym_17 f := by
  have := aux_le_lem_3195 (a * b * c * e) f
  have := aux_le_lem_3195 (a * b * c) e
  have := aux_le_lem_3195 (a * b) c
  have := aux_le_lem_3195 a b
  linarith

theorem aux_ne_zero_lem_819 {r : ℕ} {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) :
    ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff] at h ⊢
  intro j hj
  have hj' := h j hj
  rcases Nat.eq_zero_or_pos (ex r j) with he | he
  · rw [he]; simp
  · exact pow_ne_zero _ (fun h0 => hj' (by rw [h0]; exact zero_pow he.ne'))

end NumberFieldFinrankNs

open NumberFieldFinrankNs in
theorem aux_lem_12016 : auxDef_14099 := by
  intro hL F _ _ r hr δ X R hB hδ hh
  have Lmul : ∀ x y : 𝓞 F, aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := fun x y => (hL F x y).1
  have h_step_33627 : ∀ x : 𝓞 F, x ≠ 0 → 0 ≤ aux_sym_4393 x ∧ aux_sym_4393 x ≤ finrank ℚ F * aux_sym_2211 x :=
    fun x hx => (hL F x x).2.2.2.2.2.1 hx
  have h_step_41194 : ∀ x y : 𝓞 F, x ≠ 0 → y ≠ 0 → aux_sym_4393 (x * y) = aux_sym_4393 x + aux_sym_4393 y :=
    fun x y => (hL F x y).2.2.2.2.2.2.1
  have Lint : ∀ n : ℤ, aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have aux_sym_9303 : (1 : ℝ) ≤ aux_sym_7133 F := aux_le_lem_4573 F
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_4352 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_23729 : (r : ℝ) ≠ 0 := by positivity
  have aux_sym_6778 : (r : ℝ)⁻¹ * r = 1 := inv_mul_cancel₀ h_step_23729
  have aux_sym_9449 : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have aux_sym_4050 : (r : ℝ)⁻¹ ≤ 1 / 2 := by nlinarith [mul_nonneg aux_sym_9449 (sub_nonneg.mpr aux_sym_4352)]
  have e2 : (2 : ℝ) / r = 2 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have aux_sym_8197 : (6 : ℝ) / r = 6 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hE : (auxDef_12330 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp only [auxDef_12330]; push_cast; ring
  have hcF : (auxDef_4394 (finrank ℚ F) r : ℝ) =
      100 * ((auxDef_12330 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp only [auxDef_4394]; push_cast; ring
  have aux_sym_5308 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have := pow_nonneg hD.le 2
    have := pow_nonneg hD.le 3
    nlinarith
  have h_step_1517 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (auxDef_12330 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have h_step_45546 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ r := by linarith
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have h_step_12408 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have h_step_54773 : (auxDef_12330 (finrank ℚ F) : ℝ) ≤ (auxDef_12330 (finrank ℚ F) : ℝ) * aux_sym_7133 F :=
    le_mul_of_one_le_right (by positivity) aux_sym_9303
  have h_step_29480 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * aux_sym_7133 F) := by positivity
  have h_step_54167 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * aux_sym_7133 F := le_mul_of_one_le_right h_step_12408 aux_sym_9303
  have h_step_16192 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right h_step_45546 hD.le
  have h_step_31796 : (auxDef_4394 (finrank ℚ F) r : ℝ) ≤ (auxDef_4394 (finrank ℚ F) r : ℝ) * aux_sym_7133 F := by
    exact le_mul_of_one_le_right (by positivity) aux_sym_9303
  have h_step_5250 : (0 : ℝ) ≤ aux_sym_4157.ht X := le_trans (by positivity) hh

  have h_step_31870 : (finrank ℚ F : ℝ) ≠ 0 := hD.ne'
  have h_step_14704 : (0 : ℝ) ≤ aux_sym_7133 F := by linarith
  have aux_sym_4735 : (1 : ℝ) ≤ (auxDef_12330 (finrank ℚ F) : ℝ) := by linarith
  obtain ⟨hna, hnb, hnc, hsa, aux_sym_8090, aux_sym_7333⟩ := R.hn
  have hM1 : R.M₁ ≠ 0 := by
    unfold AuxNs5907.M₁
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsa) (pow_ne_zero _ aux_sym_8090))
      hna) hnb) hnc
  have hμ : R.μ ≠ 0 := mul_ne_zero aux_sym_7333 hM1
  have h_step_10784 : (R.μ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have h_step_3507 : (R.M₁ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hM1
  have zc : auxDef_2471 R AuxStruct24.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
  have aux_sym_7081 : auxDef_2471 R AuxStruct24.m = (R.μ : 𝓞 F) ^ 2 := rfl
  have h_step_4904 : auxDef_2471 R AuxStruct24.aux_sym_18 = R.φ := rfl
  have aux_sym_3384 : auxDef_2471 R AuxStruct24.aux_decl_275 = ((R.μ * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833 : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have aux_sym_10896 : (R.aux_sym_2268 : 𝓞 F) * R.a = R.U * R.a₂ := R.aux_sym_10896
    show (R.μ : 𝓞 F) * R.U * R.a₁ = _
    simp only [AuxNs5907.a₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.nb * R.aux_sym_6833)) * aux_sym_10896
  have aux_sym_10669 : auxDef_2471 R AuxStruct24.aux_sym_3389 =
      ((R.μ * R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833 : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have aux_sym_8738 : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.aux_sym_8738
    show (R.μ : 𝓞 F) * R.V * R.b₁ = _
    simp only [AuxNs5907.b₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.aux_sym_6198 : 𝓞 F) ^ r * R.aux_sym_2268 * R.aux_sym_6833)) * aux_sym_8738
  have h_step_21082 : aux_sym_17 R.M₀ ≤ ((finrank ℚ F : ℝ) + auxDef_12330 (finrank ℚ F)) * aux_sym_7133 F :=
    le_of_log_lem_10 _ aux_sym_7333 (by have := hB.aux_sym_9591; have := hB.gcd; linarith)
  have h_step_11023 : aux_sym_17 R.aux_sym_6198 ≤ finrank ℚ F * aux_sym_7133 F := le_of_log_lem_10 _ hsa hB.aux_sym_5893.1
  have lsb : aux_sym_17 R.aux_sym_6682 ≤ finrank ℚ F * aux_sym_7133 F := le_of_log_lem_10 _ aux_sym_8090 hB.aux_sym_6092.1
  have h_step_1863 : aux_sym_17 R.aux_sym_2268 ≤ (r : ℝ) ^ 4 * finrank ℚ F * aux_sym_7133 F := le_of_log_lem_10 _ hna hB.aux_sym_6198.1
  have h_step_19073 : aux_sym_17 R.nb ≤ (r : ℝ) ^ 4 * finrank ℚ F * aux_sym_7133 F := le_of_log_lem_10 _ hnb hB.aux_sym_6682.1
  have h_step_6320 : aux_sym_17 R.aux_sym_6833 ≤ (r : ℝ) ^ 4 * finrank ℚ F * aux_sym_7133 F := le_of_log_lem_10 _ hnc hB.sc.1
  have h_step_24247 : aux_sym_17 R.M₁ ≤ aux_sym_17 (R.aux_sym_6198 ^ r) + aux_sym_17 (R.aux_sym_6682 ^ r) + aux_sym_17 R.aux_sym_2268 + aux_sym_17 R.nb + aux_sym_17 R.aux_sym_6833 :=
    aux_le_lem_1275 _ _ _ _ _
  have h_step_14338 : aux_sym_17 R.μ ≤ aux_sym_17 R.M₀ + aux_sym_17 R.M₁ := aux_le_lem_3195 _ _
  have h_step_34206 := aux_le_lem_3017 R.aux_sym_6198 r
  have h_step_15534 := aux_le_lem_3017 R.aux_sym_6682 r
  have aux_sym_6940 : (r : ℝ) * aux_sym_17 R.aux_sym_6198 ≤ r * (finrank ℚ F * aux_sym_7133 F) := mul_le_mul_of_nonneg_left h_step_11023 (by positivity)
  have h_step_18020 : (r : ℝ) * aux_sym_17 R.aux_sym_6682 ≤ r * (finrank ℚ F * aux_sym_7133 F) := mul_le_mul_of_nonneg_left lsb (by positivity)
  have lia : aux_sym_17 (R.μ * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833) ≤
      aux_sym_17 R.μ + aux_sym_17 (R.aux_sym_6682 ^ r) + aux_sym_17 R.aux_sym_2268 + aux_sym_17 R.nb + aux_sym_17 R.aux_sym_6833 := aux_le_lem_1275 _ _ _ _ _
  have lib : aux_sym_17 (R.μ * R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833) ≤
      aux_sym_17 R.μ + aux_sym_17 (R.aux_sym_6198 ^ r) + aux_sym_17 R.aux_sym_2268 + aux_sym_17 R.nb + aux_sym_17 R.aux_sym_6833 := aux_le_lem_1275 _ _ _ _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + auxDef_12330 (finrank ℚ F)) * aux_sym_7133 F +
      3 * r * finrank ℚ F * aux_sym_7133 F + 6 * (r : ℝ) ^ 4 * finrank ℚ F * aux_sym_7133 F := ⟨_, rfl⟩
  have h_step_19605 : aux_sym_17 (R.μ * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833) ≤ K := by rw [hK]; linarith
  have h_step_30269 : aux_sym_17 (R.μ * R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833) ≤ K := by rw [hK]; linarith
  have ha0 : aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_decl_275) ≤ aux_sym_17 (R.μ * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833) + aux_sym_2211 (R.a * R.ζ ^ r) := by
    have := Lmul ((R.μ * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833 : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [Lint] at this; rw [aux_sym_3384]; exact this
  have aux_sym_989 : aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_sym_3389) ≤
      aux_sym_17 (R.μ * R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833) + aux_sym_2211 ((R.c - R.a) * R.ξ ^ r) := by
    have := Lmul ((R.μ * R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833 : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [Lint] at this; rw [aux_sym_10669]; exact this
  have aux_sym_4 : (finrank ℚ F : ℝ) * aux_sym_2211 (R.a * R.ζ ^ r) ≤ aux_sym_4393 R.a + finrank ℚ F * (r * aux_sym_7133 F) := by
    have := mul_le_mul_of_nonneg_left hB.aux_sym_5893.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (aux_sym_4393 R.a / finrank ℚ F) = aux_sym_4393 R.a := by field_simp
    rw [mul_add, e] at this; exact this
  have aux_sym_6050 : (finrank ℚ F : ℝ) * aux_sym_2211 ((R.c - R.a) * R.ξ ^ r) ≤
      aux_sym_4393 (R.c - R.a) + finrank ℚ F * (r * aux_sym_7133 F) := by
    have := mul_le_mul_of_nonneg_left hB.aux_sym_6092.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (aux_sym_4393 (R.c - R.a) / finrank ℚ F) = aux_sym_4393 (R.c - R.a) := by field_simp
    rw [mul_add, e] at this; exact this
  have h_step_5441 := mul_le_mul_of_nonneg_left ha0 hD.le
  have h_step_11709 := mul_le_mul_of_nonneg_left aux_sym_989 hD.le
  have h_step_22236 := mul_le_mul_of_nonneg_left h_step_19605 hD.le
  have h_step_4327 := mul_le_mul_of_nonneg_left h_step_30269 hD.le
  have aux_sym_696 := h_step_33627 R.a hB.ha
  have aux_sym_2733 := h_step_33627 (R.c - R.a) hB.hb
  have AuxStruct65 := h_step_33627 R.c R.hc
  have aux_sym_692 : aux_sym_4393 R.a ≤ finrank ℚ F * (aux_sym_4157.ht X + aux_sym_7133 F + (3 * finrank ℚ F + 1)) := by
    have := mul_le_mul_of_nonneg_left hB.aux_sym_10261 hD.le; linarith [aux_sym_696.2]
  have ub : aux_sym_4393 (R.c - R.a) ≤ finrank ℚ F * (aux_sym_4157.ht X + aux_sym_7133 F + (3 * finrank ℚ F + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hB.aux_sym_1749 hD.le; linarith [aux_sym_2733.2]
  have aux_sym_10152 : aux_sym_4393 R.c ≤ finrank ℚ F * (aux_sym_4157.ht X + aux_sym_7133 F) := by
    have := mul_le_mul_of_nonneg_left hB.aux_sym_10091 hD.le; linarith [AuxStruct65.2]
  have ta := mul_le_mul_of_nonneg_left aux_sym_692 aux_sym_9449
  have tb := mul_le_mul_of_nonneg_left ub aux_sym_9449
  have aux_sym_6077 := mul_le_mul_of_nonneg_left aux_sym_10152 aux_sym_9449
  have hU : (∏ j, R.aux_sym_692 j ^ ex r j) ≠ 0 := by
    intro h0
    have aux_sym_10896 : (R.aux_sym_2268 : 𝓞 F) * R.a = (∏ j, R.aux_sym_692 j ^ ex r j) * R.a₂ := R.aux_sym_10896
    rw [h0, zero_mul] at aux_sym_10896
    exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hB.ha aux_sym_10896
  have hV : (∏ j, R.ub j ^ ex r j) ≠ 0 := by
    intro h0
    have aux_sym_8738 : (R.nb : 𝓞 F) * (R.c - R.a) = (∏ j, R.ub j ^ ex r j) * R.b₂ := R.aux_sym_8738
    rw [h0, zero_mul] at aux_sym_8738
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hB.hb aux_sym_8738
  have hW : (∏ j, R.aux_sym_10152 j ^ ex r j) ≠ 0 := by
    intro h0
    have aux_sym_4538 : (R.aux_sym_6833 : 𝓞 F) * R.c = (∏ j, R.aux_sym_10152 j ^ ex r j) * R.c₂ := R.aux_sym_4538
    rw [h0, zero_mul] at aux_sym_4538
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc aux_sym_4538
  have hga := aux_ne_zero_lem_819 hU
  have hgb := aux_ne_zero_lem_819 hV
  have aux_sym_8786 := aux_ne_zero_lem_819 hW
  have h_step_20766 : aux_sym_4393 R.φ = aux_sym_4393 (∏ j, R.aux_sym_692 j ^ (ex r j - 1)) + aux_sym_4393 (∏ j, R.ub j ^ (ex r j - 1)) +
      aux_sym_4393 (∏ j, R.aux_sym_10152 j ^ (ex r j - 1)) := by
    show aux_sym_4393 ((∏ j, R.aux_sym_692 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
      (∏ j, R.aux_sym_10152 j ^ (ex r j - 1))) = _
    rw [h_step_41194 _ _ (mul_ne_zero hga hgb) aux_sym_8786, h_step_41194 _ _ hga hgb]
  have aux_sym_10768 := hB.aux_sym_6198.2.2
  have aux_sym_1795 := hB.aux_sym_6682.2.2
  have aux_sym_8766 := hB.sc.2.2
  rw [e2] at aux_sym_10768 aux_sym_1795 aux_sym_8766
  have aux_sym_6549 := hB.aux_sym_6549
  have aux_sym_6833 := hB.aux_sym_6833
  have h_step_17996 := mul_le_mul_of_nonneg_left hδ hD.le
  obtain ⟨aux_sym_1204, h_step_38681⟩ : ∃ aux_sym_1204 : ℝ, aux_sym_1204 = 2 * K + 2 * r * aux_sym_7133 F + 10 * finrank ℚ F + 6 +
      (r : ℝ)⁻¹ * (6 * aux_sym_7133 F + 12 * finrank ℚ F + 6) + 3 * aux_sym_7133 F := ⟨_, rfl⟩
  have main : (finrank ℚ F : ℝ) * (aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_decl_275) + aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_sym_3389)) +
      finrank ℚ F * (δ * aux_sym_4157.ht X) - 6 * (r : ℝ)⁻¹ * (finrank ℚ F * aux_sym_4157.ht X) -
      finrank ℚ F * aux_sym_1204 ≤ aux_sym_4393 R.φ := by
    rw [h_step_38681]; linarith
  have tX : (r : ℝ)⁻¹ * (6 * aux_sym_7133 F + 12 * finrank ℚ F + 6) ≤ 1 / 2 * (6 * aux_sym_7133 F + 12 * finrank ℚ F + 6) :=
    mul_le_mul_of_nonneg_right aux_sym_4050 (by positivity)
  have h_step_28870 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * aux_sym_7133 F :=
    le_mul_of_one_le_right (by positivity) aux_sym_9303
  have h_step_47673 : (0 : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F := by positivity
  have aux_sym_10149 : 2 * (auxDef_12330 (finrank ℚ F) : ℝ) + 18 * finrank ℚ F + 6 * r * finrank ℚ F +
      12 * (r : ℝ) ^ 4 * finrank ℚ F + 2 * r + 15 ≤ auxDef_4394 (finrank ℚ F) r := by
    rw [hcF]; linarith
  have h_step_35828 := mul_le_mul_of_nonneg_right aux_sym_10149 h_step_14704
  have h_step_10783 : aux_sym_1204 ≤ (auxDef_4394 (finrank ℚ F) r : ℝ) * aux_sym_7133 F := by
    rw [h_step_38681, hK]; linarith
  have h_step_22050 := mul_le_mul_of_nonneg_left h_step_10783 hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zc]; exact mul_ne_zero (mul_ne_zero h_step_10784 h_step_3507) R.hc
  · rw [aux_sym_7081]; exact pow_ne_zero _ h_step_10784
  ·
    have h1 : aux_sym_4393 (auxDef_2471 R AuxStruct24.c) ≤ aux_sym_17 (Algebra.norm ℤ (auxDef_2471 R AuxStruct24.c)) := log_le_lem_803 _
    rw [zc, h_step_41194 _ _ (mul_ne_zero h_step_10784 h_step_3507) R.hc] at h1
    have h2 := (h_step_33627 _ (mul_ne_zero h_step_10784 h_step_3507)).1
    have h3 : 3 * (finrank ℚ F : ℝ) + 1 ≤ (auxDef_4394 (finrank ℚ F) r : ℝ) * aux_sym_7133 F := by
      have : 3 * (finrank ℚ F : ℝ) + 1 ≤ (auxDef_4394 (finrank ℚ F) r : ℝ) := by
        rw [hcF]; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [zc]; linarith
  ·
    have h1 : aux_sym_4393 R.φ ≤ aux_sym_17 (Algebra.norm ℤ (auxDef_2471 R AuxStruct24.aux_sym_18)) := by rw [h_step_4904]; exact log_le_lem_803 _
    rw [aux_sym_8197]; linarith
  ·
    have h1 : aux_sym_17 (Algebra.norm ℤ (auxDef_2471 R AuxStruct24.aux_sym_18)) ≤ finrank ℚ F * aux_sym_2211 R.φ := by
      rw [h_step_4904]; exact finrank_norm_le_lem _
    have h2 : aux_sym_2211 R.φ ≤ aux_sym_2211 (∏ j, R.aux_sym_692 j ^ (ex r j - 1)) + aux_sym_2211 (∏ j, R.ub j ^ (ex r j - 1)) +
        aux_sym_2211 (∏ j, R.aux_sym_10152 j ^ (ex r j - 1)) := by
      have := Lmul ((∏ j, R.aux_sym_692 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.aux_sym_10152 j ^ (ex r j - 1))
      have := Lmul (∏ j, R.aux_sym_692 j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
      show aux_sym_2211 ((∏ j, R.aux_sym_692 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
        (∏ j, R.aux_sym_10152 j ^ (ex r j - 1))) ≤ _
      linarith
    have aux_sym_1756 : aux_sym_2211 (∏ j, R.aux_sym_692 j ^ (ex r j - 1)) ≤ aux_sym_2211 R.a + (r : ℝ) ^ 4 * aux_sym_7133 F :=
      hB.aux_sym_6198.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have aux_sym_9892 : aux_sym_2211 (∏ j, R.ub j ^ (ex r j - 1)) ≤ aux_sym_2211 (R.c - R.a) + (r : ℝ) ^ 4 * aux_sym_7133 F :=
      hB.aux_sym_6682.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have aux_sym_2037 : aux_sym_2211 (∏ j, R.aux_sym_10152 j ^ (ex r j - 1)) ≤ aux_sym_2211 R.c + (r : ℝ) ^ 4 * aux_sym_7133 F :=
      hB.sc.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have h_step_33676 : (auxDef_4394 (finrank ℚ F) r : ℝ) * aux_sym_7133 F =
        100 * ((auxDef_12330 (finrank ℚ F) : ℝ) * aux_sym_7133 F) + 100 * ((finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * aux_sym_7133 F)) +
        100 * ((r : ℝ) ^ 4 * aux_sym_7133 F) := by rw [hcF]; ring
    have hLE : aux_sym_7133 F ≤ (auxDef_12330 (finrank ℚ F) : ℝ) * aux_sym_7133 F := le_mul_of_one_le_left h_step_14704 aux_sym_4735
    have Q : aux_sym_2211 (∏ j, R.aux_sym_692 j ^ (ex r j - 1)) + aux_sym_2211 (∏ j, R.ub j ^ (ex r j - 1)) +
        aux_sym_2211 (∏ j, R.aux_sym_10152 j ^ (ex r j - 1)) ≤ 10 * aux_sym_4157.ht X := by
      have := hB.aux_sym_10261; have := hB.aux_sym_1749; have := hB.aux_sym_10091
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h2.trans Q) hD.le
    linarith

end aux_sym_5167.F
