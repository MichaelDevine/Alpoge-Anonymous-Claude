import Proofs.NumberField.NumberFieldMvpolyFinrank128
import Proofs.NumberField.NumberFieldCard3

section

namespace aux_sym_4781

open NumberField

theorem aux_sym_4157.aux_sym_6738.mono {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : aux_sym_4157.aux_sym_6738 d ε A) :
    aux_sym_4157.aux_sym_6738 d ε' A := by
  intro F _ _ hF x h0 h1
  have := mul_le_mul_of_nonneg_right hε (aux_sym_5167.le_of_number_field_lem_37 x)
  linarith [h F hF x h0 h1]

theorem aux_le_lem_7507 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ ∧ 50 * d ≤ aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ ∧
      ∀ j < d + 1, aux_sym_5167.aux_sym_349.aux_sym_157 d s l m κ j ≤ aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s + 1) + aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) := by
    unfold aux_sym_5167.aux_sym_349.aux_sym_4230; positivity
  have h2 : 100 * d * r ^ 4 ≤ aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s + 1) + aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) ≤
      aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj.le))

theorem finset_sum_le_lem_90 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    7 * d * ∑ i ∈ Finset.range j, aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (i + 1) ≤ aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1 + 1) = 8 * d * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1) := by
      unfold aux_sym_5167.aux_sym_349.aux_sym_4202; ring
    have := Nat.le_mul_of_pos_left (aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem aux_le_lem_10137 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) :
    aux_sym_5167.aux_sym_349.aux_sym_4202 d κ i ≤ aux_sym_5167.aux_sym_349.aux_sym_4202 d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem aux_le_lem_1672 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    8 * d * (κ + 1) ≤ aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1) := by
  simpa [aux_sym_5167.aux_sym_349.aux_sym_4202] using aux_le_lem_10137 hd κ (show 1 ≤ j + 1 by omega)

theorem aux_le_lem_9618 (x : ℤ) : 0 ≤ aux_sym_5167.aux_sym_17 x :=
  Real.log_nonneg (le_max_left _ _)

theorem le_of_number_field_lem_92 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 x :=
  Real.log_nonneg (le_max_left _ _)

theorem le_of_number_field_lem_89 (F : Type) [Field F] [NumberField F] :
    1 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg this
  unfold aux_sym_5167.aux_sym_349.aux_sym_7133
  linarith

theorem aux_le_lem_10091 (x y : ℤ) : aux_sym_5167.aux_sym_17 (x * y) ≤ aux_sym_5167.aux_sym_17 x + aux_sym_5167.aux_sym_17 y := by
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem finrank_norm_le_lem_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← Algebra.coe_norm_int x]
    simp
  rw [h, Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ,
    ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem finrank_norm_le_of_number_field_lem_9 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_2211 x := by
  unfold aux_sym_5167.aux_sym_17 aux_sym_5167.aux_sym_349.aux_sym_2211
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
    (max_le (one_le_pow₀ (le_max_left _ _)) ((finrank_norm_le_lem_3 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem le_of_number_field_lem_25 {F : Type} [Field F] [NumberField F] {c : ℤ} (hc : |c| ≤ 3) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 (c : 𝓞 F) ≤ 2 := by
  have h1 : house ((c : 𝓞 F) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : canonicalEmbedding F ((c : 𝓞 F) : F) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house ((c : 𝓞 F) : F)) by positivity)
  have h3 : max 1 (house ((c : 𝓞 F) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold aux_sym_5167.aux_sym_349.aux_sym_2211
  linarith

end aux_sym_4781
