module
public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs28
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

theorem aux_le_lem_8075 {G e d cl B₁ B₂ Λ : ℝ} (hG : 100 ≤ G) (he0 : 0 < e) (he1 : e ≤ 1 / 100) (aux_sym_6653 : 0 ≤ d)
    (hd : d ≤ G) (aux_sym_446 : cl ≤ G) (hB₁ : B₁ ≤ 100 * G ^ 5 / e) (hB₂ : B₂ ≤ 100 * G ^ 5 / e)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) / (e ^ 2 / (8 * (6 * G)) * Λ) ≤ 1 / 10 := by
  set M := G / e with h_step_20107
  have hM : 10 ^ 4 ≤ M := by rw [h_step_20107, le_div_iff₀ he0]; nlinarith
  have h_step_6722 : G = M * e := by rw [h_step_20107, div_mul_cancel₀ _ he0.ne']
  have aux_sym_7333 : 0 ≤ M := by linarith
  have h_step_7443 : (10 : ℝ) ^ 8 ≤ M ^ 13 :=
    le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M) (by norm_num : 2 ≤ 13))
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_step_41509 : 0 < G := by linarith
  have h_step_38749 : G ^ 3 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hnum : B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e) ≤ 272 * G ^ 5 / e := by
    have h1 : cl * (6 * G) * (2 * (6 * G) / e) ≤ G * (6 * G) * (2 * (6 * G) / e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aux_sym_446 (by positivity)) (by positivity)
    have h2 : G * (6 * G) * (2 * (6 * G) / e) = 72 * (G ^ 3 / e) := by ring
    have h3 : G ^ 3 / e ≤ G ^ 5 / e := div_le_div_of_nonneg_right h_step_38749 he0.le
    have h4 : 100 * G ^ 5 / e = 100 * (G ^ 5 / e) := by ring
    have h5 : 272 * G ^ 5 / e = 272 * (G ^ 5 / e) := by ring
    rw [h4] at hB₁ hB₂
    rw [h5]
    linarith
  have hdn : d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) ≤ 272 * G ^ 6 / e := by
    have h1 := mul_le_mul_of_nonneg_left hnum aux_sym_6653
    have h2 : d * (272 * G ^ 5 / e) ≤ G * (272 * G ^ 5 / e) := mul_le_mul_of_nonneg_right hd (by positivity)
    have h3 : G * (272 * G ^ 5 / e) = 272 * G ^ 6 / e := by ring
    linarith
  have key : 130560 * G ^ 7 ≤ e ^ 3 * Λ := by
    have h1 : 130560 * G ^ 7 = (M ^ 7 * e ^ 3) * (130560 * e ^ 4) := by rw [h_step_6722]; ring
    have h_step_51153 : e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
    have h2 : (M ^ 7 * e ^ 3) * (130560 * e ^ 4) ≤ (M ^ 7 * e ^ 3) * M ^ 13 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : (M ^ 7 * e ^ 3) * M ^ 13 = e ^ 3 * M ^ 20 := by ring
    have h4 : e ^ 3 * M ^ 20 ≤ e ^ 3 * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    linarith
  have hpos : 0 < e ^ 2 / (8 * (6 * G)) * Λ := by positivity
  rw [div_le_iff₀ hpos]
  have hr : 272 * G ^ 6 / e ≤ 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) := by
    have hL : 272 * G ^ 6 / e = 130560 * G ^ 7 / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    have hR : 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) = e ^ 3 * Λ / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    rw [hL, hR]
    exact div_le_div_of_nonneg_right key (by positivity)
  linarith

theorem eq_of_zmod_nnreal_lem_25 (w₀ : aux_sym_9833.AuxNs1686) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (κ : ℝ≥0)
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) : w₀.aux_decl_194 P n (κ • a) E = κ • w₀.aux_decl_194 P n a E := by
  unfold aux_sym_9833.AuxNs1686.aux_decl_194
  split_ifs with h7
  · rw [aux_sym_9833.Cone.aux_lem_17964 (w₀.sys P h7) ha κ hE, Core.eq_of_nnreal_lem_250]
  · exact (aux_sym_10020.eq_zero_of_nnreal_lem κ).symm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem alg_hom_finset_of_zmod_lem_3 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (P : Nat.Primes) {n : ℕ} {a : aux_sym_10207.aux_sym_4209 L}
    (ha : ∀ τ, AuxNs5949 n (a τ)) (κ : ℝ≥0) (E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 fun o i => E i o) :
    (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P n ((κ • a) p.2) (E p)) =
      κ • aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P n (a p.2) (E p) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [aux_sym_9833.aux_sym_670]
  refine congrArg _ (funext fun p => ?_)
  exact eq_of_zmod_nnreal_lem_25 w.aux_sym_345 P (ha p.2) κ (of_zmod_lem_169 (q := fun _ => (P : ℕ) ^ n) hE p)

end aux_sym_10207.AuxNs205.MeasureGaloisNs28
