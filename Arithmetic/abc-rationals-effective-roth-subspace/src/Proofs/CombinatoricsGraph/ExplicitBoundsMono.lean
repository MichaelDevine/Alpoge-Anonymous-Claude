import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2
import Proofs.CoreArithmetic.Arithmetic2CardLePred122

section

namespace ExplicitBounds

open NumberField

theorem AbcStatement.ArtinGaloisNs1958.mono {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : AbcStatement.ArtinGaloisNs1958 d ε A) :
    AbcStatement.ArtinGaloisNs1958 d ε' A := by
  intro F _ _ hF x h0 h1
  have := mul_le_mul_of_nonneg_right hε (Arithmetic2.log_le_lem_490 x)
  linarith [h F hF x h0 h1]

theorem combinatorics_graph_le_lem_2194 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ ∧ 50 * d ≤ Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ ∧
      ∀ j < d + 1, Arithmetic2.WittSubspaceNs70.absSumAbsDef d s l m κ j ≤ Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s + 1) + Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) := by
    unfold Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090; positivity
  have h2 : 100 * d * r ^ 4 ≤ Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s + 1) + Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) ≤
      Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj.le))

theorem sum_le_lem_1018 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    7 * d * ∑ i ∈ Finset.range j, Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (i + 1) ≤ Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1 + 1) = 8 * d * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1) := by
      unfold Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400; ring
    have := Nat.le_mul_of_pos_left (Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem combinatorics_graph_le_lem_3000 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) :
    Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ i ≤ Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem combinatorics_graph_le_lem_484 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    8 * d * (κ + 1) ≤ Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1) := by
  simpa [Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400] using combinatorics_graph_le_lem_3000 hd κ (show 1 ≤ j + 1 by omega)

theorem log_le_lem_1486 (x : ℤ) : 0 ≤ Arithmetic2.artinGaloisDef x :=
  Real.log_nonneg (le_max_left _ _)

theorem log_le_lem_1108 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x :=
  Real.log_nonneg (le_max_left _ _)

theorem combinatorics_graph_le_lem_1950 (F : Type) [Field F] [NumberField F] :
    1 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg this
  unfold Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
  linarith

theorem log_abs_le_lem_188 (x y : ℤ) : Arithmetic2.artinGaloisDef (x * y) ≤ Arithmetic2.artinGaloisDef x + Arithmetic2.artinGaloisDef y := by
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem finrank_abs_le_lem_6 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← Algebra.coe_norm_int x]
    simp
  rw [h, Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ,
    ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem finrank_le_lem_196 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x := by
  unfold Arithmetic2.artinGaloisDef Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
    (max_le (one_le_pow₀ (le_max_left _ _)) ((finrank_abs_le_lem_6 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem combinatorics_graph_le_of_abs_lem_6 {F : Type} [Field F] [NumberField F] {c : ℤ} (hc : |c| ≤ 3) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (c : 𝓞 F) ≤ 2 := by
  have h1 : house ((c : 𝓞 F) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : canonicalEmbedding F ((c : 𝓞 F) : F) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house ((c : 𝓞 F) : F)) by positivity)
  have h3 : max 1 (house ((c : 𝓞 F) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
  linarith

end ExplicitBounds
