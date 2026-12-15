module
public import Proofs.MatrixLinear.CoreArithmeticNs2342LineSumLe756Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2342
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : CoreArithmeticNs1872}

lemma core_arithmetic_eq_lem_24070 : card 𝓛.MatrixLinearNs1282 = 2 ^ (card 𝓛.coreArithmeticDef_1170 * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [CoreArithmeticNs1872.MatrixLinearNs1282, pow_mul]

lemma core_arithmetic_le_lem_6240 : card 𝓛.MatrixLinearNs556 = 2 ^ ((𝓛.k₀ + card 𝓛.coreArithmeticDef_2472 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [CoreArithmeticNs1872.MatrixLinearNs556, pow_mul]

lemma core_arithmetic_le_lem_578 {D submodule_eq_lem_196 : ℕ} {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} (hE : ∀ z, norm_integral_eq_of_measurable_lem D (E z) ≤ 2 ^ submodule_eq_lem_196) (x : BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 → F) :
    norm_integral_eq_of_measurable_lem D (𝓛.abelianHeightsDef_4 (prodDef_24 E) x) ≤ 2 ^ (card 𝓛.IsMatrixLinearExistsPred280 * (card 𝓛.PolynomialRingsNs1906 * 2 ^ (𝓛.l + 1) + submodule_eq_lem_196) * 2 ^ 𝓛.T) := by
  have hB : card (BitHypercube 𝓛.T) = 2 ^ 𝓛.T := by simp
  have e : card 𝓛.IsMatrixLinearExistsPred280 * (card 𝓛.PolynomialRingsNs1906 * 2 ^ (𝓛.l + 1) + submodule_eq_lem_196) * 2 ^ 𝓛.T =
      card 𝓛.IsMatrixLinearExistsPred280 * card 𝓛.PolynomialRingsNs1906 * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T + card (BitHypercube 𝓛.T) * (card 𝓛.IsMatrixLinearExistsPred280 * submodule_eq_lem_196) := by
    rw [hB]; ring
  rw [e]
  unfold CoreArithmeticNs1872.abelianHeightsDef_4
  refine sum_le_lem_756 (by simp [pow_mul]) fun sl => ?_
  rw [← mul_assoc, mul_comm]
  unfold prodDef_24
  refine matrix_linear_le_lem_2286 (prod_le_lem_56 fun g => prod_le_lem_56 fun j => hE _) ((TensorLiouvilleNs178.propIndicator _).mul ?_)
  unfold coreArithmeticDef_1132 CoreArithmeticInjNs2
  exact TensorLiouvilleNs178.propIndicator _

lemma core_arithmetic_prop_lem_2616 {i : ℕ} {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} (hE : ∀ z, WittSubspaceNs1200 0 i (E z)) (x : BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 → F) :
    WittSubspaceNs1200 0 i (𝓛.abelianHeightsDef_4 (prodDef_24 E) x) := by
  refine WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun sl _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul ((TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul ?_)
  exact WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun g _ => WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => hE _

abbrev ConvexMeasureNs20 (𝓛 : CoreArithmeticNs1872) :=
  Fin (𝓛.H + 1) → (BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 → F) → (BitHypercube 𝓛.T → 𝓛.MatrixLinearNs1762 → F) → (BitHypercube 𝓛.T → 𝓛.MatrixLinearNs1762 → F) → ConvexMeasureNs1494

variable {x : ℕ} (P : CoreArithmeticNs204 𝓛 x) (w : BitHypercube 𝓛.T × Fin 𝓛.matrix_linear_prop_lem_860 → ArtinGaloisJoinNs (𝓛.l + 1)) (h : ℕ)

def coreArithmeticDef_790 (γ : 𝓛.MatrixLinearNs556) (x s : 𝓛.MatrixLinearNs1282) : ConvexMeasureNs1494 := polynomial_rings_exists_lem_6 h * (propIndicator (P.good fun g k => γ g (.inl k)) *
  ((P.sum_exists_of_abs_lem fun g k => γ g (.inl k)).IsCoreArithmeticEqZeroPred50 γ w * (P.sum_exists_of_abs_lem fun g k => γ g (.inl k)).IsCoreArithmeticEqPred1894 0 γ x s))
def coreArithmeticDef_2266 (γ : 𝓛.MatrixLinearNs556) (x s : 𝓛.MatrixLinearNs1282) : ConvexMeasureNs1494 := (P.sum_exists_of_abs_lem fun g k => γ g (.inl k)).IsCoreArithmeticEqPred1894 1 γ x s

lemma core_arithmetic_eq_lem_8800 (LinearRecurrenceNs142 : ConvexMeasureNs20 𝓛) (xl matrixLinearDef_1328 : 𝓛.MatrixLinearNs1282) : polynomial_rings_exists_lem_6 h * P.sum_eq_lem_32 w LinearRecurrenceNs142 xl matrixLinearDef_1328 =
    poly_eq_lem_2 𝓛.coreArithmeticDef_2722 (coreArithmeticDef_790 P w h) (coreArithmeticDef_2266 P) (fun c z => LinearRecurrenceNs142 c ((P.sum_exists_of_abs_lem fun g k => z.1 g (.inl k)).IsNormLePred22 c z)) xl matrixLinearDef_1328 :=
  matrix_linear_eq_lem_13230 _ _ _ _

lemma core_arithmetic_le_lem_3458 (γ : 𝓛.MatrixLinearNs556) (x s : 𝓛.MatrixLinearNs1282) : TensorLiouvilleNs178 (coreArithmeticDef_2266 P γ x s) := TensorLiouvilleNs178.propIndicator _

lemma core_arithmetic_le_lem_1710 {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.MatrixLinearNs556) (x s : 𝓛.MatrixLinearNs1282) : WittSubspaceNs1200 0 i (coreArithmeticDef_790 P w h γ x s) :=
  ((matrix_linear_eq_lem_2756 h).mono le_rfl hi).mul ((TensorLiouvilleNs178.propIndicator _).mul ((TensorLiouvilleNs178.propIndicator _).mul (TensorLiouvilleNs178.propIndicator _))).tensor_liouville_eq_lem

lemma core_arithmetic_le_lem_2110 {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.MatrixLinearNs556) (x s : 𝓛.MatrixLinearNs1282) :
    norm_integral_eq_of_measurable_lem D (coreArithmeticDef_790 P w h γ x s) ≤ 2 ^ m :=
  matrix_linear_le_lem_1800 (matrix_linear_le_lem_2286 (matrix_linear_le_lem_276 hD h) ((TensorLiouvilleNs178.propIndicator _).mul ((TensorLiouvilleNs178.propIndicator _).mul (TensorLiouvilleNs178.propIndicator _)))) hm

variable {MatrixLinearNs718 : Frame} {i k c m g r : ℕ} {LinearRecurrenceNs142 h_step_hyp_12562 : ConvexMeasureNs20 𝓛}

lemma core_arithmetic_prop_lem_920 (H : ∀ j, CoreArithmeticNs1732 MatrixLinearNs718 h (i + j.1 * k) k c (LinearRecurrenceNs142 j) (h_step_hyp_12562 j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, WittSubspaceNs1200 0 i (LinearRecurrenceNs142 j z a b)) (e' : ∀ j z a b, WittSubspaceNs1200 0 (i + j.1 * k + k) (h_step_hyp_12562 j z a b))
    (n : ∀ j z a b, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (LinearRecurrenceNs142 j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (h_step_hyp_12562 j z a b) ≤ 2 ^ m)
    (hm : h / MatrixLinearNs718.D + 1 ≤ m) (hΓ : card 𝓛.MatrixLinearNs556 ≤ 2 ^ g) (hS : card 𝓛.MatrixLinearNs1282 ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    MatrixLinearExpansionNs MatrixLinearNs718.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (MatrixLinearNs718.ρ h r * card 𝓛.MatrixLinearNs556 * card 𝓛.MatrixLinearNs1282 / 2 ^ MatrixLinearNs718.Δ))
      (fun xl matrixLinearDef_1328 => abs_le_lem_984 MatrixLinearNs718.H i (polynomial_rings_exists_lem_6 h * P.sum_eq_lem_32 w LinearRecurrenceNs142 xl matrixLinearDef_1328))
      fun xl matrixLinearDef_1328 => abs_le_lem_984 MatrixLinearNs718.H (i + (𝓛.H + 1) * k) (polynomial_rings_exists_lem_6 h * P.sum_eq_lem_32 w h_step_hyp_12562 xl matrixLinearDef_1328) := by
  have L := core_arithmetic_prop_lem_2636 (MatrixLinearNs718 := MatrixLinearNs718) (h := h) (i := i) (k := k) (c := c) (m := m) (g := g) (Γ := 𝓛.MatrixLinearNs556) (prop_fld_274 := 𝓛.MatrixLinearNs1282)
    (IsArtinGaloisExistsPred466 := 𝓛.MatrixLinearNs1282) 𝓛.coreArithmeticDef_2722 (coreArithmeticDef_790 P w h) (coreArithmeticDef_2266 P)
    (fun j (z : 𝓛.MatrixLinearNs556 × 𝓛.coreArithmeticDef_1790 × 𝓛.coreArithmeticDef_1790) => LinearRecurrenceNs142 j ((P.sum_exists_of_abs_lem fun g' k' => z.1 g' (.inl k')).IsNormLePred22 j z))
    (fun j (z : 𝓛.MatrixLinearNs556 × 𝓛.coreArithmeticDef_1790 × 𝓛.coreArithmeticDef_1790) => h_step_hyp_12562 j ((P.sum_exists_of_abs_lem fun g' k' => z.1 g' (.inl k')).IsNormLePred22 j z))
    (fun j => matrix_linear_eq_lem_9072 (Z' := 𝓛.MatrixLinearNs556 × 𝓛.coreArithmeticDef_1790 × 𝓛.coreArithmeticDef_1790) (H j) fun z => (P.sum_exists_of_abs_lem fun g' k' => z.1 g' (.inl k')).IsNormLePred22 j z)
    (core_arithmetic_le_lem_1710 P w h hi) (fun γ x s => (core_arithmetic_le_lem_3458 P γ x s).tensor_liouville_eq_lem) (fun j z a b => e j _ a b)
    (fun j z a b => by rw [show i + (j.1 + 1) * k = i + j.1 * k + k by ring]; exact e' j _ a b)
    (core_arithmetic_le_lem_2110 P w h MatrixLinearNs718.matrix_linear_le_lem_2436 hm) (fun γ x s => matrix_linear_le_lem_960 (core_arithmetic_le_lem_3458 P γ x s))
    (fun j z a b => n j _ a b) (fun j z a b => n' j _ a b) hΓ hS (le_trans (le_of_eq (by ring)) hc)
  refine (L.congr (fun xl matrixLinearDef_1328 => by rw [core_arithmetic_eq_lem_8800]) fun xl matrixLinearDef_1328 => by rw [core_arithmetic_eq_lem_8800]).mono ?_
  have hρ := convex_measure_le_lem_1862 MatrixLinearNs718 h (show i + (𝓛.H + 1) * k ≤ r from hr)
  rw [mul_div_assoc']
  push_cast
  simp only [mul_assoc]
  gcongr

lemma core_arithmetic_prop_lem_596 (hi : 1 ≤ i) (e : ∀ j z a b, WittSubspaceNs1200 0 i (LinearRecurrenceNs142 j z a b)) (n : ∀ j z a b, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (LinearRecurrenceNs142 j z a b) ≤ 2 ^ m)
    (hm : h / MatrixLinearNs718.D + 1 ≤ m) (hΓ : card 𝓛.MatrixLinearNs556 ≤ 2 ^ g) (hS : card 𝓛.MatrixLinearNs1282 ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + MatrixLinearNs718.s ≤ MatrixLinearNs718.H i) (xl matrixLinearDef_1328 : 𝓛.MatrixLinearNs1282) :
    TensorLiouvilleNs68 (1 / 2 ^ MatrixLinearNs718.s) (abs_le_lem_984 MatrixLinearNs718.H i (polynomial_rings_exists_lem_6 h * P.sum_eq_lem_32 w LinearRecurrenceNs142 xl matrixLinearDef_1328))
      (abs_le_lem_984 MatrixLinearNs718.H (i + 1) (polynomial_rings_exists_lem_6 h * P.sum_eq_lem_32 w LinearRecurrenceNs142 xl matrixLinearDef_1328)) := by
  rw [core_arithmetic_eq_lem_8800]
  have ce : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.MatrixLinearNs556 × 𝓛.coreArithmeticDef_1790 × 𝓛.coreArithmeticDef_1790) a b,
      WittSubspaceNs1200 0 (i + 1) (LinearRecurrenceNs142 j ((P.sum_exists_of_abs_lem fun g' k' => z.1 g' (.inl k')).IsNormLePred22 j z) a b) :=
    fun j z a b => (e j _ a b).mono le_rfl (by omega)
  have cn : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.MatrixLinearNs556 × 𝓛.coreArithmeticDef_1790 × 𝓛.coreArithmeticDef_1790) a b,
      norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (LinearRecurrenceNs142 j ((P.sum_exists_of_abs_lem fun g' k' => z.1 g' (.inl k')).IsNormLePred22 j z) a b) ≤ 2 ^ m :=
    fun j z a b => n j _ a b
  exact trunc (matrix_linear_prop_lem_754 𝓛.coreArithmeticDef_2722 (core_arithmetic_le_lem_1710 P w h (by omega)) (fun γ x s => (core_arithmetic_le_lem_3458 P γ x s).tensor_liouville_eq_lem) ce _ _)
    (matrix_linear_le_lem_406 𝓛.coreArithmeticDef_2722 (core_arithmetic_le_lem_2110 P w h MatrixLinearNs718.matrix_linear_le_lem_2436 hm) (fun γ x s => matrix_linear_le_lem_960 (core_arithmetic_le_lem_3458 P γ x s))
      cn hΓ hS _ _) (le_trans (le_of_eq (by ring)) hc)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2342
