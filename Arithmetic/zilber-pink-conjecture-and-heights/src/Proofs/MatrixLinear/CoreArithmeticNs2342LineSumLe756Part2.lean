module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs2664Part2
import Proofs.MatrixLinear.PlaquetteModelsSumEqPred38Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2342
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section

lemma sum_le_lem_756 {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → ConvexMeasureNs1494} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, norm_integral_eq_of_measurable_lem D (f i) ≤ 2 ^ b) : norm_integral_eq_of_measurable_lem D (∑ i, f i) ≤ 2 ^ (a + b) := by
  exact (sum_prod_le_lem_34 _ _).trans (sum_le_lem_386 ha hb)

lemma prod_le_lem_56 {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → ConvexMeasureNs1494} (hb : ∀ i, norm_integral_eq_of_measurable_lem D (f i) ≤ 2 ^ b) :
    norm_integral_eq_of_measurable_lem D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  calc norm_integral_eq_of_measurable_lem D (∏ i, f i) ≤ ∏ i, norm_integral_eq_of_measurable_lem D (f i) := abs_prod_le_lem_24 _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := prod_le_prod₀ (fun i _ => convex_measure_eq_zero_lem_728 _ _) fun i _ => hb i
    _ = 2 ^ (card ι * b) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma matrix_linear_le_lem_518 {D a b : ℕ} {u v : ConvexMeasureNs1494} (hu : norm_integral_eq_of_measurable_lem D u ≤ 2 ^ a) (core_arithmetic_eq_lem_15176 : norm_integral_eq_of_measurable_lem D v ≤ 2 ^ b) :
    norm_integral_eq_of_measurable_lem D (u * v) ≤ 2 ^ (a + b) := by
  exact PlaquetteModels.matrix_linear_le_lem_518 hu core_arithmetic_eq_lem_15176

lemma matrix_linear_le_lem_2286 {D a : ℕ} {u v : ConvexMeasureNs1494} (hu : norm_integral_eq_of_measurable_lem D u ≤ 2 ^ a) (core_arithmetic_eq_lem_15176 : TensorLiouvilleNs178 v) : norm_integral_eq_of_measurable_lem D (u * v) ≤ 2 ^ a := by
  exact card_le_of_matrix_lem_6.trans (by simpa using mul_le_mul hu core_arithmetic_eq_lem_15176.abs_le_lem_2132 (convex_measure_eq_zero_lem_728 _ _) (by positivity))

lemma matrix_linear_le_lem_1800 {D a b : ℕ} {u : ConvexMeasureNs1494} (hu : norm_integral_eq_of_measurable_lem D u ≤ 2 ^ a) (h : a ≤ b) : norm_integral_eq_of_measurable_lem D u ≤ 2 ^ b := by
  exact hu.trans (pow_le_pow_right₀ (by norm_num) h)

lemma matrix_linear_le_lem_960 {D a : ℕ} {u : ConvexMeasureNs1494} (hu : TensorLiouvilleNs178 u) : norm_integral_eq_of_measurable_lem D u ≤ 2 ^ a := by
  exact hu.abs_le_lem_2132.trans (one_le_pow₀ (by norm_num))

def polynomial_rings_exists_lem_6 (h : ℕ) : ConvexMeasureNs1494 := tensorLiouvilleDef_130 (Finsupp.single 0 (h : ℤ))

lemma matrix_linear_eq_lem_2756 (h : ℕ) : WittSubspaceNs1200 0 1 (polynomial_rings_exists_lem_6 h) := by
  refine tensor_liouville_eq_zero_of_supp_lem fun j hj => ?_
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
  simp

lemma matrix_linear_le_lem_276 {D : ℕ} (hD : 0 < D) (h : ℕ) : norm_integral_eq_of_measurable_lem D (polynomial_rings_exists_lem_6 h) ≤ 2 ^ (h / D + 1) := by
  have hl : mvpolyPolySuppDef (Finsupp.single 0 (h : ℤ)) = h := by simp [mvpolyPolySuppDef, Finsupp.sum_single_index]
  rw [polynomial_rings_exists_lem_6, coeff_abs_le_lem_26, hl, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast (Nat.lt_mul_div_succ h hD).le.trans_eq (mul_comm _ _)

section line
variable {Γ MatrixLinearNs1282 O T prop_fld_274 IsArtinGaloisExistsPred466 : Type} [Fintype Γ] [Fintype MatrixLinearNs1282] {B : ℕ} (e : Fin B → (MatrixLinearNs1282 ≃ O × T))
  {Ll : Γ → prop_fld_274 → MatrixLinearNs1282 → ConvexMeasureNs1494} {Lr : Γ → IsArtinGaloisExistsPred466 → MatrixLinearNs1282 → ConvexMeasureNs1494} {LinearRecurrenceNs142 : Fin B → Γ × O × O → T → T → ConvexMeasureNs1494}

lemma matrix_linear_eq_lem_13230 (w : ConvexMeasureNs1494) (xl : prop_fld_274) (matrixLinearDef_1328 : IsArtinGaloisExistsPred466) :
    w * poly_eq_lem_2 e Ll Lr LinearRecurrenceNs142 xl matrixLinearDef_1328 = poly_eq_lem_2 e (fun γ x s => w * Ll γ x s) Lr LinearRecurrenceNs142 xl matrixLinearDef_1328 := by
  simp only [poly_eq_lem_2, mul_sum, mul_assoc]

lemma matrix_linear_prop_lem_754 {i : ℕ} (e1 : ∀ γ x s, WittSubspaceNs1200 0 i (Ll γ x s)) (e2 : ∀ γ x s, WittSubspaceNs1200 0 i (Lr γ x s))
    (matrix_linear_eq_lem_9940 : ∀ j z a b, WittSubspaceNs1200 0 i (LinearRecurrenceNs142 j z a b)) (xl : prop_fld_274) (matrixLinearDef_1328 : IsArtinGaloisExistsPred466) : WittSubspaceNs1200 0 i (poly_eq_lem_2 e Ll Lr LinearRecurrenceNs142 xl matrixLinearDef_1328) := by
  exact WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun γ _ => WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun sg _ => (WittSubspaceNs1200.mul (e1 _ _ _) (e2 _ _ _)).mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun c _ => matrix_linear_eq_lem_9940 _ _ _ _)

lemma matrix_linear_le_lem_406 {D m g : ℕ} (n1 : ∀ γ x s, norm_integral_eq_of_measurable_lem D (Ll γ x s) ≤ 2 ^ m) (polynomial_rings_not_lem_24 : ∀ γ x s, norm_integral_eq_of_measurable_lem D (Lr γ x s) ≤ 2 ^ m)
    (convexMeasureDef_106 : ∀ j z a b, norm_integral_eq_of_measurable_lem D (LinearRecurrenceNs142 j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card MatrixLinearNs1282 ≤ 2 ^ g) (xl : prop_fld_274) (matrixLinearDef_1328 : IsArtinGaloisExistsPred466) :
    norm_integral_eq_of_measurable_lem D (poly_eq_lem_2 e Ll Lr LinearRecurrenceNs142 xl matrixLinearDef_1328) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have ht : ∀ γ (sg : Fin (B + 1) → MatrixLinearNs1282), norm_integral_eq_of_measurable_lem D (Ll γ xl (sg 0) * Lr γ matrixLinearDef_1328 (sg (.last B)) *
      ∏ c, LinearRecurrenceNs142 c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2) ≤
      2 ^ (m + m + B * m) := fun γ sg => by
    refine (matrix_linear_le_lem_518 (matrix_linear_le_lem_518 (n1 _ _ _) (polynomial_rings_not_lem_24 _ _ _)) (prod_le_lem_56 fun c => convexMeasureDef_106 c _ _ _)).trans_eq ?_
    simp
  have hsg : card (Fin (B + 1) → MatrixLinearNs1282) ≤ 2 ^ (g * (B + 1)) := by
    have h1 : card (Fin (B + 1) → MatrixLinearNs1282) = card MatrixLinearNs1282 ^ card (Fin (B + 1)) := by
      convert Fintype.card_fun (α := Fin (B + 1)) (β := MatrixLinearNs1282)
    rw [h1, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left hS _
  refine (sum_le_lem_756 hΓ fun γ => sum_le_lem_756 hsg fun sg => ht γ sg).trans_eq ?_
  congr 1
  ring
end line

section rw
variable {MatrixLinearNs718 : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma matrix_linear_eq_lem_9072 {Φ Φ' : Z → T → T → ConvexMeasureNs1494} (H : CoreArithmeticNs1732 MatrixLinearNs718 h i k c Φ Φ') (r : Z' → Z) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i k c (fun z => Φ (r z)) fun z => Φ' (r z) := by
  have H' := H.sum_eq_lem_44 (m := 0) (T' := Unit) (A := Unit) (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => TensorLiouvilleNs178.mvpoly_poly_eq_lem.tensor_liouville_eq_lem) fun _ _ _ => by simp
  exact (H'.core_arithmetic_eq_lem_242 (Equiv.punitProd T).symm).congr (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma matrix_linear_eq_lem_6142 {f f' : Z → ConvexMeasureNs1494} (H : CoreArithmeticNs1732 MatrixLinearNs718 h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i k c (fun z (a b : T) => f z * propIndicator (a = b)) fun z a b => f' z * propIndicator (a = b) := by
  have H' := H.sum_eq_lem_44 (m := 0) (T' := T) (A := Unit) (fun _ a b _ => propIndicator (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem) fun _ _ _ => by simpa using convex_measure_le_lem_1518 _
  exact (H'.core_arithmetic_eq_lem_242 (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma finrank_submodule_matrix_le_lem_2 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma convex_measure_le_lem_1862 (MatrixLinearNs718 : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : MatrixLinearNs718.ρ h i ≤ MatrixLinearNs718.ρ h j := by
  exact MatrixLinearNs718.core_arithmetic_le_lem_5680 h hij

lemma matrix_abs_le_lem_16 {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, TensorLiouvilleNs68 (2 * k₀ / 2 ^ s) (propIndicator (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : MatrixLinearExpansionNs s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, TensorLiouvilleNs68 (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : MatrixLinearExpansionNs s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, TensorLiouvilleNs68 (2 * r / 2 ^ s) (propIndicator (x = y) / 2) (A x y) := by
  obtain ⟨D₁, hr₁, hb₁, hc₁⟩ := h₁
  obtain ⟨D₂, hr₂, hb₂, hc₂⟩ := h₃
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · calc ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast finrank_submodule_matrix_le_lem_2 D₁ D₂
      _ ≤ ρ₁ + ρ₂ := add_le_add hr₁ hr₂
  · have hk : k₁ + k₂ ≤ 2 ^ r := by have := @Nat.lt_two_pow_self r; omega
    calc |(D₁ + D₂) x y| ≤ |D₁ x y| + |D₂ x y| := abs_add_le _ _
      _ ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) := add_le_add (hb₁ x y) (hb₂ x y)
      _ = ((k₁ + k₂ : ℕ) : ℚ) * 2 ^ (h + 1) := by push_cast; ring
      _ ≤ ((2 ^ r : ℕ) : ℚ) * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by push_cast; rw [← pow_add, add_comm r]
  · have c := (((h₀ x y).trans (hc₁ x y)).trans ((h₂ x y).core_arithmetic_eq_lem_238 (D₁ x y))).trans
      ((hc₂ x y).core_arithmetic_eq_lem_238 (D₁ x y))
    have c' := c.core_arithmetic_eq_lem_238 (-A₄ x y)
    rw [show propIndicator (x = y) / 2 + A₄ x y + -A₄ x y = propIndicator (x = y) / 2 by ring,
      show A₄ x y + D₂ x y + D₁ x y + -A₄ x y = (D₁ + D₂) x y by rw [Matrix.add_apply]; ring] at c'
    refine c'.mono ?_
    rw [← add_div, ← add_div, ← add_div]
    gcongr
    exact_mod_cast (by omega : 2 * k₀ + 2 * k₁ + 1 + 2 * k₂ ≤ 2 * r)

lemma matrix_linear_not_of_matrix_abs_lem {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, TensorLiouvilleNs68 (2 * r / 2 ^ s) (propIndicator (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (wittSubspaceDef_534 : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have hc' : ∀ x y, TensorLiouvilleNs68 (1 / (16 * card X)) (propIndicator (x = y) / 2) (A x y) := by
    refine fun x y => (hc x y).mono ?_
    have hacc : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [(by positivity : (0 : ℚ) ≤ r * 2 ^ n)]
  have key := core_arithmetic_le_of_matrix_abs_lem A ha hc'
  rw [hX, Nat.log_pow (by norm_num), show h + 1 + r + n + 8 = h + r + n + 9 by omega] at key
  have linear_recurrence_eq_lem_486 : (2 : ℝ) ^ n ≤ A.rank * ((h + r + n + 9 : ℕ) : ℝ) := by exact_mod_cast key
  rw [hX] at hA
  push_cast at hA linear_recurrence_eq_lem_486
  have hg : ((R * (h + r + n + 9) : ℕ) : ℝ) < 2 ^ Δ := by exact_mod_cast wittSubspaceDef_534
  push_cast at hg
  have linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_486.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at linear_recurrence_eq_lem_500
  have : (2 : ℝ) ^ n * 2 ^ Δ < 2 ^ n * 2 ^ Δ := by
    calc (2 : ℝ) ^ n * 2 ^ Δ ≤ R * 2 ^ n * (h + r + n + 9) := linear_recurrence_eq_lem_500
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
      _ < 2 ^ n * 2 ^ Δ := mul_lt_mul_of_pos_left hg (by positivity)
  exact lt_irrefl _ this

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2342
