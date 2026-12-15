module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsSumLe

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def IsSumEqPred38 (w : Y → ConvexMeasureNs1494) (r : Y → X) (x : X) : ConvexMeasureNs1494 := ∑ y, propIndicator (x = r y) * w y

lemma sum_eq_lem_1510 {w : Y → ConvexMeasureNs1494} (h : ∀ y, WittSubspaceNs1200 lo hi (w y)) (r : Y → X) (x : X) : WittSubspaceNs1200 lo hi (IsSumEqPred38 w r x) :=
  WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun y _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (h y)

variable [Fintype X]
lemma sum_le_lem_772 (w : Y → ConvexMeasureNs1494) (r : Y → X) (G : X → ConvexMeasureNs1494) : ∑ x, IsSumEqPred38 w r x * G x = ∑ y, w y * G (r y) := by
  simp only [IsSumEqPred38, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_exists_lem_338 (r y) fun x => w y * G x

lemma sum_le_lem_750 (w : Y → ConvexMeasureNs1494) (r : Y → X) : ∑ x, norm_integral_eq_of_measurable_lem D (IsSumEqPred38 w r x) ≤ ∑ y, norm_integral_eq_of_measurable_lem D (w y) := by
  refine (sum_le_sum fun x _ => sum_prod_le_lem_34 _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [Fintype.sum_eq_single (r y) fun x hx => by rw [core_arithmetic_eq_zero_lem_742 hx, zero_mul, convex_measure_iff_lem_362], core_arithmetic_eq_zero_lem_194 rfl, one_mul]
end

lemma sum_le_lem_392 {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → ConvexMeasureNs1494} {M : A → B → ConvexMeasureNs1494}
    (hL : ∑ a, norm_integral_eq_of_measurable_lem D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, norm_integral_eq_of_measurable_lem D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, norm_integral_eq_of_measurable_lem D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, norm_integral_eq_of_measurable_lem D (L a * M a b) ≤ ∑ a, norm_integral_eq_of_measurable_lem D (L a) * 2 ^ m := by
        refine sum_le_sum fun a _ => (sum_le_sum fun b _ => card_le_of_matrix_lem_6).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hM a) (convex_measure_eq_zero_lem_728 _ _)
    _ ≤ 2 ^ (c + m) := by
        rw [← sum_mul, pow_add]
        exact mul_le_mul_of_nonneg_right hL (by positivity)

lemma sum_le_lem_386 {A : Type} [Fintype A] {g m : ℕ} {f : A → ConvexMeasureNs1494} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, norm_integral_eq_of_measurable_lem D (f a) ≤ 2 ^ m) : ∑ a, norm_integral_eq_of_measurable_lem D (f a) ≤ 2 ^ (g + m) := by
  refine (sum_le_card_nsmul _ _ _ fun a _ => hf a).trans ?_
  rw [card_univ, nsmul_eq_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)

lemma matrix_linear_le_lem_518 {a b : ConvexMeasureNs1494} {c m : ℕ} (ha : norm_integral_eq_of_measurable_lem D a ≤ 2 ^ c) (hb : norm_integral_eq_of_measurable_lem D b ≤ 2 ^ m) :
    norm_integral_eq_of_measurable_lem D (a * b) ≤ 2 ^ (c + m) :=
  card_le_of_matrix_lem_6.trans (pow_add (2 : ℝ) c m ▸ mul_le_mul ha hb (convex_measure_eq_zero_lem_728 _ _) (by positivity))

lemma prod_le_of_sum_lem_4 {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → ConvexMeasureNs1494}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, norm_integral_eq_of_measurable_lem D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, norm_integral_eq_of_measurable_lem D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  calc _ = ∏ q, ∑ a, ∑ b, norm_integral_eq_of_measurable_lem D (M q a b) := by simp only [Fintype.sum_prod_type, ← sum_prod_eq_lem_138]
    _ ≤ ∏ _ : Q, 2 ^ m :=
        prod_le_prod₀ (fun q _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => convex_measure_eq_zero_lem_728 _ _) fun q _ => hM q
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_eq_lem_2180 (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

lemma matrix_linear_prop_of_sum_lem_10 (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun q => (q.1.2.1.2, q.1.2.2.2, (q.1.1, q.1.2.1.1, q.1.2.2.1), q.2),
      fun p => ((p.2.2.1.1, (p.2.2.1.2.1, p.1), (p.2.2.1.2.2, p.2.1)), p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    _ _ fun _ => rfl
end

namespace CoreArithmeticNs2044
variable {X Y Y' J : Type} {n : ℝ}
lemma tensor_liouville_le_lem_6 {T : X → Y → ConvexMeasureNs1494} (h : CoreArithmeticNs2044 n T) : 0 ≤ n :=
  let ⟨_, _, _, _, e, _⟩ := h; (Nat.cast_nonneg _).trans e

lemma sum_eq_lem_36 [Fintype Y'] {T : X → Y × Y' → ConvexMeasureNs1494} (h : CoreArithmeticNs2044 n T) : CoreArithmeticNs2044 n fun x y => ∑ b, T x (y, b) :=
  (CoreArithmeticNs2044.core_arithmetic_prop_lem_8 (X' := Unit) (h.comp Prod.fst id)).congr fun x y => by simp

lemma core_arithmetic_eq_lem_72 {T : X → Y → ConvexMeasureNs1494} (h : CoreArithmeticNs2044 n T) (f : Y → ConvexMeasureNs1494) : CoreArithmeticNs2044 n fun x y => T x y * f y :=
  (h.mul (CoreArithmeticNs2044.right f)).mono (mul_one n).le

lemma index [Fintype J] (A : J → X → ConvexMeasureNs1494) (B : Y → ConvexMeasureNs1494) (j : Y → J) : CoreArithmeticNs2044 (card J) fun x y => A (j y) x * B y :=
  ⟨J, inferInstance, A, fun m y => propIndicator (m = j y) * B y, le_rfl, fun x y => by
    simp only [mul_left_comm (A _ x)]
    exact (sum_exists_lem_338 (j y) fun m => A m x * B y).symm⟩
end CoreArithmeticNs2044

lemma finrank_submodule_matrix_le_lem {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine Submodule.finrank_mono ?_
  rw [Matrix.mulVecLin_add]
  exact LinearMap.range_add_le _ _

lemma Frame.Flat.contNormDef {MatrixLinearNs718 : Frame} {i i' j h : ℕ} (hF : MatrixLinearNs718.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ MatrixLinearNs718.H (j - 1) ≤ h ∧ h ≤ MatrixLinearNs718.H j :=
  ⟨hF.1.trans e, (hF.core_arithmetic_prop_lem_12 e e'.le le_rfl).2.1, (hF.2.2 j e e').ge⟩

lemma matrix_linear_eq_lem_4994 {MatrixLinearNs718 : Frame} {i k h : ℕ} {w : ConvexMeasureNs1494} (hF : MatrixLinearNs718.Flat i (i + k) h) (he : WittSubspaceNs1200 0 i w) :
    abs_le_lem_984 MatrixLinearNs718.H (i + k) w = abs_le_lem_984 MatrixLinearNs718.H i w := by
  have all j (hj : j ≤ k) : abs_le_lem_984 MatrixLinearNs718.H (i + j) w = abs_le_lem_984 MatrixLinearNs718.H i w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := hF.contNormDef (j := i + j) (by omega) (by omega)
      rw [← ih (by omega)]
      exact tensor_liouville_eq_lem_582 h1 (he.mono le_rfl (Nat.le_add_right ..)) (h2.trans h3)
  exact all k le_rfl

end
end PlacedTensorLiouville.PlaquetteModels
