module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsSumLePart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def IsSumEqPred38 (w : Y → ConvexMeasureNs1494) (r : Y → X) (x : X) : ConvexMeasureNs1494 := ∑ y, propIndicator (x = r y) * w y

lemma sum_eq_lem_1510 {w : Y → ConvexMeasureNs1494} (h : ∀ y, WittSubspaceNs1200 lo hi (w y)) (r : Y → X) (x : X) : WittSubspaceNs1200 lo hi (IsSumEqPred38 w r x) := by
  exact WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun y _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (h y)

variable [Fintype X]
lemma sum_le_lem_772 (w : Y → ConvexMeasureNs1494) (r : Y → X) (G : X → ConvexMeasureNs1494) : ∑ x, IsSumEqPred38 w r x * G x = ∑ y, w y * G (r y) := by
  simp only [IsSumEqPred38, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [mul_assoc]
  exact sum_exists_lem_338 (r y) fun x => w y * G x

lemma sum_le_lem_750 (w : Y → ConvexMeasureNs1494) (r : Y → X) : ∑ x, norm_integral_eq_of_measurable_lem D (IsSumEqPred38 w r x) ≤ ∑ y, norm_integral_eq_of_measurable_lem D (w y) := by
  refine (Finset.sum_le_sum fun x _ => sum_prod_le_lem_34 _ _).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (r y) (fun x _ hx => by rw [core_arithmetic_eq_zero_lem_742 hx, zero_mul, convex_measure_iff_lem_362]) (by simp),
    core_arithmetic_eq_zero_lem_194 rfl, one_mul]
end

lemma sum_le_lem_392 {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → ConvexMeasureNs1494} {M : A → B → ConvexMeasureNs1494}
    (hL : ∑ a, norm_integral_eq_of_measurable_lem D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, norm_integral_eq_of_measurable_lem D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, norm_integral_eq_of_measurable_lem D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, norm_integral_eq_of_measurable_lem D (L a * M a b) ≤ ∑ a, norm_integral_eq_of_measurable_lem D (L a) * ∑ b, norm_integral_eq_of_measurable_lem D (M a b) := by
        simp_rw [Finset.mul_sum]; gcongr; exact card_le_of_matrix_lem_6
    _ ≤ ∑ a, norm_integral_eq_of_measurable_lem D (L a) * 2 ^ m := by gcongr with a; exacts [convex_measure_eq_zero_lem_728 _ _, hM a]
    _ = (∑ a, norm_integral_eq_of_measurable_lem D (L a)) * 2 ^ m := by rw [Finset.sum_mul]
    _ ≤ 2 ^ c * 2 ^ m := by gcongr
    _ = 2 ^ (c + m) := (pow_add _ _ _).symm

lemma sum_le_lem_386 {A : Type} [Fintype A] {g m : ℕ} {f : A → ConvexMeasureNs1494} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, norm_integral_eq_of_measurable_lem D (f a) ≤ 2 ^ m) : ∑ a, norm_integral_eq_of_measurable_lem D (f a) ≤ 2 ^ (g + m) := by
  calc ∑ a, norm_integral_eq_of_measurable_lem D (f a) ≤ ∑ _a : A, (2 : ℝ) ^ m := Finset.sum_le_sum fun a _ => hf a
    _ = card A * 2 ^ m := by simp
    _ ≤ 2 ^ g * 2 ^ m := by gcongr; exact_mod_cast hA
    _ = 2 ^ (g + m) := (pow_add _ _ _).symm

lemma matrix_linear_le_lem_518 {a b : ConvexMeasureNs1494} {c m : ℕ} (ha : norm_integral_eq_of_measurable_lem D a ≤ 2 ^ c) (hb : norm_integral_eq_of_measurable_lem D b ≤ 2 ^ m) :
    norm_integral_eq_of_measurable_lem D (a * b) ≤ 2 ^ (c + m) := by
  exact card_le_of_matrix_lem_6.trans (by rw [pow_add]; exact mul_le_mul ha hb (convex_measure_eq_zero_lem_728 _ _) (by positivity))

lemma prod_le_of_sum_lem_4 {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → ConvexMeasureNs1494}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, norm_integral_eq_of_measurable_lem D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, norm_integral_eq_of_measurable_lem D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  rw [Fintype.sum_prod_type]
  have e1 (a : Q → A) : ∑ b : Q → B, ∏ q, norm_integral_eq_of_measurable_lem D (M q (a q) (b q)) = ∏ q, ∑ b, norm_integral_eq_of_measurable_lem D (M q (a q) b) :=
    (Fintype.prod_sum fun q b => norm_integral_eq_of_measurable_lem D (M q (a q) b)).symm
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← Fintype.prod_sum fun q a => ∑ b, norm_integral_eq_of_measurable_lem D (M q a b)]
  calc ∏ q, ∑ a, ∑ b, norm_integral_eq_of_measurable_lem D (M q a b) ≤ ∏ _q : Q, (2 : ℝ) ^ m :=
        Finset.prod_le_prod₀ (fun q _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => convex_measure_eq_zero_lem_728 _ _)
          fun q _ => hM q
    _ = 2 ^ (m * card Q) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    _ ≤ 2 ^ (n * m) := pow_le_pow_right₀ one_le_two (by rw [mul_comm]; exact Nat.mul_le_mul_right m hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_eq_lem_2180 (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma matrix_linear_prop_of_sum_lem_10 (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => ((x.1.2.1.2, x.1.2.2.2), ((x.1.1, x.1.2.1.1, x.1.2.2.1), x.2))
      invFun := fun y => ((y.2.1.1, (y.2.1.2.1, y.1.1), (y.2.1.2.2, y.1.2)), y.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl
end

namespace CoreArithmeticNs2044
variable {X Y Y' J : Type} {n : ℝ}
lemma tensor_liouville_le_lem_6 {T : X → Y → ConvexMeasureNs1494} (h : CoreArithmeticNs2044 n T) : 0 ≤ n := by
  obtain ⟨M, _, A, B, hc, -⟩ := h
  exact (Nat.cast_nonneg _).trans hc

lemma sum_eq_lem_36 [Fintype Y'] {T : X → Y × Y' → ConvexMeasureNs1494} (h : CoreArithmeticNs2044 n T) : CoreArithmeticNs2044 n fun x y => ∑ b, T x (y, b) := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  refine ⟨M, inferInstance, A, fun m y => ∑ b, B m (y, b), hc, fun x y => ?_⟩
  simp only [hT, Finset.mul_sum]
  exact Finset.sum_comm

lemma core_arithmetic_eq_lem_72 {T : X → Y → ConvexMeasureNs1494} (h : CoreArithmeticNs2044 n T) (f : Y → ConvexMeasureNs1494) : CoreArithmeticNs2044 n fun x y => T x y * f y := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  exact ⟨M, inferInstance, A, fun m y => B m y * f y, hc, fun x y => by simp only [hT, Finset.sum_mul, mul_assoc]⟩

lemma index [Fintype J] (A : J → X → ConvexMeasureNs1494) (B : Y → ConvexMeasureNs1494) (j : Y → J) : CoreArithmeticNs2044 (card J) fun x y => A (j y) x * B y := by
  refine ⟨J, inferInstance, A, fun m y => propIndicator (m = j y) * B y, le_rfl, fun x y => ?_⟩
  exact (sum_exists_lem_338 (j y) fun m => A m x * B y).symm.trans (Finset.sum_congr rfl fun m _ => by ring)
end CoreArithmeticNs2044

lemma finrank_submodule_matrix_le_lem {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma Frame.Flat.contNormDef {MatrixLinearNs718 : Frame} {i i' j h : ℕ} (hF : MatrixLinearNs718.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ MatrixLinearNs718.H (j - 1) ≤ h ∧ h ≤ MatrixLinearNs718.H j := by
  obtain ⟨h1, h2, h3⟩ := hF.core_arithmetic_prop_lem_12 e e'.le le_rfl
  exact ⟨h1, h2, (h3 j le_rfl e').ge⟩

lemma matrix_linear_eq_lem_4994 {MatrixLinearNs718 : Frame} {i k h : ℕ} {w : ConvexMeasureNs1494} (hF : MatrixLinearNs718.Flat i (i + k) h) (he : WittSubspaceNs1200 0 i w) :
    abs_le_lem_984 MatrixLinearNs718.H (i + k) w = abs_le_lem_984 MatrixLinearNs718.H i w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := hF.contNormDef (j := i + k) (by omega) (by omega)
    rw [← add_assoc, tensor_liouville_eq_lem_582 h1 (he.mono le_rfl (by omega)) (h2.trans h3),
      ih (hF.core_arithmetic_prop_lem_12 le_rfl (by omega) (by omega))]

end
end PlacedTensorLiouville.PlaquetteModels
