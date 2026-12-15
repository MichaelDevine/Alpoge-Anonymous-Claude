module

public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleEq
import Proofs.CoreArithmetic.MatrixLinearNs584CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs584ZmodZmod

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical MatrixLinearNs584
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def IsAbsSumLePred26 {U : Type} [Fintype U] (σ : ℕ) (st : U → tensorLiouvilleDef_140) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem sum_prod_prop_of_abs_lem {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : TensorLiouvilleNs32) (ℓ : Y → ℚ) (I : Y → U → Prop)
    (g : Y → U → tensorLiouvilleDef_140 → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (h_step_hyp_59630 : ∀ y, IsTensorLiouvilleExistsPred12 (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = propIndicator (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      IsTensorLiouvilleExistsPred12 (-p.b) (g y u (some false)) ∧ IsTensorLiouvilleExistsPred12 p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.MatrixLinearNs364 h (card U) σ) :
    TensorLiouvilleNs68 (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, propIndicator (I y u))
      (∑ y, ℓ y * ∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u)) := by
  set h_step_hyp_17468 : Y → ℚ := fun y => ∑ st : U → tensorLiouvilleDef_140, propIndicator (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set h_step_hyp_3434 : Y → ℚ := fun y => ∑ st : U → tensorLiouvilleDef_140,
    propIndicator (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, (∏ u, propIndicator (I y u) : ℚ) =
      ∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u) + h_step_hyp_17468 y + h_step_hyp_3434 y := fun y => by
    simp only [h_step_hyp_17468, h_step_hyp_3434, ← sum_add_distrib, ← add_mul, ← fun u => (hg y u).1, ← sum_prod_eq_lem_138]
    refine sum_congr rfl fun st _ => ?_
    rw [IsAbsSumLePred26, ← core_arithmetic_le_lem_5526 fun b => #{u | st u = some b}, one_mul]
  have hE : ∀ y, |h_step_hyp_17468 y| ≤ 1 / 2 ^ h := fun y => by
    refine (abs_prod_le_of_sum_lem_4 (g y) (fun u => ?_) fun u => (hg y u).2.1).trans ?_
    · rw [(hg y u).1]
      by_cases hI : I y u <;> simp [hI]
    · rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
      exact pow_le_pow_right₀ one_le_two hp.1
  have IsConvexMeasureExistsPred82 : ∀ y, IsTensorLiouvilleExistsPred12 h (h_step_hyp_3434 y) := fun y => sum_prod_mem_lem_40 fun st _ => by
    by_cases hst : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
    · rw [core_arithmetic_eq_zero_lem_194 hst, one_mul]
      refine core_arithmetic_eq_lem_19468 (prod_prop_of_abs_sum_lem (g y) (fun u => (hg y u).1 ▸ sum_mem_lem_384 _) (fun u => (hg y u).2.2.1)
        (fun u => (hg y u).2.2.2) st hst.2) ?_
      have : (h : ℤ) + p.b * card U ≤ p.ζ * σ := by exact_mod_cast hp.2
      linarith
    · rw [core_arithmetic_eq_zero_lem_742 hst, zero_mul]
      exact core_arithmetic_eq_lem_19810
  obtain ⟨z, hz⟩ : IsTensorLiouvilleExistsPred12 0 (∑ y, ℓ y * h_step_hyp_3434 y) :=
    sum_prod_mem_lem_40 fun y _ => core_arithmetic_eq_lem_19468 (core_arithmetic_eq_lem_14166 (h_step_hyp_59630 y) (IsConvexMeasureExistsPred82 y)) (by omega)
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  simp only [hsplit, mul_add, sum_add_distrib, hz]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_right]
  calc |∑ y, ℓ y * h_step_hyp_17468 y| ≤ ∑ y, |ℓ y| * (1 / 2 ^ h) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE y) (abs_nonneg _))
    _ ≤ 2 ^ c * (1 / 2 ^ h) := by rw [← sum_mul]; gcongr
    _ ≤ 1 / 2 ^ s := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
        exact pow_le_pow_right₀ one_le_two hc

private lemma sum_prod_le_lem_10 {U : Type} [Fintype U] {m u σ : ℕ} (g : U → tensorLiouvilleDef_140 → ConvexMeasureNs1494) (hg : ∀ v t, norm_integral_eq_of_measurable_lem D (g v t) ≤ 2 ^ m)
    (hU : card U ≤ u) : norm_integral_eq_of_measurable_lem D (∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) :=
  calc _ ≤ ∑ st : U → tensorLiouvilleDef_140, ∏ v, norm_integral_eq_of_measurable_lem D (g v (st v)) :=
        (sum_prod_le_lem_34 _ _).trans (sum_le_sum fun st _ => card_le_of_matrix_lem_6.trans
          ((mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 _ _) (convex_measure_le_lem_1518 _)).trans (abs_prod_le_lem_24 _ _)))
    _ = ∏ v, ∑ t, norm_integral_eq_of_measurable_lem D (g v t) := sum_prod_eq_lem_138 fun v t => norm_integral_eq_of_measurable_lem D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := by
        refine prod_le_prod₀ (fun v _ => sum_nonneg fun t _ => convex_measure_eq_zero_lem_728 _ _) fun v _ => ?_
        rw [sum_eq_lem_84, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos : (0 : ℝ) < 2) m]
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem sum_prod_prop_lem_6 {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : TensorLiouvilleNs32} (L : Y → ConvexMeasureNs1494) (I : Y → U → Prop)
    (g : Y → U → tensorLiouvilleDef_140 → ConvexMeasureNs1494) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i) (hL : ∀ y, WittSubspaceNs1200 0 i (L y))
    (hn : ∑ y, norm_integral_eq_of_measurable_lem D (L y) ≤ 2 ^ c) (hg : ∀ y u, CoreArithmeticNs1322 D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.MatrixLinearNs364 h u σ) :
    TensorLiouvilleNs68 (2 / 2 ^ s) (abs_le_lem_984 H i (∑ y, L y * ∏ u, propIndicator (I y u)))
      (abs_le_lem_984 H (i + 1) (∑ y, L y * ∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u))) := by
  have h_step_hyp_54034 : ∀ b : Y → ConvexMeasureNs1494, (∀ y, WittSubspaceNs1200 i (i + 1) (b y)) →
      abs_le_lem_984 H i (∑ y, L y * b y) = ∑ y, abs_le_lem_984 H i (L y) * ev (b y) := fun b hb =>
    (sum_mem_lem_56 _ _).trans (sum_congr rfl fun y _ => tensor_liouville_eq_lem_392 (sum_iff_lem_58 le_rfl) (hb y))
  have hep : ∀ y, WittSubspaceNs1200 i (i + 1) (∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u)) := fun y =>
    WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun st _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun v _ => (hg y v).tensor_liouville_eq_lem _)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ y, ev (∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u)) =
      ∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, ev (g y u (st u)) := fun y =>
    (sum_mem_lem_56 _ _).trans (sum_congr rfl fun st _ => by rw [← ev, matrix_linear_prop_lem_644, prod_mem_lem_46, prod_eq_lem_182])
  have hℓ : ∑ y, |abs_le_lem_984 H i (L y)| ≤ 2 ^ c := by
    have : ∑ y, (|abs_le_lem_984 H i (L y)| : ℝ) ≤ 2 ^ c := (sum_le_sum fun y _ => abs_le_lem_2210 hi (hL y)).trans hn
    exact_mod_cast this
  have hA := sum_prod_prop_of_abs_lem (s := s) p (fun y => abs_le_lem_984 H i (L y)) I (fun y v t => ev (g y v t)) hℓ
    (fun y => core_arithmetic_eq_lem_19468 (tensor_liouville_le_lem_62 hi (hL y)) (neg_le_neg (Int.ofNat_le.2 h0)))
    (fun y v => ⟨(hg y v).sum, (hg y v).small, (hg y v).pole, (hg y v).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hT : TensorLiouvilleNs68 (1 / 2 ^ s) (abs_le_lem_984 H i (∑ y, L y * ∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u)))
      (abs_le_lem_984 H (i + 1) (∑ y, L y * ∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u))) := by
    refine trunc (D := D) (c := c + u * (p.m + 2))
      (WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun y _ => ((hL y).mono le_rfl i.le_succ).mul ((hep y).mono i.zero_le le_rfl)) ?_ (hc.trans h1)
    calc _ ≤ ∑ y, norm_integral_eq_of_measurable_lem D (L y) * 2 ^ (u * (p.m + 2)) :=
          (sum_prod_le_lem_34 _ _).trans (sum_le_sum fun y _ => card_le_of_matrix_lem_6.trans (mul_le_mul_of_nonneg_left
            (sum_prod_le_lem_10 (g y) (fun v => (hg y v).norm) hU) (convex_measure_eq_zero_lem_728 _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  rw [h_step_hyp_54034 _ hep] at hT
  rw [h_step_hyp_54034 _ fun y => (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun v => TensorLiouvilleNs178.propIndicator (I y v)).tensor_liouville_eq_lem]
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_12] at hT
  simp only [prod_eq_lem_182, prod_mem_lem_46]
  exact (hA.trans hT).mono (le_of_eq (by ring))

lemma CoreArithmeticNs1322.core_arithmetic_eq_lem_36 (p : TensorLiouvilleNs32) : CoreArithmeticNs1322 D i p True fun s => propIndicator (s = none) where
  tensor_liouville_eq_lem _ := (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem
  sum := by simp [prod_mem_lem_46]
  small := by rw [prod_mem_lem_46]; simp
  pole := ⟨0, by rw [prod_mem_lem_46]; simp⟩
  div := ⟨0, by rw [prod_mem_lem_46]; simp⟩
  norm _ := (convex_measure_le_lem_1518 _).trans (one_le_pow₀ one_le_two)

lemma CoreArithmeticNs1322.mono {p p' : TensorLiouvilleNs32} {I : Prop} {g : tensorLiouvilleDef_140 → ConvexMeasureNs1494} (h : CoreArithmeticNs1322 D i p I g) (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : CoreArithmeticNs1322 D i p' I g where
  tensor_liouville_eq_lem := h.tensor_liouville_eq_lem
  sum := h.sum
  small := h.small.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h1))
  pole := core_arithmetic_eq_lem_19468 h.pole (by omega)
  div := core_arithmetic_eq_lem_19468 h.div (by omega)
  norm s := (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)

theorem matrix_le_of_supp_coeff_lem {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : WittSubspaceNs304 → Prop) (T : X → Y → ConvexMeasureNs1494)
    (hT : CoreArithmeticNs2044 n T) (he : ∀ x y, WittSubspaceNs1200 0 i (T x y)) (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, mvpolyPolySuppDef e ≤ d) :
    ((Matrix.of fun x y => coeffDef_46 P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := hT
  have h := matrix_le_of_supp_coeff_lem_2 (i := i) (d := d) P T A B hT fun x y e h => ⟨fun j hj => (he x y e h j hj).2, hd x y e h⟩
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := Nat.cast_le.2 h
    _ ≤ _ := by push_cast; gcongr

theorem core_arithmetic_le_of_matrix_abs_lem {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, TensorLiouvilleNs68 (1 / (16 * card X)) (propIndicator (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := matrix_linear_le_of_matrix_abs_lem_2 A hA hc

namespace CoreArithmeticNs2044
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → ConvexMeasureNs1494}
lemma mono (h : CoreArithmeticNs2044 n T) (e : n ≤ n') : CoreArithmeticNs2044 n' T := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, A, B, hM.trans e, hT⟩
lemma congr (h : CoreArithmeticNs2044 n T) (e : ∀ x y, T' x y = T x y) : CoreArithmeticNs2044 n T' := by
  rwa [show T' = T from funext₂ e]
lemma comp (h : CoreArithmeticNs2044 n T) (f : X' → X) (g : Y' → Y) : CoreArithmeticNs2044 n fun x y => T (f x) (g y) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, fun m x => A m (f x), fun m y => B m (g y), hM, fun x y => hT _ _⟩
lemma swap (h : CoreArithmeticNs2044 n T) : CoreArithmeticNs2044 n fun y x => T x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, B, A, hM, fun y x => (hT x y).trans (sum_congr rfl fun m _ => mul_comm _ _)⟩
lemma left (f : X → ConvexMeasureNs1494) : CoreArithmeticNs2044 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ => f, fun _ _ => 1, by simp, fun x y => by simp⟩
lemma right (f : Y → ConvexMeasureNs1494) : CoreArithmeticNs2044 1 fun (_ : X) y => f y := (left f).swap
lemma triv [Fintype X] (T : X → Y → ConvexMeasureNs1494) : CoreArithmeticNs2044 (card X) T :=
  ⟨X, inferInstance, fun m x => propIndicator (m = x), T, le_rfl, fun x y => (sum_exists_lem_338 x fun m => T m y).symm⟩
lemma mul (h : CoreArithmeticNs2044 n T) (h' : CoreArithmeticNs2044 n' T') : CoreArithmeticNs2044 (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  obtain ⟨M', iM', A', B', hM', hT'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hM hM' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hM)
  · beta_reduce
    rw [hT, hT', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => mul_mul_mul_comm ..
lemma sum_eq_lem_2612 [Fintype J] {T : J → X → Y → ConvexMeasureNs1494} (h : ∀ j, CoreArithmeticNs2044 n (T j)) :
    CoreArithmeticNs2044 (card J * n) fun x y => ∑ j, T j x y := by
  choose M iM A B hM hT using h
  refine ⟨Σ j, M j, inferInstance, fun m => A m.1 m.2, fun m => B m.1 m.2, ?_, fun x y => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun j _ => hM j
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => hT j x y
lemma core_arithmetic_prop_lem_8 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → ConvexMeasureNs1494} (h : CoreArithmeticNs2044 n T) :
    CoreArithmeticNs2044 n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  refine ⟨M, iM, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), hM, fun x y => ?_⟩
  simp only [hT, sum_mul_sum]
  calc ∑ a, ∑ b, ∑ m, A m (x, a) * B m (y, b) = ∑ a, ∑ m, ∑ b, A m (x, a) * B m (y, b) :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm
end CoreArithmeticNs2044

open W (F)
def CutOutInWeight {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → ConvexMeasureNs1494) : Prop :=
  CoreArithmeticNs2044 (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace CutOutInWeight
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → ConvexMeasureNs1494}
lemma mono (h : CutOutInWeight sd b T) (e : b ≤ b') : CutOutInWeight sd b' T :=
  CoreArithmeticNs2044.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : CutOutInWeight sd b T) (e : ∀ x, T' x = T x) : CutOutInWeight sd b T' := by rwa [funext e]
lemma mvpoly_poly_eq_lem_20 : CutOutInWeight sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, by simp; positivity, fun x y => by simp⟩
lemma core_arithmetic_prop_lem_12 {h_step_hyp_1342 : Λ' → Bool} (h : CutOutInWeight sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, h_step_hyp_1342 j = sd i → x j = y j) → g x i = g y i) : CutOutInWeight h_step_hyp_1342 b fun x => T (g x) := by
  refine (CoreArithmeticNs2044.comp h g g).congr fun x y => congrArg T (funext fun i => ?_)
  cases hi : sd i
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_false]
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_true]
lemma core_arithmetic_eq_lem_22754 {h_step_hyp_1342 : Λ' → Bool} (h : CutOutInWeight sd b T) (r : Λ → Λ') (e : ∀ i, h_step_hyp_1342 (r i) = sd i) :
    CutOutInWeight h_step_hyp_1342 b fun x => T fun i => x (r i) := h.core_arithmetic_prop_lem_12 _ fun i _ _ H => H _ (e i)
lemma core_arithmetic_eq_lem_236 (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : CutOutInWeight sd 0 T := by
  rw [CutOutInWeight, Real.rpow_zero]
  cases p
  · exact (CoreArithmeticNs2044.left T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_false]
  · exact (CoreArithmeticNs2044.right T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_true]
lemma mul (h : CutOutInWeight sd b T) (h' : CutOutInWeight sd b' T') : CutOutInWeight sd (b + b') fun x => T x * T' x := by
  rw [CutOutInWeight, Real.rpow_add two_pos]
  exact CoreArithmeticNs2044.mul h h'
lemma sum_prod_mem_of_mvpoly_poly_lem [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → ConvexMeasureNs1494} (h : ∀ j, CutOutInWeight sd (b j) (T j)) :
    CutOutInWeight sd (∑ j, b j) fun x => ∏ j, T j x := by
  induction (univ : Finset J) using Finset.induction_on with
  | empty => exact core_arithmetic_eq_lem_236 true fun _ _ _ => rfl
  | insert j s e i => simpa only [sum_insert e, prod_insert e] using (h j).mul i
lemma core_arithmetic_prop_lem_8 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → ConvexMeasureNs1494} (p : Λ' → Bool) (h : CutOutInWeight (Sum.elim sd p) b T) :
    CutOutInWeight sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => p j = true) fun _ => F).symm
  have h' := CoreArithmeticNs2044.core_arithmetic_prop_lem_8 (CoreArithmeticNs2044.comp h (fun z : (Λ → F) × ({j // ¬ p j = true} → F) => Sum.elim z.1 (e (0, z.2)))
    fun z : (Λ → F) × ({j // p j = true} → F) => Sum.elim z.1 (e (z.2, 0)))
  refine h'.congr fun x y => ?_
  beta_reduce
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext ?_)
  rintro (j | j)
  · cases hj : sd j <;> simp [hj]
  · cases hj : p j <;> simp [hj, e]
lemma core_arithmetic_eq_lem_10314 (i j : Λ) : CutOutInWeight sd (if sd i = sd j then 0 else 1) fun x => propIndicator (x i = x j) := by
  split_ifs with hij
  · exact core_arithmetic_eq_lem_236 (sd i) fun x y e => by rw [e i rfl, e j hij.symm]
  · have h : CoreArithmeticNs2044 (2 ^ (1 : ℝ)) fun a c : F => (propIndicator (a = c) : ConvexMeasureNs1494) := (CoreArithmeticNs2044.triv _).mono (by simp)
    cases hi : sd i
    · have hj : sd j = true := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
    · have hj : sd j = false := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).swap.congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
lemma sum_eq_lem_2612 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → ConvexMeasureNs1494} (h : ∀ j, CutOutInWeight sd b (T j)) :
    CutOutInWeight sd (b + n) fun x => ∑ j, T j x := by
  refine (CoreArithmeticNs2044.sum_eq_lem_2612 h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
end CutOutInWeight

end
end PlacedTensorLiouville.PlaquetteModels
