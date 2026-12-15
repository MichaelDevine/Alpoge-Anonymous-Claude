module

public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs584CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs584ZmodZmodPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical MatrixLinearNs584
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def IsAbsSumLePred26 {U : Type} [Fintype U] (σ : ℕ) (st : U → tensorLiouvilleDef_140) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem sum_prod_prop_of_abs_lem {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : TensorLiouvilleNs32) (ℓ : Y → ℚ)
    (I : Y → U → Prop)
    (g : Y → U → tensorLiouvilleDef_140 → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (h_step_hyp_59630 : ∀ y, IsTensorLiouvilleExistsPred12 (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = propIndicator (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      IsTensorLiouvilleExistsPred12 (-p.b) (g y u (some false)) ∧ IsTensorLiouvilleExistsPred12 p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.MatrixLinearNs364 h (card U) σ) :
    TensorLiouvilleNs68 (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, propIndicator (I y u))
      (∑ y, ℓ y * ∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u)) := by
  obtain ⟨hf1, hf2⟩ := hp
  set E := fun y => ∑ st : U → tensorLiouvilleDef_140, propIndicator (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set Z := fun y => ∑ st : U → tensorLiouvilleDef_140,
    propIndicator (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, ∏ u, (propIndicator (I y u) : ℚ) =
      ∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u) + E y + Z y := fun y => by
    have e : ∀ u, (propIndicator (I y u) : ℚ) = ∑ t, g y u t := fun u => ((hg y u).1).symm
    simp only [E, Z, e, Fintype.prod_sum, ← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun st _ => (one_mul _).symm.trans
      (congrArg (· * _) (core_arithmetic_le_lem_5526 (σ := σ) fun b => #{u | st u = some b}))
  have hE : |∑ y, ℓ y * E y| ≤ 1 / 2 ^ s := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (abs_prod_le_of_sum_lem_4 (g y) (fun u => by
        rw [(hg y u).1, tensor_liouville_eq_lem_104]; split_ifs <;> simp) fun u => (hg y u).2.1)
        (abs_nonneg _))).trans ?_)
    rw [← sum_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (∑ y, |ℓ y|) * 2 ^ (2 * card U) * 2 ^ s ≤ 2 ^ c * 2 ^ (2 * card U) * 2 ^ s := by gcongr
      _ = 2 ^ (c + 2 * card U + s) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (p.e * σ) := pow_le_pow_right₀ one_le_two (by omega)
  have IsConvexMeasureExistsPred82 : IsTensorLiouvilleExistsPred12 0 (∑ y, ℓ y * Z y) := by
    refine sum_prod_mem_lem_40 fun y _ => core_arithmetic_eq_lem_19468 (core_arithmetic_eq_lem_14166 (k' := (p.ζ : ℤ) * σ - p.b * card U)
      (h_step_hyp_59630 y) (sum_prod_mem_lem_40 fun st _ => ?_)) ?_
    · by_cases hs : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
      · rw [core_arithmetic_eq_zero_lem_194 hs, one_mul]
        exact prod_prop_of_abs_sum_lem (g y) (fun u => by rw [(hg y u).1]; exact sum_mem_lem_384 _)
          (fun u => (hg y u).2.2.1) (fun u => (hg y u).2.2.2) st hs.2
      · rw [core_arithmetic_eq_zero_lem_742 hs, zero_mul]; exact core_arithmetic_eq_lem_19810
    · zify at hf2; linarith
  obtain ⟨z, hz⟩ := IsConvexMeasureExistsPred82
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  convert hE using 2
  rw [← hz]
  simp only [hsplit, mul_add, sum_add_distrib]
  ring

private lemma sum_prod_le_lem_10 {U : Type} [Fintype U] {m u σ : ℕ} (g : U → tensorLiouvilleDef_140 → ConvexMeasureNs1494)
    (hg : ∀ v t, norm_integral_eq_of_measurable_lem D (g v t) ≤ 2 ^ m) (hU : card U ≤ u) :
    norm_integral_eq_of_measurable_lem D (∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) := by
  calc _ ≤ ∑ st : U → tensorLiouvilleDef_140, ∏ v, norm_integral_eq_of_measurable_lem D (g v (st v)) := (sum_prod_le_lem_34 _ _).trans (sum_le_sum
        fun st _ => card_le_of_matrix_lem_6.trans ((mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 _ _)
          (convex_measure_le_lem_1518 _)).trans (abs_prod_le_lem_24 _ _)))
    _ = ∏ v, ∑ t, norm_integral_eq_of_measurable_lem D (g v t) := sum_prod_eq_lem_138 fun v t => norm_integral_eq_of_measurable_lem D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
        convex_measure_eq_zero_lem_728 _ _) fun v _ => by
        rw [sum_eq_lem_84, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos (α := ℝ)) m]
    _ = 2 ^ (card U * (m + 2)) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem sum_prod_prop_lem_6 {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : TensorLiouvilleNs32} (L : Y → ConvexMeasureNs1494)
    (I : Y → U → Prop)
    (g : Y → U → tensorLiouvilleDef_140 → ConvexMeasureNs1494) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i)
    (hL : ∀ y, WittSubspaceNs1200 0 i (L y))
    (hn : ∑ y, norm_integral_eq_of_measurable_lem D (L y) ≤ 2 ^ c) (hg : ∀ y u, CoreArithmeticNs1322 D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.MatrixLinearNs364 h u σ) :
    TensorLiouvilleNs68 (2 / 2 ^ s) (abs_le_lem_984 H i (∑ y, L y * ∏ u, propIndicator (I y u)))
      (abs_le_lem_984 H (i + 1) (∑ y, L y * ∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u))) := by
  have h_step_hyp_13776 : ∀ y, WittSubspaceNs1200 i (i + 1) (∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u)) := fun y =>
    WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun st _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun u _ => (hg y u).tensor_liouville_eq_lem _)
  have hP : ∀ e k, IsSumLePred60 H i (e + Finsupp.single i k) ↔ IsSumLePred60 H i e := sum_iff_lem_58 le_rfl
  have submodule_abs_mem_lem_20 : ∀ {ι : Type} (s : Finset ι) (f : ι → ConvexMeasureNs1494), ev (∑ j ∈ s, f j) = ∑ j ∈ s, ev (f j) :=
    fun s f => sum_mem_lem_56 s f
  have ex : ∀ b : Y → ConvexMeasureNs1494, (∀ y, WittSubspaceNs1200 i (i + 1) (b y)) →
      abs_le_lem_984 H i (∑ y, L y * b y) = ∑ y, abs_le_lem_984 H i (L y) * ev (b y) := fun b hb => by
    simp only [abs_le_lem_984, sum_mem_lem_56]; exact sum_congr rfl fun y _ => tensor_liouville_eq_lem_392 hP (hb y)
  have hl : ∑ y, |abs_le_lem_984 H i (L y)| ≤ (2 : ℚ) ^ c := by
    exact_mod_cast (sum_le_sum fun y _ => abs_le_lem_2210 hi (hL y)).trans hn
  have matrix_linear_eq_lem_5150 := sum_prod_prop_of_abs_lem (s := s) p (fun y => abs_le_lem_984 H i (L y)) I (fun y u t => ev (g y u t)) hl
    (fun y => core_arithmetic_eq_lem_19468 (tensor_liouville_le_lem_62 hi (hL y)) (by omega))
    (fun y u => ⟨(hg y u).sum, (hg y u).small, (hg y u).pole, (hg y u).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hW : norm_integral_eq_of_measurable_lem D (∑ y, L y * ∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g y u (st u)) ≤
      2 ^ (c + u * (p.m + 2)) := by
    calc _ ≤ ∑ y, norm_integral_eq_of_measurable_lem D (L y) * 2 ^ (u * (p.m + 2)) := (sum_prod_le_lem_34 _ _).trans (sum_le_sum
          fun y _ => card_le_of_matrix_lem_6.trans (mul_le_mul_of_nonneg_left
            (sum_prod_le_lem_10 _ (fun v t => (hg y v).norm t) hU) (convex_measure_eq_zero_lem_728 _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  have ht := trunc (H := H) (s := s) (WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun y _ => ((hL y).mono le_rfl (Nat.le_succ i)).mul
    ((h_step_hyp_13776 y).mono (Nat.zero_le _) le_rfl)) hW (by omega)
  rw [ex _ fun y => WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun u _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem]
  rw [ex _ h_step_hyp_13776] at ht
  simp only [submodule_abs_mem_lem_20, matrix_linear_prop_lem_644, prod_mem_lem_46, prod_eq_lem_182] at ht ⊢
  exact (matrix_linear_eq_lem_5150.trans ht).mono (le_of_eq (by ring))

lemma CoreArithmeticNs1322.core_arithmetic_eq_lem_36 (p : TensorLiouvilleNs32) : CoreArithmeticNs1322 D i p True fun s => propIndicator (s = none) :=
  ⟨fun _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem, by simp only [sum_eq_lem_84, prod_mem_lem_46]; simp,
    by rw [prod_mem_lem_46]; simp, by rw [prod_mem_lem_46]; simp [core_arithmetic_eq_lem_19810], by rw [prod_mem_lem_46]; simp [core_arithmetic_eq_lem_19810],
    fun _ => (convex_measure_le_lem_1518 _).trans (one_le_pow₀ one_le_two)⟩

lemma CoreArithmeticNs1322.mono {p p' : TensorLiouvilleNs32} {I : Prop} {g : tensorLiouvilleDef_140 → ConvexMeasureNs1494} (h : CoreArithmeticNs1322 D i p I g) (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : CoreArithmeticNs1322 D i p' I g :=
  ⟨h.tensor_liouville_eq_lem, h.sum, h.small.trans (by gcongr; norm_num), core_arithmetic_eq_lem_19468 h.pole (by omega),
    core_arithmetic_eq_lem_19468 h.div (by exact_mod_cast h3),
    fun s => (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)⟩

theorem matrix_le_of_supp_coeff_lem {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : WittSubspaceNs304 → Prop)
    (T : X → Y → ConvexMeasureNs1494)
    (hT : CoreArithmeticNs2044 n T) (he : ∀ x y, WittSubspaceNs1200 0 i (T x y))
    (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, mvpolyPolySuppDef e ≤ d) :
    ((Matrix.of fun x y => coeffDef_46 P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, _, A, B, hM, hAB⟩ := hT
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := by
        exact_mod_cast matrix_le_of_supp_coeff_lem_2 (i := i) P T A B hAB fun x y e matrix_linear_eq_zero_lem_1192 =>
          ⟨fun j hj => (he x y e matrix_linear_eq_zero_lem_1192 j hj).2, hd x y e matrix_linear_eq_zero_lem_1192⟩
    _ ≤ _ := by push_cast; gcongr

theorem core_arithmetic_le_of_matrix_abs_lem {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, TensorLiouvilleNs68 (1 / (16 * card X)) (propIndicator (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) :=
  matrix_linear_le_of_matrix_abs_lem_2 A hA hc

namespace CoreArithmeticNs2044
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → ConvexMeasureNs1494}
lemma mono (h : CoreArithmeticNs2044 n T) (e : n ≤ n') : CoreArithmeticNs2044 n' T :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1.trans e, h2⟩
lemma congr (h : CoreArithmeticNs2044 n T) (e : ∀ x y, T' x y = T x y) : CoreArithmeticNs2044 n T' :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1, fun x y => (e x y).trans (h2 x y)⟩
lemma comp (h : CoreArithmeticNs2044 n T) (f : X' → X) (g : Y' → Y) : CoreArithmeticNs2044 n fun x y => T (f x) (g y) :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, fun m x => A m (f x), fun m y => B m (g y), h1, fun _ _ => h2 _ _⟩
lemma swap (h : CoreArithmeticNs2044 n T) : CoreArithmeticNs2044 n fun y x => T x y :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, B, A, h1, fun x y => (h2 y x).trans (sum_congr rfl fun _ _ => mul_comm _ _)⟩
lemma left (f : X → ConvexMeasureNs1494) : CoreArithmeticNs2044 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ x => f x, fun _ _ => 1, by simp, fun _ _ => by simp⟩
lemma right (f : Y → ConvexMeasureNs1494) : CoreArithmeticNs2044 1 fun (_ : X) y => f y :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ y => f y, by simp, fun _ _ => by simp⟩
lemma triv [Fintype X] (T : X → Y → ConvexMeasureNs1494) : CoreArithmeticNs2044 (card X) T :=
  ⟨X, inferInstance, fun m x => propIndicator (m = x), fun m y => T m y, le_rfl,
    fun x y => (sum_exists_lem_338 x fun m => T m y).symm⟩
lemma mul (h : CoreArithmeticNs2044 n T) (h' : CoreArithmeticNs2044 n' T') : CoreArithmeticNs2044 (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, _, A, B, h1, h2⟩ := h
  obtain ⟨M', _, A', B', h_eq_hyp_8490, h2'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y,
    ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul h1 h_eq_hyp_8490 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
  · beta_reduce; rw [h2, h2', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
lemma sum_eq_lem_2612 [Fintype J] {T : J → X → Y → ConvexMeasureNs1494} (h : ∀ j, CoreArithmeticNs2044 n (T j)) :
    CoreArithmeticNs2044 (card J * n) fun x y => ∑ j, T j x y := by
  choose M hM A B h1 h2 using h
  refine ⟨Σ j, M j, inferInstance, fun q x => A q.1 q.2 x, fun q y => B q.1 q.2 y, ?_,
    fun x y => by beta_reduce; rw [Fintype.sum_sigma]; exact sum_congr rfl fun j _ => h2 j x y⟩
  rw [Fintype.card_sigma, Nat.cast_sum]
  exact (sum_le_sum fun j _ => h1 j).trans (by simp)
lemma core_arithmetic_prop_lem_8 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → ConvexMeasureNs1494} (h : CoreArithmeticNs2044 n T) :
    CoreArithmeticNs2044 n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, i, A, B, h1, h2⟩ := h
  refine ⟨M, i, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), h1, fun x y => ?_⟩
  simp only [h2, sum_mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
end CoreArithmeticNs2044

open W (F)
def CutOutInWeight {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → ConvexMeasureNs1494) : Prop :=
  CoreArithmeticNs2044 (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace CutOutInWeight
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → ConvexMeasureNs1494}
lemma mono (h : CutOutInWeight sd b T) (e : b ≤ b') : CutOutInWeight sd b' T :=
  CoreArithmeticNs2044.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : CutOutInWeight sd b T) (e : ∀ x, T' x = T x) : CutOutInWeight sd b T' :=
  CoreArithmeticNs2044.congr h fun _ _ => e _
lemma mvpoly_poly_eq_lem_20 : CutOutInWeight sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun e _ => e.elim, fun e _ => e.elim, by simp; positivity,
    fun _ _ => by simp⟩
lemma core_arithmetic_prop_lem_12 {h_step_hyp_1342 : Λ' → Bool} (h : CutOutInWeight sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, h_step_hyp_1342 j = sd i → x j = y j) → g x i = g y i) :
    CutOutInWeight h_step_hyp_1342 b fun x => T (g x) :=
  (CoreArithmeticNs2044.comp h g g).congr fun x y => congrArg T <| funext fun i => by
    cases hs : sd i <;> exact hg i _ _ fun j hj => by simp [hj, hs]
lemma core_arithmetic_eq_lem_22754 {h_step_hyp_1342 : Λ' → Bool} (h : CutOutInWeight sd b T) (r : Λ → Λ') (e : ∀ i, h_step_hyp_1342 (r i) = sd i) :
    CutOutInWeight h_step_hyp_1342 b fun x => T fun i => x (r i) :=
  h.core_arithmetic_prop_lem_12 (fun x i => x (r i)) fun i _ _ hxy => hxy _ (e i)
lemma core_arithmetic_eq_lem_236 (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : CutOutInWeight sd 0 T := by
  unfold CutOutInWeight; rw [Real.rpow_zero]
  cases p
  · exact (CoreArithmeticNs2044.left fun x => T x).congr fun x y => h _ _ fun j hj => by simp [hj]
  · exact (CoreArithmeticNs2044.right fun y => T y).congr fun x y => h _ _ fun j hj => by simp [hj]
lemma mul (h : CutOutInWeight sd b T) (h' : CutOutInWeight sd b' T') : CutOutInWeight sd (b + b') fun x => T x * T' x := by
  unfold CutOutInWeight; rw [Real.rpow_add two_pos]; exact CoreArithmeticNs2044.mul h h'
lemma sum_prod_mem_of_mvpoly_poly_lem [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → ConvexMeasureNs1494} (h : ∀ j, CutOutInWeight sd (b j) (T j)) :
    CutOutInWeight sd (∑ j, b j) fun x => ∏ j, T j x := by
  refine Finset.induction_on (univ : Finset J) ?_ fun a s ha ih => ?_
  · simpa using core_arithmetic_eq_lem_236 (sd := sd) (T := fun _ => 1) true fun _ _ _ => rfl
  · simpa [sum_insert ha, prod_insert ha] using (h a).mul ih
lemma core_arithmetic_prop_lem_8 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → ConvexMeasureNs1494} (p : Λ' → Bool) (h : CutOutInWeight (Sum.elim sd p) b T) :
    CutOutInWeight sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := Equiv.piEquivPiSubtypeProd (p · = true) fun _ => F
  refine (CoreArithmeticNs2044.core_arithmetic_prop_lem_8 (CoreArithmeticNs2044.comp h
    (fun q : (Λ → F) × ({k // ¬ p k} → F) => Sum.elim q.1 fun k => e.symm (0, q.2) k)
    (fun q : (Λ → F) × ({k // p k} → F) => Sum.elim q.1 fun k => e.symm (q.2, 0) k))).congr
    fun x y => ?_
  beta_reduce
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext fun j => ?_)
  rcases j with l | k
  · simp only [Sum.elim_inl]; cases sd l <;> rfl
  · cases hk : p k <;> simp [e, hk]
lemma core_arithmetic_eq_lem_10314 (i j : Λ) : CutOutInWeight sd (if sd i = sd j then 0 else 1) fun x => propIndicator (x i = x j) := by
  split_ifs with hs
  · exact core_arithmetic_eq_lem_236 (sd i) fun x y hxy => by rw [hxy i rfl, hxy j hs.symm]
  have w : CoreArithmeticNs2044 (2 ^ (1 : ℝ)) fun a b : F => (propIndicator (a = b) : ConvexMeasureNs1494) := (CoreArithmeticNs2044.triv _).mono (by simp)
  cases hi : sd i <;> cases hj : sd j <;> simp [hi, hj] at hs
  · exact (w.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, cond_true, cond_false]
  · exact (w.comp (· j) (· i)).congr fun x y => by
      simp only [hi, hj, cond_true, cond_false]; exact core_arithmetic_eq_lem_7614 eq_comm
lemma sum_eq_lem_2612 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → ConvexMeasureNs1494}
    (h : ∀ j, CutOutInWeight sd b (T j)) : CutOutInWeight sd (b + n) fun x => ∑ j, T j x := by
  unfold CutOutInWeight at h ⊢
  refine (CoreArithmeticNs2044.sum_eq_lem_2612 h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  gcongr
  exact_mod_cast hn
end CutOutInWeight

end
end PlacedTensorLiouville.PlaquetteModels
