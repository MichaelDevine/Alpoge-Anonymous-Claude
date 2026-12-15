module

public import Proofs.CoreArithmetic.CoreArithmeticNs1896AbsSumExists
import Proofs.CoreArithmetic.PlacedTensorLiouvillePolynomialRingsEq

@[expose] public section

open Finset Filter

namespace PlacedTensorLiouville.CoreArithmeticNs1896

theorem tensor_liouville_eq_zero_lem_78 {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] {O : TensorLiouvilleNs156}
    {S : (∀ v, X v) → ℚ} (h : CoreArithmeticNs2010 O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.polynomial_rings_eq_zero_lem_8

theorem exp_le_lem_262 (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  refine ⟨by exact_mod_cast one_pos.trans_le h₁, ?_, ?_⟩
  · rw [div_le_iff₀' (half_pos hη)] at h₂
    linarith [Real.add_one_le_exp (η / 2 * n)]
  · rw [div_le_iff₀' (by positivity)] at h₃
    rw [← Real.exp_log (one_pos.trans_le hH), ← Real.exp_nat_mul, Real.exp_le_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (η * n) (by positivity) 2)
    rw [Nat.factorial_two, Nat.cast_ofNat]
    nlinarith

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] {O : TensorLiouvilleNs156}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)] [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def ArtinGaloisNs2940 (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ) (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    CoreArithmeticNs2092 H (fun x => tensorLiouvilleDef_120 (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem tensor_liouville_eq_of_abs_sum_lem {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ} (hU : Integral U)
    (h : CoreArithmeticNs2010 O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ} (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ IsPolynomialRingsExistsPred124 : β → (∀ v, Fin n → Y v) → ℚ, tensorPower n T = ∑ b, IsPolynomialRingsExistsPred124 b ∧ ∀ b,
      (∀ y, |(IsPolynomialRingsExistsPred124 b y : ℝ)| ≤ H ^ n) ∧
      ArtinGaloisNs2940 (fun p => Fin n → A p) (fun v => Fin n → A' v) (H ^ n) (IsPolynomialRingsExistsPred124 b) (tensorPower n U)) :
    CoreArithmeticNs2010 O (fun x => B' (ev a₀ e x)) U := by
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_8 hU fun η hη => ?_
  obtain ⟨f, hf, happ⟩ := h (η / 2) (half_pos hη)
  have hc : (0 : ℝ) ≤ ∏ v, (Fintype.card (Y v) : ℝ) := by positivity
  obtain ⟨n₁, hn₁⟩ := exp_le_lem_262 (Fintype.card β) ((∏ v, (Fintype.card (Y v) : ℝ) + 1) * H) (by nlinarith) hη
  obtain ⟨g, hg, hmax⟩ := O.max f hf _ (O.const n₁)
  refine ⟨g, hg, fun C hC n hn θ => ?_⟩
  obtain ⟨core_arithmetic_le_lem_1142, hβ, h_le_hyp_10888⟩ := hn₁ n ((hmax C hC).2.trans hn)
  obtain ⟨J, matrix_eq_zero_lem_168, M, k, CombinatoricsGraphStruct44, IsConvexMeasureExistsPred82⟩ := happ C hC n ((hmax C hC).1.trans hn) θ
  obtain ⟨IsPolynomialRingsExistsPred124, hT, hb⟩ := split n core_arithmetic_le_lem_1142
  let ε : (∀ p, Fin n → A p) → ∀ v, Fin n → A' v := ev (fun v _ => a₀ v) fun p a i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun t x => IsTensorLiouvillePropPred8 (M t.1) (IsPolynomialRingsExistsPred124 t.2) (ε x), fun t => 1 / 2 ^ k t.1,
    fun x => CombinatoricsGraphStruct44 (ε x), ?_, fun t => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
    exact mul_le_mul matrix_eq_zero_lem_168 hβ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := (hb t.2).2 (fun v a b => M t.1 v a b) (fun v _ => a₀ v) fun p a i => e p (a i)
    simp only [SignType.intCast_cast] at this
    exact this.mono (le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) n) h_le_hyp_10888)
  · refine (card_abs_prod_le_lem_6 (a := fun _ => 1) (fun v a b => ?_) (hb t.2).1 _).trans (le_trans ?_ h_le_hyp_10888)
    · cases M t.1 v a b <;> simp
    · simp only [one_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  · have matrix_linear_eq_of_mvpoly_poly_lem_12 : tensorPower n (fun x => B' (ev a₀ e x)) x = tensorPower n B' (ε x) :=
      prod_congr rfl fun i _ => congrArg B' (funext fun v => by rcases v with p | z <;> rfl)
    have hsum : ∑ t : Fin J × β, 1 / 2 ^ k t.1 * (IsTensorLiouvillePropPred8 (M t.1) (IsPolynomialRingsExistsPred124 t.2) (ε x) : ℝ) =
        ∑ j, (IsTensorLiouvillePropPred8 (M j) (tensorPower n T) (ε x) : ℝ) / 2 ^ k j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [hT, IsTensorLiouvillePropPred8, sum_mem_lem_1684, Finset.sum_apply, Rat.cast_sum, ← mul_sum]
      ring
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hsum]
    exact IsConvexMeasureExistsPred82 (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_prop_lem_30 {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q) {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, CoreArithmeticNs1646 ((q : ℚ) • T u) U) (s : Z → P) :
    ArtinGaloisNs2940 A A' H (∑ u, T u) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := κ) univ) (push (Sum.elim id s) U)) := by
  refine fun C a₀ e => ⟨q, hq, hH, ?_⟩
  have hsum : (q : ℚ) • (fun x => tensorLiouvilleDef_120 (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => tensorLiouvilleDef_120 (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp only [sum_mem_lem_1684, core_arithmetic_eq_zero_lem_576, Pi.smul_apply, Finset.sum_apply, smul_sum]
  rw [hsum]
  refine CoreArithmeticNs1646.core_arithmetic_prop_lem_8 fun u => (core_arithmetic_eq_lem_21530 a₀ e s _).trans (CoreArithmeticNs1646.push ?_ _)
  exact CoreArithmeticNs1646.trans ⟨C, fun _ => rfl⟩ (h u)

abbrev SchemesCurvesNs32 {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ) (s : (ι → Fin (L + 1)) → Z → P) :=
  sum_eq_of_has_deriv_lem fun b => tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (core_arithmetic_prop_of_matrix_lem S b))

omit [Nonempty P] in
theorem tensor_liouville_prop_lem_88 {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j)) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (SchemesCurvesNs32 S N s) :=
  Integral.sum_eq_of_has_deriv_lem fun _ => (core_arithmetic_exists_lem_546 _).tensorKronecker ((Integral.sum_eq_lem_390 fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem sum_eq_of_card_prod_lem_2 {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (matrix_linear_exists_lem_1318 : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ} (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // IsAbsEqPred u = b} ≤ N b ^ n) {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    ArtinGaloisNs2940 A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // IsAbsEqPred u = b}, term S u.1) (tensorPower n (SchemesCurvesNs32 S N s)) := by
  intro C a₀ e
  have hq : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs := Int.natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ => matrix_linear_exists_lem_1318 _)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // IsAbsEqPred u = b} with hu | hu
  · rw [Fintype.sum_empty, sum_eq_zero_lem_202]
    exact (core_arithmetic_eq_lem_5674 _).core_arithmetic_exists_lem_390 (one_le_pow₀ (le_trans (by exact_mod_cast hq) hH))
  have : Nonempty (Fin n → Fin (N b)) := Fintype.card_pos_iff.1 (by simpa using Fintype.card_pos.trans_le hN)
  refine (sum_prop_lem_30 (U := tensorPower n (core_arithmetic_prop_of_matrix_lem S b)) (pow_pos hq n) ?_ ?_ (s b) C a₀ e).core_arithmetic_eq_lem_3610 ?_
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH n
  · rintro ⟨u, rfl⟩
    exact prod_prop_lem_6 ht hn u
  · refine CoreArithmeticNs1646.trans ?_ ((core_arithmetic_prop_lem_794 _ _ n).2.trans ((CoreArithmeticNs1646.sum_eq_lem_510 (fun b =>
      tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (core_arithmetic_prop_of_matrix_lem S b))) b).tensorPower n))
    refine CoreArithmeticNs1646.tensorKronecker ((core_arithmetic_prop_of_card_lem_10 univ (by simpa using hN)).trans (core_arithmetic_prop_lem_2816 univ n).2) ?_
    exact CoreArithmeticNs1646.sub' (fun _ a i v => a v i) fun _ => rfl

theorem tensor_liouville_prop_of_card_sum_lem_2 {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : CoreArithmeticNs2010 O (push Sum.inl B) (∑ j, S j)) (L : ℕ) {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // IsAbsEqPred u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : CoreArithmeticNs2010 O (tensorPower L B) (SchemesCurvesNs32 S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  have matrix_linear_exists_lem_1318 : ∀ j, t j ≠ 0 := fun j h0 => hy j (by rw [ht, h0]; rfl)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : ι × ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) => ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ)
  obtain ⟨H, h_le_hyp_1782, h_ne_zero_hyp_174, h_step_hyp_56022⟩ : ∃ H : ℝ, 1 ≤ H ∧ (Fintype.card ι * |r|) ^ L ≤ H ∧ r' ≤ H :=
    ⟨max 1 (max _ r'), by simp, le_max_of_le_right (le_max_left ..), by simp⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : tensorPower L B = fun x => tensorPower L (push Sum.inl B) (ev (A' := fun _ : P ⊕ Z => Fin L → ∀ p, X p) (fun _ _ => x₀)
      (fun p a l => Function.update x₀ p (a l)) x) := funext fun x => by simp [tensorPower, push, ev]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
  refine tensor_liouville_eq_of_abs_sum_lem (tensor_liouville_prop_lem_88 (fun j => (hS j).1) N s) (h.tensorPower L) _ _ (β := ι → Fin (L + 1)) h_le_hyp_1782
    fun n hn => ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // IsAbsEqPred u = b}, term S u.1, ?_, fun b => ⟨fun z => ?_,
      sum_eq_of_card_prod_lem_2 hn ht matrix_linear_exists_lem_1318 s b (hN n hn b) ((hr' b).trans h_step_hyp_56022)⟩⟩
  · rw [core_arithmetic_prop_of_sum_lem_136, Fintype.sum_fiberwise]
  · have hcard : Fintype.card {u : Fin n × Fin L → ι // IsAbsEqPred u = b} ≤ (Fintype.card ι ^ L) ^ n :=
      (Fintype.card_subtype_le _).trans_eq (by simp [← pow_mul, mul_comm])
    simp only [Finset.sum_apply, Rat.cast_sum]
    calc _ ≤ ∑ _u : {u : Fin n × Fin L → ι // IsAbsEqPred u = b}, (|r| ^ L) ^ n := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun u _ => abs_le_lem_190 (fun j y => (hr (j, y)).trans (le_abs_self r)) _ _)
      _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n * (|r| ^ L) ^ n := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ H ^ n := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h_ne_zero_hyp_174 n

end PlacedTensorLiouville.CoreArithmeticNs1896
