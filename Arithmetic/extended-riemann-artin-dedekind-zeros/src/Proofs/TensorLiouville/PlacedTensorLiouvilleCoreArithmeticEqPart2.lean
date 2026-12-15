module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSumLe8Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs414

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

variable {O : TensorLiouvilleNs156} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 (hT : Integral T) (h : TensorRestricts S T) : CoreArithmeticNs2010 O S T := by
  obtain ⟨H, hH⟩ := h.core_arithmetic_exists_lem_170
  have := hH.matrix_linear_le_lem_14
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_10 hT (H + sum_le_lem_8 S) fun η hη =>
    (TensorLiouvilleNs156.core_arithmetic_le_lem_5686 O 0).mono fun C _ n hn θ => ?_
  have := abs_le_lem_658 S
  refine (((hH.tensorPower n).mono ((exp_le_of_log_prime_lem (by linarith) n).trans
    (Real.exp_le_exp.2 (by nlinarith)))).card_abs_sum_le_lem_20 (fun x => ?_) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (mul_nonneg hη.le hn)) le_rfl
  exact (abs_le_lem_2458 _ x).trans ((exp_card_le_lem_20 n S).trans (Real.exp_le_exp.2 (by nlinarith)))

protected theorem CoreArithmeticNs2010.trans (hU : Integral U) (h : CoreArithmeticNs2010 O S T) (h' : CoreArithmeticNs2010 O T U) : CoreArithmeticNs2010 O S U := by
  obtain ⟨r, -, h'⟩ := h'.approx
  set b := (Fintype.card (∀ v, Y v) : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_10 hU (b + r) fun η hη => ?_
  set K := 2 + η + b with h_step_hyp_15468
  have hK : (1 : ℝ) ≤ K := by linarith
  refine ((TensorLiouvilleNs156.CoreArithmeticNs3494.exp_le_lem_188 (h _ (half_pos hη)) hK).core_arithmetic_eq_lem_264
    (TensorLiouvilleNs156.CoreArithmeticNs3494.exp_le_lem_188 (h' _ (half_pos hη)) hK)).mono fun C hC n ⟨⟨h_ideal_norm_ideal_ne_zero_hyp_6, hA⟩, _, hB⟩ θ => ?_
  obtain ⟨J, matrix_eq_zero_lem_168, A, e, W, hW⟩ := hA θ
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have key := TensorLiouvilleNs44.polynomial_rings_eq_lem_4 (θ := θ) (S := tensorPower n S) (c := fun j => ((2 : ℝ) ^ e j)⁻¹)
    (S' := fun j => IsTensorLiouvillePropPred8 (A j) (tensorPower n T)) (W := W)
    (fun x => by simpa only [div_eq_inv_mul] using hW x) fun j =>
    (hB (2 ^ e j)⁻¹).IsTensorLiouvillePropPred8 (A j) (Real.one_le_exp (mul_nonneg hb n.cast_nonneg))
      (by rw [card_eq_lem_40, Nat.cast_pow]; exact exp_le_of_log_prime_lem hb n) (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  refine key.mono ?_ ((mul_le_mul_of_nonneg_right matrix_eq_zero_lem_168 (Real.exp_pos _).le).trans_eq ?_)
    (by rw [← Real.exp_add, add_mul])
  · have core_arithmetic_ne_zero_lem_70 : (η + b) * n ≤ (η + b) * (C * n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hC) (by linarith)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right matrix_eq_zero_lem_168 (by positivity))).trans ?_
    simp only [← Real.exp_add, neg_mul]
    convert exp_le_lem_278 (a := K * C * n) (a' := K * C * n - η / 2 * n - b * n) (b := C * n)
      (by nlinarith) (by nlinarith) using 3
    ring
  · rw [← Real.exp_add]; congr 1; ring

theorem CoreArithmeticNs2010.abs_eq_lem_10 (h : CoreArithmeticNs2010 O S T) (c : ℚ) : CoreArithmeticNs2010 O (c • S) T := by
  intro η hη
  obtain ⟨n₀, hn₀, h⟩ := h η hη
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨J, matrix_eq_zero_lem_168, A, e, W, hW⟩ := h C hC n hn (θ * c ^ n)
  refine ⟨J, matrix_eq_zero_lem_168, A, e, W, fun x => ?_⟩
  have hx : (tensorPower n (c • S) x : ℝ) = (c : ℝ) ^ n * tensorPower n S x := by
    simp [tensorPower, Finset.prod_mul_distrib]
  rw [hx, ← mul_assoc]
  exact hW x

theorem CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 (hU : Integral U) (h : TensorRestricts S T) (h' : CoreArithmeticNs2010 O T U) : CoreArithmeticNs2010 O S U := by
  obtain ⟨q, hq, h_step_hyp_43328⟩ := core_arithmetic_lt_lem_66 T
  have hT := TensorRestricts.smul ((q : ℚ)⁻¹) ((q : ℚ) • T)
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.2 hq.ne')] at hT
  exact (CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 h_step_hyp_43328 (h.trans hT)).trans hU (h'.abs_eq_lem_10 q)

theorem CoreArithmeticNs2010.tensor_liouville_eq_lem_550 (hU : Integral U) (h : CoreArithmeticNs2010 O S T) (h' : TensorRestricts T U) : CoreArithmeticNs2010 O S U := by
  exact h.trans hU (CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 hU h')

protected theorem CoreArithmeticNs2010.tensorKronecker (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : CoreArithmeticNs2010 O S T) :
    CoreArithmeticNs2010 O (tensorKronecker S U) (tensorKronecker T U) := by
  intro η hη
  refine (TensorLiouvilleNs156.CoreArithmeticNs3494.exp_le_lem_188 (h η hη) (le_add_of_nonneg_right (abs_le_lem_658 U))).mono
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, matrix_eq_zero_lem_168, hA⟩ := hA θ
  refine ⟨J, matrix_eq_zero_lem_168, ((hA.tensorKronecker (hU.tensorPower n) fun z => (abs_le_lem_2458 _ z).trans (exp_card_le_lem_20 n U)).rename
    (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    (core_arithmetic_eq_lem_1244 n S U) (core_arithmetic_eq_lem_1244 n T U)).mono ?_⟩
  rw [← Real.exp_add]
  have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left n.cast_nonneg hC) (abs_le_lem_658 U)
  exact Real.exp_le_exp.2 (by nlinarith)

protected theorem CoreArithmeticNs2010.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : CoreArithmeticNs2010 O S T) :
    CoreArithmeticNs2010 O (push f S) (push f T) := by
  intro η hη
  refine TensorLiouvilleNs156.CoreArithmeticNs3494.mono (h η hη) fun C _ n hA θ => ?_
  obtain ⟨J, matrix_eq_zero_lem_168, hA⟩ := hA θ
  exact ⟨J, matrix_eq_zero_lem_168, (hA.push f).rename (fun _ => Equiv.piComm fun (_ : Fin n) v => X v)
    (fun _ => Equiv.piComm fun (_ : Fin n) v => Y v) (fun _ => rfl) fun _ => rfl⟩

protected theorem CoreArithmeticNs2010.tensorPower (h : CoreArithmeticNs2010 O S T) (k : ℕ) : CoreArithmeticNs2010 O (tensorPower k S) (tensorPower k T) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 (fun x => ⟨1, by simp [tensorPower]⟩) ⟨fun _ _ _ => 1, fun x => by simp [tensorLiouvilleDef_120, tensorPower]⟩
  intro η hη
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine TensorLiouvilleNs156.CoreArithmeticNs3494.mono (TensorLiouvilleNs156.CoreArithmeticNs3494.tensorLiouvilleDef_6 (h (η / k) (div_pos hη (by linarith))) le_rfl)
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, matrix_eq_zero_lem_168, hA⟩ := hA (n * k) (by push_cast; nlinarith) θ
  refine ⟨J, matrix_eq_zero_lem_168.trans_eq (by rw [Nat.cast_mul]; congr 1; field_simp), (hA.rename
    (fun _ => disjointDef n k _) (fun _ => disjointDef n k _) (core_arithmetic_eq_lem_20848 n k S)
    (core_arithmetic_eq_lem_20848 n k T)).mono ?_⟩
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left schemes_curves_mem_lem_272 (mul_nonneg (zero_le_one.trans hC) n.cast_nonneg)]

private theorem card_prop_lem_48 {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, TensorLiouvilleNs44 θ acc J H (tensorPower l (tensorPower m S)) T) (θ : ℝ) :
    TensorLiouvilleNs44 θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (tensorPower (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := core_arithmetic_exists_lem_1370 l m r S
  refine (TensorLiouvilleNs44.polynomial_rings_eq_lem_4 (W := 0) (acc := 0)
    (c := fun k : ∀ v, Fin r → X v => θ * tensorPower r S k)
    (S' := fun k x => (∏ v, ((if k v = g₀ v (x v) then 1 else 0 : SignType) : ℚ)) *
      tensorPower l (tensorPower m S) fun v => g₁ v (x v))
    (fun x => by
      rw [hg x, Fintype.sum_eq_single (fun v => g₀ v (x v))]
      · simp [mul_assoc]
      · intro k hk
        have : ¬ ∀ v, k v = g₀ v (x v) := fun h => hk (funext h)
        simp [apply_ite (fun s : SignType => (s : ℚ)), Fintype.prod_boole, this])
    fun k => (h (θ * tensorPower r S k)).core_arithmetic_prop_lem_12 (fun v y => if k v = g₀ v y then 1 else 0) g₁ fun _ => rfl).mono
    (by rw [card_eq_lem_40, Nat.cast_pow, zero_add]) (by rw [card_eq_lem_40, Nat.cast_pow]) le_rfl

theorem CoreArithmeticNs2010.tensor_liouville_prop_of_exp_lem (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      CoreArithmeticNs2010 O (tensorPower m S) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) (tensorPower m T))) : CoreArithmeticNs2010 O S T := by
  have val_fld_1682 : 1 ≤ sum_le_lem_8 T := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    obtain ⟨k, hk⟩ := hT y
    refine (abs_le_lem_2458 T y).trans' ?_
    rw [hk] at hy ⊢
    exact_mod_cast Int.one_le_abs (by rintro rfl; simp at hy)
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_10 hT (sum_le_lem_8 T) fun η hη => ?_
  have h_lt_hyp_828 : 0 < η / 3 := by linarith
  obtain ⟨m, J₀, hm, hJ₀, hle⟩ := h _ h_lt_hyp_828
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set c := (Fintype.card (∀ v, X v) : ℝ)
  refine (((TensorLiouvilleNs156.CoreArithmeticNs3494.tensorLiouvilleDef_6 (hle _ h_lt_hyp_828) (by linarith : (1 : ℝ) ≤ 4 * m)).core_arithmetic_eq_lem_264
    (TensorLiouvilleNs156.core_arithmetic_le_lem_5686 O ((c + 1) ^ m))).core_arithmetic_eq_lem_264 (TensorLiouvilleNs156.core_arithmetic_le_lem_5686 O ((c + 1) ^ m / (η / 3)))).mono
    fun C hC n ⟨⟨⟨h_ideal_norm_ideal_ne_zero_hyp_6, hA⟩, hN1⟩, hN2⟩ θ => ?_
  obtain ⟨l, r, hn, hr⟩ : ∃ l r, l * m + r = n ∧ r < m :=
    ⟨_, _, Nat.div_add_mod' n m, Nat.mod_lt n hm⟩
  have hnn : (n : ℝ) = l * m + r := by rw [← hn]; push_cast; ring
  rw [hnn] at h_ideal_norm_ideal_ne_zero_hyp_6 hN1 hN2
  have hrR : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
  have hl : (1 : ℝ) ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp at h_ideal_norm_ideal_ne_zero_hyp_6; nlinarith
    · exact_mod_cast hl
  have hlm : (l : ℝ) * m + r ≤ 2 * l * m := by nlinarith
  have h_le_hyp_6712 : (0 : ℝ) ≤ l * m := by positivity
  have core_arithmetic_eq_lem_17920 : ∀ θ, TensorLiouvilleNs44 θ (Real.exp (-(4 * m * C) * l))
      (Real.exp (η / 3 * n) * Real.exp (η / 3 * n)) (Real.exp (sum_le_lem_8 T * n)) (tensorPower l (tensorPower m S))
      (tensorPower n T) := fun θ => by
    obtain ⟨J₁, hJ₁, hB⟩ := hA l (by rw [hnn]; nlinarith) θ
    have hB' := hB.rename (T' := tensorKronecker (tensorPower l (core_arithmetic_prop_lem_1934 (A := Fin J₀) univ)) (tensorPower l (tensorPower m T)))
      (fun _ => id)
      (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
      fun y => by simp only [core_arithmetic_eq_lem_1244, Equiv.apply_symm_apply]
    rw [core_arithmetic_prop_lem_2364] at hB'
    have hH : 1 ≤ sum_le_lem_8 (tensorPower l (tensorPower m T)) := by
      rw [exp_le_lem_192, exp_le_lem_192]; exact one_le_pow₀ (one_le_pow₀ val_fld_1682)
    refine ((hB'.tensor_liouville_prop_lem_38 hH le_rfl).right ((core_arithmetic_eq_lem_826 T l m).2.core_arithmetic_eq_lem_5864
      (CoreArithmeticNs2092.core_arithmetic_prop_of_abs_lem_12 hT h0 (abs_le_lem_2458 T) (Nat.le.intro hn)))).mono le_rfl ?_ ?_
    · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      refine mul_le_mul (hJ₁.trans (Real.exp_le_exp.2 (by
        rw [hnn]; exact mul_le_mul_of_nonneg_left (by nlinarith) h_lt_hyp_828.le)))
        ((pow_le_pow_left₀ J₀.cast_nonneg hJ₀ l).trans ?_) (by positivity) (by positivity)
      rw [← Real.exp_nat_mul, hnn]
      exact Real.exp_le_exp.2 (by nlinarith)
    · rw [exp_le_lem_192, exp_le_lem_192, ← pow_mul, ← pow_add, mul_comm m l, Nat.add_sub_of_le (Nat.le.intro hn)]
      exact exp_le_of_log_prime_lem (abs_le_lem_658 T) n
  subst hn
  have h_step_hyp_41694 : c ^ r ≤ (c + 1) ^ m :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) r).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
  have hN : (c + 1) ^ m ≤ η / 3 * ((l * m + r : ℕ) : ℝ) :=
    ((div_le_iff₀ h_lt_hyp_828).1 hN2).trans_eq (by rw [hnn]; ring)
  refine (card_prop_lem_48 core_arithmetic_eq_lem_17920 θ).mono ?_ ((mul_le_mul_of_nonneg_right (h_step_hyp_41694.trans
    (hN.trans (exp_le_lem_420 _))) (by positivity)).trans_eq ?_) le_rfl
  · refine (mul_le_mul_of_nonneg_right (h_step_hyp_41694.trans (hN1.trans (exp_le_lem_420 _)))
      (Real.exp_pos _).le).trans ?_
    have := mul_le_mul_of_nonneg_left hlm (by linarith : (0 : ℝ) ≤ 1 + C)
    rw [← Real.exp_add, hnn]
    exact Real.exp_le_exp.2 (by nlinarith [le_mul_of_one_le_left h_le_hyp_6712 hC])
  · rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem LogPlacedTensorCost.TensorLiouvilleNs16.le {P : Type} {F : LogPlacedTensorCost P} (hF : F.TensorLiouvilleNs16 O) (hT : Integral T) (h0 : T ≠ 0)
    (h : CoreArithmeticNs2010 O S T) (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 S y) ≤ F.val (core_arithmetic_eq_lem_4396 T y) := by
  exact hF S T y hS hT hS0 h0 h

end PlacedTensorLiouville
