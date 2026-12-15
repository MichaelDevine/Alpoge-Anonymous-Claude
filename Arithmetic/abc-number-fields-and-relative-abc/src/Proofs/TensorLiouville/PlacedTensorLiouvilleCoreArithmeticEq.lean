module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSumLe8

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs414

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {O : TensorLiouvilleNs156} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 (hT : Integral T) (h : TensorRestricts S T) : CoreArithmeticNs2010 O S T := by
  obtain ⟨H, h⟩ := h.core_arithmetic_exists_lem_170
  have hH := zero_le_one.trans h.matrix_linear_le_lem_14
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_10 hT (H + sum_le_lem_8 S) fun η hη => (O.core_arithmetic_le_lem_5686 0).mono fun C _ n _ θ => ?_
  have h1 : H ^ n ≤ Real.exp ((H + sum_le_lem_8 S) * n) :=
    (exp_le_of_log_prime_lem hH n).trans (by gcongr; linarith [abs_le_lem_658 S])
  have h2 : sum_le_lem_8 (tensorPower n S) ≤ Real.exp ((H + sum_le_lem_8 S) * n) := (exp_card_le_lem_20 n S).trans (by gcongr; linarith)
  exact (((h.tensorPower n).mono h1).card_abs_sum_le_lem_20 (fun x => (abs_le_lem_2458 _ x).trans h2) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (by positivity)) le_rfl

protected theorem CoreArithmeticNs2010.trans (hU : Integral U) (h : CoreArithmeticNs2010 O S T) (h' : CoreArithmeticNs2010 O T U) : CoreArithmeticNs2010 O S U := by
  obtain ⟨r, hr, h'⟩ := h'.approx
  set b : ℝ := (Fintype.card (∀ v, Y v) : ℝ) with hb
  have polynomial_rings_eq_lem_496 : 0 ≤ b := Nat.cast_nonneg _
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_10 hU (b + r) fun η hη => ?_
  have hK : 1 ≤ 2 + η + b := by linarith
  refine (TensorLiouvilleNs156.CoreArithmeticNs3494.exp_le_lem_188 (TensorLiouvilleNs156.CoreArithmeticNs3494.core_arithmetic_eq_lem_264 (h _ (half_pos hη)) (h' _ (half_pos hη))) hK).mono ?_
  rintro C hC n ⟨h_le_hyp_2696, h, h'⟩ θ
  obtain ⟨J, matrix_eq_zero_lem_168, A, e, W, h⟩ := h θ
  have hN : (Fintype.card (∀ v, Fin n → Y v) : ℝ) ≤ Real.exp (b * n) := by
    rw [card_eq_lem_40, Nat.cast_pow]
    exact exp_le_of_log_prime_lem polynomial_rings_eq_lem_496 n
  have key := TensorLiouvilleNs44.polynomial_rings_eq_lem_4 (S' := fun j => IsTensorLiouvillePropPred8 (A j) (tensorPower n T)) (c := fun j => (2 ^ e j)⁻¹)
    (fun x => by simpa only [div_eq_inv_mul] using h x)
    fun j => (h' _).IsTensorLiouvillePropPred8 (A j) (Real.one_le_exp (by positivity)) hN (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  have hn : (1 : ℝ) ≤ n := (one_le_mul_of_one_le_of_one_le hK hC).trans h_le_hyp_2696
  have h_le_hyp_13048 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
  have val_fld_128 : η * n ≤ η * (C * n) := by gcongr
  have hb' : b * n ≤ b * (C * n) := by gcongr
  have h_lt_hyp_1032 : 0 ≤ η * n := by positivity
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · have h1 : J * (Real.exp (b * n) * Real.exp (-((2 + η + b) * C) * n)) ≤
        Real.exp (-((2 + η + b) * C * n - η / 2 * n - b * n)) := by
      refine (mul_le_mul_of_nonneg_right matrix_eq_zero_lem_168 (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    refine (add_le_add le_rfl h1).trans ?_
    rw [neg_mul, neg_mul]
    exact exp_le_lem_278 (by nlinarith) (by nlinarith)
  · refine (mul_le_mul_of_nonneg_right matrix_eq_zero_lem_168 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem CoreArithmeticNs2010.abs_eq_lem_10 (h : CoreArithmeticNs2010 O S T) (c : ℚ) : CoreArithmeticNs2010 O (c • S) T := by
  refine fun η hη => TensorLiouvilleNs156.CoreArithmeticNs3494.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, matrix_eq_zero_lem_168, A, e, W, h⟩ := hn (θ * c ^ n)
  refine ⟨J, matrix_eq_zero_lem_168, A, e, W, fun x => ?_⟩
  have : tensorPower n (c • S) x = c ^ n * tensorPower n S x := by simp [tensorPower, prod_mul_distrib]
  simpa only [this, Rat.cast_mul, Rat.cast_pow, mul_assoc] using h x

theorem CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 (hU : Integral U) (h : TensorRestricts S T) (h' : CoreArithmeticNs2010 O T U) : CoreArithmeticNs2010 O S U := by
  obtain ⟨q, hq, hT⟩ := core_arithmetic_lt_lem_66 T
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have h1 := TensorRestricts.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ hq'] at h1
  exact (CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 hT (h.trans h1)).trans hU (h'.abs_eq_lem_10 q)

theorem CoreArithmeticNs2010.tensor_liouville_eq_lem_550 (hU : Integral U) (h : CoreArithmeticNs2010 O S T) (h' : TensorRestricts T U) : CoreArithmeticNs2010 O S U :=
  h.trans hU (CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 hU h')

protected theorem CoreArithmeticNs2010.tensorKronecker (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : CoreArithmeticNs2010 O S T) :
    CoreArithmeticNs2010 O (tensorKronecker S U) (tensorKronecker T U) := by
  have hu := abs_le_lem_658 U
  refine fun η hη => (TensorLiouvilleNs156.CoreArithmeticNs3494.exp_le_lem_188 (h η hη) (K := 1 + sum_le_lem_8 U) (by linarith)).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  obtain ⟨J, matrix_eq_zero_lem_168, hA⟩ := hn θ
  have h1 := hA.tensorKronecker (hU.tensorPower n) fun z => (abs_le_lem_2458 _ z).trans (exp_card_le_lem_20 n U)
  refine ⟨J, matrix_eq_zero_lem_168, (h1.rename _ _ (core_arithmetic_eq_lem_1244 n S U) (core_arithmetic_eq_lem_1244 n T U)).mono ?_⟩
  have : sum_le_lem_8 U * n ≤ sum_le_lem_8 U * (C * n) := by gcongr; exact le_mul_of_one_le_left n.cast_nonneg hC
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

protected theorem CoreArithmeticNs2010.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : CoreArithmeticNs2010 O S T) :
    CoreArithmeticNs2010 O (push f S) (push f T) := by
  refine fun η hη => TensorLiouvilleNs156.CoreArithmeticNs3494.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, matrix_eq_zero_lem_168, hA⟩ := hn θ
  exact ⟨J, matrix_eq_zero_lem_168, (hA.push f).rename (fun _ z v i => z i v) (fun _ => Equiv.piComm _) (fun _ => rfl) fun _ => rfl⟩

protected theorem CoreArithmeticNs2010.tensorPower (h : CoreArithmeticNs2010 O S T) (k : ℕ) : CoreArithmeticNs2010 O (tensorPower k S) (tensorPower k T) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 (fun _ => ⟨1, by simp [tensorPower]⟩) (TensorRestricts.sub' (fun _ _ => Fin.elim0) fun _ => by simp [tensorPower])
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  refine fun η hη => (TensorLiouvilleNs156.CoreArithmeticNs3494.tensorLiouvilleDef_6 (h (η / k) (by positivity)) le_rfl).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  have hnk : (n : ℝ) ≤ (n * k : ℕ) := by
    push_cast
    exact le_mul_of_one_le_right n.cast_nonneg hk'
  obtain ⟨J, matrix_eq_zero_lem_168, hA⟩ := hn (n * k) (by rwa [one_mul]) θ
  refine ⟨J, matrix_eq_zero_lem_168.trans_eq ?_, (hA.rename _ _ (core_arithmetic_eq_lem_20848 n k S) (core_arithmetic_eq_lem_20848 n k T)).mono ?_⟩
  · congr 1
    push_cast
    field_simp
  · rw [Real.exp_le_exp, one_mul, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr

private theorem card_prop_lem_48 {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, TensorLiouvilleNs44 θ acc J H (tensorPower l (tensorPower m S)) T) (θ : ℝ) :
    TensorLiouvilleNs44 θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (tensorPower (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := core_arithmetic_exists_lem_1370 l m r S
  set a : (∀ v, Fin r → X v) → ∀ v, (Fin (l * m + r) → X v) → SignType :=
    fun x₀ v x => if x₀ v = g₀ v x then 1 else 0 with ha
  have key := TensorLiouvilleNs44.polynomial_rings_eq_lem_4 (θ := θ) (acc := 0) (S := tensorPower (l * m + r) S) (W := 0)
    (S' := fun x₀ x => (∏ v, (a x₀ v (x v) : ℚ)) * tensorPower l (tensorPower m S) fun v => g₁ v (x v))
    (c := fun x₀ => θ * tensorPower r S x₀) (fun x => ?_) fun x₀ => (h _).core_arithmetic_prop_lem_12 (a x₀) g₁ fun _ => rfl
  · simpa only [zero_add, card_eq_lem_40, Nat.cast_pow] using key
  · rw [Fintype.sum_eq_single fun v => g₀ v (x v)]
    · simp [ha, hg, mul_assoc]
    · intro x₀ hx
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Function.ne_iff.1 hx
      rw [prod_eq_zero (mem_univ v) (by simp [ha, core_arithmetic_eq_lem_15176])]
      simp

theorem CoreArithmeticNs2010.tensor_liouville_prop_of_exp_lem (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      CoreArithmeticNs2010 O (tensorPower m S) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) (tensorPower m T))) : CoreArithmeticNs2010 O S T := by
  have ht := abs_le_lem_658 T
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_10 hT (sum_le_lem_8 T) fun η hη => ?_
  have val_fld_128 : 0 < η / 3 := by positivity
  obtain ⟨m, J, hm, matrix_eq_zero_lem_168, h⟩ := h _ val_fld_128
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set N := (c + 1) ^ m with hN
  have val_fld_4070 : 0 ≤ N := by positivity
  refine ((TensorLiouvilleNs156.CoreArithmeticNs3494.tensorLiouvilleDef_6 (h _ val_fld_128) (K := 4 * m) (by linarith)).core_arithmetic_eq_lem_264
    ((O.core_arithmetic_le_lem_5686 N).core_arithmetic_eq_lem_264 (O.core_arithmetic_le_lem_5686 (N / (η / 3))))).mono ?_
  rintro C hC n ⟨⟨h_le_hyp_2696, h⟩, h_le_hyp_12796, h_step_hyp_34784⟩ θ
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  set n := l * m + r with hn
  have hn' : (n : ℝ) = l * m + r := by simp [hn]
  have hr' : (r : ℝ) ≤ m := Nat.cast_le.2 hr.le
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have h_lt_hyp_1426 : (m : ℝ) ≤ m * C := le_mul_of_one_le_right m.cast_nonneg hC
  have hnl : (n : ℝ) ≤ 2 * (l * m) := by linarith
  have hlm : (l : ℝ) ≤ l * m := le_mul_of_one_le_right l.cast_nonneg hm'
  have h_step_hyp_41694 : c ^ r ≤ N := (pow_le_pow_left₀ hc0 (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)
  have h_step_hyp_9594 : ∀ θ, TensorLiouvilleNs44 θ (Real.exp (-(4 * m * C) * l)) (Real.exp (η / 3 * n) * Real.exp (η / 3 * n))
      (Real.exp (sum_le_lem_8 T * n)) (tensorPower l (tensorPower m S)) (tensorPower n T) := fun θ => by
    obtain ⟨J', hJ', hA⟩ := h l (by linarith) θ
    have h1 : TensorLiouvilleNs62 θ _ J' (tensorPower l (tensorPower m S)) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin l → Fin J) univ) (tensorPower l (tensorPower m T))) :=
      hA.rename (fun _ x => x) (fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl) fun y => by
        simp only [core_arithmetic_eq_lem_1244, Equiv.apply_symm_apply, core_arithmetic_prop_lem_2364]
    have h2 : sum_le_lem_8 (tensorPower l (tensorPower m T)) ≤ Real.exp (sum_le_lem_8 T * (l * m : ℕ)) := by
      rw [exp_le_lem_192, exp_le_lem_192, ← pow_mul']
      exact exp_le_of_log_prime_lem ht _
    have h3 : CoreArithmeticNs2092 (sum_le_lem_8 T ^ r) (tensorPower l (tensorPower m T)) (tensorPower n T) := by
      simpa [hn] using (core_arithmetic_eq_lem_826 T l m).2.core_arithmetic_eq_lem_5864 (CoreArithmeticNs2092.core_arithmetic_prop_of_abs_lem_12 hT h0 (abs_le_lem_2458 T) (Nat.le_add_right _ r))
    refine ((h1.tensor_liouville_prop_lem_38 (Real.one_le_exp (by positivity)) h2).right h3).mono le_rfl ?_ ?_
    · refine mul_le_mul (hJ'.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) val_fld_128.le)))
        ?_ (by positivity) (by positivity)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      refine (pow_le_pow_left₀ J.cast_nonneg matrix_eq_zero_lem_168 l).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm]
      gcongr
      linarith
    · rw [hn', mul_add, Real.exp_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (exp_le_of_log_prime_lem ht r) (Real.exp_pos _).le
  refine (card_prop_lem_48 h_step_hyp_9594 θ).mono ?_ ?_ le_rfl
  · refine (mul_le_mul_of_nonneg_right (h_step_hyp_41694.trans (h_le_hyp_12796.trans (exp_le_lem_420 _))) (Real.exp_pos _).le).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 : C * n ≤ C * (2 * (l * m)) := by gcongr
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [div_le_iff₀' val_fld_128] at h_step_hyp_34784
    refine (mul_le_mul_of_nonneg_right (h_step_hyp_41694.trans (h_step_hyp_34784.trans (exp_le_lem_420 _))) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

theorem LogPlacedTensorCost.TensorLiouvilleNs16.le {P : Type} {F : LogPlacedTensorCost P} (hF : F.TensorLiouvilleNs16 O) (hT : Integral T) (h0 : T ≠ 0) (h : CoreArithmeticNs2010 O S T)
    (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) : F.val (core_arithmetic_eq_lem_4396 S y) ≤ F.val (core_arithmetic_eq_lem_4396 T y) := hF S T y hS hT hS0 h0 h

end PlacedTensorLiouville
