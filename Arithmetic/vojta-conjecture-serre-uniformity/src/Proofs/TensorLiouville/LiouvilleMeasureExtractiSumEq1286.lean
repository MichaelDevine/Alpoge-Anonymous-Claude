module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiLogExpCard

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem CoreArithmeticNs3752.sum_eq_lem_1286 (a : CoreArithmeticNs3752) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.IsCoreArithmeticEqPred1516 fun x => if ∑ v, g v (x v) = e then a.T x else 0).PolynomialRingsLemmasNs a := by
  classical
  let A (v : a.V) (x x' : ∀ v, a.X v) : Polynomial ℚ := if x v = x' v then Polynomial.X ^ g v (x v) else 0
  have hA (x x') : ∏ v, A v x x' = if x = x' then Polynomial.X ^ ∑ v, g v (x v) else 0 := by
    simp only [A, prod_ite_zero, prod_pow_eq_pow_sum, mem_univ, forall_true_left, funext_iff]
  refine ⟨{ Z := a.V, place := a.y, p := id, p' := id, hp := fun _ => rfl, hp' := fun _ => rfl, A := A
            loc := fun v _ _ _ _ h h' => by simp only [A, h v rfl, h' v rfl] }, e, fun x i hi => ?_,
    fun x x' _ hx => ?_⟩
  · change ∀ v, a.X v at x
    change (∑ x', (∏ v, A v x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then if ∑ v, g v (x v) = e then a.T x else 0 else 0
    simp only [hA, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      one_mul]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | rfl | omega
  · obtain rfl : x = x' := funext fun v => not_not.1 fun core_arithmetic_eq_lem_15176 => hx v (ite_eq_right core_arithmetic_eq_lem_15176)
    exact le_rfl

theorem tensor_liouville_le_of_norm_lem (hs : 0 ≤ s) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l, ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : PolynomialRingsNs1990 (core_arithmetic_eq_of_matrix_zmod_lem s t u k).y ≤ s + 4 * R := by
  have h₀ (p q : EuclideanPlaneR2) : dist (p + q) q = ‖p‖ := by simp
  have h₁ := convex_measure_le_lem_110 (core_arithmetic_eq_of_matrix_zmod_lem s t u k).y (Sum.elim (fun _ => !₂[0, s]) fun _ => 0) hR (by
    rintro (l | l)
    · exact (h₀ (t.d l) _).trans_le (ht l)
    · exact (dist_zero_right _).trans_le (hu l))
  have h₂ := convex_measure_le_lem_1976 (Sum.elim (fun _ : t.L => (!₂[0, s] : EuclideanPlaneR2)) fun _ : u.L => 0) ![!₂[0, s], 0] (by
    rintro (l | l)
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩])
  have h₃ : dist (!₂[0, s] : EuclideanPlaneR2) 0 = s := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [convex_measure_eq_lem_4960, h₃] at h₂
  exact h₁.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right Real.pi_le_four hR))

omit [Fintype A] in
theorem TensorLiouvilleTellNs.matrix_norm_abs_le_lem_2 {a : ι → TensorLiouvilleTellNs A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(core_arithmetic_eq_lem_17920 a).d o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  exacts [norm_zero.trans_le hR, h i l]

variable (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A)

theorem tensor_liouville_eq_of_matrix_lem_40 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (poly_exists_lem_16 s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (poly_exists_lem_16 s b a fun _ _ => 1).T z := by
  refine Eq.symm ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans (sum_congr rfl fun α _ => ?_)))
  by_cases hβ : z (.inl none) = β.1
  · by_cases hα : z (.inr none) = α.1
    · rw [hβ, hα, ← mul_assoc, ← mul_assoc, mul_ite, mul_one, mul_zero]
    · have h := TensorLiouvilleTellNs.core_arithmetic_eq_zero_lem_554 (a := a) (z := fun l => z (.inr l)) hα
      exact (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h)).trans (mul_eq_zero_of_right _ h).symm
  · have h (c : ℚ) : c * _ * (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).T α (fun l => z (.inr l)) = 0 := mul_eq_zero_of_left
      (mul_eq_zero_of_right _ (TensorLiouvilleTellNs.core_arithmetic_eq_zero_lem_554 (a := b) (z := fun l => z (.inl l)) hβ)) _
    exact (mul_eq_zero_of_right _ (h _)).trans (h _).symm

theorem tensor_liouville_eq_of_matrix_lem_52 (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (poly_exists_lem_16 s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (poly_exists_lem_16 s b a fun _ _ => 1).T z = T z) :
    poly_exists_lem_16 s b a m' = (poly_exists_lem_16 s b a m).IsCoreArithmeticEqPred1516 T :=
  congrArg (poly_exists_lem_16 s b a m).IsCoreArithmeticEqPred1516 (funext fun z => (tensor_liouville_eq_of_matrix_lem_40 b a s m' z).trans (h z))

theorem log_card_eq_of_matrix_lem_2 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (poly_exists_lem_16 s b a m).witt_subspace_eq_lem_40 z =
    (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b).witt_subspace_eq_lem_40 (fun l => z (.inl l)) + (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).witt_subspace_eq_lem_40 (fun l => z (.inr l)) - s * Real.log (Fintype.card A) :=
  (CoreArithmeticNs3752.core_arithmetic_eq_lem_6570 ..).trans ((congrArg (· + _) (core_arithmetic_eq_lem_524 ..)).trans (sub_eq_add_neg ..).symm)

theorem matrix_norm_sum_eq_zero_lem : (poly_exists_lem_16 s b a 0).ex F G = 0 :=
  CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (funext fun z => (tensor_liouville_eq_of_matrix_lem_40 b a s 0 z).trans (zero_mul _))

theorem sum_le_of_matrix_norm_lem_2 (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (poly_exists_lem_16 s b a (∑ j, m j)).ex F G ≤ ∑ j, (poly_exists_lem_16 s b a (m j)).ex F G := by
  have hV : PolynomialRingsNs1990 (poly_exists_lem_16 s b a 0).y ≤ G :=
    (tensor_liouville_le_of_norm_lem hs _ _ (fun _ _ => 0) hR (TensorLiouvilleTellNs.matrix_norm_abs_le_lem_2 hR hb) (TensorLiouvilleTellNs.matrix_norm_abs_le_lem_2 hR ha)).trans hG
  refine le_trans (le_of_eq (congrArg (CoreArithmeticNs3752.ex F G) (tensor_liouville_eq_of_matrix_lem_52 b a s 0 _ _ fun z => ?_)))
    (CoreArithmeticNs3752.matrix_sum_prod_eq_lem F (poly_exists_lem_16 s b a 0) (fun j => (poly_exists_lem_16 s b a (m j)).T) h0 hV)
  refine (congrArg (· * _) (Matrix.sum_apply ..)).trans ((sum_mul ..).trans (Eq.symm ?_))
  exact (Finset.sum_apply ..).trans (sum_congr rfl fun j _ => tensor_liouville_eq_of_matrix_lem_40 b a s (m j) z)

theorem sum_le_of_matrix_lem_54 [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (poly_exists_lem_16 s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (poly_exists_lem_16 s b a m).ex F s := by
  obtain rfl : dec = fun μ μ' => Classical.propDecidable (μ = μ') := Subsingleton.elim ..
  classical
  let c : ∀ v, (poly_exists_lem_16 s b a m).X v → M :=
    Sum.rec (Option.rec ρ fun _ _ => default) (Option.rec γ fun _ _ => default)
  let S : Finset (poly_exists_lem_16 s b a m).V := {.inl none, .inr none}
  have hc : (poly_exists_lem_16 s b a m).IsCombinatoricsGraphNeZeroPred6 S c := fun z hz => by
    have e := h _ _ (left_ne_zero_of_mul ((tensor_liouville_eq_of_matrix_lem_40 b a s m z).symm.trans_ne hz))
    have core_arithmetic_eq_lem_15176 : ∀ v ∈ S, c v (z v) = ρ (z (.inl none)) := fun v core_arithmetic_eq_lem_15176 => by
      rcases mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
      · rfl
      · obtain rfl := mem_singleton.1 core_arithmetic_eq_lem_15176
        exact e.symm
    exact fun u hu v hv' => (core_arithmetic_eq_lem_15176 u hu).trans (core_arithmetic_eq_lem_15176 v hv').symm
  have hV : s ≤ PolynomialRingsNs1990 fun v : S => (poly_exists_lem_16 s b a m).y v := by
    have h₁ := convex_measure_le_lem_1976 ![(0 : EuclideanPlaneR2) + !₂[0, s], 0] (fun v : S => (poly_exists_lem_16 s b a m).y v) fun j => by
      refine subset_convexHull ℝ _ ?_
      fin_cases j
      exacts [⟨⟨.inl none, mem_insert_self ..⟩, rfl⟩, ⟨⟨.inr none, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩]
    rw [convex_measure_eq_lem_4960] at h₁
    refine le_trans (le_of_eq ?_) h₁
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs.le]
  refine le_trans (le_of_eq (sum_congr rfl fun μ _ => congrArg (CoreArithmeticNs3752.ex F s) ?_))
    (CoreArithmeticNs3752.sum_le_lem_1292 F (poly_exists_lem_16 s b a m) S c hc (mem_insert_self ..) hs hV)
  refine tensor_liouville_eq_of_matrix_lem_52 b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr Iff.rfl (tensor_liouville_eq_of_matrix_lem_40 b a s m z).symm (zero_mul _))

theorem tensor_liouville_le_of_matrix_lem_10 (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (hG : 0 < G) : (poly_exists_lem_16 s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (poly_exists_lem_16 s b a m).ex F G := by
  let g : ∀ v, (poly_exists_lem_16 s b a m).X v → ℕ := Sum.rec (Option.rec ρ fun _ _ => 0) (Option.rec γ fun _ _ => 0)
  have hg (z : ∀ v, (poly_exists_lem_16 s b a m).X v) : ∑ v, g v (z v) = ρ (z (.inl none)) + γ (z (.inr none)) :=
    (Fintype.sum_sum_type fun v => g v (z v)).trans (congrArg₂ (· + ·)
      ((Fintype.sum_option fun v => g (.inl v) (z (.inl v))).trans ((congrArg _ sum_const_zero).trans (add_zero _)))
      ((Fintype.sum_option fun v => g (.inr v) (z (.inr v))).trans ((congrArg _ sum_const_zero).trans (add_zero _))))
  refine le_trans (le_of_eq (congrArg (CoreArithmeticNs3752.ex F G) ?_)) ((CoreArithmeticNs3752.sum_eq_lem_1286 (poly_exists_lem_16 s b a m) g e fun z hz =>
    (h _ _ (left_ne_zero_of_mul ((tensor_liouville_eq_of_matrix_lem_40 b a s m z).symm.trans_ne hz))).trans (hg z).ge).combinatorics_graph_le_lem_722 F hG)
  refine tensor_liouville_eq_of_matrix_lem_52 b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr (iff_of_eq (congrArg (· = e) (hg z).symm)) (tensor_liouville_eq_of_matrix_lem_40 b a s m z).symm (zero_mul _))

omit [Fintype A] in
theorem TensorLiouvilleTellNs.core_arithmetic_eq_lem_11602 (c : ℝ) (z) : (core_arithmetic_eq_lem_17920 fun i => (a i).up c).witt_subspace_eq_lem_40 z = (core_arithmetic_eq_lem_17920 a).witt_subspace_eq_lem_40 z + c := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (core_arithmetic_eq_lem_17920 fun i => (a i).up c).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + c) ((add_zero _).trans (Fintype.sum_option fun o => (core_arithmetic_eq_lem_17920 a).wt o (z o)))).trans ?_
  exact add_right_comm ..

theorem exp_eq_of_matrix_lem_6 (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (poly_exists_lem_16 s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (poly_exists_lem_16 s b a m).ex F G := by
  refine Eq.trans (CoreArithmeticNs3752.core_arithmetic_eq_lem_8274 F G ((poly_exists_lem_16 s b a m).up (c + c'))
    (poly_exists_lem_16 s (fun k => (b k).up c) (fun i => (a i).up c') m).wt (poly_exists_lem_16 s b a m).polynomial_rings_lt_lem_158 fun z => ?_) (CoreArithmeticNs3752.exp_eq_zero_lem F _ _)
  have key {x y x' y' w : ℝ} (h : x' = x + c) (h' : y' = y + c') : x' + y' - w = x + y - w + (c + c') := by linarith
  exact (log_card_eq_of_matrix_lem_2 (fun k => (b k).up c) (fun i => (a i).up c') s m z).trans
    ((key (TensorLiouvilleTellNs.core_arithmetic_eq_lem_11602 b c _) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_11602 a c' _)).trans
      ((CoreArithmeticNs3752.core_arithmetic_eq_lem_6570 ..).trans (congrArg (· + (c + c')) (log_card_eq_of_matrix_lem_2 b a s m z))).symm)

theorem tensor_liouville_prop_of_matrix_lem (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (poly_exists_lem_16 s b a m).TensorLiouvilleNs146 (poly_exists_lem_16 s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  refine CoreArithmeticNs3752.TensorLiouvilleNs146.up (CoreArithmeticNs3752.TensorLiouvilleNs146.trans ?_ (core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.core_arithmetic_eq_lem_3086 b f) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_3086 a e) _).IsAbsExistsPred156) _
  rw [core_arithmetic_eq_of_sum_lem_50 s _ _ _ _ fun g => ?_]
  · exact CoreArithmeticNs3752.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _
  · exact Fintype.sum_equiv (f.prodCongr (Equiv.refl A)) _ _ fun β =>
      Fintype.sum_equiv (e.prodCongr (Equiv.refl A)) _ _ fun α => rfl

theorem tensor_liouville_eq_of_matrix_lem_10 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (poly_exists_lem_16 s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (poly_exists_lem_16 s b a m).ex F G := by
  refine CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G ?_ (tensor_liouville_prop_of_matrix_lem b a m e f)
  simpa [Function.comp_assoc] using tensor_liouville_prop_of_matrix_lem (s := s) (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm

theorem log_exp_le_of_matrix_norm_lem (a' : ι' → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').TensorLiouvilleNs146 (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (poly_exists_lem_16 s b a' (m * q)).ex F G ≤
      (poly_exists_lem_16 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  rw [poly_exists_lem_16, poly_exists_lem_16, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (log_exp_le_of_norm_lem_2 F s _ a a' q h _ hR ha hG))
    (Real.exp_pos _).le
  refine congrArg (fun k => (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a') k).ex F G) (funext₂ fun β α => ?_)
  split_ifs <;> simp [Matrix.mul_apply]

theorem log_exp_le_of_matrix_norm_lem_4 (b' : κ' → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').TensorLiouvilleNs146 (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG : 0 < G) :
    (poly_exists_lem_16 s b' a (p * m)).ex F G ≤
      (poly_exists_lem_16 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  rw [poly_exists_lem_16, poly_exists_lem_16, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, mul_assoc, core_arithmetic_eq_lem_21428, core_arithmetic_eq_lem_21428 F G s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (log_exp_le_of_norm_lem_2 F (-s) _ b b' (fun k k' => p k' k) (fun k k' => h k' k) _ hR hb hG)) (Real.exp_pos _).le
  refine congrArg (fun k => (core_arithmetic_eq_of_matrix_zmod_lem (-s) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b') k).ex F G) (funext₂ fun α β => ?_)
  split_ifs <;> simp [Matrix.mul_apply, mul_comm]

open Classical in
private theorem matrix_log_card_eq_lem (k : κ) (i : ι) (c : ℚ) : poly_exists_lem_16 s b a (Matrix.single k i c) =
    (core_arithmetic_eq_of_matrix_zmod_lem s ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b).tensorLiouvilleDef_10 (Prod.mk k)) ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_10 (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  refine congrArg (CoreArithmeticNs3752.up · _) (core_arithmetic_eq_of_sum_lem_50 s _ _ _ _ fun f => ?_).symm
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and, eq_comm]

open Classical in
theorem matrix_eq_lem_1634 (k : κ) (i : ι) (c : ℚ) : (poly_exists_lem_16 s b a (Matrix.single k i c)).TensorLiouvilleNs146 (mvpoly_poly_eq_lem_28 s (b k) (a i)) :=
  matrix_log_card_eq_lem b a k i c ▸ ((core_arithmetic_eq_lem_1312 ..).trans
    (core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.core_arithmetic_eq_lem_1826 b k) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_1826 a i) _).IsAbsExistsPred156).up _

open Classical in
theorem matrix_norm_sum_le_lem_6 (k : κ) (i : ι) : (mvpoly_poly_eq_lem_28 s (b k) (a i)).TensorLiouvilleNs146 (poly_exists_lem_16 s b a (Matrix.single k i 1)) := by
  rw [matrix_log_card_eq_lem]
  simp only [one_mul]
  exact (core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.core_arithmetic_eq_lem_16130 b k) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_16130 a i) _).IsAbsExistsPred156.up _

theorem sum_le_of_matrix_norm_lem_6 (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (poly_exists_lem_16 s b a m).ex F G ≤ ∑ k, ∑ i, (mvpoly_poly_eq_lem_28 s (b k) (a i)).ex F G := by
  classical
  have h := sum_le_of_matrix_norm_lem_2 F b a hs (fun p : κ × ι => Matrix.single p.1 p.2 (m p.1 p.2)) hR hb ha hG h0
  simp only [Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single] at h
  refine h.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  convert (matrix_eq_lem_1634 b a k i (m k i)).combinatorics_graph_le_lem_722 F h0

theorem exp_eq_lem_140 (t u : TensorLiouvilleTellNs A) (c c' : ℝ) :
    (mvpoly_poly_eq_lem_28 s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (mvpoly_poly_eq_lem_28 s t u).ex F G := by
  rw [mvpoly_poly_eq_lem_28, mvpoly_poly_eq_lem_28, core_arithmetic_eq_lem_10072, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, mul_left_comm]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
