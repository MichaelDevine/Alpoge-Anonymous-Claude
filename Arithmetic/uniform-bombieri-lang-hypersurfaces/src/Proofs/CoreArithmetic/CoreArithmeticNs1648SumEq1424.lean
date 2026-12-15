module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004
public import Proofs.CoreArithmetic.CoreArithmeticNs558ExpLe170
public import Proofs.CoreArithmetic.CoreArithmeticNs974CoreArithmeticNe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P] (F : Flat) (s G : ℝ)

private theorem sum_eq_lem_1424 (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (t' : TensorLiouvilleTellNs B') (u' : TensorLiouvilleTellNs A') (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (core_arithmetic_eq_of_matrix_zmod_lem s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) * u'.T α fun l => z (.inr (.inr l)) := by
  refine Eq.symm ((sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun β _ => ?_)))
  refine (sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun α _ => ?_))
  exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (mul_mul_mul_comm ..))

private theorem core_arithmetic_eq_lem_17232 (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (t' : TensorLiouvilleTellNs B') (u' : TensorLiouvilleTellNs A') (K) (z) :
    (core_arithmetic_eq_of_matrix_zmod_lem s (t.mul t') (u.mul u') K).witt_subspace_eq_lem_40 z =
      (t.witt_subspace_eq_lem_40 (fun l => z (.inl (.inl l))) + u.witt_subspace_eq_lem_40 fun l => z (.inr (.inl l))) +
        (t'.witt_subspace_eq_lem_40 (fun l => z (.inl (.inr l))) + u'.witt_subspace_eq_lem_40 fun l => z (.inr (.inr l))) :=
  (core_arithmetic_eq_lem_524 ..).trans ((congrArg₂ (· + ·) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_25208 ..) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_25208 ..)).trans (add_add_add_comm ..))

private theorem core_arithmetic_eq_lem_10618 (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (t' : TensorLiouvilleTellNs B') (u' : TensorLiouvilleTellNs A') (k k') (z) :
    ((core_arithmetic_eq_of_matrix_zmod_lem s t u k).mul (core_arithmetic_eq_of_matrix_zmod_lem s t' u' k')).witt_subspace_eq_lem_40 z =
      (t.witt_subspace_eq_lem_40 (fun l => z (.inl (.inl l))) + u.witt_subspace_eq_lem_40 fun l => z (.inl (.inr l))) +
        (t'.witt_subspace_eq_lem_40 (fun l => z (.inr (.inl l))) + u'.witt_subspace_eq_lem_40 fun l => z (.inr (.inr l))) :=
  (CoreArithmeticNs974.core_arithmetic_eq_lem_25208 ..).trans (congrArg₂ (· + ·) (core_arithmetic_eq_lem_524 ..) (core_arithmetic_eq_lem_524 ..))

theorem core_arithmetic_eq_lem_8684 (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (t' : TensorLiouvilleTellNs B') (u' : TensorLiouvilleTellNs A') (k : B → A → ℚ) (k' : B' → A' → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (core_arithmetic_eq_of_matrix_zmod_lem s t u k).ex F G * (core_arithmetic_eq_of_matrix_zmod_lem s t' u' k').ex F G := by
  rw [← CoreArithmeticNs3752.exp_eq_zero_lem_6]
  refine CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G ?_ ?_
  · refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact sum_eq_lem_1424 s t u t' u' k k' z
    · rw [core_arithmetic_eq_lem_17232, core_arithmetic_eq_lem_10618]
      rfl
  · refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((sum_eq_lem_1424 ..).trans rfl)
    · rw [core_arithmetic_eq_lem_17232, core_arithmetic_eq_lem_10618]
      rfl

theorem log_exp_card_eq_lem_2 [Nonempty A] [Nonempty B] : Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add, neg_add, add_div, Real.exp_add]

theorem log_card_eq_zero_lem [IsEmpty A] (t u : TensorLiouvilleTellNs A) : (mvpoly_poly_eq_lem_28 s t u).ex F G = 0 :=
  CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (funext fun _ => Fintype.sum_empty _)

theorem convex_measure_eq_of_prime_lem_54 (t u : TensorLiouvilleTellNs A) :
    mvpoly_poly_eq_lem_28 s t u = (core_arithmetic_eq_of_matrix_zmod_lem s t u fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem log_card_eq_of_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ) :
    poly_exists_lem_16 s b a m = (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) k).up _) (funext₂ fun _ _ => core_arithmetic_lt_lem_154 _)

theorem core_arithmetic_eq_lem_12244 (t u : TensorLiouvilleTellNs A) (t' u' : TensorLiouvilleTellNs B) :
    (mvpoly_poly_eq_lem_28 s (t.mul t') (u.mul u')).ex F G = (mvpoly_poly_eq_lem_28 s t u).ex F G * (mvpoly_poly_eq_lem_28 s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [log_card_eq_zero_lem, log_card_eq_zero_lem, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [log_card_eq_zero_lem, log_card_eq_zero_lem F s G t', mul_zero]
  simp only [convex_measure_eq_of_prime_lem_54, CoreArithmeticNs3752.exp_eq_zero_lem, log_exp_card_eq_lem_2, Prod.ext_iff, prod_lt_lem_8]
  rw [core_arithmetic_eq_lem_8684 F s G t u t' u' (fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α), mul_mul_mul_comm]

theorem exp_prod_ne_zero_lem (Y : P → CoreArithmeticNs3752) : (CoreArithmeticNs974.coreArithmeticDef_34 Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · simp only [CoreArithmeticNs3752.exp_eq_zero_lem_12 F G (CoreArithmeticNs974.core_arithmetic_ne_zero_lem_10 h), CoreArithmeticNs3752.exp_eq_zero_lem_12 F G (h _), CoreArithmeticNs974.sum_eq_lem_1552 F Y h, sum_div,
      Real.exp_sum]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ p) (CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (not_not.1 hp))]
    exact CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun (not_not.1 hp) _))

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, TensorLiouvilleTellNs (ℬ p)) (u : ∀ p, TensorLiouvilleTellNs (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem sum_prod_eq_lem_18 (z) : (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.coreArithmeticDef_34 t) (TensorLiouvilleTellNs.coreArithmeticDef_34 u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) * (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  refine Eq.symm ((Fintype.prod_sum _).trans (sum_congr rfl fun β _ => (Fintype.prod_sum _).trans
    (sum_congr rfl fun α _ => ?_)))
  exact prod_mul_distrib.trans (congrArg (· * _) prod_mul_distrib)

private theorem sum_eq_lem_1768 (K) (z) : (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.coreArithmeticDef_34 t) (TensorLiouvilleTellNs.coreArithmeticDef_34 u) K).witt_subspace_eq_lem_40 z =
    ∑ p, ((t p).witt_subspace_eq_lem_40 (fun l => z (.inl ⟨p, l⟩)) + (u p).witt_subspace_eq_lem_40 fun l => z (.inr ⟨p, l⟩)) :=
  (core_arithmetic_eq_lem_524 ..).trans ((congrArg₂ (· + ·) (TensorLiouvilleTellNs.sum_eq_lem_2254 ..) (TensorLiouvilleTellNs.sum_eq_lem_2254 ..)).trans sum_add_distrib.symm)

omit [DecidableEq P] in
private theorem sum_eq_lem_932 (z) : (CoreArithmeticNs974.coreArithmeticDef_34 fun p => core_arithmetic_eq_of_matrix_zmod_lem s (t p) (u p) (k p)).witt_subspace_eq_lem_40 z =
    ∑ p, ((t p).witt_subspace_eq_lem_40 (fun l => z ⟨p, .inl l⟩) + (u p).witt_subspace_eq_lem_40 fun l => z ⟨p, .inr l⟩) :=
  (CoreArithmeticNs974.sum_eq_lem_2254 ..).trans (sum_congr rfl fun _ _ => core_arithmetic_eq_lem_524 ..)

theorem prod_eq_lem_46 : (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.coreArithmeticDef_34 t) (TensorLiouvilleTellNs.coreArithmeticDef_34 u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (core_arithmetic_eq_of_matrix_zmod_lem s (t p) (u p) (k p)).ex F G := by
  rw [← exp_prod_ne_zero_lem]
  refine CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G ?_ ?_
  · refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (fun | ⟨p, .inl l⟩ => .inl ⟨p, l⟩ | ⟨p, .inr l⟩ => .inr ⟨p, l⟩) ?_ (fun _ _ => 1)
      (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro ⟨p, l | l⟩ <;> rfl
    · rw [prod_const_one, one_mul]
      exact sum_prod_eq_lem_18 s t u k z
    · rw [sum_eq_lem_1768, sum_eq_lem_932]
      rfl
  · refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (fun | .inl ⟨p, l⟩ => ⟨p, .inl l⟩ | .inr ⟨p, l⟩ => ⟨p, .inr l⟩) ?_ (fun _ _ => 1)
      (fun | .inl ⟨_, _⟩ => id | .inr ⟨_, _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((sum_prod_eq_lem_18 ..).trans rfl)
    · rw [sum_eq_lem_1768, sum_eq_lem_932]
      rfl

theorem log_exp_card_eq_lem_14 (h : ∀ p, Nonempty (𝒜 p)) : Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero, mul_sum,
    ← sum_neg_distrib, sum_div, Real.exp_sum]

theorem prod_eq_lem_190 (t u : ∀ p, TensorLiouvilleTellNs (𝒜 p)) :
    (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.coreArithmeticDef_34 t) (TensorLiouvilleTellNs.coreArithmeticDef_34 u)).ex F G = ∏ p, (mvpoly_poly_eq_lem_28 s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · simp only [convex_measure_eq_of_prime_lem_54, CoreArithmeticNs3752.exp_eq_zero_lem, log_exp_card_eq_lem_14 s G h, funext_iff, sum_prod_eq_lem_20, prod_mul_distrib]
    rw [prod_eq_lem_46 F s G t u fun _ β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := ⟨fun ω => this.elim (ω p)⟩
    rw [log_card_eq_zero_lem, prod_eq_zero (mem_univ p) (log_card_eq_zero_lem ..)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
