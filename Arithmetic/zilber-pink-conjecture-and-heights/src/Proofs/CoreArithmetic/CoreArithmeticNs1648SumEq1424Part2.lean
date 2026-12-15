module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs558ExpLe170Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs974CoreArithmeticNePart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P]
  (F : Flat) (s G : ℝ)

private theorem sum_eq_lem_1424 (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (t' : TensorLiouvilleTellNs B') (u' : TensorLiouvilleTellNs A')
    (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (core_arithmetic_eq_of_matrix_zmod_lem s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) *
          u'.T α fun l => z (.inr (.inr l)) := by
  simp only [core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem core_arithmetic_eq_lem_8684 (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (t' : TensorLiouvilleTellNs B') (u' : TensorLiouvilleTellNs A') (k : B → A → ℚ)
    (k' : B' → A' → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (core_arithmetic_eq_of_matrix_zmod_lem s t u k).ex F G * (core_arithmetic_eq_of_matrix_zmod_lem s t' u' k').ex F G := by
  rw [← CoreArithmeticNs3752.exp_eq_zero_lem_6 F]
  refine CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G ?_ ?_ <;>
    refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr))
      (by rintro ((_ | _) | (_ | _)) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with (_ | _) | (_ | _) <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact sum_eq_lem_1424 ..
    | exact Eq.symm (sum_eq_lem_1424 s t u t' u' k k' _)
    | (erw [CoreArithmeticNs974.core_arithmetic_eq_lem_25208, core_arithmetic_eq_lem_524, core_arithmetic_eq_lem_524, core_arithmetic_eq_lem_524, TensorLiouvilleTellNs.core_arithmetic_eq_lem_25208, TensorLiouvilleTellNs.core_arithmetic_eq_lem_25208]
       exact add_add_add_comm ..)

theorem log_exp_card_eq_lem_2 [Nonempty A] [Nonempty B] :
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) *
      Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [← Real.exp_add, Fintype.card_prod, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  congr 1
  ring

theorem log_card_eq_zero_lem [IsEmpty A] (t u : TensorLiouvilleTellNs A) : (mvpoly_poly_eq_lem_28 s t u).ex F G = 0 :=
  CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (funext fun _ => Fintype.sum_empty _)

theorem convex_measure_eq_of_prime_lem_54 (t u : TensorLiouvilleTellNs A) :
    mvpoly_poly_eq_lem_28 s t u = (core_arithmetic_eq_of_matrix_zmod_lem s t u fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem log_card_eq_of_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A)
    (m : Matrix κ ι ℚ) :
    poly_exists_lem_16 s b a m = (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) k).up (-(s * Real.log (Fintype.card A))))
    (funext fun _ => funext fun _ => core_arithmetic_lt_lem_154 _)

theorem core_arithmetic_eq_lem_12244 (t u : TensorLiouvilleTellNs A) (t' u' : TensorLiouvilleTellNs B) :
    (mvpoly_poly_eq_lem_28 s (t.mul t') (u.mul u')).ex F G = (mvpoly_poly_eq_lem_28 s t u).ex F G * (mvpoly_poly_eq_lem_28 s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [log_card_eq_zero_lem F s G, log_card_eq_zero_lem F s G t u, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [log_card_eq_zero_lem F s G, log_card_eq_zero_lem F s G t' u', mul_zero]
  have hk : (fun β α : A × B => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)) = fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β.1 = α.1) * polynomial_rings_prop_of_mvpoly_poly_lem_412 (β.2 = α.2) :=
    funext fun _ => funext fun _ => (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext Prod.ext_iff)).trans (prod_lt_lem_8 _ _)
  rw [convex_measure_eq_of_prime_lem_54, convex_measure_eq_of_prime_lem_54, convex_measure_eq_of_prime_lem_54, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, hk,
    core_arithmetic_eq_lem_8684 F s G t u t' u' (fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α), log_exp_card_eq_lem_2]
  ring

theorem exp_prod_ne_zero_lem (Y : P → CoreArithmeticNs3752) : (CoreArithmeticNs974.coreArithmeticDef_34 Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · rw [CoreArithmeticNs3752.exp_eq_zero_lem_12 F G (CoreArithmeticNs974.core_arithmetic_ne_zero_lem_10 h), CoreArithmeticNs974.sum_eq_lem_1552 F Y h,
      Finset.sum_div, Real.exp_sum]
    exact prod_congr rfl fun p _ => (CoreArithmeticNs3752.exp_eq_zero_lem_12 F G (h p)).symm
  · push_neg at h
    obtain ⟨p, hp⟩ := h
    rw [CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun hp _)),
      prod_eq_zero (mem_univ p) (CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G hp)]

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, TensorLiouvilleTellNs (ℬ p)) (u : ∀ p, TensorLiouvilleTellNs (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem sum_prod_eq_lem_18 (z) :
    (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.coreArithmeticDef_34 t) (TensorLiouvilleTellNs.coreArithmeticDef_34 u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) *
      (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  simp only [core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.coreArithmeticDef_34]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]

private theorem sum_eq_lem_1768 (K) (z) : (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.coreArithmeticDef_34 t) (TensorLiouvilleTellNs.coreArithmeticDef_34 u) K).witt_subspace_eq_lem_40 z =
    ∑ p, ((t p).witt_subspace_eq_lem_40 (fun l => z (.inl ⟨p, l⟩)) + (u p).witt_subspace_eq_lem_40 fun l => z (.inr ⟨p, l⟩)) :=
  (core_arithmetic_eq_lem_524 ..).trans <|
    (congrArg₂ (· + ·) (TensorLiouvilleTellNs.sum_eq_lem_2254 ..) (TensorLiouvilleTellNs.sum_eq_lem_2254 ..)).trans sum_add_distrib.symm

private theorem sum_eq_lem_932 (z) : (CoreArithmeticNs974.coreArithmeticDef_34 fun p => core_arithmetic_eq_of_matrix_zmod_lem s (t p) (u p) (k p)).witt_subspace_eq_lem_40 z =
    ∑ p, ((t p).witt_subspace_eq_lem_40 (fun l => z ⟨p, .inl l⟩) + (u p).witt_subspace_eq_lem_40 fun l => z ⟨p, .inr l⟩) :=
  (CoreArithmeticNs974.sum_eq_lem_2254 ..).trans (sum_congr rfl fun _ _ => core_arithmetic_eq_lem_524 ..)

theorem prod_eq_lem_46 : (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.coreArithmeticDef_34 t) (TensorLiouvilleTellNs.coreArithmeticDef_34 u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (core_arithmetic_eq_of_matrix_zmod_lem s (t p) (u p) (k p)).ex F G := by
  rw [← exp_prod_ne_zero_lem]
  refine CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G
    (CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (fun v => v.2.map (Sigma.mk v.1) (Sigma.mk v.1) :
        (Σ p, (t p).L ⊕ (u p).L) → (Σ p, (t p).L) ⊕ (Σ p, (u p).L))
      (by rintro ⟨_, _ | _⟩ <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _ | _⟩ <;> exact x) (fun z => ?_) fun z _ => le_of_eq ?_)
    (CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (Sum.elim (fun v => ⟨v.1, .inl v.2⟩) fun v => ⟨v.1, .inr v.2⟩ :
        (Σ p, (t p).L) ⊕ (Σ p, (u p).L) → Σ p, (t p).L ⊕ (u p).L)
      (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_)
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact sum_prod_eq_lem_18 ..
    | exact Eq.symm (sum_prod_eq_lem_18 s t u k _)
    | (simp only [sum_eq_lem_1768, sum_eq_lem_932] <;> rfl)

theorem log_exp_card_eq_lem_14 (h : ∀ p, Nonempty (𝒜 p)) :
    Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod,
    Real.log_prod fun p _ => Nat.cast_ne_zero.2 (@Fintype.card_ne_zero _ _ (h p)),
    ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

theorem prod_eq_lem_190 (t u : ∀ p, TensorLiouvilleTellNs (𝒜 p)) :
    (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.coreArithmeticDef_34 t) (TensorLiouvilleTellNs.coreArithmeticDef_34 u)).ex F G = ∏ p, (mvpoly_poly_eq_lem_28 s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · have hk : (fun β α : (∀ p, 𝒜 p) => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)) = fun β α => ∏ p, polynomial_rings_prop_of_mvpoly_poly_lem_412 (β p = α p) :=
      funext fun _ => funext fun _ => (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext funext_iff)).trans (sum_prod_eq_lem_20 _)
    rw [convex_measure_eq_of_prime_lem_54, CoreArithmeticNs3752.exp_eq_zero_lem, hk, prod_eq_lem_46 F s G t u fun p β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α),
      log_exp_card_eq_lem_14 s G h, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [convex_measure_eq_of_prime_lem_54, CoreArithmeticNs3752.exp_eq_zero_lem]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have : IsEmpty (𝒜 p) := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := isEmpty_pi.2 ⟨p, this⟩
    rw [log_card_eq_zero_lem F s G,
      prod_eq_zero (mem_univ p) (log_card_eq_zero_lem F s G (t p) (u p))]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
