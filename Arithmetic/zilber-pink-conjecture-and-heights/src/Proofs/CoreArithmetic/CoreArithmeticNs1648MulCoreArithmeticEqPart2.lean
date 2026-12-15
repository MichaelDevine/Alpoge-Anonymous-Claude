module

public import Proofs.CoreArithmetic.CoreArithmeticNs1648MulCoreArithmeticSumPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
open TensorLiouvilleTellNs
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem core_arithmetic_eq_lem_8566 (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s (t.tensorLiouvilleDef_10 φ) (u.tensorLiouvilleDef_10 ψ) fun β α => k (φ β) (ψ α)) = core_arithmetic_eq_of_matrix_zmod_lem s t u k := by
  refine core_arithmetic_eq_of_sum_lem_50 s t u φ ψ fun f => ?_
  exact Fintype.sum_equiv φ _ _ fun β => Fintype.sum_equiv ψ _ _ fun α => rfl

section mul
variable (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ) (b' : κ' → TensorLiouvilleTellNs B) (a' : ι' → TensorLiouvilleTellNs B)
  (m' : Matrix κ' ι' ℚ)

private theorem matrix_log_exp_eq_lem [Nonempty A] [Nonempty B] :
    (poly_exists_lem_16 s b a m).ex F G * (poly_exists_lem_16 s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (core_arithmetic_eq_of_matrix_zmod_lem s (IsCoreArithmeticEqPred188 b b') (IsCoreArithmeticEqPred188 a a')
      fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [log_card_eq_of_matrix_lem, log_card_eq_of_matrix_lem, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, mul_mul_mul_comm, log_exp_card_eq_lem_2,
    ← core_arithmetic_eq_lem_8684, ← core_arithmetic_eq_lem_8566 _ _ (Equiv.prodProdProdComm κ κ' A B)
      (Equiv.prodProdProdComm ι ι' A B)]
  congr 1
  refine congrArg (fun k => (core_arithmetic_eq_of_matrix_zmod_lem s (IsCoreArithmeticEqPred188 b b') (IsCoreArithmeticEqPred188 a a') k).ex F G) ?_
  ext β α
  rw [Prod.ext_iff, prod_lt_lem_8]
  exact mul_mul_mul_comm ..

theorem matrix_le_lem_122 [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (poly_exists_lem_16 s b a m).ex F G * (poly_exists_lem_16 s b' a' m').ex F G ≤
      (poly_exists_lem_16 s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [matrix_log_exp_eq_lem, log_card_eq_of_matrix_lem, CoreArithmeticNs3752.exp_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left
    ((core_arithmetic_prop_lem_3928 (abs_eq_lem_694 b b') (abs_eq_lem_694 a a') _).IsAbsExistsPred156.combinatorics_graph_le_lem_722 F hG) (Real.exp_nonneg _)

private theorem log_exp_le_of_norm_lem_6 {C : Type} [Fintype C] (t : TensorLiouvilleTellNs C) (k : C → (ι × ι') × A × B → ℚ)
    (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t (core_arithmetic_eq_lem_17920 fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (core_arithmetic_eq_of_matrix_zmod_lem s t (IsCoreArithmeticEqPred188 a a') k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  have hq : ∀ l, ‖(IsCoreArithmeticEqPred188 a a').d l‖ ≤ R := by
    rintro (l | l)
    · exact matrix_norm_abs_le_lem_2 hR ha l
    · exact matrix_norm_abs_le_lem_2 hR ha' l
  refine ((core_arithmetic_prop_lem_3928 (Loc.core_arithmetic_eq_lem_114 t) (core_arithmetic_eq_lem_4584 a a') k).IsAbsExistsPred156.combinatorics_graph_le_lem_722 F hG).trans
    ((log_exp_le_of_norm_lem_14 F s t _ _ _ (IsCoreArithmeticEqPred188 a a').d (q₀ := .inl none) rfl k hR hq hG).trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((core_arithmetic_prop_lem_3928 (Loc.core_arithmetic_eq_lem_114 t) (core_arithmetic_eq_lem_18840 a a') k).IsAbsExistsPred156.combinatorics_graph_le_lem_722 F hG) (Real.exp_nonneg _)

theorem matrix_log_le_of_norm_lem [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R)
    (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R)
    (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (poly_exists_lem_16 s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (poly_exists_lem_16 s b a m).ex F G * (poly_exists_lem_16 s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [matrix_log_exp_eq_lem, log_card_eq_of_matrix_lem, CoreArithmeticNs3752.exp_eq_zero_lem, mul_assoc, mul_add, add_comm, add_div, Real.exp_add,
    ← mul_assoc (CoreArithmeticNs3752.ex ..)]
  refine mul_le_mul_of_nonneg_left ((log_exp_le_of_norm_lem_6 F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))) (Real.exp_nonneg _)
  rw [core_arithmetic_eq_lem_21428, core_arithmetic_eq_lem_21428 F G s (IsCoreArithmeticEqPred188 b b')]
  exact log_exp_le_of_norm_lem_6 F b b' _ _ hR hb hb' hG
end mul

theorem matrix_card_prod_le_lem {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → TensorLiouvilleTellNs A)
    (a : ι → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ) : (poly_exists_lem_16 s b a m).ex F G ^ Fintype.card P ≤
      (poly_exists_lem_16 s (fun g : P → κ => TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => b (g p))
        (fun f : P → ι => TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ∀ _ : P, Nonempty A
  · rw [← card_univ, ← prod_const, log_card_eq_of_matrix_lem, log_card_eq_of_matrix_lem, CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem, prod_mul_distrib,
      log_exp_card_eq_lem_14 s G hA, ← prod_eq_lem_46,
      ← core_arithmetic_eq_lem_8566 _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
        (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
    refine mul_le_mul_of_nonneg_left (Eq.trans_le ?_
      ((core_arithmetic_prop_lem_3928 (abs_eq_lem_1384 b) (abs_eq_lem_1384 a) _).IsAbsExistsPred156.combinatorics_graph_le_lem_722 F hG))
      (prod_nonneg fun _ _ => Real.exp_nonneg _)
    refine congrArg (fun k => (core_arithmetic_eq_of_matrix_zmod_lem s (IsCoreArithmeticEqPred1352 b P) (IsCoreArithmeticEqPred1352 a P) k).ex F G) ?_
    ext β α
    rw [funext_iff, sum_prod_eq_lem_20]
    exact prod_mul_distrib
  obtain ⟨p, hp⟩ := not_forall.1 hA
  haveI := not_nonempty_iff.1 hp
  rw [CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (funext fun _ => Fintype.sum_empty _),
    zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
  exact CoreArithmeticNs3752.exp_ne_zero_lem_4 ..

theorem card_le_lem_536 {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : TensorLiouvilleTellNs A)
    (a : ι → TensorLiouvilleTellNs A) :
    (poly_exists_lem_16 s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (poly_exists_lem_16 s (fun _ : Unit => TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : P => t)
        (fun f : P → ι => TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => a (f p)) fun _ _ => 1).ex F G := by
  calc _ ≤ _ := matrix_card_prod_le_lem F hG _ a _
    _ = _ := by
      rw [← tensor_liouville_eq_of_matrix_lem_10 F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
      exact congrArg (fun m => (poly_exists_lem_16 s _ _ m).ex F G) (by ext; exact prod_const_one)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
