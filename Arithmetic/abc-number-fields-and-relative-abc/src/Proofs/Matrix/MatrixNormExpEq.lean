module

public import Proofs.Finset.FinsetOptionSum2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2819
open aux_sym_340
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype ι] [Fintype κ]
  [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem aux_eq_lem_5498 (t : aux_sym_340 B) (u : aux_sym_340 A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (aux_sym_307 s (t.aux_sym_254 φ) (u.aux_sym_254 ψ) fun β α => k (φ β) (ψ α)) = aux_sym_307 s t u k :=
  eq_of_sum_lem_22 s t u φ ψ fun _ => Fintype.sum_equiv φ _ _ fun _ => Fintype.sum_equiv ψ _ _ fun _ => rfl

section mul
variable (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ) (b' : κ' → aux_sym_340 B) (a' : ι' → aux_sym_340 B)
  (m' : Matrix κ' ι' ℚ)

private theorem matrix_exp_eq_lem [Nonempty A] [Nonempty B] : (aux_sym_5631 s b a m).ex F G * (aux_sym_5631 s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (aux_sym_307 s (auxDef_1009 b b') (auxDef_1009 a a')
      fun β α => aux_sym_4076 (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [log_card_eq_of_matrix_lem, log_card_eq_of_matrix_lem, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, mul_mul_mul_comm, exp_log_lem_2, ← aux_lem_11253,
    ← aux_eq_lem_5498 _ _ (Equiv.prodProdProdComm κ κ' A B) (Equiv.prodProdProdComm ι ι' A B)]
  refine congrArg (fun k => _ * (aux_sym_307 s (auxDef_1009 b b') (auxDef_1009 a a') k).ex F G) (funext₂ fun β α => ?_)
  rw [Prod.ext_iff, aux_eq_lem_3210]
  exact mul_mul_mul_comm ..

theorem matrix_le_lem_26 [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (aux_sym_5631 s b a m).ex F G * (aux_sym_5631 s b' a' m').ex F G ≤
      (aux_sym_5631 s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [matrix_exp_eq_lem, log_card_eq_of_matrix_lem, aux_sym_10314.aux_eq_lem_1656]
  exact mul_le_mul_of_nonneg_left ((aux_lem_33094 (aux_lem_14699 b b') (aux_lem_14699 a a') _).aux_sym_4418.aux_lem_7908 F hG)
    (Real.exp_pos _).le

private theorem exp_log_le_of_norm_lem_4 {C : Type} [Fintype C] (t : aux_sym_340 C) (k : C → (ι × ι') × A × B → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (aux_sym_307 s t (aux_sym_7739 fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (aux_sym_307 s t (auxDef_1009 a a') k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  refine ((aux_lem_33094 (Loc.aux_sym_169 t) (aux_lem_5952 a a') k).aux_sym_4418.aux_lem_7908 F hG).trans
    ((exp_log_le_of_norm_lem_6 F s t _ _ _ (auxDef_1009 a a').d (q₀ := .inl none) rfl k hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((aux_lem_33094 (Loc.aux_sym_169 t) (aux_lem_24462 a a') k).aux_sym_4418.aux_lem_7908 F hG) (Real.exp_pos _).le))
  rintro (l | l)
  exacts [norm_le_lem_81 hR ha l, norm_le_lem_81 hR ha' l]

theorem matrix_exp_le_of_norm_lem [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (aux_sym_5631 s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (aux_sym_5631 s b a m).ex F G * (aux_sym_5631 s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [matrix_exp_eq_lem, log_card_eq_of_matrix_lem, aux_sym_10314.aux_eq_lem_1656, mul_assoc, mul_add, add_comm, add_div, Real.exp_add, ← mul_assoc (aux_sym_10314.ex ..)]
  refine mul_le_mul_of_nonneg_left ((exp_log_le_of_norm_lem_4 F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [aux_eq_lem_13785, aux_eq_lem_13785 F G s (auxDef_1009 b b')]
  exact exp_log_le_of_norm_lem_4 F b b' _ _ hR hb hb' hG
end mul

theorem matrix_card_le_lem_7 {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → aux_sym_340 A)
    (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ) : (aux_sym_5631 s b a m).ex F G ^ Fintype.card P ≤
      (aux_sym_5631 s (fun g : P → κ => aux_sym_340.aux_decl_151 fun p => b (g p)) (fun f : P → ι => aux_sym_340.aux_decl_151 fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ¬∀ _ : P, Nonempty A
  · obtain ⟨p, hp⟩ := not_forall.1 hA
    have := not_nonempty_iff.1 hp
    rw [aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun _ => Fintype.sum_empty _), zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
    exact aux_sym_10314.aux_le_lem_863 ..
  rw [← card_univ, ← prod_const, log_card_eq_of_matrix_lem, log_card_eq_of_matrix_lem, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, prod_mul_distrib,
    exp_log_lem_8 s G (not_not.1 hA), ← prod_lem_9,
    ← aux_eq_lem_5498 _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
      (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    ((aux_lem_33094 (aux_lem_29685 b) (aux_lem_29685 a) _).aux_sym_4418.aux_lem_7908 F hG)) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine congrArg (fun k => (aux_sym_307 s (auxDef_6375 b P) (auxDef_6375 a P) k).ex F G) (funext₂ fun β α => ?_)
  rw [funext_iff, prod_eq_lem_11]
  exact prod_mul_distrib

theorem card_le_lem_194 {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : aux_sym_340 A) (a : ι → aux_sym_340 A) :
    (aux_sym_5631 s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (aux_sym_5631 s (fun _ : Unit => aux_sym_340.aux_decl_151 fun _ : P => t) (fun f : P → ι => aux_sym_340.aux_decl_151 fun p => a (f p))
        fun _ _ => 1).ex F G := by
  refine (matrix_card_le_lem_7 F hG _ a _).trans_eq ?_
  rw [← eq_of_matrix_lem_113 F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
  exact congrArg (fun m => (aux_sym_5631 s _ _ m).ex F G) (Matrix.ext fun _ _ => prod_const_one)

end aux_sym_4249.AuxNs65.AuxNs2819
