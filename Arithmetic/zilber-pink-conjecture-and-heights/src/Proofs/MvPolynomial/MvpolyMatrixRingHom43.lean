import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero13
import Proofs.MvPolynomial.MvpolyMatrixRingHomIff5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs3854
open aux_sym_6671 Matrix MvPolynomial Filter Topology aux_sym_7188.K
open W (aux_decl_190 aux_sym_816 aux_decl_266)
open aux_sym_2962 (complexEventuallyNhdsDef_25)
variable {D : AuxStruct54} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {y : aux_sym_3583 D.n ℝ}
  {u : aux_sym_3583 D.n ℝ → σ → ℂ} {η : aux_sym_3583 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : aux_sym_3583 D.n ℝ → ℂ}
theorem aux_lem_1535 (h : ∀ o, D.AuxStruct153 M w (u · o)) (p : P.IsHomogeneous j) : D.AuxStruct153 M (w * j) fun y => eval (u y) P :=
  eval_of_mvpoly_complex_lem (wt := 1) (fun o => (mul_one w).symm ▸ h o) p
theorem aux_lem_22914 (h : D.AuxStruct153 M k f) (h' : D.AuxStruct153 M k g) : D.AuxStruct153 M k fun y => f y - g y :=
  aux_lem_7548 (sum_of_finset_lem_4 Finset.univ (F := ![f, fun y => -1 * g y]) fun i _ => (Fin.forall_fin_two
    (p := fun i => D.AuxStruct153 M k (![f, fun y => -1 * g y] i))).2 ⟨h, of_complex_lem_757 _ h'⟩ i) fun y _ => by simp [sub_eq_add_neg]
theorem aux_lem_5866 (h : AuxStruct23.aux_sym_7418 D M η w) (i) : D.AuxStruct153 M w (η · i) := mul_one w ▸ (h.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
theorem of_complex_lem_427 [Fintype κ] {v : aux_sym_3583 D.n ℝ → κ → ℂ} (h : aux_sym_9049 D w v) (p : 0 < k) : aux_sym_9049 D (w * k) fun y i => v y i ^ k :=
  ⟨mul_pos h.1 p, fun j f a => let ⟨C, c⟩ := h.2 (k * j) f (mul_assoc w k j ▸ a); ⟨|C|, fun y m => (c y m).trans (by
    rw [pow_mul]; exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (aux_lem_21317 _ p) j) (by positivity) (abs_nonneg C))⟩⟩
variable (β) in
def row (f : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : Fin (aux_decl_190 D + 1) → ℂ := Fin.cons (f y) fun i => aux_decl_266 D (β i) f y
variable (c : AuxStruct245 D β cd)
include c
theorem aux_sym_7523 [Fintype σ] (h : ∀ o, D.aux_sym_8435 (u · o)) (p : P.IsHomogeneous d) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = Fin.cons (d * eval (u y) P) fun i => aux_decl_266 D (β i) (fun x => eval (u x) P) y :=
  funext (Fin.cases ((Finset.sum_apply _ _ _).trans (by simpa [row, mul_comm] using congrArg (eval (u y)) p.sum_X_mul_pderiv))
    fun i => (Finset.sum_apply _ _ _).trans (c.mvpoly_eval_eq_of_complex_lem_17 h P m i).symm)
theorem aux_sym_2024 [Fintype σ] (h : ∀ o, D.aux_sym_8435 (u · o)) (p : P.IsHomogeneous d) (z : ∀ x ∈ D.X, eval (u x) P = 0) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = 0 := (aux_sym_7523 c h p m).trans (funext (Fin.cases (mul_eq_zero_of_right _ (z y m))
      fun i => (c.aux_eq_lem_3894 (g := fun _ => 0) z m i).trans (by simp [aux_decl_266])))
theorem mvpoly_eval_ne_zero_of_complex_lem_2 {u : aux_sym_3583 D.n ℝ → Option (Fin (aux_decl_190 D + 1)) → ℂ} {P} (h : ∀ o, D.aux_sym_8435 (u · o)) (p : P.IsHomogeneous d) (n : P ≠ 0)
    (z : ∀ x ∈ D.X, eval (u x) P = 0) (l : ∀ j < d, ∀ Q, Q.IsHomogeneous j → (∀ x ∈ D.X, eval (u x) Q = 0) → Q = 0) (m : y ∈ D.X)
    (aux_sym_6643 : W.aux_decl_357 D β (fun x i => u x (some i)) y ≠ 0) : ∃ x ∈ D.X, eval (u x) (pderiv none P) ≠ 0 := by
  by_contra! b
  refine n (aux_eq_zero_lem_574 p (z y m) fun d0 o => l _ (Nat.sub_one_lt d0.ne') _ p.pderiv (o.rec b fun i => ?_))
  refine (c.aux_sym_10829 (eval_of_mvpoly_complex_lem_15 (RingHom.id ℂ) h _) (c.of_complex_lem_598 fun i => h (some i)) fun x q => det_eq_zero_of_complex_sum_lem (ρ := fun i => row β (u · (some i)) x)
    (a := fun i => eval (u x) (pderiv (some i) P)) ?_ i).resolve_right fun t => aux_sym_6643 (t y m)
  simpa only [Fintype.sum_option, b x q, zero_smul, zero_add] using aux_sym_2024 c h p z q
end aux_sym_4729.aux_sym_6445.AuxNs3854
