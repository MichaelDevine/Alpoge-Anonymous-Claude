import Proofs.Matrix.MatrixSubgroupComplexEq8
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.Norm.NormLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs6331
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
open aux_sym_4729.K MvPolynomial
variable {κ T T' : Type} [Fintype κ] [DecidableEq κ] {N d δ h r R : ℕ}
def aux_sym_41 (d : ℕ) (c : (κ → Fin N) → ℂ) : MvPolynomial κ ℂ :=
  ∑ μ, if ∑ i, (μ i : ℕ) = d then monomial (Finsupp.equivFunOnFinite.symm fun i => μ i) (c μ) else 0
theorem aux_lem_7250 (c : (κ → Fin N) → ℂ) (x : κ → ℂ) : eval x (aux_sym_41 d c) = ∑ μ, if ∑ i, (μ i : ℕ) = d then c μ * ∏ i, x i ^ (μ i : ℕ) else 0 := by
  simp [aux_sym_41, apply_ite (eval x), eval_monomial, Finsupp.prod_pow]
theorem of_complex_lem_49 (d : ℕ) (c : (κ → Fin N) → ℂ) : (aux_sym_41 d c).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun μ _ => ?_
  split_ifs with e
  exacts [isHomogeneous_monomial _ (by simpa [Finsupp.degree_eq_sum] using e), isHomogeneous_zero _ _ _]
theorem complex_eq_of_mvpoly_lem {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous d) (l : d < N) : ∃ c : (κ → Fin N) → ℂ, aux_sym_41 d c = P := by
  refine ⟨fun μ => P.coeff (Finsupp.equivFunOnFinite.symm fun i => μ i), MvPolynomial.ext _ _ fun ν => ?_⟩
  by_cases e : ν.degree = d
  · rw [aux_sym_41, coeff_sum, Finset.sum_eq_single (fun i => ⟨ν i, ((Finsupp.le_degree i ν).trans e.le).trans_lt l⟩) (fun μ _ n => ?_) (by simp)]
    · simp [← e, Finsupp.degree_eq_sum]
    · split_ifs
      exacts [(coeff_monomial _ _ _).trans (ite_eq_right fun a => n (funext fun i => Fin.ext (DFunLike.congr_fun a i))), rfl]
  · rw [hP.coeff_eq_zero e, (of_complex_lem_49 d _).coeff_eq_zero e]
theorem complex_eval_of_card_lem {s : Sc} {α : Type} [AuxNs165 ℂ α] {i j k l : ℕ} {f : α → (κ → Fin N) → ℂ} {x : κ → ℂ} [u : aux_sym_360 ℂ s f i] [aux_sym_8737 ℂ s x j]
    [aux_sym_2733 s (Fintype.card κ) k] [aux_sym_2733 s N l] : aux_sym_360 ℂ s (fun a => eval x (aux_sym_41 d (f a))) (max (max i j) (max k l) + 5) := by
  have : aux_sym_2733 s (aux_decl_368 ℂ α) i := ⟨u.c⟩
  exact (inferInstance : aux_sym_360 ℂ s (fun a => ∑ μ, if ∑ i, (μ i : ℕ) = d then f a μ * ∏ i, x i ^ (μ i : ℕ) else 0) _).up.aux_decl_314 fun a => aux_lem_7250 _ _
attribute [local instance] complex_eval_of_card_lem
theorem aux_sym_4381 {β : Type} [AuxNs165 ℂ β] (b : aux_sym_6058 R) (c : aux_decl_368 ℂ β ≤ R) {S : β → Prop} (h : aux_sym_7604 R fun p : Unit × β => S p.2) {x : β} (m : S x) :
    (∃ x', S x' ∧ auxDef_6426 ℂ (A 3 R) x') ∧ ({x | S x}.Countable → auxDef_6426 ℂ (A 3 R) x) := by
  have u : ∀ R, aux_decl_368 ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le R.zero_le
  have k : ∀ x : β, aux_sym_9152 ℂ (A 2 R) () x → auxDef_6426 ℂ (A 3 R) x := fun x a =>
    aux_eq_lem_9196 1 2 R ▸ AuxNs6209.aux_sym_8548.1 Unit β _ (le_trans b (aux_le_lem_2368 2 R)) (u _) (c.trans (aux_le_lem_2368 2 R)) () x (·.elim) a
  exact (aux_sym_4970.aux_lem_6471 Unit β R b (u R) c _ h () () x m).imp (·.imp fun x a => ⟨a.1, k x a.2⟩) fun a n => k x (a n).1
variable (δ h) {n : Fin r → ℕ} (l : ∀ t, n t ≤ N) (x : T → κ → ℂ)
def aux_sym_2157 (p : ((κ → Fin N) → ℂ) × (Fin r → (κ → Fin N) → ℂ) × (Fin r → Fin N → (κ → Fin N) → ℂ)) : Prop :=
  (¬∀ y, eval (x y) (aux_sym_41 δ p.1) = 0) ∧ (∀ a : Fin r → ℂ, (∀ y, ∑ t, a t * eval (x y) (aux_sym_41 (δ + h) (p.2.1 t)) = 0) → a = 0) ∧
    ∀ t y, eval (x y) (aux_sym_41 (δ + h) (p.2.1 t)) ^ n t + ∑ i : Fin (n t), eval (x y) (aux_sym_41 ((n t - i) * h) (p.2.2 t (i.castLE (l t)))) *
      eval (x y) (aux_sym_41 (δ + h) (p.2.1 t)) ^ (i : ℕ) * eval (x y) (aux_sym_41 δ p.1) ^ (n t - i) = 0
variable {δ h l x}
theorem aux_sym_2157.aux_sym_79 {p} (s : aux_sym_2157 δ h l x p) {x' : T' → κ → ℂ} (a : ∀ t, (δ + h) * n t ≤ N) (b : δ + h ≤ N)
    (e : ∀ j ≤ N, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → ((∀ y, eval (x y) P = 0) ↔ ∀ y, eval (x' y) P = 0)) : aux_sym_2157 δ h l x' p := by
  refine ⟨mt (e _ (by omega) _ (of_complex_lem_49 _ _)).2 s.1, fun c k => s.2.1 c ?_, fun t => ?_⟩
  · simpa using (e _ b _ (IsHomogeneous.sum Finset.univ _ _ fun t _ => (of_complex_lem_49 (δ + h) (p.2.1 t)).C_mul (c t))).2 (by simpa using k)
  · simpa using (e _ (a t) _ (((of_complex_lem_49 (δ + h) (p.2.1 t)).pow (n t)).add (IsHomogeneous.sum Finset.univ (fun i : Fin (n t) =>
      aux_sym_41 ((n t - i) * h) (p.2.2 t (i.castLE (l t))) * aux_sym_41 (δ + h) (p.2.1 t) ^ (i : ℕ) * aux_sym_41 δ p.1 ^ (n t - i)) _ fun i _ => by
        convert ((of_complex_lem_49 _ _).mul ((of_complex_lem_49 _ _).pow _)).mul ((of_complex_lem_49 _ _).pow _) using 1
        obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le i.2.le
        rw [Nat.sub_eq_of_eq_add' e]
        conv_lhs => rw [e]
        ring))).1 (by simpa using s.2.2 t)
theorem aux_sym_2157.aux_sym_7314 {p} (s : aux_sym_2157 δ h l x p) (b : aux_sym_6058 R) (l1 : Fintype.card κ ≤ R) (aux_sym_1247 : N ≤ R) (aux_sym_2187 : r ≤ R) (a : ∀ y, auxDef_6426 ℂ R (x y)) :
    ∃ p, aux_sym_2157 δ h l x p ∧ auxDef_6426 ℂ (A 63 R) p := by
  have := aux_sym_4970.aux_lem_10622.aux_sym_10768 b
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ) 0 := ⟨l1⟩
  have : aux_sym_2733 (aux_sym_10768 b) N 0 := ⟨aux_sym_1247⟩
  have : aux_sym_2733 (aux_sym_10768 b) r 0 := ⟨aux_sym_2187⟩
  have : ∀ t, aux_sym_2733 (aux_sym_10768 b) (n t) 0 := fun t => ⟨(l t).trans aux_sym_1247⟩
  have : ∀ y, aux_sym_8737 ℂ (aux_sym_10768 b) (x y) 0 := fun y => ⟨a y⟩
  exact aux_eq_lem_9196 3 60 R ▸ (aux_sym_4381 ((aux_sym_10768 b).aux_sym_8675 60) (aux_sym_5 (aux_sym_10768 b) _ 60) (by unfold aux_sym_2157; exact aux_sym_10488 (aux_sym_10768 b) 60) s).1
theorem aux_sym_196 {n : ℕ} {c : Fin n → (κ → Fin N) → ℂ} {x : κ → ℂ} {e : Fin n → ℕ} {τ : ℂ} (b : aux_sym_6058 R) (l1 : Fintype.card κ ≤ R) (aux_sym_1247 : N ≤ R)
    (aux_sym_2187 : n ≤ R) (a : auxDef_6426 ℂ R c) (a' : auxDef_6426 ℂ R x) (z : τ ^ n + ∑ i, eval x (aux_sym_41 (e i) (c i)) * τ ^ (i : ℕ) = 0) : aux_sym_1701 (A 27 R) τ := by
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ) 0 := ⟨l1⟩
  have : aux_sym_2733 (aux_sym_10768 b) N 0 := ⟨aux_sym_1247⟩
  have : aux_sym_2733 (aux_sym_10768 b) n 0 := ⟨aux_sym_2187⟩
  have : aux_sym_8737 ℂ (aux_sym_10768 b) c 0 := ⟨a⟩
  have : aux_sym_8737 ℂ (aux_sym_10768 b) x 0 := ⟨a'⟩
  refine aux_eq_lem_9196 3 24 R ▸ (aux_sym_4381 (S := fun τ : ℂ => τ ^ n + ∑ i, eval x (aux_sym_41 (e i) (c i)) * τ ^ (i : ℕ) = 0) ((aux_sym_10768 b).aux_sym_8675 24) (aux_sym_5 (aux_sym_10768 b) _ 24)
    (aux_sym_10488 (aux_sym_10768 b) 24) z).2 (((Polynomial.finite_setOfPred_isRoot (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt
      fun i => eval x (aux_sym_41 (e i) (c i)))).ne_zero).subset fun τ m => ?_).countable) ()
  simpa [Polynomial.eval_finset_sum] using m

end aux_sym_4729.aux_sym_6445.AuxNs6331
