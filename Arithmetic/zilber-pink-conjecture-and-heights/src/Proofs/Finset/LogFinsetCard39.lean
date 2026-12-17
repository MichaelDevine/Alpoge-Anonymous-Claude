module

public import Proofs.Polynomial.PolyFilterLog5

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def aux_sym_4293 (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem aux_lt_lem_1087 (c : A → L) (a : Fin n → A) (l : L) : aux_sym_4293 c a l < n + 1 :=
  Nat.lt_succ_of_le <| (card_filter_le _ _).trans (card_univ.trans (Fintype.card_fin n)).le

theorem sum_eq_lem_473 [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * aux_sym_4293 c a l := by
  classical
  rw [← sum_fiberwise univ (fun i => c (a i))]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, mul_comm, aux_sym_4293]

theorem aux_eq_lem_12646 (c : A → L) {a b : Fin n → A}
    (h : aux_sym_4293 (fun x => x) a = aux_sym_4293 (fun x => x) b) : aux_sym_4293 c a = aux_sym_4293 c b := by
  classical
  funext l
  have key : ∀ a : Fin n → A,
      (aux_sym_4293 c a l : ℝ) = ∑ x, (if c x = l then (1 : ℝ) else 0) * aux_sym_4293 (fun x => x) a x := fun a => by
    rw [← sum_eq_lem_473 (fun x => x) a fun x => if c x = l then (1 : ℝ) else 0]; simp [aux_sym_4293]
  exact_mod_cast (key a).trans (by rw [h, ← key b] : _ = (aux_sym_4293 c b l : ℝ))

end count

theorem aux_lem_8329 {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v)
    (p : ∀ v, X v → Prop) (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v))
    (h_step_12408 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) : AuxNs2818 R T := by
  classical
  refine AuxNs2818.aux_sym_60 (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hx : ∀ v, p v (x v)
  · simp [hR x hx, hx]
  · obtain ⟨v, aux_sym_6589⟩ := not_forall.1 hx
    rw [h_step_12408 x hx, prod_eq_zero (mem_univ v) (by simp [aux_sym_6589]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem aux_eq_lem_1556 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, aux_sym_4293 (c v) (z v) = τ v) : aux_decl_365 c T n τ z = aux_sym_9569 n T z :=
  ite_eq_left fun v l => congrFun (h v) l

theorem aux_eq_zero_lem_478 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ¬∀ v, aux_sym_4293 (c v) (z v) = τ v) : aux_decl_365 c T n τ z = 0 :=
  ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem aux_eq_lem_15171 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : aux_decl_365 c T n τ z ≠ 0) : ∀ v, aux_sym_4293 (c v) (z v) = τ v :=
  not_not.1 fun hn => h (aux_eq_zero_lem_478 c T hn)

theorem aux_ne_zero_lem_833 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : aux_decl_365 c T n τ z ≠ 0) : aux_sym_9569 n T z ≠ 0 := by
  rwa [aux_eq_lem_1556 c T (aux_eq_lem_15171 h)] at h

theorem sum_eq_lem_371 [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ}
    {z : ∀ v, Fin n → X v} (h : ∀ v, aux_sym_4293 (c v) (z v) = τ v) :
    sumDef_80 β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [sum_eq_lem_473 (c v) (z v) (β v), h v]

theorem aux_lem_13580 (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    AuxNs2818 (aux_decl_365 c T n τ) (aux_sym_9569 n T) :=
  aux_lem_8329 (fun _ w => w) (fun v w => aux_sym_4293 (c v) w = τ v) (fun _ => aux_eq_lem_1556 c T)
    fun _ => aux_eq_zero_lem_478 c T

def auxDef_153 (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) :=
  ⟨aux_sym_4293 (c v) (z v) l, aux_lt_lem_1087 ..⟩

theorem sum_eq_lem_533 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, aux_sym_4293 (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0)
    (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = U (auxDef_153 c z) z := by
  rw [Finset.sum_apply, sum_eq_single (auxDef_153 c z) _ (by simp)]
  intro τ _ hτ
  refine hU τ z fun h => hτ ?_
  funext v l
  exact Fin.ext (congrFun (h v) l).symm

theorem sum_eq_lem_507 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v)
    (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), aux_decl_365 c T n (fun v l => τ v l) = aux_sym_9569 n T := by
  funext z
  exact (sum_eq_lem_533 _ (fun τ _ h => aux_eq_zero_lem_478 c T h) z).trans
    (aux_eq_lem_1556 c T fun _ => rfl)

theorem log_card_lem_4 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) =
      (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [Fintype.card_pi, prod_pow_eq_pow_sum, Real.log_pow]

def aux_decl_191 (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem aux_eq_lem_7598 {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (aux_sym_9569 (m * n) T fun v => aux_decl_191 (X v) m n (z v)) = aux_sym_9569 m (aux_sym_9569 n T) z := by
  rw [aux_sym_9569, ← finProdFinEquiv.prod_comp]
  simp [aux_decl_191, aux_sym_9569, Fintype.prod_prod_type]

theorem sum_eq_lem_4 {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (aux_decl_191 A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← finProdFinEquiv.sum_comp]
  simp [aux_decl_191, Fintype.sum_prod_type]

end aux_sym_4249.AuxNs65
