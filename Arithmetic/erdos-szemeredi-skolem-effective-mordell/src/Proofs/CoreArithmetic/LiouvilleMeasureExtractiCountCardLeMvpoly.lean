module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs3546

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def card_le_of_mvpoly_poly_lem_20 (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem sum_lt_lem_154 (c : A → L) (a : Fin n → A) (l : L) : card_le_of_mvpoly_poly_lem_20 c a l < n + 1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

theorem sum_eq_lem_1362 [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * card_le_of_mvpoly_poly_lem_20 c a l := by
  classical
  rw [← sum_fiberwise univ fun i => c (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, sum_const, nsmul_eq_mul, mul_comm, card_le_of_mvpoly_poly_lem_20]

theorem core_arithmetic_eq_lem_19602 (c : A → L) {a b : Fin n → A} (h : card_le_of_mvpoly_poly_lem_20 (fun x => x) a = card_le_of_mvpoly_poly_lem_20 (fun x => x) b) :
    card_le_of_mvpoly_poly_lem_20 c a = card_le_of_mvpoly_poly_lem_20 c b := by
  classical
  have key : ∀ (a : Fin n → A) l, (card_le_of_mvpoly_poly_lem_20 c a l : ℝ) = ∑ x, (if c x = l then 1 else 0 : ℝ) * card_le_of_mvpoly_poly_lem_20 (fun x => x) a x :=
    fun a l => by rw [← sum_eq_lem_1362 (fun x => x) a fun x => if c x = l then 1 else 0]; simp [card_le_of_mvpoly_poly_lem_20]
  funext l
  exact Nat.cast_injective (R := ℝ) (by rw [key, key, h])

end count

theorem core_arithmetic_prop_lem_974 {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v)) (h_step_hyp_14068 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) :
    CoreArithmeticNs1646 R T := by
  classical
  refine CoreArithmeticNs1646.core_arithmetic_prop_lem_12 (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hp : ∀ v, p v (x v)
  · simp [hp, hR x hp]
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := not_forall.1 hp
    rw [h_step_hyp_14068 x hp, prod_eq_zero (mem_univ v) (by simp [core_arithmetic_eq_lem_15176]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem core_arithmetic_eq_lem_2220 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ∀ v, card_le_of_mvpoly_poly_lem_20 (c v) (z v) = τ v) :
    poly_tot_deg_mem_of_mvpoly_lem c T n τ z = tensorPower n T z := ite_eq_left fun v l => congrFun (h v) l

theorem core_arithmetic_eq_zero_lem_242 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ¬∀ v, card_le_of_mvpoly_poly_lem_20 (c v) (z v) = τ v) :
    poly_tot_deg_mem_of_mvpoly_lem c T n τ z = 0 := ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem core_arithmetic_eq_lem_23474 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : poly_tot_deg_mem_of_mvpoly_lem c T n τ z ≠ 0) :
    ∀ v, card_le_of_mvpoly_poly_lem_20 (c v) (z v) = τ v := by_contra fun h' => h (core_arithmetic_eq_zero_lem_242 c T h')

theorem sum_ne_zero_lem_68 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : poly_tot_deg_mem_of_mvpoly_lem c T n τ z ≠ 0) : tensorPower n T z ≠ 0 :=
  core_arithmetic_eq_lem_2220 c T (core_arithmetic_eq_lem_23474 h) ▸ h

theorem sum_eq_lem_1074 [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, card_le_of_mvpoly_poly_lem_20 (c v) (z v) = τ v) : IsSumEqPred24 β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [sum_eq_lem_1362, h]

theorem core_arithmetic_eq_lem_10498 (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) : CoreArithmeticNs1646 (poly_tot_deg_mem_of_mvpoly_lem c T n τ) (tensorPower n T) :=
  core_arithmetic_prop_lem_974 (fun _ a => a) (fun v a => card_le_of_mvpoly_poly_lem_20 (c v) a = τ v) (fun _ => core_arithmetic_eq_lem_2220 c T)
    fun _ => core_arithmetic_eq_zero_lem_242 c T

def IsCoreArithmeticIffPred2 (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) := ⟨card_le_of_mvpoly_poly_lem_20 (c v) (z v) l, sum_lt_lem_154 ..⟩

theorem core_arithmetic_iff_lem_486 {z : ∀ v, Fin n → X v} {τ : ∀ v, Λ v → Fin (n + 1)} :
    IsCoreArithmeticIffPred2 c z = τ ↔ ∀ v, card_le_of_mvpoly_poly_lem_20 (c v) (z v) = fun l => (τ v l : ℕ) := by
  simp only [funext_iff, Fin.ext_iff, IsCoreArithmeticIffPred2]

theorem sum_eq_lem_1542 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, card_le_of_mvpoly_poly_lem_20 (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0) (z : ∀ v, Fin n → X v) :
    (∑ τ, U τ) z = U (IsCoreArithmeticIffPred2 c z) z := by
  rw [Finset.sum_apply]
  exact sum_eq_single _ (fun τ _ hτ => hU τ z fun h => hτ (core_arithmetic_iff_lem_486.2 h).symm) (by simp)

theorem core_arithmetic_eq_of_sum_lem_36 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), poly_tot_deg_mem_of_mvpoly_lem c T n (fun v l => τ v l) = tensorPower n T := by
  funext z
  rw [sum_eq_lem_1542 (c := c) _ fun _ _ => core_arithmetic_eq_zero_lem_242 c T]
  exact core_arithmetic_eq_lem_2220 c T fun _ => rfl

theorem log_card_sum_eq_lem_6 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) = (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [prod_pow_eq_pow_sum]

def matrixMatrixDef_8 (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem prod_eq_lem_382 {M : Type} [CommMonoid M] {m : ℕ} (f : (∀ v, X v) → M) (z : ∀ v, Fin m → Fin n → X v) :
    (∏ k, f fun v => matrixMatrixDef_8 (X v) m n (z v) k) = ∏ j, ∏ i, f fun v => z v j i := by
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  simp [matrixMatrixDef_8, Function.uncurry]

theorem core_arithmetic_eq_lem_11818 {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (tensorPower (m * n) T fun v => matrixMatrixDef_8 (X v) m n (z v)) = tensorPower m (tensorPower n T) z := prod_eq_lem_382 T z

theorem sum_eq_lem_22 {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (matrixMatrixDef_8 A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  simp [matrixMatrixDef_8, Function.uncurry]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
