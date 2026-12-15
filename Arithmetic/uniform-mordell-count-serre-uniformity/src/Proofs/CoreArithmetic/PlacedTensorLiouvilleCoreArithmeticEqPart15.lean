module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville120

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem core_arithmetic_eq_zero_lem_576 (A : ∀ v, X v → Y v → ℚ) (c : ℚ) (T : (∀ v, Y v) → ℚ) : tensorLiouvilleDef_120 A (c • T) = c • tensorLiouvilleDef_120 A T := by
  funext x
  simp only [tensorLiouvilleDef_120, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem sum_eq_zero_lem_202 (A : ∀ v, X v → Y v → ℚ) : tensorLiouvilleDef_120 A (0 : (∀ v, Y v) → ℚ) = 0 := by
  funext x
  simp only [tensorLiouvilleDef_120, Pi.zero_apply, mul_zero, sum_const_zero]

theorem sum_mem_lem_1684 {ι : Type} (s : Finset ι) (A : ∀ v, X v → Y v → ℚ) (T : ι → (∀ v, Y v) → ℚ) :
    tensorLiouvilleDef_120 A (∑ i ∈ s, T i) = ∑ i ∈ s, tensorLiouvilleDef_120 A (T i) := by
  funext x
  simp only [tensorLiouvilleDef_120, Finset.sum_apply, mul_sum]
  exact sum_comm

theorem sum_eq_lem_1874 (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, Y v → Z v → ℚ) (T : (∀ v, Z v) → ℚ) :
    tensorLiouvilleDef_120 A (tensorLiouvilleDef_120 B T) = tensorLiouvilleDef_120 (fun v x z => ∑ y, A v x y * B v y z) T := by
  funext x
  simp only [tensorLiouvilleDef_120, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem core_arithmetic_eq_of_sum_lem_74 {ι : V → Type} [∀ v, Fintype (ι v)] (A : ∀ v, ι v → X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensorLiouvilleDef_120 (fun v x y => ∑ i, A v i x y) T = ∑ i : ∀ v, ι v, tensorLiouvilleDef_120 (fun v => A v (i v)) T := by
  funext x
  simp only [tensorLiouvilleDef_120, Finset.sum_apply, Fintype.prod_sum, sum_mul]
  exact sum_comm

theorem core_arithmetic_eq_lem_13804 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, X' v → Y' v → ℚ)
    (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) :
    tensorKronecker (tensorLiouvilleDef_120 A S) (tensorLiouvilleDef_120 B T) = tensorLiouvilleDef_120 (fun v x y => A v x.1 y.1 * B v x.2 y.2) (tensorKronecker S T) := by
  funext x
  rw [tensorLiouvilleDef_120, ← (Equiv.arrowProdEquivProdArrow V Y Y').symm.sum_comp, Fintype.sum_prod_type]
  simp only [tensorKronecker, tensorLiouvilleDef_120, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

theorem prod_eq_lem_538 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    (A : ∀ i v, X i v → Y i v → ℚ) (T : ∀ i, (∀ v, Y i v) → ℚ) :
    sum_eq_lem_390 (fun i => tensorLiouvilleDef_120 (A i) (T i)) = tensorLiouvilleDef_120 (fun v x y => ∏ i, A i v (x i) (y i)) (sum_eq_lem_390 T) := by
  funext x
  simp only [sum_eq_lem_390, tensorLiouvilleDef_120, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm Y) _ _ fun y => ?_
  rw [Finset.prod_comm]
  rfl

theorem sum_prod_eq_of_inj_lem_6 {ι : Type} [Fintype ι] {X : V → Type} (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (φ : ι → ∀ v, Y v) (hφ : Function.Injective φ)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y ∈ Set.range φ) :
    tensorLiouvilleDef_120 A T x = ∑ i, (∏ v, A v (x v) (φ i v)) * T (φ i) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun y hy => ?_) fun _ => rfl).symm
  by_contra coeff_ne_zero_of_val_lem
  exact hy (h y (fun v => prod_ne_zero_iff.1 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem) v (mem_univ v)) (right_ne_zero_of_mul coeff_ne_zero_of_val_lem))

theorem prod_eq_lem_186 {X : V → Type} (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (y₀ : ∀ v, Y v)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y = y₀) :
    tensorLiouvilleDef_120 A T x = (∏ v, A v (x v) (y₀ v)) * T y₀ := by
  rw [sum_prod_eq_of_inj_lem_6 A T x (fun _ : Unit => y₀) (fun _ _ _ => rfl) fun y hA hT => ⟨(), (h y hA hT).symm⟩,
    Fintype.sum_unique]

theorem core_arithmetic_eq_of_inj_lem_18 {X : V → Type} (A : ∀ v, X v → Z v → ℚ) {U : (∀ v, Z v) → ℚ} (e : ∀ v, Y v → Z v)
    (he : ∀ v, Function.Injective (e v)) (h0 : ∀ z, U z ≠ 0 → ∀ v, z v ∈ Set.range (e v)) :
    tensorLiouvilleDef_120 A U = tensorLiouvilleDef_120 (fun v x y => A v x (e v y)) fun y => U fun v => e v (y v) := by
  funext x
  refine sum_prod_eq_of_inj_lem_6 A U x (fun y v => e v (y v)) (fun y y' h => funext fun v => he v (congrFun h v)) ?_
  intro z _ hz
  choose y hy using h0 z hz
  exact ⟨y, funext hy⟩

theorem prod_eq_lem_392 [∀ v, DecidableEq (Y v)] (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v) (T : (∀ v, Y v) → ℚ) (x) :
    tensorLiouvilleDef_120 (fun v x y => if y = g v x then a v x else 0) T x = (∏ v, a v (x v)) * T fun v => g v (x v) := by
  rw [prod_eq_lem_186 _ T x (fun v => g v (x v))]
  · simp only [ite_true]
  · intro y hy _
    funext v
    by_contra coeff_ne_zero_of_val_lem
    exact hy v (ite_eq_right coeff_ne_zero_of_val_lem)

theorem card_abs_prod_le_lem_6 {A : ∀ v, X v → Y v → ℚ} {T : (∀ v, Y v) → ℚ} {a : V → ℝ} {t : ℝ}
    (hA : ∀ v x y, |(A v x y : ℝ)| ≤ a v) (hT : ∀ y, |(T y : ℝ)| ≤ t) (x) :
    |(tensorLiouvilleDef_120 A T x : ℝ)| ≤ (∏ v, a v * Fintype.card (Y v)) * t := by
  have h_abs_hyp_36 : ∀ y : ∀ v, Y v, |(∏ v, (A v (x v) (y v) : ℝ)) * T y| ≤ (∏ v, a v) * t := fun y => by
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ v, |(A v (x v) (y v) : ℝ)| ≤ ∏ v, a v :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => hA v _ _
    rw [abs_mul, abs_prod]
    exact mul_le_mul mvpoly_poly_tot_deg_le_lem_206 (hT y) (abs_nonneg _) ((prod_nonneg fun _ _ => abs_nonneg _).trans mvpoly_poly_tot_deg_le_lem_206)
  calc |(tensorLiouvilleDef_120 A T x : ℝ)| = |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y| := by
        simp only [tensorLiouvilleDef_120, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
    _ ≤ ∑ _y : ∀ v, Y v, (∏ v, a v) * t := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => h_abs_hyp_36 y)
    _ = (∏ v, a v * Fintype.card (Y v)) * t := by
        rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod, prod_mul_distrib]
        ring

theorem core_arithmetic_eq_lem_15606 (n : ℕ) (T : (∀ v, X v) → ℚ) : tensorPower n T = sum_eq_lem_390 (X := fun _ : Fin n => X) fun _ => T := rfl

end PlacedTensorLiouville
