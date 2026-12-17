module

public import Proofs.PlacedTensorCosts

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem aux_eq_lem_8927 (A : ∀ v, X v → Y v → ℚ) (c : ℚ) (T : (∀ v, Y v) → ℚ) : aux_decl_727 A (c • T) = c • aux_decl_727 A T := by
  funext x
  simp only [aux_decl_727, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem aux_eq_zero_lem_1532 (A : ∀ v, X v → Y v → ℚ) : aux_decl_727 A (0 : (∀ v, Y v) → ℚ) = 0 := by
  funext x
  simp only [aux_decl_727, Pi.zero_apply, mul_zero, sum_const_zero]

theorem sum_eq_of_finset_lem_136 {ι : Type} (s : Finset ι) (A : ∀ v, X v → Y v → ℚ) (T : ι → (∀ v, Y v) → ℚ) :
    aux_decl_727 A (∑ i ∈ s, T i) = ∑ i ∈ s, aux_decl_727 A (T i) := by
  funext x
  simp only [aux_decl_727, Finset.sum_apply, mul_sum]
  exact sum_comm

theorem sum_eq_lem_656 (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, Y v → Z v → ℚ) (T : (∀ v, Z v) → ℚ) :
    aux_decl_727 A (aux_decl_727 B T) = aux_decl_727 (fun v x z => ∑ y, A v x y * B v y z) T := by
  funext x
  simp only [aux_decl_727, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem sum_eq_lem_854 {ι : V → Type} [∀ v, Fintype (ι v)] (A : ∀ v, ι v → X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) :
    aux_decl_727 (fun v x y => ∑ i, A v i x y) T = ∑ i : ∀ v, ι v, aux_decl_727 (fun v => A v (i v)) T := by
  funext x
  simp only [aux_decl_727, Finset.sum_apply, Fintype.prod_sum, sum_mul]
  exact sum_comm

theorem aux_eq_lem_8885 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, X' v → Y' v → ℚ)
    (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) :
    aux_sym_6806 (aux_decl_727 A S) (aux_decl_727 B T) = aux_decl_727 (fun v x y => A v x.1 y.1 * B v x.2 y.2) (aux_sym_6806 S T) := by
  funext x
  rw [aux_decl_727, ← (Equiv.arrowProdEquivProdArrow V Y Y').symm.sum_comp, Fintype.sum_prod_type]
  simp only [aux_sym_6806, aux_decl_727, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

theorem prod_eq_lem_158 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    (A : ∀ i v, X i v → Y i v → ℚ) (T : ∀ i, (∀ v, Y i v) → ℚ) :
    aux_decl_529 (fun i => aux_decl_727 (A i) (T i)) = aux_decl_727 (fun v x y => ∏ i, A i v (x i) (y i)) (aux_decl_529 T) := by
  funext x
  simp only [aux_decl_529, aux_decl_727, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm Y) _ _ fun y => ?_
  rw [Finset.prod_comm]
  rfl

theorem sum_prod_eq_lem_9 {ι : Type} [Fintype ι] {X : V → Type} (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (φ : ι → ∀ v, Y v) (hφ : Function.Injective φ)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y ∈ Set.range φ) :
    aux_decl_727 A T x = ∑ i, (∏ v, A v (x v) (φ i v)) * T (φ i) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun y hy => ?_) fun _ => rfl).symm
  by_contra aux_sym_8036
  exact hy (h y (fun v => prod_ne_zero_iff.1 (left_ne_zero_of_mul aux_sym_8036) v (mem_univ v)) (right_ne_zero_of_mul aux_sym_8036))

theorem prod_eq_lem_53 {X : V → Type} (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (y₀ : ∀ v, Y v)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y = y₀) :
    aux_decl_727 A T x = (∏ v, A v (x v) (y₀ v)) * T y₀ := by
  rw [sum_prod_eq_lem_9 A T x (fun _ : Unit => y₀) (fun _ _ _ => rfl) fun y hA hT => ⟨(), (h y hA hT).symm⟩,
    Fintype.sum_unique]

theorem aux_eq_lem_2927 {X : V → Type} (A : ∀ v, X v → Z v → ℚ) {U : (∀ v, Z v) → ℚ} (e : ∀ v, Y v → Z v)
    (he : ∀ v, Function.Injective (e v)) (h0 : ∀ z, U z ≠ 0 → ∀ v, z v ∈ Set.range (e v)) :
    aux_decl_727 A U = aux_decl_727 (fun v x y => A v x (e v y)) fun y => U fun v => e v (y v) := by
  funext x
  refine sum_prod_eq_lem_9 A U x (fun y v => e v (y v)) (fun y y' h => funext fun v => he v (congrFun h v)) ?_
  intro z _ hz
  choose y hy using h0 z hz
  exact ⟨y, funext hy⟩

theorem prod_eq_lem_119 [∀ v, DecidableEq (Y v)] (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v) (T : (∀ v, Y v) → ℚ) (x) :
    aux_decl_727 (fun v x y => if y = g v x then a v x else 0) T x = (∏ v, a v (x v)) * T fun v => g v (x v) := by
  rw [prod_eq_lem_53 _ T x (fun v => g v (x v))]
  · simp only [ite_true]
  · intro y hy _
    funext v
    by_contra aux_sym_8036
    exact hy v (ite_eq_right aux_sym_8036)

theorem card_prod_le_lem_10 {A : ∀ v, X v → Y v → ℚ} {T : (∀ v, Y v) → ℚ} {a : V → ℝ} {t : ℝ}
    (hA : ∀ v x y, |(A v x y : ℝ)| ≤ a v) (hT : ∀ y, |(T y : ℝ)| ≤ t) (x) :
    |(aux_decl_727 A T x : ℝ)| ≤ (∏ v, a v * Fintype.card (Y v)) * t := by
  have h_step_12338 : ∀ y : ∀ v, Y v, |(∏ v, (A v (x v) (y v) : ℝ)) * T y| ≤ (∏ v, a v) * t := fun y => by
    have aux_sym_8200 : ∏ v, |(A v (x v) (y v) : ℝ)| ≤ ∏ v, a v :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => hA v _ _
    rw [abs_mul, abs_prod]
    exact mul_le_mul aux_sym_8200 (hT y) (abs_nonneg _) ((prod_nonneg fun _ _ => abs_nonneg _).trans aux_sym_8200)
  calc |(aux_decl_727 A T x : ℝ)| = |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y| := by
        simp only [aux_decl_727, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
    _ ≤ ∑ _y : ∀ v, Y v, (∏ v, a v) * t := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => h_step_12338 y)
    _ = (∏ v, a v * Fintype.card (Y v)) * t := by
        rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod, prod_mul_distrib]
        ring

theorem aux_eq_lem_10077 (n : ℕ) (T : (∀ v, X v) → ℚ) : aux_sym_9569 n T = aux_decl_529 (X := fun _ : Fin n => X) fun _ => T := rfl

end aux_sym_4249
