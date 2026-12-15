import Mathlib

namespace SchemesCurvesNs936

section h_step_hyp_35688

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

def matrixLinearDef_1458 {h : ℕ} (D : Fin h → Derivation k R R) (α : Fin h → ℕ) (x : R) : R :=
  Fin.foldr h (fun i y => (⇑(D i))^[α i] y) x

@[simp]
theorem matrix_linear_eq_lem_11346 (D : Fin 0 → Derivation k R R) (α : Fin 0 → ℕ) :
    matrixLinearDef_1458 D α = id := by
  funext x
  simp [matrixLinearDef_1458]

private theorem matrix_linear_eq_lem_4428 {A : Type*} :
    ∀ (n : ℕ) (f : Fin n → A → A), (∀ (i : Fin n) (y : A), f i y = y) →
      ∀ x : A, Fin.foldr n f x = x := by
  intro n
  induction n with
  | zero =>
      intro f hf x
      simp
  | succ n ih =>
      intro f hf x
      rw [Fin.foldr_succ, ih (fun i => f i.succ) (fun i y => hf i.succ y) x]
      exact hf 0 x

@[simp]
theorem matrix_linear_eq_lem_9766 {h : ℕ} (D : Fin h → Derivation k R R) (f : R) :
    matrixLinearDef_1458 D (0 : Fin h → ℕ) f = f := by
  unfold matrixLinearDef_1458
  exact matrix_linear_eq_lem_4428 h (fun i y => (⇑(D i))^[(0 : Fin h → ℕ) i] y)
    (fun i y => by simp) f

@[simp]
theorem matrix_linear_eq_lem_3736 {h : ℕ} (D : Fin h → Derivation k R R) (f : R) :
    matrixLinearDef_1458 D (fun _ => 0) f = f :=
  matrix_linear_eq_lem_9766 D f

private theorem matrix_linear_eq_zero_lem_240 :
    ∀ (n : ℕ) (f : Fin n → R → R), (∀ i, f i 0 = 0) → Fin.foldr n f (0 : R) = 0 := by
  intro n
  induction n with
  | zero =>
      intro f _
      simp
  | succ m ih =>
      intro f hf
      have key : Fin.foldr (m + 1) f (0 : R) = f 0 (Fin.foldr m (fun i => f i.succ) 0) := by
        simp only [Fin.foldr_succ]
      rw [key, ih (fun i => f i.succ) (fun i => hf i.succ)]
      exact hf 0

theorem matrix_linear_eq_zero_lem_1072 {h : ℕ} (D : Fin h → Derivation k R R) (α : Fin h → ℕ) :
    matrixLinearDef_1458 D α 0 = 0 := by
  show Fin.foldr h (fun i y => (⇑(D i))^[α i] y) (0 : R) = 0
  refine matrix_linear_eq_zero_lem_240 h (fun i y => (⇑(D i))^[α i] y) ?_
  intro i
  have hz : (⇑(D i) : R → R) 0 = 0 := by simp
  exact Function.iterate_fixed hz (α i)

private theorem matrix_linear_eq_lem_9910 {A : Type*} [AddCommMonoid A] :
    ∀ (n : ℕ) (F : Fin n → A → A), (∀ (i : Fin n) (x y : A), F i (x + y) = F i x + F i y) →
      ∀ x y : A, Fin.foldr n F (x + y) = Fin.foldr n F x + Fin.foldr n F y := by
  intro n
  induction n with
  | zero =>
      intro F _ x y
      simp [Fin.foldr_zero]
  | succ n ih =>
      intro F hF x y
      simp only [Fin.foldr_succ]
      rw [ih (fun i => F i.succ) (fun i a b => hF _ a b) x y, hF]

theorem matrix_linear_eq_lem_7722 {h : ℕ} (D : Fin h → Derivation k R R) (α : Fin h → ℕ) (f g : R) :
    matrixLinearDef_1458 D α (f + g) = matrixLinearDef_1458 D α f + matrixLinearDef_1458 D α g := by
  have core_arithmetic_exists_lem_630 : ∀ (i : Fin h) (x y : R),
      (⇑(D i))^[α i] (x + y) = (⇑(D i))^[α i] x + (⇑(D i))^[α i] y := by
    intro i x y
    exact iterate_map_add (D i) (α i) x y
  exact matrix_linear_eq_lem_9910 h (fun i y => (⇑(D i))^[α i] y) core_arithmetic_exists_lem_630 f g

private theorem matrix_linear_le_of_ideal_lem_34 (J : Ideal R) (n : ℕ) :
    J * J ^ (n - 1) ≤ J ^ n := by
  cases n with
  | zero =>
      show J * J ^ 0 ≤ J ^ 0
      rw [pow_zero, Ideal.one_eq_top]
      exact le_top
  | succ m =>
      show J * J ^ m ≤ J ^ (m + 1)
      exact le_of_eq (by rw [mul_comm, ← pow_succ])

private theorem matrix_linear_mem_of_ideal_lem_50 (J : Ideal R) (D : Derivation k R R) :
    ∀ (n : ℕ) (f : R), f ∈ J ^ n → D f ∈ J ^ (n - 1) := by
  intro n
  induction n with
  | zero =>
      intro f _
      show D f ∈ J ^ 0
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ m ih =>
      intro f hf
      rw [pow_succ] at hf
      show D f ∈ J ^ m
      refine Submodule.mul_induction_on (C := fun x => D x ∈ J ^ m) hf ?_ ?_
      · intro a ha b hb
        have h_eq_hyp_8248 : D a ∈ J ^ (m - 1) := ih a ha
        have hL : D (a * b) = a * D b + b * D a := by
          rw [D.leibniz, smul_eq_mul, smul_eq_mul]
        show D (a * b) ∈ J ^ m
        rw [hL]
        refine Submodule.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
        exact matrix_linear_le_of_ideal_lem_34 J m (Ideal.mul_mem_mul hb h_eq_hyp_8248)
      · intro x y hx hy
        show D (x + y) ∈ J ^ m
        rw [map_add]
        exact Submodule.add_mem _ hx hy

private theorem matrix_linear_mem_of_ideal_lem_8 (J : Ideal R) (D : Derivation k R R) :
    ∀ (m n : ℕ) (f : R), f ∈ J ^ n → (⇑D)^[m] f ∈ J ^ (n - m) := by
  intro m
  induction m with
  | zero =>
      intro n f hf
      rw [Function.iterate_zero_apply, Nat.sub_zero]
      exact hf
  | succ m ih =>
      intro n f hf
      rw [Function.iterate_succ_apply]
      have h1 : D f ∈ J ^ (n - 1) := matrix_linear_mem_of_ideal_lem_50 J D n f hf
      have h2 := ih (n - 1) (D f) h1
      have h3 : n - 1 - m = n - (m + 1) := by omega
      rw [h3] at h2
      exact h2

private theorem sum_mem_of_ideal_lem_2 (J : Ideal R) :
    ∀ (h : ℕ) (D : Fin h → Derivation k R R) (α : Fin h → ℕ) (n : ℕ) (f : R), f ∈ J ^ n →
      Fin.foldr h (fun i y => (⇑(D i))^[α i] y) f ∈ J ^ (n - ∑ i, α i) := by
  intro h
  induction h with
  | zero =>
      intro D α n f hf
      have hz : ∑ i : Fin 0, α i = 0 := by simp
      rw [Fin.foldr_zero, hz, Nat.sub_zero]
      exact hf
  | succ h ih =>
      intro D α n f hf
      have hinner : Fin.foldr h (fun i y => (⇑(D i.succ))^[α i.succ] y) f
          ∈ J ^ (n - ∑ i : Fin h, α i.succ) :=
        ih (fun i => D i.succ) (fun i => α i.succ) n f hf
      have h2 := matrix_linear_mem_of_ideal_lem_8 J (D 0) (α 0)
        (n - ∑ i : Fin h, α i.succ) _ hinner
      have hs0 : ∑ i, α i = α 0 + ∑ i : Fin h, α i.succ := Fin.sum_univ_succ α
      have hs : n - ∑ i, α i = n - (∑ i : Fin h, α i.succ) - α 0 := by
        rw [hs0]; omega
      rw [Fin.foldr_succ, hs]
      exact h2

theorem sum_mem_of_ideal_lem {h : ℕ} (D : Fin h → Derivation k R R) (J : Ideal R) (n : ℕ)
    {f : R} (hf : f ∈ J ^ n) (α : Fin h → ℕ) :
    matrixLinearDef_1458 D α f ∈ J ^ (n - ∑ i, α i) := by
  exact sum_mem_of_ideal_lem_2 J h D α n f hf

private theorem matrix_linear_eq_lem_422 {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation B S S) (m : ℕ) (x : S) : D ((m : S) * x) = (m : S) * D x := by
  have h1 : ((m : S) * x) = m • x := by rw [nsmul_eq_mul]
  have h2 : ((m : S) * D x) = m • D x := by rw [nsmul_eq_mul]
  rw [h1, h2, map_nsmul]

private theorem matrix_linear_eq_lem_6484 {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation B S S) (m c : ℕ) (x : S) :
    (⇑D)^[m] ((c : S) * x) = (c : S) * (⇑D)^[m] x := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, matrix_linear_eq_lem_422]

private theorem sum_mem_lem_700 {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation B S S) (m : ℕ) {ι : Type*} (s : Finset ι) (F : ι → S) :
    (⇑D)^[m] (∑ i ∈ s, F i) = ∑ i ∈ s, (⇑D)^[m] (F i) := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, map_sum]

private theorem sum_mem_lem_1040 {S : Type*} [CommRing S] (u v : ℕ → S) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : S) * (u (i + 1) * v (n - i)))
        + (∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : S) * (u i * v (n + 1 - i)))
      = ∑ i ∈ Finset.range (n + 1 + 1), (((n + 1).choose i : ℕ) : S) * (u i * v (n + 1 - i)) := by
  have e1 : (∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : S) * (u (i + 1) * v (n - i)))
      = (∑ i ∈ Finset.range n, ((n.choose i : ℕ) : S) * (u (i + 1) * v (n - i)))
        + u (n + 1) * v 0 := by
    rw [Finset.sum_range_succ]
    simp
  have e2 : (∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : S) * (u i * v (n + 1 - i)))
      = (∑ i ∈ Finset.range n, ((n.choose (i + 1) : ℕ) : S) * (u (i + 1) * v (n - i)))
        + u 0 * v (n + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have matrix_linear_eq_lem_9940 : (∑ i ∈ Finset.range (n + 1 + 1), (((n + 1).choose i : ℕ) : S) * (u i * v (n + 1 - i)))
      = (∑ i ∈ Finset.range (n + 1), (((n + 1).choose (i + 1) : ℕ) : S) * (u (i + 1) * v (n - i)))
        + u 0 * v (n + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have matrix_linear_eq_lem_662 : (∑ i ∈ Finset.range (n + 1),
        (((n + 1).choose (i + 1) : ℕ) : S) * (u (i + 1) * v (n - i)))
      = (∑ i ∈ Finset.range n, (((n + 1).choose (i + 1) : ℕ) : S) * (u (i + 1) * v (n - i)))
        + u (n + 1) * v 0 := by
    rw [Finset.sum_range_succ]
    simp
  have matrix_linear_eq_lem_8308 : (∑ i ∈ Finset.range n,
        (((n + 1).choose (i + 1) : ℕ) : S) * (u (i + 1) * v (n - i)))
      = (∑ i ∈ Finset.range n, ((n.choose i : ℕ) : S) * (u (i + 1) * v (n - i)))
        + (∑ i ∈ Finset.range n, ((n.choose (i + 1) : ℕ) : S) * (u (i + 1) * v (n - i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hc : ((n + 1).choose (i + 1) : ℕ) = n.choose i + n.choose (i + 1) :=
      Nat.choose_succ_succ n i
    rw [hc]
    push_cast
    ring
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308]
  ring

private theorem sum_mem_lem_850 {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation B S S) (n : ℕ) (x y : S) :
    (⇑D)^[n] (x * y)
      = ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : S) * ((⇑D)^[i] x * (⇑D)^[n - i] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have core_arithmetic_exists_lem_630 : ∀ i ∈ Finset.range (n + 1),
          D (((n.choose i : ℕ) : S) * ((⇑D)^[i] x * (⇑D)^[n - i] y))
            = ((n.choose i : ℕ) : S) * ((⇑D)^[i + 1] x * (⇑D)^[n - i] y)
              + ((n.choose i : ℕ) : S) * ((⇑D)^[i] x * (⇑D)^[n + 1 - i] y) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have e1 : D ((⇑D)^[i] x) = (⇑D)^[i + 1] x := (Function.iterate_succ_apply' (⇑D) i x).symm
        have e2 : D ((⇑D)^[n - i] y) = (⇑D)^[n + 1 - i] y := by
          have hni : n + 1 - i = n - i + 1 := by omega
          rw [hni]
          exact (Function.iterate_succ_apply' (⇑D) (n - i) y).symm
        rw [matrix_linear_eq_lem_422, D.leibniz, e1, e2]
        simp only [smul_eq_mul]
        ring
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Eq.trans (Finset.sum_congr rfl core_arithmetic_exists_lem_630) ?_
      rw [Finset.sum_add_distrib]
      exact sum_mem_lem_1040 (fun i => (⇑D)^[i] x) (fun i => (⇑D)^[i] y) n

private theorem matrix_linear_eq_lem_6566 {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    {m : ℕ} (D : Fin (m + 1) → Derivation B S S) (α : Fin (m + 1) → ℕ) (x : S) :
    matrixLinearDef_1458 D α x
      = (⇑(D 0))^[α 0] (matrixLinearDef_1458 (fun i => D i.succ) (fun i => α i.succ) x) := by
  simp only [matrixLinearDef_1458, Fin.foldr_succ]

private theorem matrix_linear_eq_lem_10568 {m : ℕ} (β : Fin (m + 1) → ℕ) :
    Fin.cons (β 0) (fun i => β i.succ) = β := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp

private def matrixLinearDef_22 (m : ℕ) : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) where
  toFun β := (β 0, fun i => β i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv β := matrix_linear_eq_lem_10568 β
  right_inv p := by
    rcases p with ⟨a, b⟩
    simp

private theorem sum_mem_lem_518 {M : Type*} [AddCommMonoid M] {m : ℕ}
    (s : Fin (m + 1) → Finset ℕ) (F : (Fin (m + 1) → ℕ) → M) :
    ∑ β ∈ Fintype.piFinset s, F β
      = ∑ j ∈ s 0, ∑ γ ∈ Fintype.piFinset (fun i => s i.succ), F (Fin.cons j γ) := by
  rw [← Finset.sum_product']
  refine Finset.sum_equiv (matrixLinearDef_22 m) ?_ ?_
  · intro β
    constructor
    · intro hβ
      have hβ' := Fintype.mem_piFinset.1 hβ
      exact Finset.mem_product.2 ⟨hβ' 0, Fintype.mem_piFinset.2 (fun i => hβ' i.succ)⟩
    · intro hβ
      have h1 := Finset.mem_product.1 hβ
      refine Fintype.mem_piFinset.2 (fun i => ?_)
      refine Fin.cases ?_ ?_ i
      · exact h1.1
      · intro j
        exact Fintype.mem_piFinset.1 h1.2 j
  · intro β _
    exact congrArg F (matrix_linear_eq_lem_10568 β).symm

theorem sum_prod_mem_lem_68 {h : ℕ} (D : Fin h → Derivation k R R) (α : Fin h → ℕ) (f g : R) :
    matrixLinearDef_1458 D α (f * g) =
      ∑ β ∈ Fintype.piFinset fun i => Finset.range (α i + 1),
        ((∏ i, (α i).choose (β i) : ℕ) : R) * matrixLinearDef_1458 D β f *
          matrixLinearDef_1458 D (fun i => α i - β i) g := by
  induction h with
  | zero =>
      have h_closed_hyp_32 : (Fintype.piFinset fun i : Fin 0 => Finset.range (α i + 1))
          = {fun _ => 0} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
        · exact Fintype.mem_piFinset.2 (fun i => i.elim0)
        · intro x _
          funext i
          exact i.elim0
      rw [h_closed_hyp_32, Finset.sum_singleton]
      simp
  | succ h ih =>
      have hcons : ∀ (j : ℕ) (γ : Fin h → ℕ) (x : R),
          matrixLinearDef_1458 D (Fin.cons j γ) x
            = (⇑(D 0))^[j] (matrixLinearDef_1458 (fun i => D i.succ) γ x) := by
        intro j γ x
        rw [matrix_linear_eq_lem_6566 D (Fin.cons j γ) x]
        simp
      have h_step_hyp_47708 : ∀ (j : ℕ) (γ : Fin h → ℕ) (x : R),
          matrixLinearDef_1458 D (fun i => α i - (Fin.cons j γ : Fin (h + 1) → ℕ) i) x
            = (⇑(D 0))^[α 0 - j]
                (matrixLinearDef_1458 (fun i => D i.succ) (fun i => α i.succ - γ i) x) := by
        intro j γ x
        rw [matrix_linear_eq_lem_6566 D (fun i => α i - (Fin.cons j γ : Fin (h + 1) → ℕ) i) x]
        simp
      have key : ∀ γ : Fin h → ℕ,
          (⇑(D 0))^[α 0] (((∏ i, (α i.succ).choose (γ i) : ℕ) : R)
              * matrixLinearDef_1458 (fun i => D i.succ) γ f
              * matrixLinearDef_1458 (fun i => D i.succ) (fun i => α i.succ - γ i) g)
            = ∑ j ∈ Finset.range (α 0 + 1),
                ((∏ i, (α i).choose ((Fin.cons j γ : Fin (h + 1) → ℕ) i) : ℕ) : R)
                  * matrixLinearDef_1458 D (Fin.cons j γ) f
                  * matrixLinearDef_1458 D (fun i => α i - (Fin.cons j γ : Fin (h + 1) → ℕ) i) g := by
        intro γ
        have hA : ((∏ i, (α i.succ).choose (γ i) : ℕ) : R)
              * matrixLinearDef_1458 (fun i => D i.succ) γ f
              * matrixLinearDef_1458 (fun i => D i.succ) (fun i => α i.succ - γ i) g
            = ((∏ i, (α i.succ).choose (γ i) : ℕ) : R)
              * (matrixLinearDef_1458 (fun i => D i.succ) γ f
                * matrixLinearDef_1458 (fun i => D i.succ) (fun i => α i.succ - γ i) g) :=
          mul_assoc _ _ _
        rw [hA, matrix_linear_eq_lem_6484, sum_mem_lem_850, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hcons j γ f, h_step_hyp_47708 j γ g, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        push_cast
        ring
      rw [matrix_linear_eq_lem_6566 D α (f * g), ih (fun i => D i.succ) (fun i => α i.succ),
        sum_mem_lem_700]
      refine Eq.trans (Finset.sum_congr rfl (fun γ _ => key γ)) ?_
      rw [Finset.sum_comm]
      exact (sum_mem_lem_518 (fun i : Fin (h + 1) => Finset.range (α i + 1))
        (fun β => ((∏ i, (α i).choose (β i) : ℕ) : R) * matrixLinearDef_1458 D β f *
          matrixLinearDef_1458 D (fun i => α i - β i) g)).symm

theorem sum_prod_mem_of_ideal_lem {h : ℕ} (D : Fin h → Derivation k R R) (J : Ideal R)
    (r s : ℕ) (α : Fin h → ℕ) (hα : ∑ i, α i = r + s) {f g : R}
    (hf : f ∈ J ^ r) (hg : g ∈ J ^ s) :
    matrixLinearDef_1458 D α (f * g) -
        ∑ β ∈ (Fintype.piFinset fun i => Finset.range (α i + 1)).filter
            (fun β => ∑ i, β i = r),
          ((∏ i, (α i).choose (β i) : ℕ) : R) * matrixLinearDef_1458 D β f *
            matrixLinearDef_1458 D (fun i => α i - β i) g ∈ J := by
  rw [sum_prod_mem_lem_68 D α f g,
    ← Finset.sum_filter_add_sum_filter_not
      (Fintype.piFinset fun i => Finset.range (α i + 1)) (fun β => ∑ i, β i = r),
    add_sub_cancel_left]
  refine Ideal.sum_mem _ ?_
  intro β hβ
  rw [Finset.mem_filter] at hβ
  obtain ⟨h_mem_hyp_1822, h_ne_zero_hyp_798⟩ := hβ
  have h_step_hyp_13420 : ∀ i, β i ≤ α i := fun i =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp h_mem_hyp_1822 i))
  have h1 : (∑ i, (α i - β i)) + ∑ i, β i = r + s := by
    rw [← hα, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (h_step_hyp_13420 i)
  by_cases hlt : ∑ i, β i < r
  · have hmem : matrixLinearDef_1458 D β f ∈ J ^ (r - ∑ i, β i) :=
      sum_mem_of_ideal_lem D J r hf β
    have hx : matrixLinearDef_1458 D β f ∈ J := by
      have hpos : 0 < r - ∑ i, β i := by omega
      exact Ideal.pow_le_self hpos.ne' hmem
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx)
  · have hmem : matrixLinearDef_1458 D (fun i => α i - β i) g ∈ J ^ (s - ∑ i, (α i - β i)) :=
      sum_mem_of_ideal_lem D J s hg (fun i => α i - β i)
    have hy : matrixLinearDef_1458 D (fun i => α i - β i) g ∈ J := by
      have hpos : 0 < s - ∑ i, (α i - β i) := by omega
      exact Ideal.pow_le_self hpos.ne' hmem
    exact Ideal.mul_mem_left _ _ hy

private theorem matrix_linear_eq_lem_12774 {A : Type*} (E : A → A) :
    ∀ (n : ℕ) (F : Fin n → A → A), (∀ (i : Fin n) (y : A), E (F i y) = F i (E y)) →
      ∀ x : A, E (Fin.foldr n F x) = Fin.foldr n F (E x) := by
  intro n
  induction n with
  | zero =>
      intro F _ x
      simp
  | succ n ih =>
      intro F hF x
      rw [Fin.foldr_succ, Fin.foldr_succ, hF 0,
        ih (fun i => F i.succ) (fun i y => hF i.succ y) x]

theorem matrix_linear_eq_lem_5470 {h : ℕ} (D : Fin h → Derivation k R R) (E : R → R)
    (hE : ∀ i : Fin h, ∀ x : R, E (D i x) = D i (E x)) (α : Fin h → ℕ) (x : R) :
    E (matrixLinearDef_1458 D α x) = matrixLinearDef_1458 D α (E x) := by
  have core_arithmetic_exists_lem_630 : ∀ (i : Fin h) (y : R),
      E ((⇑(D i))^[α i] y) = (⇑(D i))^[α i] (E y) := by
    intro i y
    have hc : Function.Commute E (⇑(D i) : R → R) := fun z => hE i z
    exact hc.iterate_right (α i) y
  show E (Fin.foldr h (fun i y => (⇑(D i))^[α i] y) x)
      = Fin.foldr h (fun i y => (⇑(D i))^[α i] y) (E x)
  exact matrix_linear_eq_lem_12774 E h (fun i y => (⇑(D i))^[α i] y) core_arithmetic_exists_lem_630 x

private theorem matrix_linear_eq_lem_9082 :
    ∀ (n : ℕ) (D : Fin n → Derivation k R R),
      (∀ i j : Fin n, ∀ x : R, D i (D j x) = D j (D i x)) →
      ∀ (α β : Fin n → ℕ) (x : R),
        matrixLinearDef_1458 D (α + β) x = matrixLinearDef_1458 D α (matrixLinearDef_1458 D β x) := by
  intro n
  induction n with
  | zero =>
      intro D _ α β x
      simp
  | succ n ih =>
      intro D hD α β x
      have key : ∀ (γ : Fin (n + 1) → ℕ) (y : R),
          matrixLinearDef_1458 D γ y =
            (⇑(D 0))^[γ 0]
              (matrixLinearDef_1458 (fun i : Fin n => D i.succ) (fun i : Fin n => γ i.succ) y) := by
        intro γ y
        exact Fin.foldr_succ (fun (i : Fin (n + 1)) (z : R) => (⇑(D i))^[γ i] z) y
      have h_step_hyp_57736 : ∀ (γ : Fin n → ℕ) (y : R),
          (⇑(D 0)) (matrixLinearDef_1458 (fun i : Fin n => D i.succ) γ y) =
            matrixLinearDef_1458 (fun i : Fin n => D i.succ) γ ((⇑(D 0)) y) := by
        intro γ y
        have hc : ∀ (i : Fin n) (z : R),
            (⇑(D 0)) ((⇑(D i.succ))^[γ i] z) = (⇑(D i.succ))^[γ i] ((⇑(D 0)) z) := by
          intro i z
          have hcomm : Function.Commute (⇑(D 0) : R → R) (⇑(D i.succ) : R → R) :=
            fun w => hD 0 i.succ w
          exact hcomm.iterate_right (γ i) z
        exact matrix_linear_eq_lem_12774 (⇑(D 0)) n (fun i z => (⇑(D i.succ))^[γ i] z) hc y
      have hcomm : ∀ (m : ℕ) (γ : Fin n → ℕ) (y : R),
          (⇑(D 0))^[m] (matrixLinearDef_1458 (fun i : Fin n => D i.succ) γ y) =
            matrixLinearDef_1458 (fun i : Fin n => D i.succ) γ ((⇑(D 0))^[m] y) := by
        intro m γ y
        have hc : Function.Commute (matrixLinearDef_1458 (fun i : Fin n => D i.succ) γ)
            (⇑(D 0) : R → R) := fun w => (h_step_hyp_57736 γ w).symm
        exact (hc.iterate_right m y).symm
      have hidx : (fun i : Fin n => (α + β) i.succ)
          = (fun i : Fin n => α i.succ) + (fun i : Fin n => β i.succ) := by
        funext i
        simp
      rw [key (α + β) x, hidx,
        ih (fun i : Fin n => D i.succ) (fun i j w => hD i.succ j.succ w)
          (fun i : Fin n => α i.succ) (fun i : Fin n => β i.succ) x,
        key β x, key α, Pi.add_apply, Function.iterate_add_apply,
        hcomm (β 0) (fun i : Fin n => α i.succ)
          (matrixLinearDef_1458 (fun i : Fin n => D i.succ) (fun i : Fin n => β i.succ) x)]

theorem matrix_linear_eq_lem_11306 {h : ℕ} (D : Fin h → Derivation k R R)
    (hD : ∀ i j : Fin h, ∀ x : R, D i (D j x) = D j (D i x)) (α β : Fin h → ℕ) (x : R) :
    matrixLinearDef_1458 D (α + β) x = matrixLinearDef_1458 D α (matrixLinearDef_1458 D β x) :=
  matrix_linear_eq_lem_9082 h D hD α β x

def matrixLinearDef_960 {h : ℕ} (i : Fin h) : Fin h → ℕ := fun j => if j = i then 1 else 0

@[simp]
theorem matrix_linear_eq_lem_8720 {h : ℕ} (i j : Fin h) :
    matrixLinearDef_960 i j = if j = i then 1 else 0 := rfl

theorem sum_ne_lem_18 {h : ℕ} (i : Fin h) : ∑ j, matrixLinearDef_960 i j = 1 := by
  simp [matrixLinearDef_960]

private theorem matrix_linear_eq_lem_10678 {A : Type*} :
    ∀ (n : ℕ) (F : Fin n → A → A) (i : Fin n) (f : A → A),
      (∀ j : Fin n, j ≠ i → ∀ y : A, F j y = y) → (∀ y : A, F i y = f y) →
      ∀ x : A, Fin.foldr n F x = f x := by
  intro n
  induction n with
  | zero =>
      intro F i
      exact i.elim0
  | succ m ih =>
      intro F i
      induction i using Fin.cases with
      | zero =>
          intro f coeff_ne_zero_of_val_lem heq x
          have hinner : Fin.foldr m (fun j : Fin m => F j.succ) x = x :=
            matrix_linear_eq_lem_4428 m (fun j : Fin m => F j.succ)
              (fun j y => coeff_ne_zero_of_val_lem j.succ (Fin.succ_ne_zero j) y) x
          rw [Fin.foldr_succ]
          show F 0 (Fin.foldr m (fun j : Fin m => F j.succ) x) = f x
          rw [hinner]
          exact heq x
      | succ j =>
          intro f coeff_ne_zero_of_val_lem heq x
          have hinner : Fin.foldr m (fun j' : Fin m => F j'.succ) x = f x :=
            ih (fun j' : Fin m => F j'.succ) j f
              (fun j' hj' y => coeff_ne_zero_of_val_lem j'.succ (fun hc => hj' (Fin.succ_injective m hc)) y)
              (fun y => heq y) x
          rw [Fin.foldr_succ]
          show F 0 (Fin.foldr m (fun j' : Fin m => F j'.succ) x) = f x
          rw [hinner]
          exact coeff_ne_zero_of_val_lem 0 (Ne.symm (Fin.succ_ne_zero j)) (f x)

theorem matrix_linear_eq_lem_12546 {h : ℕ} (D : Fin h → Derivation k R R) (i : Fin h) (x : R) :
    matrixLinearDef_1458 D (matrixLinearDef_960 i) x = D i x := by
  show Fin.foldr h (fun j y => (⇑(D j))^[matrixLinearDef_960 i j] y) x = D i x
  refine matrix_linear_eq_lem_10678 h (fun j y => (⇑(D j))^[matrixLinearDef_960 i j] y) i
    (⇑(D i)) ?_ ?_ x
  · intro j hj y
    simp [matrixLinearDef_960, hj]
  · intro y
    simp [matrixLinearDef_960]

private theorem matrix_linear_eq_lem_2318 {A : Type*} :
    ∀ (n : ℕ) (G G' : Fin n → A → A) (E : A → A) (i : Fin n),
      (∀ j : Fin n, j ≠ i → G' j = G j) →
      (∀ y : A, G' i y = E (G i y)) →
      (∀ (j : Fin n) (y : A), E (G j y) = G j (E y)) →
      ∀ x : A, Fin.foldr n G' x = E (Fin.foldr n G x) := by
  intro n
  induction n with
  | zero =>
      intro G G' E i
      exact i.elim0
  | succ m ih =>
      intro G G' E i
      induction i using Fin.cases with
      | zero =>
          intro coeff_ne_zero_of_val_lem heq hcomm x
          have h_eq_hyp_9734 : (fun j : Fin m => G' j.succ) = (fun j : Fin m => G j.succ) := by
            funext j
            exact coeff_ne_zero_of_val_lem j.succ (Fin.succ_ne_zero j)
          simp only [Fin.foldr_succ]
          rw [h_eq_hyp_9734, heq]
      | succ j =>
          intro coeff_ne_zero_of_val_lem heq hcomm x
          have hinner : Fin.foldr m (fun j' : Fin m => G' j'.succ) x
              = E (Fin.foldr m (fun j' : Fin m => G j'.succ) x) :=
            ih (fun j' : Fin m => G j'.succ) (fun j' : Fin m => G' j'.succ) E j
              (fun j' hj' => coeff_ne_zero_of_val_lem j'.succ (fun hc => hj' (Fin.succ_injective m hc)))
              (fun y => heq y) (fun j' y => hcomm j'.succ y) x
          have h0 : G' 0 = G 0 := coeff_ne_zero_of_val_lem 0 (Ne.symm (Fin.succ_ne_zero j))
          simp only [Fin.foldr_succ]
          rw [hinner, h0, hcomm 0]

theorem matrix_linear_eq_lem_5186 {h : ℕ} (D : Fin h → Derivation k R R)
    (hD : ∀ i j : Fin h, ∀ x : R, D i (D j x) = D j (D i x)) (α : Fin h → ℕ) (i : Fin h) (x : R) :
    matrixLinearDef_1458 D (α + matrixLinearDef_960 i) x = D i (matrixLinearDef_1458 D α x) := by
  show Fin.foldr h (fun j y => (⇑(D j))^[(α + matrixLinearDef_960 i) j] y) x
      = (⇑(D i)) (Fin.foldr h (fun j y => (⇑(D j))^[α j] y) x)
  refine matrix_linear_eq_lem_2318 h (fun j y => (⇑(D j))^[α j] y)
    (fun j y => (⇑(D j))^[(α + matrixLinearDef_960 i) j] y) (⇑(D i)) i ?_ ?_ ?_ x
  · intro j hj
    funext y
    simp [hj]
  · intro y
    have zmodDef_48 : (α + matrixLinearDef_960 i) i = α i + 1 := by simp
    show (⇑(D i))^[(α + matrixLinearDef_960 i) i] y = (⇑(D i)) ((⇑(D i))^[α i] y)
    rw [zmodDef_48, Function.iterate_succ_apply']
  · intro j y
    have hc : Function.Commute (⇑(D i) : R → R) (⇑(D j) : R → R) := fun z => hD i j z
    exact hc.iterate_right (α j) y

theorem matrix_linear_eq_lem_12056 {h : ℕ} (D : Fin h → Derivation k R R)
    (hD : ∀ i j : Fin h, ∀ x : R, D i (D j x) = D j (D i x)) (α : Fin h → ℕ) (i : Fin h) (x : R) :
    matrixLinearDef_1458 D (fun j => α j + matrixLinearDef_960 i j) x = D i (matrixLinearDef_1458 D α x) :=
  matrix_linear_eq_lem_5186 D hD α i x

theorem matrix_linear_eq_lem_9040 {h : ℕ} (D : Fin h → Derivation k R R)
    (hD : ∀ i j : Fin h, ∀ x : R, D i (D j x) = D j (D i x)) (α : Fin h → ℕ) (i : Fin h) (x : R) :
    matrixLinearDef_1458 D (α + matrixLinearDef_960 i) x = matrixLinearDef_1458 D α (D i x) := by
  rw [matrix_linear_eq_lem_11306 D hD α (matrixLinearDef_960 i) x, matrix_linear_eq_lem_12546 D i x]

end h_step_hyp_35688

end SchemesCurvesNs936
