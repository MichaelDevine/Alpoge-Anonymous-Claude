import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace aux_sym_8616

theorem eq_of_valuation_lem_182 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    aux_sym_4 w (u ∘ π) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem eq_of_valuation_derivation_lem_140 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) (a b : Fin 4) :
    pp D w (u ∘ π) a b = pp D w u (π a) (π b) := by
  simp only [pp, eq_of_valuation_lem_182]; rfl

def auxDef_9531 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem aux_eq_lem_1876 : auxDef_9531 0 = 2 := by decide
theorem aux_eq_lem_14517 : auxDef_9531 1 = 3 := by decide
theorem aux_eq_zero_lem_1915 : auxDef_9531 2 = 0 := by decide
theorem aux_eq_lem_1451 : auxDef_9531 3 = 1 := by decide

theorem eq_of_valuation_derivation_lem_167 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ ((σ * auxDef_9531 : Perm (Fin 4)) : Fin 4 → Fin 4)) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6
  rw [eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140]
  simp only [Perm.coe_mul, Function.comp_apply, aux_eq_lem_1876, aux_eq_lem_14517, aux_eq_zero_lem_1915, aux_eq_lem_1451]
  exact max_comm _ _

theorem eq_of_derivation_lem_81 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_5167.aux_sym_6426.aux_sym_165 D (x / y) = D x / x - D y / y := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem sum_eq_zero_of_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (b : Fin 4) :
    ∑ i, u i * (D (u i) / u i - D (u b) / u b) = 0 := by
  have h1 : ∀ i, u i * (D (u i) / u i - D (u b) / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [mul_sub]
    congr 1
    field_simp [h_step_2799.ne i]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, h_step_2799.eq, map_zero,
    zero_mul, sub_zero]

theorem aux_le_lem_5693 {A B C E e1 e2 aux_sym_7858 : Γ} (hA : A ≠ 0) (hC : C ≤ A) (hE : E ≤ A)
    (h : A * e1 ≤ max (C * e2) (E * aux_sym_7858)) :
    A * B * e1 ^ 7 ≤ max (C * B * e2 ^ 7) (E * B * aux_sym_7858 ^ 7) := by
  have key : ∀ X e : Γ, X ≤ A → A * e1 ≤ X * e → A * B * e1 ^ 7 ≤ X * B * e ^ 7 := by
    intro X e hX h1
    have hpos : (0 : Γ) < A ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ hA)
    have h7 : ∀ Y : Γ, Y ^ 7 = Y ^ 6 * Y := fun Y => pow_succ Y 6
    have h_step_44587 : A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := by
      rw [mul_pow, h7 A]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    have h_step_21217 : B * (X * e) ^ 7 = X ^ 6 * (X * B * e ^ 7) := by
      rw [mul_pow, h7 X]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    apply le_of_mul_le_mul_left _ hpos
    calc A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := h_step_44587
      _ ≤ B * (X * e) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h1 7)
      _ = X ^ 6 * (X * B * e ^ 7) := h_step_21217
      _ ≤ A ^ 6 * (X * B * e ^ 7) := mul_le_mul' (pow_le_pow_left' hX 6) le_rfl
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (key C e2 hC h)
  · exact le_max_of_le_right (key E aux_sym_7858 hE h)

theorem aux_le_lem_3191 {A B C e1 e2 aux_sym_7858 : Γ} (hA : A ≤ C) (hB : B ≤ C) (h : e1 ≤ max e2 aux_sym_7858) :
    A * B * e1 ^ 7 ≤ max (A * C * e2 ^ 7) (C * B * aux_sym_7858 ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' le_rfl hB) (pow_le_pow_left' h 7))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' hA le_rfl) (pow_le_pow_left' h 7))

theorem le_of_valuation_derivation_lem_310 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (a b c d : Fin 4)
    (hcov : ∀ m : Fin 4, m = a ∨ m = b ∨ m = c ∨ m = d)
    (hPb : u a * (D (u a) / u a - D (u b) / u b) + u c * (D (u c) / u c - D (u b) / u b)
      + u d * (D (u d) / u d - D (u b) / u b) = 0)
    (hPa : u b * (D (u b) / u b - D (u a) / u a) + u c * (D (u c) / u c - D (u a) / u a)
      + u d * (D (u d) / u d - D (u a) / u a) = 0) :
    pp D w u a b ≤
      max (max (pp D w u a c) (pp D w u c b)) (max (pp D w u a d) (pp D w u d b)) := by
  have hpp : ∀ x y, pp D w u x y =
      w (u x) * w (u y) * w (D (u x) / u x - D (u y) / u y) ^ 7 / aux_sym_4 w u ^ 2 := by
    intro x y
    unfold pp
    rw [eq_of_derivation_lem_81 D (h_step_2799.ne x) (h_step_2799.ne y), map_mul, map_mul, map_pow]
  have hmono : Monotone (fun x : Γ => x / aux_sym_4 w u ^ 2) := fun x y h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  have aux_sym_3668 : ∀ x y : Γ, max (x / aux_sym_4 w u ^ 2) (y / aux_sym_4 w u ^ 2) = max x y / aux_sym_4 w u ^ 2 :=
    fun x y => (hmono.map_max (a := x) (b := y)).symm
  rw [hpp a b, hpp a c, hpp c b, hpp a d, hpp d b, aux_sym_3668, aux_sym_3668, aux_sym_3668]
  apply hmono
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hmax : ∀ i, w (u i) ≤ w (u m) := fun i => by
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    rw [hm] at this
    exact this
  have aux_sym_8036 : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (h_step_2799.ne i)
  set va := D (u a) / u a
  set vb := D (u b) / u b
  set aux_sym_5049 := D (u c) / u c
  set aux_sym_10892 := D (u d) / u d
  rcases hcov m with h | h | h | h <;> rw [h] at hmax
  · have aux_sym_7039 : w (u a) * w (va - vb) ≤ max (w (u c) * w (aux_sym_5049 - vb)) (w (u d) * w (aux_sym_10892 - vb)) := by
      have e : u a * (va - vb) = -(u c * (aux_sym_5049 - vb) + u d * (aux_sym_10892 - vb)) := by
        linear_combination hPb
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := aux_le_lem_5693 (B := w (u b)) (aux_sym_8036 a) (hmax c) (hmax d) aux_sym_7039
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)))
  · have aux_sym_7039 : w (u b) * w (vb - va) ≤ max (w (u c) * w (aux_sym_5049 - va)) (w (u d) * w (aux_sym_10892 - va)) := by
      have e : u b * (vb - va) = -(u c * (aux_sym_5049 - va) + u d * (aux_sym_10892 - va)) := by
        linear_combination hPa
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := aux_le_lem_5693 (B := w (u a)) (aux_sym_8036 b) (hmax c) (hmax d) aux_sym_7039
    rw [Valuation.map_sub_swap w vb va, Valuation.map_sub_swap w aux_sym_5049 va,
      Valuation.map_sub_swap w aux_sym_10892 va, mul_comm (w (u b)) (w (u a)),
      mul_comm (w (u c)) (w (u a)), mul_comm (w (u d)) (w (u a))] at this
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
  · have h_step_35581 : w (va - vb) ≤ max (w (va - aux_sym_5049)) (w (aux_sym_5049 - vb)) := by
      have e : va - vb = (va - aux_sym_5049) + (aux_sym_5049 - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_left (aux_le_lem_3191 (hmax a) (hmax b) h_step_35581)
  · have h_step_35581 : w (va - vb) ≤ max (w (va - aux_sym_10892)) (w (aux_sym_10892 - vb)) := by
      have e : va - vb = (va - aux_sym_10892) + (aux_sym_10892 - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_right (aux_le_lem_3191 (hmax a) (hmax b) h_step_35581)

theorem eq_of_valuation_derivation_lem_275 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (i j : Fin 3)
    (hi : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u)
    (hj : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 j u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) : i = j := by
  have hsym : ∀ a b, pp D w u b a = pp D w u a b := by
    intro a b
    unfold pp
    rw [eq_of_derivation_lem_81 D (h_step_2799.ne b) (h_step_2799.ne a),
      eq_of_derivation_lem_81 D (h_step_2799.ne a) (h_step_2799.ne b), map_mul, map_mul, map_pow, map_mul,
      map_mul, map_pow, Valuation.map_sub_swap, mul_comm (w (u b))]
  have hdiag : ∀ a, pp D w u a a = 0 := by
    intro a
    unfold pp
    rw [div_self (h_step_2799.ne a)]
    unfold aux_sym_5167.aux_sym_6426.aux_sym_165
    simp
  have aux_sym_3508 := hsym 0 1
  have h_step_47897 := hsym 0 2
  have h_step_11724 := hsym 0 3
  have h_step_22122 := hsym 1 3
  have h_step_49911 := hsym 2 1
  have f32 := hsym 2 3
  have h_step_6830 := le_of_valuation_derivation_lem_310 D u h_step_2799 w 0 1 2 3 (by decide)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_step_31089 := le_of_valuation_derivation_lem_310 D u h_step_2799 w 2 3 0 1 (by decide)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_step_43414 := le_of_valuation_derivation_lem_310 D u h_step_2799 w 0 2 1 3 (by decide)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 2; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_step_38335 := le_of_valuation_derivation_lem_310 D u h_step_2799 w 1 3 0 2 (by decide)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 1; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_step_2715 := le_of_valuation_derivation_lem_310 D u h_step_2799 w 0 3 1 2 (by decide)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_step_30990 := le_of_valuation_derivation_lem_310 D u h_step_2799 w 2 1 0 3 (by decide)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_of_derivation_lem_3 D u h_step_2799 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have aux_sym_6142 : max (pp D w u 0 1) (pp D w u 2 3) ≤
      max (max (pp D w u 0 2) (pp D w u 1 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans h_step_6830 ?_) (le_trans h_step_31089 ?_) <;>
      simp only [aux_sym_3508, h_step_47897, h_step_11724, h_step_22122, h_step_49911, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have aux_sym_6640 : max (pp D w u 0 2) (pp D w u 1 3) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans h_step_43414 ?_) (le_trans h_step_38335 ?_) <;>
      simp only [aux_sym_3508, h_step_47897, h_step_11724, h_step_22122, h_step_49911, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have aux_sym_969 : max (pp D w u 0 3) (pp D w u 2 1) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 2) (pp D w u 1 3)) := by
    refine max_le (le_trans h_step_2715 ?_) (le_trans h_step_30990 ?_) <;>
      simp only [aux_sym_3508, h_step_47897, h_step_11724, h_step_22122, h_step_49911, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have h_step_8279 : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ≤ max (max (max (pp D w u 0 1) (pp D w u 2 3))
      (max (pp D w u 0 2) (pp D w u 1 3))) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, b⟩ := c
    rcases h_step_8279 a with rfl | rfl | rfl | rfl <;> rcases h_step_8279 b with rfl | rfl | rfl | rfl <;>
      simp only [hdiag, aux_sym_3508, h_step_47897, h_step_11724, h_step_22122, h_step_49911, f32, zero_le, le_max_iff, le_refl, true_or,
        or_true]
  have aux_sym_1930 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6 aux_sym_7863
    rw [eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140]
    rfl
  have hn1 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6 aux_sym_7863
    rw [eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140]
    rfl
  have hn2 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6 aux_sym_7863
    rw [eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140]
    rfl
  have hc3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hc3 i with rfl | rfl | rfl <;> rcases hc3 j with rfl | rfl | rfl <;>
  first
  | rfl
  | (rw [aux_sym_1930, hn1, hn2] at * <;> skip
     first
     | exact absurd hep (not_le.mpr (max_lt (max_lt hi hj) (lt_of_le_of_lt aux_sym_969 (max_lt hi hj))))
     | exact absurd hep (not_le.mpr (max_lt (max_lt hj hi) (lt_of_le_of_lt aux_sym_969 (max_lt hj hi))))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hi (lt_of_le_of_lt aux_sym_6640 (max_lt hi hj))) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hj (lt_of_le_of_lt aux_sym_6640 (max_lt hj hi))) hi))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt aux_sym_6142 (max_lt hi hj)) hi) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt aux_sym_6142 (max_lt hj hi)) hj) hi)))

theorem aux_iff_lem_1604 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b ≤ aux_sym_9748 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem aux_iff_lem_1449 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b < aux_sym_9748 a) := by
  rw [← not_le, aux_iff_lem_1604 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (aux_sym_6360 a) (aux_sym_6360 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> linarith

theorem lt_of_derivation_lem_58 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) {g h : F} (H : S.aux_sym_6643 g < S.aux_sym_6643 h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [aux_iff_lem_1449 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.aux_sym_4058, S.aux_sym_4058]; exact lt_irrefl _)

theorem mem_of_list_lem_33 {F : Type} [Field F] {L : List F} {N : ℕ} {g x : F}
    (hg : g ∈ auxDef_1897 N L) (hx : x ∈ L) (hx0 : x ≠ 0) (k : ℤ) :
    g * x ^ k ∈ auxDef_1897 (N + k.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
  refine ⟨(e + Pi.single i k : Fin L.length → ℤ), fun j => ?_, ?_⟩
  · have := he j
    have := abs_nonneg k
    by_cases hj : j = i
    · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
      have := abs_add_le (e j) k
      push_cast; linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]; push_cast; linarith
  · have h1 : ∀ j, L.get j ^ ((e + Pi.single i k : Fin L.length → ℤ) j) =
        L.get j ^ e j * L.get j ^ ((Pi.single i k : Fin L.length → ℤ) j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply]; exact zpow_add₀ hx0 _ _
      · simp [Pi.single_eq_of_ne hj]
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp

theorem mem_of_list_lem_26 {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ auxDef_1897 N L) : g⁻¹ ∈ auxDef_1897 N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun j => by simpa using he j, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem mem_of_list_lem_70 {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {g : F}
    (hg : g ∈ auxDef_1897 N L) : g ∈ auxDef_1897 M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by exact_mod_cast h), rfl⟩

theorem of_derivation_lem_294 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨d, d', e⟩ := e
      exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem iff_of_valuation_derivation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4) :
    pp D w u c d < pp D w u a b ↔
      w (u c * u d * aux_sym_165 D (u c / u d) ^ 7) < w (u a * u b * aux_sym_165 D (u a / u b) ^ 7) := by
  have hn : aux_sym_4 w u ≠ 0 := by
    have h0 : w (u 0) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu 0))) h0)
  unfold pp
  exact div_lt_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hn))

theorem lt_of_valuation_derivation_lem_44 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (v v' : Valuation F Γ)
    (hT : ∀ a b c d : Fin 4, u a * u b * aux_sym_165 D (u a / u b) ^ 7 ≠ 0 →
      v (u c * u d * aux_sym_165 D (u c / u d) ^ 7) < v (u a * u b * aux_sym_165 D (u a / u b) ^ 7) →
      v' (u c * u d * aux_sym_165 D (u c / u d) ^ 7) < v' (u a * u b * aux_sym_165 D (u a / u b) ^ 7))
    (i : Fin 3) (h : aux_sym_5167.aux_sym_6426.aux_sym_6 D v (aux_sym_7863 i u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D v u) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D v' (aux_sym_7863 i u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D v' u := by
  obtain ⟨aux_sym_1303, -, hab⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D v u c.1 c.2)
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D v u = pp D v u aux_sym_1303.1 aux_sym_1303.2 := hab
  have key : ∀ c d, pp D v u c d < aux_sym_5167.aux_sym_6426.aux_sym_2 D v u →
      pp D v' u c d < aux_sym_5167.aux_sym_6426.aux_sym_2 D v' u := by
    intro c d hcd
    rw [hep] at hcd
    have hX : u aux_sym_1303.1 * u aux_sym_1303.2 * aux_sym_165 D (u aux_sym_1303.1 / u aux_sym_1303.2) ^ 7 ≠ 0 := by
      intro h0
      have : pp D v u aux_sym_1303.1 aux_sym_1303.2 = 0 := by simp [pp, h0]
      rw [this] at hcd
      exact not_lt_zero hcd
    refine lt_of_lt_of_le ((iff_of_valuation_derivation_lem_9 D v' u hu _ _ c d).2
      (hT _ _ c d hX ((iff_of_valuation_derivation_lem_9 D v u hu _ _ c d).1 hcd))) ?_
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D v' u c.1 c.2) (Finset.mem_univ aux_sym_1303)
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 at h ⊢
  unfold aux_sym_7863 at h ⊢
  rw [eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140] at h ⊢
  exact max_lt (key _ _ (lt_of_le_of_lt (le_max_left _ _) h))
    (key _ _ (lt_of_le_of_lt (le_max_right _ _) h))

theorem mem_of_derivation_lem_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4)
    (hab : aux_sym_165 D (u a / u b) ≠ 0) (hcd : aux_sym_165 D (u c / u d) ≠ 0) :
    u a * u b * aux_sym_165 D (u a / u b) ^ 7 / (u c * u d * aux_sym_165 D (u c / u d) ^ 7) ∈ finsetDef_285 D δ q u := by
  have hu' : ∀ a, u a ∈ aux_sym_1281 D δ u := fun a => by
    simp only [aux_sym_1281, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
  have hom : ∀ a b, aux_sym_165 D (u a / u b) ∈ aux_sym_1281 D δ u := fun a b => by
    simp only [aux_sym_1281, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inr ⟨a, Or.inl (Or.inr ⟨b, rfl⟩)⟩)
  have hL : ∀ {x : F}, x ∈ aux_sym_1281 D δ u → x ∈ aux_sym_1281 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => listDef D δ q (u ∘ σ) :=
    fun h => List.mem_append_left _ h
  have h1 : (1 : F) ∈ auxDef_1897 0 (aux_sym_1281 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => listDef D δ q (u ∘ σ)) :=
    ⟨0, fun _ => by simp, by simp⟩
  have hm := mem_of_list_lem_33 (mem_of_list_lem_33 (mem_of_list_lem_33
    (mem_of_list_lem_33 (mem_of_list_lem_33 (mem_of_list_lem_33 h1
      (hL (hu' a)) (hu a) 1) (hL (hu' b)) (hu b) 1) (hL (hom a b)) hab 7)
      (hL (hu' c)) (hu c) (-1)) (hL (hu' d)) (hu d) (-1)) (hL (hom c d)) hcd (-7)
  have he : u a * u b * aux_sym_165 D (u a / u b) ^ 7 / (u c * u d * aux_sym_165 D (u c / u d) ^ 7) =
      1 * u a ^ (1 : ℤ) * u b ^ (1 : ℤ) * aux_sym_165 D (u a / u b) ^ (7 : ℤ) * u c ^ (-1 : ℤ) *
        u d ^ (-1 : ℤ) * aux_sym_165 D (u c / u d) ^ (-7 : ℤ) := by
    simp only [zpow_neg, zpow_ofNat]
    ring
  rw [he]
  exact mem_of_list_lem_70 (by norm_num) hm

theorem of_derivation_lem_233 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (B : Set F) (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') (a b c d : Fin 4)
    (hX : u a * u b * aux_sym_165 D (u a / u b) ^ 7 ≠ 0)
    (hlt : (C.S e.1).w e.2 (u c * u d * aux_sym_165 D (u c / u d) ^ 7) <
      (C.S e.1).w e.2 (u a * u b * aux_sym_165 D (u a / u b) ^ 7)) :
    (C.S e'.1).w e'.2 (u c * u d * aux_sym_165 D (u c / u d) ^ 7) <
      (C.S e'.1).w e'.2 (u a * u b * aux_sym_165 D (u a / u b) ^ 7) := by
  set v := (C.S e.1).w e.2
  set v' := (C.S e'.1).w e'.2
  have hX' : v' (u a * u b * aux_sym_165 D (u a / u b) ^ 7) ≠ 0 := (Valuation.ne_zero_iff _).2 hX
  by_cases hY : u c * u d * aux_sym_165 D (u c / u d) ^ 7 = 0
  · rw [hY, map_zero]
    exact zero_lt_iff.2 hX'
  have hab : aux_sym_165 D (u a / u b) ≠ 0 := fun h => hX (by simp [h])
  have hcd : aux_sym_165 D (u c / u d) ≠ 0 := fun h => hY (by simp [h])
  have hmem := mem_of_derivation_lem_25 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u hu a b c d hab hcd
  obtain ⟨-, -, len, -, hE⟩ := C.edge e e' he
  have hiff := (hE _ hmem).2.2
  have h_step_33655 : 0 < v (u c * u d * aux_sym_165 D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  have h_step_33296 : 0 < v' (u c * u d * aux_sym_165 D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  rw [map_div₀, map_div₀, div_le_one₀ h_step_33655, div_le_one₀ h_step_33296] at hiff
  exact not_le.1 fun h => (not_le.2 hlt) (hiff.2 h)

theorem lt_of_valuation_derivation_lem_40 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (B : Set F) (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u)
    (hdisj : ∀ (w : Valuation F Γ) (i j : Fin 3), aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u →
      aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 j u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u → i = j)
    (aux_sym_5944 : ∀ x, auxDef_5698 D (C.S x).aux_sym_6643 u) :
    ∃ i : Fin 3, ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (aux_sym_7863 i u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u := by
  have hu := h_step_2799.ne
  obtain ⟨i, hi⟩ := aux_sym_5944 C.root
  have dir : ∀ (x : C.V) (d : (C.S x).Dir) (k : Fin 3),
      aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (aux_sym_7863 k u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u →
      aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S x).w d) (aux_sym_7863 k u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S x).w d) u :=
    fun x d k => lt_of_valuation_derivation_lem_44 D u hu _ _
      (fun _ _ _ _ _ h => lt_of_derivation_lem_58 (C.S x) d h) k
  refine ⟨i, fun y => of_derivation_lem_294 C
    (fun x => aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (aux_sym_7863 i u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u) ?_ hi y⟩
  intro e e' he hP
  obtain ⟨j, hj⟩ := aux_sym_5944 e'.1
  have h2 := lt_of_valuation_derivation_lem_44 D u hu _ _
    (fun a b c d hX h => of_derivation_lem_233 D u hu B C e e' he a b c d hX h) i (dir e.1 e.2 i hP)
  obtain rfl := hdisj _ i j h2 (dir e'.1 e'.2 j hj)
  exact hj

theorem aux_sym_6484 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b ≤ aux_sym_9748 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem aux_iff_lem_1278 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b < aux_sym_9748 a) := by
  rw [← not_le, aux_sym_6484 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (aux_sym_6360 a) (aux_sym_6360 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem lt_of_derivation_lem_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : aux_sym_348 p K F D) (d : S.Dir) {g h : F}
    (H : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [aux_iff_lem_1278 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.aux_sym_4058, S.aux_sym_4058]; exact lt_irrefl _)

theorem of_derivation_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  aux_sym_8187 := have ⟨i, j, h⟩ := s.aux_sym_8187; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem of_derivation_lem_273 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T)
    (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem nonempty_of_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T)
    {u : Fin 4 → F} (s : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B) (x : C.V) :
    Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.aux_sym_8187
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  of_derivation_lem_273 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem prod_eq_of_valuation_lem_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    aux_sym_344 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold aux_sym_344
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem aux_le_lem_8666 {X N Y : Γ} (hX : aux_sym_9748 X = 0) (hY : aux_sym_9748 Y = 0) (hl : aux_sym_6360 X = aux_sym_6360 N)
    (hN : N ≤ Y) (h_step_34582 : X ≠ 0 → N ≠ 0) : X ≤ Y := by
  rcases eq_or_ne X 0 with rfl | h_step_54353
  · exact zero_le
  have aux_sym_6804 := h_step_34582 h_step_54353
  have h_step_33655 : Y ≠ 0 := fun h => aux_sym_6804 (le_antisymm (h ▸ hN) zero_le)
  have h1 : aux_sym_6360 N ≤ aux_sym_6360 Y := by
    rcases (aux_sym_6484 aux_sym_6804 h_step_33655).1 hN with c | ⟨c, -⟩
    exacts [c.le, c.le]
  rcases (hl ▸ h1).lt_or_eq with c | c
  · exact (aux_sym_6484 h_step_54353 h_step_33655).2 (.inl c)
  · exact (aux_sym_6484 h_step_54353 h_step_33655).2 (.inr ⟨c, by rw [hX, hY]⟩)

theorem exists_of_derivation_lem_7 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) :
    ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u := by
  intro x
  obtain ⟨t, ht, -, -⟩ := C.fld_2792 x
  have h2 : (C.S x).aux_sym_6643 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, aux_sym_2439⟩ := hG.1.1.1 K F D u h_step_2799 (C.S x).aux_sym_6643 (C.S x).δ0 t h2 (C.S x).aux_sym_1668 ht.1
  refine ⟨q0, aux_sym_2439, fun σ E hE => ?_⟩
  obtain ⟨h_step_12408, h_step_16608, -⟩ := hG.1.2.1 K F D u h_step_2799 (C.S x).aux_sym_6643 (C.S x).δ0 q0 h2 (C.S x).aux_sym_1668 aux_sym_2439
  obtain ⟨d⟩ := nonempty_of_derivation_lem_2 C h_step_2799 hB x
  have aux_sym_5488 : (C.S x).w d 2 < 1 := by
    have := lt_of_derivation_lem_136 (C.S x) d (g := 2) (h := 1) (by simpa using h2)
    simpa using this
  have hex := (hG.1.2.2.2.1 K F D u h_step_2799 ((C.S x).w d) ((C.S x).δ d) (C.q x d) aux_sym_5488
    ((C.S x).ap d) (C.frob x d)).1 (σ 0)
  have hex' : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      auxDef_4460 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h1, h2⟩ := hex
    exact ⟨⟨τ, E'⟩, h1, h2⟩
  obtain ⟨Y, h_step_33655, h_step_36776, h_step_16686⟩ := ((hT.2 x).2 (σ 0) d).2 (Set.notMem_empty _)
  have h_step_48919 : aux_sym_8261 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0) =
      aux_sym_344 ((C.S x).w d) (u ∘ hex'.choose.1) hex'.choose.2 := by
    unfold aux_sym_8261; rw [dif_pos hex']
  set c := hex'.choose with h_step_47321
  have hc : c.1 0 = σ 0 ∧ auxDef_4460 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 :=
    hex'.choose_spec
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
    funext i; simp
  have h_step_30175 := hG.1.2.2.2.2.1 K F D (u ∘ σ) (of_derivation_lem_14 h_step_2799 σ) (C.S x) q0 (C.q x)
    ⟨t, ht⟩ aux_sym_2439 (C.frob x) d (σ⁻¹ * c.1) E c.2 (by simp [Perm.mul_apply, hc.1]) hE
    (hcomp ▸ hc.2)
  rw [h_step_16608 σ] at h_step_30175
  have hX : aux_sym_344 (C.S x).aux_sym_6643 (u ∘ σ) c.2 ≤ Y := by
    have e1 : aux_sym_344 (C.S x).aux_sym_6643 (u ∘ σ) c.2 = aux_sym_344 (C.S x).aux_sym_6643 (u ∘ c.1) c.2 := by
      rw [prod_eq_of_valuation_lem_2, prod_eq_of_valuation_lem_2, hc.1]
    rw [e1]
    refine aux_le_lem_8666 (N := aux_sym_8261 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0))
      ?_ h_step_33655 ?_ h_step_36776 ?_
    · unfold aux_sym_344; rw [← map_pow]; exact (C.S x).aux_sym_4058 _
    · rw [h_step_48919]; unfold aux_sym_344; rw [← map_pow, ← map_pow, (C.S x).size]
    · rw [h_step_48919]; unfold aux_sym_344; rw [← map_pow, ← map_pow]
      intro h h'
      exact h ((map_eq_zero _).2 ((map_eq_zero _).1 h'))
  have hlt : (C.S x).aux_sym_6643 2 ^ 49 * aux_sym_5734 D (C.S x).aux_sym_6643 (C.S x).δ0 u <
      aux_sym_5734 D (C.S x).aux_sym_6643 (C.S x).δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.2 h_step_12408) (pow_lt_one₀ zero_le h2 (by norm_num))
  have h_step_42058 : (C.S x).aux_sym_6643 E ≤ (C.S x).aux_sym_6643 (E - c.2) ∨ (C.S x).aux_sym_6643 E ≤ (C.S x).aux_sym_6643 c.2 := by
    have := (C.S x).aux_sym_6643.map_add (E - c.2) c.2
    rw [sub_add_cancel] at this
    exact le_max_iff.1 this
  rw [prod_eq_of_valuation_lem_2] at h_step_30175 hX ⊢
  rcases h_step_42058 with h | h
  · exact lt_of_le_of_lt (le_trans (by gcongr) h_step_30175) hlt
  · exact lt_of_le_of_lt (le_trans (by gcongr) hX) h_step_16686

theorem of_sum_lem_19 {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (hsum : ∑ᶠ d, f d = 0) (n : ℤ) (a : ι) (h : ∀ d, d ≠ a → n ∣ f d) : n ∣ f a := by
  have hsub : Function.support f ⊆ ↑(insert a hfin.toFinset) := by
    intro d hd
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Or.inr hd
  rw [finsum_eq_sum_of_support_subset f hsub,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self a _)] at hsum
  have h_step_12352 : n ∣ ∑ d ∈ (insert a hfin.toFinset).erase a, f d :=
    Finset.dvd_sum fun d hd => h d (Finset.ne_of_mem_erase hd)
  have h0 : n ∣ f a + ∑ d ∈ (insert a hfin.toFinset).erase a, f d := by rw [hsum]; exact dvd_zero n
  exact (dvd_add_left h_step_12352).mp h0

theorem of_derivation_lem_271 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (B : Set F) (T : (F → F) → (F → F) → Set F) (C : AuxNs2334 D B T) (g : F)
    (hg : ∀ x d, g ∈ T ((C.S x).δ d) (C.q x d)) (n : ℤ) (aux_sym_3475 : (Σ x, (C.S x).Dir) → Prop)
    (h_step_1592 : ∀ e e', C.Edge e e' → e.2 ∉ C.aux_sym_3986 e.1 → aux_sym_3475 e → ∀ d, d ≠ e'.2 → aux_sym_3475 ⟨e'.1, d⟩)
    (h_step_38439 : ∀ e, (¬ ∃ e', C.Edge e e') → aux_sym_3475 e → n ∣ aux_sym_9748 ((C.S e.1).w e.2 g)) :
    ∀ e, e.2 ∉ C.aux_sym_3986 e.1 → aux_sym_3475 e → n ∣ aux_sym_9748 ((C.S e.1).w e.2 g) := by
  suffices H : ∀ m, ∀ e : (Σ x, (C.S x).Dir), C.height e.1 = m → e.2 ∉ C.aux_sym_3986 e.1 → aux_sym_3475 e →
      n ∣ aux_sym_9748 ((C.S e.1).w e.2 g) from fun e => H _ e rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e hm he hP
  by_cases hE : ∃ e', C.Edge e e'
  · obtain ⟨e', hee'⟩ := hE
    rcases C.side e e' hee' with hx | ⟨h_step_36500, hlt⟩
    · exact absurd hx he
    obtain ⟨-, -, len, -, aux_sym_1338⟩ := C.edge e e' hee'
    have h1 := (aux_sym_1338 g (hg e.1 e.2)).1
    have hd : n ∣ aux_sym_9748 ((C.S e'.1).w e'.2 g) := by
      refine of_sum_lem_19 (fun d => aux_sym_9748 ((C.S e'.1).w d g)) ((C.S e'.1).fin g)
        ((C.S e'.1).sum g) n e'.2 fun d hd => ?_
      refine ih (C.height e'.1) (hm ▸ hlt) ⟨e'.1, d⟩ rfl ?_ (h_step_1592 e e' hee' he hP d hd)
      show d ∉ C.aux_sym_3986 e'.1
      rw [h_step_36500, Set.mem_singleton_iff]
      exact hd
    have h2 : aux_sym_9748 ((C.S e.1).w e.2 g) = -aux_sym_9748 ((C.S e'.1).w e'.2 g) := by rw [h1]; ring
    rw [h2]
    exact (dvd_neg).mpr hd
  · exact h_step_38439 e hE hP

def valuationAlgHomDef_4 (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : Prop :=
  w (u (σ 0)) = w (u (σ 1)) ∧ w (u (σ 0)) < aux_sym_4 w u ∧
    ∀ c : K, ¬ w (u (σ 0) / u (σ 1) - algebraMap K F c) < 1

namespace aux_sym_4860

theorem aux_iff_lem_598 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b ≤ aux_sym_9748 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem aux_iff_lem_1871 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b < aux_sym_9748 a) := by
  rw [← not_le, aux_iff_lem_598 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (aux_sym_6360 a) (aux_sym_6360 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem mem_of_list_lem_25 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F}
    (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ auxDef_1897 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem mem_of_derivation_lem_36 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_1281
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem mem_of_derivation_lem_33 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) : u a / u b ∈ finsetDef_285 D δ q u :=
  mem_of_list_lem_25 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem_36 D δ u a))
    (List.mem_append_left _ (mem_of_derivation_lem_36 D δ u b)) (hu b)

theorem lt_of_derivation_lem_87 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (d : S.Dir) {g h : F} (H : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [aux_iff_lem_1871 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.aux_sym_4058, S.aux_sym_4058]; exact lt_irrefl _)

theorem le_of_derivation_lem_72 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.aux_sym_6643 g ≤ S.aux_sym_6643 h :=
  not_lt.1 fun c => absurd H (not_le.2 (lt_of_derivation_lem_87 S d c))

theorem of_derivation_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem of_derivation_lem_161 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (s : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  aux_sym_8187 := have ⟨i, j, h⟩ := s.aux_sym_8187; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_zero_of_derivation_lem_55 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (h : D (b / a) = 0) : D (a / b) = 0 := by
  rw [← inv_div, Derivation.leibniz_inv, h]; simp

theorem lt_of_valuation_derivation_lem_72 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (hl : AuxNs1402 D w δ q u) (σ : Perm (Fin 4))
    (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) < aux_sym_43 w (u ∘ σ) ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) ∧
      (¬ aux_sym_7087 D w (u ∘ σ) → aux_sym_43 w (u ∘ σ) < 1) := by
  have aux_sym_4750 := of_derivation_lem_161 h_step_2799 σ
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [eq_of_valuation_derivation_lem_140]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w (u ∘ σ) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [eq_of_valuation_derivation_lem_140] using h
  have hS := hG.1.2.1 K F D u h_step_2799 w δ q hw hap hq
  have aux_sym_8976 : aux_sym_5167.aux_sym_6426.AuxNs1402 D w δ q (u ∘ σ) := fun σ' E h => by
    rw [hS.2.1 σ]
    exact hl (σ * σ') E h
  obtain ⟨h1, h2, -⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) aux_sym_4750 w δ q hw hap hq aux_sym_8976 (by rw [hep]; exact hz)
  exact ⟨h1, fun hn => (h2 hn).1⟩

theorem alg_hom_lt_of_valuation_derivation_lem (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (w : Valuation F Γ)
    (hN : ¬ aux_sym_7087 D w v → aux_sym_43 w v < 1) (h0 : w (v 0) = aux_sym_4 w v) (h1 : w (v 1) = aux_sym_4 w v) :
    ∃ c : K, w (v 0 / v 1 - algebraMap K F c) < 1 := by
  have hv1 : v 1 ≠ 0 := h_step_2799.ne 1
  have hA : aux_sym_4 w v ≠ 0 := by rw [← h1]; exact (Valuation.ne_zero_iff w).2 hv1
  have key : w (v 0 + v 1) < w (v 1) := by
    by_cases hn : aux_sym_7087 D w v
    · exact hn.2.1
    have hs := hN hn
    have hM : max (w (v 2)) (w (v 3)) < aux_sym_4 w v := by
      by_contra hc
      rw [not_lt] at hc
      apply (lt_irrefl (1 : Γ))
      have : aux_sym_43 w v = 1 := by
        unfold aux_sym_43
        rw [h0, h1, max_self, min_eq_left hc, div_self hA]
      rwa [this] at hs
    have hsum : v 0 + v 1 = -(v 2 + v 3) := by
      have := h_step_2799.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    rw [hsum, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add w _ _) hM
  refine ⟨-1, ?_⟩
  rw [map_neg, map_one, sub_neg_eq_add, div_add_one hv1, Valuation.map_div]
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hv1
  rw [div_lt_one₀ (zero_lt_iff.2 hw1)]
  exact key

theorem aux_eq_lem_9863 {a : Γ} (ha : a ≠ 0) (hl : aux_sym_6360 a = 0) (ho : aux_sym_9748 a = 0) :
    a = 1 := by
  have h1 : (1 : Γ) ≠ 0 := one_ne_zero
  have l1 : aux_sym_6360 (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [aux_sym_6360] <;> rfl
  have aux_sym_9003 : aux_sym_9748 (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [aux_sym_9748] <;> rfl
  apply le_antisymm
  · rw [aux_iff_lem_598 ha h1]; exact .inr ⟨by rw [hl, l1], by rw [ho, aux_sym_9003]⟩
  · rw [aux_iff_lem_598 h1 ha]; exact .inr ⟨by rw [hl, l1], by rw [ho, aux_sym_9003]⟩

theorem eq_of_derivation_alg_hom_lem_12 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g h : F} (hh : h ≠ 0) (he : S.aux_sym_6643 g = S.aux_sym_6643 h)
    (hc : ∃ c : K, S.aux_sym_6643 (g / h - algebraMap K F c) < 1) (d : S.Dir) : S.w d g = S.w d h := by
  obtain ⟨c, hc⟩ := hc
  have aux_sym_8602 : S.aux_sym_6643 h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hr : S.aux_sym_6643 (g / h) = 1 := by rw [Valuation.map_div, he, div_self aux_sym_8602]
  have hc1 : S.aux_sym_6643 (algebraMap K F c) = 1 := by
    have e : algebraMap K F c = g / h - (g / h - algebraMap K F c) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [hr]; exact hc), hr]
  have hcd : S.w d (algebraMap K F c) = 1 := by
    have aux_sym_8036 : algebraMap K F c ≠ 0 := by
      rw [← Valuation.ne_zero_iff S.aux_sym_6643, hc1]; exact one_ne_zero
    refine aux_eq_lem_9863 ((Valuation.ne_zero_iff _).2 aux_sym_8036) ?_ (S.const d c)
    rw [S.size, hc1, ← WithZero.coe_one]; simp [aux_sym_6360] <;> rfl
  have aux_sym_4289 : S.w d (g / h - algebraMap K F c) < 1 := by
    have := lt_of_derivation_lem_87 S d (g := g / h - algebraMap K F c) (h := 1)
      (by rw [map_one]; exact hc)
    rwa [map_one] at this
  have hrd : S.w d (g / h) = 1 := by
    have e : g / h = (g / h - algebraMap K F c) + algebraMap K F c := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hcd]; exact aux_sym_4289), hcd]
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hh)] at hrd
  exact hrd

theorem le_of_derivation_alg_hom_lem_29 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.aux_sym_6643 g = S.aux_sym_6643 h → ∃ c : K, S.aux_sym_6643 (g / h - algebraMap K F c) < 1)
    (H : S.aux_sym_6643 g ≤ S.aux_sym_6643 h) (d : S.Dir) : S.w d g ≤ S.w d h :=
  H.lt_or_eq.elim (fun l => (lt_of_derivation_lem_87 S d l).le)
    (fun e => (eq_of_derivation_alg_hom_lem_12 S hh e (hc e) d).le)

theorem le_of_derivation_alg_hom_lem_20 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.aux_sym_6643 g = S.aux_sym_6643 h → ∃ c : K, S.aux_sym_6643 (g / h - algebraMap K F c) < 1)
    (H : S.aux_sym_6643 h ≤ S.aux_sym_6643 g) (d : S.Dir) : S.w d h ≤ S.w d g :=
  H.lt_or_eq.elim (fun l => (lt_of_derivation_lem_87 S d l).le)
    (fun e => (eq_of_derivation_alg_hom_lem_12 S hh e.symm (hc e.symm) d).ge)

theorem le_of_derivation_lem_62 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) {B : Set F}
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (i j : Fin 4) (e e' : Σ x, (C.S x).Dir)
    (he : C.Edge e e') (H : (C.S e.1).w e.2 (u i) ≤ (C.S e.1).w e.2 (u j)) :
    (C.S e'.1).w e'.2 (u i) ≤ (C.S e'.1).w e'.2 (u j) := by
  have hm := mem_of_derivation_lem_33 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u h_step_2799.ne i j
  obtain ⟨-, -, len, -, hg⟩ := C.edge e e' he
  have key := (hg (u i / u j) hm).2.2
  have h0 : ∀ (v : Valuation F Γ), 0 < v (u j) := fun v =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (h_step_2799.ne j))
  rw [Valuation.map_div, Valuation.map_div, div_le_one₀ (h0 _), div_le_one₀ (h0 _)] at key
  exact key.1 H

theorem aux_sym_10832 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (B : Set F) (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u)
    (a b : Fin 4)
    (hc : ∀ x, (C.S x).aux_sym_6643 (u a) = (C.S x).aux_sym_6643 (u b) →
      ∃ c : K, (C.S x).aux_sym_6643 (u a / u b - algebraMap K F c) < 1) :
    (∀ x d, (C.S x).w d (u a) ≤ (C.S x).w d (u b)) ∨ (∀ x d, (C.S x).w d (u b) ≤ (C.S x).w d (u a)) := by
  have hb : u b ≠ 0 := h_step_2799.ne b
  have ha : u a ≠ 0 := h_step_2799.ne a
  rcases le_total ((C.S C.root).aux_sym_6643 (u a)) ((C.S C.root).aux_sym_6643 (u b)) with h0 | h0
  · left
    have hP : ∀ x, (C.S x).aux_sym_6643 (u a) ≤ (C.S x).aux_sym_6643 (u b) := fun y =>
      of_derivation_lem_84 C (fun x => (C.S x).aux_sym_6643 (u a) ≤ (C.S x).aux_sym_6643 (u b))
        (fun e e' he hx => le_of_derivation_lem_72 (C.S e'.1) e'.2
          (le_of_derivation_lem_62 u h_step_2799 C a b e e' he
            (le_of_derivation_alg_hom_lem_29 (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => le_of_derivation_alg_hom_lem_29 (C.S x) hb (hc x) (hP x) d
  · right
    have hP : ∀ x, (C.S x).aux_sym_6643 (u b) ≤ (C.S x).aux_sym_6643 (u a) := fun y =>
      of_derivation_lem_84 C (fun x => (C.S x).aux_sym_6643 (u b) ≤ (C.S x).aux_sym_6643 (u a))
        (fun e e' he hx => le_of_derivation_lem_72 (C.S e'.1) e'.2
          (le_of_derivation_lem_62 u h_step_2799 C b a e e' he
            (le_of_derivation_alg_hom_lem_20 (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => le_of_derivation_alg_hom_lem_20 (C.S x) hb (hc x) (hP x) d

theorem eq_zero_of_derivation_lem_59 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v)
    (aux_sym_3145 : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    D (v i / (v 0 + v 1)) = 0 := by
  have h1 : v 1 ≠ 0 := h_step_2799.ne 1
  have h_step_37854 : v 0 + v 1 ≠ 0 := h_step_2799.off 0 1 (by decide)
  have hA : D ((v 0 + v 1) / v 1) = 0 := by
    rw [add_div, div_self h1, map_add, aux_sym_3145, Derivation.map_one_eq_zero, add_zero]
  have hA' : D (v 1 / (v 0 + v 1)) = 0 := eq_zero_of_derivation_lem_55 D hA
  rcases hi with rfl | rfl
  · have e : v 0 / (v 0 + v 1) = v 0 / v 1 * (v 1 / (v 0 + v 1)) := by field_simp
    rw [e, Derivation.leibniz, aux_sym_3145, hA']
    simp
  · exact hA'

theorem eq_of_derivation_lem_316 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v)
    (aux_sym_3145 : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    (v 0 + v 1) * aux_sym_165 D (v i / v 3) = -(v 2 * aux_sym_165 D (v 2 / v 3)) ∧
      (v 0 + v 1) * aux_sym_165 D (v i / v 2) = v 3 * aux_sym_165 D (v 2 / v 3) := by
  have aux_sym_8036 := h_step_2799.ne
  have h_step_37854 : v 0 + v 1 ≠ 0 := h_step_2799.off 0 1 (by decide)
  have h_step_41242 : v i ≠ 0 := aux_sym_8036 i
  have h2 : v 2 ≠ 0 := aux_sym_8036 2
  have h3 : v 3 ≠ 0 := aux_sym_8036 3
  have hc := eq_zero_of_derivation_lem_59 D v h_step_2799 aux_sym_3145 i hi
  have hsum : v 0 + v 1 = -(v 2 + v 3) := by
    have := h_step_2799.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hD : ∀ j, v j ≠ 0 → D (v i / v j) = v i / (v 0 + v 1) * D ((v 0 + v 1) / v j) := by
    intro j hj
    have e : v i / v j = v i / (v 0 + v 1) * ((v 0 + v 1) / v j) := by field_simp
    rw [e, Derivation.leibniz, hc, smul_eq_mul, smul_eq_mul]
    ring
  have aux_sym_5308 : D ((v 0 + v 1) / v 3) = -D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have aux_sym_8433 : D ((v 0 + v 1) / v 2) = (v 3 / v 2) ^ 2 * D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 2 = -(v 2 / v 3)⁻¹ - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_inv,
      smul_eq_mul, inv_div]
    ring
  unfold aux_sym_165
  constructor
  · rw [hD 3 h3, aux_sym_5308]
    field_simp
  · rw [hD 2 h2, aux_sym_8433]
    field_simp

theorem aux_le_lem_8102 {s X Y Z O P A N : Γ} (hA : A ≠ 0) (h_step_2030 : A * O = Z * P)
    (hs1 : s ≤ 1) (hs : s * X ≤ A) (aux_sym_5944 : Z ≤ A) :
    s ^ 2 * (X * Y * O ^ 7 / N ^ 2) ≤ Y * Z * P ^ 7 / N ^ 2 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h7 : A ^ 7 ≠ 0 := pow_ne_zero 7 hA
  have h_step_5530 : A ^ 7 * O ^ 7 = Z ^ 7 * P ^ 7 := by rw [← mul_pow, ← mul_pow, h_step_2030]
  have h_step_43238 : Z ^ 7 = Z ^ 6 * Z := pow_succ Z 6
  have h_step_35420 : A ^ 7 = A * A ^ 6 := pow_succ' A 6
  have e1 : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by
    calc s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s ^ 2 * X * Y * (A ^ 7 * O ^ 7) := by ac_rfl
      _ = s ^ 2 * X * Y * (Z ^ 7 * P ^ 7) := by rw [h_step_5530]
      _ = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by rw [h_step_43238, sq]; ac_rfl
  have hle : s * (s * X) * Z ^ 6 ≤ A ^ 7 := by
    rw [h_step_35420]
    calc s * (s * X) * Z ^ 6 ≤ 1 * A * A ^ 6 :=
          mul_le_mul' (mul_le_mul' hs1 hs) (pow_le_pow_left' aux_sym_5944 6)
      _ = A * A ^ 6 := by rw [one_mul]
  have H : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 ≤ Y * Z * P ^ 7 * A ^ 7 := by
    rw [e1, mul_comm (Y * Z * P ^ 7)]
    exact mul_le_mul_left hle _
  calc s ^ 2 * (X * Y * O ^ 7) = s ^ 2 * (X * Y * O ^ 7) * A ^ 7 * (A ^ 7)⁻¹ :=
        (mul_inv_cancel_right₀ h7 _).symm
    _ ≤ Y * Z * P ^ 7 * A ^ 7 * (A ^ 7)⁻¹ := mul_le_mul_left H _
    _ = Y * Z * P ^ 7 := mul_inv_cancel_right₀ h7 _

theorem le_of_valuation_derivation_lem_265 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (w : Valuation F Γ) (aux_sym_3145 : D (v 0 / v 1) = 0)
    (h3 : w (v 3) ≤ w (v 0 + v 1)) (i j : Fin 4) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    aux_sym_43 w v ^ 2 * pp D w v i j ≤ pp D w v 2 3 := by
  have aux_sym_8036 := h_step_2799.ne
  have h_step_37854 : v 0 + v 1 ≠ 0 := h_step_2799.off 0 1 (by decide)
  have h_step_3140 : w (v 0 + v 1) ≠ 0 := (map_ne_zero w).2 h_step_37854
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := h_step_2799.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h2 : w (v 2) ≤ w (v 0 + v 1) := by
    rw [hsum]
    exact (Valuation.map_sub w _ _).trans (max_le (by rw [Valuation.map_neg]) h3)
  have hnA : ∀ k, w (v k) ≤ aux_sym_4 w v := fun k =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k)
  have h_step_24993 : aux_sym_4 w v ≠ 0 := fun h =>
    (map_ne_zero w).2 (aux_sym_8036 0) (le_antisymm (h ▸ hnA 0) zero_le)
  have aux_sym_9897 : aux_sym_43 w v ≤ 1 ∧ aux_sym_43 w v * w (v i) ≤ w (v 0 + v 1) := by
    unfold aux_sym_43
    have hm1 : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ aux_sym_4 w v :=
      (min_le_left _ _).trans (max_le (hnA 0) (hnA 1))
    have h_step_52638 : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ w (v 0 + v 1) :=
      (min_le_right _ _).trans (max_le h2 h3)
    constructor
    · rw [div_eq_mul_inv, ← mul_inv_cancel₀ h_step_24993]
      exact mul_le_mul_left hm1 _
    · rw [div_eq_mul_inv, mul_assoc]
      calc _ ≤ min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) *
            (aux_sym_4 w v * (aux_sym_4 w v)⁻¹) := by
            rw [mul_comm (aux_sym_4 w v)⁻¹]
            exact mul_le_mul_right (mul_le_mul_left (hnA i) _) _
        _ ≤ w (v 0 + v 1) := by rw [mul_inv_cancel₀ h_step_24993, mul_one]; exact h_step_52638
  obtain ⟨aux_sym_3657, aux_sym_5555⟩ := eq_of_derivation_lem_316 D v h_step_2799 aux_sym_3145 i hi
  unfold pp
  simp only [map_mul, map_pow]
  rcases hj with rfl | rfl
  · exact aux_le_lem_8102 h_step_3140 (by rw [← map_mul, ← map_mul, aux_sym_5555]) aux_sym_9897.1 aux_sym_9897.2 h3
  · rw [mul_comm (w (v 2)) (w (v 3))]
    exact aux_le_lem_8102 h_step_3140 (by rw [← map_mul, ← map_mul, aux_sym_3657, Valuation.map_neg])
      aux_sym_9897.1 aux_sym_9897.2 h2

theorem eq_of_valuation_derivation_lem_346 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    aux_sym_5167.aux_sym_6426.pp D w v j i = aux_sym_5167.aux_sym_6426.pp D w v i j := by
  unfold aux_sym_5167.aux_sym_6426.pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  have hom : aux_sym_5167.aux_sym_6426.aux_sym_165 D ((v i / v j)⁻¹) = - aux_sym_5167.aux_sym_6426.aux_sym_165 D (v i / v j) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_165
    rw [Derivation.leibniz_inv, smul_eq_mul]
    by_cases hg : v i / v j = 0
    · simp [hg]
    · field_simp
  rw [h, hom, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j) (v i)]

theorem eq_zero_of_valuation_derivation_lem_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (h : D (v i / v j) = 0) : aux_sym_5167.aux_sym_6426.pp D w v i j = 0 := by
  unfold aux_sym_5167.aux_sym_6426.pp aux_sym_5167.aux_sym_6426.aux_sym_165
  simp [h]

theorem lt_of_valuation_derivation_lem_82 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (w : Valuation F Γ) (aux_sym_3145 : D (v 0 / v 1) = 0)
    (h_step_9400 : w (v 3) ≤ w (v 0 + v 1) → ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      aux_sym_43 w v ^ 2 * pp D w v i j ≤ pp D w v 2 3)
    (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D w v < aux_sym_43 w v ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w v) :
    w (v 0 + v 1) < w (v 3) := by
  by_contra h
  push Not at h
  have hnA : ∀ i, w (v i) ≤ aux_sym_4 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have aux_sym_9897 : aux_sym_43 w v ^ 2 ≤ 1 := by
    apply pow_le_one₀ zero_le
    unfold aux_sym_43
    have hpos : 0 < aux_sym_4 w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (h_step_2799.ne 0)) (hnA 0)
    rw [div_le_one₀ hpos]
    exact le_trans (min_le_left _ _) (max_le (hnA 0) (hnA 1))
  have h23 : aux_sym_5167.aux_sym_6426.pp D w v 2 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w v := le_max_right _ _
  have aux_sym_5944 : ∀ i j : Fin 4, (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      aux_sym_5167.aux_sym_6426.pp D w v i j = 0 := by
    intro i j hij
    apply eq_zero_of_valuation_derivation_lem_17
    rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [div_self (h_step_2799.ne _)]; exact D.map_one_eq_zero
    · exact aux_sym_3145
    · exact eq_zero_of_derivation_lem_55 D aux_sym_3145
  have hC : ∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨
      ((j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) →
      aux_sym_43 w v ^ 2 * aux_sym_5167.aux_sym_6426.pp D w v i j ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w v := by
    intro i j hij
    rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact le_trans (h_step_9400 h i j hi hj) h23
    · rw [eq_of_valuation_derivation_lem_346 D w v j i]
      exact le_trans (h_step_9400 h j i hj hi) h23
  have hT : ∀ i j : Fin 4, (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) →
      aux_sym_43 w v ^ 2 * aux_sym_5167.aux_sym_6426.pp D w v i j ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w v := by
    intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_trans (mul_le_of_le_one_left zero_le aux_sym_9897) h23
    · rw [eq_of_valuation_derivation_lem_346 D w v 2 3]
      exact le_trans (mul_le_of_le_one_left zero_le aux_sym_9897) h23
  have key : ∀ i j : Fin 4, aux_sym_43 w v ^ 2 * aux_sym_5167.aux_sym_6426.pp D w v i j ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w v := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
        | (rw [aux_sym_5944 _ _ (by decide)]; simp)
        | exact hC _ _ (by decide)
        | exact hT _ _ (by decide)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w v c.1 c.2)
  have hle : aux_sym_43 w v ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w v ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w v := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    rw [hc]
    exact key _ _
  exact absurd hz (not_lt.2 hle)

theorem eq_zero_of_derivation_lem_79 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : D x = 0) (hy : D y = 0) : D (x / y) = 0 := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hx, hy]; simp

theorem of_derivation_lem_88 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4))
    (h1 : D (u (σ 0) / u (σ 1)) = 0) (h2 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0) : False := by
  have aux_sym_8036 : ∀ k, u (σ k) ≠ 0 := fun k => h_step_2799.ne _
  have hoff : u (σ 0) + u (σ 1) ≠ 0 := h_step_2799.off _ _ (σ.injective.ne (by decide))
  have hn1 : u (σ 1) ≠ 0 := aux_sym_8036 1
  have hsum : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have := (Equiv.sum_comp σ u).trans h_step_2799.eq
    simpa [Fin.sum_univ_four] using this
  have c1 : D (u (σ 1) / u (σ 1)) = 0 := by rw [div_self (aux_sym_8036 1)]; exact D.map_one_eq_zero
  have aux_sym_7858 : u (σ 3) / u (σ 1) =
      (u (σ 3) / (u (σ 0) + u (σ 1))) * (u (σ 0) / u (σ 1) + 1) := by
    field_simp
  have aux_sym_10146 : D (u (σ 3) / u (σ 1)) = 0 := by
    rw [aux_sym_7858, Derivation.leibniz, map_add, h1, h2, D.map_one_eq_zero]; simp
  have e2 : u (σ 2) / u (σ 1) = -(u (σ 0) / u (σ 1) + 1 + u (σ 3) / u (σ 1)) := by
    have h : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hsum
    rw [h]; field_simp
  have c2 : D (u (σ 2) / u (σ 1)) = 0 := by
    rw [e2, map_neg, map_add, map_add, h1, aux_sym_10146, D.map_one_eq_zero]; simp
  have call : ∀ m, D (u (σ m) / u (σ 1)) = 0 := by
    intro m; fin_cases m
    exacts [h1, c1, c2, aux_sym_10146]
  have aux_sym_3246 : ∀ k, D (u k / u (σ 1)) = 0 := fun k => by simpa using call (σ.symm k)
  obtain ⟨i, j, hij⟩ := h_step_2799.aux_sym_8187
  apply hij
  rw [← div_div_div_cancel_right₀ (aux_sym_8036 1) (u i) (u j)]
  exact eq_zero_of_derivation_lem_79 D (aux_sym_3246 i) (aux_sym_3246 j)

end aux_sym_4860

theorem aux_sym_4860 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u) :
    ∃ x, valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ := by
  by_contra hno
  have h_step_37749 : ∀ x, ¬ valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ := fun x hx => hno ⟨x, hx⟩
  have aux_sym_4750 := aux_sym_5167.aux_sym_6426.aux_sym_8616.aux_sym_4860.of_derivation_lem_161 h_step_2799 σ
  have hT : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) <
        aux_sym_43 (C.S x).aux_sym_6643 (u ∘ σ) ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 (u ∘ σ) ∧
      (¬ aux_sym_7087 D (C.S x).aux_sym_6643 (u ∘ σ) → aux_sym_43 (C.S x).aux_sym_6643 (u ∘ σ) < 1) := fun x => by
    obtain ⟨q0, hq, hl⟩ := aux_sym_8976 x
    exact aux_sym_5167.aux_sym_6426.aux_sym_8616.aux_sym_4860.lt_of_valuation_derivation_lem_72 hG K F D u h_step_2799 (C.S x).aux_sym_6643
      (C.S x).δ0 q0 (by simpa using (C.S x).small) (C.S x).aux_sym_1668 hq hl σ (hz x)
  have hc : ∀ x, (C.S x).aux_sym_6643 (u (σ 0)) = (C.S x).aux_sym_6643 (u (σ 1)) →
      ∃ c : K, (C.S x).aux_sym_6643 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun x he => by
    by_cases htop : (C.S x).aux_sym_6643 (u (σ 0)) = aux_sym_4 (C.S x).aux_sym_6643 u
    · exact aux_sym_5167.aux_sym_6426.aux_sym_8616.aux_sym_4860.alg_hom_lt_of_valuation_derivation_lem K F D (u ∘ σ) aux_sym_4750 (C.S x).aux_sym_6643
        (hT x).2 (by rw [eq_of_valuation_lem_182]; exact htop) (by rw [eq_of_valuation_lem_182]; exact he ▸ htop)
    · by_contra aux_sym_8036
      push_neg at aux_sym_8036
      refine h_step_37749 x ⟨he, lt_of_le_of_ne ?_ htop, fun c hc' => absurd hc' (not_lt.2 (aux_sym_8036 c))⟩
      exact Finset.le_sup (f := fun i => (C.S x).aux_sym_6643 (u i)) (Finset.mem_univ _)
  have hsub : ∀ i j : Fin 4, (∀ x d, (C.S x).w d (u i) ≤ (C.S x).w d (u j)) → D (u j / u i) = 0 :=
    fun i j h => by
      by_contra hD
      obtain ⟨x, d, hlt⟩ := C.full _ (hB (.inl ⟨j, rfl⟩)) _ (hB (.inl ⟨i, rfl⟩)) hD
      exact absurd (h x d) (not_le.2 hlt)
  have aux_sym_3145 : D (u (σ 0) / u (σ 1)) = 0 := by
    rcases aux_sym_5167.aux_sym_6426.aux_sym_8616.aux_sym_4860.aux_sym_10832 K F D u h_step_2799 B C (σ 0) (σ 1) hc
      with h | h
    · exact aux_sym_5167.aux_sym_6426.aux_sym_8616.aux_sym_4860.eq_zero_of_derivation_lem_55 D (hsub _ _ h)
    · exact hsub _ _ h
  have hlt : ∀ x, (C.S x).aux_sym_6643 (u (σ 0) + u (σ 1)) < (C.S x).aux_sym_6643 (u (σ 3)) := fun x =>
    aux_sym_5167.aux_sym_6426.aux_sym_8616.aux_sym_4860.lt_of_valuation_derivation_lem_82 K F D (u ∘ σ) aux_sym_4750 (C.S x).aux_sym_6643 aux_sym_3145
      (fun h3 i j hi hj =>
        aux_sym_5167.aux_sym_6426.aux_sym_8616.aux_sym_4860.le_of_valuation_derivation_lem_265 K F D (u ∘ σ) aux_sym_4750 (C.S x).aux_sym_6643 aux_sym_3145
          h3 i j hi hj) (hT x).1
  have h3 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0 := by
    by_contra hD
    obtain ⟨x, d, hl⟩ := C.full _ (hB (.inl ⟨σ 3, rfl⟩)) _ (hB (.inr ⟨σ 0, σ 1, rfl⟩)) hD
    exact lt_asymm hl (aux_sym_5167.aux_sym_6426.aux_sym_8616.aux_sym_4860.lt_of_derivation_lem_87 (C.S x) d (hlt x))
  exact aux_sym_5167.aux_sym_6426.aux_sym_8616.aux_sym_4860.of_derivation_lem_88 K F D u h_step_2799 σ aux_sym_3145 h3

theorem eq_of_valuation_derivation_lem_35 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : valuationAlgHomDef_4 K w u σ) :
    w (u (σ 2)) = aux_sym_4 w u ∧ w (u (σ 3)) = aux_sym_4 w u ∧ w (u (σ 0) + u (σ 1)) = w (u (σ 0)) := by
  obtain ⟨aux_sym_3145, h_step_53248, hnc⟩ := hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_step_2799.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : aux_sym_4 w u = w (u j) := hj
  have h_step_14482 : w (u (σ 1)) < aux_sym_4 w u := aux_sym_3145 ▸ h_step_53248
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_step_35615 : ¬ (w (u (σ 2)) < aux_sym_4 w u ∧ w (u (σ 3)) < aux_sym_4 w u) := by
    rintro ⟨h2, h3⟩
    have aux_sym_3246 : ∀ i, w (u (σ i)) < aux_sym_4 w u := by
      intro i; fin_cases i
      · exact h_step_53248
      · exact h_step_14482
      · exact h2
      · exact h3
    have := aux_sym_3246 (σ.symm j)
    rw [Equiv.apply_symm_apply, ← hN] at this
    exact lt_irrefl _ this
  have h2 : w (u (σ 2)) = aux_sym_4 w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h2 => h_step_35615 ⟨h2, ?_⟩)
    have e : u (σ 3) = -(u (σ 0) + u (σ 1) + u (σ 2)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ h_step_53248 h_step_14482) h2
  have h3 : w (u (σ 3)) = aux_sym_4 w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h3 => h_step_35615 ⟨?_, h3⟩)
    have e : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ h_step_53248 h_step_14482) h3
  have hne1 : u (σ 1) ≠ 0 := h_step_2799.ne (σ 1)
  refine ⟨h2, h3, le_antisymm ?_ (not_lt.1 fun hlt => hnc (-1) ?_)⟩
  · exact (Valuation.map_add _ _ _).trans (max_le le_rfl aux_sym_3145.ge)
  · have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; field_simp; ring
    rw [e, map_div₀, ← aux_sym_3145]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (h_step_2799.ne (σ 0))))).2 hlt

theorem alg_hom_lt_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : valuationAlgHomDef_4 K w u σ) (aux_sym_5702 : K)
    (hka : w ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1) < 1) :
    w (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3))) = 1 ∧
      ∀ a : K, ¬ w (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) - algebraMap K F a) < 1 := by
  obtain ⟨h2, h3, hbe⟩ := eq_of_valuation_derivation_lem_35 D u h_step_2799 w σ hx
  obtain ⟨aux_sym_3145, h_step_53248, hnc⟩ := hx
  have hu0 : u (σ 0) ≠ 0 := h_step_2799.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := h_step_2799.ne (σ 1)
  have hw0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have h_step_16647 : u (σ 0) + u (σ 1) ≠ 0 := h_step_2799.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have h_step_23650 : w ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3))) = 1 := by
    have := Valuation.map_one_add_of_lt w hka
    rwa [add_sub_cancel] at this
  have hc0 : algebraMap K F aux_sym_5702 * u (σ 3) ≠ 0 := by
    intro h0; rw [h0, div_zero, Valuation.map_zero] at h_step_23650; exact zero_ne_one h_step_23650
  have hwc : w (u (σ 0) + u (σ 1)) = w (algebraMap K F aux_sym_5702 * u (σ 3)) := by
    rw [map_div₀] at h_step_23650; exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff w).2 hc0)).1 h_step_23650
  refine ⟨by rw [map_div₀, ← hwc, hbe, div_self hw0], fun a ha => ?_⟩
  obtain ⟨r, h_step_7004⟩ : ∃ r, r = u (σ 0) / (u (σ 0) + u (σ 1)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = algebraMap K F a := ⟨_, rfl⟩
  rw [← hA] at ha
  have hr : w r = 1 := by rw [h_step_7004, map_div₀, hbe, div_self hw0]
  have hg : u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) =
      r * ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3))) := by
    rw [h_step_7004]; field_simp
  have hra : w (r - A) < 1 := by
    have e : r - A = (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) - A) +
        -(r * ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1)) := by rw [hg]; ring
    rw [e]
    refine Valuation.map_add_lt _ ha ?_
    rw [Valuation.map_neg, Valuation.map_mul, hr, one_mul]
    exact hka
  have hr1 : w (1 - r) = 1 := by
    have e : 1 - r = u (σ 1) / (u (σ 0) + u (σ 1)) := by rw [h_step_7004]; field_simp; ring
    rw [e, map_div₀, ← aux_sym_3145, hbe, div_self hw0]
  have h_step_3140 : w A = 1 := by
    have hsub : w (A - r) < w r := by rw [hr, ← neg_sub, Valuation.map_neg]; exact hra
    rw [Valuation.map_eq_of_sub_lt w hsub, hr]
  have h_step_32508 : w (1 - A) = 1 := by
    refine le_antisymm ((Valuation.map_sub _ _ _).trans (by rw [Valuation.map_one, h_step_3140,
      max_self])) (not_lt.1 fun hlt => ?_)
    have e : 1 - r = (1 - A) - (r - A) := by ring
    have : w (1 - r) < 1 := by
      rw [e, sub_eq_add_neg]
      exact Valuation.map_add_lt _ hlt (by rw [Valuation.map_neg]; exact hra)
    rw [hr1] at this; exact lt_irrefl _ this
  have hA1 : 1 - A ≠ 0 := fun h => by rw [h, Valuation.map_zero] at h_step_32508; exact zero_ne_one h_step_32508
  have h_step_39528 : 1 - r ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hr1; exact zero_ne_one hr1
  apply hnc (a / (1 - a))
  have e : u (σ 0) / u (σ 1) - algebraMap K F (a / (1 - a)) = (r - A) / ((1 - r) * (1 - A)) := by
    have aux_sym_2347 : u (σ 0) / u (σ 1) = r / (1 - r) := by
      rw [div_eq_div_iff hu1 h_step_39528, h_step_7004]; field_simp; ring
    rw [map_div₀, map_sub, map_one (algebraMap K F), ← hA, aux_sym_2347]
    field_simp
    ring
  rw [e, map_div₀, Valuation.map_mul, hr1, h_step_32508, mul_one, div_one]
  exact hra

namespace AuxNs2772

theorem aux_sym_2097 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b ≤ aux_sym_9748 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem aux_eq_lem_1849 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : aux_sym_6360 a = aux_sym_6360 b) (h' : aux_sym_9748 a = aux_sym_9748 b) : a = b :=
  le_antisymm ((aux_sym_2097 ha hb).2 (.inr ⟨h, h'.ge⟩)) ((aux_sym_2097 hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem aux_sym_6745 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b < aux_sym_9748 a) := by
  rw [← not_le, aux_sym_2097 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (aux_sym_6360 a) (aux_sym_6360 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem aux_lem_10854 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, aux_sym_6360, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem aux_lem_10337 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, aux_sym_9748, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem aux_sym_1385 : aux_sym_6360 1 = 0 := by have := aux_lem_10854 one_ne_zero one_ne_zero; simp at this; exact this
theorem aux_lem_10182 : aux_sym_9748 1 = 0 := by have := aux_lem_10337 one_ne_zero one_ne_zero; simp at this; exact this

theorem aux_mem_lem_1255 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) :
    a ∈ auxDef_1897 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem mem_of_list_lem_32 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L)
    (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ auxDef_1897 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem mem_of_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (u : Fin 4 → F) (i : Fin 4) : u i ∈ aux_sym_1281 D δ u := by
  unfold aux_sym_1281
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem mem_of_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) (δ q : F → F) : u i / u j ∈ finsetDef_285 D δ q u := by
  unfold finsetDef_285
  exact mem_of_list_lem_32 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem D δ u i))
    (List.mem_append_left _ (mem_of_derivation_lem D δ u j)) (hu j)

theorem aux_lt_lem_159 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {p : ℕ}
    (S : aux_sym_348 p K F D) (d : S.Dir) {g h : F} (H : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [aux_sym_6745 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.aux_sym_4058, S.aux_sym_4058]; exact lt_irrefl _)

theorem aux_sym_9406 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (aux_sym_1207 : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ aux_sym_9748 ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.aux_sym_3986 x → P ⟨x, d⟩ → k ∣ aux_sym_9748 ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (aux_sym_1207 _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : aux_sym_9748 ((C.S y).w d' g) = -aux_sym_9748 ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => aux_sym_9748 ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.aux_sym_3986 y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

theorem alg_hom_lt_of_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (h : F) (h0 : h ≠ 0) (hd : ∀ d, aux_sym_9748 (S.w d h) = 0) :
    ∃ aux_sym_5702 : K, S.aux_sym_6643 (h / algebraMap K F aux_sym_5702 - 1) < 1 := by
  obtain ⟨c, hc⟩ := S.scale h
  have hc0 : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hc; exact h0 ((Valuation.zero_iff _).1 hc)
  have hw : S.aux_sym_6643 (h / algebraMap K F c) = 1 := by
    rw [map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  have hle : ∀ d, S.w d (h / algebraMap K F c) ≤ 1 := by
    intro d
    have hn : S.w d (h / algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero h0 hc0)
    have hn1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    have aux_sym_1338 : aux_sym_9748 (S.w d (h / algebraMap K F c)) = 0 := by
      have := hd d
      rw [show h = h / algebraMap K F c * algebraMap K F c from (div_mul_cancel₀ _ hc0).symm,
        Valuation.map_mul, aux_lem_10337 hn hn1, S.const] at this
      simpa using this
    have hlg : aux_sym_6360 (S.w d (h / algebraMap K F c)) = 0 := by rw [S.size, hw, aux_sym_1385]
    exact le_of_eq (aux_eq_lem_1849 hn one_ne_zero (by rw [hlg, aux_sym_1385]) (by rw [aux_sym_1338, aux_lem_10182]))
  obtain ⟨c', hc'⟩ := S.regular _ hle
  have hw' : S.aux_sym_6643 (algebraMap K F c') = 1 := by
    have := Valuation.map_eq_of_sub_lt S.aux_sym_6643 (show S.aux_sym_6643 (algebraMap K F c' - h / algebraMap K F c) <
      S.aux_sym_6643 (h / algebraMap K F c) by rw [hw, ← Valuation.map_neg, neg_sub]; exact hc')
    rw [this, hw]
  have h_step_51377 : algebraMap K F c' ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hw'; exact zero_ne_one hw'
  refine ⟨c * c', ?_⟩
  have e : h / algebraMap K F (c * c') - 1 =
      (h / algebraMap K F c - algebraMap K F c') / algebraMap K F c' := by
    rw [map_mul]; field_simp
  rw [e, map_div₀, hw', div_one]; exact hc'

def AuxNs1162 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T) (x : C.V) (d : (C.S x).Dir) :
    (Σ y, (C.S y).Dir) → Prop :=
  Relation.ReflTransGen (fun e f => ∃ e', C.Edge e e' ∧ C.height e'.1 < C.height e.1 ∧ f.1 = e'.1) ⟨x, d⟩

theorem of_derivation_lem_166 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (π : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (π.injective.ne h)
  aux_sym_8187 := have ⟨i, j, h⟩ := s.aux_sym_8187; ⟨π.symm i, π.symm j, by simpa using h⟩

theorem eq_of_valuation_derivation_lem_155 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ π) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  simp only [eq_of_valuation_derivation_lem_140]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using h


theorem eq_zero_of_derivation_lem_74 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (B : Set F) (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ) (d : (C.S x).Dir) :
    aux_sym_9748 ((C.S x).w d (aux_sym_165 D (u (σ 1) / u (σ 3)) ^ 7 * ((u (σ 0) + u (σ 1)) / u (σ 3)) ^ 2)) = 0 := by
  have hS : auxDef_180 := hG.1.2.1
  have aux_sym_5944 : algHomDef_214 := hG.2.2.2.2.1
  obtain ⟨q0, aux_sym_706, hl⟩ := aux_sym_8976 x
  obtain ⟨t, hb, -⟩ := C.fld_2792 x
  have h_step_33624 := (hS K F D u h_step_2799 (C.S x).aux_sym_6643 (C.S x).δ0 q0 (C.S x).small (C.S x).aux_sym_1668 aux_sym_706).2.1
  have aux_sym_5848 : ∀ d', (C.S x).w d' 2 < 1 := fun d' => by
    have := aux_lt_lem_159 (C.S x) d' (show (C.S x).aux_sym_6643 2 < (C.S x).aux_sym_6643 1 by simpa using (C.S x).small)
    simpa using this
  have h_step_16022 : AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 (u ∘ σ) := by
    intro π E hE
    rw [h_step_33624 σ]
    exact hl (σ * π) E hE
  have hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 (u ∘ σ) := by
    rw [eq_of_valuation_derivation_lem_155]; exact hz x
  have h_step_18674 : Flat (u ∘ σ) (C.S x) := by
    intro d'
    have h1 := (hT.2 x).1 d'
    unfold AuxNs336 at h1 ⊢
    rw [(hS K F D u h_step_2799 ((C.S x).w d') ((C.S x).δ d') (C.q x d') (aux_sym_5848 d') ((C.S x).ap d')
      (C.frob x d')).2.1 σ]
    exact h1
  have H := aux_sym_5944 K F D (u ∘ σ) (of_derivation_lem_166 h_step_2799 σ) (C.S x) q0 (C.q x) ⟨t, hb⟩ aux_sym_706
    (C.frob x) h_step_16022 hnn
  exact H.2 h_step_18674 hx.1 (by rw [eq_of_valuation_lem_182]; exact hx.2.1) hx.2.2 d

namespace AuxNs3536

theorem eq_zero_of_sum_lem_4 {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i)
    (hs : ∑ᶠ i, f i ≤ 0) (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

theorem of_derivation_lem_237 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem ne_zero_of_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T)
    (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (aux_sym_6360 (val ⟨x, d⟩)) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d'⟩) = aux_sym_6360 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ aux_sym_9748 (val ⟨x, d'⟩)) → ∀ d', aux_sym_9748 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      aux_sym_6360 (val e') = aux_sym_6360 (val e) - l * aux_sym_9748 (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (val e)) {e0} (n0 : val e0 ≠ 0) (aux_sym_3389 : b (aux_sym_6360 (val e0))) :
    ∃ Y, Y ≠ 0 ∧ aux_sym_9748 Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (aux_sym_6360 (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then aux_sym_6360 (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (aux_sym_6360 (val ⟨x, d⟩)) → m x = aux_sym_6360 (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, aux_sym_8407⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, aux_sym_3389⟩
  rw [hm x0 d0 n1 aux_sym_8407] at hx
  set M := aux_sym_6360 (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d⟩) = M ∧ aux_sym_9748 (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ aux_sym_8407)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (aux_sym_9748 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < aux_sym_6360 (val e') := by rw [el, (p d').2, c]; nlinarith
      have aux_sym_1749 := hb _ _ aux_sym_8407 lt.le
      exact absurd (hm e'.1 e'.2 n' aux_sym_1749 ▸ hx e'.1 ⟨e'.2, n', aux_sym_1749⟩) (not_le.2 lt)
    · exact h
  have all := of_derivation_lem_237 C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show aux_sym_9748 (val e) = 0 from o, show aux_sym_6360 (val e) = M from c]; simp⟩)
    ⟨d0, n1, rfl⟩
  have aux_sym_543 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, aux_sym_543, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; aux_eq_lem_1849 n n1 c (o.trans aux_sym_543.symm)⟩

theorem nonempty_of_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T) {u : Fin 4 → F} (s : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B) (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.aux_sym_8187
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  of_derivation_lem_237 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem aux_eq_lem_10101 {a : Γ} (ha : a ≠ 0) : aux_sym_6360 a⁻¹ = -aux_sym_6360 a := by
  have h := aux_lem_10854 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_sym_1385] at h; linarith

theorem aux_eq_lem_11047 {a : Γ} (ha : a ≠ 0) : aux_sym_9748 a⁻¹ = -aux_sym_9748 a := by
  have h := aux_lem_10337 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_lem_10182] at h; omega

theorem aux_eq_lem_4789 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_sym_1385]
  | succ n ih => rw [pow_succ, aux_lem_10854 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem aux_eq_lem_10011 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ n ih => rw [pow_succ, aux_lem_10337 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem ne_zero_of_valuation_lem_26 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) :
    aux_sym_43 w a ≠ 0 := by
  have h : ∀ k, w (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have hA : aux_sym_4 w a ≠ 0 := by
    intro h0; apply h 0; apply le_antisymm _ zero_le'
    rw [← h0]; exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
  unfold aux_sym_43
  refine div_ne_zero ?_ hA
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with e | e <;> rw [e]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem mem_of_derivation_lem_39 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) : aux_sym_165 D (u i / u j) ∈ finsetDef_285 D δ q u := by
  unfold finsetDef_285
  refine aux_mem_lem_1255 (by norm_num) (List.mem_append_left _ ?_)
  unfold aux_sym_5167.aux_sym_6426.aux_sym_1281
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

def AuxNs306 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (a : Fin 4 → F) (i j : Fin 4) : Prop :=
  (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧ w (a 0) ≤ w (a i) ∧ w (a 1) ≤ w (a i) ∧ w (a 2) ≤ w (a j) ∧
    w (a 3) ≤ w (a j) ∧
    ∀ k l : Fin 4, w (a k * a l * aux_sym_165 D (a k / a l) ^ 7) ≤ w (a i * a j * aux_sym_165 D (a i / a j) ^ 7)

theorem eq_of_valuation_derivation_lem_95 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (i j : Fin 4) (h : AuxNs306 D w a i j) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w a = aux_sym_43 w a * w (aux_sym_165 D (a i / a j)) ^ 7 := by
  obtain ⟨hi, hj, h0, h1, h2, h3, hc⟩ := h
  have hx : w (a i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha i)
  have aux_sym_3145 : max (w (a 0)) (w (a 1)) = w (a i) := by
    refine le_antisymm (max_le h0 h1) ?_
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : max (w (a 2)) (w (a 3)) = w (a j) := by
    refine le_antisymm (max_le h2 h3) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA : aux_sym_4 w a = max (w (a i)) (w (a j)) := by
    unfold aux_sym_4
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (max_le ?_ ?_)
    · fin_cases k
      · exact le_trans h0 (le_max_left _ _)
      · exact le_trans h1 (le_max_left _ _)
      · exact le_trans h2 (le_max_right _ _)
      · exact le_trans h3 (le_max_right _ _)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  have hm : max (w (a i)) (w (a j)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w a = pp D w a i j := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    refine le_antisymm (Finset.sup_le fun c _ => ?_)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2) (Finset.mem_univ (i, j)))
    unfold pp
    simpa only [div_eq_mul_inv] using mul_le_mul_left (hc c.1 c.2) (aux_sym_4 w a ^ 2)⁻¹
  rw [hep]
  unfold pp aux_sym_43
  rw [aux_sym_3145, h23, hA, map_mul, map_mul, map_pow, ← min_mul_max (w (a i)) (w (a j)), eq_comm,
    div_mul_eq_mul_div, div_eq_div_iff hm (pow_ne_zero 2 hm), pow_two]
  ac_rfl

def listProdDef_6 {F : Type} [Field F] (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ t, |e t| ≤ N) ∧ (∀ t, e t ≠ 0 → L.get t ≠ 0) ∧
    g = ∏ t, L.get t ^ e t}

theorem mem_of_list_lem_62 {F : Type} [Field F] {L : List F} {a : F} (ha : a ∈ L)
    (h0 : a ≠ 0) : a ∈ listProdDef_6 1 L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, fun t ht => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only at ht; split_ifs at ht with h
    · rw [h]; exact h0
    · exact absurd rfl ht
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem mem_of_list_lem_36 {F : Type} [Field F] {L : List F} {N M : ℕ} {g h : F}
    (hg : g ∈ listProdDef_6 N L) (hh : h ∈ listProdDef_6 M L) :
    g * h ∈ listProdDef_6 (N + M) L := by
  obtain ⟨e, he, aux_sym_7598, rfl⟩ := hg
  obtain ⟨f, hf, aux_sym_9274, rfl⟩ := hh
  refine ⟨fun t => e t + f t, fun t => ?_, fun t ht => ?_, ?_⟩
  · have h1 := abs_le.1 (he t); have h2 := abs_le.1 (hf t)
    rw [abs_le]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · by_cases h : e t = 0
    · exact aux_sym_9274 t (by simpa [h] using ht)
    · exact aux_sym_7598 t h
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ha : L.get t = 0
    · have h1 : e t = 0 := by by_contra h; exact aux_sym_7598 t h ha
      have h2 : f t = 0 := by by_contra h; exact aux_sym_9274 t h ha
      simp [h1, h2]
    · exact (zpow_add₀ ha _ _).symm

theorem mem_of_list_lem_59 {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ listProdDef_6 N L) : g⁻¹ ∈ listProdDef_6 N L := by
  obtain ⟨e, he, aux_sym_7598, rfl⟩ := hg
  refine ⟨fun t => -e t, fun t => by simpa [abs_neg] using he t,
    fun t ht => aux_sym_7598 t (by simpa using ht), ?_⟩
  simp [zpow_neg, Finset.prod_inv_distrib]

theorem mem_of_list_lem_7 {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ listProdDef_6 N L) (n : ℕ) :
    g ^ n ∈ listProdDef_6 (n * N) L := by
  induction n with
  | zero => exact ⟨0, fun t => by simp, fun t ht => absurd rfl ht, by simp⟩
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mem_of_list_lem_36 ih hg

theorem mem_of_list_lem_53 {F : Type} [Field F] {L : List F} {N M : ℕ} {g : F}
    (hg : g ∈ listProdDef_6 N L) (hNM : N ≤ M) : g ∈ auxDef_1897 M L := by
  obtain ⟨e, he, -, rfl⟩ := hg
  exact ⟨e, fun t => (he t).trans (by exact_mod_cast hNM), rfl⟩

theorem mem_of_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (δ q : F → F) (i j k l : Fin 4)
    (hij : aux_sym_165 D (u i / u j) ≠ 0) (aux_sym_8910 : aux_sym_165 D (u k / u l) ≠ 0) :
    u k * u l * aux_sym_165 D (u k / u l) ^ 7 / (u i * u j * aux_sym_165 D (u i / u j) ^ 7) ∈ finsetDef_285 D δ q u := by
  unfold finsetDef_285
  have mu : ∀ m, u m ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => listDef D δ q (u ∘ σ)) :=
    fun m => List.mem_append_left _ (mem_of_derivation_lem D δ u m)
  have aux_sym_1403 : ∀ m n, aux_sym_165 D (u m / u n) ∈ aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => listDef D δ q (u ∘ σ)) := by
    intro m n
    refine List.mem_append_left _ ?_
    unfold aux_sym_5167.aux_sym_6426.aux_sym_1281
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨m, List.mem_finRange m, ?_⟩))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨n, rfl⟩))
  rw [div_eq_mul_inv]
  refine mem_of_list_lem_53 (mem_of_list_lem_36
    (mem_of_list_lem_36 (mem_of_list_lem_36
      (mem_of_list_lem_62 (mu k) (hu k)) (mem_of_list_lem_62 (mu l) (hu l)))
      (mem_of_list_lem_7 (mem_of_list_lem_62 (aux_sym_1403 k l) aux_sym_8910) 7))
    (mem_of_list_lem_59 (mem_of_list_lem_36
      (mem_of_list_lem_36 (mem_of_list_lem_62 (mu i) (hu i))
        (mem_of_list_lem_62 (mu j) (hu j)))
      (mem_of_list_lem_7 (mem_of_list_lem_62 (aux_sym_1403 i j) hij) 7)))) (by norm_num)

theorem iff_of_valuation_lem_28 {F : Type} [Field F] (w w' : Valuation F Γ) {a b : F}
    (hb : b ≠ 0) (h : w (a / b) ≤ 1 ↔ w' (a / b) ≤ 1) : w a ≤ w b ↔ w' a ≤ w' b := by
  have key : ∀ x y : Γ, y ≠ 0 → (x ≤ y ↔ x / y ≤ 1) := by
    intro x y hy
    constructor
    · intro hxy
      calc x / y = x * y⁻¹ := div_eq_mul_inv _ _
        _ ≤ y * y⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hy
    · intro hxy
      calc x = x / y * y := (div_mul_cancel₀ x hy).symm
        _ ≤ 1 * y := by gcongr
        _ = y := one_mul y
  rw [key _ _ ((Valuation.ne_zero_iff _).2 hb), key _ _ ((Valuation.ne_zero_iff _).2 hb),
    ← map_div₀, ← map_div₀]
  exact h

theorem of_derivation_lem_284 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {B : Set F} (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u)
    (σ : Perm (Fin 4)) {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (i j : Fin 4)
    (h : AuxNs306 D ((C.S e.1).w e.2) (u ∘ σ) i j) (hom : aux_sym_165 D (u (σ i) / u (σ j)) ≠ 0) :
    AuxNs306 D ((C.S e'.1).w e'.2) (u ∘ σ) i j := by
  obtain ⟨hi, hj, h0, h1, h2, h3, aux_sym_3246⟩ := h
  obtain ⟨-, -, len, -, hT⟩ := C.edge e e' he
  have tr : ∀ a b : F, b ≠ 0 → a / b ∈ finsetDef_285 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u →
      ((C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b ↔ (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b) :=
    fun a b hb hr => iff_of_valuation_lem_28 _ _ hb (hT _ hr).2.2
  have aux_sym_2746 : ∀ m n : Fin 4, (C.S e.1).w e.2 (u (σ m)) ≤ (C.S e.1).w e.2 (u (σ n)) →
      (C.S e'.1).w e'.2 (u (σ m)) ≤ (C.S e'.1).w e'.2 (u (σ n)) :=
    fun m n => (tr _ _ (hu _) (mem_of_derivation_lem_5 D u hu _ _ _ _)).1
  refine ⟨hi, hj, aux_sym_2746 _ _ h0, aux_sym_2746 _ _ h1, aux_sym_2746 _ _ h2, aux_sym_2746 _ _ h3, fun k l => ?_⟩
  show (C.S e'.1).w e'.2 (u (σ k) * u (σ l) * aux_sym_165 D (u (σ k) / u (σ l)) ^ 7) ≤
    (C.S e'.1).w e'.2 (u (σ i) * u (σ j) * aux_sym_165 D (u (σ i) / u (σ j)) ^ 7)
  by_cases aux_sym_8910 : aux_sym_165 D (u (σ k) / u (σ l)) = 0
  · rw [aux_sym_8910]; simp
  have hb : u (σ i) * u (σ j) * aux_sym_165 D (u (σ i) / u (σ j)) ^ 7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hu _) (hu _)) (pow_ne_zero _ hom)
  exact (tr _ _ hb (mem_of_derivation_lem_28 D u hu _ _ _ _ _ _ hom aux_sym_8910)).1 (aux_sym_3246 k l)

theorem eq_of_derivation_lem_502 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem aux_lt_lem_1343 {x y z t T c : Γ} (h : x * y * t ^ 7 < c * (x * z * T ^ 7))
    (hc : c * z ≤ y) : t < T := by
  have h1 : c * (x * z * T ^ 7) ≤ x * y * T ^ 7 := by
    calc c * (x * z * T ^ 7) = x * (c * z) * T ^ 7 := by ac_rfl
      _ ≤ x * y * T ^ 7 := mul_le_mul_left (mul_le_mul_right hc x) _
  have h3 : t ^ 7 < T ^ 7 := by
    by_contra hh
    exact absurd (lt_of_lt_of_le h h1) (not_lt.2 (mul_le_mul_right (not_lt.1 hh) _))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h3

theorem aux_lt_lem_735 {s s' q T t : Γ} (hs : s < s') (hq : q ≠ 0) (hT : T ≠ 0)
    (h : s' * q * t ^ 7 ≤ s * q * T ^ 7) : t < T := by
  by_contra hh
  have hpos : 0 < q * T ^ 7 := zero_lt_iff.2 (mul_ne_zero hq (pow_ne_zero _ hT))
  have h1 : s * q * T ^ 7 < s' * q * T ^ 7 := by
    have := mul_lt_mul_of_pos_right hs hpos
    simpa only [mul_assoc] using this
  have h2 : s' * q * T ^ 7 ≤ s' * q * t ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' (not_lt.1 hh) 7) _
  exact absurd (lt_of_lt_of_le h1 h2) (not_lt.2 h)

theorem aux_sym_2213 {k : Fin 4} (h : k.val < 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all

theorem aux_sym_994 {k : Fin 4} (h : 2 ≤ k.val) : k = 2 ∨ k = 3 := by
  fin_cases k <;> simp_all

theorem aux_sym_736 {n x y : Fin 4} (hn : n.val < 2 ↔ x.val < 2)
    (hy : x.val < 2 ↔ y.val < 2) (hxy : x ≠ y) : n = x ∨ n = y := by
  rw [Ne, Fin.ext_iff] at hxy
  rw [Fin.ext_iff, Fin.ext_iff]
  have := n.isLt; have := x.isLt; have := y.isLt
  omega

theorem ne_zero_of_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (ht : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 a < aux_sym_43 S.aux_sym_6643 a ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 a) :
    ∃ g : F, g ≠ 0 ∧ ∀ d, ∃ i j, AuxNs306 D (S.w d) a i j ∧ S.w d (aux_sym_165 D (a i / a j)) = S.w d g := by
  have hs0 : ∀ k, S.aux_sym_6643 (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have aux_sym_6421 : ∀ k l, aux_sym_165 D (a k / a l) = aux_sym_165 D (a k) - aux_sym_165 D (a l) := fun k l =>
    eq_of_derivation_lem_502 D (ha k) (ha l)
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → Fin 4 → Γ, ∀ k l, X k l =
      S.aux_sym_6643 (a k) * S.aux_sym_6643 (a l) * S.aux_sym_6643 (aux_sym_165 D (a k) - aux_sym_165 D (a l)) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have h_step_49568 : ∀ k l, X k l = X l k := by
    intro k l
    rw [hX, hX, Valuation.map_sub_swap S.aux_sym_6643 (aux_sym_165 D (a k)) (aux_sym_165 D (a l)), mul_comm (S.aux_sym_6643 (a k))]
  have h_step_54353 : ∀ k, X k k = 0 := by intro k; rw [hX, sub_self, map_zero]; simp
  have hnA : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    intro h0; apply hs0 0; apply le_antisymm _ zero_le
    rw [← h0]; exact Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ 0)
  have h_step_41031 : 0 < aux_sym_4 S.aux_sym_6643 a ^ 2 := zero_lt_iff.2 (pow_ne_zero _ hnA)
  have h_step_31727 : ∀ k l, X k l = aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 a k l * aux_sym_4 S.aux_sym_6643 a ^ 2 := by
    intro k l
    rw [aux_sym_5167.aux_sym_6426.pp, div_mul_cancel₀ _ (pow_ne_zero _ hnA), map_mul, map_mul, map_pow, aux_sym_6421, hX]
  obtain ⟨c0, -, hc0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 a c.1 c.2)
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 a = aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 a c0.1 c0.2 := hc0
  obtain ⟨E, hE⟩ : ∃ E, E = X c0.1 c0.2 := ⟨_, rfl⟩
  have hmax : ∀ k l, X k l ≤ E := by
    intro k l
    rw [hE, h_step_31727, h_step_31727, ← hep]
    exact mul_le_mul_left
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 a c.1 c.2)
        (Finset.mem_univ (k, l))) _
  have hlt : ∀ k l, aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 a k l < aux_sym_43 S.aux_sym_6643 a ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 a →
      X k l < aux_sym_43 S.aux_sym_6643 a ^ 2 * E := by
    intro k l h
    rw [h_step_31727, hE, h_step_31727, ← mul_assoc, ← hep]
    exact mul_lt_mul_of_pos_right h h_step_41031
  have ht' : max (aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 a 0 1) (aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 a 2 3) <
      aux_sym_43 S.aux_sym_6643 a ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 a := ht
  have aux_sym_3145 := hlt 0 1 (lt_of_le_of_lt (le_max_left _ _) ht')
  have h23 := hlt 2 3 (lt_of_le_of_lt (le_max_right _ _) ht')
  have h_step_4308 : E ≠ 0 := by
    intro h0
    have h1 : aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 a = 0 := by
      rw [hep]
      have h2 := h_step_31727 c0.1 c0.2
      rw [← hE, h0] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact h3
      · exact absurd h3 (pow_ne_zero _ hnA)
    rw [h1, mul_zero] at ht'
    exact not_lt_zero ht'
  have h_step_48665 : aux_sym_43 S.aux_sym_6643 a ≠ 0 := ne_zero_of_valuation_lem_26 S.aux_sym_6643 a ha
  have h_step_3911 : ∀ k, S.aux_sym_6643 (a k) ≤ aux_sym_4 S.aux_sym_6643 a := fun k =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ k)
  have h_step_45983 : aux_sym_43 S.aux_sym_6643 a ≤ 1 := by
    unfold aux_sym_43
    rw [div_le_one₀ (zero_lt_iff.2 hnA)]
    exact le_trans (min_le_left _ _) (max_le (h_step_3911 0) (h_step_3911 1))
  have h_step_35295 : aux_sym_43 S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a =
      min (max (S.aux_sym_6643 (a 0)) (S.aux_sym_6643 (a 1))) (max (S.aux_sym_6643 (a 2)) (S.aux_sym_6643 (a 3))) := by
    unfold aux_sym_43; exact div_mul_cancel₀ _ hnA
  have h_step_9736 : ∀ q, aux_sym_43 S.aux_sym_6643 a ^ 2 * S.aux_sym_6643 (a q) ≤
      min (max (S.aux_sym_6643 (a 0)) (S.aux_sym_6643 (a 1))) (max (S.aux_sym_6643 (a 2)) (S.aux_sym_6643 (a 3))) := by
    intro q
    rw [← h_step_35295, sq, mul_assoc]
    exact mul_le_mul_right (le_trans (mul_le_of_le_one_left' h_step_45983) (h_step_3911 q)) _
  have hP : ∀ q, aux_sym_43 S.aux_sym_6643 a ^ 2 * S.aux_sym_6643 (a q) ≤ max (S.aux_sym_6643 (a 0)) (S.aux_sym_6643 (a 1)) := fun q =>
    (h_step_9736 q).trans (min_le_left _ _)
  have hQ : ∀ q, aux_sym_43 S.aux_sym_6643 a ^ 2 * S.aux_sym_6643 (a q) ≤ max (S.aux_sym_6643 (a 2)) (S.aux_sym_6643 (a 3)) := fun q =>
    (h_step_9736 q).trans (min_le_right _ _)
  have h_step_7727 : 0 < aux_sym_43 S.aux_sym_6643 a ^ 2 * E := zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h_step_48665) h_step_4308)
  have h_step_47740 : aux_sym_43 S.aux_sym_6643 a ^ 2 * E ≤ E := mul_le_of_le_one_left' (pow_le_one' h_step_45983 2)
  have aux_sym_7472 : ∀ k l : Fin 4, (k.val < 2 ↔ l.val < 2) → X k l < aux_sym_43 S.aux_sym_6643 a ^ 2 * E := by
    intro k l h
    rcases lt_or_ge k.val 2 with hk | hk
    · have hl : l.val < 2 := h.1 hk
      rcases aux_sym_2213 hk with rfl | rfl <;>
        rcases aux_sym_2213 hl with rfl | rfl
      · rw [h_step_54353]; exact h_step_7727
      · exact aux_sym_3145
      · rw [h_step_49568]; exact aux_sym_3145
      · rw [h_step_54353]; exact h_step_7727
    · have hl : 2 ≤ l.val := by by_contra hl; exact absurd (h.2 (by omega)) (by omega)
      rcases aux_sym_994             hk with rfl | rfl <;>
        rcases aux_sym_994           hl with rfl | rfl
      · rw [h_step_54353]; exact h_step_7727
      · exact h23
      · rw [h_step_49568]; exact h23
      · rw [h_step_54353]; exact h_step_7727
  obtain ⟨i0, aux_sym_3336, aux_sym_8999, hj0, h_step_53596⟩ : ∃ i0 aux_sym_3336 : Fin 4, i0.val < 2 ∧ 2 ≤ aux_sym_3336.val ∧ X i0 aux_sym_3336 = E := by
    by_cases h1 : c0.1.val < 2
    · by_cases h2 : c0.2.val < 2
      · exact absurd (lt_of_lt_of_le (hE ▸ aux_sym_7472 _ _ (iff_of_true h1 h2)) h_step_47740) (lt_irrefl _)
      · exact ⟨c0.1, c0.2, h1, by omega, hE.symm⟩
    · by_cases h2 : c0.2.val < 2
      · exact ⟨c0.2, c0.1, h2, by omega, by rw [h_step_49568]; exact hE.symm⟩
      · exact absurd (lt_of_lt_of_le (hE ▸ aux_sym_7472 _ _ (iff_of_false h1 h2)) h_step_47740) (lt_irrefl _)
  have hgen : ∀ p p' q : Fin 4, (p.val < 2 ↔ p'.val < 2) → X p q = E →
      (S.aux_sym_6643 (a p) < S.aux_sym_6643 (a p') → aux_sym_43 S.aux_sym_6643 a ^ 2 * S.aux_sym_6643 (a q) ≤ S.aux_sym_6643 (a p')) →
      S.aux_sym_6643 (a p') ≤ S.aux_sym_6643 (a p) := by
    intro p p' q hpp' hpq hc
    by_contra h_step_14694
    have hlt' := not_le.1 h_step_14694
    have hT : S.aux_sym_6643 (aux_sym_165 D (a p) - aux_sym_165 D (a q)) ≠ 0 := by
      intro h0; apply h_step_4308; rw [← hpq, hX, h0]; simp
    have h1 : S.aux_sym_6643 (aux_sym_165 D (a p') - aux_sym_165 D (a q)) < S.aux_sym_6643 (aux_sym_165 D (a p) - aux_sym_165 D (a q)) := by
      refine aux_lt_lem_735 hlt' (hs0 q) hT ?_
      rw [← hX, ← hX, hpq]; exact hmax p' q
    have h2 : S.aux_sym_6643 (aux_sym_165 D (a p) - aux_sym_165 D (a p')) = S.aux_sym_6643 (aux_sym_165 D (a p) - aux_sym_165 D (a q)) := by
      have e : aux_sym_165 D (a p) - aux_sym_165 D (a p') =
          (aux_sym_165 D (a p) - aux_sym_165 D (a q)) - (aux_sym_165 D (a p') - aux_sym_165 D (a q)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ h1]
    have h3 := aux_sym_7472 p p' hpp'
    rw [hX, h2, ← hpq, hX] at h3
    exact lt_irrefl _ (aux_lt_lem_1343 h3 (hc hlt'))
  have h_step_34892 : ∀ m k q : Fin 4, (m.val < 2 ↔ k.val < 2) → S.aux_sym_6643 (a k) < S.aux_sym_6643 (a m) →
      aux_sym_43 S.aux_sym_6643 a ^ 2 * S.aux_sym_6643 (a q) ≤ S.aux_sym_6643 (a m) := by
    intro m k q aux_sym_1068 hlt'
    have h_step_19234 : m ≠ k := fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt'
    have hn : ∀ n : Fin 4, (n.val < 2 ↔ m.val < 2) → S.aux_sym_6643 (a n) ≤ S.aux_sym_6643 (a m) := by
      intro n hn
      rcases aux_sym_736 hn aux_sym_1068 h_step_19234 with rfl | rfl
      · exact le_rfl
      · exact hlt'.le
    by_cases hm : m.val < 2
    · exact (hP q).trans (max_le (hn 0 (iff_of_true (by decide) hm))
        (hn 1 (iff_of_true (by decide) hm)))
    · exact (hQ q).trans (max_le (hn 2 (iff_of_false (by decide) hm))
        (hn 3 (iff_of_false (by decide) hm)))
  have hc1 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      (∀ m : Fin 4, (m.val < 2 ↔ k.val < 2) → S.aux_sym_6643 (a m) ≤ S.aux_sym_6643 (a k)) ∧
      (∀ m : Fin 4, (m.val < 2 ↔ l.val < 2) → S.aux_sym_6643 (a m) ≤ S.aux_sym_6643 (a l)) := by
    intro k l hk hl aux_sym_8910
    exact ⟨fun m hm => hgen k m l hm.symm aux_sym_8910 (h_step_34892 m k l hm),
      fun m hm => hgen l m k hm.symm (by rw [h_step_49568]; exact aux_sym_8910) (h_step_34892 m l k hm)⟩
  have aux_sym_514 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E → ∀ m : Fin 4,
      ((m.val < 2 ↔ k.val < 2) → S.aux_sym_6643 (a m) = S.aux_sym_6643 (a k) →
        S.aux_sym_6643 (aux_sym_165 D (a m) - aux_sym_165 D (a k)) < S.aux_sym_6643 (aux_sym_165 D (a k) - aux_sym_165 D (a l))) ∧
      ((m.val < 2 ↔ l.val < 2) → S.aux_sym_6643 (a m) = S.aux_sym_6643 (a l) →
        S.aux_sym_6643 (aux_sym_165 D (a m) - aux_sym_165 D (a l)) < S.aux_sym_6643 (aux_sym_165 D (a k) - aux_sym_165 D (a l))) := by
    intro k l hk hl aux_sym_8910 m
    obtain ⟨aux_sym_6640, aux_sym_2961⟩ := hc1 k l hk hl aux_sym_8910
    refine ⟨fun hm aux_sym_4595 => ?_, fun hm aux_sym_4595 => ?_⟩
    · have h := aux_sym_7472 m k hm
      rw [hX, aux_sym_4595, ← aux_sym_8910, hX] at h
      exact aux_lt_lem_1343 h ((hP l).trans (max_le (aux_sym_6640 0 (iff_of_true (by decide) hk))
        (aux_sym_6640 1 (iff_of_true (by decide) hk))))
    · have hl' : ¬ l.val < 2 := by omega
      have h := aux_sym_7472 m l hm
      rw [hX, aux_sym_4595, ← aux_sym_8910, hX, mul_comm (S.aux_sym_6643 (a k)) (S.aux_sym_6643 (a l))] at h
      exact aux_lt_lem_1343                 h ((hQ k).trans (max_le (aux_sym_2961 2 (iff_of_false (by decide) hl'))
        (aux_sym_2961 3 (iff_of_false (by decide) hl'))))
  have h_step_41736 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.aux_sym_6643 (a k) = S.aux_sym_6643 (a i0) →
      S.aux_sym_6643 (a l) = S.aux_sym_6643 (a aux_sym_3336) →
      S.aux_sym_6643 ((aux_sym_165 D (a k) - aux_sym_165 D (a i0)) - (aux_sym_165 D (a l) - aux_sym_165 D (a aux_sym_3336))) <
        S.aux_sym_6643 (aux_sym_165 D (a i0) - aux_sym_165 D (a aux_sym_3336)) := by
    intro k l hk hl aux_sym_1427 hls
    have h1 := (aux_sym_514 i0 aux_sym_3336 aux_sym_8999 hj0 h_step_53596 k).1 (iff_of_true hk aux_sym_8999) aux_sym_1427
    have h2 := (aux_sym_514 i0 aux_sym_3336 aux_sym_8999 hj0 h_step_53596 l).2 (iff_of_false (by omega) (by omega)) hls
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  have hsplit : ∀ k l : Fin 4, aux_sym_165 D (a k) - aux_sym_165 D (a l) = (aux_sym_165 D (a i0) - aux_sym_165 D (a aux_sym_3336)) +
      ((aux_sym_165 D (a k) - aux_sym_165 D (a i0)) - (aux_sym_165 D (a l) - aux_sym_165 D (a aux_sym_3336))) := fun k l => by ring
  have aux_sym_4786 : aux_sym_165 D (a i0) - aux_sym_165 D (a aux_sym_3336) ≠ 0 := by
    intro h0; apply h_step_4308; rw [← h_step_53596, hX, h0]; simp
  refine ⟨aux_sym_165 D (a i0) - aux_sym_165 D (a aux_sym_3336), aux_sym_4786, fun d => ?_⟩
  have h_step_14939 : ∀ x y : F, S.w d x ≤ S.w d y → S.aux_sym_6643 x ≤ S.aux_sym_6643 y := fun x y h =>
    not_lt.1 fun h' => not_le.2 (AuxNs2772.aux_lt_lem_159 S d h') h
  have h_step_43093 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.aux_sym_6643 (a k) = S.aux_sym_6643 (a i0) →
      S.aux_sym_6643 (a l) = S.aux_sym_6643 (a aux_sym_3336) →
      S.aux_sym_6643 (aux_sym_165 D (a k) - aux_sym_165 D (a l)) = S.aux_sym_6643 (aux_sym_165 D (a i0) - aux_sym_165 D (a aux_sym_3336)) ∧
      S.w d (aux_sym_165 D (a k) - aux_sym_165 D (a l)) = S.w d (aux_sym_165 D (a i0) - aux_sym_165 D (a aux_sym_3336)) := by
    intro k l hk hl aux_sym_1427 hls
    have h := h_step_41736 k l hk hl aux_sym_1427 hls
    rw [hsplit k l]
    exact ⟨Valuation.map_add_eq_of_lt_left _ h,
      Valuation.map_add_eq_of_lt_left _ (AuxNs2772.aux_lt_lem_159 S d h)⟩
  obtain ⟨i, hi, h_step_14342, h_step_3861, h_step_42304⟩ : ∃ i : Fin 4, i.val < 2 ∧ (i = 0 ∨ i = 1) ∧
      S.w d (a 0) ≤ S.w d (a i) ∧ S.w d (a 1) ≤ S.w d (a i) := by
    by_cases h : S.w d (a 1) ≤ S.w d (a 0)
    · exact ⟨0, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨1, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨j, hj, h_step_19239, h_step_19453, h_step_17613⟩ : ∃ j : Fin 4, 2 ≤ j.val ∧ (j = 2 ∨ j = 3) ∧
      S.w d (a 2) ≤ S.w d (a j) ∧ S.w d (a 3) ≤ S.w d (a j) := by
    by_cases h : S.w d (a 3) ≤ S.w d (a 2)
    · exact ⟨2, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨3, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨hI1, hJ1⟩ := hc1 i0 aux_sym_3336 aux_sym_8999 hj0 h_step_53596
  have hsi : S.aux_sym_6643 (a i) = S.aux_sym_6643 (a i0) := by
    refine le_antisymm (hI1 i (iff_of_true hi aux_sym_8999)) ?_
    rcases aux_sym_2213 aux_sym_8999 with h | h <;> rw [h]
    · exact h_step_14939 _ _ h_step_3861
    · exact h_step_14939 _ _ h_step_42304
  have hsj : S.aux_sym_6643 (a j) = S.aux_sym_6643 (a aux_sym_3336) := by
    refine le_antisymm (hJ1 j (iff_of_false (by omega) (by omega))) ?_
    rcases aux_sym_994 hj0 with h | h <;> rw [h]
    · exact h_step_14939 _ _ h_step_19453
    · exact h_step_14939 _ _ h_step_17613
  obtain ⟨h_step_42299, h_step_19193⟩ := h_step_43093 i j hi hj hsi hsj
  have h_step_21688 : X i j = E := by rw [hX, hsi, hsj, h_step_42299, ← hX, h_step_53596]
  have htop : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      S.w d (a k) * S.w d (a l) * S.w d (aux_sym_165 D (a k) - aux_sym_165 D (a l)) ^ 7 ≤
        S.w d (a i) * S.w d (a j) * S.w d (aux_sym_165 D (a i) - aux_sym_165 D (a j)) ^ 7 := by
    intro k l hk hl aux_sym_8910
    have aux_sym_1427 : S.aux_sym_6643 (a k) = S.aux_sym_6643 (a i0) :=
      le_antisymm (hI1 k (iff_of_true hk aux_sym_8999)) ((hc1 k l hk hl aux_sym_8910).1 i0 (iff_of_true aux_sym_8999 hk))
    have hls : S.aux_sym_6643 (a l) = S.aux_sym_6643 (a aux_sym_3336) :=
      le_antisymm (hJ1 l (iff_of_false (by omega) (by omega)))
        ((hc1 k l hk hl aux_sym_8910).2 aux_sym_3336 (iff_of_false (by omega) (by omega)))
    rw [(h_step_43093 k l hk hl aux_sym_1427 hls).2, h_step_19193]
    refine mul_le_mul_left (mul_le_mul' ?_ ?_) _
    · rcases aux_sym_2213 hk with h | h <;> rw [h]
      · exact h_step_3861
      · exact h_step_42304
    · rcases aux_sym_994 hl with h | h <;> rw [h]
      · exact h_step_19453
      · exact h_step_17613
  refine ⟨i, j, ⟨h_step_14342, h_step_19239, h_step_3861, h_step_42304, h_step_19453, h_step_17613, fun k l => ?_⟩, by rw [aux_sym_6421]; exact h_step_19193⟩
  rw [map_mul, map_mul, map_pow, aux_sym_6421, map_mul, map_mul, map_pow, aux_sym_6421]
  rcases (hmax k l).lt_or_eq with aux_sym_8910 | aux_sym_8910
  · have h : S.aux_sym_6643 (a k * a l * (aux_sym_165 D (a k) - aux_sym_165 D (a l)) ^ 7) <
        S.aux_sym_6643 (a i * a j * (aux_sym_165 D (a i) - aux_sym_165 D (a j)) ^ 7) := by
      rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, ← hX, ← hX, h_step_21688]
      exact aux_sym_8910
    have h' := AuxNs2772.aux_lt_lem_159 S d h
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow] at h'
    exact h'.le
  · by_cases hk : k.val < 2
    · by_cases hl : l.val < 2
      · exact absurd (lt_of_lt_of_le (aux_sym_8910 ▸ aux_sym_7472 k l (iff_of_true hk hl)) h_step_47740) (lt_irrefl _)
      · exact htop k l hk (by omega) aux_sym_8910
    · by_cases hl : l.val < 2
      · rw [Valuation.map_sub_swap (S.w d) (aux_sym_165 D (a k)) (aux_sym_165 D (a l)),
          mul_comm (S.w d (a k)) (S.w d (a l))]
        exact htop l k hl (by omega) (by rw [h_step_49568]; exact aux_sym_8910)
      · exact absurd (lt_of_lt_of_le (aux_sym_8910 ▸ aux_sym_7472 k l (iff_of_false hk hl)) h_step_47740) (lt_irrefl _)

theorem of_derivation_lem_74 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  aux_sym_8187 := have ⟨i, j, h⟩ := s.aux_sym_8187; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_valuation_derivation_lem_287 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_140]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [eq_of_valuation_derivation_lem_140] using h

theorem lt_of_valuation_derivation_lem_81 (hG : AuxNs1678) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (hl : AuxNs1402 D w δ q u) (σ : Perm (Fin 4)) (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) < aux_sym_43 w (u ∘ σ) ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) := by
  have hs := of_derivation_lem_74 h_step_2799 σ
  have hR : aux_sym_5734 D w δ (u ∘ σ) = aux_sym_5734 D w δ u := (hG.1.2.1 K F D u h_step_2799 w δ q hw hap hq).2.1 σ
  have hL : AuxNs1402 D w δ q (u ∘ σ) := fun τ E hE => by
    rw [hR]
    exact hl (σ * τ) E hE
  have he := eq_of_valuation_derivation_lem_287 D w u σ
  exact (hG.1.2.2.2.2.2 K F D (u ∘ σ) hs w δ q hw hap hq hL (he ▸ hz)).1

theorem aux_eq_zero_lem_1308 : aux_sym_9748 (0 : Γ) = 0 := by
  unfold aux_sym_9748; rw [dif_pos rfl]

theorem aux_eq_zero_lem_1602 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) :
    aux_sym_9748 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact aux_eq_zero_lem_1308
  rcases eq_or_ne b 0 with rfl | aux_sym_989
  · rw [mul_zero]; exact aux_eq_zero_lem_1308
  rw [aux_lem_10337 ha0 aux_sym_989, ha, hb, add_zero]

theorem aux_eq_zero_lem_494 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) :
    aux_sym_9748 (a / b) = 0 := by
  rw [div_eq_mul_inv]
  refine aux_eq_zero_lem_1602 ha ?_
  rcases eq_or_ne b 0 with rfl | aux_sym_989
  · rw [inv_zero]; exact aux_eq_zero_lem_1308
  rw [aux_eq_lem_11047 aux_sym_989, hb, neg_zero]

theorem aux_eq_zero_lem_1220 {a : Γ} (ha : aux_sym_9748 a = 0) (n : ℕ) : aux_sym_9748 (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact aux_lem_10182
  | succ n ih => rw [pow_succ]; exact aux_eq_zero_lem_1602 ih ha

theorem aux_eq_zero_lem_838 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) :
    aux_sym_9748 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem aux_eq_zero_lem_170 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) :
    aux_sym_9748 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem eq_zero_of_finset_lem_57 {ι : Type} (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, aux_sym_9748 (f i) = 0) :
    aux_sym_9748 (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun x => aux_sym_9748 x = 0) ?_
    (fun a ha b hb => aux_eq_zero_lem_838 ha hb) (fun i _ => h i)
  show aux_sym_9748 (⊥ : Γ) = 0
  rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le']
  exact aux_eq_zero_lem_1308

theorem eq_zero_of_valuation_derivation_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (hw : ∀ g, aux_sym_9748 (w g) = 0) (δ : F → F)
    (u : Fin 4 → F) : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u) = 0 := by
  have hA : ∀ v : Fin 4 → F, aux_sym_9748 (aux_sym_4 w v) = 0 := fun v =>
    eq_zero_of_finset_lem_57 _ _ fun i => hw _
  have hp : ∀ (v : Fin 4 → F) i j, aux_sym_9748 (aux_sym_5167.aux_sym_6426.pp D w v i j) = 0 := fun v i j =>
    aux_eq_zero_lem_494 (hw _) (aux_eq_zero_lem_1220 (hA v) 2)
  have he : ∀ v : Fin 4 → F, aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_2 D w v) = 0 := fun v =>
    eq_zero_of_finset_lem_57 _ _ fun c => hp v _ _
  have hn : ∀ v : Fin 4 → F, aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_6 D w v) = 0 := fun v =>
    aux_eq_zero_lem_838 (hp v _ _) (hp v _ _)
  have hs : ∀ v : Fin 4 → F, aux_sym_9748 (aux_sym_43 w v) = 0 := fun v =>
    aux_eq_zero_lem_494 (aux_eq_zero_lem_170 (aux_eq_zero_lem_838 (hw _)
      (hw _)) (aux_eq_zero_lem_838 (hw _) (hw _))) (hA v)
  have hk : ∀ v : Fin 4 → F, aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_7353 D w δ v) = 0 := fun v =>
    aux_eq_zero_lem_494 (hw _) (aux_eq_zero_lem_1220 (hA v) 4)
  have hj : ∀ v : Fin 4 → F, aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ v) = 0 := by
    intro v
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    split_ifs
    · exact aux_eq_zero_lem_1602 (hw _) (aux_eq_zero_lem_1220 (hA v) 3)
    · exact hk v
    · exact hk _
  have hz : ∀ v : Fin 4 → F, aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ v) = 0 := by
    intro v
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    refine aux_eq_zero_lem_838 (aux_eq_zero_lem_838 ?_ ?_)
      (aux_eq_zero_lem_838 ?_ ?_)
    · exact aux_eq_zero_lem_1220 (aux_eq_zero_lem_1602 (he v) (hn v)) 7
    · refine aux_eq_zero_lem_1220 (aux_eq_zero_lem_494
        (aux_eq_zero_lem_1602 ?_ (aux_eq_zero_lem_1220 (he v) 2))
        (aux_eq_zero_lem_1220 (hs v) 5)) 7
      exact aux_eq_zero_lem_1220 (aux_eq_zero_lem_494 (hw _) (hA v)) 7
    · exact aux_eq_zero_lem_1602 (aux_eq_zero_lem_1220
        (aux_eq_zero_lem_1602 (hs v) (he v)) 6) (aux_eq_zero_lem_1220 (hj v) 8)
    · exact aux_eq_zero_lem_1220 (hj v) 14
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5734
  split_ifs
  · exact hz _
  · exact aux_eq_zero_lem_1220 (aux_eq_zero_lem_838 (he u)
      (eq_zero_of_finset_lem_57 _ _ fun k => hk _)) 14

theorem prod_eq_of_valuation_lem_6 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    aux_sym_344 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold aux_sym_344
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem of_derivation_lem_29 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  aux_sym_8187 := have ⟨i, j, h⟩ := s.aux_sym_8187; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem of_derivation_lem_249 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (B : Set F) (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (x : C.V)
    (d : (C.S x).Dir) :
    AuxNs1402 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u := by
  obtain ⟨t, ht, -⟩ := C.fld_2792 x
  have aux_sym_4595 : (C.S x).aux_sym_6643 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, aux_sym_2439⟩ := hG.1.1.1 K F D u h_step_2799 (C.S x).aux_sym_6643 (C.S x).δ0 t aux_sym_4595 (C.S x).aux_sym_1668 ht.1
  have aux_sym_5848 : (C.S x).w d 2 < 1 := by
    have := aux_lt_lem_159 (C.S x) d (show (C.S x).aux_sym_6643 2 < (C.S x).aux_sym_6643 1 by rw [Valuation.map_one]; exact aux_sym_4595)
    rwa [Valuation.map_one] at this
  have hcont := hG.1.2.2.1 K F D u h_step_2799 (C.S x) q0 (C.q x) ⟨t, ht⟩ aux_sym_2439 (C.frob x) d
  have hsy := hG.1.2.1 K F D u h_step_2799 ((C.S x).w d) ((C.S x).δ d) (C.q x d) aux_sym_5848 ((C.S x).ap d)
    (C.frob x d)
  have h_step_6987 := hG.1.2.1 K F D u h_step_2799 (C.S x).aux_sym_6643 (C.S x).δ0 q0 aux_sym_4595 (C.S x).aux_sym_1668 aux_sym_2439
  have aux_sym_10493 : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) u) = 0 := (hT.2 x).1 d
  have h_step_10213 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) u =
      aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S x).aux_sym_6643 (C.S x).δ0 u :=
    aux_eq_lem_1849 hsy.1 h_step_6987.1 hcont
      (by rw [aux_sym_10493, eq_zero_of_valuation_derivation_lem_24 D (C.S x).aux_sym_6643 (C.S x).aux_sym_4058])
  intro σ E hE
  obtain ⟨Y, -, hY, h_step_16686⟩ := ((hT.2 x).2 (σ 0) d).2 (by simp)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      auxDef_4460 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold aux_sym_8261 at hY
  rw [dif_pos hex] at hY
  obtain ⟨h_step_31128, hτ⟩ := hex.choose_spec
  set τ := hex.choose.1
  set E' := hex.choose.2
  have h_step_3933 := (hG.1.2.2.2.1 K F D (u ∘ τ) (of_derivation_lem_29 h_step_2799 τ) ((C.S x).w d)
    ((C.S x).δ d) (C.q x d) aux_sym_5848 ((C.S x).ap d) (C.frob x d)).2 E' hτ
  have hcomp : (u ∘ τ) ∘ ⇑(τ.symm * σ) = u ∘ σ := by
    ext i; simp
  have hdiff := h_step_3933.2 (τ.symm * σ) E (by rw [Perm.mul_apply, ← h_step_31128]; simp)
    (by rw [hcomp]; exact hE)
  rw [(hG.1.2.1 K F D u h_step_2799 ((C.S x).w d) ((C.S x).δ d) (C.q x d) aux_sym_5848 ((C.S x).ap d)
    (C.frob x d)).2.1 τ, h_step_10213] at hdiff
  rw [h_step_10213]
  set R := aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S x).aux_sym_6643 (C.S x).δ0 u
  have h_step_12408 : R ≠ 0 := h_step_6987.1
  set w := (C.S x).w d
  rw [prod_eq_of_valuation_lem_6] at hY hdiff ⊢
  rw [h_step_31128] at hY hdiff
  set A := w ((∏ i, u i) ^ 2 / u (σ 0))
  have h_step_28252 : w 2 ^ 49 * R < R := by
    have h1 : w 2 ^ 49 < 1 := pow_lt_one₀ zero_le' aux_sym_5848 (by norm_num)
    calc w 2 ^ 49 * R < 1 * R := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 h_step_12408)
      _ = R := one_mul R
  have hmono : ∀ a b : Γ, a ≤ b → (A * a ^ 7) ^ 7 ≤ (A * b ^ 7) ^ 7 := fun a b h =>
    pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) A) 7
  have aux_sym_4735 : w E ≤ max (w E') (w (E' - E)) := by
    have := Valuation.map_sub w E' (E' - E)
    rwa [sub_sub_cancel] at this
  calc (A * w E ^ 7) ^ 7 ≤ (A * max (w E') (w (E' - E)) ^ 7) ^ 7 := hmono _ _ aux_sym_4735
    _ = max ((A * w E' ^ 7) ^ 7) ((A * w (E' - E) ^ 7) ^ 7) := by
      rcases le_total (w E') (w (E' - E)) with h | h
      · rw [max_eq_right h, max_eq_right (hmono _ _ h)]
      · rw [max_eq_left h, max_eq_left (hmono _ _ h)]
    _ < R := max_lt (hY.trans_lt h_step_16686) (hdiff.trans_lt h_step_28252)

theorem lt_of_derivation_lem_92 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : aux_sym_348 p K F D) (u : Fin 4 → F) (a b c e : Fin 4)
    (h : pp D S.aux_sym_6643 u a b < pp D S.aux_sym_6643 u c e) (d : S.Dir) :
    pp D (S.w d) u a b < aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) u := by
  have h0 : S.aux_sym_6643 (u a * u b * aux_sym_165 D (u a / u b) ^ 7) < S.aux_sym_6643 (u c * u e * aux_sym_165 D (u c / u e) ^ 7) := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (aux_sym_4 S.aux_sym_6643 u ^ 2)⁻¹
    simp only [pp] at h
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hm
    exact absurd h (not_lt.2 hm)
  have h1 := aux_lt_lem_159 S d h0
  have hN : aux_sym_4 (S.w d) u ≠ 0 := by
    intro hz
    have hc : S.w d (u c) ≤ 0 := Finset.sup_le_iff.1 (le_of_eq hz) c (Finset.mem_univ c)
    have hc0 : u c = 0 := (Valuation.zero_iff _).1 (le_antisymm hc zero_le')
    rw [hc0] at h1
    simp at h1
  have h2 : pp D (S.w d) u a b < pp D (S.w d) u c e := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (aux_sym_4 (S.w d) u ^ 2)
    simp only [pp] at hm
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at hm
    exact absurd h1 (not_lt.2 hm)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (c, e)))

theorem lt_of_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : aux_sym_348 p K F D) (u : Fin 4 → F) (σ : Perm (Fin 4))
    (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D (S.w d) (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 at hz ⊢
  rw [eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140] at hz ⊢
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
  have hc' : aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u = pp D S.aux_sym_6643 u c.1 c.2 := hc
  rw [hc', max_lt_iff] at hz
  exact max_lt (lt_of_derivation_lem_92 S u _ _ _ _ hz.1 d)
    (lt_of_derivation_lem_92 S u _ _ _ _ hz.2 d)

theorem aux_eq_lem_14580 : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ a b c : Bool,
    σ = swap 1 i.succ * ((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1)) := by
  decide

theorem eq_of_valuation_derivation_lem_212 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    pp D w a i j = pp D w a j i := by
  have h : aux_sym_165 D (a j / a i) = -aux_sym_165 D (a i / a j) := by
    rw [← inv_div]
    unfold aux_sym_165
    rw [Derivation.leibniz_inv, smul_eq_mul]
    rcases eq_or_ne (a i / a j) 0 with h0 | h0
    · simp [h0]
    · field_simp
  unfold pp
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (a j) (a i)]

theorem eq_of_valuation_derivation_lem_125 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (a ∘ π) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w a := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    show pp D w (a ∘ π) c.1 c.2 ≤ _
    rw [eq_of_valuation_derivation_lem_140]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [eq_of_valuation_derivation_lem_140] using h

theorem eq_of_valuation_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (aux_sym_43 w (y ∘ swap 0 1) = aux_sym_43 w y ∧ aux_sym_5167.aux_sym_6426.aux_sym_6 D w (y ∘ swap 0 1) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w y) ∧
    (aux_sym_43 w (y ∘ swap 2 3) = aux_sym_43 w y ∧ aux_sym_5167.aux_sym_6426.aux_sym_6 D w (y ∘ swap 2 3) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w y) ∧
    (aux_sym_43 w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = aux_sym_43 w y ∧
      aux_sym_5167.aux_sym_6426.aux_sym_6 D w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w y) := by
  have a0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have a1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have a2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have a3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have aux_sym_3389 : (swap (2 : Fin 4) 3) 0 = 0 := by decide
  have aux_sym_8407 : (swap (2 : Fin 4) 3) 1 = 1 := by decide
  have aux_sym_6691 : (swap (2 : Fin 4) 3) 2 = 3 := by decide
  have aux_sym_5404 : (swap (2 : Fin 4) 3) 3 = 2 := by decide
  have c0 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have c1 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have c2 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have aux_sym_10146 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold aux_sym_43
    rw [eq_of_valuation_lem_182]
    simp only [Function.comp_apply, a0, a1, a2, a3]
    rw [max_comm (w (y 1))]
  · unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140, a0, a1, a2, a3, eq_of_valuation_derivation_lem_212 D w y 1 0]
  · unfold aux_sym_43
    rw [eq_of_valuation_lem_182]
    simp only [Function.comp_apply, aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404]
    rw [max_comm (w (y 3))]
  · unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140, aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, eq_of_valuation_derivation_lem_212 D w y 3 2]
  · unfold aux_sym_43
    rw [eq_of_valuation_lem_182]
    simp only [Function.comp_apply, c0, c1, c2, aux_sym_10146]
    rw [min_comm]
  · unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140, c0, c1, c2, aux_sym_10146, max_comm]

theorem eq_of_valuation_derivation_lem_227 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) (a b c : Bool) :
    aux_sym_43 w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = aux_sym_43 w y ∧
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w y := by
  have e : ∀ (g : Perm (Fin 4)) (t : Bool), (∀ z : Fin 4 → F, aux_sym_43 w (z ∘ g) = aux_sym_43 w z ∧
      aux_sym_5167.aux_sym_6426.aux_sym_6 D w (z ∘ g) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w z) → ∀ z : Fin 4 → F,
      aux_sym_43 w (z ∘ ⇑(if t then g else 1)) = aux_sym_43 w z ∧
      aux_sym_5167.aux_sym_6426.aux_sym_6 D w (z ∘ ⇑(if t then g else 1)) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w z := by
    intro g t h z
    cases t
    · simp
    · simpa using h z
  have g1 := e _ a fun z => (eq_of_valuation_derivation_lem_7 D w z).1
  have g2 := e _ b fun z => (eq_of_valuation_derivation_lem_7 D w z).2.1
  have aux_sym_8244 := e _ c fun z => (eq_of_valuation_derivation_lem_7 D w z).2.2
  rw [Perm.coe_mul, Perm.coe_mul, ← Function.comp_assoc, ← Function.comp_assoc]
  exact ⟨((aux_sym_8244 _).1.trans (g2 _).1).trans (g1 _).1, ((aux_sym_8244 _).2.trans (g2 _).2).trans (g1 _).2⟩

theorem of_derivation_lem_250 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (π : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ π) where
  eq := by rw [← h_step_2799.eq]; exact Equiv.sum_comp π u
  ne k := h_step_2799.ne (π k)
  off k l h := h_step_2799.off (π k) (π l) (π.injective.ne h)
  aux_sym_8187 := by
    obtain ⟨k, l, h⟩ := h_step_2799.aux_sym_8187
    exact ⟨π.symm k, π.symm l, by simpa using h⟩

theorem of_valuation_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hl : AuxNs1402 D w δ q u) (π : Perm (Fin 4)) (hR : aux_sym_5734 D w δ (u ∘ π) = aux_sym_5734 D w δ u) :
    AuxNs1402 D w δ q (u ∘ π) := by
  intro σ E hE
  rw [hR]
  exact hl (π * σ) E hE

theorem mem_of_list_lem_30 {F : Type} [Field F] {N : ℕ} {L : List F} {g a : F}
    (hg : g ∈ auxDef_1897 N L) (ha : a ∈ L) (h0 : a ≠ 0) (n : ℤ) :
    g * a ^ n ∈ auxDef_1897 (N + n.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨t, rfl⟩ := List.get_of_mem ha
  refine ⟨(e + Pi.single t n : Fin L.length → ℤ), fun s => ?_, ?_⟩
  · have h1 := he s
    have h2 : |(Pi.single t n : Fin L.length → ℤ) s| ≤ |n| := by
      rw [Pi.single_apply]; split_ifs <;> simp
    rw [Pi.add_apply, Nat.cast_add, Int.natCast_natAbs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have h3 : ∀ s, L.get s ^ ((e + Pi.single t n : Fin L.length → ℤ) s) =
        L.get s ^ e s * L.get s ^ (Pi.single t n : Fin L.length → ℤ) s := by
      intro s
      by_cases hs : s = t
      · subst hs; rw [Pi.add_apply, zpow_add₀ h0]
      · simp [hs]
    rw [Finset.prod_congr rfl fun s _ => h3 s, Finset.prod_mul_distrib,
      Finset.prod_eq_single (f := fun s => L.get s ^ (Pi.single t n : Fin L.length → ℤ) s) t
        (fun s _ hs => by simp [hs]) (by simp)]
    simp

theorem mem_of_list_lem_42 {F : Type} [Field F] {N M : ℕ} {L : List F} (h : N ≤ M)
    {g : F} (hg : g ∈ auxDef_1897 N L) : g ∈ auxDef_1897 M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun s => (he s).trans (by exact_mod_cast h), rfl⟩

theorem aux_eq_lem_418 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_9748 (a / b) = aux_sym_9748 a - aux_sym_9748 b := by
  rw [div_eq_mul_inv, AuxNs2772.aux_lem_10337 ha (inv_ne_zero hb), aux_eq_lem_11047 hb]; ring

theorem le_of_valuation_derivation_lem_148 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (w : Valuation F Γ) (δ q : F → F)
    (i : Fin 3)
    (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i u))
    (h_step_47087 : aux_sym_5734 D w δ (aux_sym_7863 i u) ≠ 0) (aux_sym_10493 : aux_sym_9748 (aux_sym_5734 D w δ (aux_sym_7863 i u)) = 0)
    (hNN : ¬ aux_sym_7087 D w (aux_sym_7863 i u) →
      aux_sym_5734 D w δ (aux_sym_7863 i u) = (aux_sym_43 w (aux_sym_7863 i u) * aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i u)) ^ 14)
    (h_step_55853 : aux_sym_7087 D w (aux_sym_7863 i u) →
      aux_sym_5734 D w δ (aux_sym_7863 i u) = (aux_sym_43 w (aux_sym_7863 i u) * aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i u)) ^ 6 *
        aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ (aux_sym_7863 i u) ^ 8 ∧
      aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ (aux_sym_7863 i u) < aux_sym_43 w (aux_sym_7863 i u) * aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i u))
    (h_step_45076 : (∃ R : Subalgebra K F, (∀ g ∈ aux_sym_5167.aux_sym_6426.aux_sym_363 u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ aux_sym_9748 (w g)) ∨
      ∀ g ∈ finsetDef_285 D δ q u, g ≠ 0 → w g ≤ 1 → 0 ≤ aux_sym_9748 (w g)) :
    0 ≤ aux_sym_9748 (aux_sym_43 w (aux_sym_7863 i u) / aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i u)) := by
  have hu' : ∀ k, aux_sym_7863 i u k ≠ 0 := fun k => hu _
  have hw : ∀ k, w (aux_sym_7863 i u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (hu' k)
  have h_step_20981 : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hz)
  have h_step_48665 : aux_sym_43 w (aux_sym_7863 i u) ≠ 0 := ne_zero_of_valuation_lem_26 w _ hu'
  have h_step_30881 : aux_sym_43 w (aux_sym_7863 i u) * aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i u) ≠ 0 := mul_ne_zero h_step_48665 h_step_20981
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun l => w (aux_sym_7863 i u l))
  have hnA : aux_sym_4 w (aux_sym_7863 i u) = w (aux_sym_7863 i u k) := hk
  obtain ⟨p, hp⟩ : ∃ p, min (max (w (aux_sym_7863 i u 0)) (w (aux_sym_7863 i u 1)))
      (max (w (aux_sym_7863 i u 2)) (w (aux_sym_7863 i u 3))) = w (aux_sym_7863 i u p) := by
    rcases min_choice (max (w (aux_sym_7863 i u 0)) (w (aux_sym_7863 i u 1)))
      (max (w (aux_sym_7863 i u 2)) (w (aux_sym_7863 i u 3))) with h | h <;> rw [h]
    · rcases max_choice (w (aux_sym_7863 i u 0)) (w (aux_sym_7863 i u 1)) with h' | h' <;> rw [h']
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rcases max_choice (w (aux_sym_7863 i u 2)) (w (aux_sym_7863 i u 3)) with h' | h' <;> rw [h']
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
  have h_step_10537 : aux_sym_43 w (aux_sym_7863 i u) = w (aux_sym_7863 i u p / aux_sym_7863 i u k) := by
    rw [aux_sym_43, hp, hnA, map_div₀]
  have h_step_49394 : w (aux_sym_7863 i u p / aux_sym_7863 i u k) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (hw k)), ← hnA]
    exact Finset.le_sup (f := fun l => w (aux_sym_7863 i u l)) (Finset.mem_univ p)
  obtain ⟨⟨aux_sym_7635, aux_sym_7167⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w (aux_sym_7863 i u) c.1 c.2)
  have h_step_2068 : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i u) = w (aux_sym_7863 i u aux_sym_7635 * aux_sym_7863 i u aux_sym_7167 *
      aux_sym_165 D (aux_sym_7863 i u aux_sym_7635 / aux_sym_7863 i u aux_sym_7167) ^ 7 / aux_sym_7863 i u k ^ 2) := by
    have e : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i u) = pp D w (aux_sym_7863 i u) aux_sym_7635 aux_sym_7167 := hij
    rw [e, pp, hnA, map_div₀, map_pow]
  have hom : aux_sym_165 D (aux_sym_7863 i u aux_sym_7635 / aux_sym_7863 i u aux_sym_7167) ≠ 0 := by
    intro h0; apply h_step_20981; rw [h_step_2068, h0]; simp
  have aux_sym_9897 : 0 ≤ aux_sym_9748 (aux_sym_43 w (aux_sym_7863 i u)) := by
    rw [h_step_10537]
    rcases h_step_45076 with ⟨R, hb, hc⟩ | hg
    · refine (hc _ ?_).2.2
      rw [div_eq_mul_inv]
      exact R.mul_mem (hb _ (Or.inl ⟨_, rfl⟩)).1 (hb _ (Or.inl ⟨_, rfl⟩)).2
    · exact hg _ (AuxNs2772.mem_of_derivation_lem_5 D u hu _ _ δ q) (div_ne_zero (hu' p) (hu' k)) h_step_49394
  have aux_sym_7598 : aux_sym_9748 (aux_sym_43 w (aux_sym_7863 i u) * aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i u)) ≤ 0 := by
    by_cases hN : aux_sym_7087 D w (aux_sym_7863 i u)
    · obtain ⟨hR, hlt⟩ := h_step_55853 hN
      have h_step_45127 : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ (aux_sym_7863 i u) ≠ 0 := by
        intro h0; apply h_step_47087; rw [hR, h0]; simp
      rw [hR, AuxNs2772.aux_lem_10337 (pow_ne_zero _ h_step_30881) (pow_ne_zero _ h_step_45127), aux_eq_lem_10011 h_step_30881,
        aux_eq_lem_10011 h_step_45127] at aux_sym_10493
      push_cast at aux_sym_10493
      have h_step_52953 : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ (aux_sym_7863 i u) =
          w ((∏ l, aux_sym_7863 i u l) * aux_sym_5167.aux_sym_6426.aux_sym_8883 D δ (aux_sym_7863 i u) ^ 7 * aux_sym_7863 i u k ^ 3) := by
        rw [aux_sym_5167.aux_sym_6426.aux_sym_6248, if_pos hN, hnA, ← map_pow, ← Valuation.map_mul]
      have aux_sym_5952 : aux_sym_5167.aux_sym_6426.aux_sym_8883 D δ (aux_sym_7863 i u) ≠ 0 := by
        intro h0; apply h_step_45127; rw [h_step_52953, h0]; simp
      rcases h_step_45076 with ⟨R, hb, hc⟩ | hg
      · have hU : ∀ l, aux_sym_7863 i u l ∈ R ∧ (aux_sym_7863 i u l)⁻¹ ∈ R := fun l => hb _ (Or.inl ⟨_, rfl⟩)
        have hS : aux_sym_7863 i u 0 + aux_sym_7863 i u 1 ∈ R ∧ (aux_sym_7863 i u 0 + aux_sym_7863 i u 1)⁻¹ ∈ R :=
          hb _ (Or.inr ⟨_, _, rfl⟩)
        have aux_sym_2075 : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb' => by
          rw [div_eq_mul_inv]; exact R.mul_mem ha hb'
        have h2 : (2 : F)⁻¹ ∈ R := by
          have := R.algebraMap_mem ((2 : K)⁻¹); rwa [map_inv₀, map_ofNat] at this
        have hg1 : aux_sym_7863 i u 1 / aux_sym_7863 i u 3 ∈ R := aux_sym_2075 _ _ (hU 1).1 (hU 3).2
        have h_step_14340 : (aux_sym_7863 i u 1 / aux_sym_7863 i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact aux_sym_2075 _ _ (hU 3).1 (hU 1).2
        have h_step_23650 : (aux_sym_7863 i u 0 + aux_sym_7863 i u 1) / aux_sym_7863 i u 3 ∈ R := aux_sym_2075 _ _ hS.1 (hU 3).2
        have h_step_24230 : ((aux_sym_7863 i u 0 + aux_sym_7863 i u 1) / aux_sym_7863 i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact aux_sym_2075 _ _ (hU 3).1 hS.2
        have h_step_31368 : aux_sym_5167.aux_sym_6426.aux_sym_8883 D δ (aux_sym_7863 i u) ∈ R := by
          unfold aux_sym_5167.aux_sym_6426.aux_sym_8883 aux_sym_5167.aux_sym_6426.aux_sym_4775 aux_sym_5167.AuxNs3564.symbol
          refine aux_sym_2075 _ _ (R.mul_mem hS.1 (aux_sym_2075 _ _ (aux_sym_2075 _ _ (R.sub_mem
            (R.mul_mem (hc _ hg1).2.1 (hc _ h_step_23650).1) (R.mul_mem (hc _ h_step_23650).2.1 (hc _ hg1).1)) ?_)
            h2)) ?_
          · rw [mul_inv]; exact R.mul_mem h_step_14340 h_step_24230
          · rw [mul_inv]; exact R.mul_mem (hU 1).2 (hU 3).2
        have hj : 0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ (aux_sym_7863 i u)) := by
          rw [h_step_52953]
          exact (hc _ (R.mul_mem (R.mul_mem (R.prod_mem fun l _ => (hU l).1) (R.pow_mem h_step_31368 _))
            (R.pow_mem (hU k).1 _))).2.2
        omega
      · have hL : ∀ l, aux_sym_7863 i u l ∈
            (aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => aux_sym_5167.aux_sym_6426.listDef D δ q (u ∘ σ)) :=
          fun l => List.mem_append_left _ (AuxNs2772.mem_of_derivation_lem D δ u _)
        have h_step_25441 : aux_sym_5167.aux_sym_6426.aux_sym_8883 D δ (aux_sym_7863 i u) ∈
            (aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => aux_sym_5167.aux_sym_6426.listDef D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold aux_sym_5167.aux_sym_6426.aux_sym_1281
          exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)
        have h_step_43160 : aux_sym_165 D (aux_sym_7863 i u aux_sym_7635 / aux_sym_7863 i u aux_sym_7167) ∈
            (aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => aux_sym_5167.aux_sym_6426.listDef D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold aux_sym_5167.aux_sym_6426.aux_sym_1281
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨(swap 1 i.succ) aux_sym_7635, List.mem_finRange _, ?_⟩))
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_ofFn.2 ⟨(swap 1 i.succ) aux_sym_7167, rfl⟩))
        have h1 : (1 : F) ∈ auxDef_1897 0
            (aux_sym_5167.aux_sym_6426.aux_sym_1281 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => aux_sym_5167.aux_sym_6426.listDef D δ q (u ∘ σ)) :=
          ⟨0, fun s => by simp, by simp⟩
        have hm0 := mem_of_list_lem_30 h1 (hL 0) (hu' 0) 1
        have hm1 := mem_of_list_lem_30 hm0 (hL 1) (hu' 1) 1
        have aux_sym_3668 := mem_of_list_lem_30 hm1 (hL 2) (hu' 2) 1
        have aux_sym_1236 := mem_of_list_lem_30 aux_sym_3668 (hL 3) (hu' 3) 1
        have h_step_12318 := mem_of_list_lem_30 aux_sym_1236 h_step_25441 aux_sym_5952 7
        have h_step_21979 := mem_of_list_lem_30 h_step_12318 (hL k) (hu' k) 6
        have h_step_46769 := mem_of_list_lem_30 h_step_21979 (hL p) (hu' p) (-1)
        have h_step_18030 := mem_of_list_lem_30 h_step_46769 (hL aux_sym_7635) (hu' aux_sym_7635) (-1)
        have h_step_38544 := mem_of_list_lem_30 h_step_18030 (hL aux_sym_7167) (hu' aux_sym_7167) (-1)
        have hm := mem_of_list_lem_30 h_step_38544 h_step_43160 hom (-7)
        have h_step_12318 := mem_of_list_lem_42 (M := 400) (by norm_num) hm
        have heq : (1 : F) * aux_sym_7863 i u 0 ^ (1 : ℤ) * aux_sym_7863 i u 1 ^ (1 : ℤ) * aux_sym_7863 i u 2 ^ (1 : ℤ) *
            aux_sym_7863 i u 3 ^ (1 : ℤ) * aux_sym_5167.aux_sym_6426.aux_sym_8883 D δ (aux_sym_7863 i u) ^ (7 : ℤ) *
            aux_sym_7863 i u k ^ (6 : ℤ) * aux_sym_7863 i u p ^ (-1 : ℤ) * aux_sym_7863 i u aux_sym_7635 ^ (-1 : ℤ) *
            aux_sym_7863 i u aux_sym_7167 ^ (-1 : ℤ) * aux_sym_165 D (aux_sym_7863 i u aux_sym_7635 / aux_sym_7863 i u aux_sym_7167) ^ (-7 : ℤ) =
            ((∏ l, aux_sym_7863 i u l) * aux_sym_5167.aux_sym_6426.aux_sym_8883 D δ (aux_sym_7863 i u) ^ 7 * aux_sym_7863 i u k ^ 3) /
            (aux_sym_7863 i u p / aux_sym_7863 i u k * (aux_sym_7863 i u aux_sym_7635 * aux_sym_7863 i u aux_sym_7167 *
              aux_sym_165 D (aux_sym_7863 i u aux_sym_7635 / aux_sym_7863 i u aux_sym_7167) ^ 7 / aux_sym_7863 i u k ^ 2)) := by
          rw [Fin.prod_univ_four]
          have := hu' 0; have := hu' 1; have := hu' 2; have := hu' 3; have := hu' k
          have := hu' p; have := hu' aux_sym_7635; have := hu' aux_sym_7167
          simp only [zpow_neg, zpow_ofNat]
          field_simp
        have h_step_41195 : w (((∏ l, aux_sym_7863 i u l) * aux_sym_5167.aux_sym_6426.aux_sym_8883 D δ (aux_sym_7863 i u) ^ 7 * aux_sym_7863 i u k ^ 3) /
            (aux_sym_7863 i u p / aux_sym_7863 i u k * (aux_sym_7863 i u aux_sym_7635 * aux_sym_7863 i u aux_sym_7167 *
              aux_sym_165 D (aux_sym_7863 i u aux_sym_7635 / aux_sym_7863 i u aux_sym_7167) ^ 7 / aux_sym_7863 i u k ^ 2))) =
            aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ (aux_sym_7863 i u) / (aux_sym_43 w (aux_sym_7863 i u) * aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i u)) := by
          rw [map_div₀, ← h_step_52953, Valuation.map_mul, ← h_step_10537, ← h_step_2068]
        have h_step_13577 := hlt
        rw [← div_lt_one₀ (zero_lt_iff.2 h_step_30881), ← h_step_41195] at h_step_13577
        have hg0 : ((∏ l, aux_sym_7863 i u l) * aux_sym_5167.aux_sym_6426.aux_sym_8883 D δ (aux_sym_7863 i u) ^ 7 * aux_sym_7863 i u k ^ 3) /
            (aux_sym_7863 i u p / aux_sym_7863 i u k * (aux_sym_7863 i u aux_sym_7635 * aux_sym_7863 i u aux_sym_7167 *
              aux_sym_165 D (aux_sym_7863 i u aux_sym_7635 / aux_sym_7863 i u aux_sym_7167) ^ 7 / aux_sym_7863 i u k ^ 2)) ≠ 0 := by
          intro h0; rw [h0, map_zero] at h_step_41195; exact div_ne_zero h_step_45127 h_step_30881 h_step_41195.symm
        have aux_sym_1338 := hg _ (by rw [← heq]; exact h_step_12318) hg0 h_step_13577.le
        rw [h_step_41195, aux_eq_lem_418 h_step_45127 h_step_30881] at aux_sym_1338
        omega
    · have hR := hNN hN
      rw [hR, aux_eq_lem_10011 h_step_30881] at aux_sym_10493
      push_cast at aux_sym_10493
      omega
  rw [aux_eq_lem_418 h_step_48665 h_step_20981]
  rw [AuxNs2772.aux_lem_10337 h_step_48665 h_step_20981] at aux_sym_7598
  omega

theorem le_of_derivation_lem_110 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (σ : Perm (Fin 4)) (x : C.V)
    (d : (C.S x).Dir) (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e')
    (aux_sym_8976 : AuxNs1402 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u)
    (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S x).w d) (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S x).w d) u) :
    0 ≤ aux_sym_9748 (aux_sym_43 ((C.S x).w d) (u ∘ σ) / aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S x).w d) (u ∘ σ)) := by
  obtain ⟨-, h_step_34248, -, -, -, h_step_37440⟩ := hG.1
  have hu : ∀ k, u k ≠ 0 := h_step_2799.ne
  have aux_sym_5848 : (C.S x).w d 2 < 1 := by
    have h := AuxNs2772.aux_lt_lem_159 (C.S x) d (g := (2 : F)) (h := 1)
      (by simpa using (C.S x).small)
    simpa using h
  obtain ⟨i, a, b, c, hσ⟩ := aux_eq_lem_14580 σ
  obtain ⟨h_step_27020, h_step_40089⟩ := eq_of_valuation_derivation_lem_227 D ((C.S x).w d) (aux_sym_7863 i u) a b c
  have hcomp : u ∘ ⇑σ = aux_sym_7863 i u ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4)) := by
    rw [hσ, Perm.coe_mul]; rfl
  have hτ : aux_sym_7863 i u = u ∘ ⇑(swap 1 i.succ : Perm (Fin 4)) := rfl
  have h_step_23541 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (aux_sym_7863 i u) := by
    rw [hτ]; exact of_derivation_lem_250 h_step_2799 _
  have h_step_20194 : aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S x).w d) (aux_sym_7863 i u) = aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S x).w d) u := by
    rw [hτ]; exact eq_of_valuation_derivation_lem_125 D _ u _
  have hS := h_step_34248 K F D u h_step_2799 ((C.S x).w d) ((C.S x).δ d) (C.q x d) aux_sym_5848 ((C.S x).ap d)
    (C.frob x d)
  have h_step_10213 : aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) (aux_sym_7863 i u) = aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) u := by
    rw [hτ]; exact hS.2.1 _
  have hz' : aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S x).w d) (aux_sym_7863 i u) <
      aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S x).w d) (aux_sym_7863 i u) := by
    rw [h_step_20194, ← h_step_40089, ← hcomp]; exact hz
  have h_step_7295 : AuxNs1402 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (aux_sym_7863 i u) :=
    of_valuation_derivation_lem_11 aux_sym_8976 (swap 1 i.succ) (hS.2.1 _)
  obtain ⟨-, hNN, h_step_55853⟩ := h_step_37440 K F D (aux_sym_7863 i u) h_step_23541 _ _ _ aux_sym_5848 ((C.S x).ap d) (C.frob x d)
    h_step_7295 hz'
  have aux_sym_10493 : aux_sym_9748 (aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) (aux_sym_7863 i u)) = 0 := by
    rw [h_step_10213]; exact (hT.2 x).1 d
  have h_step_47087 : aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) (aux_sym_7863 i u) ≠ 0 := by rw [h_step_10213]; exact hS.1
  have h_step_45076 : (∃ R : Subalgebra K F, (∀ g ∈ aux_sym_5167.aux_sym_6426.aux_sym_363 u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ d g ∈ R ∧ 0 ≤ aux_sym_9748 ((C.S x).w d g)) ∨
      ∀ g ∈ finsetDef_285 D ((C.S x).δ d) (C.q x d) u, g ≠ 0 → (C.S x).w d g ≤ 1 →
        0 ≤ aux_sym_9748 ((C.S x).w d g) := by
    rcases C.kinds x d with hE | ⟨R, hb, hc⟩ | ⟨v, aux_sym_6589, -, -, -, h_step_12338⟩
    · exact absurd hE hd
    · exact .inl ⟨R, fun g hg => hb g (hB hg),
        fun g hg => ⟨(hc g hg).1, (hc g hg).2.1, (hc g hg).2.2.2⟩⟩
    · refine .inr fun g hg hg0 hle => ?_
      obtain ⟨h1, h2⟩ := h_step_12338 g hg
      have aux_sym_10642 : v g ≠ 0 := (Valuation.ne_zero_iff _).2 hg0
      have hv1 := h2 hle
      rw [h1]
      rw [AuxNs2772.aux_sym_2097 aux_sym_10642 one_ne_zero] at hv1
      rcases hv1 with h | ⟨-, h⟩
      · rw [aux_sym_6589.1 g, AuxNs2772.aux_sym_1385] at h; exact absurd h (lt_irrefl _)
      · rwa [AuxNs2772.aux_lem_10182] at h
  have h_step_20283 := le_of_valuation_derivation_lem_148 D u hu ((C.S x).w d) ((C.S x).δ d) (C.q x d) i hz'
    h_step_47087 aux_sym_10493 (fun h => (hNN h).2) (fun h => ⟨(h_step_55853 h).1, (h_step_55853 h).2.1⟩) h_step_45076
  rw [hcomp, h_step_27020, eq_of_valuation_derivation_lem_125]
  exact h_step_20283

theorem eq_of_derivation_lem_165 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem eq_of_valuation_derivation_lem_49 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (k l : Fin 4) :
    pp D v a k l = v (a k) * v (a l) * v (aux_sym_165 D (a k) - aux_sym_165 D (a l)) ^ 7 / aux_sym_4 v a ^ 2 := by
  unfold pp
  rw [eq_of_derivation_lem_165 D (ha k) (ha l), Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow]

theorem eq_of_valuation_lem_380 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) :
    aux_sym_4 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)

theorem eq_of_valuation_derivation_lem_233 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (h1 : v (aux_sym_165 D (a 2) - aux_sym_165 D (a 3)) < v (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)))
    (h2 : v (aux_sym_165 D (a 0) - aux_sym_165 D (a 1)) < v (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)))
    (h3 : v (a 0 * a 1 * (aux_sym_165 D (a 0) - aux_sym_165 D (a 1)) ^ 7) <
      v (a 1 * a 3 * (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) ^ 7))
    (h4 : v (a 2 * a 3 * (aux_sym_165 D (a 2) - aux_sym_165 D (a 3)) ^ 7) <
      v (a 1 * a 3 * (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) ^ 7)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D v a = aux_sym_43 v a * v (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) ^ 7 := by
  obtain ⟨m, hm⟩ : ∃ m, v (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) = m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, max (v (a 0)) (v (a 1)) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, max (v (a 2)) (v (a 3)) = Q := ⟨_, rfl⟩
  have hN : aux_sym_4 v a = max P Q := by rw [eq_of_valuation_lem_380, hP, hQ]
  have h_step_17208 : Q ≠ 0 := by
    rw [← hQ]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (ha 2)))
      (le_max_left _ _))
  have aux_sym_7333 : max P Q ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_step_17208) (le_max_right _ _))
  have aux_sym_6804 : aux_sym_4 v a ≠ 0 := by rw [hN]; exact aux_sym_7333
  have h_step_50904 : v (aux_sym_165 D (a 1) - aux_sym_165 D (a 2)) = m := by
    rw [show aux_sym_165 D (a 1) - aux_sym_165 D (a 2) = (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) - (aux_sym_165 D (a 2) - aux_sym_165 D (a 3))
      by ring, Valuation.map_sub_eq_of_lt_left v h1, hm]
  have h_step_9971 : v (aux_sym_165 D (a 0) - aux_sym_165 D (a 3)) = m := by
    rw [show aux_sym_165 D (a 0) - aux_sym_165 D (a 3) = (aux_sym_165 D (a 0) - aux_sym_165 D (a 1)) + (aux_sym_165 D (a 1) - aux_sym_165 D (a 3))
      by ring, Valuation.map_add_eq_of_lt_right v h2, hm]
  have h_step_3269 : v (aux_sym_165 D (a 0) - aux_sym_165 D (a 2)) = m := by
    rw [show aux_sym_165 D (a 0) - aux_sym_165 D (a 2) = (aux_sym_165 D (a 0) - aux_sym_165 D (a 1)) + (aux_sym_165 D (a 1) - aux_sym_165 D (a 2))
      by ring, Valuation.map_add_eq_of_lt_right v (by rw [h_step_50904, ← hm]; exact h2), h_step_50904]
  have h_step_47305 : v (aux_sym_165 D (a 2) - aux_sym_165 D (a 0)) = m := by rw [Valuation.map_sub_swap, h_step_3269]
  have h_step_21646 : v (aux_sym_165 D (a 3) - aux_sym_165 D (a 0)) = m := by rw [Valuation.map_sub_swap, h_step_9971]
  have h_step_38433 : v (aux_sym_165 D (a 2) - aux_sym_165 D (a 1)) = m := by rw [Valuation.map_sub_swap, h_step_50904]
  have h_step_34104 : v (aux_sym_165 D (a 3) - aux_sym_165 D (a 1)) = m := by rw [Valuation.map_sub_swap, hm]
  have aux_sym_3346 : v (aux_sym_165 D (a 1) - aux_sym_165 D (a 0)) = v (aux_sym_165 D (a 0) - aux_sym_165 D (a 1)) :=
    Valuation.map_sub_swap _ _ _
  have h_step_42418 : v (aux_sym_165 D (a 3) - aux_sym_165 D (a 2)) = v (aux_sym_165 D (a 2) - aux_sym_165 D (a 3)) :=
    Valuation.map_sub_swap _ _ _
  simp only [Valuation.map_mul, Valuation.map_pow, hm] at h3 h4
  have p0 : v (a 0) ≤ P := hP ▸ le_max_left _ _
  have p1 : v (a 1) ≤ P := hP ▸ le_max_right _ _
  have aux_sym_1492 : v (a 2) ≤ Q := hQ ▸ le_max_left _ _
  have aux_sym_4257 : v (a 3) ≤ Q := hQ ▸ le_max_right _ _
  have h13 : v (a 1) * v (a 3) * m ^ 7 ≤ P * Q * m ^ 7 := mul_le_mul' (mul_le_mul' p1 aux_sym_4257) le_rfl
  have hX : ∀ k l : Fin 4,
      v (a k) * v (a l) * v (aux_sym_165 D (a k) - aux_sym_165 D (a l)) ^ 7 ≤ P * Q * m ^ 7 := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le)
      | exact (h3.trans_le h13).le
      | (rw [aux_sym_3346, mul_comm (v (a 1))]; exact (h3.trans_le h13).le)
      | exact (h4.trans_le h13).le
      | (rw [h_step_42418, mul_comm (v (a 3))]; exact (h4.trans_le h13).le)
      | (rw [h_step_3269]; exact mul_le_mul' (mul_le_mul' p0 aux_sym_1492) le_rfl)
      | (rw [h_step_9971]; exact mul_le_mul' (mul_le_mul' p0 aux_sym_4257) le_rfl)
      | (rw [h_step_50904]; exact mul_le_mul' (mul_le_mul' p1 aux_sym_1492) le_rfl)
      | (rw [hm]; exact h13)
      | (rw [h_step_47305, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p0 aux_sym_1492) le_rfl)
      | (rw [h_step_21646, mul_comm (v (a 3))]; exact mul_le_mul' (mul_le_mul' p0 aux_sym_4257) le_rfl)
      | (rw [h_step_38433, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p1 aux_sym_1492) le_rfl)
      | (rw [h_step_34104, mul_comm (v (a 3))]; exact h13)
  have aux_sym_9897 : aux_sym_43 v a * m ^ 7 = P * Q * m ^ 7 / aux_sym_4 v a ^ 2 := by
    unfold aux_sym_43
    rw [hP, hQ, hN, ← min_mul_max P Q]
    field_simp
  rw [hm, aux_sym_9897]
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_49 D v a ha]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 aux_sym_6804))).2 (hX c.1 c.2)
  · rcases max_choice (v (a 0)) (v (a 1)) with hi | hi <;> rw [hP] at hi <;>
    rcases max_choice (v (a 2)) (v (a 3)) with hj | hj <;> rw [hQ] at hj
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 2
      rw [eq_of_valuation_derivation_lem_49 D v a ha, h_step_3269, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 3
      rw [eq_of_valuation_derivation_lem_49 D v a ha, h_step_9971, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 2
      rw [eq_of_valuation_derivation_lem_49 D v a ha, h_step_50904, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 3
      rw [eq_of_valuation_derivation_lem_49 D v a ha, hm, ← hi, ← hj]

theorem lt_of_valuation_derivation_lem_87 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (aux_sym_3145 : v (a 0) = v (a 1)) (h_step_53248 : v (a 0) < aux_sym_4 v a) (h2 : v (a 2) = aux_sym_4 v a)
    (h3 : v (a 3) = aux_sym_4 v a)
    (ht : aux_sym_5167.aux_sym_6426.aux_sym_6 D v a < aux_sym_43 v a ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D v a) :
    v (aux_sym_165 D (a 2) - aux_sym_165 D (a 3)) < v (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) ∧
    v (aux_sym_165 D (a 0) - aux_sym_165 D (a 1)) < v (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) ∧
    v (a 0 * a 1 * (aux_sym_165 D (a 0) - aux_sym_165 D (a 1)) ^ 7) <
      v (a 1 * a 3 * (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) ^ 7) ∧
    v (a 2 * a 3 * (aux_sym_165 D (a 2) - aux_sym_165 D (a 3)) ^ 7) <
      v (a 1 * a 3 * (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) ^ 7) := by
  have hpp := eq_of_valuation_derivation_lem_49 D v a ha
  obtain ⟨N, hN⟩ : ∃ N, aux_sym_4 v a = N := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, v (a 0) = s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, v (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) = B := ⟨_, rfl⟩
  obtain ⟨aux_sym_10280, aux_sym_4735⟩ : ∃ E, v (aux_sym_165 D (a 0) - aux_sym_165 D (a 1)) = E := ⟨_, rfl⟩
  obtain ⟨E2, aux_sym_2947⟩ : ∃ E, v (aux_sym_165 D (a 2) - aux_sym_165 D (a 3)) = E := ⟨_, rfl⟩
  rw [hN] at h_step_53248 h2 h3 hpp
  rw [hs] at aux_sym_3145 h_step_53248
  have aux_sym_6804 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff v).2 (ha 2)
  have hs0 : s ≠ 0 := by rw [← hs]; exact (Valuation.ne_zero_iff v).2 (ha 0)
  have h_step_16365 : 0 < N := zero_lt_iff.2 aux_sym_6804
  have aux_sym_9897 : aux_sym_43 v a = s / N := by
    unfold aux_sym_43
    rw [hs, ← aux_sym_3145, h2, h3, max_self, max_self, min_eq_left h_step_53248.le, hN]
  have hr1 : s / N ≤ 1 := (div_le_one₀ h_step_16365).2 h_step_53248.le
  have aux_sym_3078 : pp D v a 0 1 = (s / N) ^ 2 * aux_sym_10280 ^ 7 := by
    rw [hpp, hs, ← aux_sym_3145, aux_sym_4735]; field_simp
  have h_step_6081 : pp D v a 1 0 = pp D v a 0 1 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 1))]
  have h_step_53994 : pp D v a 2 3 = E2 ^ 7 := by
    rw [hpp, h2, h3, aux_sym_2947]; field_simp
  have h_step_55312 : pp D v a 3 2 = pp D v a 2 3 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 3))]
  obtain ⟨μ, hμ⟩ : ∃ μ, max B (max aux_sym_10280 E2) = μ := ⟨_, rfl⟩
  have aux_sym_5718 : B ≤ μ := hμ ▸ le_max_left _ _
  have h_step_10017 : aux_sym_10280 ≤ μ := hμ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h_step_11581 : E2 ≤ μ := hμ ▸ (le_max_right _ _).trans (le_max_right _ _)
  have h_step_30701 : v (aux_sym_165 D (a 1) - aux_sym_165 D (a 2)) ≤ μ := by
    rw [show aux_sym_165 D (a 1) - aux_sym_165 D (a 2) = (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) - (aux_sym_165 D (a 2) - aux_sym_165 D (a 3))
      by ring]
    exact (Valuation.map_sub v _ _).trans (max_le (hB ▸ aux_sym_5718) (aux_sym_2947 ▸ h_step_11581))
  have h_step_2425 : v (aux_sym_165 D (a 0) - aux_sym_165 D (a 3)) ≤ μ := by
    rw [show aux_sym_165 D (a 0) - aux_sym_165 D (a 3) = (aux_sym_165 D (a 0) - aux_sym_165 D (a 1)) + (aux_sym_165 D (a 1) - aux_sym_165 D (a 3))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (aux_sym_4735 ▸ h_step_10017) (hB ▸ aux_sym_5718))
  have h_step_31298 : v (aux_sym_165 D (a 0) - aux_sym_165 D (a 2)) ≤ μ := by
    rw [show aux_sym_165 D (a 0) - aux_sym_165 D (a 2) = (aux_sym_165 D (a 0) - aux_sym_165 D (a 1)) + (aux_sym_165 D (a 1) - aux_sym_165 D (a 2))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (aux_sym_4735 ▸ h_step_10017) h_step_30701)
  have h_step_34221 : v (aux_sym_165 D (a 1) - aux_sym_165 D (a 3)) ≤ μ := hB ▸ aux_sym_5718
  have cr : ∀ k l : Fin 4, v (a k) * v (a l) = s * N →
      pp D v a k l = s / N * v (aux_sym_165 D (a k) - aux_sym_165 D (a l)) ^ 7 := by
    intro k l e
    rw [hpp, e]; field_simp
  have h_step_3123 : ∀ k l : Fin 4, v (aux_sym_165 D (a k) - aux_sym_165 D (a l)) ≤ μ → v (a k) * v (a l) = s * N →
      pp D v a k l ≤ max (aux_sym_5167.aux_sym_6426.aux_sym_6 D v a) (s / N * μ ^ 7) := by
    intro k l z e
    rw [cr k l e]
    exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left' z 7))
  have h_step_49736 : ∀ k l : Fin 4, v (aux_sym_165 D (a l) - aux_sym_165 D (a k)) ≤ μ → v (a l) * v (a k) = s * N →
      pp D v a k l ≤ max (aux_sym_5167.aux_sym_6426.aux_sym_6 D v a) (s / N * μ ^ 7) := by
    intro k l z e
    exact h_step_3123 k l (by rw [Valuation.map_sub_swap]; exact z) (by rw [mul_comm]; exact e)
  have h_step_15640 : v (a 0) * v (a 2) = s * N := by rw [hs, h2]
  have h_step_54770 : v (a 0) * v (a 3) = s * N := by rw [hs, h3]
  have h_step_46467 : v (a 1) * v (a 2) = s * N := by rw [← aux_sym_3145, h2]
  have h_step_28134 : v (a 1) * v (a 3) = s * N := by rw [← aux_sym_3145, h3]
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D v a ≤ max (aux_sym_5167.aux_sym_6426.aux_sym_6 D v a) (s / N * μ ^ 7) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨k, l⟩ := c
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [hpp, sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero, zero_div]
         exact zero_le)
      | exact le_max_of_le_left (le_max_left _ _)
      | (rw [h_step_6081]; exact le_max_of_le_left (le_max_left _ _))
      | exact le_max_of_le_left (le_max_right _ _)
      | (rw [h_step_55312]; exact le_max_of_le_left (le_max_right _ _))
      | exact h_step_3123 0 2 h_step_31298 h_step_15640
      | exact h_step_3123 0 3 h_step_2425 h_step_54770
      | exact h_step_3123 1 2 h_step_30701 h_step_46467
      | exact h_step_3123 1 3 h_step_34221 h_step_28134
      | exact h_step_49736 2 0 h_step_31298 h_step_15640
      | exact h_step_49736 3 0 h_step_2425 h_step_54770
      | exact h_step_49736 2 1 h_step_30701 h_step_46467
      | exact h_step_49736 3 1 h_step_34221 h_step_28134
  have hsq : (s / N) ^ 2 ≤ 1 := pow_le_one₀ zero_le hr1
  have h_step_39367 : aux_sym_5167.aux_sym_6426.aux_sym_6 D v a < aux_sym_5167.aux_sym_6426.aux_sym_2 D v a :=
    ht.trans_le (by rw [aux_sym_9897]; exact mul_le_of_le_one_left zero_le hsq)
  have h_step_55665 : aux_sym_5167.aux_sym_6426.aux_sym_2 D v a ≤ s / N * μ ^ 7 := by
    rcases le_max_iff.1 hep with h | h
    · exact absurd (h_step_39367.trans_le h) (lt_irrefl _)
    · exact h
  have hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D v a < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    calc aux_sym_5167.aux_sym_6426.aux_sym_6 D v a < aux_sym_43 v a ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D v a := ht
      _ ≤ (s / N) ^ 2 * (s / N * μ ^ 7) := by rw [aux_sym_9897]; exact mul_le_mul' le_rfl h_step_55665
  have h23 : E2 ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← h_step_53994]; exact (le_max_right _ _).trans_lt hnn
  have h_step_44633 : (s / N) ^ 2 * aux_sym_10280 ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← aux_sym_3078]; exact (le_max_left _ _).trans_lt hnn
  have h_step_23807 : aux_sym_10280 ^ 7 < s / N * μ ^ 7 := lt_of_mul_lt_mul_left' h_step_44633
  have h_step_33840 : E2 ^ 7 < s / N * μ ^ 7 :=
    h23.trans_le (mul_le_of_le_one_left zero_le hsq)
  have h_step_17785 : aux_sym_10280 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (h_step_23807.trans_le (mul_le_of_le_one_left zero_le hr1))
  have h_step_35648 : E2 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (h_step_33840.trans_le (mul_le_of_le_one_left zero_le hr1))
  have hμB : μ = B := by
    rcases le_total B (max aux_sym_10280 E2) with h | h
    · have hm : max aux_sym_10280 E2 < μ := max_lt h_step_17785 h_step_35648
      rw [← hμ, max_eq_right h] at hm
      exact absurd hm (lt_irrefl _)
    · rw [← hμ, max_eq_left h]
  rw [hμB] at h_step_17785 h_step_35648 h_step_33840
  refine ⟨by rw [aux_sym_2947, hB]; exact h_step_35648, by rw [aux_sym_4735, hB]; exact h_step_17785, ?_, ?_⟩
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [hs, ← aux_sym_3145, aux_sym_4735, h3, hB]
    calc s * s * aux_sym_10280 ^ 7 < s * s * B ^ 7 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h_step_17785 zero_le (by norm_num))
            (zero_lt_iff.2 (mul_ne_zero hs0 hs0))
      _ ≤ s * N * B ^ 7 := mul_le_mul' (mul_le_mul' le_rfl h_step_53248.le) le_rfl
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [aux_sym_2947, h2, h3, ← aux_sym_3145, hB]
    calc N * N * E2 ^ 7 < N * N * (s / N * B ^ 7) :=
          mul_lt_mul_of_pos_left h_step_33840 (zero_lt_iff.2 (mul_ne_zero aux_sym_6804 aux_sym_6804))
      _ = s * N * B ^ 7 := by field_simp

theorem eq_of_derivation_lem_652 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4))
    (ht : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_43 S.aux_sym_6643 (u ∘ σ) ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 (u ∘ σ))
    (hx : valuationAlgHomDef_4 K S.aux_sym_6643 u σ) (d : S.Dir) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) (u ∘ σ) = aux_sym_43 (S.w d) (u ∘ σ) * S.w d (aux_sym_165 D (u (σ 1) / u (σ 3))) ^ 7 := by
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => h_step_2799.ne (σ k)
  obtain ⟨h2, h3, -⟩ := eq_of_valuation_derivation_lem_35 D u h_step_2799 S.aux_sym_6643 σ hx
  obtain ⟨aux_sym_3145, h_step_53248, -⟩ := hx
  have hn : aux_sym_4 S.aux_sym_6643 (u ∘ σ) = aux_sym_4 S.aux_sym_6643 u := eq_of_valuation_lem_182 S.aux_sym_6643 u σ
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := lt_of_valuation_derivation_lem_87 D S.aux_sym_6643 (u ∘ σ) ha aux_sym_3145
    (by rw [hn]; exact h_step_53248) (by rw [hn]; exact h2) (by rw [hn]; exact h3) ht
  rw [eq_of_derivation_lem_165 D (h_step_2799.ne (σ 1)) (h_step_2799.ne (σ 3))]
  exact eq_of_valuation_derivation_lem_233 D (S.w d) (u ∘ σ) ha (aux_lt_lem_159 S d c1) (aux_lt_lem_159 S d c2)
    (aux_lt_lem_159 S d aux_sym_10146) (aux_lt_lem_159 S d aux_sym_10046)

end AuxNs3536


theorem AuxNs3536 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ) :
    ∀ d, aux_sym_9748 ((C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0 := by
  have hu : ∀ k, u k ≠ 0 := h_step_2799.ne
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => h_step_2799.ne (σ k)
  have ht : ∀ y : C.V, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S y).aux_sym_6643 (u ∘ σ) <
      aux_sym_43 (C.S y).aux_sym_6643 (u ∘ σ) ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S y).aux_sym_6643 (u ∘ σ) := fun y => by
    obtain ⟨q0, hq, hl⟩ := aux_sym_8976 y
    exact AuxNs3536.lt_of_valuation_derivation_lem_81 hG u h_step_2799 (C.S y).aux_sym_6643 (C.S y).δ0 q0
      (by simpa using (C.S y).small) (C.S y).aux_sym_1668 hq hl σ (hz y)
  choose g hg0 aux_sym_8786 using fun y => AuxNs3536.ne_zero_of_derivation_lem_7 (C.S y) (u ∘ σ) ha (ht y)
  have key : ∀ (w : Valuation F Γ) (i j : Fin 4), AuxNs3536.AuxNs306 D w (u ∘ σ) i j →
      aux_sym_43 w (u ∘ σ) / aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) = w ((aux_sym_165 D ((u ∘ σ) i / (u ∘ σ) j) ^ 7)⁻¹) := by
    intro w i j h
    rw [AuxNs3536.eq_of_valuation_derivation_lem_95 D w (u ∘ σ) ha i j h, map_inv₀, map_pow,
      div_mul_eq_div_div, div_self (AuxNs3536.ne_zero_of_valuation_lem_26 w _ ha), one_div]
  let val : (Σ y, (C.S y).Dir) → Γ := fun e =>
    aux_sym_43 ((C.S e.1).w e.2) (u ∘ σ) / aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S e.1).w e.2) (u ∘ σ)
  have h_step_41509 : ∀ y, (g y ^ 7)⁻¹ ≠ 0 := fun y => inv_ne_zero (pow_ne_zero _ (hg0 y))
  have aux_sym_1515 : ∀ y d, val ⟨y, d⟩ = (C.S y).w d ((g y ^ 7)⁻¹) := by
    intro y d
    obtain ⟨i, j, hc, he⟩ := aux_sym_8786 y d
    show aux_sym_43 ((C.S y).w d) (u ∘ σ) / aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) (u ∘ σ) = _
    rw [key _ i j hc, map_inv₀, map_pow, he, map_inv₀, map_pow]
  have h1 : ∀ y d, val ⟨y, d⟩ ≠ 0 → (fun _ : ℝ => True) (aux_sym_6360 (val ⟨y, d⟩)) →
      (∀ d', val ⟨y, d'⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨y, d'⟩) = aux_sym_6360 (val ⟨y, d⟩)) ∧
      ((∀ d', 0 ≤ aux_sym_9748 (val ⟨y, d'⟩)) → ∀ d', aux_sym_9748 (val ⟨y, d'⟩) = 0) := by
    intro y d _ _
    refine ⟨fun d' => ⟨?_, ?_⟩, fun hpos d' => ?_⟩
    · rw [aux_sym_1515]; exact (Valuation.ne_zero_iff _).2 (h_step_41509 y)
    · rw [aux_sym_1515, aux_sym_1515, (C.S y).size, (C.S y).size]
    · rw [aux_sym_1515]
      exact AuxNs3536.eq_zero_of_sum_lem_4 (f := fun d'' => aux_sym_9748 ((C.S y).w d'' ((g y ^ 7)⁻¹)))
        ((C.S y).fin _) (fun d'' => by have := hpos d''; rwa [aux_sym_1515] at this)
        (le_of_eq ((C.S y).sum _)) d'
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      aux_sym_6360 (val e') = aux_sym_6360 (val e) - l * aux_sym_9748 (val e) := by
    intro e e' he _
    obtain ⟨i, j, hc, he1⟩ := aux_sym_8786 e.1 e.2
    have hom : aux_sym_165 D (u (σ i) / u (σ j)) ≠ 0 := by
      intro h0
      apply hg0 e.1
      rw [← Valuation.zero_iff ((C.S e.1).w e.2), ← he1]
      show (C.S e.1).w e.2 (aux_sym_165 D (u (σ i) / u (σ j))) = 0
      rw [h0, Valuation.map_zero]
    have hc' := AuxNs3536.of_derivation_lem_284 u hu C σ he i j hc hom
    have aux_sym_4032 : val e = (C.S e.1).w e.2 ((aux_sym_165 D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc
    have ve' : val e' = (C.S e'.1).w e'.2 ((aux_sym_165 D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc'
    obtain ⟨-, -, l, hl, hT'⟩ := C.edge e e' he
    have hlg := (hT' _ (AuxNs3536.mem_of_derivation_lem_39 D u (σ i) (σ j) _ _)).2.1
    have n1 : (C.S e.1).w e.2 (aux_sym_165 D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    have aux_sym_6544 : (C.S e'.1).w e'.2 (aux_sym_165 D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    refine ⟨by rw [ve']; exact (Valuation.ne_zero_iff _).2 (inv_ne_zero (pow_ne_zero _ hom)), l, hl, ?_⟩
    rw [aux_sym_4032, ve', map_inv₀, map_inv₀, map_pow, map_pow, AuxNs3536.aux_eq_lem_10101 (pow_ne_zero _ n1),
      AuxNs3536.aux_eq_lem_10101 (pow_ne_zero _ aux_sym_6544), AuxNs3536.aux_eq_lem_11047 (pow_ne_zero _ n1),
      AuxNs3536.aux_eq_lem_4789 n1, AuxNs3536.aux_eq_lem_4789 aux_sym_6544, AuxNs3536.aux_eq_lem_10011 n1, hlg]
    push_cast; ring
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (val e) := by
    intro e
    by_cases hE : ∃ e', C.Edge e e'
    · exact .inl hE
    · exact .inr (AuxNs3536.le_of_derivation_lem_110 hG K F D u h_step_2799 aux_sym_7039 B hB C hT σ e.1 e.2 hE
        (AuxNs3536.of_derivation_lem_249 hG K F D u h_step_2799 B C hT e.1 e.2)
        (AuxNs3536.lt_of_derivation_lem_10 (C.S e.1) u σ (hz e.1) e.2))
  obtain ⟨d0⟩ := AuxNs3536.nonempty_of_derivation_lem_3 C h_step_2799 hB x
  obtain ⟨Y, h_step_33655, h_step_38981, hY⟩ := AuxNs3536.ne_zero_of_derivation_lem_3 C val (fun _ => True) (fun _ _ _ _ => trivial)
    h1 h2 h3 (e0 := ⟨x, d0⟩) (by rw [aux_sym_1515]; exact (Valuation.ne_zero_iff _).2 (h_step_41509 x)) trivial
  intro d
  have hH := AuxNs3536.eq_of_derivation_lem_652 (C.S x) u h_step_2799 σ (ht x) hx d
  have h_step_35170 : val ⟨x, d⟩ = ((C.S x).w d (aux_sym_165 D (u (σ 1) / u (σ 3))) ^ 7)⁻¹ := by
    show aux_sym_43 ((C.S x).w d) (u ∘ σ) / aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S x).w d) (u ∘ σ) = _
    rw [hH, div_mul_eq_div_div, div_self (AuxNs3536.ne_zero_of_valuation_lem_26 _ _ ha), one_div]
  have h_step_5869 := hY ⟨x, d⟩
  rw [h_step_35170] at h_step_5869
  have ho : (C.S x).w d (aux_sym_165 D (u (σ 1) / u (σ 3))) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), inv_zero] at h_step_5869; exact h_step_33655 h_step_5869.symm
  have aux_sym_1338 : aux_sym_9748 ((C.S x).w d (aux_sym_165 D (u (σ 1) / u (σ 3)))) = 0 := by
    have := congrArg aux_sym_9748 h_step_5869
    rw [h_step_38981, AuxNs3536.aux_eq_lem_11047 (pow_ne_zero _ ho), AuxNs3536.aux_eq_lem_10011 ho] at this
    omega
  have h_step_8747 : (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (h_step_2799.off _ _ (σ.injective.ne (by decide))) (h_step_2799.ne _))
  have hA := eq_zero_of_derivation_lem_74 hG K F D u h_step_2799 B C hT σ hz aux_sym_8976 x hx d
  rw [Valuation.map_mul, map_pow, map_pow, aux_lem_10337 (pow_ne_zero _ ho) (pow_ne_zero _ h_step_8747),
    AuxNs3536.aux_eq_lem_10011 ho, AuxNs3536.aux_eq_lem_10011 h_step_8747, aux_sym_1338] at hA
  omega

theorem alg_hom_eq_of_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (σ : Perm (Fin 4))
    (hx : valuationAlgHomDef_4 K S.aux_sym_6643 u σ) (aux_sym_5702 : K)
    (hka : S.aux_sym_6643 ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1) < 1) (d : S.Dir) :
    aux_sym_9748 (S.w d (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1)) = aux_sym_9748 (S.w d (u (σ 1) / u (σ 3))) := by
  obtain ⟨hg1, -⟩ := alg_hom_lt_of_valuation_derivation_lem_2 D u h_step_2799 S.aux_sym_6643 σ hx aux_sym_5702 hka
  have h_step_46655 : aux_sym_5702 ≠ 0 := by
    rintro rfl
    rw [RingHom.map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have aux_sym_6142 : algebraMap K F aux_sym_5702 ≠ 0 := (_root_.map_ne_zero _).2 h_step_46655
  have hu3 : u (σ 3) ≠ 0 := h_step_2799.ne (σ 3)
  have hu0 : u (σ 0) ≠ 0 := h_step_2799.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := h_step_2799.ne (σ 1)
  have h1 : S.aux_sym_6643 (u (σ 1) / (algebraMap K F aux_sym_5702 * u (σ 3))) = 1 := by
    rw [map_div₀] at hg1 ⊢; rw [← hx.1]; exact hg1
  have e : u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1 =
      -(u (σ 1) / (algebraMap K F aux_sym_5702 * u (σ 3))) +
        ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1) := by
    field_simp; ring
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1) <
      S.w d (-(u (σ 1) / (algebraMap K F aux_sym_5702 * u (σ 3)))) := by
    refine aux_lt_lem_159 S d ?_
    rw [Valuation.map_neg, h1]; exact hka
  have e2 : u (σ 1) / (algebraMap K F aux_sym_5702 * u (σ 3)) =
      u (σ 1) / u (σ 3) * algebraMap K F aux_sym_5702⁻¹ := by
    rw [map_inv₀]; field_simp
  have hn1 : S.w d (u (σ 1) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero hu1 hu3)
  have hn2 : S.w d (algebraMap K F aux_sym_5702⁻¹) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (inv_ne_zero h_step_46655))
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg, e2, Valuation.map_mul,
    aux_lem_10337 hn1 hn2, S.const, add_zero]

theorem eq_of_derivation_lem_301 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (σ : Perm (Fin 4))
    (hx : valuationAlgHomDef_4 K S.aux_sym_6643 u σ) (d : S.Dir) :
    aux_sym_9748 (S.w d (u (σ 0) / u (σ 2))) = aux_sym_9748 (S.w d (u (σ 0) / u (σ 3))) := by
  obtain ⟨h2, h3, aux_sym_3145⟩ := eq_of_valuation_derivation_lem_35 D u h_step_2799 S.aux_sym_6643 σ hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_step_2799.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  have aux_sym_6544 : u (σ 2) ≠ 0 := h_step_2799.ne _
  have aux_sym_1186 : u (σ 3) ≠ 0 := h_step_2799.ne _
  have e : u (σ 2) / u (σ 3) = -1 + -((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    field_simp
    linear_combination hs
  have h_step_14694 : S.aux_sym_6643 (-((u (σ 0) + u (σ 1)) / u (σ 3))) < S.aux_sym_6643 (-1) := by
    rw [Valuation.map_neg, Valuation.map_neg, Valuation.map_one, map_div₀, aux_sym_3145, h3]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 aux_sym_1186) |>.trans_eq h3)).2 hx.2.1
  have hw : S.w d (u (σ 2) / u (σ 3)) = 1 := by
    rw [e, Valuation.map_add_eq_of_lt_left _ (aux_lt_lem_159 S d h_step_14694), Valuation.map_neg,
      Valuation.map_one]
  have e2 : u (σ 0) / u (σ 2) = u (σ 0) / u (σ 3) / (u (σ 2) / u (σ 3)) := by
    field_simp
  rw [e2, map_div₀, hw, div_one]

theorem alg_hom_eq_of_derivation_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (σ : Perm (Fin 4)) (aux_sym_5702 : K)
    (hka : S.aux_sym_6643 ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1) < 1) (d : S.Dir) :
    aux_sym_9748 (S.w d (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)))) = aux_sym_9748 (S.w d (u (σ 0) / u (σ 3))) := by
  have h_step_46655 : aux_sym_5702 ≠ 0 := by
    rintro rfl
    rw [(algebraMap K F).map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have hk : algebraMap K F aux_sym_5702 ≠ 0 := (_root_.map_ne_zero _).2 h_step_46655
  by_cases h0 : u (σ 0) = 0
  · simp [h0]
  by_cases h3 : u (σ 3) = 0
  · simp [h3]
  have e : u (σ 0) / u (σ 3) = u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) * algebraMap K F aux_sym_5702 := by
    field_simp
  rw [e, Valuation.map_mul, aux_lem_10337, S.const d aux_sym_5702, add_zero]
  · exact (Valuation.ne_zero_iff _).2 (div_ne_zero h0 (mul_ne_zero hk h3))
  · exact (Valuation.ne_zero_iff _).2 hk

theorem eq_of_valuation_lem_225 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : aux_sym_9748 (w (a / b)) = aux_sym_9748 (w a) - aux_sym_9748 (w b) := by
  have h := aux_lem_10337 ((Valuation.ne_zero_iff w).2 (div_ne_zero ha hb))
    ((Valuation.ne_zero_iff w).2 hb)
  rw [← Valuation.map_mul, div_mul_cancel₀ _ hb] at h
  omega

theorem eq_zero_of_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) :
    u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
  have h := h_step_2799.eq
  rw [← Equiv.sum_comp σ] at h
  simpa [Fin.sum_univ_four] using h

theorem of_derivation_lem_25 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans h_step_2799.eq
  ne i := h_step_2799.ne (σ i)
  off i j h := h_step_2799.off (σ i) (σ j) (σ.injective.ne h)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := h_step_2799.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem le_of_valuation_derivation_lem_80 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  refine Finset.sup_le fun c _ => ?_
  have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
    (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
  simpa [eq_of_valuation_derivation_lem_140] using h

theorem lt_of_derivation_lem_42 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (S : aux_sym_348 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hl : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u) (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u)
    (aux_sym_3145 : S.aux_sym_6643 (u (σ 0)) ≤ S.aux_sym_6643 (u (σ 1)))
    (hs : S.aux_sym_6643 (u (σ 0) + u (σ 1)) = S.aux_sym_6643 (u (σ 1))) :
    S.aux_sym_6643 (u (σ 0) + u (σ 1)) < S.aux_sym_6643 (u (σ 3)) := by
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_31842 := of_derivation_lem_25 h_step_2799 σ
  have hR := (hG.1.2.1 K F D u h_step_2799 S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 hf).2.1 σ
  have h_step_20021 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) := by
    intro τ E hE
    rw [hR]
    exact hl (σ * τ) E hE
  have hT := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_step_31842 S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 hf h_step_20021
    (lt_of_lt_of_le hz (le_of_valuation_derivation_lem_80 D S.aux_sym_6643 u σ))
  have h_step_42453 : ¬ aux_sym_7087 D S.aux_sym_6643 (u ∘ σ) := fun h => by
    have h' := h.2.1
    simp only [Function.comp_apply] at h'
    rw [hs] at h'
    exact lt_irrefl _ h'
  have aux_sym_9897 := (hT.2.1 h_step_42453).1
  unfold aux_sym_5167.AuxNs3564.aux_sym_43 at aux_sym_9897
  simp only [Function.comp_apply, eq_of_valuation_lem_182] at aux_sym_9897
  have hN : 0 < aux_sym_4 S.aux_sym_6643 u := lt_of_lt_of_le ((Valuation.pos_iff _).2 (h_step_2799.ne (σ 1)))
    (Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ _))
  rw [div_lt_one₀ hN] at aux_sym_9897
  have hsum := eq_zero_of_derivation_lem_28 h_step_2799 σ
  have e2 : u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) := by linear_combination hsum
  have h_step_23490 : u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) := by linear_combination hsum
  by_contra aux_sym_1561
  push_neg at aux_sym_1561
  have a3 : S.aux_sym_6643 (u (σ 3)) ≤ S.aux_sym_6643 (u (σ 1)) := hs ▸ aux_sym_1561
  have a2 : S.aux_sym_6643 (u (σ 2)) ≤ S.aux_sym_6643 (u (σ 1)) := by
    rw [e2]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg, hs]) a3
  have aux_sym_3246 : ∀ j, S.aux_sym_6643 (u (σ j)) ≤ S.aux_sym_6643 (u (σ 1)) := by
    intro j
    fin_cases j
    · exact aux_sym_3145
    · exact le_rfl
    · exact a2
    · exact a3
  have h_step_41110 : aux_sym_4 S.aux_sym_6643 u ≤ S.aux_sym_6643 (u (σ 1)) := Finset.sup_le fun i _ => by
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact aux_sym_3246 j
  rw [max_eq_right aux_sym_3145, min_lt_iff] at aux_sym_9897
  rcases aux_sym_9897 with h | h
  · exact lt_irrefl _ (lt_of_lt_of_le h h_step_41110)
  · have h' : S.aux_sym_6643 (u (σ 2) + u (σ 3)) < S.aux_sym_6643 (u (σ 1)) :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (lt_of_lt_of_le h h_step_41110)
    rw [h_step_23490, Valuation.map_neg, hs] at h'
    exact lt_irrefl _ h'

theorem lt_of_derivation_lem_147 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (S : aux_sym_348 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hl : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u) (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u)
    (h : S.aux_sym_6643 (u (σ 0)) < S.aux_sym_6643 (u (σ 1))) (d : S.Dir) :
    S.w d (u (σ 0)) < S.w d (u (σ 1)) ∧ S.w d (u (σ 0) + u (σ 1)) < S.w d (u (σ 3)) :=
  ⟨aux_lt_lem_159 S d h, aux_lt_lem_159 S d (lt_of_derivation_lem_42 hG K F D u h_step_2799 S σ q0 hf hl hz h.le
    (Valuation.map_add_eq_of_lt_right _ h))⟩

theorem of_derivation_lem_31 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (S : aux_sym_348 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hl : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u) (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u)
    (heq : S.aux_sym_6643 (u (σ 0)) = S.aux_sym_6643 (u (σ 1))) (e : S.Dir)
    (he : S.w e (u (σ 0)) < S.w e (u (σ 1))) : valuationAlgHomDef_4 K S.aux_sym_6643 u σ := by
  have h1 := h_step_2799.ne (σ 1)
  have hg1 : S.aux_sym_6643 (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 h1)]
  have aux_sym_1561 : S.w e (u (σ 0) / u (σ 1)) < 1 := by
    rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 h1)]
    exact he
  have hnc : ∀ c : K, ¬ S.aux_sym_6643 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
    intro c hc
    have h_step_7763 : S.aux_sym_6643 (algebraMap K F c) = 1 := by
      have h' := Valuation.map_eq_of_sub_lt S.aux_sym_6643 (show S.aux_sym_6643 (algebraMap K F c - u (σ 0) / u (σ 1)) <
        S.aux_sym_6643 (u (σ 0) / u (σ 1)) by rw [Valuation.map_sub_swap, hg1]; exact hc)
      rw [h', hg1]
    have hc0 : algebraMap K F c ≠ 0 := fun z => by
      rw [z, Valuation.map_zero] at h_step_7763
      exact zero_ne_one h_step_7763
    have aux_sym_7728 : S.w e (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
      have h' := aux_lt_lem_159 S e (show S.aux_sym_6643 (u (σ 0) / u (σ 1) - algebraMap K F c) < S.aux_sym_6643 1 by
        rw [Valuation.map_one]; exact hc)
      rwa [Valuation.map_one] at h'
    have hlt : S.w e (algebraMap K F c) < 1 := by
      have h' : algebraMap K F c = u (σ 0) / u (σ 1) - (u (σ 0) / u (σ 1) - algebraMap K F c) := by
        ring
      rw [h']
      exact Valuation.map_sub_lt _ aux_sym_1561 aux_sym_7728
    have aux_sym_3753 : S.w e (algebraMap K F c) = 1 :=
      aux_eq_lem_1849 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero
      (by rw [S.size, h_step_7763]) (by rw [S.const, aux_lem_10182])
    exact ne_of_lt hlt aux_sym_3753
  have hsum : S.aux_sym_6643 (u (σ 0) + u (σ 1)) = S.aux_sym_6643 (u (σ 1)) := by
    have e1 : u (σ 0) + u (σ 1) = (u (σ 0) / u (σ 1) + 1) * u (σ 1) := by field_simp
    rw [e1, Valuation.map_mul]
    have h' : S.aux_sym_6643 (u (σ 0) / u (σ 1) + 1) = 1 := by
      apply le_antisymm
      · exact Valuation.map_add_le _ hg1.le (by rw [Valuation.map_one])
      · by_contra hlt
        push_neg at hlt
        apply hnc (-1)
        simpa [sub_eq_add_neg] using hlt
    rw [h', one_mul]
  have hlt := lt_of_derivation_lem_42 hG K F D u h_step_2799 S σ q0 hf hl hz heq.le hsum
  refine ⟨heq, ?_, hnc⟩
  rw [heq, ← hsum]
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ _))

theorem lt_of_derivation_lem_138 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ) (d : (C.S x).Dir)
    (hpos : 0 < aux_sym_9748 ((C.S x).w d (u (σ 0) / u (σ 3)))) :
    (C.S x).w d (u (σ 0)) < (C.S x).w d (u (σ 1)) ∧
      (C.S x).w d (u (σ 0) + u (σ 1)) < (C.S x).w d (u (σ 3)) := by
  obtain ⟨-, h_step_27707, hbe⟩ := eq_of_valuation_derivation_lem_35 D u h_step_2799 (C.S x).aux_sym_6643 σ hx
  have h_step_43326 := AuxNs3536 hG K F D u h_step_2799 aux_sym_7039 B hB C hT σ hz aux_sym_8976 x hx d
  have h3 := h_step_2799.ne (σ 3)
  have hs0 : u (σ 0) + u (σ 1) ≠ 0 := h_step_2799.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  refine ⟨?_, aux_lt_lem_159 (C.S x) d (by rw [hbe, h_step_27707]; exact hx.2.1)⟩
  have hw0 : (C.S x).aux_sym_6643 (u (σ 0) / u (σ 3)) = (C.S x).aux_sym_6643 ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [map_div₀, map_div₀, hbe]
  have hab : (C.S x).w d (u (σ 0) / u (σ 3)) < (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [aux_sym_6745 ((Valuation.ne_zero_iff _).2 (div_ne_zero (h_step_2799.ne _) h3))
      ((Valuation.ne_zero_iff _).2 (div_ne_zero hs0 h3))]
    exact Or.inr ⟨by rw [(C.S x).size, (C.S x).size, hw0], by rw [h_step_43326]; exact hpos⟩
  rw [map_div₀, map_div₀, div_lt_div_iff_of_pos_right ((Valuation.pos_iff _).2 h3)] at hab
  have e1 : (C.S x).w d (u (σ 1)) = (C.S x).w d (u (σ 0) + u (σ 1)) := by
    have h' := Valuation.map_sub_eq_of_lt_left _ hab
    rwa [add_sub_cancel_left] at h'
  rw [e1]
  exact hab

theorem lt_of_derivation_lem_120 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (B : Set F) (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (x : C.V) (aux_sym_2099 : ∀ y, valuationAlgHomDef_4 K (C.S y).aux_sym_6643 u σ → C.height x ≤ C.height y) (y z : C.V)
    (f : (C.S y).Dir) (e' : (C.S z).Dir) (hE : C.Edge ⟨y, f⟩ ⟨z, e'⟩)
    (hzy : C.height z < C.height y) (hyx : C.height y ≤ C.height x)
    (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1))) :
    (C.S z).aux_sym_6643 (u (σ 0)) < (C.S z).aux_sym_6643 (u (σ 1)) := by
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ hE
  have ht := (t _ (mem_of_derivation_lem_5 D u h_step_2799.ne (σ 1) (σ 0) ((C.S y).δ f) (C.q y f))).2.2
  have p0 := h_step_2799.ne (σ 0)
  have aux_sym_10234 : (C.S z).w e' (u (σ 0)) < (C.S z).w e' (u (σ 1)) := by
    by_contra hn
    push_neg at hn
    have h' : (C.S z).w e' (u (σ 1) / u (σ 0)) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)]
      exact hn
    have h'' := ht.2 h'
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)] at h''
    exact absurd h1 (not_lt.2 h'')
  rcases lt_trichotomy ((C.S z).aux_sym_6643 (u (σ 0))) ((C.S z).aux_sym_6643 (u (σ 1))) with h | h | h
  · exact h
  · exfalso
    obtain ⟨q0, hf, hl⟩ := aux_sym_8976 z
    have hb := of_derivation_lem_31 hG K F D u h_step_2799 (C.S z) σ q0 hf hl (hz z) h e' aux_sym_10234
    have := aux_sym_2099 z hb
    omega
  · exact absurd aux_sym_10234 (not_lt.2 (aux_lt_lem_159 (C.S z) e' h).le)

theorem of_derivation_lem_21 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (k : Fin 4 → ℕ) (aux_sym_2075 : AuxNs190 u C k) (σ : Perm (Fin 4))
    (y : C.V) (f : (C.S y).Dir) (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1)))
    (h2 : (C.S y).w f (u (σ 0) + u (σ 1)) < (C.S y).w f (u (σ 3)))
    (aux_sym_9899 : ¬ ∃ e', C.Edge ⟨y, f⟩ e') :
    (k (σ 0) : ℤ) ∣ aux_sym_9748 ((C.S y).w f (u (σ 0) / u (σ 3))) := by
  rw [eq_of_valuation_lem_225 _ (h_step_2799.ne _) (h_step_2799.ne _)]
  rcases (C.kinds y f).resolve_left aux_sym_9899 with hF | hE
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, aux_sym_9748 ((C.S y).w f (u i)) = 0 := by
      intro i
      have hm : u i ∈ B := hB (Or.inl ⟨i, rfl⟩)
      have a := (hR' _ (hR _ hm).1).2.2.2
      have b := (hR' _ (hR _ hm).2).2.2.2
      have c := aux_lem_10337 ((Valuation.ne_zero_iff ((C.S y).w f)).2 (h_step_2799.ne i))
        ((Valuation.ne_zero_iff ((C.S y).w f)).2 (inv_ne_zero (h_step_2799.ne i)))
      rw [← Valuation.map_mul, mul_inv_cancel₀ (h_step_2799.ne i), Valuation.map_one, aux_lem_10182] at c
      omega
    rw [h0, h0]
    simp
  · have hd := aux_sym_2075 y f hE (σ 0)
    have e1 : (C.S y).w f (u (σ 0) + u (σ 1)) = (C.S y).w f (u (σ 1)) :=
      Valuation.map_add_eq_of_lt_right _ h1
    have a1 : (C.S y).w f (u (σ 1)) < (C.S y).w f (u (σ 3)) := lt_of_eq_of_lt e1.symm h2
    have a2 : (C.S y).w f (u (σ 2)) ≤ (C.S y).w f (u (σ 3)) := by
      rw [show u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) by
        linear_combination eq_zero_of_derivation_lem_28 h_step_2799 σ]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2.le) le_rfl
    have aux_sym_3246 : ∀ j, (C.S y).w f (u (σ j)) ≤ (C.S y).w f (u (σ 3)) := by
      intro j
      fin_cases j
      · exact (h1.trans a1).le
      · exact a1.le
      · exact a2
      · exact le_rfl
    have hN : aux_sym_4 ((C.S y).w f) u = (C.S y).w f (u (σ 3)) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => (C.S y).w f (u i)) (Finset.mem_univ _))
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact aux_sym_3246 j
    unfold aux_sym_5167.aux_sym_6426.aux_sym_61 at hd
    rw [hN] at hd
    exact hd

theorem of_derivation_alg_hom_lem (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (aux_sym_2075 : AuxNs190 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ)
    (aux_sym_2099 : ∀ y, valuationAlgHomDef_4 K (C.S y).aux_sym_6643 u σ → C.height x ≤ C.height y) (aux_sym_5702 : K)
    (hka : (C.S x).aux_sym_6643 ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.aux_sym_3986 x)
    (hpos : 0 < aux_sym_9748 ((C.S x).w d (u (σ 0) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : AuxNs1162 C x d e)
    (aux_sym_9899 : ¬ ∃ e', C.Edge e e') :
    (k (σ 0) : ℤ) ∣ aux_sym_9748 ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) := by
  have key : ∀ e, AuxNs1162 C x d e → ((C.S e.1).w e.2 (u (σ 0)) < (C.S e.1).w e.2 (u (σ 1)) ∧
      (C.S e.1).w e.2 (u (σ 0) + u (σ 1)) < (C.S e.1).w e.2 (u (σ 3))) ∧
      C.height e.1 ≤ C.height x := by
    intro e he
    induction he with
    | refl =>
      exact ⟨lt_of_derivation_lem_138 hG K F D u h_step_2799 aux_sym_7039 B hB C hT σ hz aux_sym_8976 x hx d hpos, le_rfl⟩
    | @tail b c _ hr ih =>
      obtain ⟨⟨z, e'⟩, hE, hlt, hc⟩ := hr
      obtain ⟨y, f⟩ := b
      obtain ⟨z', g⟩ := c
      obtain rfl : z = z' := hc.symm
      obtain ⟨⟨h1, -⟩, hyx⟩ := ih
      have aux_sym_6589 := lt_of_derivation_lem_120 hG K F D u h_step_2799 B C σ hz aux_sym_8976 x aux_sym_2099 y z f e' hE hlt hyx h1
      obtain ⟨q0, hf, hl⟩ := aux_sym_8976 z
      exact ⟨lt_of_derivation_lem_147 hG K F D u h_step_2799 (C.S z) σ q0 hf hl (hz z) aux_sym_6589 g,
        (lt_of_lt_of_le hlt hyx).le⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := key e he
  obtain ⟨y, f⟩ := e
  exact of_derivation_lem_21 D u h_step_2799 B hB C k aux_sym_2075 σ y f h1 h2 aux_sym_9899

theorem eq_of_derivation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  unfold aux_sym_165
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem eq_of_valuation_derivation_lem_130 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div],
    eq_of_derivation_lem_12 D _ (div_ne_zero (hu i) (hu j)),
    show u j * u i * (-aux_sym_165 D (u i / u j)) ^ 7 = -(u i * u j * aux_sym_165 D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem of_valuation_derivation_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ ((σ * swap 0 1 : Perm (Fin 4)) : Fin 4 → Fin 4)) =
      aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6
  rw [eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140]
  have h0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have h1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have h2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp only [Perm.coe_mul, Function.comp_apply, h0, h1, h2, h3]
  rw [eq_of_valuation_derivation_lem_130 D w u hu (σ 1) (σ 0)]

theorem of_valuation_lem_31 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hx : valuationAlgHomDef_4 K w u σ) :
    valuationAlgHomDef_4 K w u (σ * swap 0 1) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  refine ⟨by rw [e0, e1, h1], by rw [e0, ← h1]; exact h2, fun c hc => ?_⟩
  rw [e0, e1] at hc
  have n1 : u (σ 1) ≠ 0 := fun z => h3 0 (by simp [z])
  have n0 : u (σ 0) ≠ 0 := fun z => h3 0 (by simp [z])
  have hr : w (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have hr' : w (u (σ 1) / u (σ 0)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have h_step_19795 : w (algebraMap K F c) = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := u (σ 1) / u (σ 0)) (by
      rw [Valuation.map_sub_swap, hr']; exact hc), hr']
  have ac : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at h_step_19795; exact zero_ne_one h_step_19795
  apply h3 c⁻¹
  have key : u (σ 0) / u (σ 1) - algebraMap K F c⁻¹ =
      -(u (σ 0) / u (σ 1) * (algebraMap K F c)⁻¹ *
        (u (σ 1) / u (σ 0) - algebraMap K F c)) := by
    rw [map_inv₀]; field_simp; ring
  rw [key, Valuation.map_neg, map_mul, map_mul, hr, map_inv₀, h_step_19795]
  simpa using hc

theorem of_derivation_alg_hom_lem_12 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (aux_sym_2075 : AuxNs190 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ)
    (aux_sym_2099 : ∀ y, valuationAlgHomDef_4 K (C.S y).aux_sym_6643 u σ → C.height x ≤ C.height y) (aux_sym_5702 : K)
    (hka : (C.S x).aux_sym_6643 ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.aux_sym_3986 x)
    (hpos : 0 < aux_sym_9748 ((C.S x).w d (u (σ 1) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : AuxNs1162 C x d e)
    (aux_sym_9899 : ¬ ∃ e', C.Edge e e') :
    (k (σ 1) : ℤ) ∣ aux_sym_9748 ((C.S e.1).w e.2 (u (σ 1) / u (σ 3))) := by
  have hu : ∀ i, u i ≠ 0 := h_step_2799.ne
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  have aux_sym_7858 : (σ * swap 0 1 : Perm (Fin 4)) 3 = σ 3 := by
    simp only [Perm.mul_apply]; rw [show (swap (0 : Fin 4) 1) 3 = 3 by decide]
  have h := of_derivation_alg_hom_lem hG K F D u h_step_2799 aux_sym_7039 B hB C hT k hodd aux_sym_2075 (σ * swap 0 1)
    (fun y => by rw [of_valuation_derivation_lem_23 D _ u hu σ]; exact hz y) aux_sym_8976 x
    (of_valuation_lem_31 _ u σ hx)
    (fun y hy => aux_sym_2099 y (by
      have := of_valuation_lem_31 _ u _ hy
      rwa [mul_assoc, swap_mul_self, mul_one] at this)) aux_sym_5702
    (by rw [e0, e1, aux_sym_7858, add_comm]; exact hka) d hd (by rw [e0, aux_sym_7858]; exact hpos) e he aux_sym_9899
  rw [e0, aux_sym_7858] at h
  exact h

theorem eq_of_valuation_lem_62 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : aux_sym_9748 (w (a / b)) = aux_sym_9748 (w a) - aux_sym_9748 (w b) := by
  have hab : w (a / b) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero ha hb)
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have h := aux_lem_10337 hab hb'
  rw [← Valuation.map_mul, div_mul_cancel₀ a hb] at h
  omega

theorem eq_of_derivation_lem_492 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (σ : Perm (Fin 4)) (hx : valuationAlgHomDef_4 K S.aux_sym_6643 u σ) (d : S.Dir)
    (hb : aux_sym_9748 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0)
    (hneg : aux_sym_9748 (S.w d (u (σ 0) / u (σ 3))) < 0) : S.w d (u (σ 0)) = S.w d (u (σ 1)) := by
  obtain ⟨-, -, hbe⟩ := eq_of_valuation_derivation_lem_35 D u h_step_2799 S.aux_sym_6643 σ hx
  have h0 := h_step_2799.ne (σ 0)
  have h3 := h_step_2799.ne (σ 3)
  have hs := h_step_2799.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hr0 : (u (σ 0) + u (σ 1)) / u (σ 0) ≠ 0 := div_ne_zero hs h0
  have hlg : aux_sym_6360 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) = 0 := by
    rw [S.size, map_div₀, hbe, div_self ((Valuation.ne_zero_iff _).2 h0), aux_sym_1385]
  have aux_sym_1338 : 0 < aux_sym_9748 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    have e : (u (σ 0) + u (σ 1)) / u (σ 0) =
        ((u (σ 0) + u (σ 1)) / u (σ 3)) / (u (σ 0) / u (σ 3)) := by
      field_simp
    rw [e, eq_of_valuation_lem_62 _ (div_ne_zero hs h3) (div_ne_zero h0 h3), hb]
    omega
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / u (σ 0)) < 1 := by
    rw [aux_sym_6745 ((Valuation.ne_zero_iff _).2 hr0) one_ne_zero, aux_sym_1385, aux_lem_10182]
    exact .inr ⟨hlg, aux_sym_1338⟩
  have e1 : u (σ 1) / u (σ 0) = -(1 + -((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    field_simp; ring
  have hw : S.w d (u (σ 1) / u (σ 0)) = 1 := by
    rw [e1, Valuation.map_neg]
    exact Valuation.map_one_add_of_lt _ (by rw [Valuation.map_neg]; exact hlt)
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 h0)] at hw
  exact hw.symm

theorem eq_of_derivation_alg_hom_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : S.aux_sym_6643 a = S.aux_sym_6643 b) (c : K) (hc : S.aux_sym_6643 (a / b - algebraMap K F c) < 1) (d : S.Dir) :
    S.w d a = S.w d b := by
  have hwb : S.aux_sym_6643 b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h1 : S.aux_sym_6643 (a / b) = 1 := by rw [map_div₀, hab, div_self hwb]
  have h_step_19795 : S.aux_sym_6643 (algebraMap K F c) = 1 := by
    have hsub : S.aux_sym_6643 (algebraMap K F c - a / b) < S.aux_sym_6643 (a / b) := by
      rw [h1, ← Valuation.map_neg, neg_sub]; exact hc
    rw [Valuation.map_eq_of_sub_lt _ hsub, h1]
  have hc0 : algebraMap K F c ≠ 0 := fun z => by
    rw [z, Valuation.map_zero] at h_step_19795; exact zero_ne_one h_step_19795
  have hcd : S.w d (algebraMap K F c) = 1 := by
    refine aux_eq_lem_1849 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero ?_ ?_
    · rw [S.size, h_step_19795]
    · rw [S.const, aux_lem_10182]
  have hlt : S.w d (a / b - algebraMap K F c) < 1 := by
    have := aux_lt_lem_159 S d (show S.aux_sym_6643 (a / b - algebraMap K F c) < S.aux_sym_6643 1 by rwa [Valuation.map_one])
    rwa [Valuation.map_one] at this
  have hq : S.w d (a / b) = 1 := by
    have hsub : S.w d (a / b - algebraMap K F c) < S.w d (algebraMap K F c) := by
      rw [hcd]; exact hlt
    have := Valuation.map_eq_of_sub_lt _ hsub
    rwa [hcd] at this
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hb)] at hq
  exact hq

theorem eq_of_valuation_derivation_lem_300 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ π) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [aux_sym_8616.eq_of_valuation_derivation_lem_140]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [aux_sym_8616.eq_of_valuation_derivation_lem_140] using h

theorem alg_hom_lt_of_derivation_lem_3 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (S : aux_sym_348 2 K F D) (σ : Perm (Fin 4))
    (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u) (q0 : F → F)
    (hfr : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (aux_sym_8976 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u) (hnb : ¬ valuationAlgHomDef_4 K S.aux_sym_6643 u σ)
    (heq : S.aux_sym_6643 (u (σ 0)) = S.aux_sym_6643 (u (σ 1))) :
    ∃ c : K, S.aux_sym_6643 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
  by_contra hno
  have hnc : ∀ c : K, ¬ S.aux_sym_6643 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun c h => hno ⟨c, h⟩
  have hu := h_step_2799.ne
  have hle : ∀ i, S.aux_sym_6643 (u i) ≤ aux_sym_4 S.aux_sym_6643 u := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ i)
  have h0 : S.aux_sym_6643 (u (σ 0)) = aux_sym_4 S.aux_sym_6643 u :=
    le_antisymm (hle _) (not_lt.1 fun h => hnb ⟨heq, h, hnc⟩)
  have h_step_2030 : ¬ S.aux_sym_6643 (u (σ 0) + u (σ 1)) < S.aux_sym_6643 (u (σ 1)) := fun h => by
    apply hnc (-1)
    have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; have := hu (σ 1); field_simp; ring
    rw [e, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))).2 h
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_step_2799.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  by_cases hA : max (S.aux_sym_6643 (u (σ 2))) (S.aux_sym_6643 (u (σ 3))) < aux_sym_4 S.aux_sym_6643 u
  · apply h_step_2030
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg, ← heq, h0]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) hA
  · have hB' : max (S.aux_sym_6643 (u (σ 2))) (S.aux_sym_6643 (u (σ 3))) = aux_sym_4 S.aux_sym_6643 u :=
      le_antisymm (max_le (hle _) (hle _)) (not_lt.1 hA)
    have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by
      rw [← h0]; exact (Valuation.ne_zero_iff _).2 (hu _)
    have aux_sym_9897 : aux_sym_43 S.aux_sym_6643 (u ∘ σ) = 1 := by
      unfold aux_sym_43
      rw [aux_sym_8616.eq_of_valuation_lem_182]
      simp only [Function.comp_apply]
      rw [hB', ← heq, max_self, h0, min_self, div_self aux_sym_6804]
    have h_step_1253 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) :=
      { eq := (Equiv.sum_comp σ u).trans h_step_2799.eq
        ne := fun _ => h_step_2799.ne _
        off := fun _ _ h => h_step_2799.off _ _ (σ.injective.ne h)
        aux_sym_8187 := have ⟨i, j, h⟩ := h_step_2799.aux_sym_8187; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
    have aux_sym_4595 : S.aux_sym_6643 2 < 1 := by simpa using S.small
    have h_step_10213 := (hG.1.2.1 K F D u h_step_2799 S.aux_sym_6643 S.δ0 q0 aux_sym_4595 S.aux_sym_1668 hfr).2.1 σ
    have h_step_29967 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) := by
      intro σ' E hE
      rw [h_step_10213]
      exact aux_sym_8976 (σ * σ') E hE
    have h_step_17063 : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 (u ∘ σ) := by
      rw [eq_of_valuation_derivation_lem_300]; exact hz
    obtain ⟨-, hnN, hN⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_step_1253 S.aux_sym_6643 S.δ0 q0 aux_sym_4595 S.aux_sym_1668 hfr h_step_29967 h_step_17063
    by_cases hn : aux_sym_7087 D S.aux_sym_6643 (u ∘ σ)
    · exact h_step_2030 hn.2.1
    · have := (hnN hn).1
      rw [aux_sym_9897] at this
      exact lt_irrefl _ this

theorem aux_eq_lem_14383 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : aux_sym_9748 (γ ^ n) = n * aux_sym_9748 γ := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ n ih => rw [pow_succ, aux_lem_10337 (pow_ne_zero _ h) h, ih]; push_cast; ring

namespace AuxNs4175

theorem eq_of_derivation_lem_160 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (B : Set F)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u = aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S y).aux_sym_6643 (C.S y).δ0 u := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := aux_lt_lem_159 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have h_step_41701 : (C.S y).aux_sym_6643 2 < 1 := by simpa using (C.S y).small
  obtain ⟨q0, h_step_56140, -⟩ := aux_sym_8976 y
  have aux_sym_1930 := (hG.1.2.1 K F D u h_step_2799 _ _ _ h_step_41701 (C.S y).aux_sym_1668 h_step_56140).1
  have hnd := (hG.1.2.1 K F D u h_step_2799 _ _ _ h2 ((C.S y).ap d) (C.frob y d)).1
  obtain ⟨t, ht, -⟩ := C.fld_2792 y
  have hlg := hG.1.2.2.1 K F D u h_step_2799 (C.S y) q0 (C.q y) ⟨t, ht⟩ h_step_56140 (C.frob y) d
  obtain ⟨g, -, hg, -⟩ := (hG.2.2.2.2.2.2.2.2.2 K F D u h_step_2799 (C.S y).aux_sym_6643 (C.S y).aux_sym_6643
    (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
  have aux_sym_10493 : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  refine aux_eq_lem_1849 hnd aux_sym_1930 hlg ?_
  rw [aux_sym_10493, hg, (C.S y).aux_sym_4058]

theorem le_of_valuation_lem_144 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {E E' : F} (h : w E ≤ w E') : aux_sym_344 w v E ≤ aux_sym_344 w v E' := by
  unfold aux_sym_344
  refine pow_le_pow_left' ?_ 7
  simp only [map_div₀, map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl

theorem eq_of_valuation_lem_104 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {π π' : Perm (Fin 4)} (h : π 0 = π' 0) (E : F) : aux_sym_344 w (u ∘ π) E = aux_sym_344 w (u ∘ π') E := by
  have hp : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  unfold aux_sym_344
  rw [hp π, hp π', Function.comp_apply, Function.comp_apply, h]

theorem of_derivation_lem_157 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (B : Set F)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    AuxNs1402 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u := by
  intro σ E hE
  have h2 : (C.S y).w d 2 < 1 := by
    have h := aux_lt_lem_159 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  obtain ⟨h_step_52994, h_step_41090, -⟩ := hG.1.2.1 K F D u h_step_2799 _ _ _ h2 hap hfr
  have hA := eq_of_derivation_lem_160 hG K F D u h_step_2799 B C hT aux_sym_8976 y d
  obtain ⟨Y, -, hY, h_step_16686⟩ := ((hT.2 y).2 (σ 0) d).2 (Set.notMem_empty _)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      auxDef_4460 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold aux_sym_8261 at hY
  rw [dif_pos hex] at hY
  have hc := hex.choose_spec
  generalize hex.choose = ch at hY hc
  have h_step_26366 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ ch.1) :=
    { eq := (Equiv.sum_comp ch.1 u).trans h_step_2799.eq
      ne := fun _ => h_step_2799.ne _
      off := fun _ _ h => h_step_2799.off _ _ (ch.1.injective.ne h)
      aux_sym_8187 := have ⟨i, j, h⟩ := h_step_2799.aux_sym_8187
        ⟨ch.1.symm i, ch.1.symm j, by simpa using h⟩ }
  have h_step_10567 := (hG.1.2.2.2.1 K F D (u ∘ ch.1) h_step_26366 _ _ _ h2 hap hfr).2 _ hc.2
  have hdiff := h_step_10567.2 (ch.1⁻¹ * σ) E
    (by rw [Perm.mul_apply, ← hc.1]; simp)
    (by
      have e : (u ∘ ch.1) ∘ (ch.1⁻¹ * σ) = u ∘ σ := by
        funext i; simp [Perm.mul_apply]
      rw [e]; exact hE)
  rw [h_step_41090] at hdiff
  rw [eq_of_valuation_lem_104 _ u hc.1] at hY hdiff
  have h_step_5862 : (C.S y).w d E ≤ max ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) := by
    have := Valuation.map_sub ((C.S y).w d) ch.2 (ch.2 - E)
    rwa [sub_sub_cancel] at this
  have h_step_12408 : (0 : Γ) < aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.2 h_step_52994
  have aux_sym_4595 : (C.S y).w d 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u <
      aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u :=
    mul_lt_of_lt_one_left h_step_12408 (pow_lt_one' h2 (by norm_num))
  rcases le_total ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) with hm | hm
  · rw [max_eq_right hm] at h_step_5862
    exact lt_of_le_of_lt (le_of_valuation_lem_144 _ _ h_step_5862) (lt_of_le_of_lt hdiff aux_sym_4595)
  · rw [max_eq_left hm] at h_step_5862
    exact lt_of_le_of_lt (le_of_valuation_lem_144 _ _ h_step_5862) (lt_of_le_of_lt hY (hA ▸ h_step_16686))

theorem iff_of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : u 0 ≠ 0) (i j k l : Fin 4) :
    aux_sym_5167.aux_sym_6426.pp D w u i j < aux_sym_5167.aux_sym_6426.pp D w u k l ↔
      w (u i * u j * aux_sym_165 D (u i / u j) ^ 7) < w (u k * u l * aux_sym_165 D (u k / u l) ^ 7) := by
  have h0 : 0 < aux_sym_4 w u := lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold aux_sym_5167.aux_sym_6426.pp
  exact div_lt_div_iff_of_pos_right (pow_pos h0 2)

theorem lt_of_derivation_lem_61 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : u 0 ≠ 0) (S : aux_sym_348 2 K F D) (i j : Fin 4)
    (h : aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u i j < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir) :
    aux_sym_5167.aux_sym_6426.pp D (S.w d) u i j < aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u c.1 c.2
  have h1 : aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u i j < aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u c.1 c.2 := by
    rw [← hc]; exact h
  rw [iff_of_valuation_derivation_lem_4 D _ u hu] at h1
  have h2 := (iff_of_valuation_derivation_lem_4 D (S.w d) u hu i j c.1 c.2).2 (aux_lt_lem_159 S d h1)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem lt_of_derivation_lem_124 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (σ : Perm (Fin 4)) (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D (S.w d) (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) u := by
  have hu := h_step_2799.ne 0
  have key : ∀ w : Valuation F Γ, aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) =
      max (aux_sym_5167.aux_sym_6426.pp D w u (σ 0) (σ 1)) (aux_sym_5167.aux_sym_6426.pp D w u (σ 2) (σ 3)) := fun w => by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6; rw [eq_of_valuation_derivation_lem_140, eq_of_valuation_derivation_lem_140]
  rw [key] at hz ⊢
  exact max_lt (lt_of_derivation_lem_61 D u hu S _ _ (lt_of_le_of_lt (le_max_left _ _) hz) d)
    (lt_of_derivation_lem_61 D u hu S _ _ (lt_of_le_of_lt (le_max_right _ _) hz) d)

theorem le_of_derivation_lem_97 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (B : Set F)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (σ : Perm (Fin 4)) (y : C.V) (d : (C.S y).Dir)
    (hE : valuationDef_23 (C.S y) (C.q y d) (finsetDef_285 D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ aux_sym_9748 (aux_sym_43 ((C.S y).w d) (u ∘ σ)) := by
  have hu : ∀ i, u i ≠ 0 := h_step_2799.ne
  obtain ⟨v, aux_sym_6589, -, -, -, h_step_8076⟩ := hE
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    (fun i => (C.S y).w d ((u ∘ σ) i))
  have hk : ∃ k, min (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) = (C.S y).w d ((u ∘ σ) k) := by
    rcases min_choice (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) with h | h <;> rw [h]
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hk
  have aux_sym_9897 : aux_sym_43 ((C.S y).w d) (u ∘ σ) = (C.S y).w d (u (σ k) / u (σ m)) := by
    unfold aux_sym_43 aux_sym_4
    rw [hk, hm, Valuation.map_div]
    rfl
  have hmem := AuxNs2772.mem_of_derivation_lem_5 D u hu (σ k) (σ m) ((C.S y).δ d) (C.q y d)
  obtain ⟨aux_sym_1338, hle⟩ := h_step_8076 _ hmem
  have hw1 : (C.S y).w d (u (σ k) / u (σ m)) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))]
    have h := Finset.le_sup (f := fun i => (C.S y).w d ((u ∘ σ) i)) (Finset.mem_univ k)
    rw [hm] at h
    simpa using h
  have hv1 := hle hw1
  have aux_sym_8036 : v (u (σ k) / u (σ m)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hu _) (hu _))
  rw [AuxNs2772.aux_sym_2097 aux_sym_8036 one_ne_zero, aux_sym_6589.1, AuxNs2772.aux_sym_1385,
    AuxNs2772.aux_lem_10182] at hv1
  rw [aux_sym_9897, aux_sym_1338]
  rcases hv1 with h | ⟨-, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

theorem mem_of_derivation_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) :
    aux_sym_165 D (u i / u j) ∈ finsetDef_285 D δ q u := by
  unfold finsetDef_285
  refine aux_mem_lem_1255 (by norm_num) (List.mem_append_left _ ?_)
  unfold aux_sym_1281
  refine List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem aux_le_lem_6780 (aux_sym_4208 aux_sym_5577 e : ℤ) (hi : aux_sym_4208 = 0 ∨ 7 ≤ aux_sym_4208) (hj : aux_sym_5577 = 0 ∨ 7 ≤ aux_sym_5577)
    (h0 : aux_sym_4208 = aux_sym_5577 → 0 ≤ e) (h1 : -1 ≤ e) : 0 ≤ aux_sym_4208 + aux_sym_5577 + 7 * e := by
  by_cases h : aux_sym_4208 = aux_sym_5577
  · have := h0 h
    omega
  · omega

theorem le_of_derivation_lem_118 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (y : C.V) (d : (C.S y).Dir)
    (hE : valuationDef_23 (C.S y) (C.q y d) (finsetDef_285 D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) u) := by
  obtain ⟨v, hP, ht, aux_sym_2511, -, h_step_8076⟩ := hE
  set w := (C.S y).w d with hw
  have hu := h_step_2799.ne
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  rw [hc]
  obtain ⟨i, j⟩ := c
  dsimp only
  by_cases h0 : pp D w u i j = 0
  · rw [h0]; simp [aux_sym_9748]
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => w (u k)
  have hnA : aux_sym_4 w u = w (u m) := hm
  have hom : aux_sym_165 D (u i / u j) ≠ 0 := by
    intro h
    apply h0
    simp [pp, h]
  have h_step_31256 : w (u m) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu m)
  have hX : u i * u j * aux_sym_165 D (u i / u j) ^ 7 =
      (u i / u m) * (u j / u m) * aux_sym_165 D (u i / u j) ^ 7 * u m ^ 2 := by
    field_simp [hu m]
  have hpp : pp D w u i j = w ((u i / u m) * (u j / u m) * aux_sym_165 D (u i / u j) ^ 7) := by
    unfold pp
    rw [hnA, hX, Valuation.map_mul (v := w) _ (u m ^ 2), Valuation.map_pow (v := w) (u m),
      mul_div_cancel_right₀ _ (pow_ne_zero _ h_step_31256)]
  have aux_sym_8036 : ∀ a b : F, a ≠ 0 → b ≠ 0 → w a ≠ 0 ∧ w b ≠ 0 := fun a b ha hb =>
    ⟨(Valuation.ne_zero_iff _).2 ha, (Valuation.ne_zero_iff _).2 hb⟩
  have aux_sym_6739 := div_ne_zero (hu i) (hu m)
  have hjm := div_ne_zero (hu j) (hu m)
  rw [hpp, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    aux_lem_10337 (mul_ne_zero (aux_sym_8036 _ _ aux_sym_6739 hjm).1 (aux_sym_8036 _ _ aux_sym_6739 hjm).2)
      (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hom)),
    aux_lem_10337 (aux_sym_8036 _ _ aux_sym_6739 hjm).1 (aux_sym_8036 _ _ aux_sym_6739 hjm).2,
    aux_eq_lem_14383 ((Valuation.ne_zero_iff _).2 hom)]
  have hT := fun a b => mem_of_derivation_lem_5 D u hu a b ((C.S y).δ d) (C.q y d)
  rw [(h_step_8076 _ (hT i m)).1, (h_step_8076 _ (hT j m)).1,
    (h_step_8076 _ (mem_of_derivation_lem_26 D u i j _ _)).1]
  have h_step_11949 : ∀ k, v (u k) ≤ v (u m) := by
    intro k
    have h1 : w (u k / u m) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_step_31256), ← hnA]
      exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)
    have h2 := (h_step_8076 _ (hT k m)).2 h1
    have e : u k = u k / u m * u m := by field_simp [hu m]
    rw [e, Valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  have h_step_3190 : aux_sym_4 v u = v (u m) := le_antisymm (Finset.sup_le fun k _ => h_step_11949 k)
    (Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ m))
  have h_step_26621 : ∀ k, aux_sym_9748 (v (u k / u m)) = aux_sym_61 v u k := by
    intro k
    unfold aux_sym_61
    rw [h_step_3190, eq_of_valuation_lem_62 v (hu k) (hu m)]
  rw [h_step_26621 i, h_step_26621 j]
  have hg := div_ne_zero (hu i) (hu j)
  have h_step_5815 : D (u i / u j) ≠ 0 := by
    intro h; apply hom; simp [aux_sym_165, h]
  obtain ⟨aux_sym_6653, aux_sym_1538⟩ := aux_sym_2511 _ h_step_5815
  have h_step_650 : aux_sym_9748 (v (aux_sym_165 D (u i / u j))) = aux_sym_9748 (v (D (u i / u j))) - aux_sym_9748 (v (u i / u j)) := by
    unfold aux_sym_165
    exact eq_of_valuation_lem_62 v h_step_5815 hg
  have h_step_13826 : aux_sym_9748 (v (u i / u j)) = aux_sym_61 v u i - aux_sym_61 v u j := by
    rw [← h_step_26621 i, ← h_step_26621 j, eq_of_valuation_lem_62 v (hu i) (hu j),
      eq_of_valuation_lem_62 v (hu i) (hu m), eq_of_valuation_lem_62 v (hu j) (hu m)]
    ring
  have key := aux_le_lem_6780 (aux_sym_61 v u i) (aux_sym_61 v u j) (aux_sym_9748 (v (aux_sym_165 D (u i / u j))))
    (aux_sym_7039 v hP ht i) (aux_sym_7039 v hP ht j)
    (fun e => by rw [h_step_650]; have := aux_sym_6653 (by rw [h_step_13826, e, sub_self]); omega)
    (by rw [h_step_650]; omega)
  push_cast
  linarith

def auxDef_12533 : Fin 8 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3],
  ![0, 1, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 0, 1], ![2, 3, 1, 0], ![3, 2, 1, 0]]

theorem aux_eq_lem_9900 : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ n : Fin 8,
    ∀ k, Equiv.swap (1 : Fin 4) i.succ k = σ (auxDef_12533 n k) := by
  decide

theorem eq_of_derivation_lem_402 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  have h := D.leibniz g g⁻¹
  rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  show D g⁻¹ / g⁻¹ = -(D g / g)
  rw [div_inv_eq_mul, div_eq_mul_inv]
  linear_combination -h

theorem eq_of_valuation_derivation_lem_76 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : aux_sym_5167.aux_sym_6426.pp D w u i j = aux_sym_5167.aux_sym_6426.pp D w u j i := by
  unfold aux_sym_5167.aux_sym_6426.pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [e, eq_of_derivation_lem_402 D (div_ne_zero (hu i) (hu j)),
    Odd.neg_pow (by decide : Odd 7), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem aux_sym_620 {F : Type} [Field F] (u : Fin 4 → F) (σ π : Perm (Fin 4))
    (n : Fin 8) (hπ : ∀ k, π k = σ (auxDef_12533 n k)) :
    u (π 0) + u (π 1) = u (σ 0) + u (σ 1) ∨ u (π 0) + u (π 1) = u (σ 2) + u (σ 3) := by
  simp only [hπ]
  fin_cases n <;> simp [auxDef_12533, add_comm]

theorem eq_of_valuation_lem_435 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (auxDef_12533 n k))
    (aux_sym_3145 : w (u (σ 0)) = w (u (σ 1))) (h23 : w (u (σ 2)) = w (u (σ 3))) :
    w (u (π 0)) = w (u (π 1)) ∧ w (u (π 2)) = w (u (π 3)) := by
  simp only [hπ]
  fin_cases n <;> simp [auxDef_12533, aux_sym_3145, h23]

theorem eq_of_valuation_derivation_lem_216 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (auxDef_12533 n k)) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ π) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6
  simp only [aux_sym_8616.eq_of_valuation_derivation_lem_140, hπ]
  have h_step_42554 := eq_of_valuation_derivation_lem_76 D w u hu (σ 1) (σ 0)
  have h32 := eq_of_valuation_derivation_lem_76 D w u hu (σ 3) (σ 2)
  fin_cases n <;> simp [auxDef_12533, h_step_42554, h32, max_comm]

theorem eq_of_valuation_lem_24 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (auxDef_12533 n k)) :
    aux_sym_43 w (u ∘ π) = aux_sym_43 w (u ∘ σ) := by
  unfold aux_sym_43
  rw [aux_sym_8616.eq_of_valuation_lem_182, aux_sym_8616.eq_of_valuation_lem_182]
  simp only [Function.comp_apply, hπ]
  fin_cases n <;> simp [auxDef_12533, max_comm, min_comm]

theorem iff_of_valuation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (aux_sym_6589 : aux_sym_9762 K v) {x : F} (hx : x ≠ 0) : v x ≤ 1 ↔ 0 ≤ aux_sym_9748 (v x) := by
  rw [aux_sym_2097 ((Valuation.ne_zero_iff v).2 hx) one_ne_zero, aux_sym_6589.1 x, aux_sym_1385, aux_lem_10182]
  simp

theorem iff_of_valuation_lem_45 {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (aux_sym_6589 : aux_sym_9762 K v) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v x ≤ v y ↔ aux_sym_9748 (v y) ≤ aux_sym_9748 (v x) := by
  rw [aux_sym_2097 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy), aux_sym_6589.1 x, aux_sym_6589.1 y]
  simp

theorem eq_of_valuation_lem_290 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : aux_sym_9748 (w (x * y)) = aux_sym_9748 (w x) + aux_sym_9748 (w y) := by
  rw [Valuation.map_mul, aux_lem_10337 ((Valuation.ne_zero_iff w).2 hx) ((Valuation.ne_zero_iff w).2 hy)]

theorem eq_zero_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {v : Valuation F Γ} (aux_sym_6589 : aux_sym_9762 K v) {t : F}
    (ht : aux_sym_9748 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → 0 ≤ aux_sym_9748 (v (D g))) ∧ -1 ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (hX : aux_sym_4775 D δ g h ≠ 0) :
    -1 ≤ aux_sym_9748 (v (aux_sym_4775 D δ g h)) ∧ (aux_sym_9748 (v g) = 0 → aux_sym_9748 (v h) = 0 → 0 ≤ aux_sym_9748 (v (aux_sym_4775 D δ g h))) := by
  have aux_sym_9449 : t ≠ 0 := by rintro rfl; simp [aux_sym_9748] at ht
  have h2 : (2 : F) ≠ 0 := by intro h2; apply hX; simp [aux_sym_4775, h2]
  have aux_sym_3543 : v (2 : F) = 1 := by
    refine aux_eq_lem_1849 ((Valuation.ne_zero_iff v).2 h2) one_ne_zero (by rw [aux_sym_6589.1, aux_sym_1385]) ?_
    rw [aux_lem_10182, show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm, aux_sym_6589.2]
  have e : aux_sym_4775 D δ g h = (δ g / g * (D h / h) - δ h / h * (D g / g)) / 2 := by
    simp only [aux_sym_4775, symbol]; field_simp
  have hA : ∀ x, x ≠ 0 → v (δ x / x) ≤ 1 := fun x hx => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hδ x) zero_le'
  have hB : ∀ x, x ≠ 0 → v (D x / x * t) ≤ 1 := fun x hx => by
    by_cases h_step_14152 : D x = 0
    · simp [h_step_14152]
    rw [iff_of_valuation_lem_10 aux_sym_6589 (mul_ne_zero (div_ne_zero h_step_14152 hx) aux_sym_9449),
      eq_of_valuation_lem_290 v (div_ne_zero h_step_14152 hx) aux_sym_9449, eq_of_valuation_lem_62 v h_step_14152 hx, ht]
    have := (hD x h_step_14152).2; omega
  have hB0 : ∀ x, x ≠ 0 → aux_sym_9748 (v x) = 0 → v (D x / x) ≤ 1 := fun x hx h0 => by
    by_cases h_step_14152 : D x = 0
    · simp [h_step_14152]
    rw [iff_of_valuation_lem_10 aux_sym_6589 (div_ne_zero h_step_14152 hx), eq_of_valuation_lem_62 v h_step_14152 hx, h0]
    have := (hD x h_step_14152).1 (le_of_eq h0.symm); omega
  constructor
  · have hle : v (aux_sym_4775 D δ g h * t) ≤ 1 := by
      have e' : aux_sym_4775 D δ g h * t = (δ g / g * (D h / h * t) - δ h / h * (D g / g * t)) / 2 := by
        rw [e]; ring
      rw [e', map_div₀, aux_sym_3543, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB h hh)
      · exact mul_le_one' (hA h hh) (hB g hg)
    rw [iff_of_valuation_lem_10 aux_sym_6589 (mul_ne_zero hX aux_sym_9449), eq_of_valuation_lem_290 v hX aux_sym_9449,
      ht] at hle
    omega
  · intro hg0 aux_sym_8602
    have hle : v (aux_sym_4775 D δ g h) ≤ 1 := by
      rw [e, map_div₀, aux_sym_3543, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB0 h hh aux_sym_8602)
      · exact mul_le_one' (hA h hh) (hB0 g hg hg0)
    exact (iff_of_valuation_lem_10 aux_sym_6589 hX).1 hle

theorem mem_of_derivation_lem_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (a b : Fin 4) :
    u a + u b ∈ aux_sym_1281 D δ u := by
  unfold aux_sym_1281
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨a, List.mem_finRange a,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨b, rfl⟩))⟩))

theorem mem_of_derivation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 3) :
    aux_sym_8883 D δ (aux_sym_7863 i u) ∈ aux_sym_1281 D δ u := by
  unfold aux_sym_1281
  exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)

theorem le_of_derivation_lem_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (S : aux_sym_348 2 K F D) (q : F → F) (d : S.Dir)
    (hE : valuationDef_23 S q (finsetDef_285 D (S.δ d) q u) d) (i : Fin 3)
    (hN : aux_sym_7087 D (S.w d) (aux_sym_7863 i u))
    (aux_sym_3145 : S.w d (aux_sym_7863 i u 0) = S.w d (aux_sym_7863 i u 1))
    (h23 : S.w d (aux_sym_7863 i u 2) = S.w d (aux_sym_7863 i u 3))
    (hj : aux_sym_5167.aux_sym_6426.aux_sym_6248 D (S.w d) (S.δ d) (aux_sym_7863 i u) ≠ 0) :
    0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_6248 D (S.w d) (S.δ d) (aux_sym_7863 i u)) := by
  obtain ⟨v, aux_sym_10432, ⟨t, ht⟩, hD, h_step_28904, h_step_12338⟩ := hE
  have hu := h_step_2799.ne
  set π := Equiv.swap (1 : Fin 4) i.succ with hπ
  have hc : aux_sym_7863 i u = u ∘ π := rfl
  set c := aux_sym_7863 i u with h_step_47321
  set w := S.w d with h_step_21501
  set δ := S.δ d with h_step_52427
  have h_step_54076 : ∀ k, c k = u (π k) := fun k => by rw [hc]; rfl
  have hc0 : ∀ k, c k ≠ 0 := fun k => by rw [h_step_54076]; exact hu _
  have hmem : ∀ g ∈ aux_sym_1281 D δ u, g ∈ finsetDef_285 D δ q u := fun g hg =>
    aux_mem_lem_1255 (by norm_num) (List.mem_append_left _ hg)
  have h_step_47825 : ∀ k, aux_sym_9748 (w (c k)) = aux_sym_9748 (v (c k)) := fun k =>
    (h_step_12338 _ (hmem _ (by rw [h_step_54076]; exact mem_of_derivation_lem D δ u _))).1
  have h_step_1239 : c 0 + c 1 ≠ 0 := by
    rw [h_step_54076, h_step_54076]; exact h_step_2799.off _ _ (π.injective.ne (by decide))
  have h_step_53723 : aux_sym_9748 (w (c 0 + c 1)) = aux_sym_9748 (v (c 0 + c 1)) :=
    (h_step_12338 _ (hmem _ (by rw [h_step_54076, h_step_54076]; exact mem_of_derivation_lem_47 D δ u _ _))).1
  have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ c = w ((∏ k, c k) * aux_sym_8883 D δ c ^ 7) * aux_sym_4 w c ^ 3 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248; rw [if_pos hN]
  rw [hjs] at hj ⊢
  have aux_sym_6804 : aux_sym_4 w c ≠ 0 := right_ne_zero_of_mul hj |> fun h => by
    intro h'; exact h (by rw [h']; simp)
  have h_step_41509 : w ((∏ k, c k) * aux_sym_8883 D δ c ^ 7) ≠ 0 := left_ne_zero_of_mul hj
  have h_step_35628 : aux_sym_8883 D δ c ≠ 0 := fun h => h_step_41509 (by simp [h])
  have h_step_23608 : aux_sym_8883 D δ c = (c 0 + c 1) * aux_sym_4775 D δ (c 1 / c 3) ((c 0 + c 1) / c 3) / (c 1 * c 3) := rfl
  have h_step_54353 : aux_sym_4775 D δ (c 1 / c 3) ((c 0 + c 1) / c 3) ≠ 0 := fun h => h_step_35628 (by rw [h_step_23608, h]; simp)
  have h_step_35416 : aux_sym_9748 (w (aux_sym_8883 D δ c)) = aux_sym_9748 (v (aux_sym_8883 D δ c)) :=
    (h_step_12338 _ (hmem _ (mem_of_derivation_lem_9 D δ u i))).1
  obtain ⟨aux_sym_3336, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => v (u k))
  have h_step_33297 : aux_sym_4 v u = v (u aux_sym_3336) := hj0
  have hM : ∀ k, aux_sym_9748 (v (u aux_sym_3336)) ≤ aux_sym_9748 (v (u k)) := fun k =>
    (iff_of_valuation_lem_45 aux_sym_10432 (hu k) (hu aux_sym_3336)).1 (by
      rw [← h_step_33297]; exact Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ k))
  have hA : ∀ k, aux_sym_9748 (v (c k)) - aux_sym_9748 (v (u aux_sym_3336)) = 0 ∨ 7 ≤ aux_sym_9748 (v (c k)) - aux_sym_9748 (v (u aux_sym_3336)) := by
    intro k
    have := aux_sym_7039 v aux_sym_10432 ⟨t, ht⟩ (π k)
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_61, h_step_33297] at this
    rw [h_step_54076]; exact this
  have aux_sym_2099 : ∃ k, aux_sym_9748 (v (c k)) = aux_sym_9748 (v (u aux_sym_3336)) :=
    ⟨π aux_sym_3336, by rw [h_step_54076, hπ, Equiv.swap_apply_self]⟩
  have aux_sym_1561 : ∀ k, aux_sym_9748 (v (u aux_sym_3336)) ≤ aux_sym_9748 (v (c k)) := fun k => by rw [h_step_54076]; exact hM _
  have h_step_44863 : aux_sym_9748 (v (c 0)) = aux_sym_9748 (v (c 1)) := by rw [← h_step_47825, ← h_step_47825, aux_sym_3145]
  have h_step_1155 : aux_sym_9748 (v (c 2)) = aux_sym_9748 (v (c 3)) := by rw [← h_step_47825, ← h_step_47825, h23]
  have h_step_3236 : ∀ a b : Fin 4, aux_sym_9748 (v (c a)) = aux_sym_9748 (v (c b)) → v (c a) = v (c b) := fun a b h =>
    aux_eq_lem_1849 ((Valuation.ne_zero_iff v).2 (hc0 a)) ((Valuation.ne_zero_iff v).2 (hc0 b))
      (by rw [aux_sym_10432.1, aux_sym_10432.1]) h
  have h_step_28057 : c 0 + c 1 = -(c 2 + c 3) := by
    have h := h_step_2799.eq
    rw [← Equiv.sum_comp π] at h
    simp only [Fin.sum_univ_four] at h
    rw [h_step_54076, h_step_54076, h_step_54076, h_step_54076]; linear_combination h
  have hs1 : aux_sym_9748 (v (c 0)) ≤ aux_sym_9748 (v (c 0 + c 1)) := by
    refine (iff_of_valuation_lem_45 aux_sym_10432 h_step_1239 (hc0 0)).1 ?_
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (h_step_3236 0 1 h_step_44863).ge)
  have aux_sym_4074 : aux_sym_9748 (v (c 2)) ≤ aux_sym_9748 (v (c 0 + c 1)) := by
    refine (iff_of_valuation_lem_45 aux_sym_10432 h_step_1239 (hc0 2)).1 ?_
    rw [h_step_28057, Valuation.map_neg]
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (h_step_3236 2 3 h_step_1155).ge)
  have h13 : c 1 / c 3 ≠ 0 := div_ne_zero (hc0 1) (hc0 3)
  have h_step_52102 : (c 0 + c 1) / c 3 ≠ 0 := div_ne_zero h_step_1239 (hc0 3)
  obtain ⟨hX1, h_step_42855⟩ := eq_zero_of_valuation_derivation_lem_3 D δ aux_sym_10432 ht hD (fun g => (h_step_28904 g).1) h13 h_step_52102 h_step_54353
  rw [eq_of_valuation_lem_62 v (hc0 1) (hc0 3), eq_of_valuation_lem_62 v h_step_1239 (hc0 3)]
    at h_step_42855
  have h_step_33217 : aux_sym_9748 (v (aux_sym_8883 D δ c)) = aux_sym_9748 (v (c 0 + c 1)) +
      aux_sym_9748 (v (aux_sym_4775 D δ (c 1 / c 3) ((c 0 + c 1) / c 3))) - aux_sym_9748 (v (c 1)) - aux_sym_9748 (v (c 3)) := by
    rw [h_step_23608, eq_of_valuation_lem_62 v (mul_ne_zero h_step_1239 h_step_54353) (mul_ne_zero (hc0 1) (hc0 3)),
      eq_of_valuation_lem_290 v h_step_1239 h_step_54353, eq_of_valuation_lem_290 v (hc0 1) (hc0 3)]
    ring
  obtain ⟨aux_sym_7167, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (u k))
  have h_step_38370 : aux_sym_4 w c = w (u aux_sym_7167) := by rw [hc, aux_sym_8616.eq_of_valuation_lem_182]; exact hj1
  have h_step_4595 : aux_sym_9748 (aux_sym_4 w c) = aux_sym_9748 (v (u aux_sym_7167)) := by
    rw [h_step_38370]; exact (h_step_12338 _ (hmem _ (mem_of_derivation_lem D δ u aux_sym_7167))).1
  have hP0 : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).2 (hc0 k)
  have aux_sym_8200 : ∏ k, c k = c 0 * c 1 * c 2 * c 3 := Fin.prod_univ_four _
  have aux_sym_4682 : aux_sym_9748 (w (∏ k, c k)) = aux_sym_9748 (v (c 0)) + aux_sym_9748 (v (c 1)) + aux_sym_9748 (v (c 2)) + aux_sym_9748 (v (c 3)) := by
    rw [aux_sym_8200,
      eq_of_valuation_lem_290 w (mul_ne_zero (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2)) (hc0 3),
      eq_of_valuation_lem_290 w (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2),
      eq_of_valuation_lem_290 w (hc0 0) (hc0 1), h_step_47825, h_step_47825, h_step_47825, h_step_47825]
  have h_step_1915 : (∏ k, c k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc0 k
  rw [aux_lem_10337 h_step_41509 (pow_ne_zero _ aux_sym_6804), aux_eq_lem_14383 aux_sym_6804,
    eq_of_valuation_lem_290 w h_step_1915 (pow_ne_zero _ h_step_35628), Valuation.map_pow,
    aux_eq_lem_14383 ((Valuation.ne_zero_iff w).2 h_step_35628), aux_sym_4682, h_step_35416, h_step_33217, h_step_4595]
  have h_step_50381 := hM aux_sym_7167
  obtain ⟨aux_sym_5270, aux_sym_6142⟩ := aux_sym_2099
  have e0 := aux_sym_1561 0; have e1 := aux_sym_1561 1; have e2 := aux_sym_1561 2; have aux_sym_7858 := aux_sym_1561 3
  have a0 := hA 0; have a2 := hA 2
  have hk : aux_sym_9748 (v (c 0)) = aux_sym_9748 (v (u aux_sym_3336)) ∨ aux_sym_9748 (v (c 2)) = aux_sym_9748 (v (u aux_sym_3336)) := by
    fin_cases aux_sym_5270
    · exact .inl aux_sym_6142
    · exact .inl (h_step_44863.trans aux_sym_6142)
    · exact .inr aux_sym_6142
    · exact .inr (h_step_1155.trans aux_sym_6142)
  push_cast
  rcases hk with hk | hk
  · rcases a2 with a2 | a2
    · by_cases hs : aux_sym_9748 (v (c 0 + c 1)) = aux_sym_9748 (v (u aux_sym_3336))
      · have := h_step_42855 (by omega) (by omega); omega
      · omega
    · omega
  · rcases a0 with a0 | a0
    · by_cases hs : aux_sym_9748 (v (c 0 + c 1)) = aux_sym_9748 (v (u aux_sym_3336))
      · have := h_step_42855 (by omega) (by omega); omega
      · omega
    · omega

theorem eq_zero_of_derivation_lem_111 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : valuationDef_23 (C.S y) (C.q y d) (finsetDef_285 D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1)))
    (hn : aux_sym_7087 D ((C.S y).w d) (u ∘ σ)) :
    aux_sym_9748 (aux_sym_43 ((C.S y).w d) (u ∘ σ)) = 0 := by
  obtain ⟨i, n, hπ⟩ := aux_eq_lem_9900 σ
  set π := Equiv.swap (1 : Fin 4) i.succ with h_step_19126
  have hc : aux_sym_7863 i u = u ∘ π := rfl
  have hu := h_step_2799.ne
  have h2 : (C.S y).w d 2 < 1 := by
    have h := aux_lt_lem_159 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have h_step_3419 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ π) :=
    { eq := (Equiv.sum_comp π u).trans h_step_2799.eq
      ne := fun _ => h_step_2799.ne _
      off := fun _ _ h => h_step_2799.off _ _ (π.injective.ne h)
      aux_sym_8187 := have ⟨i, j, h⟩ := h_step_2799.aux_sym_8187; ⟨π.symm i, π.symm j, by simpa using h⟩ }
  obtain ⟨h_step_52994, h_step_41090, -⟩ := hG.1.2.1 K F D u h_step_2799 _ _ _ h2 hap hfr
  have h_step_23410 := of_derivation_lem_157 hG K F D u h_step_2799 B C hT aux_sym_8976 y d
  have h_step_26649 : AuxNs1402 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ π) := by
    intro σ' E h_step_42058
    rw [h_step_41090]
    exact h_step_23410 (π * σ') E h_step_42058
  set w := (C.S y).w d with h_step_21501
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_step_2799.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨hnn, h_step_13577, h_step_18747⟩ := hn
  have h_step_44606 : w (u (σ 0) + u (σ 1)) < w (u (σ 1)) := h_step_13577
  have h_step_24467 : w (u (σ 0) + u (σ 1)) < w (u (σ 3)) := h_step_18747
  have h23 : w (u (σ 2)) = w (u (σ 3)) := by
    by_contra aux_sym_8036
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    have := Valuation.map_add_of_distinct_val w aux_sym_8036
    rw [e, Valuation.map_neg, this] at h_step_24467
    exact absurd h_step_24467 (not_lt.2 (le_max_right _ _))
  have hlt : ∀ k, w (u (σ 0) + u (σ 1)) < w (u (σ k)) := by
    intro k
    fin_cases k
    · simpa [hph] using h_step_44606
    · exact h_step_44606
    · simpa [h23] using h_step_24467
    · exact h_step_24467
  have h_step_4101 : w (u (π 0) + u (π 1)) = w (u (σ 0) + u (σ 1)) := by
    rcases aux_sym_620 u σ π n hπ with e | e
    · rw [e]
    · rw [e, show u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) by linear_combination hs,
        Valuation.map_neg]
  have h_step_50635 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ π) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ π) := by
    rw [eq_of_valuation_derivation_lem_216 D w u hu σ π n hπ, eq_of_valuation_derivation_lem_300,
      ← eq_of_valuation_derivation_lem_300 D w u σ]
    exact hnn
  have h_step_13736 : aux_sym_7087 D w (u ∘ π) := by
    refine ⟨h_step_50635, ?_, ?_⟩
    · show w (u (π 0) + u (π 1)) < w (u (π 1))
      rw [h_step_4101, hπ]; exact hlt _
    · show w (u (π 0) + u (π 1)) < w (u (π 3))
      rw [h_step_4101, hπ]; exact hlt _
  obtain ⟨h_step_16741, h_step_13305⟩ := eq_of_valuation_lem_435 w u σ π n hπ hph h23
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ π) h_step_3419 _ _ _ h2 hap hfr h_step_26649 h_step_50635
  obtain ⟨hR, -⟩ := hti.2.2 h_step_13736
  have aux_sym_10493 : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D w ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have aux_sym_9897 : 0 ≤ aux_sym_9748 (aux_sym_43 w (u ∘ σ)) := le_of_derivation_lem_97 D u h_step_2799 B C σ y d hE
  have hep : 0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) := le_of_derivation_lem_118 D u h_step_2799 aux_sym_7039 B C y d hE
  rw [← h_step_41090 π, hR, eq_of_valuation_lem_24 w u σ π n hπ, eq_of_valuation_derivation_lem_300]
    at aux_sym_10493 h_step_52994
  have h_step_45127 : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w ((C.S y).δ d) (u ∘ π) ≠ 0 := fun h => h_step_52994 (by rw [h]; simp)
  have hjs : 0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_6248 D w ((C.S y).δ d) (u ∘ π)) :=
    le_of_derivation_lem_136 D u h_step_2799 aux_sym_7039 (C.S y) (C.q y d) d hE i h_step_13736 h_step_16741 h_step_13305 h_step_45127
  have hsep : aux_sym_43 w (u ∘ σ) * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ≠ 0 := fun h => h_step_52994 (by rw [h]; simp)
  rw [aux_lem_10337 (pow_ne_zero _ hsep) (pow_ne_zero _ h_step_45127), aux_eq_lem_14383 hsep,
    aux_eq_lem_14383 h_step_45127, aux_lem_10337 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at aux_sym_10493
  push_cast at aux_sym_10493
  omega

end AuxNs4175

theorem eq_zero_of_derivation_lem_117 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : valuationDef_23 (C.S y) (C.q y d) (finsetDef_285 D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    aux_sym_9748 (aux_sym_43 ((C.S y).w d) (u ∘ σ)) = 0 := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := aux_lt_lem_159 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have h_step_1253 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) :=
    { eq := (Equiv.sum_comp σ u).trans h_step_2799.eq
      ne := fun _ => h_step_2799.ne _
      off := fun _ _ h => h_step_2799.off _ _ (σ.injective.ne h)
      aux_sym_8187 := have ⟨i, j, h⟩ := h_step_2799.aux_sym_8187; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
  obtain ⟨h_step_52994, h_step_41090, -⟩ := hG.1.2.1 K F D u h_step_2799 _ _ _ h2 hap hfr
  have h_step_23410 := AuxNs4175.of_derivation_lem_157 hG K F D u h_step_2799 B C hT aux_sym_8976 y d
  have h_step_29967 : AuxNs1402 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
    intro σ' E h_step_42058
    rw [h_step_41090]
    exact h_step_23410 (σ * σ') E h_step_42058
  have h_step_17063 : aux_sym_5167.aux_sym_6426.aux_sym_6 D ((C.S y).w d) (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) (u ∘ σ) := by
    rw [eq_of_valuation_derivation_lem_300]
    exact AuxNs4175.lt_of_derivation_lem_124 D u h_step_2799 (C.S y) σ (hz y) d
  by_cases hn : aux_sym_7087 D ((C.S y).w d) (u ∘ σ)
  · exact AuxNs4175.eq_zero_of_derivation_lem_111 hG K F D u h_step_2799 aux_sym_7039 B hB C hT σ hz aux_sym_8976 y d hE
      hph hn
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_step_1253 _ _ _ h2 hap hfr h_step_29967 h_step_17063
  obtain ⟨-, hR⟩ := hti.2.1 hn
  have aux_sym_10493 : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have aux_sym_9897 := AuxNs4175.le_of_derivation_lem_97 D u h_step_2799 B C σ y d hE
  have hep := AuxNs4175.le_of_derivation_lem_118 D u h_step_2799 aux_sym_7039 B C y d hE
  rw [← eq_of_valuation_derivation_lem_300 D _ u σ] at hep
  rw [← h_step_41090 σ, hR] at aux_sym_10493 h_step_52994
  have hsep : aux_sym_43 ((C.S y).w d) (u ∘ σ) * aux_sym_5167.aux_sym_6426.aux_sym_2 D ((C.S y).w d) (u ∘ σ) ≠ 0 :=
    fun h => h_step_52994 (by rw [h]; simp)
  rw [aux_eq_lem_14383 hsep, aux_lem_10337 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at aux_sym_10493
  push_cast at aux_sym_10493
  omega

theorem eq_zero_of_derivation_lem_101 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : valuationDef_23 (C.S y) (C.q y d) (finsetDef_285 D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    aux_sym_61 ((C.S y).w d) u (σ 0) = 0 := by
  have aux_sym_9897 := eq_zero_of_derivation_lem_117 hG K F D u h_step_2799 aux_sym_7039 B hB C hT σ hz aux_sym_8976 y d hE hph
  set w := (C.S y).w d with h_step_21501
  have hu := h_step_2799.ne
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have aux_sym_6804 : aux_sym_4 w u ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu (σ 0)))) (hle _))
  simp only [aux_sym_5167.aux_sym_6426.aux_sym_61]
  rcases (hle (σ 0)).lt_or_eq with hlt | heq
  · have hB' : max (w (u (σ 2))) (w (u (σ 3))) = aux_sym_4 w u := by
      refine le_antisymm (max_le (hle _) (hle _)) (not_lt.1 fun h => ?_)
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => w (u i))
      have aux_sym_3246 : ∀ i, w (u (σ i)) < aux_sym_4 w u := by
        intro i; fin_cases i
        · exact hlt
        · simpa [← hph] using hlt
        · exact lt_of_le_of_lt (le_max_left _ _) h
        · exact lt_of_le_of_lt (le_max_right _ _) h
      have := aux_sym_3246 (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      have hN : aux_sym_4 w u = w (u j) := hj
      rw [← hN] at this
      exact lt_irrefl _ this
    have hs : aux_sym_43 w (u ∘ σ) = w (u (σ 0)) / aux_sym_4 w u := by
      unfold aux_sym_43
      rw [aux_sym_8616.eq_of_valuation_lem_182]
      simp only [Function.comp_apply]
      rw [hB', ← hph, max_self, min_eq_left hlt.le]
    rw [hs] at aux_sym_9897
    have h0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu _)
    have hm := aux_lem_10337 (div_ne_zero h0 aux_sym_6804) aux_sym_6804
    rw [div_mul_cancel₀ _ aux_sym_6804] at hm
    omega
  · rw [heq]; simp

theorem AuxNs4175 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (aux_sym_2075 : AuxNs190 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ)
    (aux_sym_2099 : ∀ y, valuationAlgHomDef_4 K (C.S y).aux_sym_6643 u σ → C.height x ≤ C.height y) (aux_sym_5702 : K)
    (hka : (C.S x).aux_sym_6643 ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.aux_sym_3986 x)
    (hneg : aux_sym_9748 ((C.S x).w d (u (σ 0) / u (σ 3))) < 0) (e : Σ y, (C.S y).Dir) (he : AuxNs1162 C x d e)
    (aux_sym_9899 : ¬ ∃ e', C.Edge e e') :
    (k (σ 3) : ℤ) ∣ aux_sym_9748 ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) ∧
      (k (σ 2) : ℤ) ∣ aux_sym_9748 ((C.S e.1).w e.2 (u (σ 0) / u (σ 2))) := by
  have hu := h_step_2799.ne
  have hph : ∀ f, AuxNs1162 C x d f → C.height f.1 ≤ C.height x ∧
      (C.S f.1).w f.2 (u (σ 0)) = (C.S f.1).w f.2 (u (σ 1)) := by
    intro f hf
    induction hf with
    | refl =>
      exact ⟨le_rfl, eq_of_derivation_lem_492 D u h_step_2799 (C.S x) σ hx d
        (AuxNs3536 hG K F D u h_step_2799 aux_sym_7039 B hB C hT σ hz aux_sym_8976 x hx d) hneg⟩
    | @tail e f _ hst ih =>
      obtain ⟨hh, hw⟩ := ih
      obtain ⟨⟨y, d'⟩, aux_sym_7719, hlt, hf1⟩ := hst
      obtain ⟨f1, f2⟩ := f
      dsimp only at hf1 ⊢
      subst hf1
      have hg := mem_of_derivation_lem_5 D u hu (σ 1) (σ 0) ((C.S e.1).δ e.2) (C.q e.1 e.2)
      obtain ⟨-, -, len, -, ht⟩ := C.edge _ _ aux_sym_7719
      obtain ⟨ho, hl, -⟩ := ht _ hg
      have hg0 : u (σ 1) / u (σ 0) ≠ 0 := div_ne_zero (hu _) (hu _)
      have h1 : (C.S e.1).w e.2 (u (σ 1) / u (σ 0)) = 1 := by
        rw [map_div₀, hw, div_self ((Valuation.ne_zero_iff _).2 (hu _))]
      rw [h1, aux_lem_10182] at ho
      rw [h1, aux_lem_10182, aux_sym_1385] at hl
      have hy : (C.S f1).aux_sym_6643 (u (σ 1) / u (σ 0)) = 1 := by
        refine aux_eq_lem_1849 ((Valuation.ne_zero_iff _).2 hg0) one_ne_zero ?_ ?_
        · rw [← (C.S f1).size d', hl, aux_sym_1385]; simp
        · rw [(C.S f1).aux_sym_4058, aux_lem_10182]
      have heq : (C.S f1).aux_sym_6643 (u (σ 0)) = (C.S f1).aux_sym_6643 (u (σ 1)) := by
        rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (hu _))] at hy
        exact hy.symm
      have hnb : ¬ valuationAlgHomDef_4 K (C.S f1).aux_sym_6643 u σ := fun hb => by
        have := aux_sym_2099 f1 hb; simp only at hlt; omega
      obtain ⟨q0, hfr, hlo⟩ := aux_sym_8976 f1
      obtain ⟨c, hc⟩ :=
        alg_hom_lt_of_derivation_lem_3 hG K F D u h_step_2799 (C.S f1) σ (hz f1) q0 hfr hlo hnb heq
      refine ⟨by simp only at hlt ⊢; omega, ?_⟩
      exact eq_of_derivation_alg_hom_lem_23 (C.S f1) (hu _) (hu _) heq c hc f2
  obtain ⟨-, hw⟩ := hph e he
  have h_step_10090 : ∀ i, aux_sym_9748 ((C.S e.1).w e.2 (u (σ 0) / u i)) =
      aux_sym_61 ((C.S e.1).w e.2) u (σ 0) - aux_sym_61 ((C.S e.1).w e.2) u i := by
    intro i
    rw [eq_of_valuation_lem_62 _ (hu _) (hu _)]
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_61]
    omega
  rcases C.kinds e.1 e.2 with hed | hF | hE
  · exact absurd hed aux_sym_9899
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, aux_sym_9748 ((C.S e.1).w e.2 (u i)) = 0 := by
      intro i
      obtain ⟨hi, hi'⟩ := hR (u i) (hB (Or.inl ⟨i, rfl⟩))
      have a := (hR' _ hi).2.2.2
      have b := (hR' _ hi').2.2.2
      rw [← one_div, eq_of_valuation_lem_62 _ one_ne_zero (hu _), Valuation.map_one,
        aux_lem_10182] at b
      omega
    refine ⟨?_, ?_⟩
    · rw [eq_of_valuation_lem_62 _ (hu _) (hu _), h0, h0]; simp
    · rw [eq_of_valuation_lem_62 _ (hu _) (hu _), h0, h0]; simp
  · have h0 := eq_zero_of_derivation_lem_101 hG K F D u h_step_2799 aux_sym_7039 B hB C hT σ hz aux_sym_8976 e.1 e.2 hE hw
    refine ⟨?_, ?_⟩
    · rw [h_step_10090, h0, zero_sub, Int.dvd_neg]; exact aux_sym_2075 e.1 e.2 hE (σ 3)
    · rw [h_step_10090, h0, zero_sub, Int.dvd_neg]; exact aux_sym_2075 e.1 e.2 hE (σ 2)

theorem of_derivation_lem_73 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u)
    (x : C.V) (d : (C.S x).Dir) (hd : d ∉ C.aux_sym_3986 x) (i j : Fin 4) (m : ℤ)
    (aux_sym_9899 : ∀ e, AuxNs1162 C x d e → (¬ ∃ e', C.Edge e e') → m ∣ aux_sym_9748 ((C.S e.1).w e.2 (u i / u j))) :
    m ∣ aux_sym_9748 ((C.S x).w d (u i / u j)) :=
  aux_sym_9406 C _ (mem_of_derivation_lem_5 D u hu i j) m (AuxNs1162 C x d)
    (fun _ e' he hlt hP _ => Relation.ReflTransGen.tail hP ⟨e', he, hlt, rfl⟩)
    (fun e hP => (Classical.em (∃ e', C.Edge e e')).imp id (aux_sym_9899 e hP)) x d hd Relation.ReflTransGen.refl

end AuxNs2772

theorem alg_hom_lt_of_derivation_lem_7 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ) :
    ∃ aux_sym_5702 : K, (C.S x).aux_sym_6643 ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1) < 1 := by
  have aux_sym_8036 : (u (σ 0) + u (σ 1)) / u (σ 3) ≠ 0 :=
    div_ne_zero (h_step_2799.off (σ 0) (σ 1) (σ.injective.ne (by decide))) (h_step_2799.ne (σ 3))
  obtain ⟨aux_sym_5702, hk⟩ := AuxNs2772.alg_hom_lt_of_derivation_lem (C.S x) _ aux_sym_8036
    (AuxNs2772.AuxNs3536 hG K F D u h_step_2799 aux_sym_7039 B hB C hT σ hz aux_sym_8976 x hx)
  exact ⟨aux_sym_5702, by rw [div_mul_eq_div_div_swap]; exact hk⟩

theorem alg_hom_of_derivation_lem_4 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (aux_sym_2075 : AuxNs190 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ)
    (aux_sym_2099 : ∀ y, valuationAlgHomDef_4 K (C.S y).aux_sym_6643 u σ → C.height x ≤ C.height y) (aux_sym_5702 : K)
    (hka : (C.S x).aux_sym_6643 ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.aux_sym_3986 x)
    (hneg : aux_sym_9748 ((C.S x).w d (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)))) < 0) :
    (Nat.lcm (k (σ 2)) (k (σ 3)) : ℤ) ∣
      aux_sym_9748 ((C.S x).w d (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)))) := by
  rw [AuxNs2772.alg_hom_eq_of_derivation_lem_20 D u h_step_2799 (C.S x) σ aux_sym_5702 hka d] at hneg ⊢
  have h3 : (k (σ 3) : ℤ) ∣ aux_sym_9748 ((C.S x).w d (u (σ 0) / u (σ 3))) :=
    AuxNs2772.of_derivation_lem_73 h_step_2799.ne C x d hd _ _ _ fun e he aux_sym_9899 =>
      (AuxNs2772.AuxNs4175 hG K F D u h_step_2799 aux_sym_7039 B hB C hT k hodd aux_sym_2075 σ hz aux_sym_8976 x hx aux_sym_2099 aux_sym_5702
        hka d hd hneg e he aux_sym_9899).1
  have h2 : (k (σ 2) : ℤ) ∣ aux_sym_9748 ((C.S x).w d (u (σ 0) / u (σ 2))) :=
    AuxNs2772.of_derivation_lem_73 h_step_2799.ne C x d hd _ _ _ fun e he aux_sym_9899 =>
      (AuxNs2772.AuxNs4175 hG K F D u h_step_2799 aux_sym_7039 B hB C hT k hodd aux_sym_2075 σ hz aux_sym_8976 x hx aux_sym_2099 aux_sym_5702
        hka d hd hneg e he aux_sym_9899).2
  rw [AuxNs2772.eq_of_derivation_lem_301 D u h_step_2799 (C.S x) σ hx d] at h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 h2) (Int.natCast_dvd.1 h3))

theorem alg_hom_of_derivation_lem_23 (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (aux_sym_2075 : AuxNs190 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ)
    (aux_sym_2099 : ∀ y, valuationAlgHomDef_4 K (C.S y).aux_sym_6643 u σ → C.height x ≤ C.height y) (aux_sym_5702 : K)
    (hka : (C.S x).aux_sym_6643 ((u (σ 0) + u (σ 1)) / (algebraMap K F aux_sym_5702 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.aux_sym_3986 x) (i : Fin 2)
    (hpos : 0 < aux_sym_9748 ((C.S x).w d (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) -
      algebraMap K F (![0, 1] i)))) :
    (k (σ (Fin.castLE (by norm_num) i)) : ℤ) ∣
      aux_sym_9748 ((C.S x).w d (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) - algebraMap K F (![0, 1] i))) := by
  fin_cases i
  · change 0 < aux_sym_9748 ((C.S x).w d (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) - algebraMap K F 0)) at hpos
    change (k (σ 0) : ℤ) ∣ aux_sym_9748 ((C.S x).w d (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) - algebraMap K F 0))
    rw [(algebraMap K F).map_zero, sub_zero, AuxNs2772.alg_hom_eq_of_derivation_lem_20 D u h_step_2799 (C.S x) σ aux_sym_5702 hka d] at hpos ⊢
    exact AuxNs2772.of_derivation_lem_73 h_step_2799.ne C x d hd _ _ _ fun e he aux_sym_9899 =>
      AuxNs2772.of_derivation_alg_hom_lem hG K F D u h_step_2799 aux_sym_7039 B hB C hT k hodd aux_sym_2075 σ hz aux_sym_8976 x hx aux_sym_2099 aux_sym_5702
        hka d hd hpos e he aux_sym_9899
  · change 0 < aux_sym_9748 ((C.S x).w d (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) - algebraMap K F 1)) at hpos
    change (k (σ 1) : ℤ) ∣ aux_sym_9748 ((C.S x).w d (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3)) - algebraMap K F 1))
    rw [(algebraMap K F).map_one, AuxNs2772.alg_hom_eq_of_derivation_lem_2 D u h_step_2799 (C.S x) σ hx aux_sym_5702 hka d] at hpos ⊢
    exact AuxNs2772.of_derivation_lem_73 h_step_2799.ne C x d hd _ _ _ fun e he aux_sym_9899 =>
      AuxNs2772.of_derivation_alg_hom_lem_12 hG K F D u h_step_2799 aux_sym_7039 B hB C hT k hodd aux_sym_2075 σ hz aux_sym_8976 x hx aux_sym_2099 aux_sym_5702
        hka d hd hpos e he aux_sym_9899

theorem AuxNs2772 (hM : algHomSumDef_8) (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (aux_sym_2075 : AuxNs190 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u)
    (aux_sym_8976 : ∀ x, ∃ q0, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧ AuxNs1402 D (C.S x).aux_sym_6643 (C.S x).δ0 q0 u) (x : C.V) (hx : valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ)
    (aux_sym_2099 : ∀ y, valuationAlgHomDef_4 K (C.S y).aux_sym_6643 u σ → C.height x ≤ C.height y) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  obtain ⟨aux_sym_5702, hka⟩ := alg_hom_lt_of_derivation_lem_7 hG K F D u h_step_2799 aux_sym_7039 B hB C hT σ hz aux_sym_8976 x hx
  obtain ⟨hg1, aux_sym_8786⟩ := alg_hom_lt_of_valuation_derivation_lem_2 D u h_step_2799 (C.S x).aux_sym_6643 σ hx aux_sym_5702 hka
  have hl : Odd (Nat.lcm (k (σ 2)) (k (σ 3))) :=
    Odd.of_dvd_nat ((hodd _).mul (hodd _)) (Nat.lcm_dvd_mul _ _)
  have hc : ∀ i : Fin 2, (C.S x).aux_sym_6643 (algebraMap K F (![(0 : K), 1] i)) ≤ 1 ∧ ∀ j, i ≠ j →
      (C.S x).aux_sym_6643 (algebraMap K F (![(0 : K), 1] i - ![(0 : K), 1] j)) = 1 := by
    intro i
    fin_cases i
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · simp
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · simp
      · exact absurd rfl hj
  have hk : ∀ i, Odd (![k (σ 0), k (σ 1)] i) := by
    intro i; fin_cases i <;> simp [hodd]
  have key := hM K F D u h_step_2799 (C.S x) (C.aux_sym_3986 x) (u (σ 0) / (algebraMap K F aux_sym_5702 * u (σ 3))) 2
    ![0, 1] ![k (σ 0), k (σ 1)] (Nat.lcm (k (σ 2)) (k (σ 3))) (C.fld_2792 x) hg1 aux_sym_8786 hk hl hc
    (by norm_num) (fun d hd => ⟨fun hneg => alg_hom_of_derivation_lem_4 hG K F D u h_step_2799 aux_sym_7039 B hB C hT k
      hodd aux_sym_2075 σ hz aux_sym_8976 x hx aux_sym_2099 aux_sym_5702 hka d hd hneg, fun i hpos => by
        have := alg_hom_of_derivation_lem_23 hG K F D u h_step_2799 aux_sym_7039 B hB C hT k hodd aux_sym_2075 σ hz aux_sym_8976 x hx aux_sym_2099
          aux_sym_5702 hka d hd i hpos
        fin_cases i <;> simpa using this⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  push_cast at key ⊢
  linarith

theorem aux_sym_389 (hM : algHomSumDef_8) (hG : AuxNs1678) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_7039 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : aux_sym_5167.aux_sym_6426.aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (hT : AuxNs618 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (aux_sym_2075 : AuxNs190 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  have aux_sym_8976 := exists_of_derivation_lem_7 hG K F D u h_step_2799 aux_sym_7039 B hB C hT
  obtain ⟨x0, hx0⟩ := aux_sym_4860 hG K F D u h_step_2799 aux_sym_7039 B hB C hT σ hz aux_sym_8976
  have hex : ∃ n, ∃ x, valuationAlgHomDef_4 K (C.S x).aux_sym_6643 u σ ∧ C.height x = n := ⟨_, x0, hx0, rfl⟩
  obtain ⟨x, hx, hxn⟩ := Nat.find_spec hex
  exact AuxNs2772 hM hG K F D u h_step_2799 aux_sym_7039 B hB C hT k hodd aux_sym_2075 σ hz aux_sym_8976 x hx
    (fun y hy => hxn ▸ Nat.find_min' hex ⟨y, hy, rfl⟩)

end aux_sym_8616

open aux_sym_8616 in
theorem aux_sym_8616 : auxDef_10071 := by
  intro hG hM K F _ _ _ _ _ D u h_step_2799 aux_sym_7039 B hB C hT aux_sym_5944 k hk aux_sym_2075
  obtain ⟨i, hi⟩ := lt_of_valuation_derivation_lem_40 K F D u h_step_2799 B C
    (fun w i j => eq_of_valuation_derivation_lem_275 K F D u h_step_2799 w i j) aux_sym_5944
  have aux_sym_10234 : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ (swap 1 i.succ : Perm (Fin 4))) <
      aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u := hi
  have hz2 : ∀ x, aux_sym_5167.aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643
      (u ∘ (((swap 1 i.succ : Perm (Fin 4)) * auxDef_9531 : Perm (Fin 4)) : Fin 4 → Fin 4)) <
      aux_sym_5167.aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u :=
    fun x => by rw [eq_of_valuation_derivation_lem_167]; exact aux_sym_10234 x
  have h1 := aux_sym_389 hM hG K F D u h_step_2799 aux_sym_7039 B hB C hT k hk.1 aux_sym_2075 _ aux_sym_10234
  have h2 := aux_sym_389 hM hG K F D u h_step_2799 aux_sym_7039 B hB C hT k hk.1 aux_sym_2075 _ hz2
  simp only [Perm.coe_mul, Function.comp_apply, aux_eq_lem_1876, aux_eq_lem_14517, aux_eq_zero_lem_1915, aux_eq_lem_1451] at h2
  rcases hk.2.2 (swap 1 i.succ) with h | h <;> linarith

end aux_sym_5167.aux_sym_6426
