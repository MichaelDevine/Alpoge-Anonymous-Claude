import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs848

theorem combinatorics_graph_eq_lem_2446 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    norm_le_lem w (u ∘ π) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem combinatorics_graph_eq_lem_2434 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) (a b : Fin 4) :
    pp D w (u ∘ π) a b = pp D w u (π a) (π b) := by
  simp only [pp, combinatorics_graph_eq_lem_2446]; rfl

def combinatoricsGraphDef_478 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem combinatorics_graph_eq_lem_608 : combinatoricsGraphDef_478 0 = 2 := by decide
theorem combinatorics_graph_eq_zero_lem_548 : combinatoricsGraphDef_478 1 = 3 := by decide
theorem combinatorics_graph_eq_zero_lem_552 : combinatoricsGraphDef_478 2 = 0 := by decide
theorem combinatorics_graph_eq_lem_448 : combinatoricsGraphDef_478 3 = 1 := by decide

theorem combinatorics_graph_eq_lem_2864 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ ((σ * combinatoricsGraphDef_478 : Perm (Fin 4)) : Fin 4 → Fin 4)) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) := by
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
  rw [combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434]
  simp only [Perm.coe_mul, Function.comp_apply, combinatorics_graph_eq_lem_608, combinatorics_graph_eq_zero_lem_548, combinatorics_graph_eq_zero_lem_552, combinatorics_graph_eq_lem_448]
  exact max_comm _ _

theorem combinatorics_graph_eq_lem_556 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Arithmetic2.LevelSeven.artinGaloisDef_26 D (x / y) = D x / x - D y / y := by
  unfold Arithmetic2.LevelSeven.artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem sum_eq_zero_lem_274 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (b : Fin 4) :
    ∑ i, u i * (D (u i) / u i - D (u b) / u b) = 0 := by
  have h1 : ∀ i, u i * (D (u i) / u i - D (u b) / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [mul_sub]
    congr 1
    field_simp [h_exists_hyp_20.ne i]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, h_exists_hyp_20.eq, map_zero,
    zero_mul, sub_zero]

theorem combinatorics_graph_le_lem_1696 {A B C E e1 e2 matrix_linear_eq_lem_9940 : Γ} (hA : A ≠ 0) (hC : C ≤ A) (hE : E ≤ A)
    (h : A * e1 ≤ max (C * e2) (E * matrix_linear_eq_lem_9940)) :
    A * B * e1 ^ 7 ≤ max (C * B * e2 ^ 7) (E * B * matrix_linear_eq_lem_9940 ^ 7) := by
  have key : ∀ X e : Γ, X ≤ A → A * e1 ≤ X * e → A * B * e1 ^ 7 ≤ X * B * e ^ 7 := by
    intro X e hX h1
    have hpos : (0 : Γ) < A ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ hA)
    have h7 : ∀ Y : Γ, Y ^ 7 = Y ^ 6 * Y := fun Y => pow_succ Y 6
    have h_step_hyp_50370 : A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := by
      rw [mul_pow, h7 A]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    have h_finrank_eq_hyp_16 : B * (X * e) ^ 7 = X ^ 6 * (X * B * e ^ 7) := by
      rw [mul_pow, h7 X]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    apply le_of_mul_le_mul_left _ hpos
    calc A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := h_step_hyp_50370
      _ ≤ B * (X * e) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h1 7)
      _ = X ^ 6 * (X * B * e ^ 7) := h_finrank_eq_hyp_16
      _ ≤ A ^ 6 * (X * B * e ^ 7) := mul_le_mul' (pow_le_pow_left' hX 6) le_rfl
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (key C e2 hC h)
  · exact le_max_of_le_right (key E matrix_linear_eq_lem_9940 hE h)

theorem combinatorics_graph_le_lem_918 {A B C e1 e2 matrix_linear_eq_lem_9940 : Γ} (hA : A ≤ C) (hB : B ≤ C) (h : e1 ≤ max e2 matrix_linear_eq_lem_9940) :
    A * B * e1 ^ 7 ≤ max (A * C * e2 ^ 7) (C * B * matrix_linear_eq_lem_9940 ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' le_rfl hB) (pow_le_pow_left' h 7))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' hA le_rfl) (pow_le_pow_left' h 7))

theorem combinatorics_graph_prop_lem_1182 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (a b c d : Fin 4)
    (hcov : ∀ m : Fin 4, m = a ∨ m = b ∨ m = c ∨ m = d)
    (hPb : u a * (D (u a) / u a - D (u b) / u b) + u c * (D (u c) / u c - D (u b) / u b)
      + u d * (D (u d) / u d - D (u b) / u b) = 0)
    (hPa : u b * (D (u b) / u b - D (u a) / u a) + u c * (D (u c) / u c - D (u a) / u a)
      + u d * (D (u d) / u d - D (u a) / u a) = 0) :
    pp D w u a b ≤
      max (max (pp D w u a c) (pp D w u c b)) (max (pp D w u a d) (pp D w u d b)) := by
  have hpp : ∀ x y, pp D w u x y =
      w (u x) * w (u y) * w (D (u x) / u x - D (u y) / u y) ^ 7 / norm_le_lem w u ^ 2 := by
    intro x y
    unfold pp
    rw [combinatorics_graph_eq_lem_556 D (h_exists_hyp_20.ne x) (h_exists_hyp_20.ne y), map_mul, map_mul, map_pow]
  have hmono : Monotone (fun x : Γ => x / norm_le_lem w u ^ 2) := fun x y h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  have matrix_linear_eq_zero_lem_508 : ∀ x y : Γ, max (x / norm_le_lem w u ^ 2) (y / norm_le_lem w u ^ 2) = max x y / norm_le_lem w u ^ 2 :=
    fun x y => (hmono.map_max (a := x) (b := y)).symm
  rw [hpp a b, hpp a c, hpp c b, hpp a d, hpp d b, matrix_linear_eq_zero_lem_508, matrix_linear_eq_zero_lem_508, matrix_linear_eq_zero_lem_508]
  apply hmono
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hmax : ∀ i, w (u i) ≤ w (u m) := fun i => by
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    rw [hm] at this
    exact this
  have coeff_ne_zero_of_val_lem : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (h_exists_hyp_20.ne i)
  set va := D (u a) / u a
  set vb := D (u b) / u b
  set polynomialRingsDef_562 := D (u c) / u c
  set matrix_det_le_of_prod_lem_2 := D (u d) / u d
  rcases hcov m with h | h | h | h <;> rw [h] at hmax
  · have matrix_linear_eq_lem_8968 : w (u a) * w (va - vb) ≤ max (w (u c) * w (polynomialRingsDef_562 - vb)) (w (u d) * w (matrix_det_le_of_prod_lem_2 - vb)) := by
      have e : u a * (va - vb) = -(u c * (polynomialRingsDef_562 - vb) + u d * (matrix_det_le_of_prod_lem_2 - vb)) := by
        linear_combination hPb
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := combinatorics_graph_le_lem_1696 (B := w (u b)) (coeff_ne_zero_of_val_lem a) (hmax c) (hmax d) matrix_linear_eq_lem_8968
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)))
  · have matrix_linear_eq_lem_8968 : w (u b) * w (vb - va) ≤ max (w (u c) * w (polynomialRingsDef_562 - va)) (w (u d) * w (matrix_det_le_of_prod_lem_2 - va)) := by
      have e : u b * (vb - va) = -(u c * (polynomialRingsDef_562 - va) + u d * (matrix_det_le_of_prod_lem_2 - va)) := by
        linear_combination hPa
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := combinatorics_graph_le_lem_1696 (B := w (u a)) (coeff_ne_zero_of_val_lem b) (hmax c) (hmax d) matrix_linear_eq_lem_8968
    rw [Valuation.map_sub_swap w vb va, Valuation.map_sub_swap w polynomialRingsDef_562 va,
      Valuation.map_sub_swap w matrix_det_le_of_prod_lem_2 va, mul_comm (w (u b)) (w (u a)),
      mul_comm (w (u c)) (w (u a)), mul_comm (w (u d)) (w (u a))] at this
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
  · have h_eq_hyp_6180 : w (va - vb) ≤ max (w (va - polynomialRingsDef_562)) (w (polynomialRingsDef_562 - vb)) := by
      have e : va - vb = (va - polynomialRingsDef_562) + (polynomialRingsDef_562 - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_left (combinatorics_graph_le_lem_918 (hmax a) (hmax b) h_eq_hyp_6180)
  · have h_eq_hyp_6180 : w (va - vb) ≤ max (w (va - matrix_det_le_of_prod_lem_2)) (w (matrix_det_le_of_prod_lem_2 - vb)) := by
      have e : va - vb = (va - matrix_det_le_of_prod_lem_2) + (matrix_det_le_of_prod_lem_2 - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_right (combinatorics_graph_le_lem_918 (hmax a) (hmax b) h_eq_hyp_6180)

theorem combinatorics_graph_eq_lem_4906 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (i j : Fin 3)
    (hi : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u)
    (hj : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) : i = j := by
  have hsym : ∀ a b, pp D w u b a = pp D w u a b := by
    intro a b
    unfold pp
    rw [combinatorics_graph_eq_lem_556 D (h_exists_hyp_20.ne b) (h_exists_hyp_20.ne a),
      combinatorics_graph_eq_lem_556 D (h_exists_hyp_20.ne a) (h_exists_hyp_20.ne b), map_mul, map_mul, map_pow, map_mul,
      map_mul, map_pow, Valuation.map_sub_swap, mul_comm (w (u b))]
  have hdiag : ∀ a, pp D w u a a = 0 := by
    intro a
    unfold pp
    rw [div_self (h_exists_hyp_20.ne a)]
    unfold Arithmetic2.LevelSeven.artinGaloisDef_26
    simp
  have complex_analytic_eq_lem_314 := hsym 0 1
  have h_eq_hyp_8344 := hsym 0 2
  have h_eq_hyp_2064 := hsym 0 3
  have h_eq_hyp_3912 := hsym 1 3
  have h_eq_hyp_8740 := hsym 2 1
  have f32 := hsym 2 3
  have h_eq_hyp_1190 := combinatorics_graph_prop_lem_1182 D u h_exists_hyp_20 w 0 1 2 3 (by decide)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_step_hyp_35262 := combinatorics_graph_prop_lem_1182 D u h_exists_hyp_20 w 2 3 0 1 (by decide)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_step_hyp_49068 := combinatorics_graph_prop_lem_1182 D u h_exists_hyp_20 w 0 2 1 3 (by decide)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 2; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_step_hyp_43398 := combinatorics_graph_prop_lem_1182 D u h_exists_hyp_20 w 1 3 0 2 (by decide)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 1; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_eq_hyp_420 := combinatorics_graph_prop_lem_1182 D u h_exists_hyp_20 w 0 3 1 2 (by decide)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_ideal_eq_zero_hyp_4 := combinatorics_graph_prop_lem_1182 D u h_exists_hyp_20 w 2 1 0 3 (by decide)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_eq_zero_lem_274 D u h_exists_hyp_20 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have core_arithmetic_exists_lem_758 : max (pp D w u 0 1) (pp D w u 2 3) ≤
      max (max (pp D w u 0 2) (pp D w u 1 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans h_eq_hyp_1190 ?_) (le_trans h_step_hyp_35262 ?_) <;>
      simp only [complex_analytic_eq_lem_314, h_eq_hyp_8344, h_eq_hyp_2064, h_eq_hyp_3912, h_eq_hyp_8740, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have schemes_curves_mem_lem_272 : max (pp D w u 0 2) (pp D w u 1 3) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans h_step_hyp_49068 ?_) (le_trans h_step_hyp_43398 ?_) <;>
      simp only [complex_analytic_eq_lem_314, h_eq_hyp_8344, h_eq_hyp_2064, h_eq_hyp_3912, h_eq_hyp_8740, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have core_arithmetic_eq_lem_1694 : max (pp D w u 0 3) (pp D w u 2 1) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 2) (pp D w u 1 3)) := by
    refine max_le (le_trans h_eq_hyp_420 ?_) (le_trans h_ideal_eq_zero_hyp_4 ?_) <;>
      simp only [complex_analytic_eq_lem_314, h_eq_hyp_8344, h_eq_hyp_2064, h_eq_hyp_3912, h_eq_hyp_8740, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have h_eq_hyp_1426 : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ≤ max (max (max (pp D w u 0 1) (pp D w u 2 3))
      (max (pp D w u 0 2) (pp D w u 1 3))) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, b⟩ := c
    rcases h_eq_hyp_1426 a with rfl | rfl | rfl | rfl <;> rcases h_eq_hyp_1426 b with rfl | rfl | rfl | rfl <;>
      simp only [hdiag, complex_analytic_eq_lem_314, h_eq_hyp_8344, h_eq_hyp_2064, h_eq_hyp_3912, h_eq_hyp_8740, f32, zero_le, le_max_iff, le_refl, true_or,
        or_true]
  have core_arithmetic_le_lem_1142 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 coreArithmeticDef_2112
    rw [combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434]
    rfl
  have hn1 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 coreArithmeticDef_2112
    rw [combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434]
    rfl
  have hn2 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 coreArithmeticDef_2112
    rw [combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434]
    rfl
  have hc3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hc3 i with rfl | rfl | rfl <;> rcases hc3 j with rfl | rfl | rfl <;>
  first
  | rfl
  | (rw [core_arithmetic_le_lem_1142, hn1, hn2] at * <;> skip
     first
     | exact absurd hep (not_le.mpr (max_lt (max_lt hi hj) (lt_of_le_of_lt core_arithmetic_eq_lem_1694 (max_lt hi hj))))
     | exact absurd hep (not_le.mpr (max_lt (max_lt hj hi) (lt_of_le_of_lt core_arithmetic_eq_lem_1694 (max_lt hj hi))))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hi (lt_of_le_of_lt schemes_curves_mem_lem_272 (max_lt hi hj))) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hj (lt_of_le_of_lt schemes_curves_mem_lem_272 (max_lt hj hi))) hi))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt core_arithmetic_exists_lem_758 (max_lt hi hj)) hi) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt core_arithmetic_exists_lem_758 (max_lt hj hi)) hj) hi)))

theorem combinatorics_graph_iff_lem_386 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem combinatorics_graph_iff_lem_328 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b < IsPolynomialRingsIffPred48 a) := by
  rw [← not_le, combinatorics_graph_iff_lem_386 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (matrixLinearDef_900 a) (matrixLinearDef_900 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> linarith

theorem combinatorics_graph_lt_lem_286 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {g h : F} (H : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [combinatorics_graph_iff_lem_328 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.prop_fld_810, S.prop_fld_810]; exact lt_irrefl _)

theorem combinatorics_graph_mem_lem_202 {F : Type} [Field F] {L : List F} {N : ℕ} {g x : F}
    (hg : g ∈ IsPolynomialRingsLePred30 N L) (hx : x ∈ L) (hx0 : x ≠ 0) (k : ℤ) :
    g * x ^ k ∈ IsPolynomialRingsLePred30 (N + k.natAbs) L := by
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

theorem combinatorics_graph_mem_lem_136 {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ IsPolynomialRingsLePred30 N L) : g⁻¹ ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun j => by simpa using he j, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem combinatorics_graph_mem_lem_378 {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {g : F}
    (hg : g ∈ IsPolynomialRingsLePred30 N L) : g ∈ IsPolynomialRingsLePred30 M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by exact_mod_cast h), rfl⟩

theorem combinatorics_graph_prop_lem_1648 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨d, d', e⟩ := e
      exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem combinatorics_graph_iff_lem_344 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4) :
    pp D w u c d < pp D w u a b ↔
      w (u c * u d * artinGaloisDef_26 D (u c / u d) ^ 7) < w (u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7) := by
  have hn : norm_le_lem w u ≠ 0 := by
    have h0 : w (u 0) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu 0))) h0)
  unfold pp
  exact div_lt_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hn))

theorem combinatorics_graph_prop_lem_816 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (v v' : Valuation F Γ)
    (hT : ∀ a b c d : Fin 4, u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7 ≠ 0 →
      v (u c * u d * artinGaloisDef_26 D (u c / u d) ^ 7) < v (u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7) →
      v' (u c * u d * artinGaloisDef_26 D (u c / u d) ^ 7) < v' (u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7))
    (i : Fin 3) (h : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D v (coreArithmeticDef_2112 i u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D v u) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D v' (coreArithmeticDef_2112 i u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D v' u := by
  obtain ⟨matrixLinearDef_184, -, hab⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D v u c.1 c.2)
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D v u = pp D v u matrixLinearDef_184.1 matrixLinearDef_184.2 := hab
  have key : ∀ c d, pp D v u c d < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D v u →
      pp D v' u c d < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D v' u := by
    intro c d hcd
    rw [hep] at hcd
    have hX : u matrixLinearDef_184.1 * u matrixLinearDef_184.2 * artinGaloisDef_26 D (u matrixLinearDef_184.1 / u matrixLinearDef_184.2) ^ 7 ≠ 0 := by
      intro h0
      have : pp D v u matrixLinearDef_184.1 matrixLinearDef_184.2 = 0 := by simp [pp, h0]
      rw [this] at hcd
      exact not_lt_zero hcd
    refine lt_of_lt_of_le ((combinatorics_graph_iff_lem_344 D v' u hu _ _ c d).2
      (hT _ _ c d hX ((combinatorics_graph_iff_lem_344 D v u hu _ _ c d).1 hcd))) ?_
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D v' u c.1 c.2) (Finset.mem_univ matrixLinearDef_184)
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 at h ⊢
  unfold coreArithmeticDef_2112 at h ⊢
  rw [combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434] at h ⊢
  exact max_lt (key _ _ (lt_of_le_of_lt (le_max_left _ _) h))
    (key _ _ (lt_of_le_of_lt (le_max_right _ _) h))

theorem combinatorics_graph_mem_lem_196 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4)
    (hab : artinGaloisDef_26 D (u a / u b) ≠ 0) (hcd : artinGaloisDef_26 D (u c / u d) ≠ 0) :
    u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7 / (u c * u d * artinGaloisDef_26 D (u c / u d) ^ 7) ∈ combinatoricsGraphDef_446 D δ q u := by
  have hu' : ∀ a, u a ∈ complex_analytic_eq_lem_98 D δ u := fun a => by
    simp only [complex_analytic_eq_lem_98, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
  have hom : ∀ a b, artinGaloisDef_26 D (u a / u b) ∈ complex_analytic_eq_lem_98 D δ u := fun a b => by
    simp only [complex_analytic_eq_lem_98, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inr ⟨a, Or.inl (Or.inr ⟨b, rfl⟩)⟩)
  have hL : ∀ {x : F}, x ∈ complex_analytic_eq_lem_98 D δ u → x ∈ complex_analytic_eq_lem_98 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ) :=
    fun h => List.mem_append_left _ h
  have h1 : (1 : F) ∈ IsPolynomialRingsLePred30 0 (complex_analytic_eq_lem_98 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ)) :=
    ⟨0, fun _ => by simp, by simp⟩
  have hm := combinatorics_graph_mem_lem_202 (combinatorics_graph_mem_lem_202 (combinatorics_graph_mem_lem_202
    (combinatorics_graph_mem_lem_202 (combinatorics_graph_mem_lem_202 (combinatorics_graph_mem_lem_202 h1
      (hL (hu' a)) (hu a) 1) (hL (hu' b)) (hu b) 1) (hL (hom a b)) hab 7)
      (hL (hu' c)) (hu c) (-1)) (hL (hu' d)) (hu d) (-1)) (hL (hom c d)) hcd (-7)
  have he : u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7 / (u c * u d * artinGaloisDef_26 D (u c / u d) ^ 7) =
      1 * u a ^ (1 : ℤ) * u b ^ (1 : ℤ) * artinGaloisDef_26 D (u a / u b) ^ (7 : ℤ) * u c ^ (-1 : ℤ) *
        u d ^ (-1 : ℤ) * artinGaloisDef_26 D (u c / u d) ^ (-7 : ℤ) := by
    simp only [zpow_neg, zpow_ofNat]
    ring
  rw [he]
  exact combinatorics_graph_mem_lem_378 (by norm_num) hm

theorem combinatorics_graph_lt_lem_648 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (B : Set F) (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') (a b c d : Fin 4)
    (hX : u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7 ≠ 0)
    (hlt : (C.S e.1).w e.2 (u c * u d * artinGaloisDef_26 D (u c / u d) ^ 7) <
      (C.S e.1).w e.2 (u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7)) :
    (C.S e'.1).w e'.2 (u c * u d * artinGaloisDef_26 D (u c / u d) ^ 7) <
      (C.S e'.1).w e'.2 (u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7) := by
  set v := (C.S e.1).w e.2
  set v' := (C.S e'.1).w e'.2
  have hX' : v' (u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7) ≠ 0 := (Valuation.ne_zero_iff _).2 hX
  by_cases hY : u c * u d * artinGaloisDef_26 D (u c / u d) ^ 7 = 0
  · rw [hY, map_zero]
    exact zero_lt_iff.2 hX'
  have hab : artinGaloisDef_26 D (u a / u b) ≠ 0 := fun h => hX (by simp [h])
  have hcd : artinGaloisDef_26 D (u c / u d) ≠ 0 := fun h => hY (by simp [h])
  have hmem := combinatorics_graph_mem_lem_196 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u hu a b c d hab hcd
  obtain ⟨-, -, len, -, hE⟩ := C.edge e e' he
  have hiff := (hE _ hmem).2.2
  have h_mem_hyp_2608 : 0 < v (u c * u d * artinGaloisDef_26 D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  have h_step_hyp_37702 : 0 < v' (u c * u d * artinGaloisDef_26 D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  rw [map_div₀, map_div₀, div_le_one₀ h_mem_hyp_2608, div_le_one₀ h_step_hyp_37702] at hiff
  exact not_le.1 fun h => (not_le.2 hlt) (hiff.2 h)

theorem combinatorics_graph_prop_lem_690 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (B : Set F) (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u)
    (hdisj : ∀ (w : Valuation F Γ) (i j : Fin 3), Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u →
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u → i = j)
    (IsConvexMeasureExistsPred82 : ∀ x, IsCombinatoricsGraphExistsPred20 D (C.S x).polynomial_rings_lt_lem_158 u) :
    ∃ i : Fin 3, ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u := by
  have hu := h_exists_hyp_20.ne
  obtain ⟨i, hi⟩ := IsConvexMeasureExistsPred82 C.root
  have dir : ∀ (x : C.V) (d : (C.S x).Dir) (k : Fin 3),
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 k u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u →
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S x).w d) (coreArithmeticDef_2112 k u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S x).w d) u :=
    fun x d k => combinatorics_graph_prop_lem_816 D u hu _ _
      (fun _ _ _ _ _ h => combinatorics_graph_lt_lem_286 (C.S x) d h) k
  refine ⟨i, fun y => combinatorics_graph_prop_lem_1648 C
    (fun x => Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u) ?_ hi y⟩
  intro e e' he hP
  obtain ⟨j, hj⟩ := IsConvexMeasureExistsPred82 e'.1
  have h2 := combinatorics_graph_prop_lem_816 D u hu _ _
    (fun a b c d hX h => combinatorics_graph_lt_lem_648 D u hu B C e e' he a b c d hX h) i (dir e.1 e.2 i hP)
  obtain rfl := hdisj _ i j h2 (dir e'.1 e'.2 j hj)
  exact hj

theorem combinatorics_graph_iff_lem_268 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem combinatorics_graph_iff_lem_270 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b < IsPolynomialRingsIffPred48 a) := by
  rw [← not_le, combinatorics_graph_iff_lem_268 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (matrixLinearDef_900 a) (matrixLinearDef_900 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem combinatorics_graph_lt_lem_740 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {g h : F}
    (H : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [combinatorics_graph_iff_lem_270 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.prop_fld_810, S.prop_fld_810]; exact lt_irrefl _)

theorem combinatorics_graph_prop_lem_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  core_arithmetic_exists_lem_1016 := have ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_prop_lem_1552 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T)
    (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem combinatorics_graph_nonempty_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T)
    {u : Fin 4 → F} (s : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B) (x : C.V) :
    Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  combinatorics_graph_prop_lem_1552 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem prod_eq_lem_264 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    nu_2 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold nu_2
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem combinatorics_graph_le_lem_2508 {X N Y : Γ} (hX : IsPolynomialRingsIffPred48 X = 0) (hY : IsPolynomialRingsIffPred48 Y = 0) (hl : matrixLinearDef_900 X = matrixLinearDef_900 N)
    (hN : N ≤ Y) (h_step_hyp_39138 : X ≠ 0 → N ≠ 0) : X ≤ Y := by
  rcases eq_or_ne X 0 with rfl | h_step_hyp_61424
  · exact zero_le
  have val_fld_4070 := h_step_hyp_39138 h_step_hyp_61424
  have h_mem_hyp_2608 : Y ≠ 0 := fun h => val_fld_4070 (le_antisymm (h ▸ hN) zero_le)
  have h1 : matrixLinearDef_900 N ≤ matrixLinearDef_900 Y := by
    rcases (combinatorics_graph_iff_lem_268 val_fld_4070 h_mem_hyp_2608).1 hN with c | ⟨c, -⟩
    exacts [c.le, c.le]
  rcases (hl ▸ h1).lt_or_eq with c | c
  · exact (combinatorics_graph_iff_lem_268 h_step_hyp_61424 h_mem_hyp_2608).2 (.inl c)
  · exact (combinatorics_graph_iff_lem_268 h_step_hyp_61424 h_mem_hyp_2608).2 (.inr ⟨c, by rw [hX, hY]⟩)

theorem combinatorics_graph_exists_lem_344 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) :
    ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u := by
  intro x
  obtain ⟨t, ht, -, -⟩ := C.prop_fld_2232 x
  have h2 : (C.S x).polynomial_rings_lt_lem_158 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := hG.1.1.1 K F D u h_exists_hyp_20 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 t h2 (C.S x).matrix_linear_eq_lem_1908 ht.1
  refine ⟨q0, polynomial_rings_eq_lem_1442, fun σ E hE => ?_⟩
  obtain ⟨h_step_hyp_14068, h_lt_hyp_638, -⟩ := hG.1.2.1 K F D u h_exists_hyp_20 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 h2 (C.S x).matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
  obtain ⟨d⟩ := combinatorics_graph_nonempty_lem_10 C h_exists_hyp_20 hB x
  have has_deriv_eq_lem_62 : (C.S x).w d 2 < 1 := by
    have := combinatorics_graph_lt_lem_740 (C.S x) d (g := 2) (h := 1) (by simpa using h2)
    simpa using this
  have hex := (hG.1.2.2.2.1 K F D u h_exists_hyp_20 ((C.S x).w d) ((C.S x).δ d) (C.q x d) has_deriv_eq_lem_62
    ((C.S x).ap d) (C.frob x d)).1 (σ 0)
  have hex' : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      IsCombinatoricsGraphLtPred2 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h1, h2⟩ := hex
    exact ⟨⟨τ, E'⟩, h1, h2⟩
  obtain ⟨Y, h_mem_hyp_2608, h_step_hyp_41688, h_step_hyp_18884⟩ := ((hT.2 x).2 (σ 0) d).2 (Set.notMem_empty _)
  have h_eq_hyp_8556 : matrixDef_726 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0) =
      nu_2 ((C.S x).w d) (u ∘ hex'.choose.1) hex'.choose.2 := by
    unfold matrixDef_726; rw [dif_pos hex']
  set c := hex'.choose with h_step_hyp_53444
  have hc : c.1 0 = σ 0 ∧ IsCombinatoricsGraphLtPred2 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 :=
    hex'.choose_spec
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
    funext i; simp
  have h_le_hyp_8424 := hG.1.2.2.2.2.1 K F D (u ∘ σ) (combinatorics_graph_prop_lem_68 h_exists_hyp_20 σ) (C.S x) q0 (C.q x)
    ⟨t, ht⟩ polynomial_rings_eq_lem_1442 (C.frob x) d (σ⁻¹ * c.1) E c.2 (by simp [Perm.mul_apply, hc.1]) hE
    (hcomp ▸ hc.2)
  rw [h_lt_hyp_638 σ] at h_le_hyp_8424
  have hX : nu_2 (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) c.2 ≤ Y := by
    have e1 : nu_2 (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) c.2 = nu_2 (C.S x).polynomial_rings_lt_lem_158 (u ∘ c.1) c.2 := by
      rw [prod_eq_lem_264, prod_eq_lem_264, hc.1]
    rw [e1]
    refine combinatorics_graph_le_lem_2508 (N := matrixDef_726 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0))
      ?_ h_mem_hyp_2608 ?_ h_step_hyp_41688 ?_
    · unfold nu_2; rw [← map_pow]; exact (C.S x).prop_fld_810 _
    · rw [h_eq_hyp_8556]; unfold nu_2; rw [← map_pow, ← map_pow, (C.S x).size]
    · rw [h_eq_hyp_8556]; unfold nu_2; rw [← map_pow, ← map_pow]
      intro h h'
      exact h ((map_eq_zero _).2 ((map_eq_zero _).1 h'))
  have hlt : (C.S x).polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u <
      PolynomialRingsNs1248 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.2 h_step_hyp_14068) (pow_lt_one₀ zero_le h2 (by norm_num))
  have h_exp_le_hyp_114 : (C.S x).polynomial_rings_lt_lem_158 E ≤ (C.S x).polynomial_rings_lt_lem_158 (E - c.2) ∨ (C.S x).polynomial_rings_lt_lem_158 E ≤ (C.S x).polynomial_rings_lt_lem_158 c.2 := by
    have := (C.S x).polynomial_rings_lt_lem_158.map_add (E - c.2) c.2
    rw [sub_add_cancel] at this
    exact le_max_iff.1 this
  rw [prod_eq_lem_264] at h_le_hyp_8424 hX ⊢
  rcases h_exp_le_hyp_114 with h | h
  · exact lt_of_le_of_lt (le_trans (by gcongr) h_le_hyp_8424) hlt
  · exact lt_of_le_of_lt (le_trans (by gcongr) hX) h_step_hyp_18884

theorem combinatorics_graph_dvd_of_abs_sum_lem {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (hsum : ∑ᶠ d, f d = 0) (n : ℤ) (a : ι) (h : ∀ d, d ≠ a → n ∣ f d) : n ∣ f a := by
  have hsub : Function.support f ⊆ ↑(insert a hfin.toFinset) := by
    intro d hd
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Or.inr hd
  rw [finsum_eq_sum_of_support_subset f hsub,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self a _)] at hsum
  have h_prod_mem_hyp_4 : n ∣ ∑ d ∈ (insert a hfin.toFinset).erase a, f d :=
    Finset.dvd_sum fun d hd => h d (Finset.ne_of_mem_erase hd)
  have h0 : n ∣ f a + ∑ d ∈ (insert a hfin.toFinset).erase a, f d := by rw [hsum]; exact dvd_zero n
  exact (dvd_add_left h_prod_mem_hyp_4).mp h0

theorem combinatorics_graph_dvd_lem_44 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (B : Set F) (T : (F → F) → (F → F) → Set F) (C : CombinatoricsGraphNs340 D B T) (g : F)
    (hg : ∀ x d, g ∈ T ((C.S x).δ d) (C.q x d)) (n : ℤ) (ConvexMeasureNs736 : (Σ x, (C.S x).Dir) → Prop)
    (h_witt_le_hyp : ∀ e e', C.Edge e e' → e.2 ∉ C.IsSumPrimeExistsPred2 e.1 → ConvexMeasureNs736 e → ∀ d, d ≠ e'.2 → ConvexMeasureNs736 ⟨e'.1, d⟩)
    (h_not_hyp_146 : ∀ e, (¬ ∃ e', C.Edge e e') → ConvexMeasureNs736 e → n ∣ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 g)) :
    ∀ e, e.2 ∉ C.IsSumPrimeExistsPred2 e.1 → ConvexMeasureNs736 e → n ∣ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 g) := by
  suffices H : ∀ m, ∀ e : (Σ x, (C.S x).Dir), C.height e.1 = m → e.2 ∉ C.IsSumPrimeExistsPred2 e.1 → ConvexMeasureNs736 e →
      n ∣ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 g) from fun e => H _ e rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e hm he hP
  by_cases hE : ∃ e', C.Edge e e'
  · obtain ⟨e', hee'⟩ := hE
    rcases C.side e e' hee' with hx | ⟨h_step_hyp_41356, hlt⟩
    · exact absurd hx he
    obtain ⟨-, -, len, -, matrix_linear_eq_lem_1488⟩ := C.edge e e' hee'
    have h1 := (matrix_linear_eq_lem_1488 g (hg e.1 e.2)).1
    have hd : n ∣ IsPolynomialRingsIffPred48 ((C.S e'.1).w e'.2 g) := by
      refine combinatorics_graph_dvd_of_abs_sum_lem (fun d => IsPolynomialRingsIffPred48 ((C.S e'.1).w d g)) ((C.S e'.1).fin g)
        ((C.S e'.1).sum g) n e'.2 fun d hd => ?_
      refine ih (C.height e'.1) (hm ▸ hlt) ⟨e'.1, d⟩ rfl ?_ (h_witt_le_hyp e e' hee' he hP d hd)
      show d ∉ C.IsSumPrimeExistsPred2 e'.1
      rw [h_step_hyp_41356, Set.mem_singleton_iff]
      exact hd
    have h2 : IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 g) = -IsPolynomialRingsIffPred48 ((C.S e'.1).w e'.2 g) := by rw [h1]; ring
    rw [h2]
    exact (dvd_neg).mpr hd
  · exact h_not_hyp_146 e hE hP

def IsCombinatoricsGraphPropPred26 (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : Prop :=
  w (u (σ 0)) = w (u (σ 1)) ∧ w (u (σ 0)) < norm_le_lem w u ∧
    ∀ c : K, ¬ w (u (σ 0) / u (σ 1) - algebraMap K F c) < 1

namespace CombinatoricsGraphNs482

theorem combinatorics_graph_iff_lem_138 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem combinatorics_graph_iff_lem_452 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b < IsPolynomialRingsIffPred48 a) := by
  rw [← not_le, combinatorics_graph_iff_lem_138 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (matrixLinearDef_900 a) (matrixLinearDef_900 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem combinatorics_graph_mem_lem_128 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F}
    (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem combinatorics_graph_mem_lem_250 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u := by
  unfold Arithmetic2.LevelSeven.complex_analytic_eq_lem_98
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem combinatorics_graph_mem_lem_232 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) : u a / u b ∈ combinatoricsGraphDef_446 D δ q u :=
  combinatorics_graph_mem_lem_128 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_250 D δ u a))
    (List.mem_append_left _ (combinatorics_graph_mem_lem_250 D δ u b)) (hu b)

theorem combinatorics_graph_lt_lem_468 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {g h : F} (H : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [combinatorics_graph_iff_lem_452 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.prop_fld_810, S.prop_fld_810]; exact lt_irrefl _)

theorem combinatorics_graph_le_lem_1890 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.polynomial_rings_lt_lem_158 g ≤ S.polynomial_rings_lt_lem_158 h :=
  not_lt.1 fun c => absurd H (not_le.2 (combinatorics_graph_lt_lem_468 S d c))

theorem combinatorics_graph_prop_lem_430 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem combinatorics_graph_prop_lem_852 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (s : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  core_arithmetic_exists_lem_1016 := have ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_zero_lem_312 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (h : D (b / a) = 0) : D (a / b) = 0 := by
  rw [← inv_div, Derivation.leibniz_inv, h]; simp

theorem combinatorics_graph_lt_lem_676 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (hl : AbelianHeightsNs112 D w δ q u) (σ : Perm (Fin 4))
    (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) < matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ σ) ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) ∧
      (¬ MatrixLinearExpansionNs D w (u ∘ σ) → matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ σ) < 1) := by
  have artin_galois_eq_lem_4258 := combinatorics_graph_prop_lem_852 h_exists_hyp_20 σ
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [combinatorics_graph_eq_lem_2434]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w (u ∘ σ) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [combinatorics_graph_eq_lem_2434] using h
  have hS := hG.1.2.1 K F D u h_exists_hyp_20 w δ q hw hap hq
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : Arithmetic2.LevelSeven.AbelianHeightsNs112 D w δ q (u ∘ σ) := fun σ' E h => by
    rw [hS.2.1 σ]
    exact hl (σ * σ') E h
  obtain ⟨h1, h2, -⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) artin_galois_eq_lem_4258 w δ q hw hap hq polynomial_rings_le_of_mvpoly_poly_lem_152 (by rw [hep]; exact hz)
  exact ⟨h1, fun hn => (h2 hn).1⟩

theorem combinatorics_graph_lt_lem_52 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (w : Valuation F Γ)
    (hN : ¬ MatrixLinearExpansionNs D w v → matrix_linear_eq_of_mvpoly_poly_lem_4 w v < 1) (h0 : w (v 0) = norm_le_lem w v) (h1 : w (v 1) = norm_le_lem w v) :
    ∃ c : K, w (v 0 / v 1 - algebraMap K F c) < 1 := by
  have hv1 : v 1 ≠ 0 := h_exists_hyp_20.ne 1
  have hA : norm_le_lem w v ≠ 0 := by rw [← h1]; exact (Valuation.ne_zero_iff w).2 hv1
  have key : w (v 0 + v 1) < w (v 1) := by
    by_cases hn : MatrixLinearExpansionNs D w v
    · exact hn.2.1
    have hs := hN hn
    have hM : max (w (v 2)) (w (v 3)) < norm_le_lem w v := by
      by_contra hc
      rw [not_lt] at hc
      apply (lt_irrefl (1 : Γ))
      have : matrix_linear_eq_of_mvpoly_poly_lem_4 w v = 1 := by
        unfold matrix_linear_eq_of_mvpoly_poly_lem_4
        rw [h0, h1, max_self, min_eq_left hc, div_self hA]
      rwa [this] at hs
    have hsum : v 0 + v 1 = -(v 2 + v 3) := by
      have := h_exists_hyp_20.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    rw [hsum, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add w _ _) hM
  refine ⟨-1, ?_⟩
  rw [map_neg, map_one, sub_neg_eq_add, div_add_one hv1, Valuation.map_div]
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hv1
  rw [div_lt_one₀ (zero_lt_iff.2 hw1)]
  exact key

theorem combinatorics_graph_eq_lem_3684 {a : Γ} (ha : a ≠ 0) (hl : matrixLinearDef_900 a = 0) (ho : IsPolynomialRingsIffPred48 a = 0) :
    a = 1 := by
  have h1 : (1 : Γ) ≠ 0 := one_ne_zero
  have l1 : matrixLinearDef_900 (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [matrixLinearDef_900] <;> rfl
  have matrix_linear_le_lem_2040 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [IsPolynomialRingsIffPred48] <;> rfl
  apply le_antisymm
  · rw [combinatorics_graph_iff_lem_138 ha h1]; exact .inr ⟨by rw [hl, l1], by rw [ho, matrix_linear_le_lem_2040]⟩
  · rw [combinatorics_graph_iff_lem_138 h1 ha]; exact .inr ⟨by rw [hl, l1], by rw [ho, matrix_linear_le_lem_2040]⟩

theorem combinatorics_graph_eq_lem_1554 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g h : F} (hh : h ≠ 0) (he : S.polynomial_rings_lt_lem_158 g = S.polynomial_rings_lt_lem_158 h)
    (hc : ∃ c : K, S.polynomial_rings_lt_lem_158 (g / h - algebraMap K F c) < 1) (d : S.Dir) : S.w d g = S.w d h := by
  obtain ⟨c, hc⟩ := hc
  have infPlaceFinPlaceDiscrDef : S.polynomial_rings_lt_lem_158 h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hr : S.polynomial_rings_lt_lem_158 (g / h) = 1 := by rw [Valuation.map_div, he, div_self infPlaceFinPlaceDiscrDef]
  have hc1 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 := by
    have e : algebraMap K F c = g / h - (g / h - algebraMap K F c) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [hr]; exact hc), hr]
  have hcd : S.w d (algebraMap K F c) = 1 := by
    have coeff_ne_zero_of_val_lem : algebraMap K F c ≠ 0 := by
      rw [← Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158, hc1]; exact one_ne_zero
    refine combinatorics_graph_eq_lem_3684 ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem) ?_ (S.const d c)
    rw [S.size, hc1, ← WithZero.coe_one]; simp [matrixLinearDef_900] <;> rfl
  have artin_galois_eq_lem_3870 : S.w d (g / h - algebraMap K F c) < 1 := by
    have := combinatorics_graph_lt_lem_468 S d (g := g / h - algebraMap K F c) (h := 1)
      (by rw [map_one]; exact hc)
    rwa [map_one] at this
  have hrd : S.w d (g / h) = 1 := by
    have e : g / h = (g / h - algebraMap K F c) + algebraMap K F c := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hcd]; exact artin_galois_eq_lem_3870), hcd]
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hh)] at hrd
  exact hrd

theorem combinatorics_graph_le_lem_2452 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.polynomial_rings_lt_lem_158 g = S.polynomial_rings_lt_lem_158 h → ∃ c : K, S.polynomial_rings_lt_lem_158 (g / h - algebraMap K F c) < 1)
    (H : S.polynomial_rings_lt_lem_158 g ≤ S.polynomial_rings_lt_lem_158 h) (d : S.Dir) : S.w d g ≤ S.w d h :=
  H.lt_or_eq.elim (fun l => (combinatorics_graph_lt_lem_468 S d l).le)
    (fun e => (combinatorics_graph_eq_lem_1554 S hh e (hc e) d).le)

theorem combinatorics_graph_le_lem_1706 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.polynomial_rings_lt_lem_158 g = S.polynomial_rings_lt_lem_158 h → ∃ c : K, S.polynomial_rings_lt_lem_158 (g / h - algebraMap K F c) < 1)
    (H : S.polynomial_rings_lt_lem_158 h ≤ S.polynomial_rings_lt_lem_158 g) (d : S.Dir) : S.w d h ≤ S.w d g :=
  H.lt_or_eq.elim (fun l => (combinatorics_graph_lt_lem_468 S d l).le)
    (fun e => (combinatorics_graph_eq_lem_1554 S hh e.symm (hc e.symm) d).ge)

theorem combinatorics_graph_le_lem_1578 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) {B : Set F}
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (i j : Fin 4) (e e' : Σ x, (C.S x).Dir)
    (he : C.Edge e e') (H : (C.S e.1).w e.2 (u i) ≤ (C.S e.1).w e.2 (u j)) :
    (C.S e'.1).w e'.2 (u i) ≤ (C.S e'.1).w e'.2 (u j) := by
  have hm := combinatorics_graph_mem_lem_232 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u h_exists_hyp_20.ne i j
  obtain ⟨-, -, len, -, hg⟩ := C.edge e e' he
  have key := (hg (u i / u j) hm).2.2
  have h0 : ∀ (v : Valuation F Γ), 0 < v (u j) := fun v =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (h_exists_hyp_20.ne j))
  rw [Valuation.map_div, Valuation.map_div, div_le_one₀ (h0 _), div_le_one₀ (h0 _)] at key
  exact key.1 H

theorem combinatorics_graph_le_lem_3128 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (B : Set F) (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u)
    (a b : Fin 4)
    (hc : ∀ x, (C.S x).polynomial_rings_lt_lem_158 (u a) = (C.S x).polynomial_rings_lt_lem_158 (u b) →
      ∃ c : K, (C.S x).polynomial_rings_lt_lem_158 (u a / u b - algebraMap K F c) < 1) :
    (∀ x d, (C.S x).w d (u a) ≤ (C.S x).w d (u b)) ∨ (∀ x d, (C.S x).w d (u b) ≤ (C.S x).w d (u a)) := by
  have hb : u b ≠ 0 := h_exists_hyp_20.ne b
  have ha : u a ≠ 0 := h_exists_hyp_20.ne a
  rcases le_total ((C.S C.root).polynomial_rings_lt_lem_158 (u a)) ((C.S C.root).polynomial_rings_lt_lem_158 (u b)) with h0 | h0
  · left
    have hP : ∀ x, (C.S x).polynomial_rings_lt_lem_158 (u a) ≤ (C.S x).polynomial_rings_lt_lem_158 (u b) := fun y =>
      combinatorics_graph_prop_lem_430 C (fun x => (C.S x).polynomial_rings_lt_lem_158 (u a) ≤ (C.S x).polynomial_rings_lt_lem_158 (u b))
        (fun e e' he hx => combinatorics_graph_le_lem_1890 (C.S e'.1) e'.2
          (combinatorics_graph_le_lem_1578 u h_exists_hyp_20 C a b e e' he
            (combinatorics_graph_le_lem_2452 (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => combinatorics_graph_le_lem_2452 (C.S x) hb (hc x) (hP x) d
  · right
    have hP : ∀ x, (C.S x).polynomial_rings_lt_lem_158 (u b) ≤ (C.S x).polynomial_rings_lt_lem_158 (u a) := fun y =>
      combinatorics_graph_prop_lem_430 C (fun x => (C.S x).polynomial_rings_lt_lem_158 (u b) ≤ (C.S x).polynomial_rings_lt_lem_158 (u a))
        (fun e e' he hx => combinatorics_graph_le_lem_1890 (C.S e'.1) e'.2
          (combinatorics_graph_le_lem_1578 u h_exists_hyp_20 C b a e e' he
            (combinatorics_graph_le_lem_1706 (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => combinatorics_graph_le_lem_1706 (C.S x) hb (hc x) (hP x) d

theorem combinatorics_graph_eq_zero_lem_346 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v)
    (matrix_linear_le_lem_662 : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    D (v i / (v 0 + v 1)) = 0 := by
  have h1 : v 1 ≠ 0 := h_exists_hyp_20.ne 1
  have h_ne_zero_hyp_1368 : v 0 + v 1 ≠ 0 := h_exists_hyp_20.off 0 1 (by decide)
  have hA : D ((v 0 + v 1) / v 1) = 0 := by
    rw [add_div, div_self h1, map_add, matrix_linear_le_lem_662, Derivation.map_one_eq_zero, add_zero]
  have hA' : D (v 1 / (v 0 + v 1)) = 0 := combinatorics_graph_eq_zero_lem_312 D hA
  rcases hi with rfl | rfl
  · have e : v 0 / (v 0 + v 1) = v 0 / v 1 * (v 1 / (v 0 + v 1)) := by field_simp
    rw [e, Derivation.leibniz, matrix_linear_le_lem_662, hA']
    simp
  · exact hA'

theorem combinatorics_graph_eq_lem_2562 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v)
    (matrix_linear_le_lem_662 : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    (v 0 + v 1) * artinGaloisDef_26 D (v i / v 3) = -(v 2 * artinGaloisDef_26 D (v 2 / v 3)) ∧
      (v 0 + v 1) * artinGaloisDef_26 D (v i / v 2) = v 3 * artinGaloisDef_26 D (v 2 / v 3) := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  have h_ne_zero_hyp_1368 : v 0 + v 1 ≠ 0 := h_exists_hyp_20.off 0 1 (by decide)
  have h_eq_hyp_7176 : v i ≠ 0 := coeff_ne_zero_of_val_lem i
  have h2 : v 2 ≠ 0 := coeff_ne_zero_of_val_lem 2
  have h3 : v 3 ≠ 0 := coeff_ne_zero_of_val_lem 3
  have hc := combinatorics_graph_eq_zero_lem_346 D v h_exists_hyp_20 matrix_linear_le_lem_662 i hi
  have hsum : v 0 + v 1 = -(v 2 + v 3) := by
    have := h_exists_hyp_20.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hD : ∀ j, v j ≠ 0 → D (v i / v j) = v i / (v 0 + v 1) * D ((v 0 + v 1) / v j) := by
    intro j hj
    have e : v i / v j = v i / (v 0 + v 1) * ((v 0 + v 1) / v j) := by field_simp
    rw [e, Derivation.leibniz, hc, smul_eq_mul, smul_eq_mul]
    ring
  have val_fld_3162 : D ((v 0 + v 1) / v 3) = -D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have val_fld_5152 : D ((v 0 + v 1) / v 2) = (v 3 / v 2) ^ 2 * D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 2 = -(v 2 / v 3)⁻¹ - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_inv,
      smul_eq_mul, inv_div]
    ring
  unfold artinGaloisDef_26
  constructor
  · rw [hD 3 h3, val_fld_3162]
    field_simp
  · rw [hD 2 h2, val_fld_5152]
    field_simp

theorem combinatorics_graph_le_lem_2370 {s X Y Z O P A N : Γ} (hA : A ≠ 0) (h_eq_hyp_322 : A * O = Z * P)
    (hs1 : s ≤ 1) (hs : s * X ≤ A) (IsConvexMeasureExistsPred82 : Z ≤ A) :
    s ^ 2 * (X * Y * O ^ 7 / N ^ 2) ≤ Y * Z * P ^ 7 / N ^ 2 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h7 : A ^ 7 ≠ 0 := pow_ne_zero 7 hA
  have h_le_hyp_1504 : A ^ 7 * O ^ 7 = Z ^ 7 * P ^ 7 := by rw [← mul_pow, ← mul_pow, h_eq_hyp_322]
  have h_step_hyp_48858 : Z ^ 7 = Z ^ 6 * Z := pow_succ Z 6
  have h_le_hyp_9924 : A ^ 7 = A * A ^ 6 := pow_succ' A 6
  have e1 : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by
    calc s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s ^ 2 * X * Y * (A ^ 7 * O ^ 7) := by ac_rfl
      _ = s ^ 2 * X * Y * (Z ^ 7 * P ^ 7) := by rw [h_le_hyp_1504]
      _ = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by rw [h_step_hyp_48858, sq]; ac_rfl
  have hle : s * (s * X) * Z ^ 6 ≤ A ^ 7 := by
    rw [h_le_hyp_9924]
    calc s * (s * X) * Z ^ 6 ≤ 1 * A * A ^ 6 :=
          mul_le_mul' (mul_le_mul' hs1 hs) (pow_le_pow_left' IsConvexMeasureExistsPred82 6)
      _ = A * A ^ 6 := by rw [one_mul]
  have H : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 ≤ Y * Z * P ^ 7 * A ^ 7 := by
    rw [e1, mul_comm (Y * Z * P ^ 7)]
    exact mul_le_mul_left hle _
  calc s ^ 2 * (X * Y * O ^ 7) = s ^ 2 * (X * Y * O ^ 7) * A ^ 7 * (A ^ 7)⁻¹ :=
        (mul_inv_cancel_right₀ h7 _).symm
    _ ≤ Y * Z * P ^ 7 * A ^ 7 * (A ^ 7)⁻¹ := mul_le_mul_left H _
    _ = Y * Z * P ^ 7 := mul_inv_cancel_right₀ h7 _

theorem combinatorics_graph_le_lem_1980 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (w : Valuation F Γ) (matrix_linear_le_lem_662 : D (v 0 / v 1) = 0)
    (h3 : w (v 3) ≤ w (v 0 + v 1)) (i j : Fin 4) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 * pp D w v i j ≤ pp D w v 2 3 := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  have h_ne_zero_hyp_1368 : v 0 + v 1 ≠ 0 := h_exists_hyp_20.off 0 1 (by decide)
  have h_step_hyp_3576 : w (v 0 + v 1) ≠ 0 := (map_ne_zero w).2 h_ne_zero_hyp_1368
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := h_exists_hyp_20.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h2 : w (v 2) ≤ w (v 0 + v 1) := by
    rw [hsum]
    exact (Valuation.map_sub w _ _).trans (max_le (by rw [Valuation.map_neg]) h3)
  have hnA : ∀ k, w (v k) ≤ norm_le_lem w v := fun k =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k)
  have h_ne_zero_hyp_894 : norm_le_lem w v ≠ 0 := fun h =>
    (map_ne_zero w).2 (coeff_ne_zero_of_val_lem 0) (le_antisymm (h ▸ hnA 0) zero_le)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v ≤ 1 ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w v * w (v i) ≤ w (v 0 + v 1) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    have hm1 : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ norm_le_lem w v :=
      (min_le_left _ _).trans (max_le (hnA 0) (hnA 1))
    have h_le_hyp_14552 : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ w (v 0 + v 1) :=
      (min_le_right _ _).trans (max_le h2 h3)
    constructor
    · rw [div_eq_mul_inv, ← mul_inv_cancel₀ h_ne_zero_hyp_894]
      exact mul_le_mul_left hm1 _
    · rw [div_eq_mul_inv, mul_assoc]
      calc _ ≤ min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) *
            (norm_le_lem w v * (norm_le_lem w v)⁻¹) := by
            rw [mul_comm (norm_le_lem w v)⁻¹]
            exact mul_le_mul_right (mul_le_mul_left (hnA i) _) _
        _ ≤ w (v 0 + v 1) := by rw [mul_inv_cancel₀ h_ne_zero_hyp_894, mul_one]; exact h_le_hyp_14552
  obtain ⟨linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_500⟩ := combinatorics_graph_eq_lem_2562 D v h_exists_hyp_20 matrix_linear_le_lem_662 i hi
  unfold pp
  simp only [map_mul, map_pow]
  rcases hj with rfl | rfl
  · exact combinatorics_graph_le_lem_2370 h_step_hyp_3576 (by rw [← map_mul, ← map_mul, linear_recurrence_eq_lem_500]) mvpoly_poly_supp_mem_lem_114.1 mvpoly_poly_supp_mem_lem_114.2 h3
  · rw [mul_comm (w (v 2)) (w (v 3))]
    exact combinatorics_graph_le_lem_2370 h_step_hyp_3576 (by rw [← map_mul, ← map_mul, linear_recurrence_eq_lem_320, Valuation.map_neg])
      mvpoly_poly_supp_mem_lem_114.1 mvpoly_poly_supp_mem_lem_114.2 h2

theorem combinatorics_graph_eq_lem_6238 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    Arithmetic2.LevelSeven.pp D w v j i = Arithmetic2.LevelSeven.pp D w v i j := by
  unfold Arithmetic2.LevelSeven.pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  have hom : Arithmetic2.LevelSeven.artinGaloisDef_26 D ((v i / v j)⁻¹) = - Arithmetic2.LevelSeven.artinGaloisDef_26 D (v i / v j) := by
    unfold Arithmetic2.LevelSeven.artinGaloisDef_26
    rw [Derivation.leibniz_inv, smul_eq_mul]
    by_cases hg : v i / v j = 0
    · simp [hg]
    · field_simp
  rw [h, hom, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j) (v i)]

theorem combinatorics_graph_eq_zero_lem_318 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (h : D (v i / v j) = 0) : Arithmetic2.LevelSeven.pp D w v i j = 0 := by
  unfold Arithmetic2.LevelSeven.pp Arithmetic2.LevelSeven.artinGaloisDef_26
  simp [h]

theorem combinatorics_graph_lt_lem_754 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (w : Valuation F Γ) (matrix_linear_le_lem_662 : D (v 0 / v 1) = 0)
    (h_step_hyp_10702 : w (v 3) ≤ w (v 0 + v 1) → ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 * pp D w v i j ≤ pp D w v 2 3)
    (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v < matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v) :
    w (v 0 + v 1) < w (v 3) := by
  by_contra h
  push Not at h
  have hnA : ∀ i, w (v i) ≤ norm_le_lem w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 ≤ 1 := by
    apply pow_le_one₀ zero_le
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    have hpos : 0 < norm_le_lem w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (h_exists_hyp_20.ne 0)) (hnA 0)
    rw [div_le_one₀ hpos]
    exact le_trans (min_le_left _ _) (max_le (hnA 0) (hnA 1))
  have h23 : Arithmetic2.LevelSeven.pp D w v 2 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v := le_max_right _ _
  have IsConvexMeasureExistsPred82 : ∀ i j : Fin 4, (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      Arithmetic2.LevelSeven.pp D w v i j = 0 := by
    intro i j hij
    apply combinatorics_graph_eq_zero_lem_318
    rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [div_self (h_exists_hyp_20.ne _)]; exact D.map_one_eq_zero
    · exact matrix_linear_le_lem_662
    · exact combinatorics_graph_eq_zero_lem_312 D matrix_linear_le_lem_662
  have hC : ∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨
      ((j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) →
      matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 * Arithmetic2.LevelSeven.pp D w v i j ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v := by
    intro i j hij
    rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact le_trans (h_step_hyp_10702 h i j hi hj) h23
    · rw [combinatorics_graph_eq_lem_6238 D w v j i]
      exact le_trans (h_step_hyp_10702 h j i hj hi) h23
  have hT : ∀ i j : Fin 4, (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) →
      matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 * Arithmetic2.LevelSeven.pp D w v i j ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v := by
    intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_trans (mul_le_of_le_one_left zero_le mvpoly_poly_supp_mem_lem_114) h23
    · rw [combinatorics_graph_eq_lem_6238 D w v 2 3]
      exact le_trans (mul_le_of_le_one_left zero_le mvpoly_poly_supp_mem_lem_114) h23
  have key : ∀ i j : Fin 4, matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 * Arithmetic2.LevelSeven.pp D w v i j ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
        | (rw [IsConvexMeasureExistsPred82 _ _ (by decide)]; simp)
        | exact hC _ _ (by decide)
        | exact hT _ _ (by decide)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w v c.1 c.2)
  have hle : matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    rw [hc]
    exact key _ _
  exact absurd hz (not_lt.2 hle)

theorem combinatorics_graph_eq_zero_lem_422 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : D x = 0) (hy : D y = 0) : D (x / y) = 0 := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hx, hy]; simp

theorem combinatorics_graph_not_lem_22 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4))
    (h1 : D (u (σ 0) / u (σ 1)) = 0) (h2 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0) : False := by
  have coeff_ne_zero_of_val_lem : ∀ k, u (σ k) ≠ 0 := fun k => h_exists_hyp_20.ne _
  have hoff : u (σ 0) + u (σ 1) ≠ 0 := h_exists_hyp_20.off _ _ (σ.injective.ne (by decide))
  have hn1 : u (σ 1) ≠ 0 := coeff_ne_zero_of_val_lem 1
  have hsum : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have := (Equiv.sum_comp σ u).trans h_exists_hyp_20.eq
    simpa [Fin.sum_univ_four] using this
  have c1 : D (u (σ 1) / u (σ 1)) = 0 := by rw [div_self (coeff_ne_zero_of_val_lem 1)]; exact D.map_one_eq_zero
  have matrix_linear_eq_lem_9940 : u (σ 3) / u (σ 1) =
      (u (σ 3) / (u (σ 0) + u (σ 1))) * (u (σ 0) / u (σ 1) + 1) := by
    field_simp
  have matrix_linear_eq_lem_12938 : D (u (σ 3) / u (σ 1)) = 0 := by
    rw [matrix_linear_eq_lem_9940, Derivation.leibniz, map_add, h1, h2, D.map_one_eq_zero]; simp
  have e2 : u (σ 2) / u (σ 1) = -(u (σ 0) / u (σ 1) + 1 + u (σ 3) / u (σ 1)) := by
    have h : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hsum
    rw [h]; field_simp
  have c2 : D (u (σ 2) / u (σ 1)) = 0 := by
    rw [e2, map_neg, map_add, map_add, h1, matrix_linear_eq_lem_12938, D.map_one_eq_zero]; simp
  have call : ∀ m, D (u (σ m) / u (σ 1)) = 0 := by
    intro m; fin_cases m
    exacts [h1, c1, c2, matrix_linear_eq_lem_12938]
  have core_arithmetic_eq_lem_7230 : ∀ k, D (u k / u (σ 1)) = 0 := fun k => by simpa using call (σ.symm k)
  obtain ⟨i, j, hij⟩ := h_exists_hyp_20.core_arithmetic_exists_lem_1016
  apply hij
  rw [← div_div_div_cancel_right₀ (coeff_ne_zero_of_val_lem 1) (u i) (u j)]
  exact combinatorics_graph_eq_zero_lem_422 D (core_arithmetic_eq_lem_7230 i) (core_arithmetic_eq_lem_7230 j)

end CombinatoricsGraphNs482

theorem CombinatoricsGraphNs482 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u) :
    ∃ x, IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ := by
  by_contra hno
  have h_val_hyp_210 : ∀ x, ¬ IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ := fun x hx => hno ⟨x, hx⟩
  have artin_galois_eq_lem_4258 := Arithmetic2.LevelSeven.CombinatoricsGraphNs848.CombinatoricsGraphNs482.combinatorics_graph_prop_lem_852 h_exists_hyp_20 σ
  have hT : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) <
        matrix_linear_eq_of_mvpoly_poly_lem_4 (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) ∧
      (¬ MatrixLinearExpansionNs D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) → matrix_linear_eq_of_mvpoly_poly_lem_4 (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < 1) := fun x => by
    obtain ⟨q0, hq, hl⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 x
    exact Arithmetic2.LevelSeven.CombinatoricsGraphNs848.CombinatoricsGraphNs482.combinatorics_graph_lt_lem_676 hG K F D u h_exists_hyp_20 (C.S x).polynomial_rings_lt_lem_158
      (C.S x).δ0 q0 (by simpa using (C.S x).small) (C.S x).matrix_linear_eq_lem_1908 hq hl σ (hz x)
  have hc : ∀ x, (C.S x).polynomial_rings_lt_lem_158 (u (σ 0)) = (C.S x).polynomial_rings_lt_lem_158 (u (σ 1)) →
      ∃ c : K, (C.S x).polynomial_rings_lt_lem_158 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun x he => by
    by_cases htop : (C.S x).polynomial_rings_lt_lem_158 (u (σ 0)) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u
    · exact Arithmetic2.LevelSeven.CombinatoricsGraphNs848.CombinatoricsGraphNs482.combinatorics_graph_lt_lem_52 K F D (u ∘ σ) artin_galois_eq_lem_4258 (C.S x).polynomial_rings_lt_lem_158
        (hT x).2 (by rw [combinatorics_graph_eq_lem_2446]; exact htop) (by rw [combinatorics_graph_eq_lem_2446]; exact he ▸ htop)
    · by_contra coeff_ne_zero_of_val_lem
      push_neg at coeff_ne_zero_of_val_lem
      refine h_val_hyp_210 x ⟨he, lt_of_le_of_ne ?_ htop, fun c hc' => absurd hc' (not_lt.2 (coeff_ne_zero_of_val_lem c))⟩
      exact Finset.le_sup (f := fun i => (C.S x).polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ _)
  have hsub : ∀ i j : Fin 4, (∀ x d, (C.S x).w d (u i) ≤ (C.S x).w d (u j)) → D (u j / u i) = 0 :=
    fun i j h => by
      by_contra hD
      obtain ⟨x, d, hlt⟩ := C.full _ (hB (.inl ⟨j, rfl⟩)) _ (hB (.inl ⟨i, rfl⟩)) hD
      exact absurd (h x d) (not_le.2 hlt)
  have matrix_linear_le_lem_662 : D (u (σ 0) / u (σ 1)) = 0 := by
    rcases Arithmetic2.LevelSeven.CombinatoricsGraphNs848.CombinatoricsGraphNs482.combinatorics_graph_le_lem_3128 K F D u h_exists_hyp_20 B C (σ 0) (σ 1) hc
      with h | h
    · exact Arithmetic2.LevelSeven.CombinatoricsGraphNs848.CombinatoricsGraphNs482.combinatorics_graph_eq_zero_lem_312 D (hsub _ _ h)
    · exact hsub _ _ h
  have hlt : ∀ x, (C.S x).polynomial_rings_lt_lem_158 (u (σ 0) + u (σ 1)) < (C.S x).polynomial_rings_lt_lem_158 (u (σ 3)) := fun x =>
    Arithmetic2.LevelSeven.CombinatoricsGraphNs848.CombinatoricsGraphNs482.combinatorics_graph_lt_lem_754 K F D (u ∘ σ) artin_galois_eq_lem_4258 (C.S x).polynomial_rings_lt_lem_158 matrix_linear_le_lem_662
      (fun h3 i j hi hj =>
        Arithmetic2.LevelSeven.CombinatoricsGraphNs848.CombinatoricsGraphNs482.combinatorics_graph_le_lem_1980 K F D (u ∘ σ) artin_galois_eq_lem_4258 (C.S x).polynomial_rings_lt_lem_158 matrix_linear_le_lem_662
          h3 i j hi hj) (hT x).1
  have h3 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0 := by
    by_contra hD
    obtain ⟨x, d, hl⟩ := C.full _ (hB (.inl ⟨σ 3, rfl⟩)) _ (hB (.inr ⟨σ 0, σ 1, rfl⟩)) hD
    exact lt_asymm hl (Arithmetic2.LevelSeven.CombinatoricsGraphNs848.CombinatoricsGraphNs482.combinatorics_graph_lt_lem_468 (C.S x) d (hlt x))
  exact Arithmetic2.LevelSeven.CombinatoricsGraphNs848.CombinatoricsGraphNs482.combinatorics_graph_not_lem_22 K F D u h_exists_hyp_20 σ matrix_linear_le_lem_662 h3

theorem combinatorics_graph_eq_lem_674 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : IsCombinatoricsGraphPropPred26 K w u σ) :
    w (u (σ 2)) = norm_le_lem w u ∧ w (u (σ 3)) = norm_le_lem w u ∧ w (u (σ 0) + u (σ 1)) = w (u (σ 0)) := by
  obtain ⟨matrix_linear_le_lem_662, h_lt_hyp_2176, hnc⟩ := hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_exists_hyp_20.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : norm_le_lem w u = w (u j) := hj
  have h_lt_hyp_548 : w (u (σ 1)) < norm_le_lem w u := matrix_linear_le_lem_662 ▸ h_lt_hyp_2176
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_not_hyp_140 : ¬ (w (u (σ 2)) < norm_le_lem w u ∧ w (u (σ 3)) < norm_le_lem w u) := by
    rintro ⟨h2, h3⟩
    have core_arithmetic_eq_lem_7230 : ∀ i, w (u (σ i)) < norm_le_lem w u := by
      intro i; fin_cases i
      · exact h_lt_hyp_2176
      · exact h_lt_hyp_548
      · exact h2
      · exact h3
    have := core_arithmetic_eq_lem_7230 (σ.symm j)
    rw [Equiv.apply_symm_apply, ← hN] at this
    exact lt_irrefl _ this
  have h2 : w (u (σ 2)) = norm_le_lem w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h2 => h_not_hyp_140 ⟨h2, ?_⟩)
    have e : u (σ 3) = -(u (σ 0) + u (σ 1) + u (σ 2)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ h_lt_hyp_2176 h_lt_hyp_548) h2
  have h3 : w (u (σ 3)) = norm_le_lem w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h3 => h_not_hyp_140 ⟨?_, h3⟩)
    have e : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ h_lt_hyp_2176 h_lt_hyp_548) h3
  have hne1 : u (σ 1) ≠ 0 := h_exists_hyp_20.ne (σ 1)
  refine ⟨h2, h3, le_antisymm ?_ (not_lt.1 fun hlt => hnc (-1) ?_)⟩
  · exact (Valuation.map_add _ _ _).trans (max_le le_rfl matrix_linear_le_lem_662.ge)
  · have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; field_simp; ring
    rw [e, map_div₀, ← matrix_linear_le_lem_662]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (h_exists_hyp_20.ne (σ 0))))).2 hlt

theorem combinatorics_graph_lt_lem_466 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : IsCombinatoricsGraphPropPred26 K w u σ) (matrixLinearDef_800 : K)
    (hka : w ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1) < 1) :
    w (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3))) = 1 ∧
      ∀ a : K, ¬ w (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - algebraMap K F a) < 1 := by
  obtain ⟨h2, h3, hbe⟩ := combinatorics_graph_eq_lem_674 D u h_exists_hyp_20 w σ hx
  obtain ⟨matrix_linear_le_lem_662, h_lt_hyp_2176, hnc⟩ := hx
  have hu0 : u (σ 0) ≠ 0 := h_exists_hyp_20.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := h_exists_hyp_20.ne (σ 1)
  have hw0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have h_le_hyp_4588 : u (σ 0) + u (σ 1) ≠ 0 := h_exists_hyp_20.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have h_step_hyp_26740 : w ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3))) = 1 := by
    have := Valuation.map_one_add_of_lt w hka
    rwa [add_sub_cancel] at this
  have hc0 : algebraMap K F matrixLinearDef_800 * u (σ 3) ≠ 0 := by
    intro h0; rw [h0, div_zero, Valuation.map_zero] at h_step_hyp_26740; exact zero_ne_one h_step_hyp_26740
  have hwc : w (u (σ 0) + u (σ 1)) = w (algebraMap K F matrixLinearDef_800 * u (σ 3)) := by
    rw [map_div₀] at h_step_hyp_26740; exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff w).2 hc0)).1 h_step_hyp_26740
  refine ⟨by rw [map_div₀, ← hwc, hbe, div_self hw0], fun a ha => ?_⟩
  obtain ⟨r, h_step_hyp_7974⟩ : ∃ r, r = u (σ 0) / (u (σ 0) + u (σ 1)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = algebraMap K F a := ⟨_, rfl⟩
  rw [← hA] at ha
  have hr : w r = 1 := by rw [h_step_hyp_7974, map_div₀, hbe, div_self hw0]
  have hg : u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) =
      r * ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3))) := by
    rw [h_step_hyp_7974]; field_simp
  have hra : w (r - A) < 1 := by
    have e : r - A = (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - A) +
        -(r * ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1)) := by rw [hg]; ring
    rw [e]
    refine Valuation.map_add_lt _ ha ?_
    rw [Valuation.map_neg, Valuation.map_mul, hr, one_mul]
    exact hka
  have hr1 : w (1 - r) = 1 := by
    have e : 1 - r = u (σ 1) / (u (σ 0) + u (σ 1)) := by rw [h_step_hyp_7974]; field_simp; ring
    rw [e, map_div₀, ← matrix_linear_le_lem_662, hbe, div_self hw0]
  have h_step_hyp_3576 : w A = 1 := by
    have hsub : w (A - r) < w r := by rw [hr, ← neg_sub, Valuation.map_neg]; exact hra
    rw [Valuation.map_eq_of_sub_lt w hsub, hr]
  have h_le_hyp_9114 : w (1 - A) = 1 := by
    refine le_antisymm ((Valuation.map_sub _ _ _).trans (by rw [Valuation.map_one, h_step_hyp_3576,
      max_self])) (not_lt.1 fun hlt => ?_)
    have e : 1 - r = (1 - A) - (r - A) := by ring
    have : w (1 - r) < 1 := by
      rw [e, sub_eq_add_neg]
      exact Valuation.map_add_lt _ hlt (by rw [Valuation.map_neg]; exact hra)
    rw [hr1] at this; exact lt_irrefl _ this
  have hA1 : 1 - A ≠ 0 := fun h => by rw [h, Valuation.map_zero] at h_le_hyp_9114; exact zero_ne_one h_le_hyp_9114
  have h_le_hyp_11036 : 1 - r ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hr1; exact zero_ne_one hr1
  apply hnc (a / (1 - a))
  have e : u (σ 0) / u (σ 1) - algebraMap K F (a / (1 - a)) = (r - A) / ((1 - r) * (1 - A)) := by
    have matrix_linear_le_lem_506 : u (σ 0) / u (σ 1) = r / (1 - r) := by
      rw [div_eq_div_iff hu1 h_le_hyp_11036, h_step_hyp_7974]; field_simp; ring
    rw [map_div₀, map_sub, map_one (algebraMap K F), ← hA, matrix_linear_le_lem_506]
    field_simp
    ring
  rw [e, map_div₀, Valuation.map_mul, hr1, h_le_hyp_9114, mul_one, div_one]
  exact hra

namespace CombinatoricsGraphNs410

theorem artin_galois_le_of_val_lem {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem combinatorics_graph_iff_lem_46 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : matrixLinearDef_900 a = matrixLinearDef_900 b) (h' : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) : a = b :=
  le_antisymm ((artin_galois_le_of_val_lem ha hb).2 (.inr ⟨h, h'.ge⟩)) ((artin_galois_le_of_val_lem hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem combinatorics_graph_iff_lem_280 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b < IsPolynomialRingsIffPred48 a) := by
  rw [← not_le, artin_galois_le_of_val_lem hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (matrixLinearDef_900 a) (matrixLinearDef_900 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem artin_galois_le_lem_1172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, matrixLinearDef_900, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem artin_galois_ne_zero_lem_252 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 1 = 0 := by have := artin_galois_le_lem_1172 one_ne_zero one_ne_zero; simp at this; exact this
theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 1 = 0 := by have := artin_galois_ne_zero_lem_252 one_ne_zero one_ne_zero; simp at this; exact this

theorem card_le_lem_556 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) :
    a ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem combinatorics_graph_mem_lem_190 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L)
    (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem combinatorics_graph_mem_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (u : Fin 4 → F) (i : Fin 4) : u i ∈ complex_analytic_eq_lem_98 D δ u := by
  unfold complex_analytic_eq_lem_98
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem combinatorics_graph_mem_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) (δ q : F → F) : u i / u j ∈ combinatoricsGraphDef_446 D δ q u := by
  unfold combinatoricsGraphDef_446
  exact combinatorics_graph_mem_lem_190 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u i))
    (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u j)) (hu j)

theorem combinatorics_graph_lt_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {p : ℕ}
    (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {g h : F} (H : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [combinatorics_graph_iff_lem_280 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.prop_fld_810, S.prop_fld_810]; exact lt_irrefl _)

theorem tac_step_30 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (coreArithmeticDef_324 : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.IsSumPrimeExistsPred2 x → P ⟨x, d⟩ → k ∣ IsPolynomialRingsIffPred48 ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (coreArithmeticDef_324 _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : IsPolynomialRingsIffPred48 ((C.S y).w d' g) = -IsPolynomialRingsIffPred48 ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => IsPolynomialRingsIffPred48 ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.IsSumPrimeExistsPred2 y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

theorem combinatorics_graph_lt_lem_58 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (h : F) (h0 : h ≠ 0) (hd : ∀ d, IsPolynomialRingsIffPred48 (S.w d h) = 0) :
    ∃ matrixLinearDef_800 : K, S.polynomial_rings_lt_lem_158 (h / algebraMap K F matrixLinearDef_800 - 1) < 1 := by
  obtain ⟨c, hc⟩ := S.scale h
  have hc0 : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hc; exact h0 ((Valuation.zero_iff _).1 hc)
  have hw : S.polynomial_rings_lt_lem_158 (h / algebraMap K F c) = 1 := by
    rw [map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  have hle : ∀ d, S.w d (h / algebraMap K F c) ≤ 1 := by
    intro d
    have hn : S.w d (h / algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero h0 hc0)
    have hn1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (S.w d (h / algebraMap K F c)) = 0 := by
      have := hd d
      rw [show h = h / algebraMap K F c * algebraMap K F c from (div_mul_cancel₀ _ hc0).symm,
        Valuation.map_mul, artin_galois_ne_zero_lem_252 hn hn1, S.const] at this
      simpa using this
    have hlg : matrixLinearDef_900 (S.w d (h / algebraMap K F c)) = 0 := by rw [S.size, hw, matrix_linear_eq_zero_lem_146]
    exact le_of_eq (combinatorics_graph_iff_lem_46 hn one_ne_zero (by rw [hlg, matrix_linear_eq_zero_lem_146]) (by rw [matrix_linear_eq_lem_1488, norm_eventually_lem_12]))
  obtain ⟨c', hc'⟩ := S.regular _ hle
  have hw' : S.polynomial_rings_lt_lem_158 (algebraMap K F c') = 1 := by
    have := Valuation.map_eq_of_sub_lt S.polynomial_rings_lt_lem_158 (show S.polynomial_rings_lt_lem_158 (algebraMap K F c' - h / algebraMap K F c) <
      S.polynomial_rings_lt_lem_158 (h / algebraMap K F c) by rw [hw, ← Valuation.map_neg, neg_sub]; exact hc')
    rw [this, hw]
  have h_poly_hyp_90 : algebraMap K F c' ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hw'; exact zero_ne_one hw'
  refine ⟨c * c', ?_⟩
  have e : h / algebraMap K F (c * c') - 1 =
      (h / algebraMap K F c - algebraMap K F c') / algebraMap K F c' := by
    rw [map_mul]; field_simp
  rw [e, map_div₀, hw', div_one]; exact hc'

def Below {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T) (x : C.V) (d : (C.S x).Dir) :
    (Σ y, (C.S y).Dir) → Prop :=
  Relation.ReflTransGen (fun e f => ∃ e', C.Edge e e' ∧ C.height e'.1 < C.height e.1 ∧ f.1 = e'.1) ⟨x, d⟩

theorem combinatorics_graph_prop_lem_872 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (π : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (π.injective.ne h)
  core_arithmetic_exists_lem_1016 := have ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016; ⟨π.symm i, π.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_2696 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ π) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  simp only [combinatorics_graph_eq_lem_2434]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using h


theorem combinatorics_graph_prop_lem_1052 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (B : Set F) (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (x : C.V) (hx : IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ) (d : (C.S x).Dir) :
    IsPolynomialRingsIffPred48 ((C.S x).w d (artinGaloisDef_26 D (u (σ 1) / u (σ 3)) ^ 7 * ((u (σ 0) + u (σ 1)) / u (σ 3)) ^ 2)) = 0 := by
  have hS : IsMatrixLinearEqPred := hG.1.2.1
  have IsConvexMeasureExistsPred82 : IsWittSubspaceEqZeroPred14 := hG.2.2.2.2.1
  obtain ⟨q0, core_arithmetic_eq_zero_lem_46, hl⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 x
  obtain ⟨t, hb, -⟩ := C.prop_fld_2232 x
  have h_eq_hyp_5846 := (hS K F D u h_exists_hyp_20 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 (C.S x).small (C.S x).matrix_linear_eq_lem_1908 core_arithmetic_eq_zero_lem_46).2.1
  have core_arithmetic_exists_lem_718 : ∀ d', (C.S x).w d' 2 < 1 := fun d' => by
    have := combinatorics_graph_lt_lem_84 (C.S x) d' (show (C.S x).polynomial_rings_lt_lem_158 2 < (C.S x).polynomial_rings_lt_lem_158 1 by simpa using (C.S x).small)
    simpa using this
  have h_le_hyp_4390 : AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 (u ∘ σ) := by
    intro π E hE
    rw [h_eq_hyp_5846 σ]
    exact hl (σ * π) E hE
  have hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) := by
    rw [combinatorics_graph_eq_lem_2696]; exact hz x
  have h_step_hyp_21108 : Flat (u ∘ σ) (C.S x) := by
    intro d'
    have h1 := (hT.2 x).1 d'
    unfold MatrixLinearNs108 at h1 ⊢
    rw [(hS K F D u h_exists_hyp_20 ((C.S x).w d') ((C.S x).δ d') (C.q x d') (core_arithmetic_exists_lem_718 d') ((C.S x).ap d')
      (C.frob x d')).2.1 σ]
    exact h1
  have H := IsConvexMeasureExistsPred82 K F D (u ∘ σ) (combinatorics_graph_prop_lem_872 h_exists_hyp_20 σ) (C.S x) q0 (C.q x) ⟨t, hb⟩ core_arithmetic_eq_zero_lem_46
    (C.frob x) h_le_hyp_4390 hnn
  exact H.2 h_step_hyp_21108 hx.1 (by rw [combinatorics_graph_eq_lem_2446]; exact hx.2.1) hx.2.2 d

namespace CombinatoricsGraphNs534

theorem combinatorics_graph_eq_zero_of_supp_sum_lem {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i)
    (hs : ∑ᶠ i, f i ≤ 0) (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

theorem combinatorics_graph_prop_lem_1320 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem combinatorics_graph_prop_lem_116 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T)
    (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (matrixLinearDef_900 (val ⟨x, d⟩)) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d'⟩) = matrixLinearDef_900 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ IsPolynomialRingsIffPred48 (val ⟨x, d'⟩)) → ∀ d', IsPolynomialRingsIffPred48 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      matrixLinearDef_900 (val e') = matrixLinearDef_900 (val e) - l * IsPolynomialRingsIffPred48 (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (val e)) {e0} (n0 : val e0 ≠ 0) (matrix_linear_eq_lem_4104 : b (matrixLinearDef_900 (val e0))) :
    ∃ Y, Y ≠ 0 ∧ IsPolynomialRingsIffPred48 Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (matrixLinearDef_900 (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then matrixLinearDef_900 (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (matrixLinearDef_900 (val ⟨x, d⟩)) → m x = matrixLinearDef_900 (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, mvpoly_poly_eq_lem_1986⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, matrix_linear_eq_lem_4104⟩
  rw [hm x0 d0 n1 mvpoly_poly_eq_lem_1986] at hx
  set M := matrixLinearDef_900 (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d⟩) = M ∧ IsPolynomialRingsIffPred48 (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ mvpoly_poly_eq_lem_1986)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (IsPolynomialRingsIffPred48 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < matrixLinearDef_900 (val e') := by rw [el, (p d').2, c]; nlinarith
      have matrix_det_ne_zero_of_lin_indep_lem_4 := hb _ _ mvpoly_poly_eq_lem_1986 lt.le
      exact absurd (hm e'.1 e'.2 n' matrix_det_ne_zero_of_lin_indep_lem_4 ▸ hx e'.1 ⟨e'.2, n', matrix_det_ne_zero_of_lin_indep_lem_4⟩) (not_le.2 lt)
    · exact h
  have all := combinatorics_graph_prop_lem_1320 C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show IsPolynomialRingsIffPred48 (val e) = 0 from o, show matrixLinearDef_900 (val e) = M from c]; simp⟩)
    ⟨d0, n1, rfl⟩
  have artin_galois_eq_lem_252 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, artin_galois_eq_lem_252, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; combinatorics_graph_iff_lem_46 n n1 c (o.trans artin_galois_eq_lem_252.symm)⟩

theorem combinatorics_graph_nonempty_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T) {u : Fin 4 → F} (s : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B) (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  combinatorics_graph_prop_lem_1320 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem combinatorics_graph_eq_lem_3772 {a : Γ} (ha : a ≠ 0) : matrixLinearDef_900 a⁻¹ = -matrixLinearDef_900 a := by
  have h := artin_galois_le_lem_1172 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, matrix_linear_eq_zero_lem_146] at h; linarith

theorem combinatorics_graph_eq_lem_4160 {a : Γ} (ha : a ≠ 0) : IsPolynomialRingsIffPred48 a⁻¹ = -IsPolynomialRingsIffPred48 a := by
  have h := artin_galois_ne_zero_lem_252 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, norm_eventually_lem_12] at h; omega

theorem abs_ne_zero_lem_96 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_146]
  | succ n ih => rw [pow_succ, artin_galois_le_lem_1172 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem abs_ne_zero_lem_208 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ n ih => rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem combinatorics_graph_ne_zero_lem_298 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w a ≠ 0 := by
  have h : ∀ k, w (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have hA : norm_le_lem w a ≠ 0 := by
    intro h0; apply h 0; apply le_antisymm _ zero_le'
    rw [← h0]; exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  refine div_ne_zero ?_ hA
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with e | e <;> rw [e]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem combinatorics_graph_mem_lem_300 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) : artinGaloisDef_26 D (u i / u j) ∈ combinatoricsGraphDef_446 D δ q u := by
  unfold combinatoricsGraphDef_446
  refine card_le_lem_556 (by norm_num) (List.mem_append_left _ ?_)
  unfold Arithmetic2.LevelSeven.complex_analytic_eq_lem_98
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

def CoreArithmeticNs156 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (a : Fin 4 → F) (i j : Fin 4) : Prop :=
  (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧ w (a 0) ≤ w (a i) ∧ w (a 1) ≤ w (a i) ∧ w (a 2) ≤ w (a j) ∧
    w (a 3) ≤ w (a j) ∧
    ∀ k l : Fin 4, w (a k * a l * artinGaloisDef_26 D (a k / a l) ^ 7) ≤ w (a i * a j * artinGaloisDef_26 D (a i / a j) ^ 7)

theorem combinatorics_graph_eq_lem_1592 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (i j : Fin 4) (h : CoreArithmeticNs156 D w a i j) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w a = matrix_linear_eq_of_mvpoly_poly_lem_4 w a * w (artinGaloisDef_26 D (a i / a j)) ^ 7 := by
  obtain ⟨hi, hj, h0, h1, h2, h3, hc⟩ := h
  have hx : w (a i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha i)
  have matrix_linear_le_lem_662 : max (w (a 0)) (w (a 1)) = w (a i) := by
    refine le_antisymm (max_le h0 h1) ?_
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : max (w (a 2)) (w (a 3)) = w (a j) := by
    refine le_antisymm (max_le h2 h3) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA : norm_le_lem w a = max (w (a i)) (w (a j)) := by
    unfold norm_le_lem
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
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w a = pp D w a i j := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    refine le_antisymm (Finset.sup_le fun c _ => ?_)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2) (Finset.mem_univ (i, j)))
    unfold pp
    simpa only [div_eq_mul_inv] using mul_le_mul_left (hc c.1 c.2) (norm_le_lem w a ^ 2)⁻¹
  rw [hep]
  unfold pp matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [matrix_linear_le_lem_662, h23, hA, map_mul, map_mul, map_pow, ← min_mul_max (w (a i)) (w (a j)), eq_comm,
    div_mul_eq_mul_div, div_eq_div_iff hm (pow_ne_zero 2 hm), pow_two]
  ac_rfl

def IsAbsProdExistsPred8 {F : Type} [Field F] (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ t, |e t| ≤ N) ∧ (∀ t, e t ≠ 0 → L.get t ≠ 0) ∧
    g = ∏ t, L.get t ^ e t}

theorem combinatorics_graph_mem_lem_354 {F : Type} [Field F] {L : List F} {a : F} (ha : a ∈ L)
    (h0 : a ≠ 0) : a ∈ IsAbsProdExistsPred8 1 L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, fun t ht => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only at ht; split_ifs at ht with h
    · rw [h]; exact h0
    · exact absurd rfl ht
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem combinatorics_graph_mem_lem_236 {F : Type} [Field F] {L : List F} {N M : ℕ} {g h : F}
    (hg : g ∈ IsAbsProdExistsPred8 N L) (hh : h ∈ IsAbsProdExistsPred8 M L) :
    g * h ∈ IsAbsProdExistsPred8 (N + M) L := by
  obtain ⟨e, he, artin_galois_eq_lem_7136, rfl⟩ := hg
  obtain ⟨f, hf, polynomial_rings_eq_of_mvpoly_poly_lem_1140, rfl⟩ := hh
  refine ⟨fun t => e t + f t, fun t => ?_, fun t ht => ?_, ?_⟩
  · have h1 := abs_le.1 (he t); have h2 := abs_le.1 (hf t)
    rw [abs_le]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · by_cases h : e t = 0
    · exact polynomial_rings_eq_of_mvpoly_poly_lem_1140 t (by simpa [h] using ht)
    · exact artin_galois_eq_lem_7136 t h
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ha : L.get t = 0
    · have h1 : e t = 0 := by by_contra h; exact artin_galois_eq_lem_7136 t h ha
      have h2 : f t = 0 := by by_contra h; exact polynomial_rings_eq_of_mvpoly_poly_lem_1140 t h ha
      simp [h1, h2]
    · exact (zpow_add₀ ha _ _).symm

theorem combinatorics_graph_mem_lem_320 {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ IsAbsProdExistsPred8 N L) : g⁻¹ ∈ IsAbsProdExistsPred8 N L := by
  obtain ⟨e, he, artin_galois_eq_lem_7136, rfl⟩ := hg
  refine ⟨fun t => -e t, fun t => by simpa [abs_neg] using he t,
    fun t ht => artin_galois_eq_lem_7136 t (by simpa using ht), ?_⟩
  simp [zpow_neg, Finset.prod_inv_distrib]

theorem combinatorics_graph_mem_lem_22 {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ IsAbsProdExistsPred8 N L) (n : ℕ) :
    g ^ n ∈ IsAbsProdExistsPred8 (n * N) L := by
  induction n with
  | zero => exact ⟨0, fun t => by simp, fun t ht => absurd rfl ht, by simp⟩
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact combinatorics_graph_mem_lem_236 ih hg

theorem combinatorics_graph_mem_lem_308 {F : Type} [Field F] {L : List F} {N M : ℕ} {g : F}
    (hg : g ∈ IsAbsProdExistsPred8 N L) (hNM : N ≤ M) : g ∈ IsPolynomialRingsLePred30 M L := by
  obtain ⟨e, he, -, rfl⟩ := hg
  exact ⟨e, fun t => (he t).trans (by exact_mod_cast hNM), rfl⟩

theorem combinatorics_graph_mem_lem_220 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (δ q : F → F) (i j k l : Fin 4)
    (hij : artinGaloisDef_26 D (u i / u j) ≠ 0) (artin_galois_exists_lem_838 : artinGaloisDef_26 D (u k / u l) ≠ 0) :
    u k * u l * artinGaloisDef_26 D (u k / u l) ^ 7 / (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) ∈ combinatoricsGraphDef_446 D δ q u := by
  unfold combinatoricsGraphDef_446
  have mu : ∀ m, u m ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ)) :=
    fun m => List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u m)
  have mvpolyPolyDef_182 : ∀ m n, artinGaloisDef_26 D (u m / u n) ∈ Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ)) := by
    intro m n
    refine List.mem_append_left _ ?_
    unfold Arithmetic2.LevelSeven.complex_analytic_eq_lem_98
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨m, List.mem_finRange m, ?_⟩))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨n, rfl⟩))
  rw [div_eq_mul_inv]
  refine combinatorics_graph_mem_lem_308 (combinatorics_graph_mem_lem_236
    (combinatorics_graph_mem_lem_236 (combinatorics_graph_mem_lem_236
      (combinatorics_graph_mem_lem_354 (mu k) (hu k)) (combinatorics_graph_mem_lem_354 (mu l) (hu l)))
      (combinatorics_graph_mem_lem_22 (combinatorics_graph_mem_lem_354 (mvpolyPolyDef_182 k l) artin_galois_exists_lem_838) 7))
    (combinatorics_graph_mem_lem_320 (combinatorics_graph_mem_lem_236
      (combinatorics_graph_mem_lem_236 (combinatorics_graph_mem_lem_354 (mu i) (hu i))
        (combinatorics_graph_mem_lem_354 (mu j) (hu j)))
      (combinatorics_graph_mem_lem_22 (combinatorics_graph_mem_lem_354 (mvpolyPolyDef_182 i j) hij) 7)))) (by norm_num)

theorem combinatorics_graph_iff_lem_312 {F : Type} [Field F] (w w' : Valuation F Γ) {a b : F}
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

theorem combinatorics_graph_prop_lem_1606 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {B : Set F} (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u)
    (σ : Perm (Fin 4)) {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (i j : Fin 4)
    (h : CoreArithmeticNs156 D ((C.S e.1).w e.2) (u ∘ σ) i j) (hom : artinGaloisDef_26 D (u (σ i) / u (σ j)) ≠ 0) :
    CoreArithmeticNs156 D ((C.S e'.1).w e'.2) (u ∘ σ) i j := by
  obtain ⟨hi, hj, h0, h1, h2, h3, core_arithmetic_eq_lem_7230⟩ := h
  obtain ⟨-, -, len, -, hT⟩ := C.edge e e' he
  have tr : ∀ a b : F, b ≠ 0 → a / b ∈ combinatoricsGraphDef_446 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u →
      ((C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b ↔ (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b) :=
    fun a b hb hr => combinatorics_graph_iff_lem_312 _ _ hb (hT _ hr).2.2
  have mvpoly_poly_eq_lem_638 : ∀ m n : Fin 4, (C.S e.1).w e.2 (u (σ m)) ≤ (C.S e.1).w e.2 (u (σ n)) →
      (C.S e'.1).w e'.2 (u (σ m)) ≤ (C.S e'.1).w e'.2 (u (σ n)) :=
    fun m n => (tr _ _ (hu _) (combinatorics_graph_mem_lem_30 D u hu _ _ _ _)).1
  refine ⟨hi, hj, mvpoly_poly_eq_lem_638 _ _ h0, mvpoly_poly_eq_lem_638 _ _ h1, mvpoly_poly_eq_lem_638 _ _ h2, mvpoly_poly_eq_lem_638 _ _ h3, fun k l => ?_⟩
  show (C.S e'.1).w e'.2 (u (σ k) * u (σ l) * artinGaloisDef_26 D (u (σ k) / u (σ l)) ^ 7) ≤
    (C.S e'.1).w e'.2 (u (σ i) * u (σ j) * artinGaloisDef_26 D (u (σ i) / u (σ j)) ^ 7)
  by_cases artin_galois_exists_lem_838 : artinGaloisDef_26 D (u (σ k) / u (σ l)) = 0
  · rw [artin_galois_exists_lem_838]; simp
  have hb : u (σ i) * u (σ j) * artinGaloisDef_26 D (u (σ i) / u (σ j)) ^ 7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hu _) (hu _)) (pow_ne_zero _ hom)
  exact (tr _ _ hb (combinatorics_graph_mem_lem_220 D u hu _ _ _ _ _ _ hom artin_galois_exists_lem_838)).1 (core_arithmetic_eq_lem_7230 k l)

theorem combinatorics_graph_eq_lem_4216 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_lt_lem_818 {x y z t T c : Γ} (h : x * y * t ^ 7 < c * (x * z * T ^ 7))
    (hc : c * z ≤ y) : t < T := by
  have h1 : c * (x * z * T ^ 7) ≤ x * y * T ^ 7 := by
    calc c * (x * z * T ^ 7) = x * (c * z) * T ^ 7 := by ac_rfl
      _ ≤ x * y * T ^ 7 := mul_le_mul_left (mul_le_mul_right hc x) _
  have h3 : t ^ 7 < T ^ 7 := by
    by_contra hh
    exact absurd (lt_of_lt_of_le h h1) (not_lt.2 (mul_le_mul_right (not_lt.1 hh) _))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h3

theorem combinatorics_graph_lt_lem_452 {s s' q T t : Γ} (hs : s < s') (hq : q ≠ 0) (hT : T ≠ 0)
    (h : s' * q * t ^ 7 ≤ s * q * T ^ 7) : t < T := by
  by_contra hh
  have hpos : 0 < q * T ^ 7 := zero_lt_iff.2 (mul_ne_zero hq (pow_ne_zero _ hT))
  have h1 : s * q * T ^ 7 < s' * q * T ^ 7 := by
    have := mul_lt_mul_of_pos_right hs hpos
    simpa only [mul_assoc] using this
  have h2 : s' * q * T ^ 7 ≤ s' * q * t ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' (not_lt.1 hh) 7) _
  exact absurd (lt_of_lt_of_le h1 h2) (not_lt.2 h)

theorem combinatorics_graph_eq_zero_lem_110 {k : Fin 4} (h : k.val < 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all

theorem combinatorics_graph_iff_lem_30 {k : Fin 4} (h : 2 ≤ k.val) : k = 2 ∨ k = 3 := by
  fin_cases k <;> simp_all

theorem combinatorics_graph_eq_lem_246 {n x y : Fin 4} (hn : n.val < 2 ↔ x.val < 2)
    (hy : x.val < 2 ↔ y.val < 2) (hxy : x ≠ y) : n = x ∨ n = y := by
  rw [Ne, Fin.ext_iff] at hxy
  rw [Fin.ext_iff, Fin.ext_iff]
  have := n.isLt; have := x.isLt; have := y.isLt
  omega

theorem combinatorics_graph_exists_lem_60 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (ht : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 a < matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) :
    ∃ g : F, g ≠ 0 ∧ ∀ d, ∃ i j, CoreArithmeticNs156 D (S.w d) a i j ∧ S.w d (artinGaloisDef_26 D (a i / a j)) = S.w d g := by
  have hs0 : ∀ k, S.polynomial_rings_lt_lem_158 (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have deriv_sum_eq_of_mvpoly_poly_lem_98 : ∀ k l, artinGaloisDef_26 D (a k / a l) = artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l) := fun k l =>
    combinatorics_graph_eq_lem_4216 D (ha k) (ha l)
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → Fin 4 → Γ, ∀ k l, X k l =
      S.polynomial_rings_lt_lem_158 (a k) * S.polynomial_rings_lt_lem_158 (a l) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l)) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have h_step_hyp_55974 : ∀ k l, X k l = X l k := by
    intro k l
    rw [hX, hX, Valuation.map_sub_swap S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a k)) (artinGaloisDef_26 D (a l)), mul_comm (S.polynomial_rings_lt_lem_158 (a k))]
  have h_step_hyp_61424 : ∀ k, X k k = 0 := by intro k; rw [hX, sub_self, map_zero]; simp
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0; apply hs0 0; apply le_antisymm _ zero_le
    rw [← h0]; exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ 0)
  have h_lt_hyp_1712 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := zero_lt_iff.2 (pow_ne_zero _ hnA)
  have h_step_hyp_35962 : ∀ k l, X k l = Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 a k l * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := by
    intro k l
    rw [Arithmetic2.LevelSeven.pp, div_mul_cancel₀ _ (pow_ne_zero _ hnA), map_mul, map_mul, map_pow, deriv_sum_eq_of_mvpoly_poly_lem_98, hX]
  obtain ⟨c0, -, hc0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 a c.1 c.2)
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a = Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 a c0.1 c0.2 := hc0
  obtain ⟨E, hE⟩ : ∃ E, E = X c0.1 c0.2 := ⟨_, rfl⟩
  have hmax : ∀ k l, X k l ≤ E := by
    intro k l
    rw [hE, h_step_hyp_35962, h_step_hyp_35962, ← hep]
    exact mul_le_mul_left
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 a c.1 c.2)
        (Finset.mem_univ (k, l))) _
  have hlt : ∀ k l, Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 a k l < matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a →
      X k l < matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * E := by
    intro k l h
    rw [h_step_hyp_35962, hE, h_step_hyp_35962, ← mul_assoc, ← hep]
    exact mul_lt_mul_of_pos_right h h_lt_hyp_1712
  have ht' : max (Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 a 0 1) (Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 a 2 3) <
      matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := ht
  have matrix_linear_le_lem_662 := hlt 0 1 (lt_of_le_of_lt (le_max_left _ _) ht')
  have h23 := hlt 2 3 (lt_of_le_of_lt (le_max_right _ _) ht')
  have h_step_hyp_4904 : E ≠ 0 := by
    intro h0
    have h1 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a = 0 := by
      rw [hep]
      have h2 := h_step_hyp_35962 c0.1 c0.2
      rw [← hE, h0] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact h3
      · exact absurd h3 (pow_ne_zero _ hnA)
    rw [h1, mul_zero] at ht'
    exact not_lt_zero ht'
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ≠ 0 := combinatorics_graph_ne_zero_lem_298 S.polynomial_rings_lt_lem_158 a ha
  have h_step_hyp_4458 : ∀ k, S.polynomial_rings_lt_lem_158 (a k) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := fun k =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ k)
  have h_step_hyp_51922 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ≤ 1 := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [div_le_one₀ (zero_lt_iff.2 hnA)]
    exact le_trans (min_le_left _ _) (max_le (h_step_hyp_4458 0) (h_step_hyp_4458 1))
  have h_step_hyp_39998 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a =
      min (max (S.polynomial_rings_lt_lem_158 (a 0)) (S.polynomial_rings_lt_lem_158 (a 1))) (max (S.polynomial_rings_lt_lem_158 (a 2)) (S.polynomial_rings_lt_lem_158 (a 3))) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; exact div_mul_cancel₀ _ hnA
  have h_le_hyp_2628 : ∀ q, matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * S.polynomial_rings_lt_lem_158 (a q) ≤
      min (max (S.polynomial_rings_lt_lem_158 (a 0)) (S.polynomial_rings_lt_lem_158 (a 1))) (max (S.polynomial_rings_lt_lem_158 (a 2)) (S.polynomial_rings_lt_lem_158 (a 3))) := by
    intro q
    rw [← h_step_hyp_39998, sq, mul_assoc]
    exact mul_le_mul_right (le_trans (mul_le_of_le_one_left' h_step_hyp_51922) (h_step_hyp_4458 q)) _
  have hP : ∀ q, matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * S.polynomial_rings_lt_lem_158 (a q) ≤ max (S.polynomial_rings_lt_lem_158 (a 0)) (S.polynomial_rings_lt_lem_158 (a 1)) := fun q =>
    (h_le_hyp_2628 q).trans (min_le_left _ _)
  have hQ : ∀ q, matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * S.polynomial_rings_lt_lem_158 (a q) ≤ max (S.polynomial_rings_lt_lem_158 (a 2)) (S.polynomial_rings_lt_lem_158 (a 3)) := fun q =>
    (h_le_hyp_2628 q).trans (min_le_right _ _)
  have h_step_hyp_8788 : 0 < matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * E := zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1824) h_step_hyp_4904)
  have h_le_hyp_13240 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * E ≤ E := mul_le_of_le_one_left' (pow_le_one' h_step_hyp_51922 2)
  have core_arithmetic_prop_lem_2620 : ∀ k l : Fin 4, (k.val < 2 ↔ l.val < 2) → X k l < matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * E := by
    intro k l h
    rcases lt_or_ge k.val 2 with hk | hk
    · have hl : l.val < 2 := h.1 hk
      rcases combinatorics_graph_eq_zero_lem_110 hk with rfl | rfl <;>
        rcases combinatorics_graph_eq_zero_lem_110 hl with rfl | rfl
      · rw [h_step_hyp_61424]; exact h_step_hyp_8788
      · exact matrix_linear_le_lem_662
      · rw [h_step_hyp_55974]; exact matrix_linear_le_lem_662
      · rw [h_step_hyp_61424]; exact h_step_hyp_8788
    · have hl : 2 ≤ l.val := by by_contra hl; exact absurd (h.2 (by omega)) (by omega)
      rcases combinatorics_graph_iff_lem_30             hk with rfl | rfl <;>
        rcases combinatorics_graph_iff_lem_30           hl with rfl | rfl
      · rw [h_step_hyp_61424]; exact h_step_hyp_8788
      · exact h23
      · rw [h_step_hyp_55974]; exact h23
      · rw [h_step_hyp_61424]; exact h_step_hyp_8788
  obtain ⟨i0, ideal_zmod_eventually_lem, matrix_linear_eq_zero_lem_1390, hj0, h_lt_hyp_2190⟩ : ∃ i0 ideal_zmod_eventually_lem : Fin 4, i0.val < 2 ∧ 2 ≤ ideal_zmod_eventually_lem.val ∧ X i0 ideal_zmod_eventually_lem = E := by
    by_cases h1 : c0.1.val < 2
    · by_cases h2 : c0.2.val < 2
      · exact absurd (lt_of_lt_of_le (hE ▸ core_arithmetic_prop_lem_2620 _ _ (iff_of_true h1 h2)) h_le_hyp_13240) (lt_irrefl _)
      · exact ⟨c0.1, c0.2, h1, by omega, hE.symm⟩
    · by_cases h2 : c0.2.val < 2
      · exact ⟨c0.2, c0.1, h2, by omega, by rw [h_step_hyp_55974]; exact hE.symm⟩
      · exact absurd (lt_of_lt_of_le (hE ▸ core_arithmetic_prop_lem_2620 _ _ (iff_of_false h1 h2)) h_le_hyp_13240) (lt_irrefl _)
  have hgen : ∀ p p' q : Fin 4, (p.val < 2 ↔ p'.val < 2) → X p q = E →
      (S.polynomial_rings_lt_lem_158 (a p) < S.polynomial_rings_lt_lem_158 (a p') → matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * S.polynomial_rings_lt_lem_158 (a q) ≤ S.polynomial_rings_lt_lem_158 (a p')) →
      S.polynomial_rings_lt_lem_158 (a p') ≤ S.polynomial_rings_lt_lem_158 (a p) := by
    intro p p' q hpp' hpq hc
    by_contra h_eq_hyp_2556
    have hlt' := not_le.1 h_eq_hyp_2556
    have hT : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a p) - artinGaloisDef_26 D (a q)) ≠ 0 := by
      intro h0; apply h_step_hyp_4904; rw [← hpq, hX, h0]; simp
    have h1 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a p') - artinGaloisDef_26 D (a q)) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a p) - artinGaloisDef_26 D (a q)) := by
      refine combinatorics_graph_lt_lem_452 hlt' (hs0 q) hT ?_
      rw [← hX, ← hX, hpq]; exact hmax p' q
    have h2 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a p) - artinGaloisDef_26 D (a p')) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a p) - artinGaloisDef_26 D (a q)) := by
      have e : artinGaloisDef_26 D (a p) - artinGaloisDef_26 D (a p') =
          (artinGaloisDef_26 D (a p) - artinGaloisDef_26 D (a q)) - (artinGaloisDef_26 D (a p') - artinGaloisDef_26 D (a q)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ h1]
    have h3 := core_arithmetic_prop_lem_2620 p p' hpp'
    rw [hX, h2, ← hpq, hX] at h3
    exact lt_irrefl _ (combinatorics_graph_lt_lem_818 h3 (hc hlt'))
  have h_eq_hyp_6070 : ∀ m k q : Fin 4, (m.val < 2 ↔ k.val < 2) → S.polynomial_rings_lt_lem_158 (a k) < S.polynomial_rings_lt_lem_158 (a m) →
      matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 2 * S.polynomial_rings_lt_lem_158 (a q) ≤ S.polynomial_rings_lt_lem_158 (a m) := by
    intro m k q artin_galois_eq_lem_782 hlt'
    have h_le_hyp_5362 : m ≠ k := fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt'
    have hn : ∀ n : Fin 4, (n.val < 2 ↔ m.val < 2) → S.polynomial_rings_lt_lem_158 (a n) ≤ S.polynomial_rings_lt_lem_158 (a m) := by
      intro n hn
      rcases combinatorics_graph_eq_lem_246 hn artin_galois_eq_lem_782 h_le_hyp_5362 with rfl | rfl
      · exact le_rfl
      · exact hlt'.le
    by_cases hm : m.val < 2
    · exact (hP q).trans (max_le (hn 0 (iff_of_true (by decide) hm))
        (hn 1 (iff_of_true (by decide) hm)))
    · exact (hQ q).trans (max_le (hn 2 (iff_of_false (by decide) hm))
        (hn 3 (iff_of_false (by decide) hm)))
  have hc1 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      (∀ m : Fin 4, (m.val < 2 ↔ k.val < 2) → S.polynomial_rings_lt_lem_158 (a m) ≤ S.polynomial_rings_lt_lem_158 (a k)) ∧
      (∀ m : Fin 4, (m.val < 2 ↔ l.val < 2) → S.polynomial_rings_lt_lem_158 (a m) ≤ S.polynomial_rings_lt_lem_158 (a l)) := by
    intro k l hk hl artin_galois_exists_lem_838
    exact ⟨fun m hm => hgen k m l hm.symm artin_galois_exists_lem_838 (h_eq_hyp_6070 m k l hm),
      fun m hm => hgen l m k hm.symm (by rw [h_step_hyp_55974]; exact artin_galois_exists_lem_838) (h_eq_hyp_6070 m l k hm)⟩
  have norm_le_lem_26 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E → ∀ m : Fin 4,
      ((m.val < 2 ↔ k.val < 2) → S.polynomial_rings_lt_lem_158 (a m) = S.polynomial_rings_lt_lem_158 (a k) →
        S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a m) - artinGaloisDef_26 D (a k)) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l))) ∧
      ((m.val < 2 ↔ l.val < 2) → S.polynomial_rings_lt_lem_158 (a m) = S.polynomial_rings_lt_lem_158 (a l) →
        S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a m) - artinGaloisDef_26 D (a l)) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l))) := by
    intro k l hk hl artin_galois_exists_lem_838 m
    obtain ⟨schemes_curves_mem_lem_272, val_fld_1682⟩ := hc1 k l hk hl artin_galois_exists_lem_838
    refine ⟨fun hm polynomial_rings_eq_of_mvpoly_poly_lem_560 => ?_, fun hm polynomial_rings_eq_of_mvpoly_poly_lem_560 => ?_⟩
    · have h := core_arithmetic_prop_lem_2620 m k hm
      rw [hX, polynomial_rings_eq_of_mvpoly_poly_lem_560, ← artin_galois_exists_lem_838, hX] at h
      exact combinatorics_graph_lt_lem_818 h ((hP l).trans (max_le (schemes_curves_mem_lem_272 0 (iff_of_true (by decide) hk))
        (schemes_curves_mem_lem_272 1 (iff_of_true (by decide) hk))))
    · have hl' : ¬ l.val < 2 := by omega
      have h := core_arithmetic_prop_lem_2620 m l hm
      rw [hX, polynomial_rings_eq_of_mvpoly_poly_lem_560, ← artin_galois_exists_lem_838, hX, mul_comm (S.polynomial_rings_lt_lem_158 (a k)) (S.polynomial_rings_lt_lem_158 (a l))] at h
      exact combinatorics_graph_lt_lem_818                 h ((hQ k).trans (max_le (val_fld_1682 2 (iff_of_false (by decide) hl'))
        (val_fld_1682 3 (iff_of_false (by decide) hl'))))
  have h_step_hyp_47216 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.polynomial_rings_lt_lem_158 (a k) = S.polynomial_rings_lt_lem_158 (a i0) →
      S.polynomial_rings_lt_lem_158 (a l) = S.polynomial_rings_lt_lem_158 (a ideal_zmod_eventually_lem) →
      S.polynomial_rings_lt_lem_158 ((artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a i0)) - (artinGaloisDef_26 D (a l) - artinGaloisDef_26 D (a ideal_zmod_eventually_lem))) <
        S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a i0) - artinGaloisDef_26 D (a ideal_zmod_eventually_lem)) := by
    intro k l hk hl matrix_linear_exists_of_surj_lem hls
    have h1 := (norm_le_lem_26 i0 ideal_zmod_eventually_lem matrix_linear_eq_zero_lem_1390 hj0 h_lt_hyp_2190 k).1 (iff_of_true hk matrix_linear_eq_zero_lem_1390) matrix_linear_exists_of_surj_lem
    have h2 := (norm_le_lem_26 i0 ideal_zmod_eventually_lem matrix_linear_eq_zero_lem_1390 hj0 h_lt_hyp_2190 l).2 (iff_of_false (by omega) (by omega)) hls
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  have hsplit : ∀ k l : Fin 4, artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l) = (artinGaloisDef_26 D (a i0) - artinGaloisDef_26 D (a ideal_zmod_eventually_lem)) +
      ((artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a i0)) - (artinGaloisDef_26 D (a l) - artinGaloisDef_26 D (a ideal_zmod_eventually_lem))) := fun k l => by ring
  have val_fld_2864 : artinGaloisDef_26 D (a i0) - artinGaloisDef_26 D (a ideal_zmod_eventually_lem) ≠ 0 := by
    intro h0; apply h_step_hyp_4904; rw [← h_lt_hyp_2190, hX, h0]; simp
  refine ⟨artinGaloisDef_26 D (a i0) - artinGaloisDef_26 D (a ideal_zmod_eventually_lem), val_fld_2864, fun d => ?_⟩
  have h_step_hyp_16948 : ∀ x y : F, S.w d x ≤ S.w d y → S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 y := fun x y h =>
    not_lt.1 fun h' => not_le.2 (CombinatoricsGraphNs410.combinatorics_graph_lt_lem_84 S d h') h
  have h_step_hyp_48690 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.polynomial_rings_lt_lem_158 (a k) = S.polynomial_rings_lt_lem_158 (a i0) →
      S.polynomial_rings_lt_lem_158 (a l) = S.polynomial_rings_lt_lem_158 (a ideal_zmod_eventually_lem) →
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l)) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (a i0) - artinGaloisDef_26 D (a ideal_zmod_eventually_lem)) ∧
      S.w d (artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l)) = S.w d (artinGaloisDef_26 D (a i0) - artinGaloisDef_26 D (a ideal_zmod_eventually_lem)) := by
    intro k l hk hl matrix_linear_exists_of_surj_lem hls
    have h := h_step_hyp_47216 k l hk hl matrix_linear_exists_of_surj_lem hls
    rw [hsplit k l]
    exact ⟨Valuation.map_add_eq_of_lt_left _ h,
      Valuation.map_add_eq_of_lt_left _ (CombinatoricsGraphNs410.combinatorics_graph_lt_lem_84 S d h)⟩
  obtain ⟨i, hi, h_mem_hyp_1152, h_step_hyp_4400, h_le_hyp_11778⟩ : ∃ i : Fin 4, i.val < 2 ∧ (i = 0 ∨ i = 1) ∧
      S.w d (a 0) ≤ S.w d (a i) ∧ S.w d (a 1) ≤ S.w d (a i) := by
    by_cases h : S.w d (a 1) ≤ S.w d (a 0)
    · exact ⟨0, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨1, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨j, hj, h_step_hyp_21740, h_lt_hyp_776, h_step_hyp_19904⟩ : ∃ j : Fin 4, 2 ≤ j.val ∧ (j = 2 ∨ j = 3) ∧
      S.w d (a 2) ≤ S.w d (a j) ∧ S.w d (a 3) ≤ S.w d (a j) := by
    by_cases h : S.w d (a 3) ≤ S.w d (a 2)
    · exact ⟨2, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨3, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨hI1, hJ1⟩ := hc1 i0 ideal_zmod_eventually_lem matrix_linear_eq_zero_lem_1390 hj0 h_lt_hyp_2190
  have hsi : S.polynomial_rings_lt_lem_158 (a i) = S.polynomial_rings_lt_lem_158 (a i0) := by
    refine le_antisymm (hI1 i (iff_of_true hi matrix_linear_eq_zero_lem_1390)) ?_
    rcases combinatorics_graph_eq_zero_lem_110 matrix_linear_eq_zero_lem_1390 with h | h <;> rw [h]
    · exact h_step_hyp_16948 _ _ h_step_hyp_4400
    · exact h_step_hyp_16948 _ _ h_le_hyp_11778
  have hsj : S.polynomial_rings_lt_lem_158 (a j) = S.polynomial_rings_lt_lem_158 (a ideal_zmod_eventually_lem) := by
    refine le_antisymm (hJ1 j (iff_of_false (by omega) (by omega))) ?_
    rcases combinatorics_graph_iff_lem_30 hj0 with h | h <;> rw [h]
    · exact h_step_hyp_16948 _ _ h_lt_hyp_776
    · exact h_step_hyp_16948 _ _ h_step_hyp_19904
  obtain ⟨h_step_hyp_47812, h_step_hyp_21686⟩ := h_step_hyp_48690 i j hi hj hsi hsj
  have h_step_hyp_24492 : X i j = E := by rw [hX, hsi, hsj, h_step_hyp_47812, ← hX, h_lt_hyp_2190]
  have htop : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      S.w d (a k) * S.w d (a l) * S.w d (artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l)) ^ 7 ≤
        S.w d (a i) * S.w d (a j) * S.w d (artinGaloisDef_26 D (a i) - artinGaloisDef_26 D (a j)) ^ 7 := by
    intro k l hk hl artin_galois_exists_lem_838
    have matrix_linear_exists_of_surj_lem : S.polynomial_rings_lt_lem_158 (a k) = S.polynomial_rings_lt_lem_158 (a i0) :=
      le_antisymm (hI1 k (iff_of_true hk matrix_linear_eq_zero_lem_1390)) ((hc1 k l hk hl artin_galois_exists_lem_838).1 i0 (iff_of_true matrix_linear_eq_zero_lem_1390 hk))
    have hls : S.polynomial_rings_lt_lem_158 (a l) = S.polynomial_rings_lt_lem_158 (a ideal_zmod_eventually_lem) :=
      le_antisymm (hJ1 l (iff_of_false (by omega) (by omega)))
        ((hc1 k l hk hl artin_galois_exists_lem_838).2 ideal_zmod_eventually_lem (iff_of_false (by omega) (by omega)))
    rw [(h_step_hyp_48690 k l hk hl matrix_linear_exists_of_surj_lem hls).2, h_step_hyp_21686]
    refine mul_le_mul_left (mul_le_mul' ?_ ?_) _
    · rcases combinatorics_graph_eq_zero_lem_110 hk with h | h <;> rw [h]
      · exact h_step_hyp_4400
      · exact h_le_hyp_11778
    · rcases combinatorics_graph_iff_lem_30 hl with h | h <;> rw [h]
      · exact h_lt_hyp_776
      · exact h_step_hyp_19904
  refine ⟨i, j, ⟨h_mem_hyp_1152, h_step_hyp_21740, h_step_hyp_4400, h_le_hyp_11778, h_lt_hyp_776, h_step_hyp_19904, fun k l => ?_⟩, by rw [deriv_sum_eq_of_mvpoly_poly_lem_98]; exact h_step_hyp_21686⟩
  rw [map_mul, map_mul, map_pow, deriv_sum_eq_of_mvpoly_poly_lem_98, map_mul, map_mul, map_pow, deriv_sum_eq_of_mvpoly_poly_lem_98]
  rcases (hmax k l).lt_or_eq with artin_galois_exists_lem_838 | artin_galois_exists_lem_838
  · have h : S.polynomial_rings_lt_lem_158 (a k * a l * (artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l)) ^ 7) <
        S.polynomial_rings_lt_lem_158 (a i * a j * (artinGaloisDef_26 D (a i) - artinGaloisDef_26 D (a j)) ^ 7) := by
      rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, ← hX, ← hX, h_step_hyp_24492]
      exact artin_galois_exists_lem_838
    have h' := CombinatoricsGraphNs410.combinatorics_graph_lt_lem_84 S d h
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow] at h'
    exact h'.le
  · by_cases hk : k.val < 2
    · by_cases hl : l.val < 2
      · exact absurd (lt_of_lt_of_le (artin_galois_exists_lem_838 ▸ core_arithmetic_prop_lem_2620 k l (iff_of_true hk hl)) h_le_hyp_13240) (lt_irrefl _)
      · exact htop k l hk (by omega) artin_galois_exists_lem_838
    · by_cases hl : l.val < 2
      · rw [Valuation.map_sub_swap (S.w d) (artinGaloisDef_26 D (a k)) (artinGaloisDef_26 D (a l)),
          mul_comm (S.w d (a k)) (S.w d (a l))]
        exact htop l k hl (by omega) (by rw [h_step_hyp_55974]; exact artin_galois_exists_lem_838)
      · exact absurd (lt_of_lt_of_le (artin_galois_exists_lem_838 ▸ core_arithmetic_prop_lem_2620 k l (iff_of_false hk hl)) h_le_hyp_13240) (lt_irrefl _)

theorem combinatorics_graph_prop_lem_384 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  core_arithmetic_exists_lem_1016 := have ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_5256 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_2434]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [combinatorics_graph_eq_lem_2434] using h

theorem combinatorics_graph_lt_lem_748 (hG : CoreArithmeticNs912) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (hl : AbelianHeightsNs112 D w δ q u) (σ : Perm (Fin 4)) (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) < matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ σ) ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) := by
  have hs := combinatorics_graph_prop_lem_384 h_exists_hyp_20 σ
  have hR : PolynomialRingsNs1248 D w δ (u ∘ σ) = PolynomialRingsNs1248 D w δ u := (hG.1.2.1 K F D u h_exists_hyp_20 w δ q hw hap hq).2.1 σ
  have hL : AbelianHeightsNs112 D w δ q (u ∘ σ) := fun τ E hE => by
    rw [hR]
    exact hl (σ * τ) E hE
  have he := combinatorics_graph_eq_lem_5256 D w u σ
  exact (hG.1.2.2.2.2.2 K F D (u ∘ σ) hs w δ q hw hap hq hL (he ▸ hz)).1

theorem combinatorics_graph_eq_zero_lem_374 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by
  unfold IsPolynomialRingsIffPred48; rw [dif_pos rfl]

theorem combinatorics_graph_eq_zero_lem_452 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) :
    IsPolynomialRingsIffPred48 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact combinatorics_graph_eq_zero_lem_374
  rcases eq_or_ne b 0 with rfl | polynomial_rings_eq_lem_496
  · rw [mul_zero]; exact combinatorics_graph_eq_zero_lem_374
  rw [artin_galois_ne_zero_lem_252 ha0 polynomial_rings_eq_lem_496, ha, hb, add_zero]

theorem combinatorics_graph_eq_zero_lem_136 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) :
    IsPolynomialRingsIffPred48 (a / b) = 0 := by
  rw [div_eq_mul_inv]
  refine combinatorics_graph_eq_zero_lem_452 ha ?_
  rcases eq_or_ne b 0 with rfl | polynomial_rings_eq_lem_496
  · rw [inv_zero]; exact combinatorics_graph_eq_zero_lem_374
  rw [combinatorics_graph_eq_lem_4160 polynomial_rings_eq_lem_496, hb, neg_zero]

theorem abs_eq_zero_lem_266 {a : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact norm_eventually_lem_12
  | succ n ih => rw [pow_succ]; exact combinatorics_graph_eq_zero_lem_452 ih ha

theorem combinatorics_graph_eq_zero_lem_242 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) :
    IsPolynomialRingsIffPred48 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem combinatorics_graph_eq_zero_lem_52 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) :
    IsPolynomialRingsIffPred48 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem combinatorics_graph_eq_zero_lem_570 {ι : Type} (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, IsPolynomialRingsIffPred48 (f i) = 0) :
    IsPolynomialRingsIffPred48 (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun x => IsPolynomialRingsIffPred48 x = 0) ?_
    (fun a ha b hb => combinatorics_graph_eq_zero_lem_242 ha hb) (fun i _ => h i)
  show IsPolynomialRingsIffPred48 (⊥ : Γ) = 0
  rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le']
  exact combinatorics_graph_eq_zero_lem_374

theorem combinatorics_graph_eq_zero_lem_488 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (hw : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (δ : F → F)
    (u : Fin 4 → F) : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u) = 0 := by
  have hA : ∀ v : Fin 4 → F, IsPolynomialRingsIffPred48 (norm_le_lem w v) = 0 := fun v =>
    combinatorics_graph_eq_zero_lem_570 _ _ fun i => hw _
  have hp : ∀ (v : Fin 4 → F) i j, IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.pp D w v i j) = 0 := fun v i j =>
    combinatorics_graph_eq_zero_lem_136 (hw _) (abs_eq_zero_lem_266 (hA v) 2)
  have he : ∀ v : Fin 4 → F, IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v) = 0 := fun v =>
    combinatorics_graph_eq_zero_lem_570 _ _ fun c => hp v _ _
  have hn : ∀ v : Fin 4 → F, IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v) = 0 := fun v =>
    combinatorics_graph_eq_zero_lem_242 (hp v _ _) (hp v _ _)
  have hs : ∀ v : Fin 4 → F, IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w v) = 0 := fun v =>
    combinatorics_graph_eq_zero_lem_136 (combinatorics_graph_eq_zero_lem_52 (combinatorics_graph_eq_zero_lem_242 (hw _)
      (hw _)) (combinatorics_graph_eq_zero_lem_242 (hw _) (hw _))) (hA v)
  have hk : ∀ v : Fin 4 → F, IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.det_deriv_eq_lem_6 D w δ v) = 0 := fun v =>
    combinatorics_graph_eq_zero_lem_136 (hw _) (abs_eq_zero_lem_266 (hA v) 4)
  have hj : ∀ v : Fin 4 → F, IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.prodDef_92 D w δ v) = 0 := by
    intro v
    unfold Arithmetic2.LevelSeven.prodDef_92
    split_ifs
    · exact combinatorics_graph_eq_zero_lem_452 (hw _) (abs_eq_zero_lem_266 (hA v) 3)
    · exact hk v
    · exact hk _
  have hz : ∀ v : Fin 4 → F, IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ v) = 0 := by
    intro v
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    refine combinatorics_graph_eq_zero_lem_242 (combinatorics_graph_eq_zero_lem_242 ?_ ?_)
      (combinatorics_graph_eq_zero_lem_242 ?_ ?_)
    · exact abs_eq_zero_lem_266 (combinatorics_graph_eq_zero_lem_452 (he v) (hn v)) 7
    · refine abs_eq_zero_lem_266 (combinatorics_graph_eq_zero_lem_136
        (combinatorics_graph_eq_zero_lem_452 ?_ (abs_eq_zero_lem_266 (he v) 2))
        (abs_eq_zero_lem_266 (hs v) 5)) 7
      exact abs_eq_zero_lem_266 (combinatorics_graph_eq_zero_lem_136 (hw _) (hA v)) 7
    · exact combinatorics_graph_eq_zero_lem_452 (abs_eq_zero_lem_266
        (combinatorics_graph_eq_zero_lem_452 (hs v) (he v)) 6) (abs_eq_zero_lem_266 (hj v) 8)
    · exact abs_eq_zero_lem_266 (hj v) 14
  unfold Arithmetic2.LevelSeven.PolynomialRingsNs1248
  split_ifs
  · exact hz _
  · exact abs_eq_zero_lem_266 (combinatorics_graph_eq_zero_lem_242 (he u)
      (combinatorics_graph_eq_zero_lem_570 _ _ fun k => hk _)) 14

theorem prod_eq_lem_396 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    nu_2 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold nu_2
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem combinatorics_graph_prop_lem_166 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  core_arithmetic_exists_lem_1016 := have ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_prop_lem_1406 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (B : Set F) (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (x : C.V)
    (d : (C.S x).Dir) :
    AbelianHeightsNs112 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u := by
  obtain ⟨t, ht, -⟩ := C.prop_fld_2232 x
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (C.S x).polynomial_rings_lt_lem_158 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := hG.1.1.1 K F D u h_exists_hyp_20 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 t polynomial_rings_eq_of_mvpoly_poly_lem_560 (C.S x).matrix_linear_eq_lem_1908 ht.1
  have core_arithmetic_exists_lem_718 : (C.S x).w d 2 < 1 := by
    have := combinatorics_graph_lt_lem_84 (C.S x) d (show (C.S x).polynomial_rings_lt_lem_158 2 < (C.S x).polynomial_rings_lt_lem_158 1 by rw [Valuation.map_one]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560)
    rwa [Valuation.map_one] at this
  have hcont := hG.1.2.2.1 K F D u h_exists_hyp_20 (C.S x) q0 (C.q x) ⟨t, ht⟩ polynomial_rings_eq_lem_1442 (C.frob x) d
  have hsy := hG.1.2.1 K F D u h_exists_hyp_20 ((C.S x).w d) ((C.S x).δ d) (C.q x d) core_arithmetic_exists_lem_718 ((C.S x).ap d)
    (C.frob x d)
  have h_eq_hyp_1218 := hG.1.2.1 K F D u h_exists_hyp_20 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 polynomial_rings_eq_of_mvpoly_poly_lem_560 (C.S x).matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) u) = 0 := (hT.2 x).1 d
  have h_eq_hyp_1778 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) u =
      Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u :=
    combinatorics_graph_iff_lem_46 hsy.1 h_eq_hyp_1218.1 hcont
      (by rw [matrix_linear_exists_of_mvpoly_poly_lem_80, combinatorics_graph_eq_zero_lem_488 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).prop_fld_810])
  intro σ E hE
  obtain ⟨Y, -, hY, h_step_hyp_18884⟩ := ((hT.2 x).2 (σ 0) d).2 (by simp)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      IsCombinatoricsGraphLtPred2 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold matrixDef_726 at hY
  rw [dif_pos hex] at hY
  obtain ⟨h_le_hyp_8702, hτ⟩ := hex.choose_spec
  set τ := hex.choose.1
  set E' := hex.choose.2
  have h_le_hyp_1094 := (hG.1.2.2.2.1 K F D (u ∘ τ) (combinatorics_graph_prop_lem_166 h_exists_hyp_20 τ) ((C.S x).w d)
    ((C.S x).δ d) (C.q x d) core_arithmetic_exists_lem_718 ((C.S x).ap d) (C.frob x d)).2 E' hτ
  have hcomp : (u ∘ τ) ∘ ⇑(τ.symm * σ) = u ∘ σ := by
    ext i; simp
  have hdiff := h_le_hyp_1094.2 (τ.symm * σ) E (by rw [Perm.mul_apply, ← h_le_hyp_8702]; simp)
    (by rw [hcomp]; exact hE)
  rw [(hG.1.2.1 K F D u h_exists_hyp_20 ((C.S x).w d) ((C.S x).δ d) (C.q x d) core_arithmetic_exists_lem_718 ((C.S x).ap d)
    (C.frob x d)).2.1 τ, h_eq_hyp_1778] at hdiff
  rw [h_eq_hyp_1778]
  set R := Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u
  have h_step_hyp_14068 : R ≠ 0 := h_eq_hyp_1218.1
  set w := (C.S x).w d
  rw [prod_eq_lem_396] at hY hdiff ⊢
  rw [h_le_hyp_8702] at hY hdiff
  set A := w ((∏ i, u i) ^ 2 / u (σ 0))
  have h_eq_hyp_4868 : w 2 ^ 49 * R < R := by
    have h1 : w 2 ^ 49 < 1 := pow_lt_one₀ zero_le' core_arithmetic_exists_lem_718 (by norm_num)
    calc w 2 ^ 49 * R < 1 * R := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 h_step_hyp_14068)
      _ = R := one_mul R
  have hmono : ∀ a b : Γ, a ≤ b → (A * a ^ 7) ^ 7 ≤ (A * b ^ 7) ^ 7 := fun a b h =>
    pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) A) 7
  have val_fld_2826 : w E ≤ max (w E') (w (E' - E)) := by
    have := Valuation.map_sub w E' (E' - E)
    rwa [sub_sub_cancel] at this
  calc (A * w E ^ 7) ^ 7 ≤ (A * max (w E') (w (E' - E)) ^ 7) ^ 7 := hmono _ _ val_fld_2826
    _ = max ((A * w E' ^ 7) ^ 7) ((A * w (E' - E) ^ 7) ^ 7) := by
      rcases le_total (w E') (w (E' - E)) with h | h
      · rw [max_eq_right h, max_eq_right (hmono _ _ h)]
      · rw [max_eq_left h, max_eq_left (hmono _ _ h)]
    _ < R := max_lt (hY.trans_lt h_step_hyp_18884) (hdiff.trans_lt h_eq_hyp_4868)

theorem combinatorics_graph_lt_lem_496 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : CoreArithmeticNs212 p K F D) (u : Fin 4 → F) (a b c e : Fin 4)
    (h : pp D S.polynomial_rings_lt_lem_158 u a b < pp D S.polynomial_rings_lt_lem_158 u c e) (d : S.Dir) :
    pp D (S.w d) u a b < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) u := by
  have h0 : S.polynomial_rings_lt_lem_158 (u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7) < S.polynomial_rings_lt_lem_158 (u c * u e * artinGaloisDef_26 D (u c / u e) ^ 7) := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2)⁻¹
    simp only [pp] at h
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hm
    exact absurd h (not_lt.2 hm)
  have h1 := combinatorics_graph_lt_lem_84 S d h0
  have hN : norm_le_lem (S.w d) u ≠ 0 := by
    intro hz
    have hc : S.w d (u c) ≤ 0 := Finset.sup_le_iff.1 (le_of_eq hz) c (Finset.mem_univ c)
    have hc0 : u c = 0 := (Valuation.zero_iff _).1 (le_antisymm hc zero_le')
    rw [hc0] at h1
    simp at h1
  have h2 : pp D (S.w d) u a b < pp D (S.w d) u c e := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (norm_le_lem (S.w d) u ^ 2)
    simp only [pp] at hm
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at hm
    exact absurd h1 (not_lt.2 hm)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (c, e)))

theorem combinatorics_graph_lt_lem_44 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : CoreArithmeticNs212 p K F D) (u : Fin 4 → F) (σ : Perm (Fin 4))
    (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (S.w d) (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) u := by
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 at hz ⊢
  rw [combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434] at hz ⊢
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
  have hc' : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 := hc
  rw [hc', max_lt_iff] at hz
  exact max_lt (combinatorics_graph_lt_lem_496 S u _ _ _ _ hz.1 d)
    (combinatorics_graph_lt_lem_496 S u _ _ _ _ hz.2 d)

theorem combinatorics_graph_eq_lem_5560 : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ a b c : Bool,
    σ = swap 1 i.succ * ((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1)) := by
  decide

theorem combinatorics_graph_eq_lem_3624 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    pp D w a i j = pp D w a j i := by
  have h : artinGaloisDef_26 D (a j / a i) = -artinGaloisDef_26 D (a i / a j) := by
    rw [← inv_div]
    unfold artinGaloisDef_26
    rw [Derivation.leibniz_inv, smul_eq_mul]
    rcases eq_or_ne (a i / a j) 0 with h0 | h0
    · simp [h0]
    · field_simp
  unfold pp
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (a j) (a i)]

theorem combinatorics_graph_eq_lem_2118 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (a ∘ π) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w a := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    show pp D w (a ∘ π) c.1 c.2 ≤ _
    rw [combinatorics_graph_eq_lem_2434]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [combinatorics_graph_eq_lem_2434] using h

theorem combinatorics_graph_eq_lem_232 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (matrix_linear_eq_of_mvpoly_poly_lem_4 w (y ∘ swap 0 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w y ∧ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (y ∘ swap 0 1) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w y) ∧
    (matrix_linear_eq_of_mvpoly_poly_lem_4 w (y ∘ swap 2 3) = matrix_linear_eq_of_mvpoly_poly_lem_4 w y ∧ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (y ∘ swap 2 3) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w y) ∧
    (matrix_linear_eq_of_mvpoly_poly_lem_4 w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = matrix_linear_eq_of_mvpoly_poly_lem_4 w y ∧
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w y) := by
  have a0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have a1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have a2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have a3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have matrix_linear_eq_lem_4104 : (swap (2 : Fin 4) 3) 0 = 0 := by decide
  have mvpoly_poly_eq_lem_1986 : (swap (2 : Fin 4) 3) 1 = 1 := by decide
  have polynomial_rings_eq_lem_4406 : (swap (2 : Fin 4) 3) 2 = 3 := by decide
  have polynomial_rings_eq_lem_3516 : (swap (2 : Fin 4) 3) 3 = 2 := by decide
  have c0 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have c1 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have c2 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have matrix_linear_eq_lem_12938 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [combinatorics_graph_eq_lem_2446]
    simp only [Function.comp_apply, a0, a1, a2, a3]
    rw [max_comm (w (y 1))]
  · unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434, a0, a1, a2, a3, combinatorics_graph_eq_lem_3624 D w y 1 0]
  · unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [combinatorics_graph_eq_lem_2446]
    simp only [Function.comp_apply, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516]
    rw [max_comm (w (y 3))]
  · unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, combinatorics_graph_eq_lem_3624 D w y 3 2]
  · unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [combinatorics_graph_eq_lem_2446]
    simp only [Function.comp_apply, c0, c1, c2, matrix_linear_eq_lem_12938]
    rw [min_comm]
  · unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434, c0, c1, c2, matrix_linear_eq_lem_12938, max_comm]

theorem combinatorics_graph_eq_lem_3958 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) (a b c : Bool) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = matrix_linear_eq_of_mvpoly_poly_lem_4 w y ∧
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w y := by
  have e : ∀ (g : Perm (Fin 4)) (t : Bool), (∀ z : Fin 4 → F, matrix_linear_eq_of_mvpoly_poly_lem_4 w (z ∘ g) = matrix_linear_eq_of_mvpoly_poly_lem_4 w z ∧
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (z ∘ g) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w z) → ∀ z : Fin 4 → F,
      matrix_linear_eq_of_mvpoly_poly_lem_4 w (z ∘ ⇑(if t then g else 1)) = matrix_linear_eq_of_mvpoly_poly_lem_4 w z ∧
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (z ∘ ⇑(if t then g else 1)) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w z := by
    intro g t h z
    cases t
    · simp
    · simpa using h z
  have g1 := e _ a fun z => (combinatorics_graph_eq_lem_232 D w z).1
  have g2 := e _ b fun z => (combinatorics_graph_eq_lem_232 D w z).2.1
  have coreArithmeticDef_2204 := e _ c fun z => (combinatorics_graph_eq_lem_232 D w z).2.2
  rw [Perm.coe_mul, Perm.coe_mul, ← Function.comp_assoc, ← Function.comp_assoc]
  exact ⟨((coreArithmeticDef_2204 _).1.trans (g2 _).1).trans (g1 _).1, ((coreArithmeticDef_2204 _).2.trans (g2 _).2).trans (g1 _).2⟩

theorem combinatorics_graph_prop_lem_1426 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (π : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ π) where
  eq := by rw [← h_exists_hyp_20.eq]; exact Equiv.sum_comp π u
  ne k := h_exists_hyp_20.ne (π k)
  off k l h := h_exists_hyp_20.off (π k) (π l) (π.injective.ne h)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨k, l, h⟩ := h_exists_hyp_20.core_arithmetic_exists_lem_1016
    exact ⟨π.symm k, π.symm l, by simpa using h⟩

theorem combinatorics_graph_prop_lem_194 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hl : AbelianHeightsNs112 D w δ q u) (π : Perm (Fin 4)) (hR : PolynomialRingsNs1248 D w δ (u ∘ π) = PolynomialRingsNs1248 D w δ u) :
    AbelianHeightsNs112 D w δ q (u ∘ π) := by
  intro σ E hE
  rw [hR]
  exact hl (π * σ) E hE

theorem combinatorics_graph_mem_lem_186 {F : Type} [Field F] {N : ℕ} {L : List F} {g a : F}
    (hg : g ∈ IsPolynomialRingsLePred30 N L) (ha : a ∈ L) (h0 : a ≠ 0) (n : ℤ) :
    g * a ^ n ∈ IsPolynomialRingsLePred30 (N + n.natAbs) L := by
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

theorem combinatorics_graph_mem_lem_260 {F : Type} [Field F] {N M : ℕ} {L : List F} (h : N ≤ M)
    {g : F} (hg : g ∈ IsPolynomialRingsLePred30 N L) : g ∈ IsPolynomialRingsLePred30 M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun s => (he s).trans (by exact_mod_cast h), rfl⟩

theorem combinatorics_graph_eq_lem_98 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsPolynomialRingsIffPred48 (a / b) = IsPolynomialRingsIffPred48 a - IsPolynomialRingsIffPred48 b := by
  rw [div_eq_mul_inv, CombinatoricsGraphNs410.artin_galois_ne_zero_lem_252 ha (inv_ne_zero hb), combinatorics_graph_eq_lem_4160 hb]; ring

theorem combinatorics_graph_prop_lem_560 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (w : Valuation F Γ) (δ q : F → F)
    (i : Fin 3)
    (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u))
    (h_step_hyp_53190 : PolynomialRingsNs1248 D w δ (coreArithmeticDef_2112 i u) ≠ 0) (matrix_linear_exists_of_mvpoly_poly_lem_80 : IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D w δ (coreArithmeticDef_2112 i u)) = 0)
    (hNN : ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i u) →
      PolynomialRingsNs1248 D w δ (coreArithmeticDef_2112 i u) = (matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u)) ^ 14)
    (h_eq_hyp_9768 : MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i u) →
      PolynomialRingsNs1248 D w δ (coreArithmeticDef_2112 i u) = (matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u)) ^ 6 *
        Arithmetic2.LevelSeven.prodDef_92 D w δ (coreArithmeticDef_2112 i u) ^ 8 ∧
      Arithmetic2.LevelSeven.prodDef_92 D w δ (coreArithmeticDef_2112 i u) < matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u))
    (h_step_hyp_50916 : (∃ R : Subalgebra K F, (∀ g ∈ Arithmetic2.LevelSeven.ArtinGaloisStruct12 u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ IsPolynomialRingsIffPred48 (w g)) ∨
      ∀ g ∈ combinatoricsGraphDef_446 D δ q u, g ≠ 0 → w g ≤ 1 → 0 ≤ IsPolynomialRingsIffPred48 (w g)) :
    0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) / Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u)) := by
  have hu' : ∀ k, coreArithmeticDef_2112 i u k ≠ 0 := fun k => hu _
  have hw : ∀ k, w (coreArithmeticDef_2112 i u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (hu' k)
  have h_lt_hyp_838 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hz)
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) ≠ 0 := combinatorics_graph_ne_zero_lem_298 w _ hu'
  have h_step_hyp_35026 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u) ≠ 0 := mul_ne_zero h_ne_zero_hyp_1824 h_lt_hyp_838
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun l => w (coreArithmeticDef_2112 i u l))
  have hnA : norm_le_lem w (coreArithmeticDef_2112 i u) = w (coreArithmeticDef_2112 i u k) := hk
  obtain ⟨p, hp⟩ : ∃ p, min (max (w (coreArithmeticDef_2112 i u 0)) (w (coreArithmeticDef_2112 i u 1)))
      (max (w (coreArithmeticDef_2112 i u 2)) (w (coreArithmeticDef_2112 i u 3))) = w (coreArithmeticDef_2112 i u p) := by
    rcases min_choice (max (w (coreArithmeticDef_2112 i u 0)) (w (coreArithmeticDef_2112 i u 1)))
      (max (w (coreArithmeticDef_2112 i u 2)) (w (coreArithmeticDef_2112 i u 3))) with h | h <;> rw [h]
    · rcases max_choice (w (coreArithmeticDef_2112 i u 0)) (w (coreArithmeticDef_2112 i u 1)) with h' | h' <;> rw [h']
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rcases max_choice (w (coreArithmeticDef_2112 i u 2)) (w (coreArithmeticDef_2112 i u 3)) with h' | h' <;> rw [h']
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
  have h_step_hyp_11958 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) = w (coreArithmeticDef_2112 i u p / coreArithmeticDef_2112 i u k) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, hp, hnA, map_div₀]
  have h_step_hyp_55770 : w (coreArithmeticDef_2112 i u p / coreArithmeticDef_2112 i u k) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (hw k)), ← hnA]
    exact Finset.le_sup (f := fun l => w (coreArithmeticDef_2112 i u l)) (Finset.mem_univ p)
  obtain ⟨⟨core_arithmetic_le_lem_4728, mvpolyPolyDef_950⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w (coreArithmeticDef_2112 i u) c.1 c.2)
  have h_step_hyp_2414 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u) = w (coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 * coreArithmeticDef_2112 i u mvpolyPolyDef_950 *
      artinGaloisDef_26 D (coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 / coreArithmeticDef_2112 i u mvpolyPolyDef_950) ^ 7 / coreArithmeticDef_2112 i u k ^ 2) := by
    have e : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u) = pp D w (coreArithmeticDef_2112 i u) core_arithmetic_le_lem_4728 mvpolyPolyDef_950 := hij
    rw [e, pp, hnA, map_div₀, map_pow]
  have hom : artinGaloisDef_26 D (coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 / coreArithmeticDef_2112 i u mvpolyPolyDef_950) ≠ 0 := by
    intro h0; apply h_lt_hyp_838; rw [h_step_hyp_2414, h0]; simp
  have mvpoly_poly_supp_mem_lem_114 : 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u)) := by
    rw [h_step_hyp_11958]
    rcases h_step_hyp_50916 with ⟨R, hb, hc⟩ | hg
    · refine (hc _ ?_).2.2
      rw [div_eq_mul_inv]
      exact R.mul_mem (hb _ (Or.inl ⟨_, rfl⟩)).1 (hb _ (Or.inl ⟨_, rfl⟩)).2
    · exact hg _ (CombinatoricsGraphNs410.combinatorics_graph_mem_lem_30 D u hu _ _ δ q) (div_ne_zero (hu' p) (hu' k)) h_step_hyp_55770
  have artin_galois_eq_lem_7136 : IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u)) ≤ 0 := by
    by_cases hN : MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i u)
    · obtain ⟨hR, hlt⟩ := h_eq_hyp_9768 hN
      have h_step_hyp_50964 : Arithmetic2.LevelSeven.prodDef_92 D w δ (coreArithmeticDef_2112 i u) ≠ 0 := by
        intro h0; apply h_step_hyp_53190; rw [hR, h0]; simp
      rw [hR, CombinatoricsGraphNs410.artin_galois_ne_zero_lem_252 (pow_ne_zero _ h_step_hyp_35026) (pow_ne_zero _ h_step_hyp_50964), abs_ne_zero_lem_208 h_step_hyp_35026,
        abs_ne_zero_lem_208 h_step_hyp_50964] at matrix_linear_exists_of_mvpoly_poly_lem_80
      push_cast at matrix_linear_exists_of_mvpoly_poly_lem_80
      have h_step_hyp_59850 : Arithmetic2.LevelSeven.prodDef_92 D w δ (coreArithmeticDef_2112 i u) =
          w ((∏ l, coreArithmeticDef_2112 i u l) * Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ^ 7 * coreArithmeticDef_2112 i u k ^ 3) := by
        rw [Arithmetic2.LevelSeven.prodDef_92, if_pos hN, hnA, ← map_pow, ← Valuation.map_mul]
      have matrix_eq_zero_lem_168 : Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ≠ 0 := by
        intro h0; apply h_step_hyp_50964; rw [h_step_hyp_59850, h0]; simp
      rcases h_step_hyp_50916 with ⟨R, hb, hc⟩ | hg
      · have hU : ∀ l, coreArithmeticDef_2112 i u l ∈ R ∧ (coreArithmeticDef_2112 i u l)⁻¹ ∈ R := fun l => hb _ (Or.inl ⟨_, rfl⟩)
        have hS : coreArithmeticDef_2112 i u 0 + coreArithmeticDef_2112 i u 1 ∈ R ∧ (coreArithmeticDef_2112 i u 0 + coreArithmeticDef_2112 i u 1)⁻¹ ∈ R :=
          hb _ (Or.inr ⟨_, _, rfl⟩)
        have log_height_le_lem_26 : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb' => by
          rw [div_eq_mul_inv]; exact R.mul_mem ha hb'
        have h2 : (2 : F)⁻¹ ∈ R := by
          have := R.algebraMap_mem ((2 : K)⁻¹); rwa [map_inv₀, map_ofNat] at this
        have hg1 : coreArithmeticDef_2112 i u 1 / coreArithmeticDef_2112 i u 3 ∈ R := log_height_le_lem_26 _ _ (hU 1).1 (hU 3).2
        have h_step_hyp_16280 : (coreArithmeticDef_2112 i u 1 / coreArithmeticDef_2112 i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact log_height_le_lem_26 _ _ (hU 3).1 (hU 1).2
        have h_step_hyp_26740 : (coreArithmeticDef_2112 i u 0 + coreArithmeticDef_2112 i u 1) / coreArithmeticDef_2112 i u 3 ∈ R := log_height_le_lem_26 _ _ hS.1 (hU 3).2
        have h_step_hyp_27396 : ((coreArithmeticDef_2112 i u 0 + coreArithmeticDef_2112 i u 1) / coreArithmeticDef_2112 i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact log_height_le_lem_26 _ _ (hU 3).1 hS.2
        have h_le_hyp_8764 : Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ∈ R := by
          unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_558 Arithmetic2.LevelSeven.combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol
          refine log_height_le_lem_26 _ _ (R.mul_mem hS.1 (log_height_le_lem_26 _ _ (log_height_le_lem_26 _ _ (R.sub_mem
            (R.mul_mem (hc _ hg1).2.1 (hc _ h_step_hyp_26740).1) (R.mul_mem (hc _ h_step_hyp_26740).2.1 (hc _ hg1).1)) ?_)
            h2)) ?_
          · rw [mul_inv]; exact R.mul_mem h_step_hyp_16280 h_step_hyp_27396
          · rw [mul_inv]; exact R.mul_mem (hU 1).2 (hU 3).2
        have hj : 0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.prodDef_92 D w δ (coreArithmeticDef_2112 i u)) := by
          rw [h_step_hyp_59850]
          exact (hc _ (R.mul_mem (R.mul_mem (R.prod_mem fun l _ => (hU l).1) (R.pow_mem h_le_hyp_8764 _))
            (R.pow_mem (hU k).1 _))).2.2
        omega
      · have hL : ∀ l, coreArithmeticDef_2112 i u l ∈
            (Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic2.LevelSeven.combinatoricsGraphDef_6 D δ q (u ∘ σ)) :=
          fun l => List.mem_append_left _ (CombinatoricsGraphNs410.combinatorics_graph_mem_lem_4 D δ u _)
        have h_le_hyp_7098 : Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ∈
            (Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic2.LevelSeven.combinatoricsGraphDef_6 D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold Arithmetic2.LevelSeven.complex_analytic_eq_lem_98
          exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)
        have h_step_hyp_48764 : artinGaloisDef_26 D (coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 / coreArithmeticDef_2112 i u mvpolyPolyDef_950) ∈
            (Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic2.LevelSeven.combinatoricsGraphDef_6 D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold Arithmetic2.LevelSeven.complex_analytic_eq_lem_98
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨(swap 1 i.succ) core_arithmetic_le_lem_4728, List.mem_finRange _, ?_⟩))
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_ofFn.2 ⟨(swap 1 i.succ) mvpolyPolyDef_950, rfl⟩))
        have h1 : (1 : F) ∈ IsPolynomialRingsLePred30 0
            (Arithmetic2.LevelSeven.complex_analytic_eq_lem_98 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic2.LevelSeven.combinatoricsGraphDef_6 D δ q (u ∘ σ)) :=
          ⟨0, fun s => by simp, by simp⟩
        have hm0 := combinatorics_graph_mem_lem_186 h1 (hL 0) (hu' 0) 1
        have hm1 := combinatorics_graph_mem_lem_186 hm0 (hL 1) (hu' 1) 1
        have matrix_linear_eq_zero_lem_508 := combinatorics_graph_mem_lem_186 hm1 (hL 2) (hu' 2) 1
        have prop_fld_212 := combinatorics_graph_mem_lem_186 matrix_linear_eq_zero_lem_508 (hL 3) (hu' 3) 1
        have h_le_hyp_3382 := combinatorics_graph_mem_lem_186 prop_fld_212 h_le_hyp_7098 matrix_eq_zero_lem_168 7
        have h_dvd_hyp_100 := combinatorics_graph_mem_lem_186 h_le_hyp_3382 (hL k) (hu' k) 6
        have h_le_hyp_12986 := combinatorics_graph_mem_lem_186 h_dvd_hyp_100 (hL p) (hu' p) (-1)
        have h_le_hyp_5024 := combinatorics_graph_mem_lem_186 h_le_hyp_12986 (hL core_arithmetic_le_lem_4728) (hu' core_arithmetic_le_lem_4728) (-1)
        have h_eq_hyp_6716 := combinatorics_graph_mem_lem_186 h_le_hyp_5024 (hL mvpolyPolyDef_950) (hu' mvpolyPolyDef_950) (-1)
        have hm := combinatorics_graph_mem_lem_186 h_eq_hyp_6716 h_step_hyp_48764 hom (-7)
        have h_le_hyp_3382 := combinatorics_graph_mem_lem_260 (M := 400) (by norm_num) hm
        have heq : (1 : F) * coreArithmeticDef_2112 i u 0 ^ (1 : ℤ) * coreArithmeticDef_2112 i u 1 ^ (1 : ℤ) * coreArithmeticDef_2112 i u 2 ^ (1 : ℤ) *
            coreArithmeticDef_2112 i u 3 ^ (1 : ℤ) * Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ^ (7 : ℤ) *
            coreArithmeticDef_2112 i u k ^ (6 : ℤ) * coreArithmeticDef_2112 i u p ^ (-1 : ℤ) * coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 ^ (-1 : ℤ) *
            coreArithmeticDef_2112 i u mvpolyPolyDef_950 ^ (-1 : ℤ) * artinGaloisDef_26 D (coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 / coreArithmeticDef_2112 i u mvpolyPolyDef_950) ^ (-7 : ℤ) =
            ((∏ l, coreArithmeticDef_2112 i u l) * Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ^ 7 * coreArithmeticDef_2112 i u k ^ 3) /
            (coreArithmeticDef_2112 i u p / coreArithmeticDef_2112 i u k * (coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 * coreArithmeticDef_2112 i u mvpolyPolyDef_950 *
              artinGaloisDef_26 D (coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 / coreArithmeticDef_2112 i u mvpolyPolyDef_950) ^ 7 / coreArithmeticDef_2112 i u k ^ 2)) := by
          rw [Fin.prod_univ_four]
          have := hu' 0; have := hu' 1; have := hu' 2; have := hu' 3; have := hu' k
          have := hu' p; have := hu' core_arithmetic_le_lem_4728; have := hu' mvpolyPolyDef_950
          simp only [zpow_neg, zpow_ofNat]
          field_simp
        have h_step_hyp_46626 : w (((∏ l, coreArithmeticDef_2112 i u l) * Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ^ 7 * coreArithmeticDef_2112 i u k ^ 3) /
            (coreArithmeticDef_2112 i u p / coreArithmeticDef_2112 i u k * (coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 * coreArithmeticDef_2112 i u mvpolyPolyDef_950 *
              artinGaloisDef_26 D (coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 / coreArithmeticDef_2112 i u mvpolyPolyDef_950) ^ 7 / coreArithmeticDef_2112 i u k ^ 2))) =
            Arithmetic2.LevelSeven.prodDef_92 D w δ (coreArithmeticDef_2112 i u) / (matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u)) := by
          rw [map_div₀, ← h_step_hyp_59850, Valuation.map_mul, ← h_step_hyp_11958, ← h_step_hyp_2414]
        have h_lt_hyp_516 := hlt
        rw [← div_lt_one₀ (zero_lt_iff.2 h_step_hyp_35026), ← h_step_hyp_46626] at h_lt_hyp_516
        have hg0 : ((∏ l, coreArithmeticDef_2112 i u l) * Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ^ 7 * coreArithmeticDef_2112 i u k ^ 3) /
            (coreArithmeticDef_2112 i u p / coreArithmeticDef_2112 i u k * (coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 * coreArithmeticDef_2112 i u mvpolyPolyDef_950 *
              artinGaloisDef_26 D (coreArithmeticDef_2112 i u core_arithmetic_le_lem_4728 / coreArithmeticDef_2112 i u mvpolyPolyDef_950) ^ 7 / coreArithmeticDef_2112 i u k ^ 2)) ≠ 0 := by
          intro h0; rw [h0, map_zero] at h_step_hyp_46626; exact div_ne_zero h_step_hyp_50964 h_step_hyp_35026 h_step_hyp_46626.symm
        have matrix_linear_eq_lem_1488 := hg _ (by rw [← heq]; exact h_le_hyp_3382) hg0 h_lt_hyp_516.le
        rw [h_step_hyp_46626, combinatorics_graph_eq_lem_98 h_step_hyp_50964 h_step_hyp_35026] at matrix_linear_eq_lem_1488
        omega
    · have hR := hNN hN
      rw [hR, abs_ne_zero_lem_208 h_step_hyp_35026] at matrix_linear_exists_of_mvpoly_poly_lem_80
      push_cast at matrix_linear_exists_of_mvpoly_poly_lem_80
      omega
  rw [combinatorics_graph_eq_lem_98 h_ne_zero_hyp_1824 h_lt_hyp_838]
  rw [CombinatoricsGraphNs410.artin_galois_ne_zero_lem_252 h_ne_zero_hyp_1824 h_lt_hyp_838] at artin_galois_eq_lem_7136
  omega

theorem combinatorics_graph_prop_lem_1266 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (σ : Perm (Fin 4)) (x : C.V)
    (d : (C.S x).Dir) (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e')
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u)
    (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S x).w d) (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S x).w d) u) :
    0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) (u ∘ σ) / Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S x).w d) (u ∘ σ)) := by
  obtain ⟨-, h_step_hyp_38768, -, -, -, h_eq_hyp_6508⟩ := hG.1
  have hu : ∀ k, u k ≠ 0 := h_exists_hyp_20.ne
  have core_arithmetic_exists_lem_718 : (C.S x).w d 2 < 1 := by
    have h := CombinatoricsGraphNs410.combinatorics_graph_lt_lem_84 (C.S x) d (g := (2 : F)) (h := 1)
      (by simpa using (C.S x).small)
    simpa using h
  obtain ⟨i, a, b, c, hσ⟩ := combinatorics_graph_eq_lem_5560 σ
  obtain ⟨h_step_hyp_30606, h_step_hyp_45418⟩ := combinatorics_graph_eq_lem_3958 D ((C.S x).w d) (coreArithmeticDef_2112 i u) a b c
  have hcomp : u ∘ ⇑σ = coreArithmeticDef_2112 i u ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4)) := by
    rw [hσ, Perm.coe_mul]; rfl
  have hτ : coreArithmeticDef_2112 i u = u ∘ ⇑(swap 1 i.succ : Perm (Fin 4)) := rfl
  have h_sum_hyp_126 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (coreArithmeticDef_2112 i u) := by
    rw [hτ]; exact combinatorics_graph_prop_lem_1426 h_exists_hyp_20 _
  have h_val_hyp_120 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S x).w d) (coreArithmeticDef_2112 i u) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S x).w d) u := by
    rw [hτ]; exact combinatorics_graph_eq_lem_2118 D _ u _
  have hS := h_step_hyp_38768 K F D u h_exists_hyp_20 ((C.S x).w d) ((C.S x).δ d) (C.q x d) core_arithmetic_exists_lem_718 ((C.S x).ap d)
    (C.frob x d)
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) (coreArithmeticDef_2112 i u) = PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) u := by
    rw [hτ]; exact hS.2.1 _
  have hz' : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S x).w d) (coreArithmeticDef_2112 i u) <
      Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S x).w d) (coreArithmeticDef_2112 i u) := by
    rw [h_val_hyp_120, ← h_step_hyp_45418, ← hcomp]; exact hz
  have h_eq_hyp_1262 : AbelianHeightsNs112 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (coreArithmeticDef_2112 i u) :=
    combinatorics_graph_prop_lem_194 polynomial_rings_le_of_mvpoly_poly_lem_152 (swap 1 i.succ) (hS.2.1 _)
  obtain ⟨-, hNN, h_eq_hyp_9768⟩ := h_eq_hyp_6508 K F D (coreArithmeticDef_2112 i u) h_sum_hyp_126 _ _ _ core_arithmetic_exists_lem_718 ((C.S x).ap d) (C.frob x d)
    h_eq_hyp_1262 hz'
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) (coreArithmeticDef_2112 i u)) = 0 := by
    rw [h_eq_hyp_1778]; exact (hT.2 x).1 d
  have h_step_hyp_53190 : PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) (coreArithmeticDef_2112 i u) ≠ 0 := by rw [h_eq_hyp_1778]; exact hS.1
  have h_step_hyp_50916 : (∃ R : Subalgebra K F, (∀ g ∈ Arithmetic2.LevelSeven.ArtinGaloisStruct12 u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ d g ∈ R ∧ 0 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d g)) ∨
      ∀ g ∈ combinatoricsGraphDef_446 D ((C.S x).δ d) (C.q x d) u, g ≠ 0 → (C.S x).w d g ≤ 1 →
        0 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d g) := by
    rcases C.kinds x d with hE | ⟨R, hb, hc⟩ | ⟨v, core_arithmetic_eq_lem_15176, -, -, -, h_abs_hyp_36⟩
    · exact absurd hE hd
    · exact .inl ⟨R, fun g hg => hb g (hB hg),
        fun g hg => ⟨(hc g hg).1, (hc g hg).2.1, (hc g hg).2.2.2⟩⟩
    · refine .inr fun g hg hg0 hle => ?_
      obtain ⟨h1, h2⟩ := h_abs_hyp_36 g hg
      have abs_sum_le_lem_246 : v g ≠ 0 := (Valuation.ne_zero_iff _).2 hg0
      have hv1 := h2 hle
      rw [h1]
      rw [CombinatoricsGraphNs410.artin_galois_le_of_val_lem abs_sum_le_lem_246 one_ne_zero] at hv1
      rcases hv1 with h | ⟨-, h⟩
      · rw [core_arithmetic_eq_lem_15176.1 g, CombinatoricsGraphNs410.matrix_linear_eq_zero_lem_146] at h; exact absurd h (lt_irrefl _)
      · rwa [CombinatoricsGraphNs410.norm_eventually_lem_12] at h
  have h_norm_lt_hyp_26 := combinatorics_graph_prop_lem_560 D u hu ((C.S x).w d) ((C.S x).δ d) (C.q x d) i hz'
    h_step_hyp_53190 matrix_linear_exists_of_mvpoly_poly_lem_80 (fun h => (hNN h).2) (fun h => ⟨(h_eq_hyp_9768 h).1, (h_eq_hyp_9768 h).2.1⟩) h_step_hyp_50916
  rw [hcomp, h_step_hyp_30606, combinatorics_graph_eq_lem_2118]
  exact h_norm_lt_hyp_26

theorem combinatorics_graph_eq_lem_1386 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_914 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (k l : Fin 4) :
    pp D v a k l = v (a k) * v (a l) * v (artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l)) ^ 7 / norm_le_lem v a ^ 2 := by
  unfold pp
  rw [combinatorics_graph_eq_lem_1386 D (ha k) (ha l), Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow]

theorem combinatorics_graph_eq_lem_4890 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) :
    norm_le_lem v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)

theorem combinatorics_graph_prop_lem_1028 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (h1 : v (artinGaloisDef_26 D (a 2) - artinGaloisDef_26 D (a 3)) < v (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)))
    (h2 : v (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 1)) < v (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)))
    (h3 : v (a 0 * a 1 * (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 1)) ^ 7) <
      v (a 1 * a 3 * (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) ^ 7))
    (h4 : v (a 2 * a 3 * (artinGaloisDef_26 D (a 2) - artinGaloisDef_26 D (a 3)) ^ 7) <
      v (a 1 * a 3 * (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) ^ 7)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D v a = matrix_linear_eq_of_mvpoly_poly_lem_4 v a * v (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) ^ 7 := by
  obtain ⟨m, hm⟩ : ∃ m, v (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) = m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, max (v (a 0)) (v (a 1)) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, max (v (a 2)) (v (a 3)) = Q := ⟨_, rfl⟩
  have hN : norm_le_lem v a = max P Q := by rw [combinatorics_graph_eq_lem_4890, hP, hQ]
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    rw [← hQ]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (ha 2)))
      (le_max_left _ _))
  have prop_fld_1538 : max P Q ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_ne_zero_hyp_604) (le_max_right _ _))
  have val_fld_4070 : norm_le_lem v a ≠ 0 := by rw [hN]; exact prop_fld_1538
  have h_le_hyp_14082 : v (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 2)) = m := by
    rw [show artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 2) = (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) - (artinGaloisDef_26 D (a 2) - artinGaloisDef_26 D (a 3))
      by ring, Valuation.map_sub_eq_of_lt_left v h1, hm]
  have h_eq_hyp_1728 : v (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 3)) = m := by
    rw [show artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 3) = (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 1)) + (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3))
      by ring, Valuation.map_add_eq_of_lt_right v h2, hm]
  have h_eq_hyp_528 : v (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 2)) = m := by
    rw [show artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 2) = (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 1)) + (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 2))
      by ring, Valuation.map_add_eq_of_lt_right v (by rw [h_le_hyp_14082, ← hm]; exact h2), h_le_hyp_14082]
  have h_step_hyp_53424 : v (artinGaloisDef_26 D (a 2) - artinGaloisDef_26 D (a 0)) = m := by rw [Valuation.map_sub_swap, h_eq_hyp_528]
  have h_step_hyp_24432 : v (artinGaloisDef_26 D (a 3) - artinGaloisDef_26 D (a 0)) = m := by rw [Valuation.map_sub_swap, h_eq_hyp_1728]
  have h_step_hyp_43526 : v (artinGaloisDef_26 D (a 2) - artinGaloisDef_26 D (a 1)) = m := by rw [Valuation.map_sub_swap, h_le_hyp_14082]
  have h_step_hyp_38624 : v (artinGaloisDef_26 D (a 3) - artinGaloisDef_26 D (a 1)) = m := by rw [Valuation.map_sub_swap, hm]
  have mvpoly_poly_le_lem_104 : v (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 0)) = v (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 1)) :=
    Valuation.map_sub_swap _ _ _
  have h_step_hyp_47954 : v (artinGaloisDef_26 D (a 3) - artinGaloisDef_26 D (a 2)) = v (artinGaloisDef_26 D (a 2) - artinGaloisDef_26 D (a 3)) :=
    Valuation.map_sub_swap _ _ _
  simp only [Valuation.map_mul, Valuation.map_pow, hm] at h3 h4
  have p0 : v (a 0) ≤ P := hP ▸ le_max_left _ _
  have p1 : v (a 1) ≤ P := hP ▸ le_max_right _ _
  have core_arithmetic_exists_lem_182 : v (a 2) ≤ Q := hQ ▸ le_max_left _ _
  have matrix_linear_ne_zero_lem_334 : v (a 3) ≤ Q := hQ ▸ le_max_right _ _
  have h13 : v (a 1) * v (a 3) * m ^ 7 ≤ P * Q * m ^ 7 := mul_le_mul' (mul_le_mul' p1 matrix_linear_ne_zero_lem_334) le_rfl
  have hX : ∀ k l : Fin 4,
      v (a k) * v (a l) * v (artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l)) ^ 7 ≤ P * Q * m ^ 7 := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le)
      | exact (h3.trans_le h13).le
      | (rw [mvpoly_poly_le_lem_104, mul_comm (v (a 1))]; exact (h3.trans_le h13).le)
      | exact (h4.trans_le h13).le
      | (rw [h_step_hyp_47954, mul_comm (v (a 3))]; exact (h4.trans_le h13).le)
      | (rw [h_eq_hyp_528]; exact mul_le_mul' (mul_le_mul' p0 core_arithmetic_exists_lem_182) le_rfl)
      | (rw [h_eq_hyp_1728]; exact mul_le_mul' (mul_le_mul' p0 matrix_linear_ne_zero_lem_334) le_rfl)
      | (rw [h_le_hyp_14082]; exact mul_le_mul' (mul_le_mul' p1 core_arithmetic_exists_lem_182) le_rfl)
      | (rw [hm]; exact h13)
      | (rw [h_step_hyp_53424, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p0 core_arithmetic_exists_lem_182) le_rfl)
      | (rw [h_step_hyp_24432, mul_comm (v (a 3))]; exact mul_le_mul' (mul_le_mul' p0 matrix_linear_ne_zero_lem_334) le_rfl)
      | (rw [h_step_hyp_43526, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p1 core_arithmetic_exists_lem_182) le_rfl)
      | (rw [h_step_hyp_38624, mul_comm (v (a 3))]; exact h13)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 v a * m ^ 7 = P * Q * m ^ 7 / norm_le_lem v a ^ 2 := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hP, hQ, hN, ← min_mul_max P Q]
    field_simp
  rw [hm, mvpoly_poly_supp_mem_lem_114]
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_914 D v a ha]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 val_fld_4070))).2 (hX c.1 c.2)
  · rcases max_choice (v (a 0)) (v (a 1)) with hi | hi <;> rw [hP] at hi <;>
    rcases max_choice (v (a 2)) (v (a 3)) with hj | hj <;> rw [hQ] at hj
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 2
      rw [combinatorics_graph_eq_lem_914 D v a ha, h_eq_hyp_528, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 3
      rw [combinatorics_graph_eq_lem_914 D v a ha, h_eq_hyp_1728, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 2
      rw [combinatorics_graph_eq_lem_914 D v a ha, h_le_hyp_14082, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 3
      rw [combinatorics_graph_eq_lem_914 D v a ha, hm, ← hi, ← hj]

theorem combinatorics_graph_lt_lem_782 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (matrix_linear_le_lem_662 : v (a 0) = v (a 1)) (h_lt_hyp_2176 : v (a 0) < norm_le_lem v a) (h2 : v (a 2) = norm_le_lem v a)
    (h3 : v (a 3) = norm_le_lem v a)
    (ht : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D v a < matrix_linear_eq_of_mvpoly_poly_lem_4 v a ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D v a) :
    v (artinGaloisDef_26 D (a 2) - artinGaloisDef_26 D (a 3)) < v (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) ∧
    v (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 1)) < v (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) ∧
    v (a 0 * a 1 * (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 1)) ^ 7) <
      v (a 1 * a 3 * (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) ^ 7) ∧
    v (a 2 * a 3 * (artinGaloisDef_26 D (a 2) - artinGaloisDef_26 D (a 3)) ^ 7) <
      v (a 1 * a 3 * (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) ^ 7) := by
  have hpp := combinatorics_graph_eq_lem_914 D v a ha
  obtain ⟨N, hN⟩ : ∃ N, norm_le_lem v a = N := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, v (a 0) = s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, v (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) = B := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs3744, val_fld_2826⟩ : ∃ E, v (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 1)) = E := ⟨_, rfl⟩
  obtain ⟨E2, val_fld_1674⟩ : ∃ E, v (artinGaloisDef_26 D (a 2) - artinGaloisDef_26 D (a 3)) = E := ⟨_, rfl⟩
  rw [hN] at h_lt_hyp_2176 h2 h3 hpp
  rw [hs] at matrix_linear_le_lem_662 h_lt_hyp_2176
  have val_fld_4070 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff v).2 (ha 2)
  have hs0 : s ≠ 0 := by rw [← hs]; exact (Valuation.ne_zero_iff v).2 (ha 0)
  have h_lt_hyp_628 : 0 < N := zero_lt_iff.2 val_fld_4070
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 v a = s / N := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hs, ← matrix_linear_le_lem_662, h2, h3, max_self, max_self, min_eq_left h_lt_hyp_2176.le, hN]
  have hr1 : s / N ≤ 1 := (div_le_one₀ h_lt_hyp_628).2 h_lt_hyp_2176.le
  have witt_subspace_lt_lem_56 : pp D v a 0 1 = (s / N) ^ 2 * CoreArithmeticNs3744 ^ 7 := by
    rw [hpp, hs, ← matrix_linear_le_lem_662, val_fld_2826]; field_simp
  have h_eq_hyp_1038 : pp D v a 1 0 = pp D v a 0 1 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 1))]
  have h_le_hyp_14884 : pp D v a 2 3 = E2 ^ 7 := by
    rw [hpp, h2, h3, val_fld_1674]; field_simp
  have h_le_hyp_15220 : pp D v a 3 2 = pp D v a 2 3 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 3))]
  obtain ⟨μ, hμ⟩ : ∃ μ, max B (max CoreArithmeticNs3744 E2) = μ := ⟨_, rfl⟩
  have core_arithmetic_le_lem_3520 : B ≤ μ := hμ ▸ le_max_left _ _
  have h_le_hyp_2716 : CoreArithmeticNs3744 ≤ μ := hμ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h_le_hyp_3154 : E2 ≤ μ := hμ ▸ (le_max_right _ _).trans (le_max_right _ _)
  have h_step_hyp_34834 : v (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 2)) ≤ μ := by
    rw [show artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 2) = (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) - (artinGaloisDef_26 D (a 2) - artinGaloisDef_26 D (a 3))
      by ring]
    exact (Valuation.map_sub v _ _).trans (max_le (hB ▸ core_arithmetic_le_lem_3520) (val_fld_1674 ▸ h_le_hyp_3154))
  have h_step_hyp_2818 : v (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 3)) ≤ μ := by
    rw [show artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 3) = (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 1)) + (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (val_fld_2826 ▸ h_le_hyp_2716) (hB ▸ core_arithmetic_le_lem_3520))
  have h_step_hyp_35500 : v (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 2)) ≤ μ := by
    rw [show artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 2) = (artinGaloisDef_26 D (a 0) - artinGaloisDef_26 D (a 1)) + (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 2))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (val_fld_2826 ▸ h_le_hyp_2716) h_step_hyp_34834)
  have h_step_hyp_38740 : v (artinGaloisDef_26 D (a 1) - artinGaloisDef_26 D (a 3)) ≤ μ := hB ▸ core_arithmetic_le_lem_3520
  have cr : ∀ k l : Fin 4, v (a k) * v (a l) = s * N →
      pp D v a k l = s / N * v (artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l)) ^ 7 := by
    intro k l e
    rw [hpp, e]; field_simp
  have h_step_hyp_3552 : ∀ k l : Fin 4, v (artinGaloisDef_26 D (a k) - artinGaloisDef_26 D (a l)) ≤ μ → v (a k) * v (a l) = s * N →
      pp D v a k l ≤ max (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D v a) (s / N * μ ^ 7) := by
    intro k l z e
    rw [cr k l e]
    exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left' z 7))
  have h_step_hyp_56176 : ∀ k l : Fin 4, v (artinGaloisDef_26 D (a l) - artinGaloisDef_26 D (a k)) ≤ μ → v (a l) * v (a k) = s * N →
      pp D v a k l ≤ max (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D v a) (s / N * μ ^ 7) := by
    intro k l z e
    exact h_step_hyp_3552 k l (by rw [Valuation.map_sub_swap]; exact z) (by rw [mul_comm]; exact e)
  have h_step_hyp_17738 : v (a 0) * v (a 2) = s * N := by rw [hs, h2]
  have h_step_hyp_61866 : v (a 0) * v (a 3) = s * N := by rw [hs, h3]
  have h_eq_hyp_8098 : v (a 1) * v (a 2) = s * N := by rw [← matrix_linear_le_lem_662, h2]
  have h_step_hyp_31906 : v (a 1) * v (a 3) = s * N := by rw [← matrix_linear_le_lem_662, h3]
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D v a ≤ max (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D v a) (s / N * μ ^ 7) := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨k, l⟩ := c
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [hpp, sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero, zero_div]
         exact zero_le)
      | exact le_max_of_le_left (le_max_left _ _)
      | (rw [h_eq_hyp_1038]; exact le_max_of_le_left (le_max_left _ _))
      | exact le_max_of_le_left (le_max_right _ _)
      | (rw [h_le_hyp_15220]; exact le_max_of_le_left (le_max_right _ _))
      | exact h_step_hyp_3552 0 2 h_step_hyp_35500 h_step_hyp_17738
      | exact h_step_hyp_3552 0 3 h_step_hyp_2818 h_step_hyp_61866
      | exact h_step_hyp_3552 1 2 h_step_hyp_34834 h_eq_hyp_8098
      | exact h_step_hyp_3552 1 3 h_step_hyp_38740 h_step_hyp_31906
      | exact h_step_hyp_56176 2 0 h_step_hyp_35500 h_step_hyp_17738
      | exact h_step_hyp_56176 3 0 h_step_hyp_2818 h_step_hyp_61866
      | exact h_step_hyp_56176 2 1 h_step_hyp_34834 h_eq_hyp_8098
      | exact h_step_hyp_56176 3 1 h_step_hyp_38740 h_step_hyp_31906
  have hsq : (s / N) ^ 2 ≤ 1 := pow_le_one₀ zero_le hr1
  have h_lt_hyp_1620 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D v a < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D v a :=
    ht.trans_le (by rw [mvpoly_poly_supp_mem_lem_114]; exact mul_le_of_le_one_left zero_le hsq)
  have h_lt_hyp_2282 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D v a ≤ s / N * μ ^ 7 := by
    rcases le_max_iff.1 hep with h | h
    · exact absurd (h_lt_hyp_1620.trans_le h) (lt_irrefl _)
    · exact h
  have hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D v a < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    calc Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D v a < matrix_linear_eq_of_mvpoly_poly_lem_4 v a ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D v a := ht
      _ ≤ (s / N) ^ 2 * (s / N * μ ^ 7) := by rw [mvpoly_poly_supp_mem_lem_114]; exact mul_le_mul' le_rfl h_lt_hyp_2282
  have h23 : E2 ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← h_le_hyp_14884]; exact (le_max_right _ _).trans_lt hnn
  have h_step_hyp_50438 : (s / N) ^ 2 * CoreArithmeticNs3744 ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← witt_subspace_lt_lem_56]; exact (le_max_left _ _).trans_lt hnn
  have h_step_hyp_26924 : CoreArithmeticNs3744 ^ 7 < s / N * μ ^ 7 := lt_of_mul_lt_mul_left' h_step_hyp_50438
  have h_step_hyp_38318 : E2 ^ 7 < s / N * μ ^ 7 :=
    h23.trans_le (mul_le_of_le_one_left zero_le hsq)
  have h_lt_hyp_690 : CoreArithmeticNs3744 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (h_step_hyp_26924.trans_le (mul_le_of_le_one_left zero_le hr1))
  have h_lt_hyp_1468 : E2 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (h_step_hyp_38318.trans_le (mul_le_of_le_one_left zero_le hr1))
  have hμB : μ = B := by
    rcases le_total B (max CoreArithmeticNs3744 E2) with h | h
    · have hm : max CoreArithmeticNs3744 E2 < μ := max_lt h_lt_hyp_690 h_lt_hyp_1468
      rw [← hμ, max_eq_right h] at hm
      exact absurd hm (lt_irrefl _)
    · rw [← hμ, max_eq_left h]
  rw [hμB] at h_lt_hyp_690 h_lt_hyp_1468 h_step_hyp_38318
  refine ⟨by rw [val_fld_1674, hB]; exact h_lt_hyp_1468, by rw [val_fld_2826, hB]; exact h_lt_hyp_690, ?_, ?_⟩
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [hs, ← matrix_linear_le_lem_662, val_fld_2826, h3, hB]
    calc s * s * CoreArithmeticNs3744 ^ 7 < s * s * B ^ 7 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h_lt_hyp_690 zero_le (by norm_num))
            (zero_lt_iff.2 (mul_ne_zero hs0 hs0))
      _ ≤ s * N * B ^ 7 := mul_le_mul' (mul_le_mul' le_rfl h_lt_hyp_2176.le) le_rfl
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [val_fld_1674, h2, h3, ← matrix_linear_le_lem_662, hB]
    calc N * N * E2 ^ 7 < N * N * (s / N * B ^ 7) :=
          mul_lt_mul_of_pos_left h_step_hyp_38318 (zero_lt_iff.2 (mul_ne_zero val_fld_4070 val_fld_4070))
      _ = s * N * B ^ 7 := by field_simp

theorem combinatorics_graph_eq_lem_5168 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4))
    (ht : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 (u ∘ σ) ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ σ))
    (hx : IsCombinatoricsGraphPropPred26 K S.polynomial_rings_lt_lem_158 u σ) (d : S.Dir) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) (u ∘ σ) = matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (u ∘ σ) * S.w d (artinGaloisDef_26 D (u (σ 1) / u (σ 3))) ^ 7 := by
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => h_exists_hyp_20.ne (σ k)
  obtain ⟨h2, h3, -⟩ := combinatorics_graph_eq_lem_674 D u h_exists_hyp_20 S.polynomial_rings_lt_lem_158 σ hx
  obtain ⟨matrix_linear_le_lem_662, h_lt_hyp_2176, -⟩ := hx
  have hn : norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_2446 S.polynomial_rings_lt_lem_158 u σ
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := combinatorics_graph_lt_lem_782 D S.polynomial_rings_lt_lem_158 (u ∘ σ) ha matrix_linear_le_lem_662
    (by rw [hn]; exact h_lt_hyp_2176) (by rw [hn]; exact h2) (by rw [hn]; exact h3) ht
  rw [combinatorics_graph_eq_lem_1386 D (h_exists_hyp_20.ne (σ 1)) (h_exists_hyp_20.ne (σ 3))]
  exact combinatorics_graph_prop_lem_1028 D (S.w d) (u ∘ σ) ha (combinatorics_graph_lt_lem_84 S d c1) (combinatorics_graph_lt_lem_84 S d c2)
    (combinatorics_graph_lt_lem_84 S d matrix_linear_eq_lem_12938) (combinatorics_graph_lt_lem_84 S d combinatoricsGraphDef_634)

end CombinatoricsGraphNs534


theorem CombinatoricsGraphNs534 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (x : C.V) (hx : IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ) :
    ∀ d, IsPolynomialRingsIffPred48 ((C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0 := by
  have hu : ∀ k, u k ≠ 0 := h_exists_hyp_20.ne
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => h_exists_hyp_20.ne (σ k)
  have ht : ∀ y : C.V, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S y).polynomial_rings_lt_lem_158 (u ∘ σ) <
      matrix_linear_eq_of_mvpoly_poly_lem_4 (C.S y).polynomial_rings_lt_lem_158 (u ∘ σ) ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 (u ∘ σ) := fun y => by
    obtain ⟨q0, hq, hl⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 y
    exact CombinatoricsGraphNs534.combinatorics_graph_lt_lem_748 hG u h_exists_hyp_20 (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 q0
      (by simpa using (C.S y).small) (C.S y).matrix_linear_eq_lem_1908 hq hl σ (hz y)
  choose g hg0 matrix_linear_mem_lem_2216 using fun y => CombinatoricsGraphNs534.combinatorics_graph_exists_lem_60 (C.S y) (u ∘ σ) ha (ht y)
  have key : ∀ (w : Valuation F Γ) (i j : Fin 4), CombinatoricsGraphNs534.CoreArithmeticNs156 D w (u ∘ σ) i j →
      matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ σ) / Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) = w ((artinGaloisDef_26 D ((u ∘ σ) i / (u ∘ σ) j) ^ 7)⁻¹) := by
    intro w i j h
    rw [CombinatoricsGraphNs534.combinatorics_graph_eq_lem_1592 D w (u ∘ σ) ha i j h, map_inv₀, map_pow,
      div_mul_eq_div_div, div_self (CombinatoricsGraphNs534.combinatorics_graph_ne_zero_lem_298 w _ ha), one_div]
  let val : (Σ y, (C.S y).Dir) → Γ := fun e =>
    matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S e.1).w e.2) (u ∘ σ) / Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S e.1).w e.2) (u ∘ σ)
  have h_ne_zero_hyp_1506 : ∀ y, (g y ^ 7)⁻¹ ≠ 0 := fun y => inv_ne_zero (pow_ne_zero _ (hg0 y))
  have zmodDef_48 : ∀ y d, val ⟨y, d⟩ = (C.S y).w d ((g y ^ 7)⁻¹) := by
    intro y d
    obtain ⟨i, j, hc, he⟩ := matrix_linear_mem_lem_2216 y d
    show matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S y).w d) (u ∘ σ) / Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) (u ∘ σ) = _
    rw [key _ i j hc, map_inv₀, map_pow, he, map_inv₀, map_pow]
  have h1 : ∀ y d, val ⟨y, d⟩ ≠ 0 → (fun _ : ℝ => True) (matrixLinearDef_900 (val ⟨y, d⟩)) →
      (∀ d', val ⟨y, d'⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨y, d'⟩) = matrixLinearDef_900 (val ⟨y, d⟩)) ∧
      ((∀ d', 0 ≤ IsPolynomialRingsIffPred48 (val ⟨y, d'⟩)) → ∀ d', IsPolynomialRingsIffPred48 (val ⟨y, d'⟩) = 0) := by
    intro y d _ _
    refine ⟨fun d' => ⟨?_, ?_⟩, fun hpos d' => ?_⟩
    · rw [zmodDef_48]; exact (Valuation.ne_zero_iff _).2 (h_ne_zero_hyp_1506 y)
    · rw [zmodDef_48, zmodDef_48, (C.S y).size, (C.S y).size]
    · rw [zmodDef_48]
      exact CombinatoricsGraphNs534.combinatorics_graph_eq_zero_of_supp_sum_lem (f := fun d'' => IsPolynomialRingsIffPred48 ((C.S y).w d'' ((g y ^ 7)⁻¹)))
        ((C.S y).fin _) (fun d'' => by have := hpos d''; rwa [zmodDef_48] at this)
        (le_of_eq ((C.S y).sum _)) d'
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      matrixLinearDef_900 (val e') = matrixLinearDef_900 (val e) - l * IsPolynomialRingsIffPred48 (val e) := by
    intro e e' he _
    obtain ⟨i, j, hc, he1⟩ := matrix_linear_mem_lem_2216 e.1 e.2
    have hom : artinGaloisDef_26 D (u (σ i) / u (σ j)) ≠ 0 := by
      intro h0
      apply hg0 e.1
      rw [← Valuation.zero_iff ((C.S e.1).w e.2), ← he1]
      show (C.S e.1).w e.2 (artinGaloisDef_26 D (u (σ i) / u (σ j))) = 0
      rw [h0, Valuation.map_zero]
    have hc' := CombinatoricsGraphNs534.combinatorics_graph_prop_lem_1606 u hu C σ he i j hc hom
    have abs_ne_zero_lem_124 : val e = (C.S e.1).w e.2 ((artinGaloisDef_26 D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc
    have ve' : val e' = (C.S e'.1).w e'.2 ((artinGaloisDef_26 D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc'
    obtain ⟨-, -, l, hl, hT'⟩ := C.edge e e' he
    have hlg := (hT' _ (CombinatoricsGraphNs534.combinatorics_graph_mem_lem_300 D u (σ i) (σ j) _ _)).2.1
    have n1 : (C.S e.1).w e.2 (artinGaloisDef_26 D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    have polynomial_rings_not_lem_24 : (C.S e'.1).w e'.2 (artinGaloisDef_26 D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    refine ⟨by rw [ve']; exact (Valuation.ne_zero_iff _).2 (inv_ne_zero (pow_ne_zero _ hom)), l, hl, ?_⟩
    rw [abs_ne_zero_lem_124, ve', map_inv₀, map_inv₀, map_pow, map_pow, CombinatoricsGraphNs534.combinatorics_graph_eq_lem_3772 (pow_ne_zero _ n1),
      CombinatoricsGraphNs534.combinatorics_graph_eq_lem_3772 (pow_ne_zero _ polynomial_rings_not_lem_24), CombinatoricsGraphNs534.combinatorics_graph_eq_lem_4160 (pow_ne_zero _ n1),
      CombinatoricsGraphNs534.abs_ne_zero_lem_96 n1, CombinatoricsGraphNs534.abs_ne_zero_lem_96 polynomial_rings_not_lem_24, CombinatoricsGraphNs534.abs_ne_zero_lem_208 n1, hlg]
    push_cast; ring
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (val e) := by
    intro e
    by_cases hE : ∃ e', C.Edge e e'
    · exact .inl hE
    · exact .inr (CombinatoricsGraphNs534.combinatorics_graph_prop_lem_1266 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT σ e.1 e.2 hE
        (CombinatoricsGraphNs534.combinatorics_graph_prop_lem_1406 hG K F D u h_exists_hyp_20 B C hT e.1 e.2)
        (CombinatoricsGraphNs534.combinatorics_graph_lt_lem_44 (C.S e.1) u σ (hz e.1) e.2))
  obtain ⟨d0⟩ := CombinatoricsGraphNs534.combinatorics_graph_nonempty_lem_12 C h_exists_hyp_20 hB x
  obtain ⟨Y, h_mem_hyp_2608, h_step_hyp_44126, hY⟩ := CombinatoricsGraphNs534.combinatorics_graph_prop_lem_116 C val (fun _ => True) (fun _ _ _ _ => trivial)
    h1 h2 h3 (e0 := ⟨x, d0⟩) (by rw [zmodDef_48]; exact (Valuation.ne_zero_iff _).2 (h_ne_zero_hyp_1506 x)) trivial
  intro d
  have hH := CombinatoricsGraphNs534.combinatorics_graph_eq_lem_5168 (C.S x) u h_exists_hyp_20 σ (ht x) hx d
  have h_eq_hyp_6104 : val ⟨x, d⟩ = ((C.S x).w d (artinGaloisDef_26 D (u (σ 1) / u (σ 3))) ^ 7)⁻¹ := by
    show matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) (u ∘ σ) / Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S x).w d) (u ∘ σ) = _
    rw [hH, div_mul_eq_div_div, div_self (CombinatoricsGraphNs534.combinatorics_graph_ne_zero_lem_298 _ _ ha), one_div]
  have h_le_hyp_1582 := hY ⟨x, d⟩
  rw [h_eq_hyp_6104] at h_le_hyp_1582
  have ho : (C.S x).w d (artinGaloisDef_26 D (u (σ 1) / u (σ 3))) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), inv_zero] at h_le_hyp_1582; exact h_mem_hyp_2608 h_le_hyp_1582.symm
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 ((C.S x).w d (artinGaloisDef_26 D (u (σ 1) / u (σ 3)))) = 0 := by
    have := congrArg IsPolynomialRingsIffPred48 h_le_hyp_1582
    rw [h_step_hyp_44126, CombinatoricsGraphNs534.combinatorics_graph_eq_lem_4160 (pow_ne_zero _ ho), CombinatoricsGraphNs534.abs_ne_zero_lem_208 ho] at this
    omega
  have h_step_hyp_9938 : (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (h_exists_hyp_20.off _ _ (σ.injective.ne (by decide))) (h_exists_hyp_20.ne _))
  have hA := combinatorics_graph_prop_lem_1052 hG K F D u h_exists_hyp_20 B C hT σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx d
  rw [Valuation.map_mul, map_pow, map_pow, artin_galois_ne_zero_lem_252 (pow_ne_zero _ ho) (pow_ne_zero _ h_step_hyp_9938),
    CombinatoricsGraphNs534.abs_ne_zero_lem_208 ho, CombinatoricsGraphNs534.abs_ne_zero_lem_208 h_step_hyp_9938, matrix_linear_eq_lem_1488] at hA
  omega

theorem combinatorics_graph_eq_lem_376 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (σ : Perm (Fin 4))
    (hx : IsCombinatoricsGraphPropPred26 K S.polynomial_rings_lt_lem_158 u σ) (matrixLinearDef_800 : K)
    (hka : S.polynomial_rings_lt_lem_158 ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1) < 1) (d : S.Dir) :
    IsPolynomialRingsIffPred48 (S.w d (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1)) = IsPolynomialRingsIffPred48 (S.w d (u (σ 1) / u (σ 3))) := by
  obtain ⟨hg1, -⟩ := combinatorics_graph_lt_lem_466 D u h_exists_hyp_20 S.polynomial_rings_lt_lem_158 σ hx matrixLinearDef_800 hka
  have h_ne_zero_hyp_1732 : matrixLinearDef_800 ≠ 0 := by
    rintro rfl
    rw [RingHom.map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have core_arithmetic_exists_lem_758 : algebraMap K F matrixLinearDef_800 ≠ 0 := (_root_.map_ne_zero _).2 h_ne_zero_hyp_1732
  have hu3 : u (σ 3) ≠ 0 := h_exists_hyp_20.ne (σ 3)
  have hu0 : u (σ 0) ≠ 0 := h_exists_hyp_20.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := h_exists_hyp_20.ne (σ 1)
  have h1 : S.polynomial_rings_lt_lem_158 (u (σ 1) / (algebraMap K F matrixLinearDef_800 * u (σ 3))) = 1 := by
    rw [map_div₀] at hg1 ⊢; rw [← hx.1]; exact hg1
  have e : u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1 =
      -(u (σ 1) / (algebraMap K F matrixLinearDef_800 * u (σ 3))) +
        ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1) := by
    field_simp; ring
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1) <
      S.w d (-(u (σ 1) / (algebraMap K F matrixLinearDef_800 * u (σ 3)))) := by
    refine combinatorics_graph_lt_lem_84 S d ?_
    rw [Valuation.map_neg, h1]; exact hka
  have e2 : u (σ 1) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) =
      u (σ 1) / u (σ 3) * algebraMap K F matrixLinearDef_800⁻¹ := by
    rw [map_inv₀]; field_simp
  have hn1 : S.w d (u (σ 1) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero hu1 hu3)
  have hn2 : S.w d (algebraMap K F matrixLinearDef_800⁻¹) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (inv_ne_zero h_ne_zero_hyp_1732))
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg, e2, Valuation.map_mul,
    artin_galois_ne_zero_lem_252 hn1 hn2, S.const, add_zero]

theorem combinatorics_graph_eq_lem_2474 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (σ : Perm (Fin 4))
    (hx : IsCombinatoricsGraphPropPred26 K S.polynomial_rings_lt_lem_158 u σ) (d : S.Dir) :
    IsPolynomialRingsIffPred48 (S.w d (u (σ 0) / u (σ 2))) = IsPolynomialRingsIffPred48 (S.w d (u (σ 0) / u (σ 3))) := by
  obtain ⟨h2, h3, matrix_linear_le_lem_662⟩ := combinatorics_graph_eq_lem_674 D u h_exists_hyp_20 S.polynomial_rings_lt_lem_158 σ hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_exists_hyp_20.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  have polynomial_rings_not_lem_24 : u (σ 2) ≠ 0 := h_exists_hyp_20.ne _
  have convexMeasureDef_106 : u (σ 3) ≠ 0 := h_exists_hyp_20.ne _
  have e : u (σ 2) / u (σ 3) = -1 + -((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    field_simp
    linear_combination hs
  have h_eq_hyp_2556 : S.polynomial_rings_lt_lem_158 (-((u (σ 0) + u (σ 1)) / u (σ 3))) < S.polynomial_rings_lt_lem_158 (-1) := by
    rw [Valuation.map_neg, Valuation.map_neg, Valuation.map_one, map_div₀, matrix_linear_le_lem_662, h3]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 convexMeasureDef_106) |>.trans_eq h3)).2 hx.2.1
  have hw : S.w d (u (σ 2) / u (σ 3)) = 1 := by
    rw [e, Valuation.map_add_eq_of_lt_left _ (combinatorics_graph_lt_lem_84 S d h_eq_hyp_2556), Valuation.map_neg,
      Valuation.map_one]
  have e2 : u (σ 0) / u (σ 2) = u (σ 0) / u (σ 3) / (u (σ 2) / u (σ 3)) := by
    field_simp
  rw [e2, map_div₀, hw, div_one]

theorem combinatorics_graph_eq_lem_2794 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (σ : Perm (Fin 4)) (matrixLinearDef_800 : K)
    (hka : S.polynomial_rings_lt_lem_158 ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1) < 1) (d : S.Dir) :
    IsPolynomialRingsIffPred48 (S.w d (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)))) = IsPolynomialRingsIffPred48 (S.w d (u (σ 0) / u (σ 3))) := by
  have h_ne_zero_hyp_1732 : matrixLinearDef_800 ≠ 0 := by
    rintro rfl
    rw [(algebraMap K F).map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have hk : algebraMap K F matrixLinearDef_800 ≠ 0 := (_root_.map_ne_zero _).2 h_ne_zero_hyp_1732
  by_cases h0 : u (σ 0) = 0
  · simp [h0]
  by_cases h3 : u (σ 3) = 0
  · simp [h3]
  have e : u (σ 0) / u (σ 3) = u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) * algebraMap K F matrixLinearDef_800 := by
    field_simp
  rw [e, Valuation.map_mul, artin_galois_ne_zero_lem_252, S.const d matrixLinearDef_800, add_zero]
  · exact (Valuation.ne_zero_iff _).2 (div_ne_zero h0 (mul_ne_zero hk h3))
  · exact (Valuation.ne_zero_iff _).2 hk

theorem combinatorics_graph_eq_lem_3108 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (w (a / b)) = IsPolynomialRingsIffPred48 (w a) - IsPolynomialRingsIffPred48 (w b) := by
  have h := artin_galois_ne_zero_lem_252 ((Valuation.ne_zero_iff w).2 (div_ne_zero ha hb))
    ((Valuation.ne_zero_iff w).2 hb)
  rw [← Valuation.map_mul, div_mul_cancel₀ _ hb] at h
  omega

theorem combinatorics_graph_eq_zero_lem_134 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) :
    u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
  have h := h_exists_hyp_20.eq
  rw [← Equiv.sum_comp σ] at h
  simpa [Fin.sum_univ_four] using h

theorem combinatorics_graph_prop_lem_142 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans h_exists_hyp_20.eq
  ne i := h_exists_hyp_20.ne (σ i)
  off i j h := h_exists_hyp_20.off (σ i) (σ j) (σ.injective.ne h)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := h_exists_hyp_20.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_le_lem_658 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  refine Finset.sup_le fun c _ => ?_
  have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
    (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
  simpa [combinatorics_graph_eq_lem_2434] using h

theorem combinatorics_graph_prop_lem_388 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (S : CoreArithmeticNs212 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hl : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u) (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u)
    (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u (σ 0)) ≤ S.polynomial_rings_lt_lem_158 (u (σ 1)))
    (hs : S.polynomial_rings_lt_lem_158 (u (σ 0) + u (σ 1)) = S.polynomial_rings_lt_lem_158 (u (σ 1))) :
    S.polynomial_rings_lt_lem_158 (u (σ 0) + u (σ 1)) < S.polynomial_rings_lt_lem_158 (u (σ 3)) := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_step_hyp_36098 := combinatorics_graph_prop_lem_142 h_exists_hyp_20 σ
  have hR := (hG.1.2.1 K F D u h_exists_hyp_20 S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 hf).2.1 σ
  have h_step_hyp_22640 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) := by
    intro τ E hE
    rw [hR]
    exact hl (σ * τ) E hE
  have hT := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_step_hyp_36098 S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 hf h_step_hyp_22640
    (lt_of_lt_of_le hz (combinatorics_graph_le_lem_658 D S.polynomial_rings_lt_lem_158 u σ))
  have h_step_hyp_47996 : ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (u ∘ σ) := fun h => by
    have h' := h.2.1
    simp only [Function.comp_apply] at h'
    rw [hs] at h'
    exact lt_irrefl _ h'
  have mvpoly_poly_supp_mem_lem_114 := (hT.2.1 h_step_hyp_47996).1
  unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4 at mvpoly_poly_supp_mem_lem_114
  simp only [Function.comp_apply, combinatorics_graph_eq_lem_2446] at mvpoly_poly_supp_mem_lem_114
  have hN : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 u := lt_of_lt_of_le ((Valuation.pos_iff _).2 (h_exists_hyp_20.ne (σ 1)))
    (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ _))
  rw [div_lt_one₀ hN] at mvpoly_poly_supp_mem_lem_114
  have hsum := combinatorics_graph_eq_zero_lem_134 h_exists_hyp_20 σ
  have e2 : u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) := by linear_combination hsum
  have h_sum_mem_hyp_66 : u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) := by linear_combination hsum
  by_contra IsSumExistsPred28
  push_neg at IsSumExistsPred28
  have a3 : S.polynomial_rings_lt_lem_158 (u (σ 3)) ≤ S.polynomial_rings_lt_lem_158 (u (σ 1)) := hs ▸ IsSumExistsPred28
  have a2 : S.polynomial_rings_lt_lem_158 (u (σ 2)) ≤ S.polynomial_rings_lt_lem_158 (u (σ 1)) := by
    rw [e2]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg, hs]) a3
  have core_arithmetic_eq_lem_7230 : ∀ j, S.polynomial_rings_lt_lem_158 (u (σ j)) ≤ S.polynomial_rings_lt_lem_158 (u (σ 1)) := by
    intro j
    fin_cases j
    · exact matrix_linear_le_lem_662
    · exact le_rfl
    · exact a2
    · exact a3
  have h_abs_le_hyp_192 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≤ S.polynomial_rings_lt_lem_158 (u (σ 1)) := Finset.sup_le fun i _ => by
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact core_arithmetic_eq_lem_7230 j
  rw [max_eq_right matrix_linear_le_lem_662, min_lt_iff] at mvpoly_poly_supp_mem_lem_114
  rcases mvpoly_poly_supp_mem_lem_114 with h | h
  · exact lt_irrefl _ (lt_of_lt_of_le h h_abs_le_hyp_192)
  · have h' : S.polynomial_rings_lt_lem_158 (u (σ 2) + u (σ 3)) < S.polynomial_rings_lt_lem_158 (u (σ 1)) :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (lt_of_lt_of_le h h_abs_le_hyp_192)
    rw [h_sum_mem_hyp_66, Valuation.map_neg, hs] at h'
    exact lt_irrefl _ h'

theorem combinatorics_graph_lt_lem_820 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (S : CoreArithmeticNs212 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hl : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u) (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u)
    (h : S.polynomial_rings_lt_lem_158 (u (σ 0)) < S.polynomial_rings_lt_lem_158 (u (σ 1))) (d : S.Dir) :
    S.w d (u (σ 0)) < S.w d (u (σ 1)) ∧ S.w d (u (σ 0) + u (σ 1)) < S.w d (u (σ 3)) :=
  ⟨combinatorics_graph_lt_lem_84 S d h, combinatorics_graph_lt_lem_84 S d (combinatorics_graph_prop_lem_388 hG K F D u h_exists_hyp_20 S σ q0 hf hl hz h.le
    (Valuation.map_add_eq_of_lt_right _ h))⟩

theorem combinatorics_graph_prop_lem_168 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (S : CoreArithmeticNs212 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hl : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u) (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u)
    (heq : S.polynomial_rings_lt_lem_158 (u (σ 0)) = S.polynomial_rings_lt_lem_158 (u (σ 1))) (e : S.Dir)
    (he : S.w e (u (σ 0)) < S.w e (u (σ 1))) : IsCombinatoricsGraphPropPred26 K S.polynomial_rings_lt_lem_158 u σ := by
  have h1 := h_exists_hyp_20.ne (σ 1)
  have hg1 : S.polynomial_rings_lt_lem_158 (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 h1)]
  have IsSumExistsPred28 : S.w e (u (σ 0) / u (σ 1)) < 1 := by
    rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 h1)]
    exact he
  have hnc : ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
    intro c hc
    have h_step_hyp_8830 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 := by
      have h' := Valuation.map_eq_of_sub_lt S.polynomial_rings_lt_lem_158 (show S.polynomial_rings_lt_lem_158 (algebraMap K F c - u (σ 0) / u (σ 1)) <
        S.polynomial_rings_lt_lem_158 (u (σ 0) / u (σ 1)) by rw [Valuation.map_sub_swap, hg1]; exact hc)
      rw [h', hg1]
    have hc0 : algebraMap K F c ≠ 0 := fun z => by
      rw [z, Valuation.map_zero] at h_step_hyp_8830
      exact zero_ne_one h_step_hyp_8830
    have artin_galois_eq_lem_7246 : S.w e (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
      have h' := combinatorics_graph_lt_lem_84 S e (show S.polynomial_rings_lt_lem_158 (u (σ 0) / u (σ 1) - algebraMap K F c) < S.polynomial_rings_lt_lem_158 1 by
        rw [Valuation.map_one]; exact hc)
      rwa [Valuation.map_one] at h'
    have hlt : S.w e (algebraMap K F c) < 1 := by
      have h' : algebraMap K F c = u (σ 0) / u (σ 1) - (u (σ 0) / u (σ 1) - algebraMap K F c) := by
        ring
      rw [h']
      exact Valuation.map_sub_lt _ IsSumExistsPred28 artin_galois_eq_lem_7246
    have matrix_linear_le_lem_796 : S.w e (algebraMap K F c) = 1 :=
      combinatorics_graph_iff_lem_46 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero
      (by rw [S.size, h_step_hyp_8830]) (by rw [S.const, norm_eventually_lem_12])
    exact ne_of_lt hlt matrix_linear_le_lem_796
  have hsum : S.polynomial_rings_lt_lem_158 (u (σ 0) + u (σ 1)) = S.polynomial_rings_lt_lem_158 (u (σ 1)) := by
    have e1 : u (σ 0) + u (σ 1) = (u (σ 0) / u (σ 1) + 1) * u (σ 1) := by field_simp
    rw [e1, Valuation.map_mul]
    have h' : S.polynomial_rings_lt_lem_158 (u (σ 0) / u (σ 1) + 1) = 1 := by
      apply le_antisymm
      · exact Valuation.map_add_le _ hg1.le (by rw [Valuation.map_one])
      · by_contra hlt
        push_neg at hlt
        apply hnc (-1)
        simpa [sub_eq_add_neg] using hlt
    rw [h', one_mul]
  have hlt := combinatorics_graph_prop_lem_388 hG K F D u h_exists_hyp_20 S σ q0 hf hl hz heq.le hsum
  refine ⟨heq, ?_, hnc⟩
  rw [heq, ← hsum]
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ _))

theorem combinatorics_graph_prop_lem_1516 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (x : C.V) (hx : IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ) (d : (C.S x).Dir)
    (hpos : 0 < IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / u (σ 3)))) :
    (C.S x).w d (u (σ 0)) < (C.S x).w d (u (σ 1)) ∧
      (C.S x).w d (u (σ 0) + u (σ 1)) < (C.S x).w d (u (σ 3)) := by
  obtain ⟨-, h_step_hyp_31410, hbe⟩ := combinatorics_graph_eq_lem_674 D u h_exists_hyp_20 (C.S x).polynomial_rings_lt_lem_158 σ hx
  have h_step_hyp_48964 := CombinatoricsGraphNs534 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx d
  have h3 := h_exists_hyp_20.ne (σ 3)
  have hs0 : u (σ 0) + u (σ 1) ≠ 0 := h_exists_hyp_20.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  refine ⟨?_, combinatorics_graph_lt_lem_84 (C.S x) d (by rw [hbe, h_step_hyp_31410]; exact hx.2.1)⟩
  have hw0 : (C.S x).polynomial_rings_lt_lem_158 (u (σ 0) / u (σ 3)) = (C.S x).polynomial_rings_lt_lem_158 ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [map_div₀, map_div₀, hbe]
  have hab : (C.S x).w d (u (σ 0) / u (σ 3)) < (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [combinatorics_graph_iff_lem_280 ((Valuation.ne_zero_iff _).2 (div_ne_zero (h_exists_hyp_20.ne _) h3))
      ((Valuation.ne_zero_iff _).2 (div_ne_zero hs0 h3))]
    exact Or.inr ⟨by rw [(C.S x).size, (C.S x).size, hw0], by rw [h_step_hyp_48964]; exact hpos⟩
  rw [map_div₀, map_div₀, div_lt_div_iff_of_pos_right ((Valuation.pos_iff _).2 h3)] at hab
  have e1 : (C.S x).w d (u (σ 1)) = (C.S x).w d (u (σ 0) + u (σ 1)) := by
    have h' := Valuation.map_sub_eq_of_lt_left _ hab
    rwa [add_sub_cancel_left] at h'
  rw [e1]
  exact hab

theorem combinatorics_graph_prop_lem_1256 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (B : Set F) (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (x : C.V) (artin_galois_exists_of_submodule_matrix_lem : ∀ y, IsCombinatoricsGraphPropPred26 K (C.S y).polynomial_rings_lt_lem_158 u σ → C.height x ≤ C.height y) (y z : C.V)
    (f : (C.S y).Dir) (e' : (C.S z).Dir) (hE : C.Edge ⟨y, f⟩ ⟨z, e'⟩)
    (hzy : C.height z < C.height y) (hyx : C.height y ≤ C.height x)
    (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1))) :
    (C.S z).polynomial_rings_lt_lem_158 (u (σ 0)) < (C.S z).polynomial_rings_lt_lem_158 (u (σ 1)) := by
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ hE
  have ht := (t _ (combinatorics_graph_mem_lem_30 D u h_exists_hyp_20.ne (σ 1) (σ 0) ((C.S y).δ f) (C.q y f))).2.2
  have p0 := h_exists_hyp_20.ne (σ 0)
  have matrix_linear_eq_lem_13028 : (C.S z).w e' (u (σ 0)) < (C.S z).w e' (u (σ 1)) := by
    by_contra hn
    push_neg at hn
    have h' : (C.S z).w e' (u (σ 1) / u (σ 0)) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)]
      exact hn
    have h'' := ht.2 h'
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)] at h''
    exact absurd h1 (not_lt.2 h'')
  rcases lt_trichotomy ((C.S z).polynomial_rings_lt_lem_158 (u (σ 0))) ((C.S z).polynomial_rings_lt_lem_158 (u (σ 1))) with h | h | h
  · exact h
  · exfalso
    obtain ⟨q0, hf, hl⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 z
    have hb := combinatorics_graph_prop_lem_168 hG K F D u h_exists_hyp_20 (C.S z) σ q0 hf hl (hz z) h e' matrix_linear_eq_lem_13028
    have := artin_galois_exists_of_submodule_matrix_lem z hb
    omega
  · exact absurd matrix_linear_eq_lem_13028 (not_lt.2 (combinatorics_graph_lt_lem_84 (C.S z) e' h).le)

theorem combinatorics_graph_prop_lem_134 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (k : Fin 4 → ℕ) (log_height_le_lem_26 : ArtinGaloisNs28 u C k) (σ : Perm (Fin 4))
    (y : C.V) (f : (C.S y).Dir) (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1)))
    (h2 : (C.S y).w f (u (σ 0) + u (σ 1)) < (C.S y).w f (u (σ 3)))
    (IsTensorLiouvillePropPred10 : ¬ ∃ e', C.Edge ⟨y, f⟩ e') :
    (k (σ 0) : ℤ) ∣ IsPolynomialRingsIffPred48 ((C.S y).w f (u (σ 0) / u (σ 3))) := by
  rw [combinatorics_graph_eq_lem_3108 _ (h_exists_hyp_20.ne _) (h_exists_hyp_20.ne _)]
  rcases (C.kinds y f).resolve_left IsTensorLiouvillePropPred10 with hF | hE
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, IsPolynomialRingsIffPred48 ((C.S y).w f (u i)) = 0 := by
      intro i
      have hm : u i ∈ B := hB (Or.inl ⟨i, rfl⟩)
      have a := (hR' _ (hR _ hm).1).2.2.2
      have b := (hR' _ (hR _ hm).2).2.2.2
      have c := artin_galois_ne_zero_lem_252 ((Valuation.ne_zero_iff ((C.S y).w f)).2 (h_exists_hyp_20.ne i))
        ((Valuation.ne_zero_iff ((C.S y).w f)).2 (inv_ne_zero (h_exists_hyp_20.ne i)))
      rw [← Valuation.map_mul, mul_inv_cancel₀ (h_exists_hyp_20.ne i), Valuation.map_one, norm_eventually_lem_12] at c
      omega
    rw [h0, h0]
    simp
  · have hd := log_height_le_lem_26 y f hE (σ 0)
    have e1 : (C.S y).w f (u (σ 0) + u (σ 1)) = (C.S y).w f (u (σ 1)) :=
      Valuation.map_add_eq_of_lt_right _ h1
    have a1 : (C.S y).w f (u (σ 1)) < (C.S y).w f (u (σ 3)) := lt_of_eq_of_lt e1.symm h2
    have a2 : (C.S y).w f (u (σ 2)) ≤ (C.S y).w f (u (σ 3)) := by
      rw [show u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) by
        linear_combination combinatorics_graph_eq_zero_lem_134 h_exists_hyp_20 σ]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2.le) le_rfl
    have core_arithmetic_eq_lem_7230 : ∀ j, (C.S y).w f (u (σ j)) ≤ (C.S y).w f (u (σ 3)) := by
      intro j
      fin_cases j
      · exact (h1.trans a1).le
      · exact a1.le
      · exact a2
      · exact le_rfl
    have hN : norm_le_lem ((C.S y).w f) u = (C.S y).w f (u (σ 3)) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => (C.S y).w f (u i)) (Finset.mem_univ _))
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact core_arithmetic_eq_lem_7230 j
    unfold Arithmetic2.LevelSeven.nat_deg_exists_lem at hd
    rw [hN] at hd
    exact hd

theorem combinatorics_graph_prop_lem_96 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_le_lem_26 : ArtinGaloisNs28 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (x : C.V) (hx : IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ y, IsCombinatoricsGraphPropPred26 K (C.S y).polynomial_rings_lt_lem_158 u σ → C.height x ≤ C.height y) (matrixLinearDef_800 : K)
    (hka : (C.S x).polynomial_rings_lt_lem_158 ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.IsSumPrimeExistsPred2 x)
    (hpos : 0 < IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : Below C x d e)
    (IsTensorLiouvillePropPred10 : ¬ ∃ e', C.Edge e e') :
    (k (σ 0) : ℤ) ∣ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) := by
  have key : ∀ e, Below C x d e → ((C.S e.1).w e.2 (u (σ 0)) < (C.S e.1).w e.2 (u (σ 1)) ∧
      (C.S e.1).w e.2 (u (σ 0) + u (σ 1)) < (C.S e.1).w e.2 (u (σ 3))) ∧
      C.height e.1 ≤ C.height x := by
    intro e he
    induction he with
    | refl =>
      exact ⟨combinatorics_graph_prop_lem_1516 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx d hpos, le_rfl⟩
    | @tail b c _ hr ih =>
      obtain ⟨⟨z, e'⟩, hE, hlt, hc⟩ := hr
      obtain ⟨y, f⟩ := b
      obtain ⟨z', g⟩ := c
      obtain rfl : z = z' := hc.symm
      obtain ⟨⟨h1, -⟩, hyx⟩ := ih
      have core_arithmetic_eq_lem_15176 := combinatorics_graph_prop_lem_1256 hG K F D u h_exists_hyp_20 B C σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x artin_galois_exists_of_submodule_matrix_lem y z f e' hE hlt hyx h1
      obtain ⟨q0, hf, hl⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 z
      exact ⟨combinatorics_graph_lt_lem_820 hG K F D u h_exists_hyp_20 (C.S z) σ q0 hf hl (hz z) core_arithmetic_eq_lem_15176 g,
        (lt_of_lt_of_le hlt hyx).le⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := key e he
  obtain ⟨y, f⟩ := e
  exact combinatorics_graph_prop_lem_134 D u h_exists_hyp_20 B hB C k log_height_le_lem_26 σ y f h1 h2 IsTensorLiouvillePropPred10

theorem combinatorics_graph_eq_lem_96 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_2230 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div],
    combinatorics_graph_eq_lem_96 D _ (div_ne_zero (hu i) (hu j)),
    show u j * u i * (-artinGaloisDef_26 D (u i / u j)) ^ 7 = -(u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem combinatorics_graph_eq_lem_1882 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ ((σ * swap 0 1 : Perm (Fin 4)) : Fin 4 → Fin 4)) =
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) := by
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
  rw [combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434]
  have h0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have h1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have h2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp only [Perm.coe_mul, Function.comp_apply, h0, h1, h2, h3]
  rw [combinatorics_graph_eq_lem_2230 D w u hu (σ 1) (σ 0)]

theorem combinatorics_graph_prop_lem_1148 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hx : IsCombinatoricsGraphPropPred26 K w u σ) :
    IsCombinatoricsGraphPropPred26 K w u (σ * swap 0 1) := by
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
  have h_step_hyp_22396 : w (algebraMap K F c) = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := u (σ 1) / u (σ 0)) (by
      rw [Valuation.map_sub_swap, hr']; exact hc), hr']
  have ac : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at h_step_hyp_22396; exact zero_ne_one h_step_hyp_22396
  apply h3 c⁻¹
  have key : u (σ 0) / u (σ 1) - algebraMap K F c⁻¹ =
      -(u (σ 0) / u (σ 1) * (algebraMap K F c)⁻¹ *
        (u (σ 1) / u (σ 0) - algebraMap K F c)) := by
    rw [map_inv₀]; field_simp; ring
  rw [key, Valuation.map_neg, map_mul, map_mul, hr, map_inv₀, h_step_hyp_22396]
  simpa using hc

theorem combinatorics_graph_prop_lem_1100 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_le_lem_26 : ArtinGaloisNs28 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (x : C.V) (hx : IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ y, IsCombinatoricsGraphPropPred26 K (C.S y).polynomial_rings_lt_lem_158 u σ → C.height x ≤ C.height y) (matrixLinearDef_800 : K)
    (hka : (C.S x).polynomial_rings_lt_lem_158 ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.IsSumPrimeExistsPred2 x)
    (hpos : 0 < IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 1) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : Below C x d e)
    (IsTensorLiouvillePropPred10 : ¬ ∃ e', C.Edge e e') :
    (k (σ 1) : ℤ) ∣ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (u (σ 1) / u (σ 3))) := by
  have hu : ∀ i, u i ≠ 0 := h_exists_hyp_20.ne
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  have matrix_linear_eq_lem_9940 : (σ * swap 0 1 : Perm (Fin 4)) 3 = σ 3 := by
    simp only [Perm.mul_apply]; rw [show (swap (0 : Fin 4) 1) 3 = 3 by decide]
  have h := combinatorics_graph_prop_lem_96 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT k hodd log_height_le_lem_26 (σ * swap 0 1)
    (fun y => by rw [combinatorics_graph_eq_lem_1882 D _ u hu σ]; exact hz y) polynomial_rings_le_of_mvpoly_poly_lem_152 x
    (combinatorics_graph_prop_lem_1148 _ u σ hx)
    (fun y hy => artin_galois_exists_of_submodule_matrix_lem y (by
      have := combinatorics_graph_prop_lem_1148 _ u _ hy
      rwa [mul_assoc, swap_mul_self, mul_one] at this)) matrixLinearDef_800
    (by rw [e0, e1, matrix_linear_eq_lem_9940, add_comm]; exact hka) d hd (by rw [e0, matrix_linear_eq_lem_9940]; exact hpos) e he IsTensorLiouvillePropPred10
  rw [e0, matrix_linear_eq_lem_9940] at h
  exact h

theorem combinatorics_graph_eq_lem_976 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (w (a / b)) = IsPolynomialRingsIffPred48 (w a) - IsPolynomialRingsIffPred48 (w b) := by
  have hab : w (a / b) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero ha hb)
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have h := artin_galois_ne_zero_lem_252 hab hb'
  rw [← Valuation.map_mul, div_mul_cancel₀ a hb] at h
  omega

theorem combinatorics_graph_eq_lem_4126 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (σ : Perm (Fin 4)) (hx : IsCombinatoricsGraphPropPred26 K S.polynomial_rings_lt_lem_158 u σ) (d : S.Dir)
    (hb : IsPolynomialRingsIffPred48 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0)
    (hneg : IsPolynomialRingsIffPred48 (S.w d (u (σ 0) / u (σ 3))) < 0) : S.w d (u (σ 0)) = S.w d (u (σ 1)) := by
  obtain ⟨-, -, hbe⟩ := combinatorics_graph_eq_lem_674 D u h_exists_hyp_20 S.polynomial_rings_lt_lem_158 σ hx
  have h0 := h_exists_hyp_20.ne (σ 0)
  have h3 := h_exists_hyp_20.ne (σ 3)
  have hs := h_exists_hyp_20.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hr0 : (u (σ 0) + u (σ 1)) / u (σ 0) ≠ 0 := div_ne_zero hs h0
  have hlg : matrixLinearDef_900 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) = 0 := by
    rw [S.size, map_div₀, hbe, div_self ((Valuation.ne_zero_iff _).2 h0), matrix_linear_eq_zero_lem_146]
  have matrix_linear_eq_lem_1488 : 0 < IsPolynomialRingsIffPred48 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    have e : (u (σ 0) + u (σ 1)) / u (σ 0) =
        ((u (σ 0) + u (σ 1)) / u (σ 3)) / (u (σ 0) / u (σ 3)) := by
      field_simp
    rw [e, combinatorics_graph_eq_lem_976 _ (div_ne_zero hs h3) (div_ne_zero h0 h3), hb]
    omega
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / u (σ 0)) < 1 := by
    rw [combinatorics_graph_iff_lem_280 ((Valuation.ne_zero_iff _).2 hr0) one_ne_zero, matrix_linear_eq_zero_lem_146, norm_eventually_lem_12]
    exact .inr ⟨hlg, matrix_linear_eq_lem_1488⟩
  have e1 : u (σ 1) / u (σ 0) = -(1 + -((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    field_simp; ring
  have hw : S.w d (u (σ 1) / u (σ 0)) = 1 := by
    rw [e1, Valuation.map_neg]
    exact Valuation.map_one_add_of_lt _ (by rw [Valuation.map_neg]; exact hlt)
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 h0)] at hw
  exact hw.symm

theorem combinatorics_graph_eq_lem_4926 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 b) (c : K) (hc : S.polynomial_rings_lt_lem_158 (a / b - algebraMap K F c) < 1) (d : S.Dir) :
    S.w d a = S.w d b := by
  have hwb : S.polynomial_rings_lt_lem_158 b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h1 : S.polynomial_rings_lt_lem_158 (a / b) = 1 := by rw [map_div₀, hab, div_self hwb]
  have h_step_hyp_22396 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 := by
    have hsub : S.polynomial_rings_lt_lem_158 (algebraMap K F c - a / b) < S.polynomial_rings_lt_lem_158 (a / b) := by
      rw [h1, ← Valuation.map_neg, neg_sub]; exact hc
    rw [Valuation.map_eq_of_sub_lt _ hsub, h1]
  have hc0 : algebraMap K F c ≠ 0 := fun z => by
    rw [z, Valuation.map_zero] at h_step_hyp_22396; exact zero_ne_one h_step_hyp_22396
  have hcd : S.w d (algebraMap K F c) = 1 := by
    refine combinatorics_graph_iff_lem_46 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero ?_ ?_
    · rw [S.size, h_step_hyp_22396]
    · rw [S.const, norm_eventually_lem_12]
  have hlt : S.w d (a / b - algebraMap K F c) < 1 := by
    have := combinatorics_graph_lt_lem_84 S d (show S.polynomial_rings_lt_lem_158 (a / b - algebraMap K F c) < S.polynomial_rings_lt_lem_158 1 by rwa [Valuation.map_one])
    rwa [Valuation.map_one] at this
  have hq : S.w d (a / b) = 1 := by
    have hsub : S.w d (a / b - algebraMap K F c) < S.w d (algebraMap K F c) := by
      rw [hcd]; exact hlt
    have := Valuation.map_eq_of_sub_lt _ hsub
    rwa [hcd] at this
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hb)] at hq
  exact hq

theorem combinatorics_graph_eq_lem_5424 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ π) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [CombinatoricsGraphNs848.combinatorics_graph_eq_lem_2434]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [CombinatoricsGraphNs848.combinatorics_graph_eq_lem_2434] using h

theorem combinatorics_graph_prop_lem_210 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (S : CoreArithmeticNs212 2 K F D) (σ : Perm (Fin 4))
    (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (q0 : F → F)
    (hfr : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u) (hnb : ¬ IsCombinatoricsGraphPropPred26 K S.polynomial_rings_lt_lem_158 u σ)
    (heq : S.polynomial_rings_lt_lem_158 (u (σ 0)) = S.polynomial_rings_lt_lem_158 (u (σ 1))) :
    ∃ c : K, S.polynomial_rings_lt_lem_158 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
  by_contra hno
  have hnc : ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun c h => hno ⟨c, h⟩
  have hu := h_exists_hyp_20.ne
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ i)
  have h0 : S.polynomial_rings_lt_lem_158 (u (σ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u :=
    le_antisymm (hle _) (not_lt.1 fun h => hnb ⟨heq, h, hnc⟩)
  have h_eq_hyp_322 : ¬ S.polynomial_rings_lt_lem_158 (u (σ 0) + u (σ 1)) < S.polynomial_rings_lt_lem_158 (u (σ 1)) := fun h => by
    apply hnc (-1)
    have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; have := hu (σ 1); field_simp; ring
    rw [e, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))).2 h
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_exists_hyp_20.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  by_cases hA : max (S.polynomial_rings_lt_lem_158 (u (σ 2))) (S.polynomial_rings_lt_lem_158 (u (σ 3))) < norm_le_lem S.polynomial_rings_lt_lem_158 u
  · apply h_eq_hyp_322
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg, ← heq, h0]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) hA
  · have hB' : max (S.polynomial_rings_lt_lem_158 (u (σ 2))) (S.polynomial_rings_lt_lem_158 (u (σ 3))) = norm_le_lem S.polynomial_rings_lt_lem_158 u :=
      le_antisymm (max_le (hle _) (hle _)) (not_lt.1 hA)
    have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by
      rw [← h0]; exact (Valuation.ne_zero_iff _).2 (hu _)
    have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 (u ∘ σ) = 1 := by
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4
      rw [CombinatoricsGraphNs848.combinatorics_graph_eq_lem_2446]
      simp only [Function.comp_apply]
      rw [hB', ← heq, max_self, h0, min_self, div_self val_fld_4070]
    have h_step_hyp_1470 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) :=
      { eq := (Equiv.sum_comp σ u).trans h_exists_hyp_20.eq
        ne := fun _ => h_exists_hyp_20.ne _
        off := fun _ _ h => h_exists_hyp_20.off _ _ (σ.injective.ne h)
        core_arithmetic_exists_lem_1016 := have ⟨i, j, h⟩ := h_exists_hyp_20.core_arithmetic_exists_lem_1016; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
    have h_eq_hyp_1778 := (hG.1.2.1 K F D u h_exists_hyp_20 S.polynomial_rings_lt_lem_158 S.δ0 q0 polynomial_rings_eq_of_mvpoly_poly_lem_560 S.matrix_linear_eq_lem_1908 hfr).2.1 σ
    have h_step_hyp_34008 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) := by
      intro σ' E hE
      rw [h_eq_hyp_1778]
      exact polynomial_rings_le_of_mvpoly_poly_lem_152 (σ * σ') E hE
    have h_step_hyp_19298 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ σ) := by
      rw [combinatorics_graph_eq_lem_5424]; exact hz
    obtain ⟨-, hnN, hN⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_step_hyp_1470 S.polynomial_rings_lt_lem_158 S.δ0 q0 polynomial_rings_eq_of_mvpoly_poly_lem_560 S.matrix_linear_eq_lem_1908 hfr h_step_hyp_34008 h_step_hyp_19298
    by_cases hn : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (u ∘ σ)
    · exact h_eq_hyp_322 hn.2.1
    · have := (hnN hn).1
      rw [mvpoly_poly_supp_mem_lem_114] at this
      exact lt_irrefl _ this

theorem abs_eq_lem_1354 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (γ ^ n) = n * IsPolynomialRingsIffPred48 γ := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ n ih => rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero _ h) h, ih]; push_cast; ring

namespace CombinatoricsGraphNs664

theorem combinatorics_graph_eq_lem_1322 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (B : Set F)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u = Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := combinatorics_graph_lt_lem_84 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have h_le_hyp_11598 : (C.S y).polynomial_rings_lt_lem_158 2 < 1 := by simpa using (C.S y).small
  obtain ⟨q0, h_eq_hyp_9836, -⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 y
  have core_arithmetic_le_lem_1142 := (hG.1.2.1 K F D u h_exists_hyp_20 _ _ _ h_le_hyp_11598 (C.S y).matrix_linear_eq_lem_1908 h_eq_hyp_9836).1
  have hnd := (hG.1.2.1 K F D u h_exists_hyp_20 _ _ _ h2 ((C.S y).ap d) (C.frob y d)).1
  obtain ⟨t, ht, -⟩ := C.prop_fld_2232 y
  have hlg := hG.1.2.2.1 K F D u h_exists_hyp_20 (C.S y) q0 (C.q y) ⟨t, ht⟩ h_eq_hyp_9836 (C.frob y) d
  obtain ⟨g, -, hg, -⟩ := (hG.2.2.2.2.2.2.2.2.2 K F D u h_exists_hyp_20 (C.S y).polynomial_rings_lt_lem_158 (C.S y).polynomial_rings_lt_lem_158
    (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  refine combinatorics_graph_iff_lem_46 hnd core_arithmetic_le_lem_1142 hlg ?_
  rw [matrix_linear_exists_of_mvpoly_poly_lem_80, hg, (C.S y).prop_fld_810]

theorem combinatorics_graph_le_lem_930 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {E E' : F} (h : w E ≤ w E') : nu_2 w v E ≤ nu_2 w v E' := by
  unfold nu_2
  refine pow_le_pow_left' ?_ 7
  simp only [map_div₀, map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl

theorem combinatorics_graph_eq_lem_1576 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {π π' : Perm (Fin 4)} (h : π 0 = π' 0) (E : F) : nu_2 w (u ∘ π) E = nu_2 w (u ∘ π') E := by
  have hp : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  unfold nu_2
  rw [hp π, hp π', Function.comp_apply, Function.comp_apply, h]

theorem combinatorics_graph_prop_lem_836 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (B : Set F)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    AbelianHeightsNs112 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u := by
  intro σ E hE
  have h2 : (C.S y).w d 2 < 1 := by
    have h := combinatorics_graph_lt_lem_84 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  obtain ⟨h_ne_zero_hyp_1972, h_step_hyp_46522, -⟩ := hG.1.2.1 K F D u h_exists_hyp_20 _ _ _ h2 hap hfr
  have hA := combinatorics_graph_eq_lem_1322 hG K F D u h_exists_hyp_20 B C hT polynomial_rings_le_of_mvpoly_poly_lem_152 y d
  obtain ⟨Y, -, hY, h_step_hyp_18884⟩ := ((hT.2 y).2 (σ 0) d).2 (Set.notMem_empty _)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      IsCombinatoricsGraphLtPred2 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold matrixDef_726 at hY
  rw [dif_pos hex] at hY
  have hc := hex.choose_spec
  generalize hex.choose = ch at hY hc
  have h_step_hyp_29850 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ ch.1) :=
    { eq := (Equiv.sum_comp ch.1 u).trans h_exists_hyp_20.eq
      ne := fun _ => h_exists_hyp_20.ne _
      off := fun _ _ h => h_exists_hyp_20.off _ _ (ch.1.injective.ne h)
      core_arithmetic_exists_lem_1016 := have ⟨i, j, h⟩ := h_exists_hyp_20.core_arithmetic_exists_lem_1016
        ⟨ch.1.symm i, ch.1.symm j, by simpa using h⟩ }
  have h_ne_zero_hyp_354 := (hG.1.2.2.2.1 K F D (u ∘ ch.1) h_step_hyp_29850 _ _ _ h2 hap hfr).2 _ hc.2
  have hdiff := h_ne_zero_hyp_354.2 (ch.1⁻¹ * σ) E
    (by rw [Perm.mul_apply, ← hc.1]; simp)
    (by
      have e : (u ∘ ch.1) ∘ (ch.1⁻¹ * σ) = u ∘ σ := by
        funext i; simp [Perm.mul_apply]
      rw [e]; exact hE)
  rw [h_step_hyp_46522] at hdiff
  rw [combinatorics_graph_eq_lem_1576 _ u hc.1] at hY hdiff
  have h_val_hyp_36 : (C.S y).w d E ≤ max ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) := by
    have := Valuation.map_sub ((C.S y).w d) ch.2 (ch.2 - E)
    rwa [sub_sub_cancel] at this
  have h_step_hyp_14068 : (0 : Γ) < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.2 h_ne_zero_hyp_1972
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (C.S y).w d 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u <
      Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u :=
    mul_lt_of_lt_one_left h_step_hyp_14068 (pow_lt_one' h2 (by norm_num))
  rcases le_total ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) with hm | hm
  · rw [max_eq_right hm] at h_val_hyp_36
    exact lt_of_le_of_lt (combinatorics_graph_le_lem_930 _ _ h_val_hyp_36) (lt_of_le_of_lt hdiff polynomial_rings_eq_of_mvpoly_poly_lem_560)
  · rw [max_eq_left hm] at h_val_hyp_36
    exact lt_of_le_of_lt (combinatorics_graph_le_lem_930 _ _ h_val_hyp_36) (lt_of_le_of_lt hY (hA ▸ h_step_hyp_18884))

theorem combinatorics_graph_iff_lem_184 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : u 0 ≠ 0) (i j k l : Fin 4) :
    Arithmetic2.LevelSeven.pp D w u i j < Arithmetic2.LevelSeven.pp D w u k l ↔
      w (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) < w (u k * u l * artinGaloisDef_26 D (u k / u l) ^ 7) := by
  have h0 : 0 < norm_le_lem w u := lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold Arithmetic2.LevelSeven.pp
  exact div_lt_div_iff_of_pos_right (pow_pos h0 2)

theorem combinatorics_graph_lt_lem_328 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : u 0 ≠ 0) (S : CoreArithmeticNs212 2 K F D) (i j : Fin 4)
    (h : Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u i j < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir) :
    Arithmetic2.LevelSeven.pp D (S.w d) u i j < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u c.1 c.2
  have h1 : Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u i j < Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 := by
    rw [← hc]; exact h
  rw [combinatorics_graph_iff_lem_184 D _ u hu] at h1
  have h2 := (combinatorics_graph_iff_lem_184 D (S.w d) u hu i j c.1 c.2).2 (combinatorics_graph_lt_lem_84 S d h1)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem combinatorics_graph_lt_lem_666 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (σ : Perm (Fin 4)) (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (S.w d) (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) u := by
  have hu := h_exists_hyp_20.ne 0
  have key : ∀ w : Valuation F Γ, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) =
      max (Arithmetic2.LevelSeven.pp D w u (σ 0) (σ 1)) (Arithmetic2.LevelSeven.pp D w u (σ 2) (σ 3)) := fun w => by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2; rw [combinatorics_graph_eq_lem_2434, combinatorics_graph_eq_lem_2434]
  rw [key] at hz ⊢
  exact max_lt (combinatorics_graph_lt_lem_328 D u hu S _ _ (lt_of_le_of_lt (le_max_left _ _) hz) d)
    (combinatorics_graph_lt_lem_328 D u hu S _ _ (lt_of_le_of_lt (le_max_right _ _) hz) d)

theorem combinatorics_graph_le_lem_2242 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (B : Set F)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (σ : Perm (Fin 4)) (y : C.V) (d : (C.S y).Dir)
    (hE : IsCoreArithmeticExistsPred486 (C.S y) (C.q y d) (combinatoricsGraphDef_446 D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S y).w d) (u ∘ σ)) := by
  have hu : ∀ i, u i ≠ 0 := h_exists_hyp_20.ne
  obtain ⟨v, core_arithmetic_eq_lem_15176, -, -, -, h_le_hyp_2206⟩ := hE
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
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S y).w d) (u ∘ σ) = (C.S y).w d (u (σ k) / u (σ m)) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4 norm_le_lem
    rw [hk, hm, Valuation.map_div]
    rfl
  have hmem := CombinatoricsGraphNs410.combinatorics_graph_mem_lem_30 D u hu (σ k) (σ m) ((C.S y).δ d) (C.q y d)
  obtain ⟨matrix_linear_eq_lem_1488, hle⟩ := h_le_hyp_2206 _ hmem
  have hw1 : (C.S y).w d (u (σ k) / u (σ m)) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))]
    have h := Finset.le_sup (f := fun i => (C.S y).w d ((u ∘ σ) i)) (Finset.mem_univ k)
    rw [hm] at h
    simpa using h
  have hv1 := hle hw1
  have coeff_ne_zero_of_val_lem : v (u (σ k) / u (σ m)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hu _) (hu _))
  rw [CombinatoricsGraphNs410.artin_galois_le_of_val_lem coeff_ne_zero_of_val_lem one_ne_zero, core_arithmetic_eq_lem_15176.1, CombinatoricsGraphNs410.matrix_linear_eq_zero_lem_146,
    CombinatoricsGraphNs410.norm_eventually_lem_12] at hv1
  rw [mvpoly_poly_supp_mem_lem_114, matrix_linear_eq_lem_1488]
  rcases hv1 with h | ⟨-, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

theorem combinatorics_graph_mem_lem_216 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) :
    artinGaloisDef_26 D (u i / u j) ∈ combinatoricsGraphDef_446 D δ q u := by
  unfold combinatoricsGraphDef_446
  refine card_le_lem_556 (by norm_num) (List.mem_append_left _ ?_)
  unfold complex_analytic_eq_lem_98
  refine List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem combinatorics_graph_le_lem_1992 (sum_mem_lem_736 matrixLinearDef_776 e : ℤ) (hi : sum_mem_lem_736 = 0 ∨ 7 ≤ sum_mem_lem_736) (hj : matrixLinearDef_776 = 0 ∨ 7 ≤ matrixLinearDef_776)
    (h0 : sum_mem_lem_736 = matrixLinearDef_776 → 0 ≤ e) (h1 : -1 ≤ e) : 0 ≤ sum_mem_lem_736 + matrixLinearDef_776 + 7 * e := by
  by_cases h : sum_mem_lem_736 = matrixLinearDef_776
  · have := h0 h
    omega
  · omega

theorem combinatorics_graph_le_lem_2522 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (y : C.V) (d : (C.S y).Dir)
    (hE : IsCoreArithmeticExistsPred486 (C.S y) (C.q y d) (combinatoricsGraphDef_446 D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) u) := by
  obtain ⟨v, hP, ht, diff_deriv_eq_lem_12, -, h_le_hyp_2206⟩ := hE
  set w := (C.S y).w d with hw
  have hu := h_exists_hyp_20.ne
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  rw [hc]
  obtain ⟨i, j⟩ := c
  dsimp only
  by_cases h0 : pp D w u i j = 0
  · rw [h0]; simp [IsPolynomialRingsIffPred48]
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => w (u k)
  have hnA : norm_le_lem w u = w (u m) := hm
  have hom : artinGaloisDef_26 D (u i / u j) ≠ 0 := by
    intro h
    apply h0
    simp [pp, h]
  have h_lt_hyp_1256 : w (u m) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu m)
  have hX : u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7 =
      (u i / u m) * (u j / u m) * artinGaloisDef_26 D (u i / u j) ^ 7 * u m ^ 2 := by
    field_simp [hu m]
  have hpp : pp D w u i j = w ((u i / u m) * (u j / u m) * artinGaloisDef_26 D (u i / u j) ^ 7) := by
    unfold pp
    rw [hnA, hX, Valuation.map_mul (v := w) _ (u m ^ 2), Valuation.map_pow (v := w) (u m),
      mul_div_cancel_right₀ _ (pow_ne_zero _ h_lt_hyp_1256)]
  have coeff_ne_zero_of_val_lem : ∀ a b : F, a ≠ 0 → b ≠ 0 → w a ≠ 0 ∧ w b ≠ 0 := fun a b ha hb =>
    ⟨(Valuation.ne_zero_iff _).2 ha, (Valuation.ne_zero_iff _).2 hb⟩
  have core_arithmetic_eq_of_has_deriv_lem := div_ne_zero (hu i) (hu m)
  have hjm := div_ne_zero (hu j) (hu m)
  rw [hpp, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    artin_galois_ne_zero_lem_252 (mul_ne_zero (coeff_ne_zero_of_val_lem _ _ core_arithmetic_eq_of_has_deriv_lem hjm).1 (coeff_ne_zero_of_val_lem _ _ core_arithmetic_eq_of_has_deriv_lem hjm).2)
      (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hom)),
    artin_galois_ne_zero_lem_252 (coeff_ne_zero_of_val_lem _ _ core_arithmetic_eq_of_has_deriv_lem hjm).1 (coeff_ne_zero_of_val_lem _ _ core_arithmetic_eq_of_has_deriv_lem hjm).2,
    abs_eq_lem_1354 ((Valuation.ne_zero_iff _).2 hom)]
  have hT := fun a b => combinatorics_graph_mem_lem_30 D u hu a b ((C.S y).δ d) (C.q y d)
  rw [(h_le_hyp_2206 _ (hT i m)).1, (h_le_hyp_2206 _ (hT j m)).1,
    (h_le_hyp_2206 _ (combinatorics_graph_mem_lem_216 D u i j _ _)).1]
  have h_step_hyp_13546 : ∀ k, v (u k) ≤ v (u m) := by
    intro k
    have h1 : w (u k / u m) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_lt_hyp_1256), ← hnA]
      exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)
    have h2 := (h_le_hyp_2206 _ (hT k m)).2 h1
    have e : u k = u k / u m * u m := by field_simp [hu m]
    rw [e, Valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  have h_det_lt_hyp_2 : norm_le_lem v u = v (u m) := le_antisymm (Finset.sup_le fun k _ => h_step_hyp_13546 k)
    (Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ m))
  have h_step_hyp_30152 : ∀ k, IsPolynomialRingsIffPred48 (v (u k / u m)) = nat_deg_exists_lem v u k := by
    intro k
    unfold nat_deg_exists_lem
    rw [h_det_lt_hyp_2, combinatorics_graph_eq_lem_976 v (hu k) (hu m)]
  rw [h_step_hyp_30152 i, h_step_hyp_30152 j]
  have hg := div_ne_zero (hu i) (hu j)
  have h_eq_hyp_986 : D (u i / u j) ≠ 0 := by
    intro h; apply hom; simp [artinGaloisDef_26, h]
  obtain ⟨core_arithmetic_exists_lem_828, core_arithmetic_eq_lem_3242⟩ := diff_deriv_eq_lem_12 _ h_eq_hyp_986
  have h_step_hyp_790 : IsPolynomialRingsIffPred48 (v (artinGaloisDef_26 D (u i / u j))) = IsPolynomialRingsIffPred48 (v (D (u i / u j))) - IsPolynomialRingsIffPred48 (v (u i / u j)) := by
    unfold artinGaloisDef_26
    exact combinatorics_graph_eq_lem_976 v h_eq_hyp_986 hg
  have h_step_hyp_15664 : IsPolynomialRingsIffPred48 (v (u i / u j)) = nat_deg_exists_lem v u i - nat_deg_exists_lem v u j := by
    rw [← h_step_hyp_30152 i, ← h_step_hyp_30152 j, combinatorics_graph_eq_lem_976 v (hu i) (hu j),
      combinatorics_graph_eq_lem_976 v (hu i) (hu m), combinatorics_graph_eq_lem_976 v (hu j) (hu m)]
    ring
  have key := combinatorics_graph_le_lem_1992 (nat_deg_exists_lem v u i) (nat_deg_exists_lem v u j) (IsPolynomialRingsIffPred48 (v (artinGaloisDef_26 D (u i / u j))))
    (matrix_linear_eq_lem_8968 v hP ht i) (matrix_linear_eq_lem_8968 v hP ht j)
    (fun e => by rw [h_step_hyp_790]; have := core_arithmetic_exists_lem_828 (by rw [h_step_hyp_15664, e, sub_self]); omega)
    (by rw [h_step_hyp_790]; omega)
  push_cast
  linarith

def IsCombinatoricsGraphExistsPred46 : Fin 8 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3],
  ![0, 1, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 0, 1], ![2, 3, 1, 0], ![3, 2, 1, 0]]

theorem combinatorics_graph_eq_lem_3708 : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ n : Fin 8,
    ∀ k, Equiv.swap (1 : Fin 4) i.succ k = σ (IsCombinatoricsGraphExistsPred46 n k) := by
  decide

theorem combinatorics_graph_eq_lem_3300 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  have h := D.leibniz g g⁻¹
  rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  show D g⁻¹ / g⁻¹ = -(D g / g)
  rw [div_inv_eq_mul, div_eq_mul_inv]
  linear_combination -h

theorem combinatorics_graph_eq_lem_1268 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : Arithmetic2.LevelSeven.pp D w u i j = Arithmetic2.LevelSeven.pp D w u j i := by
  unfold Arithmetic2.LevelSeven.pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [e, combinatorics_graph_eq_lem_3300 D (div_ne_zero (hu i) (hu j)),
    Odd.neg_pow (by decide : Odd 7), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem combinatorics_graph_eq_lem_174 {F : Type} [Field F] (u : Fin 4 → F) (σ π : Perm (Fin 4))
    (n : Fin 8) (hπ : ∀ k, π k = σ (IsCombinatoricsGraphExistsPred46 n k)) :
    u (π 0) + u (π 1) = u (σ 0) + u (σ 1) ∨ u (π 0) + u (π 1) = u (σ 2) + u (σ 3) := by
  simp only [hπ]
  fin_cases n <;> simp [IsCombinatoricsGraphExistsPred46, add_comm]

theorem combinatorics_graph_eq_lem_5644 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (IsCombinatoricsGraphExistsPred46 n k))
    (matrix_linear_le_lem_662 : w (u (σ 0)) = w (u (σ 1))) (h23 : w (u (σ 2)) = w (u (σ 3))) :
    w (u (π 0)) = w (u (π 1)) ∧ w (u (π 2)) = w (u (π 3)) := by
  simp only [hπ]
  fin_cases n <;> simp [IsCombinatoricsGraphExistsPred46, matrix_linear_le_lem_662, h23]

theorem combinatorics_graph_eq_lem_3754 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (IsCombinatoricsGraphExistsPred46 n k)) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ π) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) := by
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
  simp only [CombinatoricsGraphNs848.combinatorics_graph_eq_lem_2434, hπ]
  have h_step_hyp_48100 := combinatorics_graph_eq_lem_1268 D w u hu (σ 1) (σ 0)
  have h32 := combinatorics_graph_eq_lem_1268 D w u hu (σ 3) (σ 2)
  fin_cases n <;> simp [IsCombinatoricsGraphExistsPred46, h_step_hyp_48100, h32, max_comm]

theorem combinatorics_graph_eq_lem_400 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (IsCombinatoricsGraphExistsPred46 n k)) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ π) = matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ σ) := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [CombinatoricsGraphNs848.combinatorics_graph_eq_lem_2446, CombinatoricsGraphNs848.combinatorics_graph_eq_lem_2446]
  simp only [Function.comp_apply, hπ]
  fin_cases n <;> simp [IsCombinatoricsGraphExistsPred46, max_comm, min_comm]

theorem combinatorics_graph_iff_lem_148 {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (core_arithmetic_eq_lem_15176 : Place K v) {x : F} (hx : x ≠ 0) : v x ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 (v x) := by
  rw [artin_galois_le_of_val_lem ((Valuation.ne_zero_iff v).2 hx) one_ne_zero, core_arithmetic_eq_lem_15176.1 x, matrix_linear_eq_zero_lem_146, norm_eventually_lem_12]
  simp

theorem combinatorics_graph_iff_lem_498 {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (core_arithmetic_eq_lem_15176 : Place K v) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v x ≤ v y ↔ IsPolynomialRingsIffPred48 (v y) ≤ IsPolynomialRingsIffPred48 (v x) := by
  rw [artin_galois_le_of_val_lem ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy), core_arithmetic_eq_lem_15176.1 x, core_arithmetic_eq_lem_15176.1 y]
  simp

theorem combinatorics_graph_eq_lem_3852 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (w (x * y)) = IsPolynomialRingsIffPred48 (w x) + IsPolynomialRingsIffPred48 (w y) := by
  rw [Valuation.map_mul, artin_galois_ne_zero_lem_252 ((Valuation.ne_zero_iff w).2 hx) ((Valuation.ne_zero_iff w).2 hy)]

theorem combinatorics_graph_eq_zero_lem_72 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {v : Valuation F Γ} (core_arithmetic_eq_lem_15176 : Place K v) {t : F}
    (ht : IsPolynomialRingsIffPred48 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → 0 ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ -1 ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (hX : combinatoricsGraphDef_306 D δ g h ≠ 0) :
    -1 ≤ IsPolynomialRingsIffPred48 (v (combinatoricsGraphDef_306 D δ g h)) ∧ (IsPolynomialRingsIffPred48 (v g) = 0 → IsPolynomialRingsIffPred48 (v h) = 0 → 0 ≤ IsPolynomialRingsIffPred48 (v (combinatoricsGraphDef_306 D δ g h))) := by
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by rintro rfl; simp [IsPolynomialRingsIffPred48] at ht
  have h2 : (2 : F) ≠ 0 := by intro h2; apply hX; simp [combinatoricsGraphDef_306, h2]
  have matrix_linear_eq_lem_4296 : v (2 : F) = 1 := by
    refine combinatorics_graph_iff_lem_46 ((Valuation.ne_zero_iff v).2 h2) one_ne_zero (by rw [core_arithmetic_eq_lem_15176.1, matrix_linear_eq_zero_lem_146]) ?_
    rw [norm_eventually_lem_12, show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm, core_arithmetic_eq_lem_15176.2]
  have e : combinatoricsGraphDef_306 D δ g h = (δ g / g * (D h / h) - δ h / h * (D g / g)) / 2 := by
    simp only [combinatoricsGraphDef_306, symbol]; field_simp
  have hA : ∀ x, x ≠ 0 → v (δ x / x) ≤ 1 := fun x hx => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hδ x) zero_le'
  have hB : ∀ x, x ≠ 0 → v (D x / x * t) ≤ 1 := fun x hx => by
    by_cases h_coeff_ne_zero_hyp_14 : D x = 0
    · simp [h_coeff_ne_zero_hyp_14]
    rw [combinatorics_graph_iff_lem_148 core_arithmetic_eq_lem_15176 (mul_ne_zero (div_ne_zero h_coeff_ne_zero_hyp_14 hx) matrix_linear_exists_lem_1318),
      combinatorics_graph_eq_lem_3852 v (div_ne_zero h_coeff_ne_zero_hyp_14 hx) matrix_linear_exists_lem_1318, combinatorics_graph_eq_lem_976 v h_coeff_ne_zero_hyp_14 hx, ht]
    have := (hD x h_coeff_ne_zero_hyp_14).2; omega
  have hB0 : ∀ x, x ≠ 0 → IsPolynomialRingsIffPred48 (v x) = 0 → v (D x / x) ≤ 1 := fun x hx h0 => by
    by_cases h_coeff_ne_zero_hyp_14 : D x = 0
    · simp [h_coeff_ne_zero_hyp_14]
    rw [combinatorics_graph_iff_lem_148 core_arithmetic_eq_lem_15176 (div_ne_zero h_coeff_ne_zero_hyp_14 hx), combinatorics_graph_eq_lem_976 v h_coeff_ne_zero_hyp_14 hx, h0]
    have := (hD x h_coeff_ne_zero_hyp_14).1 (le_of_eq h0.symm); omega
  constructor
  · have hle : v (combinatoricsGraphDef_306 D δ g h * t) ≤ 1 := by
      have e' : combinatoricsGraphDef_306 D δ g h * t = (δ g / g * (D h / h * t) - δ h / h * (D g / g * t)) / 2 := by
        rw [e]; ring
      rw [e', map_div₀, matrix_linear_eq_lem_4296, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB h hh)
      · exact mul_le_one' (hA h hh) (hB g hg)
    rw [combinatorics_graph_iff_lem_148 core_arithmetic_eq_lem_15176 (mul_ne_zero hX matrix_linear_exists_lem_1318), combinatorics_graph_eq_lem_3852 v hX matrix_linear_exists_lem_1318,
      ht] at hle
    omega
  · intro hg0 infPlaceFinPlaceDiscrDef
    have hle : v (combinatoricsGraphDef_306 D δ g h) ≤ 1 := by
      rw [e, map_div₀, matrix_linear_eq_lem_4296, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB0 h hh infPlaceFinPlaceDiscrDef)
      · exact mul_le_one' (hA h hh) (hB0 g hg hg0)
    exact (combinatorics_graph_iff_lem_148 core_arithmetic_eq_lem_15176 hX).1 hle

theorem combinatorics_graph_mem_lem_330 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (a b : Fin 4) :
    u a + u b ∈ complex_analytic_eq_lem_98 D δ u := by
  unfold complex_analytic_eq_lem_98
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨a, List.mem_finRange a,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨b, rfl⟩))⟩))

theorem combinatorics_graph_mem_lem_52 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 3) :
    combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ∈ complex_analytic_eq_lem_98 D δ u := by
  unfold complex_analytic_eq_lem_98
  exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)

theorem combinatorics_graph_prop_lem_1506 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (S : CoreArithmeticNs212 2 K F D) (q : F → F) (d : S.Dir)
    (hE : IsCoreArithmeticExistsPred486 S q (combinatoricsGraphDef_446 D (S.δ d) q u) d) (i : Fin 3)
    (hN : MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i u))
    (matrix_linear_le_lem_662 : S.w d (coreArithmeticDef_2112 i u 0) = S.w d (coreArithmeticDef_2112 i u 1))
    (h23 : S.w d (coreArithmeticDef_2112 i u 2) = S.w d (coreArithmeticDef_2112 i u 3))
    (hj : Arithmetic2.LevelSeven.prodDef_92 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u) ≠ 0) :
    0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.prodDef_92 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u)) := by
  obtain ⟨v, mvpolyPolyMatrixDef_154, ⟨t, ht⟩, hD, h_le_hyp_8056, h_abs_hyp_36⟩ := hE
  have hu := h_exists_hyp_20.ne
  set π := Equiv.swap (1 : Fin 4) i.succ with hπ
  have hc : coreArithmeticDef_2112 i u = u ∘ π := rfl
  set c := coreArithmeticDef_2112 i u with h_step_hyp_53444
  set w := S.w d with h_step_hyp_24272
  set δ := S.δ d with h_step_hyp_59250
  have h_eq_hyp_9468 : ∀ k, c k = u (π k) := fun k => by rw [hc]; rfl
  have hc0 : ∀ k, c k ≠ 0 := fun k => by rw [h_eq_hyp_9468]; exact hu _
  have hmem : ∀ g ∈ complex_analytic_eq_lem_98 D δ u, g ∈ combinatoricsGraphDef_446 D δ q u := fun g hg =>
    card_le_lem_556 (by norm_num) (List.mem_append_left _ hg)
  have h_step_hyp_54044 : ∀ k, IsPolynomialRingsIffPred48 (w (c k)) = IsPolynomialRingsIffPred48 (v (c k)) := fun k =>
    (h_abs_hyp_36 _ (hmem _ (by rw [h_eq_hyp_9468]; exact combinatorics_graph_mem_lem_4 D δ u _))).1
  have h_step_hyp_1454 : c 0 + c 1 ≠ 0 := by
    rw [h_eq_hyp_9468, h_eq_hyp_9468]; exact h_exists_hyp_20.off _ _ (π.injective.ne (by decide))
  have h_step_hyp_60694 : IsPolynomialRingsIffPred48 (w (c 0 + c 1)) = IsPolynomialRingsIffPred48 (v (c 0 + c 1)) :=
    (h_abs_hyp_36 _ (hmem _ (by rw [h_eq_hyp_9468, h_eq_hyp_9468]; exact combinatorics_graph_mem_lem_330 D δ u _ _))).1
  have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ c = w ((∏ k, c k) * combinatoricsGraphDef_558 D δ c ^ 7) * norm_le_lem w c ^ 3 := by
    unfold Arithmetic2.LevelSeven.prodDef_92; rw [if_pos hN]
  rw [hjs] at hj ⊢
  have val_fld_4070 : norm_le_lem w c ≠ 0 := right_ne_zero_of_mul hj |> fun h => by
    intro h'; exact h (by rw [h']; simp)
  have h_ne_zero_hyp_1506 : w ((∏ k, c k) * combinatoricsGraphDef_558 D δ c ^ 7) ≠ 0 := left_ne_zero_of_mul hj
  have h_lt_hyp_1466 : combinatoricsGraphDef_558 D δ c ≠ 0 := fun h => h_ne_zero_hyp_1506 (by simp [h])
  have h_step_hyp_26682 : combinatoricsGraphDef_558 D δ c = (c 0 + c 1) * combinatoricsGraphDef_306 D δ (c 1 / c 3) ((c 0 + c 1) / c 3) / (c 1 * c 3) := rfl
  have h_step_hyp_61424 : combinatoricsGraphDef_306 D δ (c 1 / c 3) ((c 0 + c 1) / c 3) ≠ 0 := fun h => h_lt_hyp_1466 (by rw [h_step_hyp_26682, h]; simp)
  have h_step_hyp_40136 : IsPolynomialRingsIffPred48 (w (combinatoricsGraphDef_558 D δ c)) = IsPolynomialRingsIffPred48 (v (combinatoricsGraphDef_558 D δ c)) :=
    (h_abs_hyp_36 _ (hmem _ (combinatorics_graph_mem_lem_52 D δ u i))).1
  obtain ⟨ideal_zmod_eventually_lem, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => v (u k))
  have h_step_hyp_37704 : norm_le_lem v u = v (u ideal_zmod_eventually_lem) := hj0
  have hM : ∀ k, IsPolynomialRingsIffPred48 (v (u ideal_zmod_eventually_lem)) ≤ IsPolynomialRingsIffPred48 (v (u k)) := fun k =>
    (combinatorics_graph_iff_lem_498 mvpolyPolyMatrixDef_154 (hu k) (hu ideal_zmod_eventually_lem)).1 (by
      rw [← h_step_hyp_37704]; exact Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ k))
  have hA : ∀ k, IsPolynomialRingsIffPred48 (v (c k)) - IsPolynomialRingsIffPred48 (v (u ideal_zmod_eventually_lem)) = 0 ∨ 7 ≤ IsPolynomialRingsIffPred48 (v (c k)) - IsPolynomialRingsIffPred48 (v (u ideal_zmod_eventually_lem)) := by
    intro k
    have := matrix_linear_eq_lem_8968 v mvpolyPolyMatrixDef_154 ⟨t, ht⟩ (π k)
    simp only [Arithmetic2.LevelSeven.nat_deg_exists_lem, h_step_hyp_37704] at this
    rw [h_eq_hyp_9468]; exact this
  have artin_galois_exists_of_submodule_matrix_lem : ∃ k, IsPolynomialRingsIffPred48 (v (c k)) = IsPolynomialRingsIffPred48 (v (u ideal_zmod_eventually_lem)) :=
    ⟨π ideal_zmod_eventually_lem, by rw [h_eq_hyp_9468, hπ, Equiv.swap_apply_self]⟩
  have IsSumExistsPred28 : ∀ k, IsPolynomialRingsIffPred48 (v (u ideal_zmod_eventually_lem)) ≤ IsPolynomialRingsIffPred48 (v (c k)) := fun k => by rw [h_eq_hyp_9468]; exact hM _
  have h_step_hyp_50660 : IsPolynomialRingsIffPred48 (v (c 0)) = IsPolynomialRingsIffPred48 (v (c 1)) := by rw [← h_step_hyp_54044, ← h_step_hyp_54044, matrix_linear_le_lem_662]
  have h_step_hyp_1356 : IsPolynomialRingsIffPred48 (v (c 2)) = IsPolynomialRingsIffPred48 (v (c 3)) := by rw [← h_step_hyp_54044, ← h_step_hyp_54044, h23]
  have h_val_hyp_16 : ∀ a b : Fin 4, IsPolynomialRingsIffPred48 (v (c a)) = IsPolynomialRingsIffPred48 (v (c b)) → v (c a) = v (c b) := fun a b h =>
    combinatorics_graph_iff_lem_46 ((Valuation.ne_zero_iff v).2 (hc0 a)) ((Valuation.ne_zero_iff v).2 (hc0 b))
      (by rw [mvpolyPolyMatrixDef_154.1, mvpolyPolyMatrixDef_154.1]) h
  have h_sum_mem_hyp_84 : c 0 + c 1 = -(c 2 + c 3) := by
    have h := h_exists_hyp_20.eq
    rw [← Equiv.sum_comp π] at h
    simp only [Fin.sum_univ_four] at h
    rw [h_eq_hyp_9468, h_eq_hyp_9468, h_eq_hyp_9468, h_eq_hyp_9468]; linear_combination h
  have hs1 : IsPolynomialRingsIffPred48 (v (c 0)) ≤ IsPolynomialRingsIffPred48 (v (c 0 + c 1)) := by
    refine (combinatorics_graph_iff_lem_498 mvpolyPolyMatrixDef_154 h_step_hyp_1454 (hc0 0)).1 ?_
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (h_val_hyp_16 0 1 h_step_hyp_50660).ge)
  have det_eq_lem_132 : IsPolynomialRingsIffPred48 (v (c 2)) ≤ IsPolynomialRingsIffPred48 (v (c 0 + c 1)) := by
    refine (combinatorics_graph_iff_lem_498 mvpolyPolyMatrixDef_154 h_step_hyp_1454 (hc0 2)).1 ?_
    rw [h_sum_mem_hyp_84, Valuation.map_neg]
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (h_val_hyp_16 2 3 h_step_hyp_1356).ge)
  have h13 : c 1 / c 3 ≠ 0 := div_ne_zero (hc0 1) (hc0 3)
  have h_mem_hyp_4052 : (c 0 + c 1) / c 3 ≠ 0 := div_ne_zero h_step_hyp_1454 (hc0 3)
  obtain ⟨hX1, h_le_hyp_11940⟩ := combinatorics_graph_eq_zero_lem_72 D δ mvpolyPolyMatrixDef_154 ht hD (fun g => (h_le_hyp_8056 g).1) h13 h_mem_hyp_4052 h_step_hyp_61424
  rw [combinatorics_graph_eq_lem_976 v (hc0 1) (hc0 3), combinatorics_graph_eq_lem_976 v h_step_hyp_1454 (hc0 3)]
    at h_le_hyp_11940
  have h_step_hyp_37618 : IsPolynomialRingsIffPred48 (v (combinatoricsGraphDef_558 D δ c)) = IsPolynomialRingsIffPred48 (v (c 0 + c 1)) +
      IsPolynomialRingsIffPred48 (v (combinatoricsGraphDef_306 D δ (c 1 / c 3) ((c 0 + c 1) / c 3))) - IsPolynomialRingsIffPred48 (v (c 1)) - IsPolynomialRingsIffPred48 (v (c 3)) := by
    rw [h_step_hyp_26682, combinatorics_graph_eq_lem_976 v (mul_ne_zero h_step_hyp_1454 h_step_hyp_61424) (mul_ne_zero (hc0 1) (hc0 3)),
      combinatorics_graph_eq_lem_3852 v h_step_hyp_1454 h_step_hyp_61424, combinatorics_graph_eq_lem_3852 v (hc0 1) (hc0 3)]
    ring
  obtain ⟨mvpolyPolyDef_950, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (u k))
  have h_step_hyp_43444 : norm_le_lem w c = w (u mvpolyPolyDef_950) := by rw [hc, CombinatoricsGraphNs848.combinatorics_graph_eq_lem_2446]; exact hj1
  have h_step_hyp_5232 : IsPolynomialRingsIffPred48 (norm_le_lem w c) = IsPolynomialRingsIffPred48 (v (u mvpolyPolyDef_950)) := by
    rw [h_step_hyp_43444]; exact (h_abs_hyp_36 _ (hmem _ (combinatorics_graph_mem_lem_4 D δ u mvpolyPolyDef_950))).1
  have hP0 : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).2 (hc0 k)
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ k, c k = c 0 * c 1 * c 2 * c 3 := Fin.prod_univ_four _
  have complex_analytic_mem_of_cont_lem : IsPolynomialRingsIffPred48 (w (∏ k, c k)) = IsPolynomialRingsIffPred48 (v (c 0)) + IsPolynomialRingsIffPred48 (v (c 1)) + IsPolynomialRingsIffPred48 (v (c 2)) + IsPolynomialRingsIffPred48 (v (c 3)) := by
    rw [mvpoly_poly_tot_deg_le_lem_206,
      combinatorics_graph_eq_lem_3852 w (mul_ne_zero (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2)) (hc0 3),
      combinatorics_graph_eq_lem_3852 w (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2),
      combinatorics_graph_eq_lem_3852 w (hc0 0) (hc0 1), h_step_hyp_54044, h_step_hyp_54044, h_step_hyp_54044, h_step_hyp_54044]
  have h_prod_ne_zero_hyp : (∏ k, c k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc0 k
  rw [artin_galois_ne_zero_lem_252 h_ne_zero_hyp_1506 (pow_ne_zero _ val_fld_4070), abs_eq_lem_1354 val_fld_4070,
    combinatorics_graph_eq_lem_3852 w h_prod_ne_zero_hyp (pow_ne_zero _ h_lt_hyp_1466), Valuation.map_pow,
    abs_eq_lem_1354 ((Valuation.ne_zero_iff w).2 h_lt_hyp_1466), complex_analytic_mem_of_cont_lem, h_step_hyp_40136, h_step_hyp_37618, h_step_hyp_5232]
  have h_eq_hyp_8812 := hM mvpolyPolyDef_950
  obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := artin_galois_exists_of_submodule_matrix_lem
  have e0 := IsSumExistsPred28 0; have e1 := IsSumExistsPred28 1; have e2 := IsSumExistsPred28 2; have matrix_linear_eq_lem_9940 := IsSumExistsPred28 3
  have a0 := hA 0; have a2 := hA 2
  have hk : IsPolynomialRingsIffPred48 (v (c 0)) = IsPolynomialRingsIffPred48 (v (u ideal_zmod_eventually_lem)) ∨ IsPolynomialRingsIffPred48 (v (c 2)) = IsPolynomialRingsIffPred48 (v (u ideal_zmod_eventually_lem)) := by
    fin_cases linear_recurrence_eq_lem_476
    · exact .inl core_arithmetic_exists_lem_758
    · exact .inl (h_step_hyp_50660.trans core_arithmetic_exists_lem_758)
    · exact .inr core_arithmetic_exists_lem_758
    · exact .inr (h_step_hyp_1356.trans core_arithmetic_exists_lem_758)
  push_cast
  rcases hk with hk | hk
  · rcases a2 with a2 | a2
    · by_cases hs : IsPolynomialRingsIffPred48 (v (c 0 + c 1)) = IsPolynomialRingsIffPred48 (v (u ideal_zmod_eventually_lem))
      · have := h_le_hyp_11940 (by omega) (by omega); omega
      · omega
    · omega
  · rcases a0 with a0 | a0
    · by_cases hs : IsPolynomialRingsIffPred48 (v (c 0 + c 1)) = IsPolynomialRingsIffPred48 (v (u ideal_zmod_eventually_lem))
      · have := h_le_hyp_11940 (by omega) (by omega); omega
      · omega
    · omega

theorem combinatorics_graph_prop_lem_1500 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : IsCoreArithmeticExistsPred486 (C.S y) (C.q y d) (combinatoricsGraphDef_446 D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1)))
    (hn : MatrixLinearExpansionNs D ((C.S y).w d) (u ∘ σ)) :
    IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S y).w d) (u ∘ σ)) = 0 := by
  obtain ⟨i, n, hπ⟩ := combinatorics_graph_eq_lem_3708 σ
  set π := Equiv.swap (1 : Fin 4) i.succ with h_step_hyp_21618
  have hc : coreArithmeticDef_2112 i u = u ∘ π := rfl
  have hu := h_exists_hyp_20.ne
  have h2 : (C.S y).w d 2 < 1 := by
    have h := combinatorics_graph_lt_lem_84 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have h_step_hyp_3882 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ π) :=
    { eq := (Equiv.sum_comp π u).trans h_exists_hyp_20.eq
      ne := fun _ => h_exists_hyp_20.ne _
      off := fun _ _ h => h_exists_hyp_20.off _ _ (π.injective.ne h)
      core_arithmetic_exists_lem_1016 := have ⟨i, j, h⟩ := h_exists_hyp_20.core_arithmetic_exists_lem_1016; ⟨π.symm i, π.symm j, by simpa using h⟩ }
  obtain ⟨h_ne_zero_hyp_1972, h_step_hyp_46522, -⟩ := hG.1.2.1 K F D u h_exists_hyp_20 _ _ _ h2 hap hfr
  have h_eq_hyp_4138 := combinatorics_graph_prop_lem_836 hG K F D u h_exists_hyp_20 B C hT polynomial_rings_le_of_mvpoly_poly_lem_152 y d
  have h_step_hyp_30190 : AbelianHeightsNs112 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ π) := by
    intro σ' E h_exp_le_hyp_114
    rw [h_step_hyp_46522]
    exact h_eq_hyp_4138 (π * σ') E h_exp_le_hyp_114
  set w := (C.S y).w d with h_step_hyp_24272
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_exists_hyp_20.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨hnn, h_lt_hyp_516, h_eq_hyp_3280⟩ := hn
  have h_step_hyp_50398 : w (u (σ 0) + u (σ 1)) < w (u (σ 1)) := h_lt_hyp_516
  have h_step_hyp_27676 : w (u (σ 0) + u (σ 1)) < w (u (σ 3)) := h_eq_hyp_3280
  have h23 : w (u (σ 2)) = w (u (σ 3)) := by
    by_contra coeff_ne_zero_of_val_lem
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    have := Valuation.map_add_of_distinct_val w coeff_ne_zero_of_val_lem
    rw [e, Valuation.map_neg, this] at h_step_hyp_27676
    exact absurd h_step_hyp_27676 (not_lt.2 (le_max_right _ _))
  have hlt : ∀ k, w (u (σ 0) + u (σ 1)) < w (u (σ k)) := by
    intro k
    fin_cases k
    · simpa [hph] using h_step_hyp_50398
    · exact h_step_hyp_50398
    · simpa [h23] using h_step_hyp_27676
    · exact h_step_hyp_27676
  have h_step_hyp_4674 : w (u (π 0) + u (π 1)) = w (u (σ 0) + u (σ 1)) := by
    rcases combinatorics_graph_eq_lem_174 u σ π n hπ with e | e
    · rw [e]
    · rw [e, show u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) by linear_combination hs,
        Valuation.map_neg]
  have h_step_hyp_57202 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ π) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ π) := by
    rw [combinatorics_graph_eq_lem_3754 D w u hu σ π n hπ, combinatorics_graph_eq_lem_5424,
      ← combinatorics_graph_eq_lem_5424 D w u σ]
    exact hnn
  have h_step_hyp_15558 : MatrixLinearExpansionNs D w (u ∘ π) := by
    refine ⟨h_step_hyp_57202, ?_, ?_⟩
    · show w (u (π 0) + u (π 1)) < w (u (π 1))
      rw [h_step_hyp_4674, hπ]; exact hlt _
    · show w (u (π 0) + u (π 1)) < w (u (π 3))
      rw [h_step_hyp_4674, hπ]; exact hlt _
  obtain ⟨h_step_hyp_18944, h_step_hyp_15068⟩ := combinatorics_graph_eq_lem_5644 w u σ π n hπ hph h23
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ π) h_step_hyp_3882 _ _ _ h2 hap hfr h_step_hyp_30190 h_step_hyp_57202
  obtain ⟨hR, -⟩ := hti.2.2 h_step_hyp_15558
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have mvpoly_poly_supp_mem_lem_114 : 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ σ)) := combinatorics_graph_le_lem_2242 D u h_exists_hyp_20 B C σ y d hE
  have hep : 0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) := combinatorics_graph_le_lem_2522 D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B C y d hE
  rw [← h_step_hyp_46522 π, hR, combinatorics_graph_eq_lem_400 w u σ π n hπ, combinatorics_graph_eq_lem_5424]
    at matrix_linear_exists_of_mvpoly_poly_lem_80 h_ne_zero_hyp_1972
  have h_step_hyp_50964 : Arithmetic2.LevelSeven.prodDef_92 D w ((C.S y).δ d) (u ∘ π) ≠ 0 := fun h => h_ne_zero_hyp_1972 (by rw [h]; simp)
  have hjs : 0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.prodDef_92 D w ((C.S y).δ d) (u ∘ π)) :=
    combinatorics_graph_prop_lem_1506 D u h_exists_hyp_20 matrix_linear_eq_lem_8968 (C.S y) (C.q y d) d hE i h_step_hyp_15558 h_step_hyp_18944 h_step_hyp_15068 h_step_hyp_50964
  have hsep : matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ σ) * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ≠ 0 := fun h => h_ne_zero_hyp_1972 (by rw [h]; simp)
  rw [artin_galois_ne_zero_lem_252 (pow_ne_zero _ hsep) (pow_ne_zero _ h_step_hyp_50964), abs_eq_lem_1354 hsep,
    abs_eq_lem_1354 h_step_hyp_50964, artin_galois_ne_zero_lem_252 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at matrix_linear_exists_of_mvpoly_poly_lem_80
  push_cast at matrix_linear_exists_of_mvpoly_poly_lem_80
  omega

end CombinatoricsGraphNs664

theorem combinatorics_graph_prop_lem_1546 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : IsCoreArithmeticExistsPred486 (C.S y) (C.q y d) (combinatoricsGraphDef_446 D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S y).w d) (u ∘ σ)) = 0 := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := combinatorics_graph_lt_lem_84 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have h_step_hyp_1470 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) :=
    { eq := (Equiv.sum_comp σ u).trans h_exists_hyp_20.eq
      ne := fun _ => h_exists_hyp_20.ne _
      off := fun _ _ h => h_exists_hyp_20.off _ _ (σ.injective.ne h)
      core_arithmetic_exists_lem_1016 := have ⟨i, j, h⟩ := h_exists_hyp_20.core_arithmetic_exists_lem_1016; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
  obtain ⟨h_ne_zero_hyp_1972, h_step_hyp_46522, -⟩ := hG.1.2.1 K F D u h_exists_hyp_20 _ _ _ h2 hap hfr
  have h_eq_hyp_4138 := CombinatoricsGraphNs664.combinatorics_graph_prop_lem_836 hG K F D u h_exists_hyp_20 B C hT polynomial_rings_le_of_mvpoly_poly_lem_152 y d
  have h_step_hyp_34008 : AbelianHeightsNs112 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
    intro σ' E h_exp_le_hyp_114
    rw [h_step_hyp_46522]
    exact h_eq_hyp_4138 (σ * σ') E h_exp_le_hyp_114
  have h_step_hyp_19298 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D ((C.S y).w d) (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) (u ∘ σ) := by
    rw [combinatorics_graph_eq_lem_5424]
    exact CombinatoricsGraphNs664.combinatorics_graph_lt_lem_666 D u h_exists_hyp_20 (C.S y) σ (hz y) d
  by_cases hn : MatrixLinearExpansionNs D ((C.S y).w d) (u ∘ σ)
  · exact CombinatoricsGraphNs664.combinatorics_graph_prop_lem_1500 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 y d hE
      hph hn
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_step_hyp_1470 _ _ _ h2 hap hfr h_step_hyp_34008 h_step_hyp_19298
  obtain ⟨-, hR⟩ := hti.2.1 hn
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have mvpoly_poly_supp_mem_lem_114 := CombinatoricsGraphNs664.combinatorics_graph_le_lem_2242 D u h_exists_hyp_20 B C σ y d hE
  have hep := CombinatoricsGraphNs664.combinatorics_graph_le_lem_2522 D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B C y d hE
  rw [← combinatorics_graph_eq_lem_5424 D _ u σ] at hep
  rw [← h_step_hyp_46522 σ, hR] at matrix_linear_exists_of_mvpoly_poly_lem_80 h_ne_zero_hyp_1972
  have hsep : matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S y).w d) (u ∘ σ) * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D ((C.S y).w d) (u ∘ σ) ≠ 0 :=
    fun h => h_ne_zero_hyp_1972 (by rw [h]; simp)
  rw [abs_eq_lem_1354 hsep, artin_galois_ne_zero_lem_252 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at matrix_linear_exists_of_mvpoly_poly_lem_80
  push_cast at matrix_linear_exists_of_mvpoly_poly_lem_80
  omega

theorem combinatorics_graph_prop_lem_1402 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : IsCoreArithmeticExistsPred486 (C.S y) (C.q y d) (combinatoricsGraphDef_446 D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    nat_deg_exists_lem ((C.S y).w d) u (σ 0) = 0 := by
  have mvpoly_poly_supp_mem_lem_114 := combinatorics_graph_prop_lem_1546 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 y d hE hph
  set w := (C.S y).w d with h_step_hyp_24272
  have hu := h_exists_hyp_20.ne
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have val_fld_4070 : norm_le_lem w u ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu (σ 0)))) (hle _))
  simp only [Arithmetic2.LevelSeven.nat_deg_exists_lem]
  rcases (hle (σ 0)).lt_or_eq with hlt | heq
  · have hB' : max (w (u (σ 2))) (w (u (σ 3))) = norm_le_lem w u := by
      refine le_antisymm (max_le (hle _) (hle _)) (not_lt.1 fun h => ?_)
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => w (u i))
      have core_arithmetic_eq_lem_7230 : ∀ i, w (u (σ i)) < norm_le_lem w u := by
        intro i; fin_cases i
        · exact hlt
        · simpa [← hph] using hlt
        · exact lt_of_le_of_lt (le_max_left _ _) h
        · exact lt_of_le_of_lt (le_max_right _ _) h
      have := core_arithmetic_eq_lem_7230 (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      have hN : norm_le_lem w u = w (u j) := hj
      rw [← hN] at this
      exact lt_irrefl _ this
    have hs : matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ σ) = w (u (σ 0)) / norm_le_lem w u := by
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4
      rw [CombinatoricsGraphNs848.combinatorics_graph_eq_lem_2446]
      simp only [Function.comp_apply]
      rw [hB', ← hph, max_self, min_eq_left hlt.le]
    rw [hs] at mvpoly_poly_supp_mem_lem_114
    have h0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu _)
    have hm := artin_galois_ne_zero_lem_252 (div_ne_zero h0 val_fld_4070) val_fld_4070
    rw [div_mul_cancel₀ _ val_fld_4070] at hm
    omega
  · rw [heq]; simp

theorem CombinatoricsGraphNs664 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_le_lem_26 : ArtinGaloisNs28 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (x : C.V) (hx : IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ y, IsCombinatoricsGraphPropPred26 K (C.S y).polynomial_rings_lt_lem_158 u σ → C.height x ≤ C.height y) (matrixLinearDef_800 : K)
    (hka : (C.S x).polynomial_rings_lt_lem_158 ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.IsSumPrimeExistsPred2 x)
    (hneg : IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / u (σ 3))) < 0) (e : Σ y, (C.S y).Dir) (he : Below C x d e)
    (IsTensorLiouvillePropPred10 : ¬ ∃ e', C.Edge e e') :
    (k (σ 3) : ℤ) ∣ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) ∧
      (k (σ 2) : ℤ) ∣ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (u (σ 0) / u (σ 2))) := by
  have hu := h_exists_hyp_20.ne
  have hph : ∀ f, Below C x d f → C.height f.1 ≤ C.height x ∧
      (C.S f.1).w f.2 (u (σ 0)) = (C.S f.1).w f.2 (u (σ 1)) := by
    intro f hf
    induction hf with
    | refl =>
      exact ⟨le_rfl, combinatorics_graph_eq_lem_4126 D u h_exists_hyp_20 (C.S x) σ hx d
        (CombinatoricsGraphNs534 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx d) hneg⟩
    | @tail e f _ hst ih =>
      obtain ⟨hh, hw⟩ := ih
      obtain ⟨⟨y, d'⟩, matrix_linear_eq_zero_lem_1192, hlt, hf1⟩ := hst
      obtain ⟨f1, f2⟩ := f
      dsimp only at hf1 ⊢
      subst hf1
      have hg := combinatorics_graph_mem_lem_30 D u hu (σ 1) (σ 0) ((C.S e.1).δ e.2) (C.q e.1 e.2)
      obtain ⟨-, -, len, -, ht⟩ := C.edge _ _ matrix_linear_eq_zero_lem_1192
      obtain ⟨ho, hl, -⟩ := ht _ hg
      have hg0 : u (σ 1) / u (σ 0) ≠ 0 := div_ne_zero (hu _) (hu _)
      have h1 : (C.S e.1).w e.2 (u (σ 1) / u (σ 0)) = 1 := by
        rw [map_div₀, hw, div_self ((Valuation.ne_zero_iff _).2 (hu _))]
      rw [h1, norm_eventually_lem_12] at ho
      rw [h1, norm_eventually_lem_12, matrix_linear_eq_zero_lem_146] at hl
      have hy : (C.S f1).polynomial_rings_lt_lem_158 (u (σ 1) / u (σ 0)) = 1 := by
        refine combinatorics_graph_iff_lem_46 ((Valuation.ne_zero_iff _).2 hg0) one_ne_zero ?_ ?_
        · rw [← (C.S f1).size d', hl, matrix_linear_eq_zero_lem_146]; simp
        · rw [(C.S f1).prop_fld_810, norm_eventually_lem_12]
      have heq : (C.S f1).polynomial_rings_lt_lem_158 (u (σ 0)) = (C.S f1).polynomial_rings_lt_lem_158 (u (σ 1)) := by
        rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (hu _))] at hy
        exact hy.symm
      have hnb : ¬ IsCombinatoricsGraphPropPred26 K (C.S f1).polynomial_rings_lt_lem_158 u σ := fun hb => by
        have := artin_galois_exists_of_submodule_matrix_lem f1 hb; simp only at hlt; omega
      obtain ⟨q0, hfr, hlo⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 f1
      obtain ⟨c, hc⟩ :=
        combinatorics_graph_prop_lem_210 hG K F D u h_exists_hyp_20 (C.S f1) σ (hz f1) q0 hfr hlo hnb heq
      refine ⟨by simp only at hlt ⊢; omega, ?_⟩
      exact combinatorics_graph_eq_lem_4926 (C.S f1) (hu _) (hu _) heq c hc f2
  obtain ⟨-, hw⟩ := hph e he
  have h_step_hyp_11490 : ∀ i, IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (u (σ 0) / u i)) =
      nat_deg_exists_lem ((C.S e.1).w e.2) u (σ 0) - nat_deg_exists_lem ((C.S e.1).w e.2) u i := by
    intro i
    rw [combinatorics_graph_eq_lem_976 _ (hu _) (hu _)]
    simp only [Arithmetic2.LevelSeven.nat_deg_exists_lem]
    omega
  rcases C.kinds e.1 e.2 with hed | hF | hE
  · exact absurd hed IsTensorLiouvillePropPred10
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (u i)) = 0 := by
      intro i
      obtain ⟨hi, hi'⟩ := hR (u i) (hB (Or.inl ⟨i, rfl⟩))
      have a := (hR' _ hi).2.2.2
      have b := (hR' _ hi').2.2.2
      rw [← one_div, combinatorics_graph_eq_lem_976 _ one_ne_zero (hu _), Valuation.map_one,
        norm_eventually_lem_12] at b
      omega
    refine ⟨?_, ?_⟩
    · rw [combinatorics_graph_eq_lem_976 _ (hu _) (hu _), h0, h0]; simp
    · rw [combinatorics_graph_eq_lem_976 _ (hu _) (hu _), h0, h0]; simp
  · have h0 := combinatorics_graph_prop_lem_1402 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 e.1 e.2 hE hw
    refine ⟨?_, ?_⟩
    · rw [h_step_hyp_11490, h0, zero_sub, Int.dvd_neg]; exact log_height_le_lem_26 e.1 e.2 hE (σ 3)
    · rw [h_step_hyp_11490, h0, zero_sub, Int.dvd_neg]; exact log_height_le_lem_26 e.1 e.2 hE (σ 2)

theorem combinatorics_graph_dvd_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u)
    (x : C.V) (d : (C.S x).Dir) (hd : d ∉ C.IsSumPrimeExistsPred2 x) (i j : Fin 4) (m : ℤ)
    (IsTensorLiouvillePropPred10 : ∀ e, Below C x d e → (¬ ∃ e', C.Edge e e') → m ∣ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (u i / u j))) :
    m ∣ IsPolynomialRingsIffPred48 ((C.S x).w d (u i / u j)) :=
  tac_step_30 C _ (combinatorics_graph_mem_lem_30 D u hu i j) m (Below C x d)
    (fun _ e' he hlt hP _ => Relation.ReflTransGen.tail hP ⟨e', he, hlt, rfl⟩)
    (fun e hP => (Classical.em (∃ e', C.Edge e e')).imp id (IsTensorLiouvillePropPred10 e hP)) x d hd Relation.ReflTransGen.refl

end CombinatoricsGraphNs410

theorem combinatorics_graph_prop_lem_500 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (x : C.V) (hx : IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ) :
    ∃ matrixLinearDef_800 : K, (C.S x).polynomial_rings_lt_lem_158 ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1) < 1 := by
  have coeff_ne_zero_of_val_lem : (u (σ 0) + u (σ 1)) / u (σ 3) ≠ 0 :=
    div_ne_zero (h_exists_hyp_20.off (σ 0) (σ 1) (σ.injective.ne (by decide))) (h_exists_hyp_20.ne (σ 3))
  obtain ⟨matrixLinearDef_800, hk⟩ := CombinatoricsGraphNs410.combinatorics_graph_lt_lem_58 (C.S x) _ coeff_ne_zero_of_val_lem
    (CombinatoricsGraphNs410.CombinatoricsGraphNs534 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx)
  exact ⟨matrixLinearDef_800, by rw [div_mul_eq_div_div_swap]; exact hk⟩

theorem combinatorics_graph_prop_lem_356 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_le_lem_26 : ArtinGaloisNs28 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (x : C.V) (hx : IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ y, IsCombinatoricsGraphPropPred26 K (C.S y).polynomial_rings_lt_lem_158 u σ → C.height x ≤ C.height y) (matrixLinearDef_800 : K)
    (hka : (C.S x).polynomial_rings_lt_lem_158 ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.IsSumPrimeExistsPred2 x)
    (hneg : IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)))) < 0) :
    (Nat.lcm (k (σ 2)) (k (σ 3)) : ℤ) ∣
      IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)))) := by
  rw [CombinatoricsGraphNs410.combinatorics_graph_eq_lem_2794 D u h_exists_hyp_20 (C.S x) σ matrixLinearDef_800 hka d] at hneg ⊢
  have h3 : (k (σ 3) : ℤ) ∣ IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / u (σ 3))) :=
    CombinatoricsGraphNs410.combinatorics_graph_dvd_lem_16 h_exists_hyp_20.ne C x d hd _ _ _ fun e he IsTensorLiouvillePropPred10 =>
      (CombinatoricsGraphNs410.CombinatoricsGraphNs664 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT k hodd log_height_le_lem_26 σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx artin_galois_exists_of_submodule_matrix_lem matrixLinearDef_800
        hka d hd hneg e he IsTensorLiouvillePropPred10).1
  have h2 : (k (σ 2) : ℤ) ∣ IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / u (σ 2))) :=
    CombinatoricsGraphNs410.combinatorics_graph_dvd_lem_16 h_exists_hyp_20.ne C x d hd _ _ _ fun e he IsTensorLiouvillePropPred10 =>
      (CombinatoricsGraphNs410.CombinatoricsGraphNs664 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT k hodd log_height_le_lem_26 σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx artin_galois_exists_of_submodule_matrix_lem matrixLinearDef_800
        hka d hd hneg e he IsTensorLiouvillePropPred10).2
  rw [CombinatoricsGraphNs410.combinatorics_graph_eq_lem_2474 D u h_exists_hyp_20 (C.S x) σ hx d] at h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 h2) (Int.natCast_dvd.1 h3))

theorem combinatorics_graph_prop_lem_1178 (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_le_lem_26 : ArtinGaloisNs28 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u)
    (x : C.V) (hx : IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ y, IsCombinatoricsGraphPropPred26 K (C.S y).polynomial_rings_lt_lem_158 u σ → C.height x ≤ C.height y) (matrixLinearDef_800 : K)
    (hka : (C.S x).polynomial_rings_lt_lem_158 ((u (σ 0) + u (σ 1)) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.IsSumPrimeExistsPred2 x) (i : Fin 2)
    (hpos : 0 < IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) -
      algebraMap K F (![0, 1] i)))) :
    (k (σ (Fin.castLE (by norm_num) i)) : ℤ) ∣
      IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - algebraMap K F (![0, 1] i))) := by
  fin_cases i
  · change 0 < IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - algebraMap K F 0)) at hpos
    change (k (σ 0) : ℤ) ∣ IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - algebraMap K F 0))
    rw [(algebraMap K F).map_zero, sub_zero, CombinatoricsGraphNs410.combinatorics_graph_eq_lem_2794 D u h_exists_hyp_20 (C.S x) σ matrixLinearDef_800 hka d] at hpos ⊢
    exact CombinatoricsGraphNs410.combinatorics_graph_dvd_lem_16 h_exists_hyp_20.ne C x d hd _ _ _ fun e he IsTensorLiouvillePropPred10 =>
      CombinatoricsGraphNs410.combinatorics_graph_prop_lem_96 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT k hodd log_height_le_lem_26 σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx artin_galois_exists_of_submodule_matrix_lem matrixLinearDef_800
        hka d hd hpos e he IsTensorLiouvillePropPred10
  · change 0 < IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - algebraMap K F 1)) at hpos
    change (k (σ 1) : ℤ) ∣ IsPolynomialRingsIffPred48 ((C.S x).w d (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3)) - algebraMap K F 1))
    rw [(algebraMap K F).map_one, CombinatoricsGraphNs410.combinatorics_graph_eq_lem_376 D u h_exists_hyp_20 (C.S x) σ hx matrixLinearDef_800 hka d] at hpos ⊢
    exact CombinatoricsGraphNs410.combinatorics_graph_dvd_lem_16 h_exists_hyp_20.ne C x d hd _ _ _ fun e he IsTensorLiouvillePropPred10 =>
      CombinatoricsGraphNs410.combinatorics_graph_prop_lem_1100 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT k hodd log_height_le_lem_26 σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx artin_galois_exists_of_submodule_matrix_lem matrixLinearDef_800
        hka d hd hpos e he IsTensorLiouvillePropPred10

theorem CombinatoricsGraphNs410 (hM : IsWittSubspaceNePred6) (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_le_lem_26 : ArtinGaloisNs28 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ∃ q0, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧ AbelianHeightsNs112 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 u) (x : C.V) (hx : IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ y, IsCombinatoricsGraphPropPred26 K (C.S y).polynomial_rings_lt_lem_158 u σ → C.height x ≤ C.height y) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  obtain ⟨matrixLinearDef_800, hka⟩ := combinatorics_graph_prop_lem_500 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx
  obtain ⟨hg1, matrix_linear_mem_lem_2216⟩ := combinatorics_graph_lt_lem_466 D u h_exists_hyp_20 (C.S x).polynomial_rings_lt_lem_158 σ hx matrixLinearDef_800 hka
  have hl : Odd (Nat.lcm (k (σ 2)) (k (σ 3))) :=
    Odd.of_dvd_nat ((hodd _).mul (hodd _)) (Nat.lcm_dvd_mul _ _)
  have hc : ∀ i : Fin 2, (C.S x).polynomial_rings_lt_lem_158 (algebraMap K F (![(0 : K), 1] i)) ≤ 1 ∧ ∀ j, i ≠ j →
      (C.S x).polynomial_rings_lt_lem_158 (algebraMap K F (![(0 : K), 1] i - ![(0 : K), 1] j)) = 1 := by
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
  have key := hM K F D u h_exists_hyp_20 (C.S x) (C.IsSumPrimeExistsPred2 x) (u (σ 0) / (algebraMap K F matrixLinearDef_800 * u (σ 3))) 2
    ![0, 1] ![k (σ 0), k (σ 1)] (Nat.lcm (k (σ 2)) (k (σ 3))) (C.prop_fld_2232 x) hg1 matrix_linear_mem_lem_2216 hk hl hc
    (by norm_num) (fun d hd => ⟨fun hneg => combinatorics_graph_prop_lem_356 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT k
      hodd log_height_le_lem_26 σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx artin_galois_exists_of_submodule_matrix_lem matrixLinearDef_800 hka d hd hneg, fun i hpos => by
        have := combinatorics_graph_prop_lem_1178 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT k hodd log_height_le_lem_26 σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx artin_galois_exists_of_submodule_matrix_lem
          matrixLinearDef_800 hka d hd i hpos
        fin_cases i <;> simpa using this⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  push_cast at key ⊢
  linarith

theorem fourCycleEndpoints (hM : IsWittSubspaceNePred6) (hG : CoreArithmeticNs912) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (matrix_linear_eq_lem_8968 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic2.LevelSeven.ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (hT : MatrixLinearGradingNs2 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_le_lem_26 : ArtinGaloisNs28 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := combinatorics_graph_exists_lem_344 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT
  obtain ⟨x0, hx0⟩ := CombinatoricsGraphNs482 hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT σ hz polynomial_rings_le_of_mvpoly_poly_lem_152
  have hex : ∃ n, ∃ x, IsCombinatoricsGraphPropPred26 K (C.S x).polynomial_rings_lt_lem_158 u σ ∧ C.height x = n := ⟨_, x0, hx0, rfl⟩
  obtain ⟨x, hx, hxn⟩ := Nat.find_spec hex
  exact CombinatoricsGraphNs410 hM hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT k hodd log_height_le_lem_26 σ hz polynomial_rings_le_of_mvpoly_poly_lem_152 x hx
    (fun y hy => hxn ▸ Nat.find_min' hex ⟨y, hy, rfl⟩)

end CombinatoricsGraphNs848

open CombinatoricsGraphNs848 in
theorem CombinatoricsGraphNs848 : IsWittSubspaceEqPred1138 := by
  intro hG hM K F _ _ _ _ _ D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT IsConvexMeasureExistsPred82 k hk log_height_le_lem_26
  obtain ⟨i, hi⟩ := combinatorics_graph_prop_lem_690 K F D u h_exists_hyp_20 B C
    (fun w i j => combinatorics_graph_eq_lem_4906 K F D u h_exists_hyp_20 w i j) IsConvexMeasureExistsPred82
  have matrix_linear_eq_lem_13028 : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ (swap 1 i.succ : Perm (Fin 4))) <
      Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u := hi
  have hz2 : ∀ x, Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158
      (u ∘ (((swap 1 i.succ : Perm (Fin 4)) * combinatoricsGraphDef_478 : Perm (Fin 4)) : Fin 4 → Fin 4)) <
      Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u :=
    fun x => by rw [combinatorics_graph_eq_lem_2864]; exact matrix_linear_eq_lem_13028 x
  have h1 := fourCycleEndpoints hM hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT k hk.1 log_height_le_lem_26 _ matrix_linear_eq_lem_13028
  have h2 := fourCycleEndpoints hM hG K F D u h_exists_hyp_20 matrix_linear_eq_lem_8968 B hB C hT k hk.1 log_height_le_lem_26 _ hz2
  simp only [Perm.coe_mul, Function.comp_apply, combinatorics_graph_eq_lem_608, combinatorics_graph_eq_zero_lem_548, combinatorics_graph_eq_zero_lem_552, combinatorics_graph_eq_lem_448] at h2
  rcases hk.2.2 (swap 1 i.succ) with h | h <;> linarith

end Arithmetic2.LevelSeven
