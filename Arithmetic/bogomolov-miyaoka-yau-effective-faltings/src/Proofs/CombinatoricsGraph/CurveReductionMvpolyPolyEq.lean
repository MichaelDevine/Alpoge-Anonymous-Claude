module
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial
open scoped Polynomial.Bivariate

namespace CombinatoricsGraphNs782

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K} {n : ℕ}
  {w w' : K}

theorem mvpoly_poly_eq_lem_20 : CombinatoricsGraphNs782 F J x y n 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem mvpoly_poly_eq_lem : CombinatoricsGraphNs782 F J x y n 1 :=
  ⟨1, 1, by simp, by simp, by simp, by simp⟩

theorem eval {P : F[X][Y]} (hP : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size P ≤ n) :
    CombinatoricsGraphNs782 F J x y n (aevalAeval x y P) :=
  ⟨P, 1, hP, by simp, by simp, by simp⟩

theorem const {c : F} (hc : (coreArithmeticDef_1356 F J).size c ≤ n) : CombinatoricsGraphNs782 F J x y n (algebraMap F K c) := by
  refine ⟨C (C c), 1, ?_, by simp, by simp, by simp⟩
  exact ((coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4606 (C c)).trans (((coreArithmeticDef_1356 F J).core_arithmetic_le_lem_4606 c).trans hc)

theorem natCast {N : ℕ} (hN : N ≤ n) : CombinatoricsGraphNs782 F J x y n (N : K) := by
  have := const (x := x) (y := y) (K := K) (J := J) (((coreArithmeticDef_1356 F J).abs_le_lem_444 N).trans hN)
  rwa [map_natCast] at this

theorem mvpoly_poly_eq_lem_14 (h : CombinatoricsGraphNs782 F J x y n w) : CombinatoricsGraphNs782 F J x y n (-w) := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_hyp_604, hw⟩ := h
  refine ⟨-P, Q, by rwa [IsSubadditiveTensorNorm.polynomial_rings_eq_lem_5638], hQ, h_ne_zero_hyp_604, ?_⟩
  rw [map_neg, ← hw, neg_mul]

theorem core_arithmetic_eq_lem_90 (h : CombinatoricsGraphNs782 F J x y n w) : CombinatoricsGraphNs782 F J x y n w⁻¹ := by
  by_cases hw0 : w = 0
  · rw [hw0, inv_zero]
    exact mvpoly_poly_eq_lem_20
  · obtain ⟨P, Q, hP, hQ, h_ne_zero_hyp_604, hw⟩ := h
    have hP0 : aevalAeval x y P ≠ 0 := hw ▸ mul_ne_zero hw0 h_ne_zero_hyp_604
    exact ⟨Q, P, hQ, hP, hP0, by rw [← hw, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]⟩

private theorem combinatorics_graph_prop_lem_296 {m m' : ℕ} (h : CombinatoricsGraphNs782 F J x y m w) (h' : CombinatoricsGraphNs782 F J x y m' w') :
    CombinatoricsGraphNs782 F J x y (m + m' + 1) (w + w') := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_hyp_604, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', h_eq_hyp_802, hw'⟩ := h'
  refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, ?_, ?_⟩
  · have h0 : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size (P * Q' + P' * Q) ≤
        max ((coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size (P * Q')) ((coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size (P' * Q)) + 1 :=
      (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_le_lem_96 _ _
    have h1 := (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.polynomial_rings_eq_lem_6312 P Q'
    have h2 := (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.polynomial_rings_eq_lem_6312 P' Q
    omega
  · have := (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.polynomial_rings_eq_lem_6312 Q Q'
    omega
  · rw [map_mul]
    exact mul_ne_zero h_ne_zero_hyp_604 h_eq_hyp_802
  · rw [map_add, map_mul, map_mul, map_mul, ← hw, ← hw']
    ring

private theorem sum_eq_zero_lem_56 {m m' : ℕ} (h : CombinatoricsGraphNs782 F J x y m w) (h' : CombinatoricsGraphNs782 F J x y m' w') :
    CombinatoricsGraphNs782 F J x y (m + m') (w * w') := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_hyp_604, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', h_eq_hyp_802, hw'⟩ := h'
  refine ⟨P * P', Q * Q', ?_, ?_, ?_, ?_⟩
  · exact ((coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.polynomial_rings_eq_lem_6312 P P').trans (by omega)
  · exact ((coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.polynomial_rings_eq_lem_6312 Q Q').trans (by omega)
  · rw [map_mul]
    exact mul_ne_zero h_ne_zero_hyp_604 h_eq_hyp_802
  · rw [map_mul, map_mul, ← hw, ← hw']
    ring

private theorem combinatorics_graph_prop_lem_1104 {m : ℕ} (h : CombinatoricsGraphNs782 F J x y m w) (k : ℕ) :
    CombinatoricsGraphNs782 F J x y (k * m) (w ^ k) := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero]
    exact mvpoly_poly_eq_lem
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact sum_eq_zero_lem_56 ih h

private theorem sum_mem_lem_1858 {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, CombinatoricsGraphNs782 F J x y m (u a)) → CombinatoricsGraphNs782 F J x y (s.card * (m + 1)) (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.sum_empty]
    exact mvpoly_poly_eq_lem_20
  | @insert a s ha ih =>
    intro hu
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine (combinatorics_graph_prop_lem_296 (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

private theorem abelian_heights_eq_lem_2182 {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, CombinatoricsGraphNs782 F J x y m (u a)) → CombinatoricsGraphNs782 F J x y (s.card * m) (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.prod_empty]
    exact mvpoly_poly_eq_lem
  | @insert a s ha ih =>
    intro hu
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (sum_eq_zero_lem_56 (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {α : Type*}
include hG

private theorem submodule_matrix_abs_le_lem {m : ℕ} (hm : m ≤ (G^[i] b + 2) ^ 2) : m ≤ G^[i + 1] b :=
  hm.trans (hG.core_arithmetic_le_lem_5132 (x := G^[i] b + 2) (y := 2) le_rfl (by omega))

theorem up {j : ℕ} (h : CombinatoricsGraphNs782 F J x y (G^[i] b) w) (hij : i ≤ j) :
    CombinatoricsGraphNs782 F J x y (G^[j] b) w :=
  h.mono (hG.core_arithmetic_le_lem_2330 hij le_rfl)

theorem left : CombinatoricsGraphNs782 F J x y (G^[i + 1] b) x := by
  refine ⟨C X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_X]⟩
  exact ((coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4606 X).trans ((coreArithmeticDef_1356 F J).core_arithmetic_le_lem_3344.trans hG.matrix_linear_le_lem_14)

theorem right : CombinatoricsGraphNs782 F J x y (G^[i + 1] b) y := by
  refine ⟨X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_Y]⟩
  exact (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_3344.trans hG.matrix_linear_le_lem_14

theorem add (h : CombinatoricsGraphNs782 F J x y (G^[i] b) w) (h' : CombinatoricsGraphNs782 F J x y (G^[i] b) w') :
    CombinatoricsGraphNs782 F J x y (G^[i + 1] b) (w + w') :=
  (combinatorics_graph_prop_lem_296 h h').mono (submodule_matrix_abs_le_lem hG (by nlinarith))

theorem core_arithmetic_prop_lem_12 (h : CombinatoricsGraphNs782 F J x y (G^[i] b) w) (h' : CombinatoricsGraphNs782 F J x y (G^[i] b) w') :
    CombinatoricsGraphNs782 F J x y (G^[i + 1] b) (w - w') := by
  rw [sub_eq_add_neg]
  exact add hG h h'.mvpoly_poly_eq_lem_14

theorem mul (h : CombinatoricsGraphNs782 F J x y (G^[i] b) w) (h' : CombinatoricsGraphNs782 F J x y (G^[i] b) w') :
    CombinatoricsGraphNs782 F J x y (G^[i + 1] b) (w * w') :=
  (sum_eq_zero_lem_56 h h').mono (hG.log_le_lem_14 le_rfl le_rfl)

theorem core_arithmetic_eq_lem_300 (h : CombinatoricsGraphNs782 F J x y (G^[i] b) w) (h' : CombinatoricsGraphNs782 F J x y (G^[i] b) w') :
    CombinatoricsGraphNs782 F J x y (G^[i + 1] b) (w / w') := by
  rw [div_eq_mul_inv]
  exact mul hG h h'.core_arithmetic_eq_lem_90

theorem smul {c : F} (h : CombinatoricsGraphNs782 F J x y (G^[i] b) w) (hc : (coreArithmeticDef_1356 F J).size c ≤ G^[i] b) :
    CombinatoricsGraphNs782 F J x y (G^[i + 1] b) (c • w) := by
  rw [Algebra.smul_def]
  exact mul hG (const hc) h

theorem pow {k : ℕ} (h : CombinatoricsGraphNs782 F J x y (G^[i] b) w) (hk : k ≤ G^[i] b) :
    CombinatoricsGraphNs782 F J x y (G^[i + 1] b) (w ^ k) :=
  (combinatorics_graph_prop_lem_1104 h k).mono (hG.tensor_liouville_le_lem_8 hk le_rfl)

theorem core_arithmetic_prop_lem_8 {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, CombinatoricsGraphNs782 F J x y (G^[i] b) (u a)) :
    CombinatoricsGraphNs782 F J x y (G^[i + 1] b) (∑ a ∈ s, u a) :=
  (sum_mem_lem_1858 s hu).mono (submodule_matrix_abs_le_lem hG (by nlinarith [Nat.mul_le_mul_right (G^[i] b + 1) hs]))

theorem sum_prod_mem_of_mvpoly_poly_lem {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, CombinatoricsGraphNs782 F J x y (G^[i] b) (u a)) :
    CombinatoricsGraphNs782 F J x y (G^[i + 1] b) (∏ a ∈ s, u a) :=
  (abelian_heights_eq_lem_2182 s hu).mono (hG.tensor_liouville_le_lem_8 hs le_rfl)

theorem card_sum_eq_lem [Fintype α] {c : α → F} {u : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hc : ∀ a, (coreArithmeticDef_1356 F J).size (c a) ≤ G^[i] b) (hu : ∀ a, CombinatoricsGraphNs782 F J x y (G^[i] b) (u a)) :
    CombinatoricsGraphNs782 F J x y (G^[i + 2] b) (∑ a, c a • u a) :=
  core_arithmetic_prop_lem_8 hG (i := i + 1) (hG.up (hG.card_le_lem_1088 hα) (by omega)) fun a _ => smul hG (hu a) (hc a)

end CombinatoricsGraphNs782

end Arithmetic2.CurveReduction
