module
public import Proofs.AbelianHeights.CorollariesDetPrimeZmod
import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

namespace Corollaries

open Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private def abelianHeightsDef_180 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem combinatorics_graph_le_lem_1352 : abelianHeightsDef_344 = abelianHeightsDef_180 160 := rfl

private theorem prime_le_lem_72 {k l : ℕ} (h : k ≤ l) : abelianHeightsDef_180 k ≤ abelianHeightsDef_180 l :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

omit [Fact p.Prime] in
private theorem combinatorics_graph_le_lem_2852 (hp : abelianHeightsDef_344 ≤ p) : 10000000000 ≤ p := by
  have core_arithmetic_eq_lem_23628 : (10000000000 : ℕ) ≤ abelianHeightsDef_180 6 := by unfold abelianHeightsDef_180; norm_num
  rw [combinatorics_graph_le_lem_1352] at hp
  exact core_arithmetic_eq_lem_23628.trans ((prime_le_lem_72 (by norm_num)).trans hp)

omit [Fact p.Prime] in
private theorem combinatorics_graph_lt_lem_608 (hp : abelianHeightsDef_344 ≤ p) {N : ℕ} (hN : N ≤ 144) :
    (N + 1) ^ 2 ^ N < p := by
  have h1 : (N + 1) ^ 2 ^ N < (2 ^ 16) ^ 2 ^ N :=
    Nat.pow_lt_pow_left (by omega) (by positivity)
  have h2 : (2 ^ 16) ^ 2 ^ N = abelianHeightsDef_180 (N + 4) := by
    unfold abelianHeightsDef_180
    rw [← pow_mul, pow_add, mul_comm (2 ^ N)]
    norm_num
  rw [combinatorics_graph_le_lem_1352] at hp
  exact lt_of_lt_of_le (h2 ▸ h1) ((prime_le_lem_72 (by omega)).trans hp)

private theorem two_ne_zero' (h_le_hyp_6836 : 8 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

private theorem combinatorics_graph_ne_zero_of_zmod_lem {K : Type} [Field K] (ψ : AddChar (ZMod p) K) (x : ZMod p) :
    ψ x ≠ 0 := by
  intro h
  have := ψ.map_add_eq_mul x (-x)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this

private theorem combinatorics_graph_eq_zero_of_sum_zmod_lem {K : Type} [Field K] (ψ : AddChar (ZMod p) K)
    (hψ : ψ ≠ 1) (S : Finset (ZMod p)) (d : ZMod p → K)
    (h : ∀ x : ZMod p, ∑ f ∈ S, d f * ψ (f * x) = 0) : ∀ f ∈ S, d f = 0 := by
  classical
  have hinj : Function.Injective (fun f : ZMod p => (ψ.mulShift f).toMonoidHom) := by
    intro a b hab
    apply AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ)
    exact AddChar.toMonoidHomEquiv.injective hab
  have hli := (linearIndependent_monoidHom (Multiplicative (ZMod p)) K).comp _ hinj
  intro f hf
  refine linearIndependent_iff'.1 hli S d ?_ f hf
  funext x
  simpa [Finset.sum_apply, AddChar.mulShift_apply] using h (Multiplicative.toAdd x)

private theorem poly_zmod_ne_zero_lem {e₂ e₁ e₀ : ZMod p} (h : e₂ ≠ 0 ∨ e₁ ≠ 0 ∨ e₀ ≠ 0) :
    (Polynomial.C e₂ * Polynomial.X ^ 2 + Polynomial.C e₁ * Polynomial.X +
      Polynomial.C e₀ : Polynomial (ZMod p)) ≠ 0 := by
  intro h0
  have linear_recurrence_eq_lem_476 := congrArg (Polynomial.coeff · 0) h0
  have linear_recurrence_eq_lem_486 := congrArg (Polynomial.coeff · 1) h0
  have linear_recurrence_eq_lem_500 := congrArg (Polynomial.coeff · 2) h0
  simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  rcases h with h | h | h <;> contradiction

private theorem card_le_of_zmod_lem_42 {e₂ e₁ e₀ : ZMod p} (h : e₂ ≠ 0 ∨ e₁ ≠ 0 ∨ e₀ ≠ 0)
    (S : Finset (ZMod p)) (hS : ∀ x ∈ S, e₂ * x ^ 2 + e₁ * x + e₀ = 0) : S.card ≤ 2 := by
  classical
  have hP := poly_zmod_ne_zero_lem h
  have hsub : S ⊆ (Polynomial.C e₂ * Polynomial.X ^ 2 + Polynomial.C e₁ * Polynomial.X +
      Polynomial.C e₀ : Polynomial (ZMod p)).roots.toFinset := by
    intro x hx
    refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 ?_)
    change Polynomial.eval x _ = 0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact hS x hx
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_quadratic_le))

private theorem zmod_eq_of_lin_indep_lem_2 (D : Finset (Fin 3 → ZMod p)) (hD : ∀ d ∈ D, d ≠ 0)
    (hp : 2 * D.card + 3 < p) (h2 : (2 : ZMod p) ≠ 0) :
    ∃ η ζ : Fin 3 → ZMod p, η ⬝ᵥ η = 0 ∧ ζ ⬝ᵥ ζ = 0 ∧ η ⬝ᵥ ζ = 1 ∧ ∀ d ∈ D, d ⬝ᵥ η ≠ 0 := by
  classical
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  have hfac : ∀ d ∈ D, (Polynomial.C (d ⬝ᵥ ![-a, -b, 1]) * Polynomial.X ^ 2 +
      Polynomial.C (d ⬝ᵥ ![-2 * b, 2 * a, 0]) * Polynomial.X +
      Polynomial.C (d ⬝ᵥ ![a, b, 1]) : Polynomial (ZMod p)) ≠ 0 := by
    intro d hd
    apply poly_zmod_ne_zero_lem
    by_contra hcon
    push Not at hcon
    obtain ⟨e2, e1, e0⟩ := hcon
    rw [vec3_dotProduct] at e2 e1 e0
    simp only [Matrix.cons_val] at e2 e1 e0
    have linear_recurrence_eq_lem_476 : 2 * d 0 = 0 := by linear_combination (-a) * e0 + a * e2 + b * e1 + 2 * d 0 * hab
    have linear_recurrence_eq_lem_486 : 2 * d 1 = 0 := by linear_combination (-a) * e1 - b * e0 + b * e2 + 2 * d 1 * hab
    have linear_recurrence_eq_lem_500 : 2 * d 2 = 0 := by linear_combination e0 + e2
    apply hD d hd
    funext i
    fin_cases i
    · exact (mul_eq_zero.1 linear_recurrence_eq_lem_476).resolve_left h2
    · exact (mul_eq_zero.1 linear_recurrence_eq_lem_486).resolve_left h2
    · exact (mul_eq_zero.1 linear_recurrence_eq_lem_500).resolve_left h2
  have hq : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod p)) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.coeff · 0) h
    simp [Polynomial.coeff_X_pow] at h0
  let P : Polynomial (ZMod p) := (Polynomial.X ^ 2 + 1) *
    ∏ d ∈ D, (Polynomial.C (d ⬝ᵥ ![-a, -b, 1]) * Polynomial.X ^ 2 +
      Polynomial.C (d ⬝ᵥ ![-2 * b, 2 * a, 0]) * Polynomial.X + Polynomial.C (d ⬝ᵥ ![a, b, 1]))
  have hP : P ≠ 0 := mul_ne_zero hq (Finset.prod_ne_zero_iff.2 hfac)
  have IsPolyCoeffNatDegLePred6 : P.natDegree ≤ 2 + 2 * D.card := by
    refine (Polynomial.natDegree_mul_le).trans (add_le_add ?_ ?_)
    · compute_degree
    · refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc _ ≤ ∑ _d ∈ D, 2 := Finset.sum_le_sum fun d _ => Polynomial.natDegree_quadratic_le
        _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨r, hr⟩ : ∃ r : ZMod p, r ∉ P.roots.toFinset := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (ZMod p)).card ≤ P.roots.toFinset.card :=
      Finset.card_le_card fun u _ => hcon u
    have h2' : P.roots.toFinset.card ≤ P.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
    rw [Finset.card_univ, ZMod.card] at h1
    omega
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : P.eval r ≠ 0 := fun h => hr (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 h))
  simp only [P, Polynomial.eval_mul, Polynomial.eval_prod] at matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨h_eventually_hyp_10, h_eq_hyp_6872⟩ := mul_ne_zero_iff.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at h_eventually_hyp_10
  have hN : (2 * (1 + r ^ 2) ^ 2 : ZMod p) ≠ 0 :=
    mul_ne_zero h2 (pow_ne_zero _ (by rwa [add_comm]))
  refine ⟨![a * (1 - r ^ 2) - 2 * b * r, 2 * a * r + b * (1 - r ^ 2), 1 + r ^ 2],
    (2 * (1 + r ^ 2) ^ 2)⁻¹ • ![-(a * (1 - r ^ 2) - 2 * b * r), -(2 * a * r + b * (1 - r ^ 2)),
      1 + r ^ 2], ?_, ?_, ?_, fun d hd => ?_⟩
  · rw [vec3_dotProduct]
    simp only [Matrix.cons_val]
    linear_combination (1 + r ^ 2) ^ 2 * hab
  · rw [smul_dotProduct, dotProduct_smul, vec3_dotProduct]
    simp only [Matrix.cons_val, smul_eq_mul]
    linear_combination (2 * (1 + r ^ 2) ^ 2)⁻¹ * (2 * (1 + r ^ 2) ^ 2)⁻¹ * (1 + r ^ 2) ^ 2 * hab
  · rw [dotProduct_smul, vec3_dotProduct]
    simp only [Matrix.cons_val, smul_eq_mul]
    have : (a * (1 - r ^ 2) - 2 * b * r) * -(a * (1 - r ^ 2) - 2 * b * r) +
        (2 * a * r + b * (1 - r ^ 2)) * -(2 * a * r + b * (1 - r ^ 2)) +
        (1 + r ^ 2) * (1 + r ^ 2) = 2 * (1 + r ^ 2) ^ 2 := by
      linear_combination (-(1 + r ^ 2) ^ 2) * hab
    rw [this, inv_mul_cancel₀ hN]
  · have := Finset.prod_ne_zero_iff.1 h_eq_hyp_6872 d hd
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at this
    convert this using 1
    simp only [vec3_dotProduct, Matrix.cons_val]
    ring

private theorem combinatorics_graph_eq_of_matrix_zmod_lem_22 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : J.trace = 0)
    {g : SL(2, ZMod p)} (hg : g ∈ matrixZmodMatrixDef_20 J) :
    (J 1 0 * g 0 1 = J 0 1 * g 1 0 ∧ J 1 0 * g 1 1 = J 1 0 * g 0 0 - 2 * J 0 0 * g 1 0) ∨
      (J 1 0 * g 0 1 = -2 * J 0 0 * g 0 0 - J 0 1 * g 1 0 ∧
        J 1 0 * g 1 1 = -(J 1 0 * g 0 0)) := by
  rw [Matrix.trace_fin_two] at matrix_eq_zero_lem_168
  have h_step_hyp_13094 : J 1 1 = -J 0 0 := by linear_combination matrix_eq_zero_lem_168
  unfold matrixZmodMatrixDef_20 at hg
  rcases (Finset.mem_filter.1 hg).2 with h | h
  · left
    have e0 := congrFun (congrFun h 0) 0
    have e1 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
    rw [h_step_hyp_13094] at e1
    exact ⟨by linear_combination e0, by linear_combination e1⟩
  · right
    have e0 := congrFun (congrFun h 0) 0
    have e1 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at e0 e1
    rw [h_step_hyp_13094] at e1
    exact ⟨by linear_combination e0, by linear_combination e1⟩

private theorem combinatorics_graph_eq_of_matrix_zmod_lem_4 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : J.trace = 0)
    {g : SL(2, ZMod p)} (hg : g ∈ matrixZmodMatrixDef_20 J) :
    (J 1 0 * g 0 0 - J 0 0 * g 1 0) ^ 2 - (J 0 0 ^ 2 + J 0 1 * J 1 0) * g 1 0 ^ 2 = J 1 0 ^ 2 ∨
      (J 1 0 * g 0 0 - J 0 0 * g 1 0) ^ 2 - (J 0 0 ^ 2 + J 0 1 * J 1 0) * g 1 0 ^ 2 =
        -J 1 0 ^ 2 := by
  have diff_det_eq_of_matrix_lem_6 := g.2
  rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
  rcases combinatorics_graph_eq_of_matrix_zmod_lem_22 matrix_eq_zero_lem_168 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    linear_combination (J 1 0) ^ 2 * diff_det_eq_of_matrix_lem_6 - J 1 0 * g 0 0 * h2 + J 1 0 * g 1 0 * h1
  · right
    linear_combination -(J 1 0) ^ 2 * diff_det_eq_of_matrix_lem_6 + J 1 0 * g 0 0 * h2 - J 1 0 * g 1 0 * h1

private theorem combinatorics_graph_eq_of_matrix_zmod_lem_18 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : J.trace = 0)
    (h_lt_hyp_822 : J 1 0 ≠ 0) (h2 : (2 : ZMod p) ≠ 0) {g₁ g₂ : SL(2, ZMod p)}
    (h₁ : g₁ ∈ matrixZmodMatrixDef_20 J) (h₂ : g₂ ∈ matrixZmodMatrixDef_20 J) (ha : g₁ 0 0 = g₂ 0 0)
    (hc : g₁ 1 0 = g₂ 1 0) : g₁ = g₂ := by
  have hd₁ := g₁.2
  have hd₂ := g₂.2
  rw [Matrix.det_fin_two] at hd₁ hd₂
  rw [← ha, ← hc] at hd₂
  have h_step_hyp_16344 : ∀ {x y : ZMod p}, 2 * J 1 0 = x - y → x = y → False := fun hxy h => by
    rw [h, sub_self] at hxy
    exact mul_ne_zero h2 h_lt_hyp_822 hxy
  have key : g₁ 0 1 = g₂ 0 1 ∧ g₁ 1 1 = g₂ 1 1 := by
    rcases combinatorics_graph_eq_of_matrix_zmod_lem_22 matrix_eq_zero_lem_168 h₁ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases combinatorics_graph_eq_of_matrix_zmod_lem_22 matrix_eq_zero_lem_168 h₂ with ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ | ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ <;> simp only [← ha, ← hc] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    · exact ⟨mul_left_cancel₀ h_lt_hyp_822 (by rw [a1, mvpoly_poly_eq_lem_1986]), mul_left_cancel₀ h_lt_hyp_822 (by rw [a2, polynomial_rings_eq_lem_4406])⟩
    · exfalso
      have : 2 * J 1 0 = 0 := by
        linear_combination (-J 1 0) * hd₁ + (-J 1 0) * hd₂ + g₁ 0 0 * a2 + g₁ 0 0 * polynomial_rings_eq_lem_4406 -
          g₁ 1 0 * a1 - g₁ 1 0 * mvpoly_poly_eq_lem_1986
      exact mul_ne_zero h2 h_lt_hyp_822 this
    · exfalso
      have : 2 * J 1 0 = 0 := by
        linear_combination (-J 1 0) * hd₁ + (-J 1 0) * hd₂ + g₁ 0 0 * a2 + g₁ 0 0 * polynomial_rings_eq_lem_4406 -
          g₁ 1 0 * a1 - g₁ 1 0 * mvpoly_poly_eq_lem_1986
      exact mul_ne_zero h2 h_lt_hyp_822 this
    · exact ⟨mul_left_cancel₀ h_lt_hyp_822 (by rw [a1, mvpoly_poly_eq_lem_1986]), mul_left_cancel₀ h_lt_hyp_822 (by rw [a2, polynomial_rings_eq_lem_4406])⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hc, key.1, key.2]

private theorem combinatorics_graph_mem_of_matrix_zmod_lem {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodMatrixDef_20 J) : -g ∈ matrixZmodMatrixDef_20 J := by
  unfold matrixZmodMatrixDef_20 at hg ⊢
  rw [Finset.mem_filter] at hg ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hg.2 with h | h
  · left
    simp [h]
  · right
    simp [h]


private theorem card_le_of_matrix_zmod_lem_4 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : J.trace = 0)
    (hD : J 0 0 ^ 2 + J 0 1 * J 1 0 ≠ 0) (h_lt_hyp_822 : J 1 0 ≠ 0) (h2 : (2 : ZMod p) ≠ 0)
    {s : Finset SL(2, ZMod p)} (hs : s ⊆ matrixZmodMatrixDef_20 J) (mvpoly_poly_supp_mem_lem_114 : ∀ g ∈ s, g 1 0 ≠ 0)
    {B e : ZMod p} (hB : B ≠ 0) (he : e ≠ 0) (f : ZMod p) :
    (s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f).card ≤ 4 := by
  classical
  have hmem : ∀ g ∈ s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f,
      g ∈ matrixZmodMatrixDef_20 J ∧ 2 * g 0 0 * B - 2 * e = f * g 1 0 := by
    intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨hs hg.1, ?_⟩
    rw [← hg.2, div_mul_cancel₀ _ (mvpoly_poly_supp_mem_lem_114 g hg.1)]
  have hinj : Set.InjOn (fun g : SL(2, ZMod p) => g 1 0)
      (s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f) := by
    intro g hg g' hg' hcc
    obtain ⟨hn, hl⟩ := hmem g hg
    obtain ⟨hn', hl'⟩ := hmem g' hg'
    simp only at hcc
    have ha : g 0 0 = g' 0 0 := by
      rw [hcc] at hl
      have : (2 * B) * g 0 0 = (2 * B) * g' 0 0 := by linear_combination hl - hl'
      exact mul_left_cancel₀ (mul_ne_zero h2 hB) this
    exact combinatorics_graph_eq_of_matrix_zmod_lem_18 matrix_eq_zero_lem_168 h_lt_hyp_822 h2 hn hn' ha hcc
  set w := J 1 0 * f - 2 * B * J 0 0 with hw
  set D := J 0 0 ^ 2 + J 0 1 * J 1 0 with h_step_hyp_8568
  have hnz : w ^ 2 - 4 * B ^ 2 * D ≠ 0 ∨ 4 * e * J 1 0 * w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hw0 : w = 0 := by
      rcases mul_eq_zero.1 hcon.2 with h | h
      · exfalso
        exact mul_ne_zero (mul_ne_zero h4 he) h_lt_hyp_822 h
      · exact h
    rw [hw0] at hcon
    have : -(4 * B ^ 2) * D = 0 := by linear_combination hcon.1
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero h4 (pow_ne_zero 2 hB))) hD this
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ g ∈ s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f,
      (w ^ 2 - 4 * B ^ 2 * D) * g 1 0 ^ 2 + 4 * e * J 1 0 * w * g 1 0 +
          (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2) = 0 ∨
        (w ^ 2 - 4 * B ^ 2 * D) * g 1 0 ^ 2 + 4 * e * J 1 0 * w * g 1 0 +
          (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2) = 0 := by
    intro g hg
    obtain ⟨hn, hl⟩ := hmem g hg
    rcases combinatorics_graph_eq_of_matrix_zmod_lem_4 matrix_eq_zero_lem_168 hn with hc | hc
    · left
      linear_combination (4 * B ^ 2) * hc - J 1 0 * (J 1 0 * (f * g 1 0 + 2 * e) -
        2 * B * J 0 0 * g 1 0 + 2 * B * (J 1 0 * g 0 0 - J 0 0 * g 1 0)) * hl
    · right
      linear_combination (4 * B ^ 2) * hc - J 1 0 * (J 1 0 * (f * g 1 0 + 2 * e) -
        2 * B * J 0 0 * g 1 0 + 2 * B * (J 1 0 * g 0 0 - J 0 0 * g 1 0)) * hl
  rw [← Finset.card_image_of_injOn hinj]
  set T := (s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f).image fun g => g 1 0
  have hT : T ⊆ T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
        (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2) = 0) ∪
      T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
        (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2) = 0) := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
    rcases witt_subspace_prop_of_mvpoly_poly_lem_138 g hg with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
  have h_step_hyp_25994 : ∀ e₀ : ZMod p, w ^ 2 - 4 * B ^ 2 * D ≠ 0 ∨ 4 * e * J 1 0 * w ≠ 0 ∨ e₀ ≠ 0 :=
    fun _ => hnz.elim Or.inl fun h => Or.inr (Or.inl h)
  refine (Finset.card_le_card hT).trans ((Finset.card_union_le _ _).trans ?_)
  have linear_recurrence_eq_lem_486 := card_le_of_zmod_lem_42 (h_step_hyp_25994 (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2))
    (T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
      (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2) = 0)) fun x hx => (Finset.mem_filter.1 hx).2
  have linear_recurrence_eq_lem_500 := card_le_of_zmod_lem_42 (h_step_hyp_25994 (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2))
    (T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
      (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2) = 0)) fun x hx => (Finset.mem_filter.1 hx).2
  omega

private theorem combinatorics_graph_prop_of_matrix_zmod_lem {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : J.trace = 0)
    (h_lt_hyp_822 : J 1 0 ≠ 0) (h2 : (2 : ZMod p) ≠ 0) {s : Finset SL(2, ZMod p)}
    (hs : s ⊆ matrixZmodMatrixDef_20 J) (hsg : ∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s)
    {V : Finset (Fin 3 → ZMod p)} {ν : ZMod p} (hν : ν ≠ 0) (h_mem_hyp_1398 : ∀ v ∈ V, v ⬝ᵥ v = ν)
    {η : Fin 3 → ZMod p}
    (hgen : ∀ v ∈ V, ∀ v' ∈ V, ∀ κ : ZMod p, κ ^ 4 = 1 → v' - κ • v ≠ 0 →
      (v' - κ • v) ⬝ᵥ η ≠ 0)
    {B : ZMod p} {g g' : SL(2, ZMod p)} {v v' : Fin 3 → ZMod p} (hg : g ∈ s) (hg' : g' ∈ s)
    (core_arithmetic_eq_lem_15176 : v ∈ V) (hv' : v' ∈ V)
    (hα : (2 * g 0 0 * B - 2 * (v ⬝ᵥ η)) / g 1 0 = (2 * g' 0 0 * B - 2 * (v' ⬝ᵥ η)) / g' 1 0)
    (hr : -g 0 0 / g 1 0 = -g' 0 0 / g' 1 0) : g = g' ∧ v = v' := by
  obtain ⟨hc, hng⟩ := hsg g hg
  obtain ⟨hc', -⟩ := hsg g' hg'
  rw [div_eq_div_iff hc hc'] at hα hr
  have hac : g 0 0 * g' 1 0 = g' 0 0 * g 1 0 := by linear_combination -hr
  have h_val_hyp_118 : (v' ⬝ᵥ η) * g 1 0 = (v ⬝ᵥ η) * g' 1 0 := by
    have : 2 * ((v' ⬝ᵥ η) * g 1 0 - (v ⬝ᵥ η) * g' 1 0) = 0 := by
      linear_combination hα - 2 * B * hac
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  have hJ2 : J 1 0 ^ 2 ≠ 0 := pow_ne_zero 2 h_lt_hyp_822
  have hsq : g' 1 0 ^ 2 = g 1 0 ^ 2 ∨ g' 1 0 ^ 2 = -g 1 0 ^ 2 := by
    have hk : g' 1 0 ^ 2 * ((J 1 0 * g 0 0 - J 0 0 * g 1 0) ^ 2 -
        (J 0 0 ^ 2 + J 0 1 * J 1 0) * g 1 0 ^ 2) = g 1 0 ^ 2 * ((J 1 0 * g' 0 0 -
        J 0 0 * g' 1 0) ^ 2 - (J 0 0 ^ 2 + J 0 1 * J 1 0) * g' 1 0 ^ 2) := by
      linear_combination J 1 0 * (g' 1 0 * (J 1 0 * g 0 0 - J 0 0 * g 1 0) +
        g 1 0 * (J 1 0 * g' 0 0 - J 0 0 * g' 1 0)) * hac
    rcases combinatorics_graph_eq_of_matrix_zmod_lem_4 matrix_eq_zero_lem_168 (hs hg) with h1 | h1 <;>
      rcases combinatorics_graph_eq_of_matrix_zmod_lem_4 matrix_eq_zero_lem_168 (hs hg') with h_eq_hyp_8490 | h_eq_hyp_8490 <;> rw [h1, h_eq_hyp_8490] at hk
    · exact Or.inl (mul_right_cancel₀ hJ2 hk)
    · exact Or.inr (mul_right_cancel₀ hJ2 (by linear_combination hk))
    · exact Or.inr (mul_right_cancel₀ hJ2 (by linear_combination -hk))
    · exact Or.inl (mul_right_cancel₀ hJ2 (by linear_combination -hk))
  have h_le_hyp_1802 : (g' 1 0 / g 1 0) ^ 4 = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 4 hc)]
    have matrix_linear_eq_lem_662 : ∀ x : ZMod p, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
    rw [matrix_linear_eq_lem_662, matrix_linear_eq_lem_662]
    rcases hsq with h | h <;> rw [h]
    ring
  have hu : v' - (g' 1 0 / g 1 0) • v = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    apply hgen v core_arithmetic_eq_lem_15176 v' hv' _ h_le_hyp_1802 coeff_ne_zero_of_val_lem
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp
    linear_combination h_val_hyp_118
  have h_eq_hyp_9068 : v' = (g' 1 0 / g 1 0) • v := sub_eq_zero.1 hu
  have h_step_hyp_44066 : g' 1 0 ^ 2 = g 1 0 ^ 2 := by
    have h := h_mem_hyp_1398 v' hv'
    rw [h_eq_hyp_9068, smul_dotProduct, dotProduct_smul, h_mem_hyp_1398 v core_arithmetic_eq_lem_15176, smul_eq_mul, smul_eq_mul] at h
    have : ((g' 1 0 / g 1 0) ^ 2 - 1) * ν = 0 := by linear_combination h
    have hk := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hν)
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hc)] at hk
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_step_hyp_44066 with h | h
  · have ha : g 0 0 = g' 0 0 := by
      rw [h] at hac
      exact mul_right_cancel₀ hc hac
    refine ⟨combinatorics_graph_eq_of_matrix_zmod_lem_18 matrix_eq_zero_lem_168 h_lt_hyp_822 h2 (hs hg) (hs hg') ha h.symm, ?_⟩
    rw [h_eq_hyp_9068, h, div_self hc, one_smul]
  · exfalso
    have ha : g' 0 0 = -g 0 0 := by
      rw [h] at hac
      have : (g' 0 0 + g 0 0) * g 1 0 = 0 := by linear_combination -hac
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_right hc)
    have hneg : g' = -g := combinatorics_graph_eq_of_matrix_zmod_lem_18 matrix_eq_zero_lem_168 h_lt_hyp_822 h2 (hs hg') (combinatorics_graph_mem_of_matrix_zmod_lem (hs hg))
      (by simp [ha]) (by simp [h])
    exact hng (hneg ▸ hg')

private theorem combinatorics_graph_eq_of_zmod_lem_90 {η ζ : Fin 3 → ZMod p} (h_step_hyp_61458 : η ⬝ᵥ η = 0) (h_step_hyp_47980 : ζ ⬝ᵥ ζ = 0)
    (h_step_hyp_13350 : η ⬝ᵥ ζ = 1) (B σ t : ZMod p) :
    (B • ζ + σ • η + t • crossProduct η ζ) ⬝ᵥ (B • ζ + σ • η + t • crossProduct η ζ) =
      2 * B * σ - t ^ 2 ∧ (B • ζ + σ • η + t • crossProduct η ζ) ⬝ᵥ η = B := by
  have h_step_hyp_44520 : crossProduct η ζ ⬝ᵥ crossProduct η ζ = -1 := by
    rw [cross_dot_cross, h_step_hyp_61458, h_step_hyp_47980, dotProduct_comm ζ η, h_step_hyp_13350]
    ring
  have h1 : η ⬝ᵥ crossProduct η ζ = 0 := dot_self_cross η ζ
  have h2 : ζ ⬝ᵥ crossProduct η ζ = 0 := dot_cross_self η ζ
  have h_eq_hyp_8490 : crossProduct η ζ ⬝ᵥ η = 0 := by rw [dotProduct_comm]; exact h1
  have h2' : crossProduct η ζ ⬝ᵥ ζ = 0 := by rw [dotProduct_comm]; exact h2
  have h_step_hyp_61266 : ζ ⬝ᵥ η = 1 := by rw [dotProduct_comm]; exact h_step_hyp_13350
  constructor
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h_step_hyp_61458, h_step_hyp_47980, h_step_hyp_44520, h1, h2, h_eq_hyp_8490, h2', h_step_hyp_13350, h_step_hyp_61266]
    ring
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, h_step_hyp_61458, h_eq_hyp_8490, h_step_hyp_61266]
    ring

theorem combinatorics_graph_eq_lem_190 : IsAbelianHeightsEqPred574 := by
  intro h_step_hyp_63126 p _ K _ ψ J s V Z ν c hψ hp matrix_eq_zero_lem_168 h_lt_hyp_822 hs hsne hsg h_nonempty_hyp_18 hVc hν h_mem_hyp_1398 IsConvexMeasureExistsPred82 hc
  classical
  have h_ne_zero_hyp_928 := combinatorics_graph_le_lem_2852 hp
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' (by omega)
  have matrix_linear_mem_lem_1702 : J.trace = 0 := matrix_eq_zero_lem_168.1
  have hD : J 0 0 ^ 2 + J 0 1 * J 1 0 ≠ 0 := by
    have diff_det_eq_of_matrix_lem_6 := matrix_eq_zero_lem_168.2.1
    have h_step_hyp_2966 := matrix_linear_mem_lem_1702
    rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
    rw [Matrix.trace_fin_two] at h_step_hyp_2966
    intro h
    apply diff_det_eq_of_matrix_lem_6
    linear_combination J 0 0 * h_step_hyp_2966 - h
  have h_poly_card_le_hyp : (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset.card ≤ 4 :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have h_iff_hyp_38 : ∀ κ : ZMod p, κ ^ 4 = 1 → κ ∈ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset :=
    fun κ h => by rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]; exact h
  have h_poly_zmod_hyp : ((V ∪ (V ×ˢ V ×ˢ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset).image
      fun w => w.2.1 - w.2.2 • w.1).filter (· ≠ 0)).card ≤ 36 + 36 * (36 * 4) := by
    refine (Finset.card_filter_le _ _).trans
      ((Finset.card_union_le _ _).trans (add_le_add hVc ?_))
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product]
    exact Nat.mul_le_mul hVc (Nat.mul_le_mul hVc h_poly_card_le_hyp)
  obtain ⟨η, ζ, h_step_hyp_61458, h_step_hyp_47980, h_step_hyp_13350, hgen⟩ := zmod_eq_of_lin_indep_lem_2 ((V ∪ (V ×ˢ V ×ˢ
    (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset).image fun w => w.2.1 - w.2.2 • w.1).filter
      (· ≠ 0))
    (fun d hd => (Finset.mem_filter.1 hd).2) (by omega) h2
  have h_ne_zero_hyp_1858 : ∀ v ∈ V, v ≠ 0 := fun v core_arithmetic_eq_lem_15176 h0 => hν (by rw [← h_mem_hyp_1398 v core_arithmetic_eq_lem_15176, h0, zero_dotProduct])
  have h_ne_zero_hyp_26 : ∀ v ∈ V, v ⬝ᵥ η ≠ 0 := fun v core_arithmetic_eq_lem_15176 =>
    hgen v (Finset.mem_filter.2 ⟨Finset.mem_union_left _ core_arithmetic_eq_lem_15176, h_ne_zero_hyp_1858 v core_arithmetic_eq_lem_15176⟩)
  have h_step_hyp_46490 : ∀ v ∈ V, ∀ v' ∈ V, ∀ κ : ZMod p, κ ^ 4 = 1 → v' - κ • v ≠ 0 →
      (v' - κ • v) ⬝ᵥ η ≠ 0 := fun v core_arithmetic_eq_lem_15176 v' hv' κ hκ coeff_ne_zero_of_val_lem =>
    hgen _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2
      ⟨(v, v', κ), Finset.mem_product.2 ⟨core_arithmetic_eq_lem_15176, Finset.mem_product.2 ⟨hv', h_iff_hyp_38 κ hκ⟩⟩, rfl⟩), coeff_ne_zero_of_val_lem⟩)
  obtain ⟨B, -, h_le_hyp_9770⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := insert 0 (Z.image fun z => z ⬝ᵥ η)) (t := Finset.univ) (by
      rw [Finset.card_univ, ZMod.card]
      have := Finset.card_image_le (s := Z) (f := fun z => z ⬝ᵥ η)
      exact (Finset.card_insert_le _ _).trans_lt (by omega))
  have hB0 : B ≠ 0 := fun h => h_le_hyp_9770 (h ▸ Finset.mem_insert_self _ _)
  have h_step_hyp_11636 : ∀ z ∈ Z, z ⬝ᵥ η ≠ B := fun z hz h =>
    h_le_hyp_9770 (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨z, hz, h⟩))
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨α, hα⟩ : ∃ α : SL(2, ZMod p) × (Fin 3 → ZMod p) → ZMod p,
      ∀ q, α q = (2 * q.1 0 0 * B - 2 * (q.2 ⬝ᵥ η)) / q.1 1 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : SL(2, ZMod p) × (Fin 3 → ZMod p) → ZMod p × ZMod p,
      ∀ q, χ q = (-q.1 0 0 / q.1 1 0, -2 * (q.2 ⬝ᵥ crossProduct η ζ) / q.1 1 0) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : SL(2, ZMod p) × (Fin 3 → ZMod p) → K,
      ∀ q, C q = c q.1 q.2 * ψ (-2 * B * (q.2 ⬝ᵥ ζ) / q.1 1 0) := ⟨_, fun _ => rfl⟩
  have h_step_hyp_52800 : ∀ σ t : ZMod p, ∑ q ∈ s ×ˢ V,
      (C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t)) * ψ (α q * σ) = 0 := by
    intro σ t
    obtain ⟨hxx, h_le_hyp_5432⟩ := combinatorics_graph_eq_of_zmod_lem_90 h_step_hyp_61458 h_step_hyp_47980 h_step_hyp_13350 B σ t
    have h_step_hyp_54742 : B • ζ + σ • η + t • crossProduct η ζ ∉ Z := fun h => h_step_hyp_11636 _ h h_le_hyp_5432
    refine Eq.trans ?_ (core_arithmetic_eq_lem_7230 _ h_step_hyp_54742)
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun v _ => ?_
    have hcg := (hsg g hg).1
    have hx : (B • ζ + σ • η + t • crossProduct η ζ) ⬝ᵥ v =
        B * (v ⬝ᵥ ζ) + σ * (v ⬝ᵥ η) + t * (v ⬝ᵥ crossProduct η ζ) := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm ζ, dotProduct_comm η, dotProduct_comm (crossProduct η ζ)]
    have h_step_hyp_24144 : (g 0 0 * (2 * B * σ - t ^ 2) - 2 * (B * (v ⬝ᵥ ζ) + σ * (v ⬝ᵥ η) +
        t * (v ⬝ᵥ crossProduct η ζ))) / g 1 0 = -2 * B * (v ⬝ᵥ ζ) / g 1 0 +
          (-g 0 0 / g 1 0 * t ^ 2 + -2 * (v ⬝ᵥ crossProduct η ζ) / g 1 0 * t) +
          (2 * g 0 0 * B - 2 * (v ⬝ᵥ η)) / g 1 0 * σ := by
      field_simp
      ring
    rw [hxx, hx, h_step_hyp_24144]
    simp only [hC, hχ, hα, AddChar.map_add_eq_mul]
    ring
  obtain ⟨g₀, hg₀⟩ := hsne
  obtain ⟨v₀, hv₀⟩ := h_nonempty_hyp_18
  have hq₀ : (g₀, v₀) ∈ s ×ˢ V := Finset.mem_product.2 ⟨hg₀, hv₀⟩
  have h_frequently_hyp : ∀ t : ZMod p, ∑ q ∈ (s ×ˢ V).filter fun q => α q = α (g₀, v₀),
      C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t) = 0 := by
    intro t
    have hsplit : ∀ σ : ZMod p, ∑ f ∈ (s ×ˢ V).image α,
        (∑ q ∈ (s ×ˢ V).filter fun q => α q = f, C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t)) *
          ψ (f * σ) = 0 := by
      intro σ
      refine Eq.trans ?_ ((Finset.sum_fiberwise_of_maps_to
        (fun q hq => Finset.mem_image_of_mem α hq) _).trans (h_step_hyp_52800 σ t))
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [(Finset.mem_filter.1 hq).2]
    exact combinatorics_graph_eq_zero_of_sum_zmod_lem ψ hψ ((s ×ˢ V).image α)
      (fun f => ∑ q ∈ (s ×ˢ V).filter fun q => α q = f, C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t))
      hsplit (α (g₀, v₀)) (Finset.mem_image_of_mem α hq₀)
  have h_card_le_hyp_56 : ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).card ≤ 144 := by
    have hsub : (s ×ˢ V).filter (fun q => α q = α (g₀, v₀)) ⊆ V.biUnion fun v =>
        (s.filter fun g => α (g, v) = α (g₀, v₀)).image fun g => (g, v) := by
      intro q hq
      obtain ⟨h_ideal_hyp_104, h_step_hyp_47564⟩ := Finset.mem_filter.1 hq
      obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := Finset.mem_product.1 h_ideal_hyp_104
      exact Finset.mem_biUnion.2
        ⟨q.2, norm_le_lem_540, Finset.mem_image.2 ⟨q.1, Finset.mem_filter.2 ⟨polynomial_rings_eq_lem_774, h_step_hyp_47564⟩, rfl⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ v ∈ V, ((s.filter fun g => α (g, v) = α (g₀, v₀)).image fun g => (g, v)).card
        ≤ ∑ _v ∈ V, 4 := Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => by
          refine Finset.card_image_le.trans ?_
          simp only [hα]
          exact card_le_of_matrix_zmod_lem_4 matrix_linear_mem_lem_1702 hD h_lt_hyp_822 h2 hs (fun g hg => (hsg g hg).1) hB0 (h_ne_zero_hyp_26 v core_arithmetic_eq_lem_15176) _
      _ = 4 * V.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 144 := by omega
  have matrix_linear_le_lem_796 : ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).filter (fun q => χ q = χ (g₀, v₀)) =
      {(g₀, v₀)} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h_ideal_hyp_104, h_step_hyp_47564⟩, h_step_hyp_52798⟩
      obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := Finset.mem_product.1 h_ideal_hyp_104
      simp only [hα, hχ, Prod.mk.injEq] at h_step_hyp_47564 h_step_hyp_52798
      obtain ⟨h1, h2'⟩ := combinatorics_graph_prop_of_matrix_zmod_lem matrix_linear_mem_lem_1702 h_lt_hyp_822 h2 hs hsg hν h_mem_hyp_1398 h_step_hyp_46490 hg₀ polynomial_rings_eq_lem_774 hv₀ norm_le_lem_540
        h_step_hyp_47564.symm h_step_hyp_52798.1.symm
      exact Prod.ext h1.symm h2'.symm
    · rintro rfl
      exact ⟨⟨hq₀, rfl⟩, rfl⟩
  have hS : ∑ q ∈ ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).filter
      (fun q => χ q = χ (g₀, v₀)), C q = 0 :=
    h_step_hyp_63126 p K ψ (((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).image χ)
      (fun z => ∑ q ∈ ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).filter (fun q => χ q = z), C q)
      hψ (combinatorics_graph_lt_lem_608 hp (Finset.card_image_le.trans h_card_le_hyp_56)) (fun t => by
        refine Eq.trans ?_ ((Finset.sum_fiberwise_of_maps_to
          (fun q hq => Finset.mem_image_of_mem χ hq) _).trans (h_frequently_hyp t))
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [(Finset.mem_filter.1 hq).2])
      (χ (g₀, v₀)) (Finset.mem_image_of_mem χ (Finset.mem_filter.2 ⟨hq₀, rfl⟩))
  rw [matrix_linear_le_lem_796, Finset.sum_singleton, hC] at hS
  exact mul_ne_zero (hc g₀ hg₀ v₀ hv₀) (combinatorics_graph_ne_zero_of_zmod_lem ψ _) hS

end Corollaries
