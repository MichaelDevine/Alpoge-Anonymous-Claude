module
public import Proofs.CombinatoricsGraph.CorollariesCoreArithmetic812

@[expose] public section

namespace Corollaries

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace CombinatoricsGraphNs414

open PolynomialRingsNs106

namespace CombinatoricsGraphNs400

variable {p : ℕ} [Fact p.Prime]


private theorem combinatorics_graph_ne_zero_of_matrix_zmod_lem {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) :
    J 1 0 ≠ 0 ∧ J 0 1 ≠ 0 := by
  obtain ⟨matrix_linear_mem_lem_1702, diff_det_eq_of_matrix_lem_6⟩ := matrix_eq_zero_lem_168
  rw [Matrix.trace_fin_two] at matrix_linear_mem_lem_1702
  constructor
  · intro h
    apply diff_det_eq_of_matrix_lem_6 (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * matrix_linear_mem_lem_1702
  · intro h
    apply diff_det_eq_of_matrix_lem_6 (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * matrix_linear_mem_lem_1702

private theorem combinatorics_graph_eq_of_matrix_zmod_lem_2 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) :
    zmodMatrixZmodDef_10 J v = v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1) := by
  simp [zmodMatrixZmodDef_10, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem combinatorics_graph_eq_zero_of_matrix_zmod_lem_2 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {v : Fin 2 → ZMod p}
    (h : zmodMatrixZmodDef_10 J v = 0) : v = 0 := by
  have h_step_hyp_48100 := (combinatorics_graph_ne_zero_of_matrix_zmod_lem matrix_eq_zero_lem_168).1
  obtain ⟨matrix_linear_mem_lem_1702, diff_det_eq_of_matrix_lem_6⟩ := matrix_eq_zero_lem_168
  rw [Matrix.trace_fin_two] at matrix_linear_mem_lem_1702
  rw [combinatorics_graph_eq_of_matrix_zmod_lem_2] at h
  by_cases hv1 : v 1 = 0
  · have abs_sum_le_lem_246 : v 0 = 0 := by
      have : J 1 0 * v 0 ^ 2 = 0 := by rw [hv1] at h; linear_combination h
      simpa [h_step_hyp_48100] using this
    ext i; fin_cases i <;> simp [abs_sum_le_lem_246, hv1]
  · exfalso
    apply diff_det_eq_of_matrix_lem_6 ((J 1 0 * v 0 - J 0 0 * v 1) / v 1)
    rw [Matrix.det_fin_two]
    field_simp
    linear_combination (J 1 0) * h + (J 0 0 * v 1 ^ 2 - J 1 0 * v 0 * v 1) * matrix_linear_mem_lem_1702

private theorem combinatorics_graph_eq_of_matrix_det_lem_4 {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε : ZMod p} (hε : ε * ε = 1)
    (hg : g * J = ε • (J * g)) (diff_det_eq_of_matrix_lem_6 : g.det = 1) (v : Fin 2 → ZMod p) :
    zmodMatrixZmodDef_10 J (g *ᵥ v) = ε * zmodMatrixZmodDef_10 J v := by
  have h_le_hyp_9586 : J * g = ε • (g * J) := by rw [hg, smul_smul, hε, one_smul]
  have key : J *ᵥ (g *ᵥ v) = ε • (g *ᵥ (J *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, h_le_hyp_9586, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  simp only [zmodMatrixZmodDef_10, key]
  rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination ε * (v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1)) * diff_det_eq_of_matrix_lem_6

private theorem core_arithmetic_eq_zero_of_matrix_det_lem_10 {J h : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {ε : ZMod p}
    (hh : h * J = ε • (J * h)) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (h_step_hyp_33808 : h *ᵥ v = 0) : h = 0 := by
  have hu : h *ᵥ (J *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hh, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h_step_hyp_33808,
      Matrix.mulVec_zero, smul_zero]
  have hn : zmodMatrixZmodDef_10 J v ≠ 0 := fun h0 => core_arithmetic_eq_lem_15176 (combinatorics_graph_eq_zero_of_matrix_zmod_lem_2 matrix_eq_zero_lem_168 h0)
  rw [combinatorics_graph_eq_of_matrix_zmod_lem_2] at hn
  have e1 := congrFun h_step_hyp_33808 0
  have e2 := congrFun h_step_hyp_33808 1
  have matrix_linear_eq_lem_9940 := congrFun hu 0
  have matrix_linear_eq_lem_662 := congrFun hu 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  set u0 := J 0 0 * v 0 + J 0 1 * v 1
  set u1 := J 1 0 * v 0 + J 1 1 * v 1
  have h_step_hyp_49946 : h 0 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e1 - v 1 * matrix_linear_eq_lem_9940)).resolve_right hn
  have matrix_linear_le_lem_662 : h 0 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * matrix_linear_eq_lem_9940 - u0 * e1)).resolve_right hn
  have h_step_hyp_48100 : h 1 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e2 - v 1 * matrix_linear_eq_lem_662)).resolve_right hn
  have h_step_hyp_13094 : h 1 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * matrix_linear_eq_lem_662 - u0 * e2)).resolve_right hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_step_hyp_49946, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_13094]

theorem combinatorics_graph_eq_of_matrix_zmod_lem_34 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} (hg : g ∈ matrixZmodMatrixDef_20 J)
    (v : Fin 2 → ZMod p) : zmodMatrixZmodDef_10 J (g.1 *ᵥ v) = zmodMatrixZmodDef_10 J v ∨ zmodMatrixZmodDef_10 J (g.1 *ᵥ v) = -zmodMatrixZmodDef_10 J v := by
  have diff_det_eq_of_matrix_lem_6 : g.1.det = 1 := g.2
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · left
    simpa using combinatorics_graph_eq_of_matrix_det_lem_4 (ε := 1) (by norm_num) (by rw [one_smul]; exact h) diff_det_eq_of_matrix_lem_6 v
  · right
    simpa using combinatorics_graph_eq_of_matrix_det_lem_4 (ε := -1) (by norm_num) (by rw [neg_one_smul]; exact h) diff_det_eq_of_matrix_lem_6 v

theorem combinatorics_graph_eq_of_matrix_zmod_lem_24 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodMatrixDef_20 J) (h_step_hyp_48100 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) : g 0 0 ^ 2 = -1 := by
  have h_lt_hyp_822 := (combinatorics_graph_ne_zero_of_matrix_zmod_lem matrix_eq_zero_lem_168).1
  have diff_det_eq_of_matrix_lem_6 : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.2
  rw [Matrix.det_fin_two, h_step_hyp_48100] at diff_det_eq_of_matrix_lem_6
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exfalso
    have matrix_linear_eq_lem_8896 := congrFun (congrFun h 0) 0
    have artin_galois_ne_zero_lem_828 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h_step_hyp_48100] at matrix_linear_eq_lem_8896 artin_galois_ne_zero_lem_828
    have h_step_hyp_13094 : g 1 1 = g 0 0 := by
      have : (g 1 1 - g 0 0) * J 1 0 = 0 := by linear_combination artin_galois_ne_zero_lem_828
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h_lt_hyp_822)
    have matrix_linear_le_lem_662 : g 0 1 = 0 := by
      have : g 0 1 * J 1 0 = 0 := by linear_combination matrix_linear_eq_lem_8896
      exact (mul_eq_zero.mp this).resolve_right h_lt_hyp_822
    have hsq : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by rw [h_step_hyp_13094] at diff_det_eq_of_matrix_lem_6; linear_combination diff_det_eq_of_matrix_lem_6
    rcases mul_eq_zero.mp hsq with h0 | h0
    · apply h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_step_hyp_48100, matrix_linear_le_lem_662, h_step_hyp_13094] <;> linear_combination h0
    · apply h2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_step_hyp_48100, matrix_linear_le_lem_662, h_step_hyp_13094] <;> linear_combination h0
  · have artin_galois_ne_zero_lem_828 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h_step_hyp_48100, Matrix.neg_apply] at artin_galois_ne_zero_lem_828
    have h_step_hyp_13094 : g 1 1 = -g 0 0 := by
      have : (g 1 1 + g 0 0) * J 1 0 = 0 := by linear_combination artin_galois_ne_zero_lem_828
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right h_lt_hyp_822)
    rw [h_step_hyp_13094] at diff_det_eq_of_matrix_lem_6
    linear_combination -diff_det_eq_of_matrix_lem_6

private theorem zmod_eq_of_matrix_lem_34 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodMatrixDef_20 J) :
    g.1 * J = (1 : ZMod p) • (J * g.1) ∨ g.1 * J = (-1 : ZMod p) • (J * g.1) := by
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exact Or.inl (by rw [one_smul]; exact h)
  · exact Or.inr (by rw [neg_one_smul]; exact h)

private theorem matrix_linear_eq_of_matrix_zmod_lem_24 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {ε : ZMod p}
    {a b : SL(2, ZMod p)} (ha : a.1 * J = ε • (J * a.1)) (hb : b.1 * J = ε • (J * b.1))
    {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (hab : a.1 *ᵥ v = b.1 *ᵥ v) : a = b := by
  have h0 : (a.1 - b.1) * J = ε • (J * (a.1 - b.1)) := by rw [sub_mul, mul_sub, smul_sub, ha, hb]
  have := core_arithmetic_eq_zero_of_matrix_det_lem_10 matrix_eq_zero_lem_168 h0 core_arithmetic_eq_lem_15176 (by rw [Matrix.sub_mulVec, hab, sub_self])
  exact Subtype.ext (sub_eq_zero.mp this)

theorem card_le_of_matrix_zmod_lem {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J)
    {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (w : Fin 2 → ZMod p) :
    ((matrixZmodMatrixDef_20 J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  classical
  set s := (matrixZmodMatrixDef_20 J).filter fun g => g.1 *ᵥ v = w
  have key : ∀ ε : ZMod p, (s.filter fun g => g.1 * J = ε • (J * g.1)).card ≤ 1 := by
    intro ε
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [s, Finset.mem_filter] at ha hb
    exact matrix_linear_eq_of_matrix_zmod_lem_24 matrix_eq_zero_lem_168 ha.2 hb.2 core_arithmetic_eq_lem_15176 (ha.1.2.trans hb.1.2.symm)
  calc s.card ≤ (s.filter (fun g => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
        s.filter (fun g => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rcases zmod_eq_of_matrix_lem_34 (Finset.mem_filter.mp hg).1 with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hg, h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hg, h⟩))
    _ ≤ 1 + 1 := (Finset.card_union_le _ _).trans (add_le_add (key 1) (key (-1)))

private theorem card_zmod_eq_zero_lem_2 {a b k : ZMod p} (ha : a ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => a * x ^ 2 + b * x + k = 0).card ≤ 2 := by
  classical
  set P : Polynomial (ZMod p) := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C k
  have IsPolyCoeffNatDegLePred6 : P.natDegree = 2 := Polynomial.natDegree_quadratic ha
  have coeff_ne_zero_of_val_lem : P ≠ 0 := by intro h; rw [h] at IsPolyCoeffNatDegLePred6; simp at IsPolyCoeffNatDegLePred6
  calc _ ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots coeff_ne_zero_of_val_lem]
        simpa [P] using (Finset.mem_filter.mp hx).2
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ 2 := IsPolyCoeffNatDegLePred6 ▸ Polynomial.card_roots' P

private theorem card_zmod_le_of_matrix_lem_2 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {ε : ZMod p}
    (hε : ε * ε = 1) :
    (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)).card ≤ 2 * p := by
  classical
  set S := Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)
  have h_lt_hyp_822 := (combinatorics_graph_ne_zero_of_matrix_zmod_lem matrix_eq_zero_lem_168).1
  have he : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have hcol : ∀ g : SL(2, ZMod p), g.1 *ᵥ ![1, 0] = ![g 0 0, g 1 0] := by
    intro g; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have fiber : ∀ c : ZMod p, (S.filter fun g => g 1 0 = c).card ≤ 2 := by
    intro c
    calc _ ≤ ((S.filter fun g => g 1 0 = c).image fun g => g 0 0).card := by
          rw [Finset.card_image_of_injOn]
          intro a ha b hb hab
          simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          refine matrix_linear_eq_of_matrix_zmod_lem_24 matrix_eq_zero_lem_168 ha.1 hb.1 he ?_
          rw [hcol, hcol]
          simp only at hab
          rw [hab, ha.2, hb.2]
      _ ≤ (Finset.univ.filter fun x : ZMod p =>
            J 1 0 * x ^ 2 + ((J 1 1 - J 0 0) * c) * x + (-(J 0 1 * c ^ 2) - ε * zmodMatrixZmodDef_10 J ![1, 0]) = 0).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have := combinatorics_graph_eq_of_matrix_det_lem_4 hε hg.1 g.2 ![1, 0]
          rw [hcol, combinatorics_graph_eq_of_matrix_zmod_lem_2, hg.2] at this
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
          linear_combination this
      _ ≤ 2 := card_zmod_eq_zero_lem_2 h_lt_hyp_822
  calc S.card = ∑ c : ZMod p, (S.filter fun g => g 1 0 = c).card :=
        Finset.card_eq_sum_card_fiberwise (fun g _ => Finset.mem_univ _)
    _ ≤ ∑ _c : ZMod p, 2 := Finset.sum_le_sum fun c _ => fiber c
    _ = 2 * p := by simp [ZMod.card, mul_comm]

theorem card_le_of_matrix_zmod_lem_2 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) :
    (matrixZmodMatrixDef_20 J).card ≤ 4 * p := by
  classical
  calc (matrixZmodMatrixDef_20 J).card ≤
        ((Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
          (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases zmod_eq_of_matrix_lem_34 hg with h | h
        · exact Or.inl ⟨Finset.mem_univ _, h⟩
        · exact Or.inr ⟨Finset.mem_univ _, h⟩
    _ ≤ 2 * p + 2 * p := (Finset.card_union_le _ _).trans
        (add_le_add (card_zmod_le_of_matrix_lem_2 matrix_eq_zero_lem_168 (by norm_num)) (card_zmod_le_of_matrix_lem_2 matrix_eq_zero_lem_168 (by norm_num)))
    _ = 4 * p := by ring

noncomputable def zmodMatrixZmodDef_16 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : QuadraticForm (ZMod p) (Fin 2 → ZMod p) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ (ZMod p) (fun x y : Fin 2 → ZMod p =>
      (2⁻¹ * x 1) * (J 1 0 * (2⁻¹ * y 1) + J 1 1 * (48 * y 0)) -
        (48 * x 0) * (J 0 0 * (2⁻¹ * y 1) + J 0 1 * (48 * y 0)))
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring))

theorem combinatorics_graph_eq_of_matrix_zmod_lem_36 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : ZMod p) :
    zmodMatrixZmodDef_16 J ![a, b] = zmodMatrixZmodDef_10 J ![2⁻¹ * b, 48 * a] := by
  simp [zmodMatrixZmodDef_16, zmodMatrixZmodDef_10, LinearMap.BilinMap.toQuadraticMap_apply, mulVec, dotProduct, Fin.sum_univ_two]

theorem log_card_le_of_matrix_zmod_lem (hE : IsPrimeCardZmodLePred2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (A B : ℕ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hB : 4 * B < p) (hA' : 48 * A < p) :
    ((∑ g ∈ matrixZmodMatrixDef_20 J, ((IsConvexMeasureIffPred2 p A B).filter fun v => g.1 *ᵥ v ∈ IsConvexMeasureIffPred2 p A B).card : ℕ) : ℝ) ≤
      4 * p + 4 * (10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + Real.log A) ^ 2) := by
  classical
  have h_le_hyp_4810 : (48 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  set Z := Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B with IsConvexMeasureExistsPred82
  set coeffDef_70 : ℤ × ℤ → Fin 2 → ZMod p := fun z => ![(2 : ZMod p)⁻¹ * (z.2 : ZMod p), 48 * (z.1 : ZMod p)] with h_step_hyp_30824
  set N := matrixZmodMatrixDef_20 J with hN
  set Q := zmodMatrixZmodDef_16 J with h_step_hyp_55996
  have prod_prop_lem : IsConvexMeasureIffPred2 p A B = Z.image coeffDef_70 := rfl
  have h_step_hyp_21172 : ∀ z ∈ Z, coeffDef_70 z = 0 → z = 0 := by
    intro z hz h
    simp only [IsConvexMeasureExistsPred82, Finset.mem_product, Finset.mem_Icc] at hz
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [h_step_hyp_30824, h_le_hyp_4810, h2] at e0 e1
    have d1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e1
    have d2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e0
    have a1 : z.1 = 0 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; constructor <;> omega)
    have a2 : z.2 = 0 := Int.eq_zero_of_abs_lt_dvd d2 (by rw [abs_lt]; constructor <;> omega)
    exact Prod.ext a1 a2
  have h_eq_hyp_7032 : ∀ z : ℤ × ℤ, Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = zmodMatrixZmodDef_10 J (coeffDef_70 z) := fun z =>
    combinatorics_graph_eq_of_matrix_zmod_lem_36 J _ _
  have hQ : Q.Anisotropic := by
    intro x hx
    have hx' : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx', h_step_hyp_55996, combinatorics_graph_eq_of_matrix_zmod_lem_36] at hx
    have h0 := combinatorics_graph_eq_zero_of_matrix_zmod_lem_2 matrix_eq_zero_lem_168 hx
    have c0 := congrFun h0 0
    have c1 := congrFun h0 1
    simp [h_le_hyp_4810, h2] at c0 c1
    ext i; fin_cases i <;> simp [c0, c1]
  have core_arithmetic_prop_lem_2390 : ∀ g : SL(2, ZMod p), ((IsConvexMeasureIffPred2 p A B).filter fun v => g.1 *ᵥ v ∈ IsConvexMeasureIffPred2 p A B).card ≤
      ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ coeffDef_70 z = coeffDef_70 z' then 1 else 0 := by
    intro g
    rw [prod_prop_lem, Finset.filter_image]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with h
    · obtain ⟨z', hz', e⟩ := Finset.mem_image.1 h
      refine le_trans ?_ (Finset.single_le_sum (f := fun z' => if g.1 *ᵥ coeffDef_70 z = coeffDef_70 z' then 1 else 0)
        (fun _ _ => Nat.zero_le _) hz')
      simp [e]
    · exact Nat.zero_le _
  set E : ℤˣ → ℕ := fun s => ((Z ×ˢ Z).filter fun w => Q ![(w.1.1 : ZMod p), (w.1.2 : ZMod p)] =
    ((s : ℤ) : ZMod p) * Q ![(w.2.1 : ZMod p), (w.2.2 : ZMod p)]).card with h_step_hyp_46612
  have step3 : ∀ z ∈ Z, ∀ z' ∈ Z, (N.filter fun g => g.1 *ᵥ coeffDef_70 z = coeffDef_70 z').card ≤
      (if z = 0 ∧ z' = 0 then N.card else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) := by
    intro z hz z' hz'
    by_cases h0 : z = 0
    · have abs_sum_le_lem_246 : coeffDef_70 z = 0 := by subst h0; ext i; fin_cases i <;> simp [h_step_hyp_30824]
      by_cases h_deriv_hyp_28 : z' = 0
      · subst h0 h_deriv_hyp_28
        have : (N.filter fun g =>         g.1 *ᵥ coeffDef_70 0 = coeffDef_70 0).card ≤ N.card := Finset.card_filter_le _ _
        simp only [and_self, ↓reduceIte]
        omega
      · have hv' : coeffDef_70 z' ≠ 0 := fun  h => h_deriv_hyp_28 (h_step_hyp_21172 z' hz' h)
        have : (N.filter fun g =>         g.1 *ᵥ coeffDef_70 z = coeffDef_70 z') = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro g _
          rw [abs_sum_le_lem_246, mulVec_zero]
          exact fun h => hv' h.symm
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    · have core_arithmetic_eq_lem_15176 : coeffDef_70 z ≠ 0 := fun h => h0 (h_step_hyp_21172 z hz h)
      by_cases coeff_ne_zero_of_val_lem : (N.filter fun g => g.1 *ᵥ coeffDef_70 z = coeffDef_70 z').Nonempty
      · obtain ⟨g, hg⟩ := coeff_ne_zero_of_val_lem
        rw [Finset.mem_filter] at hg
        have key := combinatorics_graph_eq_of_matrix_zmod_lem_34 hg.1 (coeffDef_70 z)
        rw [hg.2] at key
        have hc : (N.filter fun g => g.1 *ᵥ coeffDef_70 z = coeffDef_70 z').card ≤ 2 := card_le_of_matrix_zmod_lem matrix_eq_zero_lem_168 core_arithmetic_eq_lem_15176 (coeffDef_70 z')
        rcases key with k | k
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [h_eq_hyp_7032, h_eq_hyp_7032, k]; simp
          simp only [this, ↓reduceIte]
          omega
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [h_eq_hyp_7032, h_eq_hyp_7032, k]; simp
          simp only [this, ↓reduceIte]
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 coeff_ne_zero_of_val_lem, Finset.card_empty]
        exact Nat.zero_le _
  have witt_subspace_eq_zero_lem_174 : (0 : ℤ × ℤ) ∈ Z := by simp [IsConvexMeasureExistsPred82]
  have hsum : (∑ g ∈ N, ((IsConvexMeasureIffPred2 p A B).filter fun v => g.1 *ᵥ v ∈ IsConvexMeasureIffPred2 p A B).card) ≤
      N.card + 2 * E 1 + 2 * E (-1) := by
    calc (∑ g ∈ N, ((IsConvexMeasureIffPred2 p A B).filter fun v => g.1 *ᵥ v ∈ IsConvexMeasureIffPred2 p A B).card)
        ≤ ∑ g ∈ N, ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ coeffDef_70 z = coeffDef_70 z' then 1 else 0 :=
          Finset.sum_le_sum fun g _ => core_arithmetic_prop_lem_2390 g
      _ = ∑ z ∈ Z, ∑ z' ∈ Z, (N.filter fun g => g.1 *ᵥ coeffDef_70 z = coeffDef_70 z').card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ z ∈ Z, ∑ z' ∈ Z, ((if z = 0 ∧ z' = 0 then N.card else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0)) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => step3 z hz z' hz'
      _ = N.card + 2 * E 1 + 2 * E (-1) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h_step_hyp_46612, Finset.card_filter,
            Finset.sum_product]
          congr 2
          simp [ite_and, Finset.sum_ite_eq', witt_subspace_eq_zero_lem_174]
  have e1 := hE p Q A B 1 hQ hA hAB hB
  have e2 := hE p Q A B (-1) hQ hA hAB hB
  have h_le_hyp_4490 : (N.card : ℝ) ≤ 4 * p := by exact_mod_cast card_le_of_matrix_zmod_lem_2 matrix_eq_zero_lem_168
  have hcast : ((∑ g ∈ N, ((IsConvexMeasureIffPred2 p A B).filter fun v => g.1 *ᵥ v ∈ IsConvexMeasureIffPred2 p A B).card : ℕ) : ℝ) ≤
      (N.card : ℝ) + 2 * (E 1 : ℝ) + 2 * (E (-1) : ℝ) := by exact_mod_cast hsum
  simp only [h_step_hyp_46612] at hcast
  linarith


private theorem norm_sum_le_of_zmod_lem_4 (φ : ZMod p → ℂ) (a b : ZMod p) : ‖sumPrimeZmodDef φ a b‖ ≤ coreArithmeticDef_812 φ := by
  unfold sumPrimeZmodDef coreArithmeticDef_812
  calc ‖∑ x, φ (x + a) * (starRingEnd ℂ) (φ x) * primeZmodZmodDef_2 (-(2 * x + a) * b)‖
      ≤ ∑ x, ‖φ (x + a) * (starRingEnd ℂ) (φ x) * primeZmodZmodDef_2 (-(2 * x + a) * b)‖ := norm_sum_le _ _
    _ ≤ ∑ x, (‖φ (x + a)‖ ^ 2 + ‖φ x‖ ^ 2) / 2 := by
        gcongr with x
        rw [norm_mul, norm_mul, Complex.norm_conj, primeZmodZmodDef_2, AddChar.norm_apply, mul_one]
        nlinarith [sq_nonneg (‖φ (x + a)‖ - ‖φ x‖)]
    _ = ∑ x, ‖φ x‖ ^ 2 := by
        have hshift := Equiv.sum_comp (Equiv.addRight a) (fun x => ‖φ x‖ ^ 2)
        simp only [Equiv.coe_addRight] at hshift
        rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
        ring

private theorem combinatorics_graph_mem_of_abs_zmod_lem {v : Fin 2 → ZMod p} {α β : ℝ} {a' b' : ℤ}
    (h1 : v 1 = 48 * (a' : ZMod p)) (h0 : 2 * v 0 = (b' : ZMod p)) (ha : |(a' : ℝ)| ≤ α)
    (hb : |(b' : ℝ)| ≤ β) (hp2 : (2 : ZMod p) ≠ 0) : v ∈ IsConvexMeasureIffPred2 p ⌊α⌋₊ ⌊β⌋₊ := by
  have key : ∀ (z : ℤ) (r : ℝ), |(z : ℝ)| ≤ r → z ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊ := by
    intro z r hz
    have hle : z.natAbs ≤ ⌊r⌋₊ := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hz)
    have habs : |z| ≤ (⌊r⌋₊ : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hle
    exact Finset.mem_Icc.2 (abs_le.1 habs)
  unfold IsConvexMeasureIffPred2
  rw [Finset.mem_image]
  refine ⟨(a', b'), Finset.mem_product.2 ⟨key _ _ ha, key _ _ hb⟩, ?_⟩
  funext i
  fin_cases i
  · simp [← h0, hp2]
  · simp [h1]

private def IsCombinatoricsGraphLePred52 (m : ℕ) : ℕ := 2 ^ m

private theorem combinatorics_graph_le_lem_1608 (m : ℕ) (h : 3 ≤ m) : 5 ≤ IsCombinatoricsGraphLePred52 m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem matrix_norm_zmod_le_lem {p : ℕ} (hp : abelianHeightsDef_344 ≤ p) : 5 ≤ p :=
  (combinatorics_graph_le_lem_1608 (2 ^ 160) (by norm_num)).trans hp

theorem norm_zmod_le_of_matrix_lem_2 (hW : IsMatrixPrimeNormLePred) (hU : IsPrimeNormAbsExistsPred) (hp : abelianHeightsDef_344 ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsMatrixZmodMatrixExistsPred2 ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (d d' : ZMod 48) (g : SL(2, ZMod p)) :
    p * ‖star (fun x : ZMod p => primeSumZmodDef_4 d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => primeSumZmodDef_4 d τ x)‖ ^ 2 ≤
      coreArithmeticDef_812 (fun x : ZMod p => primeSumZmodDef_4 d τ x) * coreArithmeticDef_812 (fun x : ZMod p => primeSumZmodDef_4 d' τ x) *
        (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 + ((IsConvexMeasureIffPred2 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
          fun v => g.1 *ᵥ v ∈ IsConvexMeasureIffPred2 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) := by
  set t : ZMod p → ℂ := fun x => primeSumZmodDef_4 d τ x with ht
  set t' : ZMod p → ℂ := fun x => primeSumZmodDef_4 d' τ x with ht'
  set artin_galois_eq_lem_2998 := IsConvexMeasureIffPred2 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊ with hbx
  have hprime : p.Prime := Fact.out
  have prop_fld_1748 : 5 ≤ p := matrix_norm_zmod_le_lem hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
    omega
  have hP : (1 : ℝ) ≤ (p : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hprime.one_lt.le)
  have h_eq_hyp_4458 := hW p ρ prop_fld_1748 hρ g t t'
  have prop_fld_1338 := (hU p d τ hp hτ).2 hy
  have h_eq_hyp_7496 := (hU p d' τ hp hτ).2 hy
  refine h_eq_hyp_4458.trans ?_
  have hs : 0 ≤ coreArithmeticDef_812 t := Finset.sum_nonneg fun _ _ => by positivity
  have hs' : 0 ≤ coreArithmeticDef_812 t' := Finset.sum_nonneg fun _ _ => by positivity
  have hss : 0 ≤ coreArithmeticDef_812 t * coreArithmeticDef_812 t' := mul_nonneg hs hs'
  have hinv : 0 ≤ 1 / (p : ℝ) ^ 9 := by positivity
  have term : ∀ v : Fin 2 → ZMod p, ‖sumPrimeZmodDef t (v 1) (v 0)‖ * ‖sumPrimeZmodDef t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
      coreArithmeticDef_812 t * coreArithmeticDef_812 t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ artin_galois_eq_lem_2998.filter (fun v => g.1 *ᵥ v ∈ artin_galois_eq_lem_2998) then 1 else 0) := by
    intro v
    have h_step_hyp_61424 : 0 ≤ ‖sumPrimeZmodDef t (v 1) (v 0)‖ := norm_nonneg _
    have h_mem_hyp_2608 : 0 ≤ ‖sumPrimeZmodDef t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ := norm_nonneg _
    have hXs := norm_sum_le_of_zmod_lem_4 t (v 1) (v 0)
    have h_step_hyp_32108 := norm_sum_le_of_zmod_lem_4 t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have hi : (0 : ℝ) ≤ if v ∈ artin_galois_eq_lem_2998.filter (fun v => g.1 *ᵥ v ∈ artin_galois_eq_lem_2998) then 1 else 0 := by
      split_ifs <;> norm_num
    have small : coreArithmeticDef_812 t * coreArithmeticDef_812 t' * (1 / (p : ℝ) ^ 9) ≤
        coreArithmeticDef_812 t * coreArithmeticDef_812 t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ artin_galois_eq_lem_2998.filter (fun v => g.1 *ᵥ v ∈ artin_galois_eq_lem_2998) then 1 else 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hss
    rcases prop_fld_1338 (v 1) (v 0) with hX | ⟨a', b', h1, h0, ha, hb⟩
    · refine le_trans ?_ small
      calc _ ≤ coreArithmeticDef_812 t / (p : ℝ) ^ 9 * coreArithmeticDef_812 t' := mul_le_mul hX h_step_hyp_32108 h_mem_hyp_2608 (by positivity)
        _ = _ := by ring
    rcases h_eq_hyp_7496 ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0) with hY | ⟨a'', b'', h_eq_hyp_8490, h_deriv_hyp_28, ha', hb'⟩
    · refine le_trans ?_ small
      calc _ ≤ coreArithmeticDef_812 t * (coreArithmeticDef_812 t' / (p : ℝ) ^ 9) := mul_le_mul hXs hY h_mem_hyp_2608 hs
        _ = _ := by ring
    have core_arithmetic_eq_lem_15176 : v ∈ artin_galois_eq_lem_2998 := combinatorics_graph_mem_of_abs_zmod_lem h1 h0 ha hb hp2
    have h_step_hyp_15664 : g.1 *ᵥ v ∈ artin_galois_eq_lem_2998 := combinatorics_graph_mem_of_abs_zmod_lem h_eq_hyp_8490 h_deriv_hyp_28 ha' hb' hp2
    simp only [Finset.mem_filter, core_arithmetic_eq_lem_15176, h_step_hyp_15664, and_self, ↓reduceIte]
    calc _ ≤ coreArithmeticDef_812 t * coreArithmeticDef_812 t' := mul_le_mul hXs h_step_hyp_32108 h_mem_hyp_2608 hs
      _ ≤ _ := le_mul_of_one_le_right hss (by linarith)
  calc _ ≤ ∑ v : Fin 2 → ZMod p, coreArithmeticDef_812 t * coreArithmeticDef_812 t' *
        (2 * (1 / (p : ℝ) ^ 9) + if v ∈ artin_galois_eq_lem_2998.filter (fun v => g.1 *ᵥ v ∈ artin_galois_eq_lem_2998) then 1 else 0) :=
        Finset.sum_le_sum fun v _ => term v
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, Finset.sum_boole]
        congr 1
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        ring


end CombinatoricsGraphNs400

end CombinatoricsGraphNs414

end Corollaries
