module
public import Proofs.Matrix.MatrixZmodPrime26

@[expose] public section

namespace AuxNs3019

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace AuxNs2795

open AuxNs417

namespace PolyMatrixNs13

variable {p : ℕ} [Fact p.Prime]


private theorem ne_zero_of_matrix_zmod_lem_5 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J) :
    J 1 0 ≠ 0 ∧ J 0 1 ≠ 0 := by
  obtain ⟨aux_sym_6778, aux_sym_6395⟩ := aux_sym_5952
  rw [Matrix.trace_fin_two] at aux_sym_6778
  constructor
  · intro h
    apply aux_sym_6395 (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * aux_sym_6778
  · intro h
    apply aux_sym_6395 (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * aux_sym_6778

private theorem eq_of_matrix_zmod_lem_11 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) :
    aux_sym_3856 J v = v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1) := by
  simp [aux_sym_3856, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem eq_zero_of_matrix_zmod_lem_11 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J) {v : Fin 2 → ZMod p}
    (h : aux_sym_3856 J v = 0) : v = 0 := by
  have h_step_42554 := (ne_zero_of_matrix_zmod_lem_5 aux_sym_5952).1
  obtain ⟨aux_sym_6778, aux_sym_6395⟩ := aux_sym_5952
  rw [Matrix.trace_fin_two] at aux_sym_6778
  rw [eq_of_matrix_zmod_lem_11] at h
  by_cases hv1 : v 1 = 0
  · have aux_sym_10642 : v 0 = 0 := by
      have : J 1 0 * v 0 ^ 2 = 0 := by rw [hv1] at h; linear_combination h
      simpa [h_step_42554] using this
    ext i; fin_cases i <;> simp [aux_sym_10642, hv1]
  · exfalso
    apply aux_sym_6395 ((J 1 0 * v 0 - J 0 0 * v 1) / v 1)
    rw [Matrix.det_fin_two]
    field_simp
    linear_combination (J 1 0) * h + (J 0 0 * v 1 ^ 2 - J 1 0 * v 0 * v 1) * aux_sym_6778

private theorem eq_of_matrix_det_lem_50 {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε : ZMod p} (hε : ε * ε = 1)
    (hg : g * J = ε • (J * g)) (aux_sym_6395 : g.det = 1) (v : Fin 2 → ZMod p) :
    aux_sym_3856 J (g *ᵥ v) = ε * aux_sym_3856 J v := by
  have h_step_34109 : J * g = ε • (g * J) := by rw [hg, smul_smul, hε, one_smul]
  have key : J *ᵥ (g *ᵥ v) = ε • (g *ᵥ (J *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, h_step_34109, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  simp only [aux_sym_3856, key]
  rw [Matrix.det_fin_two] at aux_sym_6395
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination ε * (v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1)) * aux_sym_6395

private theorem eq_zero_of_matrix_lem_52 {J h : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J) {ε : ZMod p}
    (hh : h * J = ε • (J * h)) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) (h_step_29782 : h *ᵥ v = 0) : h = 0 := by
  have hu : h *ᵥ (J *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hh, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h_step_29782,
      Matrix.mulVec_zero, smul_zero]
  have hn : aux_sym_3856 J v ≠ 0 := fun h0 => aux_sym_6589 (eq_zero_of_matrix_zmod_lem_11 aux_sym_5952 h0)
  rw [eq_of_matrix_zmod_lem_11] at hn
  have e1 := congrFun h_step_29782 0
  have e2 := congrFun h_step_29782 1
  have aux_sym_7858 := congrFun hu 0
  have aux_sym_755 := congrFun hu 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e1 e2 aux_sym_7858 aux_sym_755
  set u0 := J 0 0 * v 0 + J 0 1 * v 1
  set u1 := J 1 0 * v 0 + J 1 1 * v 1
  have h_step_44196 : h 0 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e1 - v 1 * aux_sym_7858)).resolve_right hn
  have aux_sym_3145 : h 0 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * aux_sym_7858 - u0 * e1)).resolve_right hn
  have h_step_42554 : h 1 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e2 - v 1 * aux_sym_755)).resolve_right hn
  have h_step_11541 : h 1 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * aux_sym_755 - u0 * e2)).resolve_right hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_step_44196, aux_sym_3145, h_step_42554, h_step_11541]

theorem eq_of_matrix_zmod_lem_70 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} (hg : g ∈ matrixZmodFinsetDef_7 J)
    (v : Fin 2 → ZMod p) : aux_sym_3856 J (g.1 *ᵥ v) = aux_sym_3856 J v ∨ aux_sym_3856 J (g.1 *ᵥ v) = -aux_sym_3856 J v := by
  have aux_sym_6395 : g.1.det = 1 := g.2
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · left
    simpa using eq_of_matrix_det_lem_50 (ε := 1) (by norm_num) (by rw [one_smul]; exact h) aux_sym_6395 v
  · right
    simpa using eq_of_matrix_det_lem_50 (ε := -1) (by norm_num) (by rw [neg_one_smul]; exact h) aux_sym_6395 v

theorem eq_of_matrix_zmod_lem_57 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J) {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodFinsetDef_7 J) (h_step_42554 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) : g 0 0 ^ 2 = -1 := by
  have h_step_20615 := (ne_zero_of_matrix_zmod_lem_5 aux_sym_5952).1
  have aux_sym_6395 : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.2
  rw [Matrix.det_fin_two, h_step_42554] at aux_sym_6395
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exfalso
    have aux_sym_6981 := congrFun (congrFun h 0) 0
    have aux_sym_10327 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h_step_42554] at aux_sym_6981 aux_sym_10327
    have h_step_11541 : g 1 1 = g 0 0 := by
      have : (g 1 1 - g 0 0) * J 1 0 = 0 := by linear_combination aux_sym_10327
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h_step_20615)
    have aux_sym_3145 : g 0 1 = 0 := by
      have : g 0 1 * J 1 0 = 0 := by linear_combination aux_sym_6981
      exact (mul_eq_zero.mp this).resolve_right h_step_20615
    have hsq : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by rw [h_step_11541] at aux_sym_6395; linear_combination aux_sym_6395
    rcases mul_eq_zero.mp hsq with h0 | h0
    · apply h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_step_42554, aux_sym_3145, h_step_11541] <;> linear_combination h0
    · apply h2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_step_42554, aux_sym_3145, h_step_11541] <;> linear_combination h0
  · have aux_sym_10327 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h_step_42554, Matrix.neg_apply] at aux_sym_10327
    have h_step_11541 : g 1 1 = -g 0 0 := by
      have : (g 1 1 + g 0 0) * J 1 0 = 0 := by linear_combination aux_sym_10327
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right h_step_20615)
    rw [h_step_11541] at aux_sym_6395
    linear_combination -aux_sym_6395

private theorem aux_sym_10125 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodFinsetDef_7 J) :
    g.1 * J = (1 : ZMod p) • (J * g.1) ∨ g.1 * J = (-1 : ZMod p) • (J * g.1) := by
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exact Or.inl (by rw [one_smul]; exact h)
  · exact Or.inr (by rw [neg_one_smul]; exact h)

private theorem eq_of_matrix_zmod_lem_39 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J) {ε : ZMod p}
    {a b : SL(2, ZMod p)} (ha : a.1 * J = ε • (J * a.1)) (hb : b.1 * J = ε • (J * b.1))
    {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) (hab : a.1 *ᵥ v = b.1 *ᵥ v) : a = b := by
  have h0 : (a.1 - b.1) * J = ε • (J * (a.1 - b.1)) := by rw [sub_mul, mul_sub, smul_sub, ha, hb]
  have := eq_zero_of_matrix_lem_52 aux_sym_5952 h0 aux_sym_6589 (by rw [Matrix.sub_mulVec, hab, sub_self])
  exact Subtype.ext (sub_eq_zero.mp this)

theorem card_le_of_matrix_zmod_lem {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J)
    {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) (w : Fin 2 → ZMod p) :
    ((matrixZmodFinsetDef_7 J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  classical
  set s := (matrixZmodFinsetDef_7 J).filter fun g => g.1 *ᵥ v = w
  have key : ∀ ε : ZMod p, (s.filter fun g => g.1 * J = ε • (J * g.1)).card ≤ 1 := by
    intro ε
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [s, Finset.mem_filter] at ha hb
    exact eq_of_matrix_zmod_lem_39 aux_sym_5952 ha.2 hb.2 aux_sym_6589 (ha.1.2.trans hb.1.2.symm)
  calc s.card ≤ (s.filter (fun g => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
        s.filter (fun g => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rcases aux_sym_10125 (Finset.mem_filter.mp hg).1 with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hg, h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hg, h⟩))
    _ ≤ 1 + 1 := (Finset.card_union_le _ _).trans (add_le_add (key 1) (key (-1)))

private theorem zmod_finset_eq_zero_lem_2 {a b k : ZMod p} (ha : a ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => a * x ^ 2 + b * x + k = 0).card ≤ 2 := by
  classical
  set P : Polynomial (ZMod p) := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C k
  have aux_sym_8921 : P.natDegree = 2 := Polynomial.natDegree_quadratic ha
  have aux_sym_8036 : P ≠ 0 := by intro h; rw [h] at aux_sym_8921; simp at aux_sym_8921
  calc _ ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots aux_sym_8036]
        simpa [P] using (Finset.mem_filter.mp hx).2
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ 2 := aux_sym_8921 ▸ Polynomial.card_roots' P

private theorem zmod_finset_le_of_matrix_lem_3 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J) {ε : ZMod p}
    (hε : ε * ε = 1) :
    (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)).card ≤ 2 * p := by
  classical
  set S := Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)
  have h_step_20615 := (ne_zero_of_matrix_zmod_lem_5 aux_sym_5952).1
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
          refine eq_of_matrix_zmod_lem_39 aux_sym_5952 ha.1 hb.1 he ?_
          rw [hcol, hcol]
          simp only at hab
          rw [hab, ha.2, hb.2]
      _ ≤ (Finset.univ.filter fun x : ZMod p =>
            J 1 0 * x ^ 2 + ((J 1 1 - J 0 0) * c) * x + (-(J 0 1 * c ^ 2) - ε * aux_sym_3856 J ![1, 0]) = 0).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have := eq_of_matrix_det_lem_50 hε hg.1 g.2 ![1, 0]
          rw [hcol, eq_of_matrix_zmod_lem_11, hg.2] at this
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
          linear_combination this
      _ ≤ 2 := zmod_finset_eq_zero_lem_2 h_step_20615
  calc S.card = ∑ c : ZMod p, (S.filter fun g => g 1 0 = c).card :=
        Finset.card_eq_sum_card_fiberwise (fun g _ => Finset.mem_univ _)
    _ ≤ ∑ _c : ZMod p, 2 := Finset.sum_le_sum fun c _ => fiber c
    _ = 2 * p := by simp [ZMod.card, mul_comm]

theorem card_le_of_matrix_zmod_lem_2 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J) :
    (matrixZmodFinsetDef_7 J).card ≤ 4 * p := by
  classical
  calc (matrixZmodFinsetDef_7 J).card ≤
        ((Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
          (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases aux_sym_10125 hg with h | h
        · exact Or.inl ⟨Finset.mem_univ _, h⟩
        · exact Or.inr ⟨Finset.mem_univ _, h⟩
    _ ≤ 2 * p + 2 * p := (Finset.card_union_le _ _).trans
        (add_le_add (zmod_finset_le_of_matrix_lem_3 aux_sym_5952 (by norm_num)) (zmod_finset_le_of_matrix_lem_3 aux_sym_5952 (by norm_num)))
    _ = 4 * p := by ring

noncomputable def matrixZmodDef_36 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : QuadraticForm (ZMod p) (Fin 2 → ZMod p) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ (ZMod p) (fun x y : Fin 2 → ZMod p =>
      (2⁻¹ * x 1) * (J 1 0 * (2⁻¹ * y 1) + J 1 1 * (48 * y 0)) -
        (48 * x 0) * (J 0 0 * (2⁻¹ * y 1) + J 0 1 * (48 * y 0)))
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring))

theorem eq_of_matrix_zmod_lem_84 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : ZMod p) :
    matrixZmodDef_36 J ![a, b] = aux_sym_3856 J ![2⁻¹ * b, 48 * a] := by
  simp [matrixZmodDef_36, aux_sym_3856, LinearMap.BilinMap.toQuadraticMap_apply, mulVec, dotProduct, Fin.sum_univ_two]

theorem log_card_le_of_matrix_lem_11 (hE : zmodPrimeLogDef_2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J) (A B : ℕ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hB : 4 * B < p) (hA' : 48 * A < p) :
    ((∑ g ∈ matrixZmodFinsetDef_7 J, ((auxDef_1928 p A B).filter fun v => g.1 *ᵥ v ∈ auxDef_1928 p A B).card : ℕ) : ℝ) ≤
      4 * p + 4 * (10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + Real.log A) ^ 2) := by
  classical
  have h_step_17377 : (48 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  set Z := Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B with aux_sym_5944
  set aux_sym_6534 : ℤ × ℤ → Fin 2 → ZMod p := fun z => ![(2 : ZMod p)⁻¹ * (z.2 : ZMod p), 48 * (z.1 : ZMod p)] with h_step_27208
  set N := matrixZmodFinsetDef_7 J with hN
  set Q := matrixZmodDef_36 J with h_step_49587
  have aux_sym_903 : auxDef_1928 p A B = Z.image aux_sym_6534 := rfl
  have h_step_18726 : ∀ z ∈ Z, aux_sym_6534 z = 0 → z = 0 := by
    intro z hz h
    simp only [aux_sym_5944, Finset.mem_product, Finset.mem_Icc] at hz
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [h_step_27208, h_step_17377, h2] at e0 e1
    have d1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e1
    have d2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e0
    have a1 : z.1 = 0 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; constructor <;> omega)
    have a2 : z.2 = 0 := Int.eq_zero_of_abs_lt_dvd d2 (by rw [abs_lt]; constructor <;> omega)
    exact Prod.ext a1 a2
  have h_step_40344 : ∀ z : ℤ × ℤ, Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = aux_sym_3856 J (aux_sym_6534 z) := fun z =>
    eq_of_matrix_zmod_lem_84 J _ _
  have hQ : Q.Anisotropic := by
    intro x hx
    have hx' : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx', h_step_49587, eq_of_matrix_zmod_lem_84] at hx
    have h0 := eq_zero_of_matrix_zmod_lem_11 aux_sym_5952 hx
    have c0 := congrFun h0 0
    have c1 := congrFun h0 1
    simp [h_step_17377, h2] at c0 c1
    ext i; fin_cases i <;> simp [c0, c1]
  have aux_sym_6716 : ∀ g : SL(2, ZMod p), ((auxDef_1928 p A B).filter fun v => g.1 *ᵥ v ∈ auxDef_1928 p A B).card ≤
      ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ aux_sym_6534 z = aux_sym_6534 z' then 1 else 0 := by
    intro g
    rw [aux_sym_903, Finset.filter_image]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with h
    · obtain ⟨z', hz', e⟩ := Finset.mem_image.1 h
      refine le_trans ?_ (Finset.single_le_sum (f := fun z' => if g.1 *ᵥ aux_sym_6534 z = aux_sym_6534 z' then 1 else 0)
        (fun _ _ => Nat.zero_le _) hz')
      simp [e]
    · exact Nat.zero_le _
  set E : ℤˣ → ℕ := fun s => ((Z ×ˢ Z).filter fun w => Q ![(w.1.1 : ZMod p), (w.1.2 : ZMod p)] =
    ((s : ℤ) : ZMod p) * Q ![(w.2.1 : ZMod p), (w.2.2 : ZMod p)]).card with h_step_41183
  have step3 : ∀ z ∈ Z, ∀ z' ∈ Z, (N.filter fun g => g.1 *ᵥ aux_sym_6534 z = aux_sym_6534 z').card ≤
      (if z = 0 ∧ z' = 0 then N.card else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) := by
    intro z hz z' hz'
    by_cases h0 : z = 0
    · have aux_sym_10642 : aux_sym_6534 z = 0 := by subst h0; ext i; fin_cases i <;> simp [h_step_27208]
      by_cases h_step_51736 : z' = 0
      · subst h0 h_step_51736
        have : (N.filter fun g =>         g.1 *ᵥ aux_sym_6534 0 = aux_sym_6534 0).card ≤ N.card := Finset.card_filter_le _ _
        simp only [and_self, ↓reduceIte]
        omega
      · have hv' : aux_sym_6534 z' ≠ 0 := fun  h => h_step_51736 (h_step_18726 z' hz' h)
        have : (N.filter fun g =>         g.1 *ᵥ aux_sym_6534 z = aux_sym_6534 z') = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro g _
          rw [aux_sym_10642, mulVec_zero]
          exact fun h => hv' h.symm
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    · have aux_sym_6589 : aux_sym_6534 z ≠ 0 := fun h => h0 (h_step_18726 z hz h)
      by_cases aux_sym_8036 : (N.filter fun g => g.1 *ᵥ aux_sym_6534 z = aux_sym_6534 z').Nonempty
      · obtain ⟨g, hg⟩ := aux_sym_8036
        rw [Finset.mem_filter] at hg
        have key := eq_of_matrix_zmod_lem_70 hg.1 (aux_sym_6534 z)
        rw [hg.2] at key
        have hc : (N.filter fun g => g.1 *ᵥ aux_sym_6534 z = aux_sym_6534 z').card ≤ 2 := card_le_of_matrix_zmod_lem aux_sym_5952 aux_sym_6589 (aux_sym_6534 z')
        rcases key with k | k
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [h_step_40344, h_step_40344, k]; simp
          simp only [this, ↓reduceIte]
          omega
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [h_step_40344, h_step_40344, k]; simp
          simp only [this, ↓reduceIte]
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 aux_sym_8036, Finset.card_empty]
        exact Nat.zero_le _
  have aux_sym_6647 : (0 : ℤ × ℤ) ∈ Z := by simp [aux_sym_5944]
  have hsum : (∑ g ∈ N, ((auxDef_1928 p A B).filter fun v => g.1 *ᵥ v ∈ auxDef_1928 p A B).card) ≤
      N.card + 2 * E 1 + 2 * E (-1) := by
    calc (∑ g ∈ N, ((auxDef_1928 p A B).filter fun v => g.1 *ᵥ v ∈ auxDef_1928 p A B).card)
        ≤ ∑ g ∈ N, ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ aux_sym_6534 z = aux_sym_6534 z' then 1 else 0 :=
          Finset.sum_le_sum fun g _ => aux_sym_6716 g
      _ = ∑ z ∈ Z, ∑ z' ∈ Z, (N.filter fun g => g.1 *ᵥ aux_sym_6534 z = aux_sym_6534 z').card := by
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
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h_step_41183, Finset.card_filter,
            Finset.sum_product]
          congr 2
          simp [ite_and, Finset.sum_ite_eq', aux_sym_6647]
  have e1 := hE p Q A B 1 hQ hA hAB hB
  have e2 := hE p Q A B (-1) hQ hA hAB hB
  have h_step_16341 : (N.card : ℝ) ≤ 4 * p := by exact_mod_cast card_le_of_matrix_zmod_lem_2 aux_sym_5952
  have hcast : ((∑ g ∈ N, ((auxDef_1928 p A B).filter fun v => g.1 *ᵥ v ∈ auxDef_1928 p A B).card : ℕ) : ℝ) ≤
      (N.card : ℝ) + 2 * (E 1 : ℝ) + 2 * (E (-1) : ℝ) := by exact_mod_cast hsum
  simp only [h_step_41183] at hcast
  linarith


private theorem norm_le_of_zmod_complex_lem_3 (φ : ZMod p → ℂ) (a b : ZMod p) : ‖zmodPrimeComplexDef_3 φ a b‖ ≤ aux_sym_3072 φ := by
  unfold zmodPrimeComplexDef_3 aux_sym_3072
  calc ‖∑ x, φ (x + a) * (starRingEnd ℂ) (φ x) * zmodComplexDef_9 (-(2 * x + a) * b)‖
      ≤ ∑ x, ‖φ (x + a) * (starRingEnd ℂ) (φ x) * zmodComplexDef_9 (-(2 * x + a) * b)‖ := norm_sum_le _ _
    _ ≤ ∑ x, (‖φ (x + a)‖ ^ 2 + ‖φ x‖ ^ 2) / 2 := by
        gcongr with x
        rw [norm_mul, norm_mul, Complex.norm_conj, zmodComplexDef_9, AddChar.norm_apply, mul_one]
        nlinarith [sq_nonneg (‖φ (x + a)‖ - ‖φ x‖)]
    _ = ∑ x, ‖φ x‖ ^ 2 := by
        have hshift := Equiv.sum_comp (Equiv.addRight a) (fun x => ‖φ x‖ ^ 2)
        simp only [Equiv.coe_addRight] at hshift
        rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
        ring

private theorem mem_of_zmod_lem_8 {v : Fin 2 → ZMod p} {α β : ℝ} {a' b' : ℤ}
    (h1 : v 1 = 48 * (a' : ZMod p)) (h0 : 2 * v 0 = (b' : ZMod p)) (ha : |(a' : ℝ)| ≤ α)
    (hb : |(b' : ℝ)| ≤ β) (hp2 : (2 : ZMod p) ≠ 0) : v ∈ auxDef_1928 p ⌊α⌋₊ ⌊β⌋₊ := by
  have key : ∀ (z : ℤ) (r : ℝ), |(z : ℝ)| ≤ r → z ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊ := by
    intro z r hz
    have hle : z.natAbs ≤ ⌊r⌋₊ := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hz)
    have habs : |z| ≤ (⌊r⌋₊ : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hle
    exact Finset.mem_Icc.2 (abs_le.1 habs)
  unfold auxDef_1928
  rw [Finset.mem_image]
  refine ⟨(a', b'), Finset.mem_product.2 ⟨key _ _ ha, key _ _ hb⟩, ?_⟩
  funext i
  fin_cases i
  · simp [← h0, hp2]
  · simp [h1]

private def auxDef_9094 (m : ℕ) : ℕ := 2 ^ m

private theorem aux_le_lem_5455 (m : ℕ) (h : 3 ≤ m) : 5 ≤ auxDef_9094 m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem aux_le_lem_531 {p : ℕ} (hp : auxDef_5059 ≤ p) : 5 ≤ p :=
  (aux_le_lem_5455 (2 ^ 160) (by norm_num)).trans hp

theorem zmod_norm_le_of_matrix_lem_4 (hW : matrixZmodPrimeDef_9) (hU : zmodPrimeNormDef_2) (hp : auxDef_5059 ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : matrixZmodComplexDef_7 ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (d d' : ZMod 48) (g : SL(2, ZMod p)) :
    p * ‖star (fun x : ZMod p => zmodComplexExpDef d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => zmodComplexExpDef d τ x)‖ ^ 2 ≤
      aux_sym_3072 (fun x : ZMod p => zmodComplexExpDef d τ x) * aux_sym_3072 (fun x : ZMod p => zmodComplexExpDef d' τ x) *
        (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 + ((auxDef_1928 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
          fun v => g.1 *ᵥ v ∈ auxDef_1928 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) := by
  set t : ZMod p → ℂ := fun x => zmodComplexExpDef d τ x with ht
  set t' : ZMod p → ℂ := fun x => zmodComplexExpDef d' τ x with ht'
  set aux_sym_3409 := auxDef_1928 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊ with hbx
  have hprime : p.Prime := Fact.out
  have aux_sym_8215 : 5 ≤ p := aux_le_lem_531 hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
    omega
  have hP : (1 : ℝ) ≤ (p : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hprime.one_lt.le)
  have h_step_25611 := hW p ρ aux_sym_8215 hρ g t t'
  have aux_sym_6465 := (hU p d τ hp hτ).2 hy
  have h_step_42951 := (hU p d' τ hp hτ).2 hy
  refine h_step_25611.trans ?_
  have hs : 0 ≤ aux_sym_3072 t := Finset.sum_nonneg fun _ _ => by positivity
  have hs' : 0 ≤ aux_sym_3072 t' := Finset.sum_nonneg fun _ _ => by positivity
  have hss : 0 ≤ aux_sym_3072 t * aux_sym_3072 t' := mul_nonneg hs hs'
  have hinv : 0 ≤ 1 / (p : ℝ) ^ 9 := by positivity
  have term : ∀ v : Fin 2 → ZMod p, ‖zmodPrimeComplexDef_3 t (v 1) (v 0)‖ * ‖zmodPrimeComplexDef_3 t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
      aux_sym_3072 t * aux_sym_3072 t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ aux_sym_3409.filter (fun v => g.1 *ᵥ v ∈ aux_sym_3409) then 1 else 0) := by
    intro v
    have h_step_54353 : 0 ≤ ‖zmodPrimeComplexDef_3 t (v 1) (v 0)‖ := norm_nonneg _
    have h_step_33655 : 0 ≤ ‖zmodPrimeComplexDef_3 t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ := norm_nonneg _
    have hXs := norm_le_of_zmod_complex_lem_3 t (v 1) (v 0)
    have h_step_28320 := norm_le_of_zmod_complex_lem_3 t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have hi : (0 : ℝ) ≤ if v ∈ aux_sym_3409.filter (fun v => g.1 *ᵥ v ∈ aux_sym_3409) then 1 else 0 := by
      split_ifs <;> norm_num
    have small : aux_sym_3072 t * aux_sym_3072 t' * (1 / (p : ℝ) ^ 9) ≤
        aux_sym_3072 t * aux_sym_3072 t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ aux_sym_3409.filter (fun v => g.1 *ᵥ v ∈ aux_sym_3409) then 1 else 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hss
    rcases aux_sym_6465 (v 1) (v 0) with hX | ⟨a', b', h1, h0, ha, hb⟩
    · refine le_trans ?_ small
      calc _ ≤ aux_sym_3072 t / (p : ℝ) ^ 9 * aux_sym_3072 t' := mul_le_mul hX h_step_28320 h_step_33655 (by positivity)
        _ = _ := by ring
    rcases h_step_42951 ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0) with hY | ⟨a'', b'', h_step_48525, h_step_51736, ha', hb'⟩
    · refine le_trans ?_ small
      calc _ ≤ aux_sym_3072 t * (aux_sym_3072 t' / (p : ℝ) ^ 9) := mul_le_mul hXs hY h_step_33655 hs
        _ = _ := by ring
    have aux_sym_6589 : v ∈ aux_sym_3409 := mem_of_zmod_lem_8 h1 h0 ha hb hp2
    have h_step_13826 : g.1 *ᵥ v ∈ aux_sym_3409 := mem_of_zmod_lem_8 h_step_48525 h_step_51736 ha' hb' hp2
    simp only [Finset.mem_filter, aux_sym_6589, h_step_13826, and_self, ↓reduceIte]
    calc _ ≤ aux_sym_3072 t * aux_sym_3072 t' := mul_le_mul hXs h_step_28320 h_step_33655 hs
      _ ≤ _ := le_mul_of_one_le_right hss (by linarith)
  calc _ ≤ ∑ v : Fin 2 → ZMod p, aux_sym_3072 t * aux_sym_3072 t' *
        (2 * (1 / (p : ℝ) ^ 9) + if v ∈ aux_sym_3409.filter (fun v => g.1 *ᵥ v ∈ aux_sym_3409) then 1 else 0) :=
        Finset.sum_le_sum fun v _ => term v
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, Finset.sum_boole]
        congr 1
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        ring


end PolyMatrixNs13

end AuxNs2795

end AuxNs3019
