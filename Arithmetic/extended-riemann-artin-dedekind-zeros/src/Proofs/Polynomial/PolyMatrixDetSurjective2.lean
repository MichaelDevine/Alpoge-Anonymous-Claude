module
public import Proofs.MvPolynomial.MvpolyPolyMatrix161

@[expose] public section

open Polynomial Matrix Module
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10033.AuxNs1672
variable {K : Type} [Field K]

theorem matrix_surjective_of_card_lem {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) (hc : Fintype.card ι + Fintype.card μ ≤ Fintype.card κ) :
    Function.Surjective t.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := Submodule.finrank_mono (show LinearMap.ker t.mulVecLin ≤ LinearMap.range s.mulVecLin from h)
  have h3 := LinearMap.finrank_range_le s.mulVecLin
  have h4 := Submodule.finrank_le (LinearMap.range t.mulVecLin)
  simp only [finrank_fintype_fun_eq_card] at h1 h3 h4
  exact (LinearMap.range_eq_top (f := t.mulVecLin)).1 (Submodule.eq_top_of_finrank_eq (by rw [finrank_fintype_fun_eq_card]; omega))

theorem eq_of_matrix_card_lem_4 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h₀ : t * s = 0) (hs : ∀ y, s *ᵥ y = 0 → y = 0) (ht : Function.Surjective t.mulVec)
    (hc : Fintype.card κ ≤ Fintype.card ι + Fintype.card μ) (x : κ → K) (hx : t *ᵥ x = 0) : ∃ y, s *ᵥ y = x := by
  have hle : LinearMap.range s.mulVecLin ≤ LinearMap.ker t.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    simp [mulVec_mulVec, h₀]
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ((LinearMap.ker_eq_bot' (f := s.mulVecLin)).2 hs))
  rw [LinearMap.range_eq_top.2 ht, finrank_top] at h1
  simp only [finrank_fintype_fun_eq_card] at h1 h2
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega) ▸ hx : x ∈ LinearMap.range s.mulVecLin)

section One
variable {g : Matrix (Fin 2) (Fin 2) K}

theorem eq_of_det_lem_58 (hg : g.det ≠ 0) (q : ℕ) {e : ℕ} (y : Fin e → K) :
    matrixDef_76 g q e *ᵥ (matrixDef_277 g e *ᵥ y) = trunc K q e *ᵥ y := by
  rw [matrixDef_76, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 hg e)),
    Matrix.mul_one]

theorem aux_iff_lem_236 {q e : ℕ} {y : Fin e → K} : trunc K q e *ᵥ y = 0 ↔ ∀ j : Fin e, j < q → y j = 0 := by
  constructor
  · intro h j hj
    simpa [trunc, mulVec, dotProduct, Fin.val_inj] using congrFun h ⟨j, hj⟩
  · intro h
    funext i
    show ∑ j, trunc K q e i j * y j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [trunc]
    split_ifs with hij
    · rw [h j (by have := i.2; omega), mul_zero]
    · rw [zero_mul]

theorem eq_of_det_lem (hg : g.det ≠ 0) {e : ℕ} (x : Fin e → K) : ∃ y, x = matrixDef_277 g e *ᵥ y :=
  ⟨(matrixDef_277 g e)⁻¹ *ᵥ x, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 hg e)), one_mulVec]⟩

theorem sum_lt_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (y : Fin e → K) :
    (∑ j, C (y j) * (polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j))).degree < e := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (lt_of_matrix_lem_2 g j))

private theorem sum_lem_243 {m q : ℕ} (y : Fin (m + q) → K) (hy : ∀ j : Fin (m + q), j < q → y j = 0) :
    ∑ i, C (y i) * (polyMatrixDef_9 g 0 ^ (i : ℕ) * polyMatrixDef_9 g 1 ^ (m + q - 1 - i)) =
      polyMatrixDef_9 g 0 ^ q * ∑ j : Fin m, C (y (j.addNat q)) * (polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (m - 1 - j)) := by
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective (Fin.addNat · q) (fun a b hab => by simpa [Fin.ext_iff] using hab) _ _
    (fun i hi => ?_) fun j => ?_).symm
  · have := i.2
    rw [hy i (by by_contra h; exact hi ⟨⟨i - q, by omega⟩, Fin.ext (by simp; omega)⟩), C_0, zero_mul]
  · simp only [Fin.val_addNat, show m + q - 1 - ((j : ℕ) + q) = m - 1 - j by omega, pow_add]
    ring

theorem aux_lem_29245 (hg : g.det ≠ 0) {q m : ℕ} {f : K[X]} (hf : f.degree < (m + q : ℕ))
    (h : matrixDef_76 g q (m + q) *ᵥ aux_decl_138 (m + q) f = 0) : ∃ u : K[X], u.degree < m ∧ f = polyMatrixDef_9 g 0 ^ q * u := by
  obtain ⟨y, hy⟩ := eq_of_det_lem hg (aux_decl_138 (m + q) f)
  have hz := (aux_iff_lem_236 (q := q)).1 (by rw [← eq_of_det_lem_58 hg, ← hy, h])
  exact ⟨_, sum_lt_of_matrix_lem g _, (eq_of_poly_lem_36 hf (sum_lt_of_matrix_lem g y) (by rw [hy, sum_eq_of_matrix_lem_30])).trans (sum_lem_243 y hz)⟩

theorem eq_zero_of_poly_det_lem (hg : g.det ≠ 0) (q : ℕ) {m : ℕ} {u : K[X]} (hu : u.degree < m) :
    matrixDef_76 g q (m + q) *ᵥ aux_decl_138 (m + q) (polyMatrixDef_9 g 0 ^ q * u) = 0 := by
  obtain ⟨z, hz⟩ := eq_of_det_lem hg (aux_decl_138 m u)
  let y : Fin (m + q) → K := fun i => if h : q ≤ (i : ℕ) then z ⟨i - q, by have := i.2; omega⟩ else 0
  have hy : ∀ j : Fin (m + q), j < q → y j = 0 := fun j hj => by simp [y, show ¬ q ≤ (j : ℕ) by omega]
  have key : polyMatrixDef_9 g 0 ^ q * u = ∑ i, C (y i) * (polyMatrixDef_9 g 0 ^ (i : ℕ) * polyMatrixDef_9 g 1 ^ (m + q - 1 - i)) := by
    rw [sum_lem_243 y hy, eq_of_poly_lem_36 hu (sum_lt_of_matrix_lem g z) (by rw [hz, sum_eq_of_matrix_lem_30])]
    simp [y]
  rw [key, ← sum_eq_of_matrix_lem_30, eq_of_det_lem_58 hg, aux_iff_lem_236]
  exact hy

theorem ne_zero_of_det_lem (hg : g.det ≠ 0) : polyMatrixDef_9 g 0 ≠ 0 := fun h => hg <| by
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp [polyMatrixDef_9] at h0 h1
  simp [det_fin_two, h0, h1]

theorem of_matrix_lem_295 {g' : Matrix (Fin 2) (Fin 2) K} (h : g 0 0 * g' 0 1 ≠ g 0 1 * g' 0 0) :
    IsCoprime (polyMatrixDef_9 g 0) (polyMatrixDef_9 g' 0) := by
  set c := g' 0 0 * g 0 1 - g 0 0 * g' 0 1 with hc'
  have hc : c ≠ 0 := fun h0 => h (by rw [hc'] at h0; linear_combination -h0)
  refine ⟨C (g' 0 0 / c), C (-g 0 0 / c), ?_⟩
  have e1 := congrArg C (show g' 0 0 / c * g 0 0 + -g 0 0 / c * g' 0 0 = 0 by ring)
  have e2 := congrArg C (show g' 0 0 / c * g 0 1 + -g 0 0 / c * g' 0 1 = 1 by rw [← div_self hc, hc']; ring)
  simp only [map_add, map_mul, map_zero, map_one] at e1 e2
  simp only [polyMatrixDef_9]
  linear_combination X * e1 + e2
end One

section h_step_26100
variable {k : ℕ} {g : Fin k → Matrix (Fin 2) (Fin 2) K} (hg : ∀ v, (g v).det ≠ 0) (q : Fin k → ℕ)

theorem poly_finset_le_lem_2 (v : Fin k) :
    (∏ w ∈ Finset.univ.erase v, polyMatrixDef_9 (g w) 0 ^ q w).natDegree ≤ ∑ w ∈ Finset.univ.erase v, q w :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => poly_le_of_matrix_lem_3 _ _ _)

include hg in
theorem sum_prod_eq_zero_of_poly_lem {e : ℕ} {u : K[X]} (hu : u.degree < e) (v : Fin k) :
    matrixDef_76 (g v) (q v) (e + ∑ w, q w) *ᵥ aux_decl_138 _ ((∏ w, polyMatrixDef_9 (g w) 0 ^ q w) * u) = 0 := by
  have hs : e + ∑ w, q w = (e + ∑ w ∈ Finset.univ.erase v, q w) + q v := by
    rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  rw [hs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc]
  exact eq_zero_of_poly_det_lem (hg v) (q v) (lt_of_poly_lem_7 (poly_finset_le_lem_2 q v) hu)

include hg in
theorem prod_lem_88 (aux_sym_6434 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < (e + ∑ w, q w : ℕ)) (h : ∀ v, matrixDef_76 (g v) (q v) (e + ∑ w, q w) *ᵥ aux_decl_138 _ f = 0) :
    ∃ u : K[X], u.degree < e ∧ f = (∏ w, polyMatrixDef_9 (g w) 0 ^ q w) * u := by
  classical
  by_cases aux_sym_706 : f = 0
  · exact ⟨0, by simp, by simp [aux_sym_706]⟩
  have aux_sym_2075 : ∀ v, ∃ u : K[X], u.degree < (e + ∑ w ∈ Finset.univ.erase v, q w : ℕ) ∧ f = polyMatrixDef_9 (g v) 0 ^ q v * u := by
    intro v
    have hN : e + ∑ w ∈ Finset.univ.erase v, q w + q v = e + ∑ w, q w := by
      rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    exact aux_lem_29245 (hg v) (q := q v) (m := e + ∑ w ∈ Finset.univ.erase v, q w)
      (hN ▸ hf) (hN ▸ h v)
  obtain ⟨u, hu⟩ : (∏ w, polyMatrixDef_9 (g w) 0 ^ q w) ∣ f :=
    Fintype.prod_dvd_of_coprime (fun v w hvw => (of_matrix_lem_295 (aux_sym_6434 hvw)).pow)
      fun v => let ⟨u, _, hu⟩ := aux_sym_2075 v; ⟨u, hu⟩
  refine ⟨u, ?_, hu⟩
  have hP : ∀ w, polyMatrixDef_9 (g w) 0 ^ q w ≠ 0 := fun w => pow_ne_zero _ (ne_zero_of_det_lem (hg w))
  have hu0 : u ≠ 0 := by rintro rfl; exact aux_sym_706 (by rw [hu, mul_zero])
  have aux_sym_8921 : ∀ w, (polyMatrixDef_9 (g w) 0).natDegree = if g w 0 0 = 0 then 0 else 1 := fun w => by
    split_ifs with h0 <;> simp [polyMatrixDef_9, h0]
  have hfd : f.natDegree = ∑ w, q w * (polyMatrixDef_9 (g w) 0).natDegree + u.natDegree := by
    rw [hu, natDegree_mul (Finset.prod_ne_zero_iff.2 fun w _ => hP w) hu0, natDegree_prod _ _ fun w _ => hP w]
    simp only [natDegree_pow]
  rw [← natDegree_lt_iff_degree_lt hu0]
  have hlt := (natDegree_lt_iff_degree_lt aux_sym_706).2 hf
  by_cases hinf : ∃ v, g v 0 0 = 0
  · obtain ⟨v, aux_sym_6589⟩ := hinf
    obtain ⟨u', hu', h_step_3744⟩ := aux_sym_2075 v
    have h_step_19278 : u' ≠ 0 := by rintro rfl; exact aux_sym_706 (by rw [h_step_3744, mul_zero])
    have h1 : f.natDegree = u'.natDegree := by
      simp [h_step_3744, natDegree_mul (hP v) h_step_19278, aux_sym_8921, aux_sym_6589]
    have h2 := (natDegree_lt_iff_degree_lt h_step_19278).2 hu'
    have h3 : ∑ w, q w * (polyMatrixDef_9 (g w) 0).natDegree = ∑ w ∈ Finset.univ.erase v, q w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), aux_sym_8921, if_pos aux_sym_6589, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun w hw => ?_
      have aux_sym_8036 : g w 0 0 ≠ 0 := fun h0 => aux_sym_6434 (Finset.ne_of_mem_erase hw) (by simp [h0, aux_sym_6589])
      rw [aux_sym_8921, if_neg aux_sym_8036, mul_one]
    omega
  · push Not at hinf
    have h3 : ∑ w, q w * (polyMatrixDef_9 (g w) 0).natDegree = ∑ w, q w :=
      Finset.sum_congr rfl fun w _ => by rw [aux_sym_8921, if_neg (hinf w), mul_one]
    omega
end h_step_26100

end aux_sym_4249.aux_sym_10033.AuxNs1672
