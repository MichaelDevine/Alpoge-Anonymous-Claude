module
public import Proofs.MatrixLinear.MatrixLinearOneNsCoeffEq6

@[expose] public section

open Polynomial Matrix Module
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearOneNs
variable {K : Type} [Field K]

theorem surj_prop_of_matrix_card_lem {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) (hc : Fintype.card ι + Fintype.card μ ≤ Fintype.card κ) :
    Function.Surjective t.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := Submodule.finrank_mono (show LinearMap.ker t.mulVecLin ≤ LinearMap.range s.mulVecLin from h)
  have h3 := LinearMap.finrank_range_le s.mulVecLin
  have h4 := Submodule.finrank_le (LinearMap.range t.mulVecLin)
  simp only [finrank_fintype_fun_eq_card] at h1 h3 h4
  exact (LinearMap.range_eq_top (f := t.mulVecLin)).1 (Submodule.eq_top_of_finrank_eq (by rw [finrank_fintype_fun_eq_card]; omega))

theorem matrix_linear_exists_of_matrix_surj_lem {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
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

theorem matrix_linear_eq_of_det_lem_78 (hg : g.det ≠ 0) (q : ℕ) {e : ℕ} (y : Fin e → K) :
    matrixMatrixDef_86 g q e *ᵥ (matrixDef_736 g e *ᵥ y) = trunc K q e *ᵥ y := by
  rw [matrixMatrixDef_86, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 hg e)),
    Matrix.mul_one]

theorem det_exists_lem_8 {q e : ℕ} {y : Fin e → K} : trunc K q e *ᵥ y = 0 ↔ ∀ j : Fin e, j < q → y j = 0 := by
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

theorem matrix_deg_exists_of_det_lem (hg : g.det ≠ 0) {e : ℕ} (x : Fin e → K) : ∃ y, x = matrixDef_736 g e *ᵥ y :=
  ⟨(matrixDef_736 g e)⁻¹ *ᵥ x, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 hg e)), one_mulVec]⟩

theorem deg_sum_lt_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (y : Fin e → K) :
    (∑ j, C (y j) * (matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j))).degree < e := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (deg_lt_of_matrix_lem g j))

private theorem matrix_linear_prop_of_sum_lem_120 {m q : ℕ} (y : Fin (m + q) → K) (hy : ∀ j : Fin (m + q), j < q → y j = 0) :
    ∑ i, C (y i) * (matrixMatrixDef_274 g 0 ^ (i : ℕ) * matrixMatrixDef_274 g 1 ^ (m + q - 1 - i)) =
      matrixMatrixDef_274 g 0 ^ q * ∑ j : Fin m, C (y (j.addNat q)) * (matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (m - 1 - j)) := by
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective (Fin.addNat · q) (fun a b hab => by simpa [Fin.ext_iff] using hab) _ _
    (fun i hi => ?_) fun j => ?_).symm
  · have := i.2
    rw [hy i (by by_contra h; exact hi ⟨⟨i - q, by omega⟩, Fin.ext (by simp; omega)⟩), C_0, zero_mul]
  · simp only [Fin.val_addNat, show m + q - 1 - ((j : ℕ) + q) = m - 1 - j by omega, pow_add]
    ring

theorem deg_lt_of_det_lem (hg : g.det ≠ 0) {q m : ℕ} {f : K[X]} (hf : f.degree < (m + q : ℕ))
    (h : matrixMatrixDef_86 g q (m + q) *ᵥ coeff_eq_lem_6 (m + q) f = 0) : ∃ u : K[X], u.degree < m ∧ f = matrixMatrixDef_274 g 0 ^ q * u := by
  obtain ⟨y, hy⟩ := matrix_deg_exists_of_det_lem hg (coeff_eq_lem_6 (m + q) f)
  have hz := (det_exists_lem_8 (q := q)).1 (by rw [← matrix_linear_eq_of_det_lem_78 hg, ← hy, h])
  exact ⟨_, deg_sum_lt_of_matrix_lem g _, (polynomial_rings_eq_of_deg_lem_2 hf (deg_sum_lt_of_matrix_lem g y) (by rw [hy, sum_eq_of_matrix_lem_114])).trans (matrix_linear_prop_of_sum_lem_120 y hz)⟩

theorem matrix_linear_eq_zero_of_det_deg_lem (hg : g.det ≠ 0) (q : ℕ) {m : ℕ} {u : K[X]} (hu : u.degree < m) :
    matrixMatrixDef_86 g q (m + q) *ᵥ coeff_eq_lem_6 (m + q) (matrixMatrixDef_274 g 0 ^ q * u) = 0 := by
  obtain ⟨z, hz⟩ := matrix_deg_exists_of_det_lem hg (coeff_eq_lem_6 m u)
  let y : Fin (m + q) → K := fun i => if h : q ≤ (i : ℕ) then z ⟨i - q, by have := i.2; omega⟩ else 0
  have hy : ∀ j : Fin (m + q), j < q → y j = 0 := fun j hj => by simp [y, show ¬ q ≤ (j : ℕ) by omega]
  have key : matrixMatrixDef_274 g 0 ^ q * u = ∑ i, C (y i) * (matrixMatrixDef_274 g 0 ^ (i : ℕ) * matrixMatrixDef_274 g 1 ^ (m + q - 1 - i)) := by
    rw [matrix_linear_prop_of_sum_lem_120 y hy, polynomial_rings_eq_of_deg_lem_2 hu (deg_sum_lt_of_matrix_lem g z) (by rw [hz, sum_eq_of_matrix_lem_114])]
    simp [y]
  rw [key, ← sum_eq_of_matrix_lem_114, matrix_linear_eq_of_det_lem_78 hg, det_exists_lem_8]
  exact hy

theorem matrix_linear_ne_zero_of_det_lem (hg : g.det ≠ 0) : matrixMatrixDef_274 g 0 ≠ 0 := fun h => hg <| by
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp [matrixMatrixDef_274] at h0 h1
  simp [det_fin_two, h0, h1]

theorem coprime_prop_of_matrix_lem {g' : Matrix (Fin 2) (Fin 2) K} (h : g 0 0 * g' 0 1 ≠ g 0 1 * g' 0 0) :
    IsCoprime (matrixMatrixDef_274 g 0) (matrixMatrixDef_274 g' 0) := by
  set c := g' 0 0 * g 0 1 - g 0 0 * g' 0 1 with hc'
  have hc : c ≠ 0 := fun h0 => h (by rw [hc'] at h0; linear_combination -h0)
  refine ⟨C (g' 0 0 / c), C (-g 0 0 / c), ?_⟩
  have e1 := congrArg C (show g' 0 0 / c * g 0 0 + -g 0 0 / c * g' 0 0 = 0 by ring)
  have e2 := congrArg C (show g' 0 0 / c * g 0 1 + -g 0 0 / c * g' 0 1 = 1 by rw [← div_self hc, hc']; ring)
  simp only [map_add, map_mul, map_zero, map_one] at e1 e2
  simp only [matrixMatrixDef_274]
  linear_combination X * e1 + e2
end One

section h_step_hyp_29536
variable {k : ℕ} {g : Fin k → Matrix (Fin 2) (Fin 2) K} (hg : ∀ v, (g v).det ≠ 0) (q : Fin k → ℕ)

theorem nat_deg_sum_prod_le_lem_2 (v : Fin k) :
    (∏ w ∈ Finset.univ.erase v, matrixMatrixDef_274 (g w) 0 ^ q w).natDegree ≤ ∑ w ∈ Finset.univ.erase v, q w :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => matrix_nat_deg_le_lem_4 _ _ _)

include hg in
theorem sum_prod_eq_zero_of_deg_lem {e : ℕ} {u : K[X]} (hu : u.degree < e) (v : Fin k) :
    matrixMatrixDef_86 (g v) (q v) (e + ∑ w, q w) *ᵥ coeff_eq_lem_6 _ ((∏ w, matrixMatrixDef_274 (g w) 0 ^ q w) * u) = 0 := by
  have hs : e + ∑ w, q w = (e + ∑ w ∈ Finset.univ.erase v, q w) + q v := by
    rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  rw [hs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc]
  exact matrix_linear_eq_zero_of_det_deg_lem (hg v) (q v) (deg_lt_of_nat_deg_lem_4 (nat_deg_sum_prod_le_lem_2 q v) hu)

include hg in
theorem diff_on_diff_prod_mem_lem_8 (IsMatrixLePred24 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < (e + ∑ w, q w : ℕ)) (h : ∀ v, matrixMatrixDef_86 (g v) (q v) (e + ∑ w, q w) *ᵥ coeff_eq_lem_6 _ f = 0) :
    ∃ u : K[X], u.degree < e ∧ f = (∏ w, matrixMatrixDef_274 (g w) 0 ^ q w) * u := by
  classical
  by_cases core_arithmetic_eq_zero_lem_46 : f = 0
  · exact ⟨0, by simp, by simp [core_arithmetic_eq_zero_lem_46]⟩
  have log_height_le_lem_26 : ∀ v, ∃ u : K[X], u.degree < (e + ∑ w ∈ Finset.univ.erase v, q w : ℕ) ∧ f = matrixMatrixDef_274 (g v) 0 ^ q v * u := by
    intro v
    have hN : e + ∑ w ∈ Finset.univ.erase v, q w + q v = e + ∑ w, q w := by
      rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    exact deg_lt_of_det_lem (hg v) (q := q v) (m := e + ∑ w ∈ Finset.univ.erase v, q w)
      (hN ▸ hf) (hN ▸ h v)
  obtain ⟨u, hu⟩ : (∏ w, matrixMatrixDef_274 (g w) 0 ^ q w) ∣ f :=
    Fintype.prod_dvd_of_coprime (fun v w hvw => (coprime_prop_of_matrix_lem (IsMatrixLePred24 hvw)).pow)
      fun v => let ⟨u, _, hu⟩ := log_height_le_lem_26 v; ⟨u, hu⟩
  refine ⟨u, ?_, hu⟩
  have hP : ∀ w, matrixMatrixDef_274 (g w) 0 ^ q w ≠ 0 := fun w => pow_ne_zero _ (matrix_linear_ne_zero_of_det_lem (hg w))
  have hu0 : u ≠ 0 := by rintro rfl; exact core_arithmetic_eq_zero_lem_46 (by rw [hu, mul_zero])
  have IsPolyCoeffNatDegLePred6 : ∀ w, (matrixMatrixDef_274 (g w) 0).natDegree = if g w 0 0 = 0 then 0 else 1 := fun w => by
    split_ifs with h0 <;> simp [matrixMatrixDef_274, h0]
  have hfd : f.natDegree = ∑ w, q w * (matrixMatrixDef_274 (g w) 0).natDegree + u.natDegree := by
    rw [hu, natDegree_mul (Finset.prod_ne_zero_iff.2 fun w _ => hP w) hu0, natDegree_prod _ _ fun w _ => hP w]
    simp only [natDegree_pow]
  rw [← natDegree_lt_iff_degree_lt hu0]
  have hlt := (natDegree_lt_iff_degree_lt core_arithmetic_eq_zero_lem_46).2 hf
  by_cases hinf : ∃ v, g v 0 0 = 0
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hinf
    obtain ⟨u', hu', h_step_hyp_4250⟩ := log_height_le_lem_26 v
    have h_ne_zero_hyp_660 : u' ≠ 0 := by rintro rfl; exact core_arithmetic_eq_zero_lem_46 (by rw [h_step_hyp_4250, mul_zero])
    have h1 : f.natDegree = u'.natDegree := by
      simp [h_step_hyp_4250, natDegree_mul (hP v) h_ne_zero_hyp_660, IsPolyCoeffNatDegLePred6, core_arithmetic_eq_lem_15176]
    have h2 := (natDegree_lt_iff_degree_lt h_ne_zero_hyp_660).2 hu'
    have h3 : ∑ w, q w * (matrixMatrixDef_274 (g w) 0).natDegree = ∑ w ∈ Finset.univ.erase v, q w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), IsPolyCoeffNatDegLePred6, if_pos core_arithmetic_eq_lem_15176, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun w hw => ?_
      have coeff_ne_zero_of_val_lem : g w 0 0 ≠ 0 := fun h0 => IsMatrixLePred24 (Finset.ne_of_mem_erase hw) (by simp [h0, core_arithmetic_eq_lem_15176])
      rw [IsPolyCoeffNatDegLePred6, if_neg coeff_ne_zero_of_val_lem, mul_one]
    omega
  · push Not at hinf
    have h3 : ∑ w, q w * (matrixMatrixDef_274 (g w) 0).natDegree = ∑ w, q w :=
      Finset.sum_congr rfl fun w _ => by rw [IsPolyCoeffNatDegLePred6, if_neg (hinf w), mul_one]
    omega
end h_step_hyp_29536

end PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearOneNs
