import Proofs.ArtinGalois.EffectiveFormCoreArithmeticNs3170
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace ArtinGaloisNs1310
open MvPolynomial V.SchemeSetting SearchHeights

theorem polynomial_rings_eq_lem_34 {R : Type} (a : R) (x : ℕ → R) : computable_eq_lem_6 a x 0 = a := rfl

theorem polynomial_rings_lt_lem {R : Type} (a : R) (x : ℕ → R) (n : ℕ) : computable_eq_lem_6 a x (n + 1) = x n := rfl

theorem polynomial_rings_eq_lem_3706 {β : Type} (n i : ℕ) (f : ℕ → β) (d : β) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem mvpoly_poly_eq_lem_646 (n i : ℕ) (f : ℕ → SearchProcedure) (hi : ¬i < n) : ((List.range n).map f).getD i [] = [] := by
  simp [List.getD_eq_getElem?_getD, hi]

end ArtinGaloisNs1310
open MvPolynomial V.SchemeSetting SearchHeights ArtinGaloisNs1310

theorem polynomial_rings_eq_lem_7026 : IsMatrixLinearEqPred1746 := by
  intro core_arithmetic_eq_lem_14920 IsMatrixLinearExistsPred212 out E x hs
  classical
  obtain ⟨n, D, ArtinGaloisNs444, R, hD, h_step_hyp_58940⟩ := IsMatrixLinearPropPred IsMatrixLinearExistsPred212 E x hs
  let h := core_arithmetic_eq_lem_14920.code
  let polynomial_rings_eq_of_mvpoly_poly_lem_288 : ℕ → MvPolynomial ℕ ℤ := fun j => X (2 * j)
  let e1 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 1 - 1
  let e2 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 3 ^ (n + 1) +
    ∑ k ∈ Finset.range (n + 1), rename (2 * ·) (ArtinGaloisNs444 k) * X 3 ^ k
  let V : ℕ → MvPolynomial ℕ ℤ := IsMatrixLinearLePred76 polynomial_rings_eq_of_mvpoly_poly_lem_288 fun i => if i < core_arithmetic_lt_lem_330 E then aeval (computable_eq_lem_6 (X 3) polynomial_rings_eq_of_mvpoly_poly_lem_288) (R i) * X 1 else 0
  let matrix_linear_eq_lem_9940 : MvPolynomial ℕ ℤ := ∑ l ∈ Finset.range E.length, (E.getD l []).val V * X (2 * (l + 3) + 1) - 1
  let EB : List SearchProcedure := [mvpolyPolyMvpolyDef_10 h e1, mvpolyPolyMvpolyDef_10 h e2, mvpolyPolyMvpolyDef_10 h matrix_linear_eq_lem_9940]
  let h_eq_hyp_8426 : (ℕ → ℂ) → (ℕ → ℂ) → SearchProcedure → ℂ := fun x' y c =>
    c.val (IsMatrixLinearLePred76 x' fun i => if i < core_arithmetic_lt_lem_330 E then aeval (computable_eq_lem_6 (y 1) x') (R i) * y 0 else 0)
  have key : ∀ x' y : ℕ → ℂ, (∀ c ∈ EB, c.val (coreArithmeticDef_1216 x' y) = 0) ↔
      (aeval x' D * y 0 - 1 = 0 ∧
        aeval x' D * y 1 ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (ArtinGaloisNs444 k) * y 1 ^ k = 0 ∧
        ∑ l ∈ Finset.range E.length, h_eq_hyp_8426 x' y (E.getD l []) * y (l + 3) - 1 = 0) := by
    intro x' y
    have hdb : ∀ P : MvPolynomial ℕ ℤ, aeval (coreArithmeticDef_1216 x' y) (rename (2 * ·) P) = aeval x' P := fun P => by
      have e : (coreArithmeticDef_1216 x' y ∘ fun j => 2 * j) = x' := funext fun j => core_arithmetic_eq_lem_16074 x' y j
      rw [aeval_rename, e]
    have h1 : coreArithmeticDef_1216 x' y 1 = y 0 := core_arithmetic_eq_zero_lem_388 x' y 0
    have h3 : coreArithmeticDef_1216 x' y 3 = y 1 := core_arithmetic_eq_zero_lem_388 x' y 1
    have hcons : (fun i => aeval (coreArithmeticDef_1216 x' y) (computable_eq_lem_6 (X 3) polynomial_rings_eq_of_mvpoly_poly_lem_288 i)) = computable_eq_lem_6 (y 1) x' := by
      funext s
      cases s with
      | zero => simp only [polynomial_rings_eq_lem_34, aeval_X, h3]
      | succ s => simp only [polynomial_rings_lt_lem, polynomial_rings_eq_of_mvpoly_poly_lem_288, aeval_X, core_arithmetic_eq_lem_16074]
    have hh : ∀ p : MvPolynomial ℕ ℤ, aeval (coreArithmeticDef_1216 x' y) (aeval (computable_eq_lem_6 (X 3) polynomial_rings_eq_of_mvpoly_poly_lem_288) p) = aeval (computable_eq_lem_6 (y 1) x') p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp, aeval_X]
        exact congrArg _ (congrFun hcons i)
    have hV : ∀ t, aeval (coreArithmeticDef_1216 x' y) (V t) =
        IsMatrixLinearLePred76 x' (fun i => if i < core_arithmetic_lt_lem_330 E then aeval (computable_eq_lem_6 (y 1) x') (R i) * y 0 else 0) t := by
      intro t
      simp only [V, IsMatrixLinearLePred76]
      split_ifs with ht hi
      · simp only [polynomial_rings_eq_of_mvpoly_poly_lem_288, aeval_X, core_arithmetic_eq_lem_16074]
      · rw [map_mul, aeval_X, h1]
        rw [hh]
      · simp
    have hc : ∀ c : SearchProcedure, aeval (coreArithmeticDef_1216 x' y) (c.val V) = h_eq_hyp_8426 x' y c := fun c => by
      rw [← artin_galois_eq_lem_8756 (aeval (R := ℤ) (coreArithmeticDef_1216 x' y))]
      exact congrArg (fun v => c.val v) (funext hV)
    simp only [EB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, artin_galois_eq_of_mvpoly_poly_lem_120]
    simp only [e1, e2, matrix_linear_eq_lem_9940, map_sub, map_add, map_mul, map_pow, map_sum, map_one, aeval_X, hdb, h1, h3,
      core_arithmetic_eq_zero_lem_388, hc]
  obtain ⟨A, d2, hA, has_deriv_eq_lem_62, h_eq_hyp_4572⟩ := out EB x (by
    rintro ⟨y, hy⟩
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (key x y).mp hy
    have hy0 : y 0 = (aeval x D)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp linear_recurrence_eq_lem_486)
    have hE := h_step_hyp_58940 (y 1) linear_recurrence_eq_lem_500
    have hz : ∀ l ∈ Finset.range E.length, h_eq_hyp_8426 x y (E.getD l []) * y (l + 3) = 0 := by
      intro l hl
      have hmem : E.getD l [] ∈ E := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hl)]
        exact List.getElem_mem _
      have := hE _ hmem
      rw [show h_eq_hyp_8426 x y (E.getD l []) = 0 from ?_, zero_mul]
      rw [← this, artin_galois_eq_lem_7180]
      simp only [h_eq_hyp_8426, hy0, div_eq_mul_inv]
    rw [Finset.sum_eq_zero hz, zero_sub] at linear_recurrence_eq_lem_320
    exact one_ne_zero (neg_eq_zero.mp linear_recurrence_eq_lem_320))
  let has_deriv_deriv_eq_lem_2 : MvPolynomial ℕ ℤ := d2.val X
  have h_step_hyp_55268 : ∀ v : ℕ → ℂ, d2.val v = aeval v has_deriv_deriv_eq_lem_2 := fun v => mvpoly_poly_eq_lem_1990 v d2
  refine ⟨A, (List.range (n + 1)).map (fun k => mvpolyPolyMvpolyDef_10 h (ArtinGaloisNs444 k * has_deriv_deriv_eq_lem_2)),
    (List.range (core_arithmetic_lt_lem_330 E)).map (fun i => mvpolyPolyMvpolyDef_10 h (R i * rename Nat.succ has_deriv_deriv_eq_lem_2)), mvpolyPolyMvpolyDef_10 h (D * has_deriv_deriv_eq_lem_2), n, hA, ?_, ?_⟩
  · rw [artin_galois_eq_of_mvpoly_poly_lem_120, map_mul, ← h_step_hyp_55268]
    exact mul_ne_zero hD has_deriv_eq_lem_62
  intro x' hA' hd' θ hθ c hc
  rw [artin_galois_eq_of_mvpoly_poly_lem_120, map_mul] at hd'
  have hD' : aeval x' D ≠ 0 := left_ne_zero_of_mul hd'
  have h_deriv_le_hyp_2 : aeval x' has_deriv_deriv_eq_lem_2 ≠ 0 := right_ne_zero_of_mul hd'
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (ArtinGaloisNs444 k) * θ ^ k = 0 := by
    rw [artin_galois_eq_of_mvpoly_poly_lem_120, map_mul, sumDef_22] at hθ
    have e : ∑ i ∈ Finset.range (n + 1),
        (((List.range (n + 1)).map fun k => mvpolyPolyMvpolyDef_10 h (ArtinGaloisNs444 k * has_deriv_deriv_eq_lem_2)).getD i []).val x' * θ ^ i =
          aeval x' has_deriv_deriv_eq_lem_2 * ∑ k ∈ Finset.range (n + 1), aeval x' (ArtinGaloisNs444 k) * θ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [polynomial_rings_eq_lem_3706 _ _ _ _ (Finset.mem_range.mp hi), artin_galois_eq_of_mvpoly_poly_lem_120, map_mul]
      ring
    rw [e] at hθ
    have : aeval x' has_deriv_deriv_eq_lem_2 * (aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (ArtinGaloisNs444 k) * θ ^ k) = 0 := by
      rw [← hθ]; ring
    exact (mul_eq_zero.mp this).resolve_left h_deriv_le_hyp_2
  have h_eq_hyp_9734 : (fun i => (((List.range (core_arithmetic_lt_lem_330 E)).map fun i => mvpolyPolyMvpolyDef_10 h (R i * rename Nat.succ has_deriv_deriv_eq_lem_2)).getD i []).val
      (computable_eq_lem_6 θ x') / (mvpolyPolyMvpolyDef_10 h (D * has_deriv_deriv_eq_lem_2)).val x') =
        fun i => if i < core_arithmetic_lt_lem_330 E then aeval (computable_eq_lem_6 θ x') (R i) * (aeval x' D)⁻¹ else 0 := by
    funext i
    by_cases hi : i < core_arithmetic_lt_lem_330 E
    · simp only [hi, ↓reduceIte]
      rw [polynomial_rings_eq_lem_3706 _ _ _ _ hi, artin_galois_eq_of_mvpoly_poly_lem_120, artin_galois_eq_of_mvpoly_poly_lem_120, map_mul, map_mul, aeval_rename]
      have e : (computable_eq_lem_6 θ x' ∘ Nat.succ) = x' := rfl
      rw [e]
      field_simp
    · simp only [hi, ↓reduceIte]
      rw [mvpoly_poly_eq_lem_646 _ _ _ hi]
      simp [SearchProcedure.val]
  rw [h_eq_hyp_9734]
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨l, hl, hlc⟩ := List.mem_iff_getElem.mp hc
  let IsNormLePred22 : ℂ := c.val (coreArithmeticDef_1216 x' fun i => if i < core_arithmetic_lt_lem_330 E then aeval (computable_eq_lem_6 θ x') (R i) * (aeval x' D)⁻¹ else 0)
  let y : ℕ → ℂ := fun t => if t = 0 then (aeval x' D)⁻¹ else if t = 1 then θ else if t = l + 3 then IsNormLePred22⁻¹ else 0
  have hy0 : y 0 = (aeval x' D)⁻¹ := by simp [y]
  have hy1 : y 1 = θ := by simp [y]
  have zmodDef_48 : ∀ l', h_eq_hyp_8426 x' y (E.getD l' []) = (E.getD l' []).val
      (coreArithmeticDef_1216 x' fun i => if i < core_arithmetic_lt_lem_330 E then aeval (computable_eq_lem_6 θ x') (R i) * (aeval x' D)⁻¹ else 0) := by
    intro l'
    simp only [h_eq_hyp_8426, hy0, hy1, artin_galois_eq_lem_7180]
  refine h_eq_hyp_4572 x' hA' ?_ ⟨y, (key x' y).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [← h_step_hyp_55268] at h_deriv_le_hyp_2
    exact h_deriv_le_hyp_2
  · rw [hy0, mul_inv_cancel₀ hD', sub_self]
  · rw [hy1]; exact matrix_linear_eq_of_mvpoly_poly_lem_444
  · rw [Finset.sum_eq_single l]
    · rw [zmodDef_48, List.getD_eq_getElem _ _ hl, hlc]
      have h_eq_hyp_7082 : y (l + 3) = IsNormLePred22⁻¹ := by simp [y]
      rw [h_eq_hyp_7082, mul_inv_cancel₀ coeff_ne_zero_of_val_lem, sub_self]
    · intro l' _ hl'
      have h_eq_hyp_7082 : y (l' + 3) = 0 := by simp [y, hl']
      rw [h_eq_hyp_7082, mul_zero]
    · intro hl'
      exact absurd (Finset.mem_range.mpr hl) hl'

end Arithmetic2.EffectiveForm
