module

public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleBlocksMatrixLinearIff
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDegNatDeg

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2026
namespace MatrixLinearNs2276
open CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_mem_of_matrix_lem_44 (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (sum_eq_of_has_deriv_lem fun _ : ι => S).1) :
    arithmeticAction M.W t x ∈ (sum_eq_of_has_deriv_lem fun _ : κ => S).1 := by
  refine (matrix_linear_iff_lem_502 _ _).2 fun k => ?_
  have e : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [matrix_sum_iff_lem_12]
  rw [e]
  exact S.1.sum_mem fun i _ => S.1.smul_mem _ ((matrix_linear_iff_lem_502 _ _).1 hx i)

theorem matrix_linear_mem_of_matrix_det_lem [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : arithmeticAction M.W t x ∈ (sum_eq_of_has_deriv_lem fun _ : ι => S).1) : x ∈ (sum_eq_of_has_deriv_lem fun _ : ι => S).1 := by
  have := matrix_linear_mem_of_matrix_lem_44 t⁻¹ hx
  rwa [core_arithmetic_eq_lem_6568, Matrix.nonsing_inv_mul t ht.isUnit, core_arithmetic_eq_lem_248] at this

theorem matrix_le_lem_96 (t : Matrix κ ι K) (A : M.Sub ι) : matrixLinearDef_900 (M := M) (A.map t) ≤ matrixLinearDef_900 A := by
  rw [convex_measure_eq_of_matrix_lem_64 t A]
  exact le_add_of_nonneg_right (matrix_le_lem_220 _)

theorem matrix_linear_le_of_matrix_lem_32 (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    matrixLinearDef_900 A ≤ matrixLinearDef_900 (M := M) (A ⊓ Z.tensorLiouvilleDef_10 t) + matrixLinearDef_900 B := by
  have h₁ := convex_measure_eq_of_matrix_lem_64 t A
  have h₂ := convex_measure_eq_of_matrix_lem_64 t (A ⊓ Z.tensorLiouvilleDef_10 t)
  have h₃ := convex_measure_eq_lem_6674 (M := M) (A.map t) Z
  have h₄ := convex_measure_eq_lem_6674 B Z
  have h₅ := core_arithmetic_le_lem_1328 (M := M) (sup_le h le_sup_right)
  have h₆ := matrix_le_lem_220 (B ⊓ Z)
  rw [submodule_matrix_eq_lem_14, inf_assoc, inf_eq_right.2 (matrix_le_lem_8 t (bot_le : ⊥ ≤ Z))] at h₂
  linarith

theorem matrix_linear_le_of_matrix_det_lem_4 {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : CoreArithmeticNs112.complex_analytic_mem_lem g A e ≤ CoreArithmeticNs112.complex_analytic_mem_lem g' A e := by
  have hl : matrixMatrixDef_274 g 0 = C c * matrixMatrixDef_274 g' 0 := by simp [matrixMatrixDef_274, h, mul_add, mul_assoc]
  have := CoreArithmeticNs112.matrix_linear_le_of_matrix_det_lem_34 g hg' LinearMap.id (e := e) (e' := e) id (fun _ _ hr => hA hr) fun i hi =>
    ⟨C c ^ i * matrixMatrixDef_274 g 1 ^ (e - 1 - i), CoreArithmeticNs112.deg_lt_of_nat_deg_lem (m := 0) (by rw [← C_pow, natDegree_C]) (CoreArithmeticNs112.deg_lt_of_matrix_lem_2 g hi) le_rfl, by
      simp only [CoreArithmeticNs112.matrix_linear_eq_of_mvpoly_poly_lem, hl, mul_pow, LinearMap.id_apply, id]; ring⟩
  rwa [CoreArithmeticNs112.matrix_coeff_sum_mem_lem, CoreArithmeticNs170.Sub.matrix_eq_lem] at this

theorem sum_le_lem_676 {a : ConvexMeasureNs1988 M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    matrixLinearDef_900 (a e) ≤ ∑ r ∈ Finset.range e, matrixLinearDef_900 (M := M) ((a (r + 1)).map (matrixDef_770 p (r + 1))) := by
  induction e with
  | zero => rw [matrix_linear_eq_lem_11300 (a 0) ⊥, convex_measure_eq_zero_lem_754, Finset.sum_range_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, convex_measure_eq_of_matrix_lem_64 (matrixDef_770 p (e + 1)), matrix_linear_prop_lem_1500 hp, inf_comm, ← matrix_linear_eq_lem_28]
    linarith [matrix_le_lem_96 (matrixDef_328 p.2 (-p.1) e) ((a (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e)), core_arithmetic_le_lem_1328 (h e)]

theorem matrix_linear_eq_of_nat_deg_lem_24 (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    matrixDef_770 (s, 1) e' * matrixCoeffDef_6 q e e' = q.eval s • matrixDef_770 (s, 1) e := by
  ext _ i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (add_le_add le_rfl (natDegree_X_pow_le i))).trans_lt (by omega)
  have := eval_eq_sum_range' hd s
  rw [eval_mul, eval_pow, eval_X, Finset.sum_range] at this
  simp [Matrix.mul_apply, matrixDef_770, matrixCoeffDef_6, this, mul_comm]

variable {k : ℕ} (D : Data2 M k)

def IsCardNatDegProdLePred (i : ℕ) : K[X] := ∏ v, matrixMatrixDef_274 (D.g v) 0 ^ i

theorem poly_card_nat_deg_le_lem (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, matrixMatrixDef_274 (D.g v) 0 ^ i).natDegree ≤ s.card * i :=
  (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ i fun _ _ => CoreArithmeticNs112.matrix_nat_deg_le_lem_4 _ 0 i).trans_eq (smul_eq_mul ..))

theorem nat_deg_le_lem_200 (i : ℕ) : (IsCardNatDegProdLePred D i).natDegree ≤ k * i := by
  simpa [IsCardNatDegProdLePred] using poly_card_nat_deg_le_lem D Finset.univ i

def absDef_436 (S : M.Sub Unit) (i : ℕ) : ConvexMeasureNs1988 M := fun e =>
  (D.polynomialRingsDef_1168 (k * i + e) ⊓ sum_eq_of_has_deriv_lem fun _ => S).tensorLiouvilleDef_10 (matrixCoeffDef_6 (IsCardNatDegProdLePred D i) e (k * i + e))

theorem matrix_linear_mem_lem_1722 {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (sum_eq_of_has_deriv_lem fun _ => S).1)
    (hx : ∀ v, x ∈ (CoreArithmeticNs112.complex_analytic_mem_lem (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (absDef_436 D S i e).1 := by
  refine matrix_linear_iff_of_matrix_lem.2 ⟨MatrixLinearNs254.matrix_linear_iff_lem_2.2 fun v => ?_, matrix_linear_mem_of_matrix_lem_44 _ hS⟩
  refine CoreArithmeticNs112.matrix_linear_le_of_matrix_det_lem_34 (D.g v) (D.det v) (A' := fun r => (D.z v).step (D.R v - r))
    (LinearMap.mulLeft K (IsCardNatDegProdLePred D i)) (fun r => i + r) (fun r r' hr => (D.z v).anti ?_) (fun r hr => ?_)
    ⟨x, hx v, rfl⟩
  · exact sub_le_sub_left (by exact_mod_cast hr) _
  · have hd := poly_card_nat_deg_le_lem D (Finset.univ.erase v) i
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.2; omega⟩
    refine ⟨_, CoreArithmeticNs112.deg_lt_of_nat_deg_lem hd (CoreArithmeticNs112.deg_lt_of_matrix_lem_2 (D.g v) hr) (by simp only [add_mul, add_tsub_cancel_right]; omega), ?_⟩
    rw [LinearMap.mulLeft_apply, IsCardNatDegProdLePred, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), CoreArithmeticNs112.matrix_linear_eq_of_mvpoly_poly_lem]
    ring

variable [Infinite K]

theorem prod_ne_zero_lem_50 : ∃ s : K, ∀ v, (matrixMatrixDef_274 (D.g v) 0).eval s ≠ 0 := by
  have h : ∏ v, matrixMatrixDef_274 (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h => D.det v (by
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    simp only [matrixMatrixDef_274, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_zero, coeff_C_succ,
      mul_zero, zero_add, mul_one, add_zero] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs⟩ := (finite_setOfPred_isRoot h).exists_notMem
  rw [Set.mem_ofPred_eq, IsRoot, eval_prod] at hs
  exact ⟨s, fun v => Finset.prod_ne_zero_iff.1 hs v (Finset.mem_univ v)⟩

theorem sum_le_lem_960 (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    matrixLinearDef_900 (absDef_436 D S i e) ≤ ∑ r ∈ Finset.range e, matrixLinearDef_900 (M := M) (S ⊓ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := prod_ne_zero_lem_50 D
  have hs₀ : ((s, 1) : K × K) ≠ 0 := by simp
  have hoff : D.MatrixLinearNs2764 (-s, -1) := ⟨by simp, fun v h => hs v (by
    simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] at h
    simp only [matrixMatrixDef_274, eval_add, eval_mul, eval_C, eval_X]
    linear_combination -h)⟩
  have hd := nat_deg_le_lem_200 D i
  refine (sum_le_lem_676 hs₀ (fun e => ?_) e).trans (Finset.sum_le_sum fun r _ => ?_)
  · have comm : matrixCoeffDef_6 (IsCardNatDegProdLePred D i) (e + 1) (k * i + e + 1) * matrixDef_328 1 (-s) e =
        matrixDef_328 1 (-s) (k * i + e) * matrixCoeffDef_6 (IsCardNatDegProdLePred D i) e (k * i + e) := by
      have h₁ : (C (1 : K) * X + C (-s)).natDegree ≤ 1 := natDegree_linear_le
      simp only [matrix_coeff_eq_lem_4, CoreArithmeticNs112.coeff_deg_sum_lt_lem_2]
      rw [CoreArithmeticNs112.matrix_linear_eq_of_deg_lem _ _ _ fun j hj => CoreArithmeticNs112.deg_lt_of_nat_deg_lem h₁ (CoreArithmeticNs112.matrix_deg_nat_deg_le_lem hj) le_rfl,
        CoreArithmeticNs112.matrix_linear_eq_of_deg_lem _ _ _ fun j hj => CoreArithmeticNs112.deg_lt_of_nat_deg_lem hd (CoreArithmeticNs112.matrix_deg_nat_deg_le_lem hj) (by omega),
        ← LinearMap.mulLeft_mul, ← LinearMap.mulLeft_mul, mul_comm (IsCardNatDegProdLePred D i)]
    intro x hx
    have hx' : arithmeticAction M.W (matrixDef_328 1 (-s) (k * i + e)) (arithmeticAction M.W (matrixCoeffDef_6 (IsCardNatDegProdLePred D i) e (k * i + e)) x) ∈
        (D.polynomialRingsDef_1168 (k * i + e + 1) ⊓ sum_eq_of_has_deriv_lem fun _ => S).1 := by
      rw [core_arithmetic_eq_lem_6568, ← comm, ← core_arithmetic_eq_lem_6568]
      exact hx
    exact ⟨(D.det_eq_lem_368 (α := 1) (β := -s) hoff _).le hx'.1, (ConvexMeasureNs1988.core_arithmetic_eq_lem_22792 S 1 (-s) _ (by simp)).le hx'.2⟩
  · let 𝔟 := (D.matrixLinearDef_1052 (k * i + r + 1)).convex_measure_prop_lem_8 (MatrixLinearNs1896.const S)
    have h₁ : (absDef_436 D S i (r + 1)).map (matrixDef_770 (s, 1) (r + 1)) ≤ 𝔟.convex_measure_eq_lem_120 (s, 1) := by
      have hc : (IsCardNatDegProdLePred D i).eval s ≠ 0 := by
        rw [IsCardNatDegProdLePred, eval_prod]
        exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [eval_pow]; exact pow_ne_zero _ (hs v)
      rw [← matrix_linear_eq_of_matrix_lem_842 hc.isUnit, ← matrix_linear_eq_of_nat_deg_lem_24 s (e' := k * i + (r + 1)) (by omega), ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
      refine le_iSup_of_le (k * i + r + 1) (matrix_le_lem_6 _ ((matrix_le_lem_4 _ _).trans ?_))
      exact inf_le_inf_right _ (D.matrix_linear_ne_zero_lem_210 le_rfl)
    have h₂ : 𝔟.convex_measure_eq_lem_120 p ≤ S ⊓ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - (k * i + r : ℕ)) := by
      refine le_inf ((MatrixLinearNs1896.mono_le_lem_2 (fun _ => inf_le_right) p).trans_eq (MatrixLinearNs1896.convex_measure_eq_lem_1444 S p)) ?_
      have : D.IsArtinGaloisLtPred2 (D.PolynomialRingsNs1248 - (k * i + r : ℕ)) = k * i + r + 1 := by
        rw [Data2.IsArtinGaloisLtPred2, Int.ceil_sub_natCast, Int.ceil_natCast]
        omega
      rw [Data2.convex_measure_eq_lem_4358, this]
      exact MatrixLinearNs1896.mono_le_lem_2 (fun _ => inf_le_left) p
    exact (core_arithmetic_le_lem_1328 h₁).trans (((𝔟.convex_measure_ne_zero_lem_90 hs₀).trans (𝔟.convex_measure_ne_zero_lem_90 hp).symm).trans_le (core_arithmetic_le_lem_1328 h₂))

end MatrixLinearNs2276
end PlacedTensorLiouville.ConvexMeasureNs2026
