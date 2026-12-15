module
public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDegNatDeg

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
  refine (matrix_linear_iff_lem_502 _ _).2 fun j => ?_
  rw [show (fun _ : Unit => arithmeticAction M.W t x j) = ∑ i, t j i • fun _ : Unit => x i by
    funext; simp [matrix_sum_iff_lem_12, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((matrix_linear_iff_lem_502 _ _).1 hx i)

theorem matrix_linear_mem_of_matrix_det_lem [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : arithmeticAction M.W t x ∈ (sum_eq_of_has_deriv_lem fun _ : ι => S).1) : x ∈ (sum_eq_of_has_deriv_lem fun _ : ι => S).1 := by
  have h := matrix_linear_mem_of_matrix_lem_44 t⁻¹ hx
  rwa [core_arithmetic_eq_lem_6568, Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht), core_arithmetic_eq_lem_248] at h

theorem matrix_le_lem_96 (t : Matrix κ ι K) (A : M.Sub ι) : matrixLinearDef_900 (M := M) (A.map t) ≤ matrixLinearDef_900 A := by
  linarith [convex_measure_eq_of_matrix_lem_64 t A, matrix_le_lem_220 (A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥)]

theorem matrix_linear_le_of_matrix_lem_32 (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    matrixLinearDef_900 A ≤ matrixLinearDef_900 (M := M) (A ⊓ Z.tensorLiouvilleDef_10 t) + matrixLinearDef_900 B := by
  have h₂ := convex_measure_eq_of_matrix_lem_64 t (A ⊓ Z.tensorLiouvilleDef_10 t)
  rw [CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, inf_assoc, inf_eq_right.2 (CoreArithmeticNs170.Sub.matrix_le_lem_8 t bot_le)] at h₂
  linarith [convex_measure_eq_of_matrix_lem_64 t A, convex_measure_eq_lem_6674 (A.map t) Z, convex_measure_eq_lem_6674 B Z, matrix_le_lem_220 (B ⊓ Z),
    core_arithmetic_le_lem_1328 (sup_le h le_sup_right : A.map t ⊔ Z ≤ B ⊔ Z)]

theorem matrix_linear_le_of_matrix_det_lem_4 {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : CoreArithmeticNs112.complex_analytic_mem_lem g A e ≤ CoreArithmeticNs112.complex_analytic_mem_lem g' A e := by
  have hl : matrixMatrixDef_274 g 0 = C c * matrixMatrixDef_274 g' 0 := by
    simp only [matrixMatrixDef_274, congrFun h 0, congrFun h 1, Pi.smul_apply, smul_eq_mul, C_mul]; ring
  have hm := CoreArithmeticNs112.matrix_linear_le_of_matrix_det_lem_34 g hg' (A := A) (A' := A) LinearMap.id (e := e) (e' := e) id
    (fun i r hir => hA hir) fun i hi => ⟨C c ^ i * matrixMatrixDef_274 g 1 ^ (e - 1 - i), CoreArithmeticNs112.deg_nat_deg_ne_zero_lem ?_, ?_⟩
  · rwa [CoreArithmeticNs112.matrix_coeff_sum_mem_lem, CoreArithmeticNs170.Sub.matrix_eq_lem] at hm
  · refine (natDegree_mul_le.trans ?_).trans_lt (show e - 1 - i < e - id i by simp; omega)
    rw [← C_pow, natDegree_C, zero_add]
    exact CoreArithmeticNs112.matrix_nat_deg_le_lem_4 g 1 _
  · rw [LinearMap.id_apply, CoreArithmeticNs112.matrix_linear_eq_of_mvpoly_poly_lem, hl, mul_pow, id]; ring

theorem sum_le_lem_676 {a : ConvexMeasureNs1988 M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    matrixLinearDef_900 (a e) ≤ ∑ r ∈ Finset.range e, matrixLinearDef_900 (M := M) ((a (r + 1)).map (matrixDef_770 p (r + 1))) := by
  induction e with
  | zero => simp [show a 0 = ⊥ from Subtype.ext Submodule.eq_bot_of_subsingleton, convex_measure_eq_zero_lem_754]
  | succ e ih =>
    have hk : a (e + 1) ⊓ tensorLiouvilleDef_10 (matrixDef_770 p (e + 1)) ⊥ =
        (tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e) (a (e + 1))).map (matrixDef_328 p.2 (-p.1) e) := by
      rw [matrix_linear_prop_lem_1500 hp, inf_comm, ← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, top_inf_eq]
    have h₁ := convex_measure_eq_of_matrix_lem_64 (matrixDef_770 p (e + 1)) (a (e + 1))
    rw [hk] at h₁
    rw [Finset.sum_range_succ]
    linarith [matrix_le_lem_96 (matrixDef_328 p.2 (-p.1) e) (tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e) (a (e + 1))),
      core_arithmetic_le_lem_1328 (h e)]

theorem matrix_linear_eq_of_nat_deg_lem_24 (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    matrixDef_770 (s, 1) e' * matrixCoeffDef_6 q e e' = q.eval s • matrixDef_770 (s, 1) e := by
  ext u i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (by rw [natDegree_X_pow])).trans_lt (by omega)
  have hs : ∑ r : Fin e', s ^ (r : ℕ) * (q * X ^ (i : ℕ)).coeff r = (q * X ^ (i : ℕ)).eval s := by
    simp [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range, mul_comm]
  simp only [Matrix.mul_apply, matrixDef_770, matrixCoeffDef_6, one_pow, mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [hs, eval_mul, eval_pow, eval_X]

variable {k : ℕ} (D : Data2 M k)

def IsCardNatDegProdLePred (i : ℕ) : K[X] := ∏ v, matrixMatrixDef_274 (D.g v) 0 ^ i

theorem poly_card_nat_deg_le_lem (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, matrixMatrixDef_274 (D.g v) 0 ^ i).natDegree ≤ s.card * i := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul _ _ _ fun v _ => CoreArithmeticNs112.matrix_nat_deg_le_lem_4 (D.g v) 0 i

theorem nat_deg_le_lem_200 (i : ℕ) : (IsCardNatDegProdLePred D i).natDegree ≤ k * i := by
  simpa [IsCardNatDegProdLePred] using poly_card_nat_deg_le_lem D Finset.univ i

def absDef_436 (S : M.Sub Unit) (i : ℕ) : ConvexMeasureNs1988 M := fun e =>
  (D.polynomialRingsDef_1168 (k * i + e) ⊓ sum_eq_of_has_deriv_lem fun _ => S).tensorLiouvilleDef_10 (matrixCoeffDef_6 (IsCardNatDegProdLePred D i) e (k * i + e))

theorem matrix_linear_mem_lem_1722 {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (sum_eq_of_has_deriv_lem fun _ => S).1)
    (hx : ∀ v, x ∈ (CoreArithmeticNs112.complex_analytic_mem_lem (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (absDef_436 D S i e).1 := by
  refine Submodule.mem_inf.2 ⟨?_, matrix_linear_mem_of_matrix_lem_44 _ hS⟩
  rw [Data2.polynomialRingsDef_1168, ← Finset.inf_univ_eq_iInf, CoreArithmeticNs170.Sub.matrix_eq_lem_854, Finset.inf_univ_eq_iInf,
    Submodule.mem_iInf]
  intro v
  have hle := CoreArithmeticNs112.matrix_linear_le_of_matrix_det_lem_34 (D.g v) (D.det v)
    (A := fun r => (D.z v).step (D.R v - (i + r : ℕ)))
    (A' := fun j : ℕ => (D.z v).step (D.R v - j))
    (LinearMap.mulLeft K (IsCardNatDegProdLePred D i)) (e := e) (e' := k * i + e) (fun r => i + r)
    (fun r j hj => (D.z v).anti (by gcongr))
    fun r hr => ⟨(∏ w ∈ Finset.univ.erase v, matrixMatrixDef_274 (D.g w) 0 ^ i) * matrixMatrixDef_274 (D.g v) 1 ^ (e - 1 - r),
      CoreArithmeticNs112.deg_nat_deg_ne_zero_lem ?_, ?_⟩
  · exact hle ⟨x, hx v, rfl⟩
  · refine (natDegree_mul_le.trans (add_le_add (poly_card_nat_deg_le_lem D _ i)
      (CoreArithmeticNs112.matrix_nat_deg_le_lem_4 (D.g v) 1 _))).trans_lt ?_
    have := Nat.le_mul_of_pos_left i v.pos
    simp [Nat.sub_one_mul]
    omega
  · rw [LinearMap.mulLeft_apply, IsCardNatDegProdLePred, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), CoreArithmeticNs112.matrix_linear_eq_of_mvpoly_poly_lem,
      pow_add]; ring

private theorem matrix_linear_eq_of_nat_deg_lem_6 {u v : K[X]} {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') :
    matrixCoeffDef_6 v e' e'' * matrixCoeffDef_6 u e e' = matrixCoeffDef_6 (v * u) e e'' := by
  rw [CoreArithmeticNs112.coeff_deg_sum_lt_lem_2, CoreArithmeticNs112.coeff_deg_sum_lt_lem_2, CoreArithmeticNs112.coeff_deg_sum_lt_lem_2,
    CoreArithmeticNs112.matrix_linear_eq_of_deg_lem _ _ _ fun i hi => CoreArithmeticNs112.deg_lt_of_nat_deg_lem le_rfl (CoreArithmeticNs112.matrix_deg_nat_deg_le_lem hi) h, LinearMap.mulLeft_mul]

variable [Infinite K]

theorem prod_ne_zero_lem_50 : ∃ s : K, ∀ v, (matrixMatrixDef_274 (D.g v) 0).eval s ≠ 0 := by
  have coeff_ne_zero_of_val_lem : ∏ v, matrixMatrixDef_274 (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ core_arithmetic_eq_lem_15176 => D.det v (by
    have h₀ := congrArg (coeff · 0) core_arithmetic_eq_lem_15176
    have h₁ := congrArg (coeff · 1) core_arithmetic_eq_lem_15176
    simp [matrixMatrixDef_274] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  by_contra! h
  exact coeff_ne_zero_of_val_lem (Polynomial.funext fun s => by simpa [eval_prod, Finset.prod_eq_zero_iff] using h s)

theorem sum_le_lem_960 (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    matrixLinearDef_900 (absDef_436 D S i e) ≤ ∑ r ∈ Finset.range e, matrixLinearDef_900 (M := M) (S ⊓ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := prod_ne_zero_lem_50 D
  have hq : ((s, 1) : K × K) ≠ 0 := by simp
  have hP : (IsCardNatDegProdLePred D i).eval s ≠ 0 := by simp [IsCardNatDegProdLePred, eval_prod, Finset.prod_eq_zero_iff, pow_eq_zero_iff', hs]
  have hoff : D.MatrixLinearNs2764 (-s, -1) := ⟨by simp,
    fun v core_arithmetic_eq_lem_15176 => hs v (by
      simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] at core_arithmetic_eq_lem_15176
      simp [matrixMatrixDef_274]
      linear_combination -core_arithmetic_eq_lem_15176)⟩
  have h_exists_hyp_278 : ∀ e, (absDef_436 D S i (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 1 (-s) e) ≤ absDef_436 D S i e := fun e => by
    have hc : matrixCoeffDef_6 (IsCardNatDegProdLePred D i) (e + 1) (k * i + e + 1) * matrixDef_328 1 (-s) e =
        matrixDef_328 1 (-s) (k * i + e) * matrixCoeffDef_6 (IsCardNatDegProdLePred D i) e (k * i + e) := by
      rw [matrix_coeff_eq_lem_4, matrix_coeff_eq_lem_4,
        matrix_linear_eq_of_nat_deg_lem_6 _ (by linarith [natDegree_linear_le (a := (1 : K)) (b := -s)]),
        matrix_linear_eq_of_nat_deg_lem_6 _ (by linarith [nat_deg_le_lem_200 D i]), mul_comm (IsCardNatDegProdLePred D i)]
    rw [absDef_436, absDef_436, ← add_assoc, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, hc, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_32,
      D.det_eq_lem_368 hoff,
      ConvexMeasureNs1988.core_arithmetic_eq_lem_22792 S 1 (-s) (k * i + e) fun h => one_ne_zero (congrArg Prod.fst h)]
  refine (sum_le_lem_676 hq h_exists_hyp_278 e).trans (Finset.sum_le_sum fun r _ => ?_)
  set n := k * i + (r + 1) with hn
  set b : MatrixLinearNs1896 M := (D.matrixLinearDef_1052 n).convex_measure_prop_lem_8 (MatrixLinearNs1896.const S)
  have zmodDef_48 : (absDef_436 D S i (r + 1)).map (matrixDef_770 (s, 1) (r + 1)) ≤ b.convex_measure_eq_lem_120 (s, 1) := by
    refine le_trans ?_ (le_iSup (fun e => (b.b e).map (matrixDef_770 (s, 1) e)) n)
    rintro _ ⟨f, hf, rfl⟩
    rw [← inv_smul_smul₀ hP (arithmeticAction M.W (matrixDef_770 (s, 1) (r + 1)) f), ← convex_measure_eq_lem_5700,
      ← matrix_linear_eq_of_nat_deg_lem_24 s (by linarith [nat_deg_le_lem_200 D i] : r + 1 + _ ≤ n), ← core_arithmetic_eq_lem_6568]
    exact Submodule.smul_mem _ _ ⟨_, (inf_le_inf_right _ (D.matrix_linear_ne_zero_lem_210 le_rfl) : D.polynomialRingsDef_1168 n ⊓ _ ≤ _) hf, rfl⟩
  have h_step_hyp_26934 : b.convex_measure_eq_lem_120 p ≤ S ⊓ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - (k * i + r : ℕ)) := by
    have hidx : D.IsArtinGaloisLtPred2 ((D.PolynomialRingsNs1248 : ℝ) - ((k * i + r : ℕ) : ℝ)) = n := by
      rw [Data2.IsArtinGaloisLtPred2, Int.ceil_sub_natCast, Int.ceil_natCast]
      omega
    rw [D.convex_measure_eq_lem_4358, hidx, inf_comm]
    exact le_inf (MatrixLinearNs1896.mono_le_lem_2 (MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => inf_le_left) p)
      ((MatrixLinearNs1896.mono_le_lem_2 (MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => inf_le_right) p).trans (MatrixLinearNs1896.convex_measure_eq_lem_1444 S p).le)
  calc _ ≤ matrixLinearDef_900 (b.convex_measure_eq_lem_120 (s, 1)) := core_arithmetic_le_lem_1328 zmodDef_48
    _ = matrixLinearDef_900 (b.convex_measure_eq_lem_120 p) := by rw [MatrixLinearNs1896.convex_measure_ne_zero_lem_90 b hq, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 b hp]
    _ ≤ _ := core_arithmetic_le_lem_1328 h_step_hyp_26934

end MatrixLinearNs2276
end PlacedTensorLiouville.ConvexMeasureNs2026
