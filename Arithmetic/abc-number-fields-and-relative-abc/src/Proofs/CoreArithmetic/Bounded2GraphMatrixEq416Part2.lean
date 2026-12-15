import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs56CoreArithmeticEqPart7
import Proofs.WittSubspace.WittSubspaceNs334MatrixEq1346Part2
import Proofs.WittSubspace.WittSubspaceNs334WittSubspaceEqPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs134 CoreArithmeticNs170.Sub

namespace CoreArithmeticGraphNs

section Graph
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem matrix_eq_lem_416 (t : Matrix κ ι K) (Λ : M.Sub κ) :
    CoreArithmeticFieldNs48.matrix_linear_prop_lem_2 t Λ = (Λ.tensorLiouvilleDef_10 t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine submodule_iff_lem_212 fun x => ?_
  rw [CoreArithmeticFieldNs48.matrix_linear_iff_lem_18]
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_of_matrix_lem, matrix_eq_lem_2080, core_arithmetic_eq_lem_248]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩

end Graph

variable (A : ConvexMeasureReductionNs) (q : Nat.Primes) {n : A.X q}

theorem prime_eq_zero_lem_42 {ι : Type} [Fintype ι] (n : A.X q) : A.B.primePrimeDef_26 q (⊥ : A.M.Sub ι) n = 0 := by
  rw [CoreArithmeticNs2482.primePrimeDef_26, CoreArithmeticNs2226.CoreArithmeticNs56.CoreArithmeticNs3466.matrix_eq_lem_1346, Closed2.card_abs_eq_zero_lem_12 n.pt.2]

theorem witt_subspace_eq_zero_of_prime_lem {ι : Type} [Fintype ι] (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0) : A.B.primePrimeDef_26 q (⊤ : A.M.Sub ι) n = 0 := by
  have convex_measure_eq_lem_7024 : (A.mvpoly_poly_coeff_ne_zero_lem q).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0 := hn
  rw [CoreArithmeticNs2482.primePrimeDef_26, CoreArithmeticNs2226.CoreArithmeticNs56.CoreArithmeticNs3466.core_arithmetic_eq_lem_14748, Closed2.card_mem_lem_6 n.pt.2, convex_measure_eq_lem_7024, mul_zero]

theorem core_arithmetic_eq_lem_22868 {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.primePrimeDef_26 q (S.convex_measure_eq_lem_4092 S' : A.M.Sub (ι ⊕ κ)) n = A.B.primePrimeDef_26 q S n + A.B.primePrimeDef_26 q S' n := by
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_1888, Closed2.convex_measure_eq_lem_2962 (A.B.prop_fld_224 q S).1 (A.B.prop_fld_224 q S').1 n.pt.2]
  rfl

theorem core_arithmetic_eq_of_matrix_lem_806 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) :
    A.B.primePrimeDef_26 q (S.map (matrixMatrixDef_262 A.F t)) n = A.B.primePrimeDef_26 q S n := by
  rw [CoreArithmeticNs2482.primePrimeDef_26, WittSubspaceNs334.WittSubspaceNs240.witt_subspace_eq_of_matrix_lem_24 A q h S, Closed2.convex_measure_eq_of_matrix_lem_16 h (A.B.prop_fld_224 q S).1 n.pt.2]
  rfl

theorem core_arithmetic_eq_lem_11194 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.primePrimeDef_26 q T n = A.B.primePrimeDef_26 q S n := by
  classical
  have act : ∀ x : ι → A.M.W, arithmeticAction A.M.W (matrixDef_274 A.F e) x = fun k => x (e.symm k) :=
    matrix_linear_eq_of_matrix_lem_370 e.symm _ (fun k => by simp [matrixDef_274]) fun k i hi => by
      simp only [matrixDef_274, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (matrixMatrixDef_262 A.F (matrixDef_274 ℤ e)) := by
    rw [matrix_linear_eq_lem_12564]
    refine submodule_iff_lem_212 fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, core_arithmetic_eq_of_matrix_lem_806 A q (matrix_eq_lem_1680 e)]

theorem core_arithmetic_eq_zero_lem_758 {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.primePrimeDef_26 q S n = 0 := by
  have eq : S = ⊥ := submodule_iff_lem_212 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, prime_eq_zero_lem_42]

theorem sum_eq_lem_1940 {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.primePrimeDef_26 q (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) n = ∑ j, A.B.primePrimeDef_26 q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.primePrimeDef_26 q (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) n = ∑ j, A.B.primePrimeDef_26 q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine core_arithmetic_eq_lem_11194 A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [matrix_linear_iff_lem_6, matrix_linear_iff_lem_6]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (core_arithmetic_eq_zero_lem_758 A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← core_arithmetic_eq_lem_22868]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine core_arithmetic_eq_lem_11194 A q e _ (fun x => ?_) n
    rw [matrix_linear_iff_lem_6, matrix_linear_iff_lem_678, matrix_linear_iff_lem_6, Option.forall]
    rfl

theorem sum_eq_lem_1120 {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.primePrimeDef_26 q (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) n = ∑ j, A.B.primePrimeDef_26 q (U j) n := by
  rw [← sum_eq_lem_1940 A q n ι U]
  refine core_arithmetic_eq_lem_11194 A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [matrix_linear_iff_lem_6, ConvexMeasureNs2026.matrix_linear_iff_lem_502]
  rfl

variable {A q} {k : ℕ} (E : A.B.WittSubspaceNs624 k)

theorem sum_eq_lem_266 (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0) :
    A.B.primePrimeDef_26 q (CoreArithmeticFieldNs48.lam E.z E.R) n = ∑ v, (A.mvpoly_poly_coeff_ne_zero_lem q).b (E.z v) n := by
  rw [CoreArithmeticFieldNs48.lam, sum_eq_lem_1120 A q (fun i : CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [WittSubspaceNs334.WittSubspaceNs560.sum_mem_of_prime_lem_12 q (E.int v) hn,
    WittSubspaceNs334.WittSubspaceNs560.sum_mem_lem_2088 (E.R v) fun a => A.B.primePrimeDef_26 q ((E.z v).step a) n, Finset.sum_range]

theorem prime_eq_lem_166 : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (CoreArithmeticFieldNs48.lam E.z E.R) := by
  rw [CoreArithmeticFieldNs48.lam, ConvexMeasureNs2026.sum_eq_of_has_deriv_lem, ← Finset.inf_univ_eq_iInf]
  exact CoreArithmeticNs170.ConvexMeasureNs104.witt_subspace_eq_of_ideal_lem _ fun i _ => ((E.fin i.1).2 _).comap _

theorem sum_le_lem_1016 (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0) {e : ℕ} (he : 2 * E.PolynomialRingsNs1248 ≤ e) :
    ∑ v, (A.mvpoly_poly_coeff_ne_zero_lem q).b (E.z v) n - (A.B.matrixMatrixPrimeDef q (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e))
      ((⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R))).toReal ≤ A.B.primePrimeDef_26 q (E.polynomialRingsDef_1168 e) n := by
  classical
  set co := CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e
  set Λ := CoreArithmeticFieldNs48.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R) := (⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 Λ
  set t := CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem co
  have word : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S :=
    CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 (CoreArithmeticNs170.ConvexMeasureNs104.top _) (prime_eq_lem_166 E)
  have fin : A.B.matrixMatrixPrimeDef q t S ≠ ∞ := WittSubspaceNs334.WittSubspaceNs1064.log_ne_zero_of_matrix_lem A q (A.dg.summable t S word)
  have hK : (A.mvpoly_poly_coeff_ne_zero_lem q).T.ConvexMeasureNs26 ((A.B.IsPolynomialRingsExistsPred102 q S) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) := by
    rw [← CoreArithmeticNs2226.CoreArithmeticNs56.CoreArithmeticNs3466.core_arithmetic_eq_of_matrix_lem_190]
    exact (A.B.prop_fld_224 q _).1
  have law := Closed2.convex_measure_le_of_matrix_lem_28 t (A.B.prop_fld_224 q S).1 hK (A.B.prop_fld_224 q (S.map (matrixMatrixDef_262 A.F t))).1
    (CoreArithmeticNs2226.CoreArithmeticNs56.CoreArithmeticNs3466.core_arithmetic_le_of_matrix_lem_40 A q t S) fin n.pt.2
  rw [← CoreArithmeticNs2226.CoreArithmeticNs56.CoreArithmeticNs3466.core_arithmetic_eq_of_matrix_lem_190] at law
  change A.B.primePrimeDef_26 q S n ≤ A.B.primePrimeDef_26 q _ n + A.B.primePrimeDef_26 q (S.map (matrixMatrixDef_262 A.F t)) n + (A.B.matrixMatrixPrimeDef q t S).toReal at law
  have IsAbsExistsPred156 : S.map (matrixMatrixDef_262 A.F t) = ⊤ := by
    rw [CoreArithmeticFieldNs48.matrix_abs_lt_lem_44]
    exact CoreArithmeticFieldNs48.matrix_eq_lem_176 _ _ (CoreArithmeticFieldNs48.core_arithmetic_eq_of_det_lem E.toData2 E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : matrixMatrixDef_262 A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) =
      Matrix.fromRows 1 (matrixMatrixDef_262 A.F co) := by
    ext (i | i) j <;> simp [matrixMatrixDef_262, Matrix.one_apply]
  have ker : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) ⊥ = (E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [CoreArithmeticFieldNs48.matrix_abs_lt_lem_44, cast, CoreArithmeticFieldNs48.core_arithmetic_eq_of_det_lem_14 E.toData2 E.cast E.one e]
    exact matrix_eq_lem_416 _ _
  rw [ker, core_arithmetic_eq_of_matrix_lem_806 A q split, IsAbsExistsPred156, witt_subspace_eq_zero_of_prime_lem A q hn, add_zero] at law
  rw [core_arithmetic_eq_lem_22868, witt_subspace_eq_zero_of_prime_lem A q hn, zero_add, sum_eq_lem_266 E hn] at law
  linarith

end CoreArithmeticGraphNs

open CoreArithmeticGraphNs in
theorem log_le_lem_486 : CoreArithmeticGraphNs := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.logPrimeDef_12 q n (E.z v) = -A.D (E.z v) + Real.log q * (A.mvpoly_poly_coeff_ne_zero_lem q).b (E.z v) n := fun v => by
    rw [ConvexMeasureReductionNs.logPrimeDef_12]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with hR | hR
  · have h_supp_mem_hyp_58 : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := CoreArithmeticNs2226.ConvexMeasureNs132.sum_mem_lem_338 A (E.z v) (E.int v)
      rw [h_supp_mem_hyp_58 v] at this
      simpa using this
    have hb : ∀ v, (A.mvpoly_poly_coeff_ne_zero_lem q).b (E.z v) n = 0 := fun v => by
      have := WittSubspaceNs334.WittSubspaceNs560.sum_mem_of_prime_lem_12 q (E.int v) hn
      rw [h_supp_mem_hyp_58 v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [logPrimeDef_4, hR, mul_zero, CoreArithmeticNs2226.ConvexMeasureNs132.convex_measure_eq_zero_lem_890, core_arithmetic_eq_zero_lem_758 A q]
    simp
  · have artinGaloisDef_1432 := CoreArithmeticNs2226.core_arithmetic_eq_lem_20040 A E (2 * E.PolynomialRingsNs1248) {q} hR (by omega)
    rw [Finset.sum_singleton] at artinGaloisDef_1432
    have twist := sum_le_lem_1016 E hn (le_refl (2 * E.PolynomialRingsNs1248))
    have diff_on_diff_exists_lem_8 := WittSubspaceNs334.CoreArithmeticNs3648.log_abs_le_lem_138 E.H E.PolynomialRingsNs1248 hR
    have hsq : 0 ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 := sq_nonneg _
    have matrix_linear_mem_of_mvpoly_poly_lem_134 := mul_nonneg hsq diff_on_diff_exists_lem_8
    have absDef_436 := mul_le_mul_of_nonneg_left twist hL
    rw [logPrimeDef_4]
    nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
