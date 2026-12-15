import Proofs.MatrixLinear.TensorLiouvilleNs134MatrixLinearEq
import Proofs.MatrixLinear.ArtinGaloisNs2926MatrixLinear284

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.MatrixLinearNs832 PureShimura.L PureShimuraBounds.M.TensorLiouvilleNs134
open PureShimuraBounds (PolynomialRingsNs410 PolynomialRingsNs712 IsCombinatoricsGraphLePred60)
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 WittSubspaceNs24)
variable {D : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} {p d d' R j : ℕ} {v : CoreArithmeticNs226 p} {g a : CoreArithmeticNs1920 D.n ℚ} {F : ℕ → ℕ}

theorem matrix_linear_prop_lem_724 (matrix_linear_iff_lem_120 : PureShimuraBounds.M.matrixMatrixDef_282 F) (h : PureShimuraBounds.M.CoreArithmeticNs1276 D c 𝔱 R) : ∃ (E E' : CoreArithmeticNs1920 D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ (∀ i j, PolynomialRingsNs410 (F R) (E i j)) ∧
    (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : CoreArithmeticNs226 p) δ, SchemesCurvesNs588 v c 𝔱 δ → ∃ l : _ → ℂ, coeff_deg_sum_mem_lem δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨e, al, k⟩ := matrix_linear_iff_lem_120 D c 𝔱 R h
  have b := h.2.1
  clear h
  let E : CoreArithmeticNs1920 D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : CoreArithmeticNs1920 D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • mvpoly_poly_eq_lem_10 c) (Submodule.smul_mem _ _ (convex_measure_iff_lem_52.2 fun φ =>
      matrix_linear_iff_lem_1258.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [matrix_linear_eq_zero_lem_1314, ← IsPolyCoeffNatDegNeZeroPred] at h
    have u := congrArg (· *ᵥ e i) (IsCoreArithmeticLtPred24 b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w abelianHeightsDef_260 complexAnalyticDef_38 using wt
  refine ⟨E, _, w, i, fun i j => al j i, abelianHeightsDef_260, dg _ _ complexAnalyticDef_38, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  choose l h' using fun i => (k i).2 _ (combinatorics_graph_eq_lem_2026 h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (coeff_deg_sum_mem_lem δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (matrix_prime_coprime_eq_lem δ _).symm.trans (congrArg mvpoly_poly_eq_lem_10 ((matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [matrix_linear_eq_zero_lem_1314]; exact complexAnalyticDef_38 i) (h' i)⟩
theorem matrix_linear_prop_of_det_prime_lem (ch : N.PolynomialRingsMapsNs) (m : c ∈ D.X) (hp : p.Prime) (hj : ArtinGaloisNs3002 D D d' a) (h : ArtinGaloisNs3002 D D d g) (r : MatrixLinearNs36 (ArtinGaloisNs912 v) (D.pm c))
    (i : mvpolyPolyDef_780 (ArtinGaloisNs912 v) (Complex.I • mvpoly_poly_eq_lem_10 c)) (mvpoly_poly_tot_deg_exists_lem_18 : MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem a)) (polynomial_rings_eq_lem_3886 : MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem g⁻¹))
    (o : v.V.valuation (D.pm c * coeff_deg_sum_mem_lem g⁻¹ * coeff_deg_sum_mem_lem a * D.pm c + (1 - D.pm c) * coeff_deg_sum_mem_lem g⁻¹ * coeff_deg_sum_mem_lem a * (1 - D.pm c)).det = 1) :
    mvpolyPolyDef_780 (ArtinGaloisNs912 v) (IsMvpolyPolyMvpolyLePred2 c (a⁻¹ * g)) := by
  obtain ⟨b, -, e, -⟩ := polynomial_rings_eq_lem_2166 ch m (complex_analytic_prop_lem_10 (core_arithmetic_eq_lem_25606 hj) h)
  rw [Matrix.mul_inv_rev, combinatorics_graph_eq_lem_4208 hj, matrix_eq_lem_2252, ← mul_assoc] at e
  exact solve hp ((r.mul polynomial_rings_eq_lem_3886).mul mvpoly_poly_tot_deg_exists_lem_18) (((MatrixLinearNs36.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 r).mul polynomial_rings_eq_lem_3886).mul mvpoly_poly_tot_deg_exists_lem_18) r i b e o.not_lt
open MvPolynomial in
theorem mvpoly_poly_le_of_matrix_lem_4 {k : ℕ} (t : ℂ) (q a : CoreArithmeticNs1920 D.n ℂ) (Ξ : Matrix (Fin D.n) (Fin k) ℂ) :
    (ArtinGaloisJoinNs D.L (C t) (q.map C) (a.map C) (Ξ.map C *ᵥ X) : MvPolynomial (Fin k) ℂ).totalDegree ≤ 2 * D.n := by
  have u : MatrixLinearNs898 1 (ad D.L _ (-(Ξ.map C *ᵥ X : _ → MvPolynomial (Fin k) ℂ))) := mvpoly_poly_matrix_exists_lem_6 fun i => neg_mem
    (show ∑ l, C (Ξ i l) * X l ∈ _ from sum_mem fun l _ => by rw [C_mul']; exact Submodule.smul_mem _ _ (mvpoly_poly_mem_lem_184 l))
  have z := fun q : CoreArithmeticNs1920 D.n ℂ => MatrixLinearNs898.c (ι := Fin k) (k := 0) q
  have := ((((z q).mul ((MatrixLinearNs898.mvpoly_poly_eq_lem.add u.up).add ((u.mul u).matrix_linear_le_lem_2338 t))).mul (z a)).mul (z q)).add
    (((MatrixLinearNs898.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 (z q)).mul (z a)).mul (MatrixLinearNs898.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 (z q))).up
  rw [← pow_two] at this
  simpa only [ArtinGaloisJoinNs, zero_add, add_zero, Fintype.card_fin] using convex_measure_le_lem_1108 this.det
def MatrixLinearNs466 (F : ℕ → ℕ) (R j : ℕ) {l m : Type} (M : Matrix l m ℂ) : Prop := ∀ a b, PolynomialRingsNs410 (F^[j] R) (M a b)
section
variable (matrixLinearDef_1292 : PolynomialRingsNs712 F) (B : PureShimuraBounds.ContainsSpecialLinear R) {l m n : Type} {M M' : Matrix l m ℂ}
include matrixLinearDef_1292
theorem abs_le_of_mono_lem_12 {j' : ℕ} (h : j ≤ j' := by omega) : F^[j] R ≤ F^[j'] R := Function.monotone_iterate_of_id_le matrixLinearDef_1292.polynomial_rings_eq_lem h R
theorem MatrixLinearNs466.up (h : MatrixLinearNs466 F R j M) {j' : ℕ} (e : j ≤ j' := by omega) : MatrixLinearNs466 F R j' M := fun a b => (h a b).up (abs_le_of_mono_lem_12 matrixLinearDef_1292 e)
include B
theorem abs_lt_lem_418 (j : ℕ) : 65536 ≤ F^[j] R := le_trans B (abs_le_of_mono_lem_12 (j := 0) matrixLinearDef_1292)
theorem MatrixLinearNs466.add (h : MatrixLinearNs466 F R j M) (k : MatrixLinearNs466 F R j M') : MatrixLinearNs466 F R (j + 1) (M + M') := fun a b =>
  (PureShimuraBounds.M.card_abs_eq_zero_lem_10 (abs_lt_lem_418 matrixLinearDef_1292 B j) (h a b) (k a b)).up (matrixLinearDef_1292.polynomial_rings_le_lem_1280.trans_eq (Function.iterate_succ_apply' F j R).symm)
theorem MatrixLinearNs466.core_arithmetic_prop_lem_12 (h : MatrixLinearNs466 F R j M) (k : MatrixLinearNs466 F R j M') : MatrixLinearNs466 F R (j + 1) (M - M') := fun a b =>
  (matrixLinearDef_1292.matrix_linear_le_lem_990 (h a b) (k a b) (abs_lt_lem_418 matrixLinearDef_1292 B j)).up (Function.iterate_succ_apply' F j R).ge
variable [Fintype m] [DecidableEq m] (cd : Fintype.card m ≤ R)
omit [Fintype m] in
theorem MatrixLinearNs466.mvpoly_poly_eq_lem : MatrixLinearNs466 F R j (1 : Matrix m m ℂ) := fun a b => by
  rw [one_apply]; split_ifs
  exacts [by simpa using PureShimuraBounds.M.matrix_det_le_of_abs_lem (K := ℂ) (abs_lt_lem_418 matrixLinearDef_1292 B j) (c := 1) le_rfl, by simpa using PureShimuraBounds.M.matrix_det_le_of_abs_lem (K := ℂ) (abs_lt_lem_418 matrixLinearDef_1292 B j) (c := 0) zero_le_one]
include cd
theorem MatrixLinearNs466.mul {N : Matrix m n ℂ} (h : MatrixLinearNs466 F R j M) (k : MatrixLinearNs466 F R j N) : MatrixLinearNs466 F R (j + 1) (M * N) := fun a b =>
  (matrixLinearDef_1292.complex_analytic_eq_of_matrix_lem_20 h k (cd.trans (abs_le_of_mono_lem_12 (j := 0) matrixLinearDef_1292)) (abs_lt_lem_418 matrixLinearDef_1292 B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem MatrixLinearNs466.core_arithmetic_eq_lem_90 {E E' : Matrix m m ℂ} (h : MatrixLinearNs466 F R j E) (e : E' * E = 1) : MatrixLinearNs466 F R (j + 1) E' := fun a b =>
  (matrixLinearDef_1292.cont_measurable_matrix_eq_lem h e (cd.trans (abs_le_of_mono_lem_12 (j := 0) matrixLinearDef_1292)) (abs_lt_lem_418 matrixLinearDef_1292 B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem MatrixLinearNs466.det {E : Matrix m m ℂ} (h : MatrixLinearNs466 F R j E) : PolynomialRingsNs410 (F^[j + 1] R) E.det :=
  (matrixLinearDef_1292.det_eq_of_matrix_lem_126 h (cd.trans (abs_le_of_mono_lem_12 (j := 0) matrixLinearDef_1292)) (abs_lt_lem_418 matrixLinearDef_1292 B j)).up (Function.iterate_succ_apply' F j R).ge
end
theorem matrix_linear_prop_lem_1322 (matrixLinearDef_1292 : PolynomialRingsNs712 F) (B : PureShimuraBounds.ContainsSpecialLinear R) (n : D.n ≤ R) {q a : CoreArithmeticNs1920 D.n ℂ} (h : MatrixLinearNs466 F R 3 q) (k : MatrixLinearNs466 F R 2 a) (t : ℂ) :
    PolynomialRingsNs410 (F^[8] R) (ArtinGaloisJoinNs D.L t q a 0) := by
  have cd : Fintype.card (Fin D.n) ≤ R := by simpa using n
  have r := (MatrixLinearNs466.mvpoly_poly_eq_lem matrixLinearDef_1292 B).core_arithmetic_prop_lem_12 matrixLinearDef_1292 B h
  simpa [ArtinGaloisJoinNs, sum_eq_zero_lem_176] using (((((h.up matrixLinearDef_1292).mul matrixLinearDef_1292 B cd (k.up matrixLinearDef_1292)).mul matrixLinearDef_1292 B cd (h.up matrixLinearDef_1292)).add matrixLinearDef_1292 B
    ((r.mul matrixLinearDef_1292 B cd (k.up matrixLinearDef_1292)).mul matrixLinearDef_1292 B cd (r.up matrixLinearDef_1292))).det matrixLinearDef_1292 B cd :)
open MvPolynomial IsLocalRing in
theorem matrix_linear_prop_lem_316 (ch : N.PolynomialRingsMapsNs) (t1 : IsPrimeNePred12) (matrixLinearDef_1292 : PolynomialRingsNs712 F) (tor : PureShimuraBounds.M.IsFinrankNcardAbsLePred8 F) (matrix_linear_iff_lem_120 : PureShimuraBounds.M.matrixMatrixDef_282 F) (ce : PureShimuraBounds.M.IsComplexAnalyticLePred6 F) (matrix_linear_le_lem_842 : PureShimuraBounds.M.CombinatoricsGraphNs520 F) :
    PureShimuraBounds.M.IsCardExistsPred16 (IsCombinatoricsGraphLePred60 F) := fun D c 𝔱 M R z ⟨M0, LinearRecurrenceNs110, IsMatrixLinearExistsPred124⟩ => by
  classical
  have b := z.2.1
  have m : c ∈ D.X := b.1.1
  have constantZero := z.1.1
  have nR : D.n ≤ R := z.1.2.1.1
  have cn : Fintype.card (Fin D.n) ≤ R := by simpa using nR
  obtain ⟨E, E', w, i, h_step_hyp_49130, abelianHeightsDef_260, e, hδ⟩ := matrix_linear_prop_lem_724 matrix_linear_iff_lem_120 z
  replace h_step_hyp_49130 : MatrixLinearNs466 F R 1 E := h_step_hyp_49130
  have h_eq_hyp_766 := h_step_hyp_49130.core_arithmetic_eq_lem_90 matrixLinearDef_1292 constantZero cn i
  obtain ⟨k, ε, det_le_lem_16, f⟩ := computable_abs_exists_lem i abelianHeightsDef_260 e m
  have qq : MatrixLinearNs466 F R 3 (D.pm c) := f ▸ MatrixLinearNs466.mul matrixLinearDef_1292 constantZero (by simpa using (det_le_lem_16.trans ((Nat.div_le_self _ 2).trans (rank_le_width _))).trans nR)
    (fun _ _ => h_step_hyp_49130.up matrixLinearDef_1292 (j' := 2) (by decide) _ _) fun _ _ => h_eq_hyp_766 _ _
  obtain ⟨s₀, s1, s2, witt_subspace_eq_lem_2272⟩ := ce D c 𝔱 R z
  let J := {x // x ∈ s₀}
  let a : J → {α // ∃ d, ArtinGaloisNs3002 D D d α} := fun j => ⟨j.1, (s2 _ j.2).2⟩
  have matrix_linear_prop_lem_860 : ∀ j, MatrixLinearNs466 F R 1 (coeff_deg_sum_mem_lem (a j).1) := fun j x y => PureShimuraBounds.M.poly_coeff_nat_deg_eq_lem ((s2 _ j.2).1 x y)
  have h_eq_hyp_3636 := fun j => (matrix_linear_prop_lem_860 j).core_arithmetic_eq_lem_90 matrixLinearDef_1292 constantZero cn (matrix_eq_lem_1966 (a j).2.choose_spec)
  have artin_galois_le_lem_2234 : ∀ {S : Subring ℂ}, MatrixLinearNs36 S E → MatrixLinearNs36 S E' → MatrixLinearNs36 S (E.submatrix id ε) ∧ MatrixLinearNs36 S (E'.submatrix ε id) ∧ MatrixLinearNs36 S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ MatrixLinearNs36.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => ArtinGaloisJoinNs D.L (C 2⁻¹) ((D.pm c).map C) ((coeff_deg_sum_mem_lem (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = ArtinGaloisJoinNs D.L 2⁻¹ (D.pm c) (coeff_deg_sum_mem_lem (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [matrix_linear_eq_lem_10494]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (P := fun p v => ∀ j P, PureShimuraBounds.M.ComplexAnalyticNs18 (F^[j] R) P → j ≤ 99 → P p v)
    (fun p hp t V l l' s j P h k => PureShimuraBounds.M.prime_le_of_abs_lem h (matrixLinearDef_1292.IsMatrixLinearLePred76 j k) p hp t V l l' s) (fun p v hp U δ ty => ?_) le_rfl
  have T := U 1 _ (tor D c 𝔱 M R z M0 IsMatrixLinearExistsPred124) (by decide)
  have U' := U 1 _ (PureShimuraBounds.M.prime_eq_lem_160 witt_subspace_eq_lem_2272) (by decide)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : M + Fintype.card J * (Finset.univ.sup fun j => (Q j).totalDegree) < p := by
    have WittSubspaceNs1172 : PureShimuraBounds.ContainsSpecialLinear (F R) := abs_lt_lem_418 matrixLinearDef_1292 constantZero 1
    exact U 2 _ (PureShimuraBounds.M.prime_le_of_abs_lem (PureShimuraBounds.M.combinatorics_graph_lt_lem_456 _) ((PureShimuraBounds.ArtinGaloisNs2270.ad WittSubspaceNs1172 (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred (IsMatrixLinearExistsPred124.trans (matrixLinearDef_1292.polynomial_rings_eq_lem R))) (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 WittSubspaceNs1172 (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred (by simpa [J] using s1))
      ((Finset.sup_le fun j _ => mvpoly_poly_le_of_matrix_lem_4 _ _ _ _).trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) WittSubspaceNs1172 (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 WittSubspaceNs1172) (nR.trans (matrixLinearDef_1292.polynomial_rings_eq_lem R)))))).trans matrixLinearDef_1292.polynomial_rings_le_lem_1280)) (by decide)
  have separable_eq_lem_16 : ∀ {x : ℂ}, PolynomialRingsNs410 (F^[2] R) x → x ∈ ArtinGaloisNs912 v := fun h => U 3 _ (PureShimuraBounds.M.prime_le_of_abs_lem (matrix_linear_le_lem_842.combinatorics_graph_mem_lem_370 h (abs_lt_lem_418 matrixLinearDef_1292 constantZero 2))
    (max_le (abs_le_of_mono_lem_12 matrixLinearDef_1292) (Function.iterate_succ_apply' F 2 R).ge)) (by decide)
  have prod_eq_lem_152 : MatrixLinearNs36 (ArtinGaloisNs912 v) E := fun x y => separable_eq_lem_16 (h_step_hyp_49130.up matrixLinearDef_1292 (by decide) x y)
  have h_step_hyp_19696 : MatrixLinearNs36 (ArtinGaloisNs912 v) E' := fun x y => separable_eq_lem_16 (h_eq_hyp_766 x y)
  have matrixLinearDef_284 : mvpolyPolyDef_780 (ArtinGaloisNs912 v) (Complex.I • mvpoly_poly_eq_lem_10 c) := fun x => separable_eq_lem_16 ((matrixLinearDef_1292.linear_recurrence_eq_lem_954 (PureShimuraBounds.K.P.poly_coeff_eq_zero_lem_24 constantZero 1 (by decide) (by simp)) (matrix_linear_eq_lem_8478 z.2.2.1 x) constantZero).up
    (abs_le_of_mono_lem_12 (j := 1) matrixLinearDef_1292))
  have r2 : (2 : ℂ)⁻¹ ∈ ArtinGaloisNs912 v := separable_eq_lem_16 (PureShimuraBounds.K.P.poly_coeff_eq_zero_lem_24 (abs_lt_lem_418 matrixLinearDef_1292 constantZero 2) 16 le_rfl (by norm_num))
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ j, (MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem (a j).1) ∧ MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem (a j).1⁻¹)) ∧ v.V.valuation (ArtinGaloisJoinNs D.L 2⁻¹ (D.pm c) (coeff_deg_sum_mem_lem (a j).1⁻¹) 0) = 1 := fun j =>
    ⟨⟨fun x y => separable_eq_lem_16 ((matrix_linear_prop_lem_860 j).up matrixLinearDef_1292 (by decide) x y), fun x y => separable_eq_lem_16 (h_eq_hyp_3636 j x y)⟩,
      U 8 _ (PureShimuraBounds.M.val_lt_lem_224 (matrix_linear_prop_lem_1322 matrixLinearDef_1292 constantZero nR qq (h_eq_hyp_3636 j) _) (polynomial_rings_eq_lem_2166 ch m (a j).2.choose_spec).2.2.2) (by decide)⟩
  obtain ⟨h_step_hyp_26856, h_eq_hyp_3632, coreArithmeticDef_224⟩ := artin_galois_le_lem_2234 prod_eq_lem_152 h_step_hyp_19696
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, abs_ne_zero_lem_140⟩ := conj i abelianHeightsDef_260 e hp (prod_eq_lem_152.le prime_val_exists_lem_2) (h_step_hyp_19696.le prime_val_exists_lem_2) hk fl ul
  have := Nat.le_of_dvd M0 LinearRecurrenceNs110
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, matrix_iff_lem_14 one_pos, matrix_iff_lem_14 one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := complex_analytic_iff_lem_66.1 hk
    exact complex_analytic_iff_lem_66.2 ⟨hp.pos, h1, h2, h3, core_arithmetic_eq_of_coprime_lem hp hk c1, core_arithmetic_eq_of_coprime_lem hp (core_arithmetic_eq_lem_25606 hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, combinatorics_graph_eq_lem_1198 LinearRecurrenceNs110 t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := matrix_linear_eventually_lem_106 (v := v) hp
  have cm : ∀ {x}, x ∈ ArtinGaloisNs912 v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, prime_val_exists_lem_2 h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    matrix_linear_mem_lem_1612 (cm r2) (fun _ _ => cm (coreArithmeticDef_224 _ _)) (fun _ _ => cm ((mvpoly_poly_tot_deg_exists_lem_18 j).1.2 _ _)) (MatrixLinearNs36.suppCoeffDef (fun _ _ => cm (h_step_hyp_26856 _ _)) fun x => ⟨X x, map_X ..⟩)
  have matrix_linear_eventually_of_submodule_lem_4 : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (ArtinGaloisJoinNs D.L 2⁻¹ (D.pm c) (coeff_deg_sum_mem_lem (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, val_lt_of_mvpoly_poly_lem_10, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := count_2 (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (matrix_linear_eventually_of_submodule_lem_4 j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (mvpoly_poly_tot_deg_exists_lem_18 j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → CoreArithmeticNs1920 D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, ArtinGaloisNs3002 D D d (a' o)) ∧ MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem (a' o)) ∧ MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, matrix_iff_lem_14 one_pos⟩, combinatorics_graph_eq_of_prime_coprime_lem hp p.coprime_one_left (matrix_iff_lem_14 one_pos), combinatorics_graph_eq_of_prime_coprime_lem hp p.coprime_one_left (core_arithmetic_eq_lem_25606 (matrix_iff_lem_14 one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, core_arithmetic_eq_lem_25606 h⟩, (mvpoly_poly_tot_deg_exists_lem_18 j).1.2, (combinatorics_graph_eq_lem_4208 h).symm ▸ (mvpoly_poly_tot_deg_exists_lem_18 j).1.1⟩
  let u := fun {ξ} (x : mvpolyPolyDef_780 (ArtinGaloisNs912 v) ξ) y => (⟨_, prime_val_exists_lem_2 (h_eq_hyp_3632.suppCoeffDef x y)⟩ : v.V)
  let MatrixLinearNs1998 := fun β (z : Option J × _) => β ∈ PolynomialRingsNs1434.submoduleMatrixDef D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d η ∧ ArtinGaloisNs3002 D D d η' ∧ β * η = η' * δ ∧
    ∃ x : mvpolyPolyDef_780 (ArtinGaloisNs912 v) (IsMvpolyPolyMvpolyLePred2 c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ PolynomialRingsNs1434.submoduleMatrixDef D p M δ, ∃ z ∈ Z, MatrixLinearNs1998 β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have matrix_linear_mem_lem_616 := fun {ξ} (x : mvpolyPolyDef_780 (ArtinGaloisNs912 v) ξ) => matrix_linear_ne_zero_lem_38 (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := h_eq_hyp_3632.suppCoeffDef x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, val_lt_of_mvpoly_poly_lem_10]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (matrix_linear_le_lem_2338 t' v.lt)
    by_cases x : mvpolyPolyDef_780 (ArtinGaloisNs912 v) (IsMvpolyPolyMvpolyLePred2 c (1 * η'))
    · exact ⟨_, (matrix_linear_mem_lem_616 x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ : ∃ j, mvpolyPolyDef_780 (ArtinGaloisNs912 v) (IsMvpolyPolyMvpolyLePred2 c ((a j).1⁻¹ * η')) := by
      obtain ⟨b, u, y⟩ := U' d η' o h'
      exact ⟨⟨b, u⟩, matrix_linear_prop_of_det_prime_lem ch m hp (s2 b u).2.choose_spec h' coreArithmeticDef_224 matrixLinearDef_284 (mvpoly_poly_tot_deg_exists_lem_18 ⟨b, u⟩).1.1 (combinatorics_graph_eq_of_prime_coprime_lem hp o (core_arithmetic_eq_lem_25606 h')) y⟩
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (matrix_linear_mem_lem_616 y).2 j ((matrix_linear_eventually_of_submodule_lem_4 j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ IsMvpolyPolyMvpolyLePred2 c ((a j).1⁻¹ * η') = _ from (polynomial_rings_eq_lem_2166 ch m (complex_analytic_prop_lem_10 r h')).1] at n
    exact (one_mul η').symm ▸ IsTensorLiouvilleLtPred ch m hp h' r coreArithmeticDef_224 matrixLinearDef_284 r2 (mvpoly_poly_tot_deg_exists_lem_18 j).1.2 y n
  have B : ∀ β β' z, MatrixLinearNs1998 β z → MatrixLinearNs1998 β' z → MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, h_eq_hyp_404⟩ := ha z.1
    choose t t1 t2 using fun n => combinatorics_graph_exists_of_prime_val_lem hp (sub_mem (h_eq_hyp_3632.suppCoeffDef x' n) (h_eq_hyp_3632.suppCoeffDef x n)) ((val_lt_of_mvpoly_poly_lem_10 (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := statement_type_bridge ch m (complex_analytic_prop_lem_10 r g) (complex_analytic_prop_lem_10 r g') hk (prime_val_exists_lem_2 r2) abs_ne_zero_lem_140 (by
      rw [Matrix.mul_inv_rev, matrix_eq_lem_2252]; exact ((combinatorics_graph_eq_of_prime_coprime_lem hp o (core_arithmetic_eq_lem_25606 g)).mul h_eq_hyp_404).le prime_val_exists_lem_2) (matrix_eq_lem_2252 .. ▸ (r1.mul (combinatorics_graph_eq_of_prime_coprime_lem hp o' g')).le prime_val_exists_lem_2)
      (fun n => prime_val_exists_lem_2 (x n)) (fun n => prime_val_exists_lem_2 (x' n)) (by
        rw [neg_add_eq_sub, ← (polynomial_rings_eq_lem_2166 ch m (complex_analytic_prop_lem_10 r g)).1, ← (polynomial_rings_eq_lem_2166 ch m (complex_analytic_prop_lem_10 r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.suppCoeffDef ((h_step_hyp_26856.le prime_val_exists_lem_2).suppCoeffDef t1))
    have := (((combinatorics_graph_eq_of_prime_coprime_lem hp o h).le prime_val_exists_lem_2).mul this).mul ((combinatorics_graph_eq_of_prime_coprime_lem hp o' (core_arithmetic_eq_lem_25606 h')).le prime_val_exists_lem_2)
    rwa [← matrix_eq_lem_2252, ← matrix_eq_lem_2252, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), core_arithmetic_eq_lem_21856 r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, core_arithmetic_eq_lem_13728 h, one_mul, mul_assoc, mul_assoc,
      core_arithmetic_eq_lem_13728 h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, MatrixLinearNs1998 β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (matrix_linear_mem_lem_1776.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos det_le_lem_16)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, artin_galois_le_lem_2804 hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (tensor_liouville_eq_lem_122 r.1.2.1 (tensor_liouville_eq_lem_148 hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
