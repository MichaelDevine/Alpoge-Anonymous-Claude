import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace MatrixLinearNs1180

open MvPolynomial

variable {A : Type} [CommRing A] {n : ℕ}

noncomputable def mvpolyPolyMvpolyDef_180 (q : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1 + 1)) A →ₐ[A] MvPolynomial (Fin (n + 1)) A :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) A) MvPolynomial.X q)

theorem matrix_linear_eq_of_mvpoly_poly_lem_86 (q : MvPolynomial (Fin (n + 1)) A) (s : MvPolynomial (Fin (n + 1)) A) :
    mvpolyPolyMvpolyDef_180 q (rename Fin.castSucc s) = s := by
  rw [mvpolyPolyMvpolyDef_180, aeval_rename]
  have h : (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) A) MvPolynomial.X q ∘
      Fin.castSucc) = MvPolynomial.X := by
    funext i; simp
  rw [h, aeval_X_left_apply]

theorem deriv_eq_of_mvpoly_poly_lem_2 (q : MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1 + 1)) A) :
    pderiv j (mvpolyPolyMvpolyDef_180 q p) = mvpolyPolyMvpolyDef_180 q (pderiv j.castSucc p) +
      mvpolyPolyMvpolyDef_180 q (pderiv (Fin.last _) p) * pderiv j q := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyMvpolyDef_180]
  | add p r hp hr => simp only [map_add, hp, hr]; ring
  | mul_X p i h =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h]
    induction i using Fin.lastCases with
    | last =>
      simp [mvpolyPolyMvpolyDef_180]
      ring
    | cast k =>
      simp [mvpolyPolyMvpolyDef_180, pderiv_X, Pi.single_apply]
      ring

theorem deriv_eq_zero_of_mvpoly_poly_lem_62 (s : MvPolynomial (Fin (n + 1)) A) :
    pderiv (Fin.last (n + 1)) (rename Fin.castSucc s) = 0 := by
  classical
  induction s using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i h => simp [h, pderiv_X_of_ne (Fin.castSucc_lt_last i).ne]

noncomputable def mvpoly_poly_exists_lem_6 (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (q : MvPolynomial (Fin (n + 1)) A) : Fin (n + 1) → MvPolynomial (Fin (n + 1 + 1)) A :=
  Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) (fun k => rename Fin.castSucc (f k))
    (MvPolynomial.X (Fin.last _) - rename Fin.castSucc q)

theorem matrix_linear_eq_of_mvpoly_poly_lem_120 (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (q : MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1 + 1)) A) :
    mvpolyPolyMvpolyDef_180 q (jacobianWith (mvpoly_poly_exists_lem_6 f q) p) = jacobianWith f (mvpolyPolyMvpolyDef_180 q p) := by
  classical
  set M := (mvpolyPolyMvpolyDef_180 q).toRingHom.mapMatrix
    (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p (mvpoly_poly_exists_lem_6 f q) i)) with hM
  have diff_det_eq_of_matrix_lem_6 : mvpolyPolyMvpolyDef_180 q (jacobianWith (mvpoly_poly_exists_lem_6 f q) p) = M.det := by
    rw [jacobianWith, hM, ← RingHom.map_det]; rfl
  have hl : Fin.natAdd (n + 1) (0 : Fin 1) = Fin.last (n + 1) := rfl
  have hc : ∀ i : Fin (n + 1), Fin.castAdd 1 i = i.castSucc := fun _ => rfl
  have hlast : Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) p (mvpoly_poly_exists_lem_6 f q)
      (Fin.last (n + 1)) = MvPolynomial.X (Fin.last _) - rename Fin.castSucc q := by
    rw [← Fin.succ_last, Fin.cons_succ]; simp [mvpoly_poly_exists_lem_6]
  have hrel : ∀ k : Fin n, Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) p (mvpoly_poly_exists_lem_6 f q)
      k.castSucc.succ = rename Fin.castSucc (f k) := by
    intro k; rw [Fin.cons_succ]; simp [mvpoly_poly_exists_lem_6]
  have hC : ∀ j : Fin (n + 1), M (Fin.last (n + 1)) j.castSucc = - pderiv j q := by
    intro j
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hlast, map_sub,
      pderiv_X_of_ne (Fin.castSucc_lt_last j).ne', pderiv_rename (Fin.castSucc_injective _)]
    simp [matrix_linear_eq_of_mvpoly_poly_lem_86]
  have hD : M (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := by
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hlast, map_sub,
      pderiv_X_self, deriv_eq_zero_of_mvpoly_poly_lem_62]
    simp
  rw [diff_det_eq_of_matrix_lem_6, ← Matrix.det_submatrix_equiv_self finSumFinEquiv M,
    ← Matrix.fromBlocks_toBlocks (M.submatrix finSumFinEquiv finSumFinEquiv)]
  have h_step_hyp_13280 : (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = 1 := by
    refine Matrix.ext fun a b => ?_
    fin_cases a; fin_cases b
    simpa [Matrix.toBlocks₂₂, hl] using hD
  rw [h_step_hyp_13280, Matrix.det_fromBlocks_one₂₂, jacobianWith]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, Fin.sum_univ_one, hl, hc, hC]
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero, Fin.cons_zero, deriv_eq_of_mvpoly_poly_lem_2, hM, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply]
    simp
  | succ k =>
    simp only [← Fin.succ_castSucc, hrel, Fin.cons_succ, hM, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply]
    simp [pderiv_rename (Fin.castSucc_injective _), deriv_eq_zero_of_mvpoly_poly_lem_62, matrix_linear_eq_of_mvpoly_poly_lem_86]

theorem matrix_linear_prop_of_mvpoly_poly_lem_378 {B : Type} [CommRing B] [Algebra A B] (x : Fin (n + 1) → B) (b : B)
    (q : MvPolynomial (Fin (n + 1)) A) (hq : aeval x q = b) :
    aeval (R := A) (Fin.snoc (α := fun _ => B) x b) = (aeval x).comp (mvpolyPolyMvpolyDef_180 q) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  induction i using Fin.lastCases with
  | last => simp [mvpolyPolyMvpolyDef_180, hq]
  | cast k => simp [mvpolyPolyMvpolyDef_180]

theorem ideal_eq_lem_196 {B : Type} [CommRing B] [Algebra A B]
    (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) (b : B) :
    Ideal.span (Set.range (mvpoly_poly_exists_lem_6 P.relation (P.σ b))) =
      RingHom.ker (aeval (R := A) (Fin.snoc (α := fun _ => B) P.val b)) := by
  have hq : aeval P.val (P.σ b) = b := P.aeval_val_σ b
  have hφ := matrix_linear_prop_of_mvpoly_poly_lem_378 P.val b (P.σ b) hq
  set I := Ideal.span (Set.range (mvpoly_poly_exists_lem_6 P.relation (P.σ b))) with hI
  have hmem : ∀ k, mvpoly_poly_exists_lem_6 P.relation (P.σ b) k ∈ I := fun k => Ideal.subset_span ⟨k, rfl⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, hφ, AlgHom.comp_apply]
    induction k using Fin.lastCases with
    | last =>
      simp only [mvpoly_poly_exists_lem_6, Fin.snoc_last, map_sub, matrix_linear_eq_of_mvpoly_poly_lem_86]
      simp [mvpolyPolyMvpolyDef_180, hq]
    | cast k => simp [mvpoly_poly_exists_lem_6, matrix_linear_eq_of_mvpoly_poly_lem_86]
  · intro p hp
    rw [RingHom.mem_ker, hφ, AlgHom.comp_apply] at hp
    have h1 : mvpolyPolyMvpolyDef_180 (P.σ b) p ∈ Ideal.span (Set.range P.relation) := by
      rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker]
      exact hp
    have h2 : Ideal.span (Set.range P.relation) ≤ I.comap (rename Fin.castSucc) := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      simpa [mvpoly_poly_exists_lem_6] using hmem k.castSucc
    have hcomp : (Ideal.Quotient.mkₐ A I).comp ((rename Fin.castSucc).comp (mvpolyPolyMvpolyDef_180 (P.σ b))) =
        Ideal.Quotient.mkₐ A I := by
      refine MvPolynomial.algHom_ext fun i => ?_
      induction i using Fin.lastCases with
      | last =>
        simp only [AlgHom.comp_apply, mvpolyPolyMvpolyDef_180, aeval_X, Fin.snoc_last, Ideal.Quotient.mkₐ_eq_mk]
        rw [Ideal.Quotient.eq, ← neg_sub, neg_mem_iff]
        simpa [mvpoly_poly_exists_lem_6] using hmem (Fin.last n)
      | cast k => simp [mvpolyPolyMvpolyDef_180]
    have h3 : p - rename Fin.castSucc (mvpolyPolyMvpolyDef_180 (P.σ b) p) ∈ I := by
      rw [← Ideal.Quotient.eq]
      simpa using (DFunLike.congr_fun hcomp p).symm
    simpa using I.add_mem h3 (h2 h1)

noncomputable def extend_2 {B : Type} [CommRing B] [Algebra A B]
    (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) (b : B) :
    Algebra.Presentation A B (Fin (n + 1 + 1)) (Fin (n + 1)) where
  toGenerators := Algebra.Generators.ofSurjective (Fin.snoc (α := fun _ => B) P.val b) (by
    intro s
    refine ⟨rename Fin.castSucc (P.σ s), ?_⟩
    simp [aeval_rename, Function.comp_def])
  relation := mvpoly_poly_exists_lem_6 P.relation (P.σ b)
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val]
    exact ideal_eq_lem_196 P b

end MatrixLinearNs1180

theorem matrix_linear_eq_lem_6274 : IsCoreArithmeticEqPred2158 := by
  intro _ A B _ _ _ δ n x b hx
  obtain ⟨P, hPx, hP⟩ := hx
  have zmodDef_48 : (MatrixLinearNs1180.extend_2 P b).val = Fin.snoc (α := fun _ => B) P.val b := rfl
  have hrel : (MatrixLinearNs1180.extend_2 P b).relation =
      MatrixLinearNs1180.mvpoly_poly_exists_lem_6 P.relation (P.σ b) := rfl
  refine ⟨MatrixLinearNs1180.extend_2 P b, by rw [zmodDef_48, hPx], fun p => ?_⟩
  rw [zmodDef_48, hrel, MatrixLinearNs1180.matrix_linear_prop_of_mvpoly_poly_lem_378 P.val b _ (P.aeval_val_σ b), AlgHom.comp_apply,
    AlgHom.comp_apply, MatrixLinearNs1180.matrix_linear_eq_of_mvpoly_poly_lem_120, hP]

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
