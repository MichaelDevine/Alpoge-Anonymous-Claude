module
public import Proofs.WittSubspace.PolynomialRingsNs730AlgebraDetSumEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs730
open MvPolynomial Matrix Arithmetic2.PolynomialRingsNs260 Complex

private theorem combinatorics_graph_eq_lem_1782 {g M : ℕ} (p : absDef_104 g) (c : CoreArithmeticNs3768 g M) (t : matrixDef_596 g) :
    MatrixLinearNs2920.value_2 p (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M c)) =
      t.elim (matrixDef_668 M (matrixDef_182 p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * matrixDef_900 {q.1.1, q.1.2} M (matrixDef_182 p.1) 0 c := by
  rw [matrixSumMatrixDef_10, Derivation.leibniz, combinatorics_graph_eq_lem_1608]
  cases t with
  | none =>
    rw [combinatorics_graph_eq_zero_lem_424, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show matrixDef_900 0 M (matrixDef_182 p.1) 0 c = matrixDef_668 M (matrixDef_182 p.1) c
    rw [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98]
  | some q =>
    rw [combinatorics_graph_eq_lem_2270, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * matrixDef_900 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixDef_182 p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * matrixDef_900 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixDef_182 p.1) 0 c
    ring

private theorem det_sum_eq_of_matrix_lem_20 {g : ℕ} (N : Matrix (Fin g) (Fin g) ℂ) (w w' : Fin g → ℂ) (j k : Fin g) :
    N.det * (w j * w' k + w k * w' j) = ∑ i, (N.updateRow i w).det * (N i j * w' k + N i k * w' j) := by
  have h₁ := det_sum_eq_of_matrix_lem_44 N w j
  have h₂ := det_sum_eq_of_matrix_lem_44 N w k
  calc N.det * (w j * w' k + w k * w' j) = (N.det * w j) * w' k + (N.det * w k) * w' j := by ring
    _ = (∑ i, (N.updateRow i w).det * N i j) * w' k + (∑ i, (N.updateRow i w).det * N i k) * w' j := by
      rw [h₁, h₂]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

public theorem polynomial_rings_exists_lem_130 : IsPolynomialRingsEqPred626 := by
  intro g M s T R U _ _ hR _ t
  obtain ⟨prop_fld_2294, h_le_hyp_10174⟩ : ∃ prop_fld_2294 : CoreArithmeticNs3768 g M → combinatoricsGraphDef_64 g,
      ∀ c, prop_fld_2294 c = MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M c) := ⟨_, fun _ => rfl⟩
  have hu : ∀ c, polynomialRingsDef_1118 g t (T.ρ (X (.inl c))) =
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (prop_fld_2294 (T.val_fld_4770 c)) := fun c => by
    rw [T.prop_fld_1262, h_le_hyp_10174]
    exact Arithmetic2.PolynomialRingsNs260.Derivation.core_arithmetic_prop_lem_1504 _ _
  obtain ⟨PB, h_le_hyp_15198⟩ : ∃ PB : CoreArithmeticNs3768 g M → (mvpolyPolyDef_358 T R U).E → (mvpolyPolyDef_358 T R U).E → combinatoricsGraphDef_64 g,
      ∀ a e e', PB a e e' = ∑ c, mvpolyPolyDef_410 R a e e' c * prop_fld_2294 c := ⟨_, fun _ _ _ => rfl⟩
  have hP : ∀ (a : T.cone.θ) (e e' : (mvpolyPolyDef_358 T R U).E), (mvpolyPolyDef_358 T R U).derivDef_2 (fun l => T.ρ (X l)) a
      (fun l => polynomialRingsDef_1118 g t (T.ρ (X l))) e e' =
        algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (PB (T.val_fld_4770 a) e e') := by
    intro a e e'
    rw [h_le_hyp_15198, map_sum, ← Equiv.sum_comp T.val_fld_4770]
    unfold WittSubspaceLawsNs2.derivDef_2
    exact Finset.sum_congr rfl fun c _ => by
      rw [← witt_subspace_eq_of_mvpoly_poly_lem_234, witt_subspace_eq_of_mvpoly_poly_lem_52 T U a e e' c]
      dsimp only
      rw [hu, map_mul]
  have h_step_hyp_51802 : ∀ (p : absDef_104 g) (a : CoreArithmeticNs3768 g M) (e e' : (mvpolyPolyDef_358 T R U).E),
      MatrixLinearNs2920.value_2 p (PB a e e') = t.elim 0 fun q => p.1 none ^ 4 * (2 * Real.pi * I) *
        (2 ^ g * matrixDef_668 M (matrixDef_182 p.1) a ^ 2 *
          (mvpolyPolyMatrixDef (matrixDef_182 p.1) e q.1.1 * mvpolyPolyMatrixDef (matrixDef_182 p.1) e' q.1.2 +
            mvpolyPolyMatrixDef (matrixDef_182 p.1) e q.1.2 * mvpolyPolyMatrixDef (matrixDef_182 p.1) e' q.1.1)) := by
    intro p a e e'
    have hτ : Siegel (matrixDef_182 p.1) := p.2
    have h_step_hyp_29856 := (hR a e e').2 _ hτ
    have h₁ : ∑ c, aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M)
        (matrixDef_668 M (matrixDef_182 p.1))) (R a e e' c) * matrixDef_668 M (matrixDef_182 p.1) c = 0 := h_step_hyp_29856.1
    have h₂ : ∀ j k, 2 ^ g * matrixDef_668 M (matrixDef_182 p.1) a ^ 2 *
        (mvpolyPolyMatrixDef (matrixDef_182 p.1) e j * mvpolyPolyMatrixDef (matrixDef_182 p.1) e' k +
          mvpolyPolyMatrixDef (matrixDef_182 p.1) e k * mvpolyPolyMatrixDef (matrixDef_182 p.1) e' j) =
        ∑ c, aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M)
          (matrixDef_668 M (matrixDef_182 p.1))) (R a e e' c) * matrixDef_900 {j, k} M (matrixDef_182 p.1) 0 c := h_step_hyp_29856.2
    rw [h_le_hyp_15198, map_sum]
    have h_abs_hyp_36 : ∀ c, MatrixLinearNs2920.value_2 p (mvpolyPolyDef_410 R a e e' c * prop_fld_2294 c) = p.1 none ^ 3 *
        (aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M) (matrixDef_668 M (matrixDef_182 p.1)))
          (R a e e' c) * MatrixLinearNs2920.value_2 p (prop_fld_2294 c)) := fun c => by
      rw [map_mul, witt_subspace_eq_lem_2464 hR p a e e' c, mul_assoc]
    simp only [h_abs_hyp_36]
    simp only [h_le_hyp_10174, combinatorics_graph_eq_lem_1782, ← Finset.mul_sum]
    cases t with
    | none =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₁, mul_zero]
    | some q =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₂ q.1.1 q.1.2]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
  intro a e e'
  refine ⟨?_, fun b => ?_, fun E₀ => ?_⟩
  ·
    rw [hP, hP]
    congr 1
    apply witt_subspace_eq_lem_1330
    intro p
    rw [h_step_hyp_51802, h_step_hyp_51802]
    cases t with
    | none => rfl
    | some q => simp only [Option.elim_none, Option.elim_some]; ring
  ·
    have hB : matrixSumMatrixDef_10 M (T.val_fld_4770 b) ^ 2 * PB (T.val_fld_4770 a) e e' = matrixSumMatrixDef_10 M (T.val_fld_4770 a) ^ 2 * PB (T.val_fld_4770 b) e e' := by
      apply witt_subspace_eq_lem_1330
      intro p
      simp only [map_mul, map_pow, witt_subspace_eq_lem_482]
      rw [h_step_hyp_51802, h_step_hyp_51802]
      cases t with
      | none => simp
      | some q => simp only [Option.elim_none, Option.elim_some]; ring
    have h := congrArg (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)) hB
    simp only [map_mul, map_pow] at h
    rw [hP, hP]
    show T.ρ (X (.inl b)) ^ 2 * _ = T.ρ (X (.inl a)) ^ 2 * _
    rw [T.prop_fld_1262, T.prop_fld_1262]
    exact h
  ·
    let h_matrix_hyp_52 : absDef_104 g → Matrix (Fin g) (Fin g) ℂ := fun p =>
      Matrix.of fun i j => mvpolyPolyMatrixDef (matrixDef_182 p.1) (E₀ i) j
    have h_det_eq_hyp_6 : ∀ (p : absDef_104 g) j, matrixDetMatrixDef_14 M (matrixDef_182 p.1) (Subtype.val ∘ Function.update E₀ j e) =
        ((h_matrix_hyp_52 p).updateRow j fun k => mvpolyPolyMatrixDef (matrixDef_182 p.1) e k).det := by
      intro p j
      unfold matrixDetMatrixDef_14
      congr 1
      ext i k
      simp only [of_apply, updateRow_apply, Function.comp_apply]
      split_ifs with h
      · subst h
        show matrixDef_900 {k} M (matrixDef_182 p.1) 0 (Function.update E₀ i e i).1 =
          matrixDef_900 {k} M (matrixDef_182 p.1) 0 e.1
        simp
      · show matrixDef_900 {k} M (matrixDef_182 p.1) 0 (Function.update E₀ j e i).1 =
          matrixDef_900 {k} M (matrixDef_182 p.1) 0 (E₀ i).1
        simp [h]
    have hB : matrixDetDef_70 M (Subtype.val ∘ E₀) * PB (T.val_fld_4770 a) e e' =
        ∑ j, matrixDetDef_70 M (Subtype.val ∘ Function.update E₀ j e) * PB (T.val_fld_4770 a) (E₀ j) e' := by
      apply witt_subspace_eq_lem_1330
      intro p
      rw [map_mul, map_sum]
      simp only [map_mul, witt_subspace_eq_lem_402, h_det_eq_hyp_6, h_step_hyp_51802]
      have hA : matrixDetMatrixDef_14 M (matrixDef_182 p.1) (Subtype.val ∘ E₀) = (h_matrix_hyp_52 p).det := rfl
      rw [hA]
      cases t with
      | none => simp
      | some q =>
        simp only [Option.elim_none, Option.elim_some]
        have hc := det_sum_eq_of_matrix_lem_20 (h_matrix_hyp_52 p) (fun k => mvpolyPolyMatrixDef (matrixDef_182 p.1) e k)
          (fun k => mvpolyPolyMatrixDef (matrixDef_182 p.1) e' k) q.1.1 q.1.2
        calc p.1 none ^ (g + 2) * (h_matrix_hyp_52 p).det * (p.1 none ^ 4 * (2 * Real.pi * I) *
              (2 ^ g * matrixDef_668 M (matrixDef_182 p.1) (T.val_fld_4770 a) ^ 2 *
                (mvpolyPolyMatrixDef (matrixDef_182 p.1) e q.1.1 * mvpolyPolyMatrixDef (matrixDef_182 p.1) e' q.1.2 +
                  mvpolyPolyMatrixDef (matrixDef_182 p.1) e q.1.2 * mvpolyPolyMatrixDef (matrixDef_182 p.1) e' q.1.1)))
            = (p.1 none ^ (g + 2) * (p.1 none ^ 4 * (2 * Real.pi * I) *
                (2 ^ g * matrixDef_668 M (matrixDef_182 p.1) (T.val_fld_4770 a) ^ 2))) *
              ((h_matrix_hyp_52 p).det * (mvpolyPolyMatrixDef (matrixDef_182 p.1) e q.1.1 * mvpolyPolyMatrixDef (matrixDef_182 p.1) e' q.1.2 +
                mvpolyPolyMatrixDef (matrixDef_182 p.1) e q.1.2 * mvpolyPolyMatrixDef (matrixDef_182 p.1) e' q.1.1)) := by ring
          _ = _ := by
            rw [hc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp only [h_matrix_hyp_52, of_apply]; ring
    have h := congrArg (fun z => (T.c : WittSubspaceStruct322 g) * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) z) hB
    simp only [map_mul, map_sum, Finset.mul_sum] at h
    have hD : ∀ E : Fin g → (mvpolyPolyDef_358 T R U).E, aeval (fun l => T.ρ (X l)) ((mvpolyPolyDef_358 T R U).D E) =
        T.c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixDetDef_70 M (Subtype.val ∘ E)) := fun E => by
      rw [← witt_subspace_eq_of_mvpoly_poly_lem_234]
      exact T.prop_fld_230 _
    simp only [WittSubspaceLawsNs2.wittSubspaceDef_16, hD, hP]
    rw [mul_assoc, h]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs730
