module
public import Proofs.LinearRecurrence.PolynomialRingsNs1904PolyMem32
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsInj
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}

private def matrixLinearDef_758 (g M : ℕ) : Subalgebra ℚ (combinatoricsGraphDef_64 g) where
  carrier := {F | algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F ∈ polynomialRingsDef_1098 g M}
  mul_mem' {a b} ha hb := by
    change algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (a * b) ∈ polynomialRingsDef_1098 g M
    rw [map_mul]
    exact mul_mem ha hb
  add_mem' {a b} ha hb := by
    change algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (a + b) ∈ polynomialRingsDef_1098 g M
    rw [map_add]
    exact add_mem ha hb
  algebraMap_mem' q := by
    change algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (algebraMap ℚ (combinatoricsGraphDef_64 g) q) ∈ polynomialRingsDef_1098 g M
    rw [← IsScalarTower.algebraMap_apply, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q

private theorem det_mem_of_matrix_lem_34 {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (L : Subfield K)
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ L) : A.det ∈ L := by
  set B : Matrix n n L := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have h : A = L.subtype.mapMatrix B := by
    ext i j
    rfl
  rw [h, ← RingHom.map_det]
  exact B.det.2

theorem matrix_linear_subset_lem_30 (h : IsWittSubspaceExistsPred62 g M) :
    (matrixLinearDef_674 g M : Set (WittSubspaceStruct322 g)) ⊆ polynomialRingsDef_1098 g M := by
  obtain ⟨-, -, -, -, matrix_linear_mem_lem_1702, -, -, h_integral_hyp_2, -⟩ := h
  obtain ⟨⟨f₀, hf₀⟩, -⟩ := polynomial_rings_ne_zero_lem_230 h_integral_hyp_2
  obtain ⟨D, -, h_submodule_mem_hyp_80, hchain⟩ := sum_mem_lem_96 matrix_linear_mem_lem_1702 hf₀
  have hgen : ∀ o : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)), algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
      (o.elim (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M))
        (Sum.elim (matrixSumMatrixDef_10 M) (Sum.elim (combinatoricsGraphDef_520 M) (matrixDetDef_70 M)))) ∈ polynomialRingsDef_1098 g M :=
    fun o => Subfield.subset_closure ⟨o, rfl⟩
  have hle : IsAbsMemPred30 g M ≤ matrixLinearDef_758 g M := by
    refine sInf_le ⟨hgen none, fun c => hgen (some (.inl c)), fun E => hgen (some (.inr (.inr E))), ?_⟩
    intro F hF f i
    set F' : matrixDef_596 g → combinatoricsGraphDef_64 g := Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F
    have hF' : ∀ s, algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (F' s) ∈ polynomialRingsDef_1098 g M := by
      intro s
      by_cases hs : s = i
      · subst hs
        simp only [F', Function.update_self]
        exact hF
      · simpa [F', Function.update_of_ne hs] using hgen (some (.inl (f s)))
    show algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (cardDef_72 F') ∈ polynomialRingsDef_1098 g M
    rw [← matrix_det_eq_lem_284]
    have h_eq_hyp_8270 : (Matrix.of fun a j : matrixDef_596 g =>
        matrixLinearDef_372 a (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (F' j))) =
        (Matrix.of fun a k : matrixDef_596 g => matrixLinearDef_372 a (wittSubspaceDef_198 M (f₀ k))) *
          Matrix.of fun k j : matrixDef_596 g => D k (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (F' j)) := by
      ext a j
      rw [Matrix.of_apply, hchain a _ (hF' j), Matrix.mul_apply]
      rfl
    rw [h_eq_hyp_8270, Matrix.det_mul]
    refine mul_mem ?_ (det_mem_of_matrix_lem_34 _ _ fun k j => h_submodule_mem_hyp_80 k _ (hF' j))
    rw [show (Matrix.of fun a k : matrixDef_596 g => matrixLinearDef_372 a (wittSubspaceDef_198 M (f₀ k))) =
      Matrix.of fun a k => matrixLinearDef_372 a (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixSumMatrixDef_10 M (f₀ k))) from rfl,
      matrix_det_eq_lem_284]
    exact hgen (some (.inr (.inl f₀)))
  rintro _ ⟨F, hF, rfl⟩
  exact hle hF

theorem matrix_linear_le_lem_2168 : IsWittSubspaceMemPred6 := by
  intro g M h x hx
  have hK : matrixLinearDef_302 g M ≤ polynomialRingsDef_1098 g M :=
    Subfield.closure_le.mpr (matrix_linear_subset_lem_30 h)
  have mvpoly_poly_coeff_eq_lem_106 : polynomialRingsDef_1098 g M ≤
      (Subfield.closure (Set.range fun o => wittSubspaceDef_970 g M (.inl o))).comap (coreArithmeticDef_1292 g) := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    change coreArithmeticDef_1292 g (polynomialRingsDef_1114 g M o) ∈ Subfield.closure (Set.range fun o => wittSubspaceDef_970 g M (.inl o))
    rw [polynomial_rings_eq_lem_5312]
    exact Subfield.subset_closure ⟨o, rfl⟩
  exact mvpoly_poly_coeff_eq_lem_106 (hK hx)

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
