module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly616
public import Proofs.MatrixLinear.GeneratedCotangentPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial GeneratedCotangent

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def matrixLinearDef_1216 {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) : Derivation k K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c y := by
    rw [Algebra.smul_def, Derivation.leibniz, schemes_curves_eq_zero_lem_48, smul_zero, add_zero, smul_eq_mul,
      RingHom.id_apply, Algebra.smul_def]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem matrix_linear_prop_lem_1504 {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) (y : K) :
    matrixLinearDef_1216 (k := k) δ y = δ y := rfl

theorem PolynomialRingsNs1216.submodule_eq_lem_70 (ω : PolynomialRingsNs1216 ρ) (mvpoly_poly_submodule_exists_lem_6 : ω.IsMvpolyPolySumExistsPred) (Z : PolynomialRingsNs116 k r) (IsConvexMeasureExistsPred82 : ω.IsAbelianHeightsEqZeroPred8 Z.o Z.ξ) :
    Submodule.span Z.K (Set.range fun a i => Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (Z.D i)) = ⊤ := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr coeff_ne_zero_of_val_lem)
  set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ w, f w = ∑ i, v i * w i := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
    intro u
    simp
  have sumDef_264 : ∀ a, Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (∑ i, v i • Z.D i) = 0 := by
    intro a
    have h : Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (∑ i, v i • Z.D i) = f (fun i => Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (Z.D i)) := by
      rw [hf]
      simp only [PolynomialRingsNs116.sum_eq_lem_32, hδ, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h]
    exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
  have h_step_hyp_14332 := mvpoly_poly_submodule_exists_lem_6 Z.K Z.o Z.ξ IsConvexMeasureExistsPred82 (matrixLinearDef_1216 (∑ i, v i • Z.D i)) fun a => sumDef_264 a
  have prop_fld_1244 : ∑ i, v i • Z.D i = 0 :=
    matrix_linear_eq_zero_lem_780 Z.ξ Z.adjoin _ fun l => h_step_hyp_14332 l
  have abs_sum_le_lem_246 : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v prop_fld_1244
  exact core_arithmetic_eq_zero_lem_46 (LinearMap.ext fun w => by simp [hf, abs_sum_le_lem_246])

theorem PolynomialRingsNs1216.matrix_linear_eq_lem_1958 (ω : PolynomialRingsNs1216 ρ) (polynomial_rings_eq_lem_148 : ω.Closed2) (Z : PolynomialRingsNs116 k r) (IsConvexMeasureExistsPred82 : ω.IsAbelianHeightsEqZeroPred8 Z.o Z.ξ)
    (a : Fin ω.g) (δ δ' : Derivation ℚ Z.K Z.K) :
    δ (Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a δ') - δ' (Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a δ) = Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a ⁅δ, δ'⁆ := by
  have h := polynomial_rings_eq_lem_148 Z.K Z.o Z.ξ IsConvexMeasureExistsPred82 a (matrixLinearDef_1216 δ) (matrixLinearDef_1216 δ')
  simpa [PolynomialRingsNs1216.value_2, PolynomialRingsNs116.sum_eq_lem_32, Derivation.commutator_apply] using h

end Corollaries.LogCotangent
