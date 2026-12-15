import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.PolynomialRings.MWittSubspaceNs304Part2
import Proofs.PolynomialRings.PolynomialRingsNs1360MvpolyPolySupp

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2554.PolynomialRingsNs1360
end MatrixLinearNs2554.PolynomialRingsNs1360
namespace CoreArithmeticNs1970.PolynomialRingsNs1360
open MatrixLinearNs2554 MatrixLinearNs2554.PolynomialRingsNs1360
variable [MatrixLinearNs16]
open MvPolynomial CoreArithmeticNs1970.M
open MatrixLinearNs2160 (ArtinGaloisNs1316)
open PolynomialRingsNs1172.C (matrixLinearDef_1116)
variable {M κ δ : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L] (fr : MvpolyPolyCoeffStruct60) (σ : PolynomialRingsNs1658 M κ δ) (b : Fin σ.s → K)

theorem polynomial_rings_eq_lem_2448 (P : ArtinGaloisNs1316 (κ + 1) K) : polynomialRingsDef_188 (map (algebraMap K L) P) = map (algebraMap K L) (polynomialRingsDef_188 P) := by
  rw [polynomialRingsDef_188, polynomialRingsDef_188, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) fun j => by simp))
theorem polynomial_rings_eq_lem_584 (P : ArtinGaloisNs1316 (κ + 1) K) : σ.π (algebraMap K L ∘ b) (map (algebraMap K L) P) = map (algebraMap K L) (σ.π b P) := by
  rw [PolynomialRingsNs1658.π, PolynomialRingsNs1658.π, idealSumDef, idealSumDef, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun j => by simp)))
include fr
theorem polynomial_rings_iff_lem_218 {N d : ℕ} (u : WittSubspaceNs304 N d → Fin σ.s) : matrixLinearDef_1116 ((algebraMap K L ∘ b) ∘ u) = map (algebraMap K L) (matrixLinearDef_1116 (b ∘ u)) :=
  (((fr K N d).1 _).2 L _).symm
theorem polynomial_rings_iff_lem_6 {P : ArtinGaloisNs1316 M K} {Q} (e : Q = map (algebraMap K L) P) : σ.IsSumExistsPred2 (algebraMap K L ∘ b) Q ↔ σ.IsSumExistsPred2 b P := by
  simp only [e, PolynomialRingsNs1658.IsSumExistsPred2, polynomial_rings_iff_lem_218 fr, polynomial_rings_eq_lem_2448, ← map_bind₁, polynomial_rings_iff_of_mvpoly_poly_lem_2]
theorem polynomial_rings_eq_lem_4016 (P : ArtinGaloisNs1316 M K) : bind₁ (σ.F (algebraMap K L ∘ b)) (map (algebraMap K L) P) = map (algebraMap K L) (bind₁ (σ.F b) P) := by
  rw [map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext fun i => polynomial_rings_iff_lem_218 fr σ b _)
theorem polynomial_rings_prop_lem_16 (h : σ.PolynomialRingsNs2228 (algebraMap K L ∘ b)) : σ.PolynomialRingsNs2228 b where
  one := (algebraMap K L).injective (h.one.trans (map_one _).symm)
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 := (mvpoly_poly_eq_of_irred_lem (L := L) (by rw [← polynomial_rings_eq_lem_2448, ← polynomial_rings_iff_lem_218 fr]; exact h.complex_analytic_eq_zero_of_mvpoly_poly_lem_12)).irreducible
  del := (polynomial_rings_iff_lem_6 fr σ b (map_X _ _).symm).not.1 h.del
  mvpolyPolySuppDef_10 j := polynomial_rings_iff_of_mvpoly_poly_lem_2 (L := L).1 (by simpa only [map_sub, map_mul, map_X, polynomial_rings_iff_lem_218 fr, polynomial_rings_eq_lem_2448] using h.mvpolyPolySuppDef_10 j)
  on := (polynomial_rings_iff_lem_6 fr σ b (by rw [← polynomial_rings_eq_lem_4016 fr, ← polynomial_rings_eq_lem_584, ← polynomial_rings_iff_lem_218 fr])).1 h.on
  eq i := (polynomial_rings_iff_lem_6 fr σ b (by rw [← polynomial_rings_eq_lem_4016 fr, map_sub (map _), map_mul (map _), map_mul (map _), map_X, map_X, ← polynomial_rings_eq_lem_584, ← polynomial_rings_eq_lem_584, ← polynomial_rings_iff_lem_218 fr, ← polynomial_rings_iff_lem_218 fr])).1 (h.eq i)
  off := (polynomial_rings_iff_lem_6 fr σ b (by rw [← polynomial_rings_eq_lem_4016 fr, map_mul (map _), map_X, ← polynomial_rings_eq_lem_584, ← polynomial_rings_iff_lem_218 fr])).not.1 h.off
  matrix_linear_eq_lem_3490 i := (polynomial_rings_iff_lem_6 fr σ b (by simp only [PolynomialRingsNs1658.LinearRecurrenceNs142, PolynomialRingsNs1658.F, map_sub, map_pow, map_sum, map_mul, map_X, polynomial_rings_iff_lem_218 fr])).1 (h.matrix_linear_eq_lem_3490 i)
theorem polynomial_rings_eq_lem_2166 : IsMvpolyPolyIdealExistsPred162 := fun M κ δ σ Ω _ _ β matrixLinearDef_184 => by
  have h := polynomial_rings_prop_lem_16 fr σ β (matrixLinearDef_184 (AlgebraicClosure Ω))
  have p := h.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.prime
  have f := fun N d u => ((fr Ω N d).1 u).1
  refine ⟨RingHom.ker (mvpolyPolyIdealDef_138 (polynomialRingsDef_188 (σ.H β)) fun i => polynomialRingsDef_188 (σ.A β i)), ⟨fun _ => hom, fun _ _ => polynomial_rings_iff_lem_276⟩, fun L _ _ => ?_,
    mvpoly_poly_eq_lem_638 p (fun z => σ.pos (Nat.le_zero.1 ?_)) (fun k => h.del ?_) h.mvpolyPolySuppDef_10,
    fun P => combinatorics_graph_exists_lem_4 p (f _ _ _) (fun _ => f _ _ _) (fun _ => f _ _ _) rfl (fun _ => rfl) rfl h.on h.eq h.off,
    fun i => (polynomial_rings_iff_lem_276 ((isHomogeneous_X_pow _ _).sub (.sum _ _ _ fun _ _ => (f _ _ _).mul (f _ _ _)))).2 (h.matrix_linear_eq_lem_3490 i)⟩
  · rw [polynomial_rings_eq_lem_2722, ← polynomial_rings_eq_lem_2448, ← polynomial_rings_iff_lem_218 fr]
    refine prime_eventually_lem (polynomial_rings_prop_lem_16 (L := AlgebraicClosure L) fr σ _ ?_).complex_analytic_eq_zero_of_mvpoly_poly_lem_12.prime
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact matrixLinearDef_184 _
  · exact (monomial_le_degreeOf 0 (mem_support_iff.2 (((((fr Ω κ σ.d).2.2.2 _).2.1 σ.μ σ.deg).trans h.one).trans_ne one_ne_zero))).trans_eq z
  · rwa [PolynomialRingsNs1658.IsSumExistsPred2, bind₁_X_right]

end CoreArithmeticNs1970.PolynomialRingsNs1360
