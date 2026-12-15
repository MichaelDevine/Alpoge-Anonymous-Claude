import Proofs.ConvexMeasure.AMatrixLinearNs1734

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open DynamicalSetting
def MatrixLinearNs1444 {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → ArtinGaloisNs2926 d) (z : ∀ i, (C i).κ → Ω) : Set (CoreArithmeticNs226 (Σ i, (C i).κ)) :=
  {P | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
def CoreArithmeticNs2252 {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → ArtinGaloisNs2926 d) (n : ℕ) (z : ∀ i, (C i).κ → Ω) (i : I) : (C i).κ → Ω := (fun w k => aeval w ((C i).F k))^[n] (z i)
def WeightedHomogProdStruct : Prop := ∀ (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → ArtinGaloisNs2926 d) (o : ∀ i, (C i).κ) (g : CoreArithmeticNs226 (Σ i, (C i).κ)), ∃ (g' : CoreArithmeticNs226 (Σ i, (C i).κ)) (m : I → ℕ),
  g'.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m ∧ ∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i (o i) ≠ 0) →
    aeval (fun k : Σ i, (C i).κ => z k.1 k.2) g' = aeval (fun k : Σ i, (C i).κ => z k.1 k.2 / z k.1 (o k.1)) g * ∏ i, z i (o i) ^ m i
def IsWittSubspaceIffPred2 : Prop := IsConvexMeasureNeZeroPred fun A I Ω _ _ _ _ C y => (∀ (I' : Type) [Fintype I'] (f : I' → I), ConvexMeasurePermNs A C y → ConvexMeasurePermNs A (C ∘ f) fun i => y (f i)) ∧
  (∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i ≠ 0) → MatrixLinearNs1444 C z = MatrixLinearNs1444 C y → ConvexMeasurePermNs A C y → ConvexMeasurePermNs A C z) ∧ (∀ i, ConvexMeasurePermNs A C y ↔ ConvexMeasurePermNs A C (Function.update y i (CoreArithmeticNs2252 C 1 y i))) ∧
  ∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (ConvexMeasurePermNs A C y ↔ ∀ i, (C i).CoreArithmeticNs228 (x i))
def IsWittSubspaceMemPred4 : Prop := IsConvexMeasureNeZeroPred fun A I _ _ _ _ _ C y => let CoreArithmeticNs3798 := fun S : Set I => ConvexMeasurePermNs A (fun i : S => C i) fun i => y i; let R := fun S : Set I => ⋃ i ∈ S, ArtinGaloisNs3042.linear_recurrence_le_lem (y i)
  ∀ S T, CoreArithmeticNs3798 S → CoreArithmeticNs3798 T → (WittSubspaceNs1056 (R (S ∩ T)) (R S) ∨ ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (R (S ∪ T)) = ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (R S) + ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (R T)) → CoreArithmeticNs3798 (S ∪ T)
def IsWittSubspaceEqPred936 : Prop := IsConvexMeasureNeZeroPred fun A _ _ _ _ _ _ C y => ∀ n > 0, MatrixLinearNs1444 C (CoreArithmeticNs2252 C n y) = MatrixLinearNs1444 C y → ConvexMeasurePermNs A C y
def IsWittSubspaceNeZeroPred42 : Prop := IsConvexMeasureNeZeroPred fun A I Ω _ _ _ _ C y => ∀ (S : Set I) (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, MatrixLinearNs1444 C (CoreArithmeticNs2252 C (a + n) y) = MatrixLinearNs1444 C z) →
  WittSubspaceNs1056 (⋃ i ∈ S, ArtinGaloisNs3042.linear_recurrence_le_lem (z i)) (⋃ i, ArtinGaloisNs3042.linear_recurrence_le_lem (z i)) → (ConvexMeasurePermNs A (fun i : S => C i) fun i => y i) → ConvexMeasurePermNs A C y
theorem witt_subspace_eq_lem_2722 (a : IsWittSubspaceIffPred2) (b : IsWittSubspaceMemPred4) (c : IsWittSubspaceEqPred936) (e : IsWittSubspaceNeZeroPred42) : IsConvexMeasureNeZeroPred2 := fun A I Ω _ _ _ d C y h k =>
  have a := a A I Ω d C y h k
  ⟨a.1, a.2.1, a.2.2.1, fun S T s t u => b A I Ω d C y h k S T s t (.inl u), fun S T s t u => b A I Ω d C y h k S T s t (.inr u), a.2.2.2,
    c A I Ω d C y h k, e A I Ω d C y h k⟩
def WittSubspaceStruct140 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (j : k →+* ℂ) N d (f : PolynomialRingsNs582 k N d) Y, SchemesCurvesPointsNs Y → ∃ (f' : PolynomialRingsNs582 ℂ N d) (Y' : Set (Fin (N + 1) → ℂ)),
  (∀ x, f'.matrix_linear_exists_lem_20 (j ∘ x) = j ∘ f.matrix_linear_exists_lem_20 x) ∧ SchemesCurvesPointsNs Y' ∧ (∀ P, IsMvpolyPolyEqZeroPred34 P Y → IsMvpolyPolyEqZeroPred34 ((j ∘ ·) '' P) Y') ∧ (IsMvpolyPolyEqZeroPred34 f'.IsAbsExistsPred370 Y' → IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y)
def IsWittSubspaceEqPred426 : Prop := WittSubspaceStruct140 → IsMatrixLinearEqPred862
end PolynomialRingsNs2250.A
