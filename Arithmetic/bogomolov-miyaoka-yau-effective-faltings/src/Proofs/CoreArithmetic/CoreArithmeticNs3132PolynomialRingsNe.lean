module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188
import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
  Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

variable {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ}

omit [NumberField k] in
theorem polynomial_rings_ne_zero_lem_36 {D : V.SchemesCurvesNs8} {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1)
    (hf : D.IsSchemesCurvesMemPred18 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

theorem core_arithmetic_mem_lem_548 {A : V.SchemesCurvesNs8} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.IsCoreArithmeticNeZeroPred6 m σ) (𝒜 : V.MatrixLinearNs52 q s) {i : Fin (q + 1)} {a : V.K}
    (ha : A.IsSchemesCurvesMemPred18 (𝒜.U i) a) (O : ValuationSubring V.K)
    (hO : SchemesCurvesSchemeNs O (𝒜.t i)) (l : Fin (V.dim + 1)) : σ l * a ^ m ∈ O := by
  refine hO.schemes_curves_mem_lem_328 (((𝒜.mvpolyPolyDef_1202 i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.schemes_curves_ne_zero_lem_142 x
  have hsplit : σ l * a ^ m = σ l * A.eqn x ^ m * (a / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (localRing x).mul_mem (hA.2.2.1 l x) ((localRing x).pow_mem (ha x hx).2.1 m)

theorem core_arithmetic_eq_lem_8408 {A : V.SchemesCurvesNs8} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.IsCoreArithmeticNeZeroPred6 m σ) : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 := by
  exact hA.2.2.2.restrictScalars (algebraMap ℚ k).injective

end Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
