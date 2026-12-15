module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Drop
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ConvexMeasureNs618

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem convex_measure_prop_of_prime_lem_48 {σ : Type} [Fintype σ] [DecidableEq σ] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} {B e : ℝ} (h : w.ConvexMeasureNs1088 ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.ConvexMeasureNs1088 ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem convex_measure_prop_of_prime_lem_24 {σ : Type} [Fintype σ] [DecidableEq σ] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.ConvexMeasureNs74 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.ConvexMeasureNs74 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem convex_measure_prop_of_prime_lem_52 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : CombinatoricsGraphNs232 L}
    {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {β : L ≃ₐ[ℚ] L} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureShapesNs ω S n a) (prop_fld_1970 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.ConvexMeasureNs74 ω S n a β p B e) : w.ConvexMeasureNs74 ω S n a' β q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : MatrixLinearNs1134 fun o (α : σ) => X (eq α) o := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.piCongrLeft (fun β => convexMeasureDef_696 w.D (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').tensor_liouville_eq_of_matrix_lem hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X β₁ o)) = fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X β₂ o) := by
    rintro _ _ rfl; rfl
  have e1 : ((fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X (eq α) o)) ∘ eq.symm) = fun β' o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X β' o) := by
    funext β'
    exact key _ _ (eq.apply_symm_apply β')
  rw [e1] at h1
  refine convex_measure_prop_of_prime_lem_48 h1 fun P hP => ?_
  funext β'
  simp [prop_fld_1970 P hP]

end ConvexMeasureNs618

end AnalyticZeroFree.Field.Quantitative
