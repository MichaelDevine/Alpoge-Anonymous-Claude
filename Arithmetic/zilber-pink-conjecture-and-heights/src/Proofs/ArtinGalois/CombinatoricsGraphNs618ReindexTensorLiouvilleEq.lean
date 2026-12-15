module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Drop
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ReindexTensorLiouvilleEq
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.tensor_liouville_eq_of_matrix_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : ConvexMeasureShapesNs ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {β : L ≃ₐ[ℚ] L} {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : w.ConvexMeasureNs74 ω S n a β (fun α => q' (eqv α)) B e) :
    w.ConvexMeasureNs74 ω S n (fun P => a P ∘ eqv.symm) β q' B e := by
  intro X hX
  have hX' : MatrixLinearNs1134 fun o α => X (eqv α) o := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.piCongrLeft (fun α => convexMeasureDef_696 w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').tensor_liouville_eq_of_matrix_lem hst eqv
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α₁ o)) = fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α₂ o) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X (eqv α) o)) ∘ eqv.symm) = fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o) := by
    funext α
    exact key _ _ (eqv.apply_symm_apply α)
  rw [h2] at h1
  exact h1

theorem artin_galois_eq_lem_1054 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n Q : ℕ} (h : w.ArtinGaloisNs1154 ω S n fun _ : Unit => Q)
    (ι : Type) : w.ArtinGaloisNs1154 ω S n fun _ : ι => Q := by
  exact fun _ => h ()

theorem convex_measure_eq_lem_1016 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : w.ArtinGaloisNs1154 ω S n fun _ : Unit => q₀)
    (h₁ : w.ArtinGaloisNs1154 ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    w.ArtinGaloisNs1154 ω S n fun _ : Unit => Q := by
  intro _
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hq₀.trans_le hlo
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hQ (by exact_mod_cast hhi))
    (Nat.cast_nonneg _)) (h₁ ()).1, fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

theorem artin_galois_prop_lem_1940 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {q : σ → ℕ} {q' : σ' → ℕ} (h : w.ArtinGaloisNs1154 ω S n q) (h' : w.ArtinGaloisNs1154 ω S n q') : w.ArtinGaloisNs1154 ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

end AnalyticZeroFree.Field.Quantitative
