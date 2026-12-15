module
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisNs408
public import Proofs.ArtinGalois.ArtinGaloisNs318AbsMem8
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.CoreArithmeticNs202.ArtinGaloisNs1418

open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1640 {w : CombinatoricsGraphNs232 L} {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) {sc : CoreArithmeticNs3364} {q : τ → ℕ} [∀ β, NeZero (q β)] {a : τ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ β, w.PolynomialRingsNs1196 sc (q β) (a β)) {R D ε : ℝ} (h : ArtinGaloisNs408 w (fun α => J (e α)) R D ε) :
    ArtinGaloisNs408 w J R D ε := by
  classical
  intro X hX
  have hX' : MatrixLinearNs1134 fun o (α : σ) => X (e α) o :=
    convex_measure_eq_lem_4042 hX (Equiv.piCongrLeft' (fun β => convexMeasureDef_696 w.D (q β)) e.symm)
  have h_eq_hyp_3608 : w.artinGaloisDef_958 J X = w.artinGaloisDef_958 (fun α => J (e α)) (fun α => X (e α)) := by
    have : w.W.IsDense := w.toExt.artin_galois_eq_lem_1964
    obtain ⟨h_det_hyp_82, hXI⟩ := (convex_measure_iff_lem_316 (E := X)).mp hX
    have prop_fld_860 := CombinatoricsGraphNs232.artin_galois_eq_lem_8628 w J X h_det_hyp_82
    obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hXI (x := fun β => w.mvpoly_poly_matrix_eq_lem_62 (J β) (X β))
      fun β => ⟨(prop_fld_860.1 β).2, (prop_fld_860.1 β).1⟩
    have mvpoly_poly_coeff_eq_lem_106 := core_arithmetic_eq_lem_23300 hK e.toEmbedding Finset.univ
      (u := fun β => w.mvpoly_poly_matrix_eq_lem_62 (J β) (X β)) fun i _ => hmem i
    rw [Finset.map_univ_equiv] at mvpoly_poly_coeff_eq_lem_106
    unfold CombinatoricsGraphNs232.artinGaloisDef_958
    exact mvpoly_poly_coeff_eq_lem_106
  rw [h_eq_hyp_3608, ← Fintype.card_congr e]
  exact h _ hX'

end ArtinDedekindLSeries.CoreArithmeticNs202.ArtinGaloisNs1418
