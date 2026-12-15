module
public import Proofs.ConvexMeasure.ConvexMeasureNs1448PolynomialRingsNs50
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.AnalyticZeroFreeFlatConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1156

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' CoreArithmeticNs3504 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]

theorem convex_measure_prop_lem_1090 {Γ Δ : Type} {A : towerBound → Γ} (f : Γ → Δ) {y : w.A.M.F} (h : ConvexMeasureConeNs2 (fun o => f (A o)) y) :
    ConvexMeasureConeNs2 A y := by
  intro g hg
  refine h g (funext fun o => ?_)
  have h2 : A (g.1.symm o) = A o := congrFun hg o
  show f (A (g.1.symm o)) = f (A o)
  rw [h2]

theorem convex_measure_eq_lem_1874 {τ τ₁ τ₀ : Type} [Fintype τ] [DecidableEq τ] [Fintype τ₁]
    [DecidableEq τ₁] [Fintype τ₀] [DecidableEq τ₀] (e : τ ≃ τ₁ ⊕ τ₀) {Γ : τ → Type} [∀ α, Fintype (Γ α)]
    (A : towerBound → ∀ α, Γ α) (hA : MatrixLinearNs1134 A) (u : τ → w.A.M.F)
    (hu : ∀ α, ConvexMeasureConeNs2 (fun o => A o α) (u α) ∧ (u α).integrable_integral_eq_of_tendsto_lem = 0) :
    core_arithmetic_prop_lem_1546 Finset.univ u =
      core_arithmetic_prop_lem_1546 Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210)
    ((convex_measure_iff_lem_316 (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨convex_measure_eq_lem_3976 (hu α).2, (hu α).1⟩)
  rw [h_step_hyp_13302.core_arithmetic_eq_lem_23568 e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact convex_measure_eq_lem_4132 h_step_hyp_13302 (u := u ∘ e.symm) (fun s => hmem _)

theorem convex_measure_prop_of_zmod_lem_14 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → ZmodLogZmodStruct w sc (q' α) (a α)) (Z : towerBound → ConvexMeasureNs1448.ArtinGaloisNs1492 N ch q q')
    (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1))
    (X' : ∀ k : σ × Fin N, towerBound → ZMod (q' k.1)) (hU : MatrixLinearNs1134 (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (hch : ∀ k (hk : k.1 ∈ ch) ω, X' k ω = (Z ω).1 ⟨k, hk⟩)
    (hoff : ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩) :
    (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toConvexMeasureNs1988)
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toConvexMeasureNs1988)).Y Z =
      core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k) := by
  have hc := ((convex_measure_iff_lem_316 (E := fun k ω => (X₁ k ω, E k ω, X' k ω))).1 hU).1
  have hX' : ∀ k, MatrixLinearNs1134 (X' k) := fun k => MatrixLinearNs1134.comp (MatrixLinearNs1134.comp (hc k) matrix_linear_eq_lem_9380) matrix_linear_eq_lem_9380
  have hX₁ : ∀ k, MatrixLinearNs1134 (X₁ k) := fun k => MatrixLinearNs1134.comp (hc k) matrix_linear_eq_lem_9628
  let e : σ × Fin N ≃ {k : σ × Fin N // k.1 ∈ ch} ⊕ {k : σ × Fin N // k.1 ∉ ch} :=
    (Equiv.sumCompl fun k : σ × Fin N => k.1 ∈ ch).symm
  have hsplit := convex_measure_eq_lem_1874 e (fun o k => (X₁ k o, E k o, X' k o)) hU
    (fun k => if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) (fun k => by
      by_cases h : k.1 ∈ ch
      · simp only [dif_pos h]
        exact ⟨convex_measure_prop_lem_1090 (fun t : ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) => t.2.2)
          ((ζ' k.1 h).toConvexMeasureNs1988.fix _ (hX' k)), (ζ' k.1 h).toConvexMeasureNs1988.mean _ (hX' k)⟩
      · simp only [dif_neg h]
        exact ⟨convex_measure_prop_lem_1090 (fun t : ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) => t.1)
          ((J k.1).fix _ (hX₁ k)), (J k.1).mean _ (hX₁ k)⟩)
  rw [hsplit]
  show core_arithmetic_prop_lem_1546 Finset.univ (fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toConvexMeasureNs1988.Y (fun o => (Z o).1 k)) ⊞₂
      core_arithmetic_prop_lem_1546 Finset.univ (fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toConvexMeasureNs1988.Y (fun o => (Z o).2 k)) = _
  congr 1
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_pos i.2]
    have hx : (fun o => (Z o).1 i) = X' i.1 := funext fun o => (hch i.1 i.2 o).symm
    rw [hx]
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_neg i.2]
    have hx : (fun o => (Z o).2 i) = X₁ i.1 := funext fun o => (hoff i.1 i.2 o).symm
    rw [hx]
    rfl

end ArtinDedekindLSeries.ConvexMeasureNs1156
