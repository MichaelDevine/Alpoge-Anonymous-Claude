module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart15
public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisExists
public import Proofs.ArtinGalois.ArtinGaloisNs382PrimePrime16
public import Proofs.ArtinGalois.ArtinGaloisNs382ArtinGaloisLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem ArtinGaloisNs3200.split {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.ArtinGaloisNs1154 ω S n q) (hq' : w.ArtinGaloisNs1154 ω S n q') (h_step_hyp_62604 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_eq_hyp_6070 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2) (h : ArtinGaloisNs3200 w ω S n a q B e) :
    ArtinGaloisNs3200 w ω S n (fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ)
        (fun α j μ => a P (α, i.2) j μ - θ) i.1) (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.ArtinGaloisNs846 ω := hreg.2.1
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    have h0 : (0 : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := Nat.cast_nonneg _
    linarith
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, h_eq_hyp_4346, h_step_hyp_47868, h_step_hyp_5958, hXI, hIX⟩ := MatrixLinearNs30.disjoint_exists_lem_26 (D := w.D) q q'
  have h_step_hyp_21332 : MatrixLinearNs1134 Z := (convex_measure_iff_lem_102.1 h_eq_hyp_4346).1
  have h_det_hyp_82 : MatrixLinearNs1134 X' := (convex_measure_iff_lem_102.1 h_eq_hyp_4346).2.1
  have hst' := ArtinGaloisNs382.artin_galois_prop_of_prime_card_lem_16 ha hσ θ
  refine ArtinGaloisNs1474.artin_galois_prop_of_prime_lem_16 hst' hω (X := fun γ o => MatrixLinearNs30.absDef_132 Z X' γ o) (MatrixLinearNs30.convex_measure_eq_lem_4756 h_eq_hyp_4346) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, h_sum_hyp_138, h_mem_hyp_2154⟩ :=
    h (fun α o => coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Z o α) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o α))) (MatrixLinearNs30.convex_measure_eq_lem_4724 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) h_eq_hyp_4346)
  have h_mem_hyp_2262 := MatrixLinearNs30.log_card_le_lem_30 h_step_hyp_21332 hS0.le (fun α => (hq α).1) hcard
  have h_cont_hyp_184 := MatrixLinearNs30.log_card_le_lem_30 h_det_hyp_82 hS0.le (fun α => (hq' α).1) hcard
  have h_prod_mem_hyp_26 : H (IsPrimeLePred116 I) ≤ S ^ 2 := (log_card_sum_le_lem_82 h_step_hyp_21332.1 h_step_hyp_5958).trans h_mem_hyp_2262.1
  have h_step_hyp_61202 : H (IsPrimeLePred116 I') ≤ S ^ 2 := (log_card_sum_le_lem_82 h_det_hyp_82.1 hIX).trans h_cont_hyp_184.1
  obtain ⟨y, hy, h_step_hyp_56812⟩ := w.artin_galois_exists_lem_558 hreg hy₀ hB h_step_hyp_21332.1 h_det_hyp_82.1 h_mem_hyp_2262.1 h_cont_hyp_184.1 h_prod_mem_hyp_26 h_step_hyp_61202 hθ hTS.le
  have key := fun P (hP : P ∈ ω.S) =>
    ArtinGaloisNs382.artin_galois_prop_of_prime_card_lem_4 hreg ha hσ hq hq' h_step_hyp_62604 h_eq_hyp_6070 hθ hTS hd h_eq_hyp_4346 h_step_hyp_47868 h_step_hyp_5958 hXI hIX h_mem_hyp_2154 y hP
  choose! E hE polynomial_rings_eq_lem_148 using key
  refine w.convex_measure_prop_of_prime_sum_lem_2 hreg
    (ArtinGaloisNs382.artin_galois_prop_of_prime_card_lem_10 hreg ha hσ θ hq hq' h_step_hyp_62604 h_eq_hyp_6070 h_eq_hyp_4346) hy le_rfl E hE hf₀
    (by linarith) h_sum_hyp_138 ?_
  exact ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_step_hyp_56812 le_rfl fun P hP hg => polynomial_rings_eq_lem_148 P hP hg


end ArtinDedekindLSeries.ArtinGaloisNs38
