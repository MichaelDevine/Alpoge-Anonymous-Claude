module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart30
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp36
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618DisjointSum

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2862
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem artin_galois_mem_lem_214 (g : CoreArithmeticNs2422) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.CoreArithmeticNs2604 (g.sumDef_520 i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.absDef_114 i →
      ∀ i', (g.absDef_114 i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem
        (fun h' => Set.disjoint_left.mp (AnalyticZeroFree.ConvexMeasureNs130.disjoint_le_lem_14 g hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold CoreArithmeticNs2422.sumDef_520
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold CoreArithmeticNs2422.sumDef_520
    split_ifs
    · exact Finset.sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem artin_galois_eq_lem_5600 (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (AlgebraicNumbers : κ ⊕ Unit → ℕ) (hQ : ∀ γ, K.IsLogCardNeZeroPred2 (AlgebraicNumbers γ)) :
    K.IsArtinGaloisPropPred120 AlgebraicNumbers (CombinatoricsGraphNs232.artinGaloisDef_306 (Sum.inl : κ → κ ⊕ Unit) σ fun α => IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) := by
  classical
  have hP : (1 : ℝ) ≤ (artinGaloisDef_310 p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_step_hyp_9322 : (1 : ℝ) ≤ artinGaloisDef_1616 p := one_le_pow₀ hP
  have witt_subspace_eq_zero_lem_174 : ConvexMeasureNs1910 sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.CoreArithmeticNs2604 (0 : ℕ → ℝ → ℝ≥0) ∧
      ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
    ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
  refine ⟨fun i => ?_, hQ⟩
  rcases i with ⟨x, τ⟩
  simp only [CombinatoricsGraphNs232.artinGaloisDef_306]
  split_ifs with h
  · rcases x with α | u
    · rw [Sum.inl_injective.extend_apply]
      obtain ⟨-, ⟨hm, hb, hd, hz⟩, hle, -⟩ := log_exp_ne_zero_lem_4 g (K.iA α) h_step_hyp_9322
      exact ⟨⟨hm, hb, hd, fun m hm' => hz m (le_trans sc.core_arithmetic_le_lem_838 hm')⟩,
        artin_galois_mem_lem_214 g (K.prop_fld_1274 α), hle⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]
      exact witt_subspace_eq_zero_lem_174
  · exact witt_subspace_eq_zero_lem_174

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2862
