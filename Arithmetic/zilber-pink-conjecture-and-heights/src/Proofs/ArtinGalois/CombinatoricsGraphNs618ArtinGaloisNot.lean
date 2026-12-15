module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs806
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_not_lem_24 {g : CoreArithmeticNs2422} {i j : ℕ} (h : i < j) {μ : ℝ} (hi : μ ∈ g.absDef_114 i)
    (hj : μ ∈ g.absDef_114 j) : False := by
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hi hj
  have hij : (i : ℝ) + 1 ≤ j := by
    have := Nat.succ_le_of_lt h
    exact_mod_cast this
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hij g.val_fld_6058.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.val_fld_5168.le
  linarith [hi.2, hj.1]

private theorem artin_galois_prop_lem_1196 {g : CoreArithmeticNs2422} (T : ℝ) {a : ℕ → ℝ → ℝ≥0} (h : g.CoreArithmeticNs2604 a) :
    (coreArithmeticDef_1476 g T).CoreArithmeticNs2604 a := by
  obtain ⟨h1, h2⟩ := h
  have hz : ∀ m μ i, g.K ≤ i → μ ∈ g.absDef_114 i → a m μ = 0 := by
    intro m μ i hi hμ
    refine h2 m μ fun j hj h_log_height_le_hyp_6 => ?_
    exact artin_galois_not_lem_24 (lt_of_lt_of_le hj hi) h_log_height_le_hyp_6 hμ
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i ?_⟩
  · by_cases hK : i < g.K
    · exact h1 m i hK μ hμ μ' hμ'
    · rw [hz m μ i (not_lt.mp hK) hμ, hz m μ' i (not_lt.mp hK) hμ']
  · exact lt_of_lt_of_le hi (Nat.le_add_right _ _)

theorem artin_galois_le_lem_1476 (g : CoreArithmeticNs2422) (T : ℝ) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (hn : 1 ≤ n) (κ : Type) (Ps : Finset (CoreArithmeticNs226 L))
    (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (h_eq_hyp_5212 : ∀ α i, (S α).f i ≤ n)
    (hbelow : ∀ α i, iA α ≤ i → (S α).f i = 0) (i : ArtinGaloisStruct538 κ Ps n × (L ≃ₐ[ℚ] L)) :
    ConvexMeasureNs1910 n (absDef_386 g σ n iA artinGaloisDef_970 S i) ∧ (coreArithmeticDef_1476 g T).CoreArithmeticNs2604 (absDef_386 g σ n iA artinGaloisDef_970 S i) ∧
      ∀ m μ, absDef_386 g σ n iA artinGaloisDef_970 S i m μ ≤ 1 := by
  have hgen : ∀ PolynomialRingsNs1658 : WittSubspaceNs8 g, (∀ k, PolynomialRingsNs1658.f k ≤ n) →
      ConvexMeasureNs1910 n PolynomialRingsNs1658.convex_measure_eq_lem_2594 ∧ (coreArithmeticDef_1476 g T).CoreArithmeticNs2604 PolynomialRingsNs1658.convex_measure_eq_lem_2594 ∧ ∀ m μ, PolynomialRingsNs1658.convex_measure_eq_lem_2594 m μ ≤ 1 :=
    fun PolynomialRingsNs1658 h => ⟨PolynomialRingsNs1658.measurable_lt_lem_22 h, artin_galois_prop_lem_1196 T PolynomialRingsNs1658.convex_measure_le_lem_3280, PolynomialRingsNs1658.convex_measure_le_lem_1214⟩
  obtain ⟨γ, τ'⟩ := i
  cases γ with
  | inl α =>
    simp only [absDef_386]
    refine hgen _ fun k => ?_
    simp only [artinGaloisDef_316, CoreArithmeticNs2422.convexMeasureDef_346]
    have h1 := h_eq_hyp_5212 α k
    rcases Nat.lt_or_ge k (iA α) with hk | hk
    · split_ifs <;> omega
    · have h2 := hbelow α k hk
      split_ifs <;> omega
  | inr x =>
    by_cases hσ : σ = 1
    · simp only [absDef_386, if_pos hσ]
      refine ⟨⟨fun _ => ?_, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
      exact measurable_const
    · simp only [absDef_386, if_neg hσ]
      refine hgen _ fun k => ?_
      obtain ⟨h1, h2, h3⟩ := artin_galois_eq_zero_lem_286 g hσ n (iA x.2.1) (artinGaloisDef_970 x.2.1) (logDef_60 g (iA x.2.1) (artinGaloisDef_310 x.1.1))
        (S x.2.1) (h_eq_hyp_5212 x.2.1) (x.2.2.1 + 1) k
      by_cases e1 : τ' = σ
      · rw [e1]; exact h1
      · by_cases e2 : τ' = 1
        · rw [e2]; exact h2.trans hn
        · rw [h3 τ' e2 e1]; exact Nat.zero_le n

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs806
