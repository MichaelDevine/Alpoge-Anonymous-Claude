module
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.ZMod.ZmodPrimeNnreal41
import Proofs.Measure.MeasureIntegralPrimeEq5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs4686
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def algHomFinsetOptionDef {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁) (aux_sym_5829 : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ aux_sym_5829)).image fun τ'' => (some (.inr j), τ'')

open Classical in
theorem eq_of_alg_hom_prime_lem_3 (hW : auxDef_5356) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) (aux_sym_5829 : L ≃ₐ[ℚ] L)
    (hb : ∀ α, AuxNs5949 n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hle : ∀ m μ, b (some (.inr j), aux_sym_5829) m μ ≤ b (none, aux_sym_5829) m μ) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_step_14430 : .inr j ∉ A₀) {t : ℝ} (ht : 0 ≤ t) :
    primeNnrealFinsetDef_4 p n b (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (algHomFinsetOptionDef A₀ j aux_sym_5829) t.toNNReal = integralAlgHomNnrealDef n b j aux_sym_5829 A₀ t := by
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := fun α m μ hμ => by
    by_contra h
    exact hμ (hs α m μ h)
  have h_step_42243 : ∀ α, Cone.aux_sym_127 p n (b α) = integralNnrealFinsetDef_3 n (b α) := by
    intro α
    unfold Cone.aux_sym_127 integralNnrealFinsetDef_3
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aux_sym_9833.eq_of_nnreal_lem_16 hW (hs α m), aux_sym_4249.AuxNs4096.integralPrimeNnrealDef_3, aux_sym_9833.integral_eq_of_prime_lem_3]
    refine aux_sym_9833.integral_eq_lem_28 fun μ hμ => ?_
    simp [hz α m μ hμ]
  have h_step_33196 : ∀ m, aux_sym_4249.AuxNs4096.integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p fun μ => b (none, aux_sym_5829) m μ - b (some (.inr j), aux_sym_5829) m μ)
      (aux_sym_9833.aux_sym_23 p fun μ => min t.toNNReal μ.toNNReal) =
      ∫ μ in Set.Ioi (0 : ℝ), ((b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ) * min t μ / μ := by
    intro m
    rw [aux_sym_4249.AuxNs4096.integralPrimeNnrealDef, aux_sym_9833.integral_eq_of_prime_lem_3, aux_sym_9833.integral_eq_lem_28]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ0 => ?_
      by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
      · simp only [aux_sym_9833.aux_sym_23, hW.1 p, Set.indicator_of_mem hμ]
        rw [NNReal.coe_sub (hle m μ), NNReal.coe_min, Real.coe_toNNReal _ ht,
          Real.coe_toNNReal _ (Set.mem_Ioi.1 hμ0).le]
      · simp [hz _ m μ hμ, aux_sym_9833.aux_sym_23, hW.1 p, Set.indicator_of_notMem hμ]
    · intro μ hμ
      simp [aux_sym_9833.aux_sym_23, hW.1 p, Set.indicator_of_notMem hμ]
  have hA : ∑ α ∈ algHomFinsetOptionDef A₀ j aux_sym_5829, Cone.aux_sym_127 p n (b α) =
      ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, integralNnrealFinsetDef_3 n (b (some γ, τ')) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ aux_sym_5829), integralNnrealFinsetDef_3 n (b (some (.inr j), τ'')) := by
    unfold algHomFinsetOptionDef
    rw [Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_image, Finset.sum_image]
      · congr 1
        · exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun τ _ => h_step_42243 _
        · exact Finset.sum_congr rfl fun τ _ => h_step_42243 _
      all_goals
        intro x _ y _ h
        simpa using h
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_product, Finset.mem_image] at h1 h2
      obtain ⟨⟨γ, h_step_21451, hγ⟩, -⟩ := h1
      obtain ⟨τ'', -, h⟩ := h2
      subst h
      simp only [Option.some.injEq] at hγ
      subst hγ
      exact h_step_14430 h_step_21451
  have hsplit : ∑ τ' : L ≃ₐ[ℚ] L, integralNnrealFinsetDef_3 n (b (some (.inr j), τ')) =
      integralNnrealFinsetDef_3 n (b (some (.inr j), aux_sym_5829)) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ aux_sym_5829), integralNnrealFinsetDef_3 n (b (some (.inr j), τ'')) := by
    have hf : Finset.univ.filter (· ≠ aux_sym_5829) = Finset.univ.erase aux_sym_5829 := by
      ext
      simp
    rw [hf]
    exact (Finset.add_sum_erase _ (fun τ => integralNnrealFinsetDef_3 n (b (some (.inr j), τ))) (Finset.mem_univ aux_sym_5829)).symm
  unfold primeNnrealFinsetDef_4 integralAlgHomNnrealDef
  rw [Real.coe_toNNReal _ ht, hA, h_step_42243, hsplit]
  rw [Finset.sum_congr rfl fun m _ => h_step_33196 m]
  ring

end aux_sym_9833.Field.AuxNs305.AuxNs4686
