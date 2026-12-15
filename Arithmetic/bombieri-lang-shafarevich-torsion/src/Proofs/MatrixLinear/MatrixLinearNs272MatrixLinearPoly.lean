import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs272MatrixLinear1056

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272

open MvPowerSeries AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1864 AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

noncomputable section

theorem matrix_linear_prop_of_poly_inj_lem {l : ℂ} (Λ : AbelianHeightsNs22 l) (J : Finset (Fin 4)) (N w : ℕ) {m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (Φ : ι → MatrixLinearNs2040 →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ x (c : ℂ) q, Φ x (c • q) = c • Φ x q)
    (h_mem_hyp_2010 : ∀ x, ∀ i ∈ J, Φ x (artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) = 0)
    (μ : κ → Fin m →₀ ℕ) (hμ : Function.Injective μ) (IsArtinGaloisLtPred98 : Fin m → ℕ)
    (h_step_hyp_60608 : ∀ ν, Finsupp.weight IsArtinGaloisLtPred98 (μ ν) < w)
    (h_step_hyp_58940 : ∀ t : ι → MvPowerSeries (Fin m) ℂ, ∃ q ∈ towerBound J N, ∀ x, t x - Φ x q ∈ CoreArithmeticNs2044 IsArtinGaloisLtPred98 w) :
    Fintype.card ι * Fintype.card κ ≤ (N + 1) ^ J.card := by
  classical
  let Ψ : MatrixLinearNs2040 →ₗ[ℂ] (ι × κ → ℂ) :=
    { toFun := fun q p => coeff (μ p.2) (Φ p.1 q)
      map_add' := fun a b => by
        funext p
        simp [map_add]
      map_smul' := fun c q => by
        funext p
        simp [hΦ] }
  have hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i))) = 0 := by
    intro q i hi
    funext p
    show coeff (μ p.2) (Φ p.1 _) = 0
    rw [map_mul, h_mem_hyp_2010 p.1 i hi, mul_zero, map_zero]
  have h_submodule_mem_hyp_12 : ∀ q ∈ towerBound J N, Ψ q ∈ Submodule.span ℂ (Set.range fun n => Ψ (zmodZmodDef J N n)) := by
    intro q hq
    have hle : Submodule.map Ψ (towerBound J N) ≤ Submodule.span ℂ (Set.range fun n => Ψ (zmodZmodDef J N n)) := by
      rw [towerBound, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, b, h, rfl⟩, rfl⟩
      exact reduce Λ J N Ψ hΨ a b h
    exact hle (Submodule.mem_map_of_mem hq)
  have htop : Submodule.span ℂ (Set.range fun n => Ψ (zmodZmodDef J N n)) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨q, hq, hqt⟩ := h_step_hyp_58940 fun x => ∑ ν, v (x, ν) • monomial (μ ν) (1 : ℂ)
    have core_arithmetic_eq_lem_15176 : Ψ q = v := by
      funext p
      obtain ⟨x, h_lt_hyp_206⟩ := p
      have h1 := hqt x (μ h_lt_hyp_206) (h_step_hyp_60608 h_lt_hyp_206)
      rw [map_sub, sub_eq_zero] at h1
      show coeff (μ h_lt_hyp_206) (Φ x q) = v (x, h_lt_hyp_206)
      rw [← h1, map_sum, Finset.sum_eq_single h_lt_hyp_206]
      · rw [coeff_smul, coeff_monomial_same, mul_one]
      · intro ν _ hν
        rw [coeff_smul, coeff_monomial, if_neg (fun h => hν (hμ h).symm), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← core_arithmetic_eq_lem_15176]
    exact h_submodule_mem_hyp_12 q hq
  have := finrank_submodule_card_le_lem J N Ψ
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at this
  exact this

variable {l : ℂ} (Λ : AbelianHeightsNs22 l) {m : ℕ}

def IsMatrixLinearPropPred (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
    (N : ℕ) (IsArtinGaloisLtPred98 : Fin m → ℕ) (W : ℕ) (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) : Prop :=
  ∃ q ∈ towerBound J N, ∀ γ ∈ Γ, t γ - MatrixLinearNs1182 Λ u (p1 + γ) q ∈ CoreArithmeticNs2044 IsArtinGaloisLtPred98 W

section CoreArithmeticNs3170

variable (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
  (N : ℕ) (IsArtinGaloisLtPred98 : Fin m → ℕ) (W : ℕ)

theorem matrix_linear_prop_lem_166 (t1 t2 : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h1 : IsMatrixLinearPropPred Λ u p1 Γ J N IsArtinGaloisLtPred98 W t1) (h2 : IsMatrixLinearPropPred Λ u p1 Γ J N IsArtinGaloisLtPred98 W t2) :
    IsMatrixLinearPropPred Λ u p1 Γ J N IsArtinGaloisLtPred98 W (t1 + t2) := by
  obtain ⟨witt_subspace_eq_lem_336, polynomial_rings_eq_lem_774, e1⟩ := h1
  obtain ⟨core_arithmetic_exists_lem_182, norm_le_lem_540, e2⟩ := h2
  refine ⟨witt_subspace_eq_lem_336 + core_arithmetic_exists_lem_182, Submodule.add_mem _ polynomial_rings_eq_lem_774 norm_le_lem_540, fun γ hγ => ?_⟩
  rw [Pi.add_apply, map_add, show ∀ a b c d : MvPowerSeries (Fin m) ℂ,
    a + b - (c + d) = (a - c) + (b - d) from fun a b c d => by ring]
  exact Ideal.add_mem _ (e1 γ hγ) (e2 γ hγ)

theorem submodule_sum_mem_lem : IsMatrixLinearPropPred Λ u p1 Γ J N IsArtinGaloisLtPred98 W 0 :=
  ⟨0, Submodule.zero_mem _, fun γ _ => by rw [map_zero, sub_zero]; exact Submodule.zero_mem _⟩

theorem sum_mem_lem_1674 {α : Type} (s : Finset α) (t : α → (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : ∀ a ∈ s, IsMatrixLinearPropPred Λ u p1 Γ J N IsArtinGaloisLtPred98 W (t a)) : IsMatrixLinearPropPred Λ u p1 Γ J N IsArtinGaloisLtPred98 W (∑ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using submodule_sum_mem_lem Λ u p1 Γ J N IsArtinGaloisLtPred98 W
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact matrix_linear_prop_lem_166 Λ u p1 Γ J N IsArtinGaloisLtPred98 W _ _ (h x (Finset.mem_insert_self x s))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem matrix_linear_prop_lem_86 (t t' : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : IsMatrixLinearPropPred Λ u p1 Γ J N IsArtinGaloisLtPred98 W t') (he : ∀ γ ∈ Γ, t γ = t' γ) : IsMatrixLinearPropPred Λ u p1 Γ J N IsArtinGaloisLtPred98 W t := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨q, hq, fun γ hγ => by rw [he γ hγ]; exact e γ hγ⟩

end CoreArithmeticNs3170

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272

