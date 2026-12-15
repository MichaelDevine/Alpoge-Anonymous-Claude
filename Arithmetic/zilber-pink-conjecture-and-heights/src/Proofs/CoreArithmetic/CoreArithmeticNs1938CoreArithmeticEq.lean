import Mathlib
import Proofs.PolynomialRings.BProd94

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.B.CoreArithmeticNs1938

open scoped NNReal ENNReal
open TensorLiouvilleNs66.B

theorem core_arithmetic_eq_lem_14062 {Λ X : Type} [Fintype Λ] [Fintype X] (lam : Λ → ℂ) (x : X → ℂ)
    (γ : Λ →₀ ℕ) (β : X →₀ ℕ) :
    prodDef_94 (Sum.elim lam x) (polynomialRingsDef_500 γ β) = prodDef_94 lam γ * prodDef_94 x β := by
  simp only [prodDef_94, polynomialRingsDef_500, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem norm_le_lem_1030 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (y : σ → ℂ)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖prodDef_94 y α‖ ≤ (wt ρ α).toReal := by
  rw [prodDef_94, norm_prod, wt, ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _

theorem coeff_eq_of_norm_lem {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ)
    (hf : coeffNormSumDef_2 ρ f < ⊤) (y : σ → ℂ) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) :
    Summable (fun α : σ →₀ ℕ => MvPowerSeries.coeff α f • prodDef_94 y α) := by
  have hs : Summable (fun α : σ →₀ ℕ =>
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal) :=
    ENNReal.summable_toReal hf.ne
  refine Summable.of_norm_bounded hs fun α => ?_
  rw [norm_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left (norm_le_lem_1030 ρ y hy α) (norm_nonneg _)

theorem prime_spectrum_ideal_norm_exists_of_galois_lem_2 : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_step_hyp_25870 : Λ → ℝ≥0) (h_step_hyp_15456 : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), coeffNormSumDef_2 (Sum.elim h_step_hyp_25870 h_step_hyp_15456) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (h_step_hyp_25870 i : ℝ)) → (∀ i, ‖x i‖ ≤ (h_step_hyp_15456 i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * prodDef_94 x β) (ev f (Sum.elim lam x)) := by
  intro Λ X _ _ h_step_hyp_25870 h_step_hyp_15456 f hf lam x val_fld_4140 hx
  have hy : ∀ i, ‖Sum.elim lam x i‖ ≤ ((Sum.elim h_step_hyp_25870 h_step_hyp_15456 i : ℝ≥0) : ℝ) := by
    intro i
    cases i with
    | inl i => exact val_fld_4140 i
    | inr i => exact hx i
  have hsum := coeff_eq_of_norm_lem (Sum.elim h_step_hyp_25870 h_step_hyp_15456) f hf (Sum.elim lam x) hy
  set g : (Λ ⊕ X →₀ ℕ) → ℂ :=
    fun α => MvPowerSeries.coeff α f • prodDef_94 (Sum.elim lam x) α with hg
  let E : (X →₀ ℕ) × (Λ →₀ ℕ) ≃ (Λ ⊕ X →₀ ℕ) :=
    (Equiv.prodComm (X →₀ ℕ) (Λ →₀ ℕ)).trans
      (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).symm
  have hE : ∀ p : (X →₀ ℕ) × (Λ →₀ ℕ), E p = polynomialRingsDef_500 p.2 p.1 := fun p => rfl
  have hG : HasSum (g ∘ E) (ev f (Sum.elim lam x)) := by
    rw [E.hasSum_iff]
    exact hsum.hasSum
  have h_step_hyp_26934 : ∀ β : X →₀ ℕ,
      HasSum (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) (ev (slice f β) lam * prodDef_94 x β) := by
    intro β
    have hs := hG.summable.prod_factor β
    have heq : (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) =
        fun γ => (MvPowerSeries.coeff γ (slice f β) • prodDef_94 lam γ) * prodDef_94 x β := by
      funext γ
      have hc : MvPowerSeries.coeff γ (slice f β) = MvPowerSeries.coeff (polynomialRingsDef_500 γ β) f := by
        rw [MvPowerSeries.coeff_apply]
        rfl
      simp only [Function.comp_apply, hE, hg, core_arithmetic_eq_lem_14062, hc, smul_eq_mul, mul_assoc]
    rw [heq] at hs ⊢
    have h1 := hs.hasSum
    rw [tsum_mul_right] at h1
    exact h1
  exact hG.prod_fiberwise h_step_hyp_26934

theorem discr_finrank_log_le_lem_4 : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ)
      (lam : Λ → ℂ) (x : X → ℂ), ev (coeffDef_74 (X := X) a) (Sum.elim lam x) = ev a lam := by
  intro Λ X _ _ a lam x
  classical
  have hinj : Function.Injective (fun γ : Λ →₀ ℕ => polynomialRingsDef_500 γ (0 : X →₀ ℕ)) := by
    intro γ γ' h
    have := congrArg (fun δ => (Finsupp.sumFinsuppEquivProdFinsupp δ).1) h
    simpa [polynomialRingsDef_500] using this
  have hsupp : Function.support (fun δ : Λ ⊕ X →₀ ℕ =>
      MvPowerSeries.coeff δ (coeffDef_74 (X := X) a) • prodDef_94 (Sum.elim lam x) δ) ⊆
      Set.range (fun γ : Λ →₀ ℕ => polynomialRingsDef_500 γ (0 : X →₀ ℕ)) := by
    intro δ hδ
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp δ).2 = 0
    · refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp δ).1, ?_⟩
      apply (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).injective
      simp only [polynomialRingsDef_500, Equiv.apply_symm_apply]
      exact Prod.ext rfl h2.symm
    · exfalso
      apply hδ
      have hc : MvPowerSeries.coeff δ (coeffDef_74 (X := X) a) = 0 := by
        rw [MvPowerSeries.coeff_apply]
        simp only [coeffDef_74, if_neg h2]
      simp [hc]
  unfold ev polynomialRingsDef_784
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun γ => ?_
  have hc : MvPowerSeries.coeff (polynomialRingsDef_500 γ (0 : X →₀ ℕ)) (coeffDef_74 (X := X) a) =
      MvPowerSeries.coeff γ a := by
    rw [MvPowerSeries.coeff_apply]
    simp only [coeffDef_74, polynomialRingsDef_500, Equiv.apply_symm_apply, if_pos]
  have h0 : prodDef_94 x (0 : X →₀ ℕ) = 1 := by simp [prodDef_94]
  simp only [hc, core_arithmetic_eq_lem_14062, h0, mul_one]

theorem CoreArithmeticStruct170 : ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ)
      (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (coeffDef_82 e f) y = ev f (fun i => y (e i)) := by
  intro σ τ _ _ e f y
  unfold ev polynomialRingsDef_784
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun α => ?_
  have hα : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft (M := ℕ) e α) = α := by
    ext s
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  have hc : MvPowerSeries.coeff (Finsupp.equivCongrLeft (M := ℕ) e α) (coeffDef_82 e f) =
      MvPowerSeries.coeff α f := by
    rw [MvPowerSeries.coeff_apply]
    simp only [coeffDef_82]
    rw [hα]
  have hx : prodDef_94 y (Finsupp.equivCongrLeft (M := ℕ) e α) = prodDef_94 (fun i => y (e i)) α := by
    unfold prodDef_94
    refine (Fintype.prod_equiv e (fun s => y (e s) ^ α s) _ fun s => ?_).symm
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  rw [hc, hx]

theorem core_arithmetic_eq_lem_18498 : TensorLiouvilleNs66.B.IsHasSumNormLePred := ⟨prime_spectrum_ideal_norm_exists_of_galois_lem_2, discr_finrank_log_le_lem_4, CoreArithmeticStruct170⟩

end TensorLiouvilleNs66.B.CoreArithmeticNs1938
