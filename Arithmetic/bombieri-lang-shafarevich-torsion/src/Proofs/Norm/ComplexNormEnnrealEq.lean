import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.B.ComplexNormNs

open scoped NNReal ENNReal
open aux_sym_2662.B

theorem eq_of_complex_lem_578 {Λ X : Type} [Fintype Λ] [Fintype X] (lam : Λ → ℂ) (x : X → ℂ)
    (γ : Λ →₀ ℕ) (β : X →₀ ℕ) :
    aux_decl_790 (Sum.elim lam x) (auxDef_5687 γ β) = aux_decl_790 lam γ * aux_decl_790 x β := by
  simp only [aux_decl_790, auxDef_5687, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem norm_le_of_nnreal_lem_3 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (y : σ → ℂ)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖aux_decl_790 y α‖ ≤ (wt ρ α).toReal := by
  rw [aux_decl_790, norm_prod, wt, ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _

theorem coeff_of_complex_norm_lem {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ)
    (hf : coeffSumDef_14 ρ f < ⊤) (y : σ → ℂ) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) :
    Summable (fun α : σ →₀ ℕ => MvPowerSeries.coeff α f • aux_decl_790 y α) := by
  have hs : Summable (fun α : σ →₀ ℕ =>
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal) :=
    ENNReal.summable_toReal hf.ne
  refine Summable.of_norm_bounded hs fun α => ?_
  rw [norm_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left (norm_le_of_nnreal_lem_3 ρ y hy α) (norm_nonneg _)

theorem aux_lem_21054 : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_step_22866 : Λ → ℝ≥0) (h_step_13644 : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), coeffSumDef_14 (Sum.elim h_step_22866 h_step_13644) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (h_step_22866 i : ℝ)) → (∀ i, ‖x i‖ ≤ (h_step_13644 i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * aux_decl_790 x β) (ev f (Sum.elim lam x)) := by
  intro Λ X _ _ h_step_22866 h_step_13644 f hf lam x aux_sym_6910 hx
  have hy : ∀ i, ‖Sum.elim lam x i‖ ≤ ((Sum.elim h_step_22866 h_step_13644 i : ℝ≥0) : ℝ) := by
    intro i
    cases i with
    | inl i => exact aux_sym_6910 i
    | inr i => exact hx i
  have hsum := coeff_of_complex_norm_lem (Sum.elim h_step_22866 h_step_13644) f hf (Sum.elim lam x) hy
  set g : (Λ ⊕ X →₀ ℕ) → ℂ :=
    fun α => MvPowerSeries.coeff α f • aux_decl_790 (Sum.elim lam x) α with hg
  let E : (X →₀ ℕ) × (Λ →₀ ℕ) ≃ (Λ ⊕ X →₀ ℕ) :=
    (Equiv.prodComm (X →₀ ℕ) (Λ →₀ ℕ)).trans
      (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).symm
  have hE : ∀ p : (X →₀ ℕ) × (Λ →₀ ℕ), E p = auxDef_5687 p.2 p.1 := fun p => rfl
  have hG : HasSum (g ∘ E) (ev f (Sum.elim lam x)) := by
    rw [E.hasSum_iff]
    exact hsum.hasSum
  have h_step_23817 : ∀ β : X →₀ ℕ,
      HasSum (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) (ev (slice f β) lam * aux_decl_790 x β) := by
    intro β
    have hs := hG.summable.prod_factor β
    have heq : (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) =
        fun γ => (MvPowerSeries.coeff γ (slice f β) • aux_decl_790 lam γ) * aux_decl_790 x β := by
      funext γ
      have hc : MvPowerSeries.coeff γ (slice f β) = MvPowerSeries.coeff (auxDef_5687 γ β) f := by
        rw [MvPowerSeries.coeff_apply]
        rfl
      simp only [Function.comp_apply, hE, hg, eq_of_complex_lem_578, hc, smul_eq_mul, mul_assoc]
    rw [heq] at hs ⊢
    have h1 := hs.hasSum
    rw [tsum_mul_right] at h1
    exact h1
  exact hG.prod_fiberwise h_step_23817

theorem aux_lem_9620 : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ)
      (lam : Λ → ℂ) (x : X → ℂ), ev (complexCoeffFinsuppDef_3 (X := X) a) (Sum.elim lam x) = ev a lam := by
  intro Λ X _ _ a lam x
  classical
  have hinj : Function.Injective (fun γ : Λ →₀ ℕ => auxDef_5687 γ (0 : X →₀ ℕ)) := by
    intro γ γ' h
    have := congrArg (fun δ => (Finsupp.sumFinsuppEquivProdFinsupp δ).1) h
    simpa [auxDef_5687] using this
  have hsupp : Function.support (fun δ : Λ ⊕ X →₀ ℕ =>
      MvPowerSeries.coeff δ (complexCoeffFinsuppDef_3 (X := X) a) • aux_decl_790 (Sum.elim lam x) δ) ⊆
      Set.range (fun γ : Λ →₀ ℕ => auxDef_5687 γ (0 : X →₀ ℕ)) := by
    intro δ hδ
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp δ).2 = 0
    · refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp δ).1, ?_⟩
      apply (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).injective
      simp only [auxDef_5687, Equiv.apply_symm_apply]
      exact Prod.ext rfl h2.symm
    · exfalso
      apply hδ
      have hc : MvPowerSeries.coeff δ (complexCoeffFinsuppDef_3 (X := X) a) = 0 := by
        rw [MvPowerSeries.coeff_apply]
        simp only [complexCoeffFinsuppDef_3, if_neg h2]
      simp [hc]
  unfold ev aux_sym_6737
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun γ => ?_
  have hc : MvPowerSeries.coeff (auxDef_5687 γ (0 : X →₀ ℕ)) (complexCoeffFinsuppDef_3 (X := X) a) =
      MvPowerSeries.coeff γ a := by
    rw [MvPowerSeries.coeff_apply]
    simp only [complexCoeffFinsuppDef_3, auxDef_5687, Equiv.apply_symm_apply, if_pos]
  have h0 : aux_decl_790 x (0 : X →₀ ℕ) = 1 := by simp [aux_decl_790]
  simp only [hc, eq_of_complex_lem_578, h0, mul_one]

theorem complex_eq_lem_280 : ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ)
      (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (complexCoeffFinsuppDef_4 e f) y = ev f (fun i => y (e i)) := by
  intro σ τ _ _ e f y
  unfold ev aux_sym_6737
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun α => ?_
  have hα : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft (M := ℕ) e α) = α := by
    ext s
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  have hc : MvPowerSeries.coeff (Finsupp.equivCongrLeft (M := ℕ) e α) (complexCoeffFinsuppDef_4 e f) =
      MvPowerSeries.coeff α f := by
    rw [MvPowerSeries.coeff_apply]
    simp only [complexCoeffFinsuppDef_4]
    rw [hα]
  have hx : aux_decl_790 y (Finsupp.equivCongrLeft (M := ℕ) e α) = aux_decl_790 (fun i => y (e i)) α := by
    unfold aux_decl_790
    refine (Fintype.prod_equiv e (fun s => y (e s) ^ α s) _ fun s => ?_).symm
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  rw [hc, hx]

theorem aux_lem_24001 : aux_sym_2662.B.complexNormNnrealDef_2 := ⟨aux_lem_21054, aux_lem_9620, complex_eq_lem_280⟩

end aux_sym_2662.B.ComplexNormNs
