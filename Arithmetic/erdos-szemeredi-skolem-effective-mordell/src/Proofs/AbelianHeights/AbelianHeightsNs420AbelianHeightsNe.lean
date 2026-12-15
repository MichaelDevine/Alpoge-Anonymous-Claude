module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.AbelianHeights.AbelianHeightsNs542ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs792CombinatoricsGraphLe
public import Proofs.AbelianHeights.AbelianHeightsNs448AbsPrimeSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsNs420
open Finset NumberField IsDedekindDomain AbelianHeightsNs542 AbelianHeightsNs448
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem abelian_heights_ne_zero_lem_188 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (CoreArithmeticNs1810.ncard_eq_lem s).IsSumLePred20 := by
  refine ⟨fun _ => by simp [CoreArithmeticNs1810.ncard_eq_lem], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [CoreArithmeticNs1810.ncard_eq_lem, this]

theorem abelian_heights_prop_lem_438 {B C : Finset K} {σ : MatrixLinearStateNs K} (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    (σ.schemes_curves_eq_lem_2 B C).IsSumLePred20 :=
  abelian_heights_ne_zero_lem_188 (hA.product (hB.product hC))

theorem abelian_heights_le_lem_20 {Ω : Type} (μ : CoreArithmeticNs1810 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.normDef_24 E ≤ μ.normDef_24 F := by
  unfold CoreArithmeticNs1810.normDef_24
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω
  intro ω hω
  rw [mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem abelian_heights_le_lem_348 {Ω γ : Type} (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (μ.IsSumEqPred W).w p := by
  unfold CoreArithmeticNs1810.IsSumEqPred
  exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (sum_nonneg fun ω _ => hμ.1 ω)

theorem abelian_heights_eq_lem_84 {C : Finset K} (σ : MatrixLinearStateNs K) {ω ω' : K × K × K} (h : σ.core_arithmetic_eq_lem_9530 ω = σ.core_arithmetic_eq_lem_9530 ω') :
    σ.convexMeasureDef_866 C ω.1 ω.2.2 = σ.convexMeasureDef_866 C ω'.1 ω'.2.2 := by
  simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq, Quotient.eq] at h
  obtain ⟨hz, hl, hm⟩ := h
  unfold MatrixLinearStateNs.convexMeasureDef_866
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans (σ.lam.iseqv.symm hl) h2, σ.mu.iseqv.trans (σ.mu.iseqv.symm hm) h3⟩
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans hl h2, σ.mu.iseqv.trans hm h3⟩


theorem abelian_heights_prop_of_prime_spectrum_lem_36 {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MatrixLinearStateNs K}
    (hB : B.Nonempty) (hC : C.Nonempty) (h_log_eq_hyp_24 : (0 : K) ∉ C) (core_arithmetic_eq_lem_15176 : σ.CoreArithmeticModelNs P A C) (q : HeightOneSpectrum (𝓞 K))
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ) (R₀ : ℕ) (τ : Quotient σ.F → ℤ × Set K) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (h : κ' ≤ (σ.schemes_curves_eq_lem_2 B C).normDef_24 fun ω =>
      (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (lift Δ + artinGaloisDef_40 q m Δ ω.2.2) ω.2.2) = τ (Quotient.mk σ.F (ω.1, ω.2.2)) ∧
        R₀ ≤ σ.convexMeasureDef_866 C ω.1 ω.2.2) :
    κ' ^ 2 ≤ σ.IsPrimeSpectrumLePred B C q Δ R₀ := by
  set μ := σ.schemes_curves_eq_lem_2 B C with h_step_hyp_50600
  have hμ : μ.IsSumLePred20 := abelian_heights_prop_lem_438 core_arithmetic_eq_lem_15176.2.1 hB hC
  set T : K × K × K → ℤ × Set K := fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (lift Δ + artinGaloisDef_40 q m Δ ω.2.2) ω.2.2)
  let rep : K × Quotient σ.lam × Quotient σ.mu → K × K × K := fun w =>
    if hw : ∃ ω ∈ μ.supp, σ.core_arithmetic_eq_lem_9530 ω = w then hw.choose else (0, 0, 0)
  have hrep : ∀ ω ∈ μ.supp, rep (σ.core_arithmetic_eq_lem_9530 ω) ∈ μ.supp ∧ σ.core_arithmetic_eq_lem_9530 (rep (σ.core_arithmetic_eq_lem_9530 ω)) = σ.core_arithmetic_eq_lem_9530 ω := by
    intro ω hω
    have hw : ∃ ω' ∈ μ.supp, σ.core_arithmetic_eq_lem_9530 ω' = σ.core_arithmetic_eq_lem_9530 ω := ⟨ω, hω, rfl⟩
    simp only [rep, hw, ↓reduceDIte]
    exact hw.choose_spec
  let τ' : K × Quotient σ.lam × Quotient σ.mu → ℤ × Set K := fun w =>
    τ (Quotient.mk σ.F ((rep w).1, (rep w).2.2))
  let G : K × Quotient σ.lam × Quotient σ.mu → Prop := fun w => R₀ ≤ σ.convexMeasureDef_866 C (rep w).1 (rep w).2.2
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
    intro ω hω
    simpa [h_step_hyp_50600, MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, mem_product] using hω
  have hF : ∀ ω ∈ μ.supp, Quotient.mk σ.F ((rep (σ.core_arithmetic_eq_lem_9530 ω)).1, (rep (σ.core_arithmetic_eq_lem_9530 ω)).2.2) = Quotient.mk σ.F (ω.1, ω.2.2) := by
    intro ω hω
    obtain ⟨hr, hw⟩ := hrep ω hω
    have h1 := hsupp _ hr
    have h2 := hsupp ω hω
    simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq, Quotient.eq] at hw
    exact Quotient.sound (core_arithmetic_eq_lem_15176.2.2.2.1 _ h1.1 _ h2.1 _ h1.2.2 _ h2.2.2 hw.1 hw.2.2)
  have hG : ∀ ω ∈ μ.supp, G (σ.core_arithmetic_eq_lem_9530 ω) ↔ R₀ ≤ σ.convexMeasureDef_866 C ω.1 ω.2.2 := by
    intro ω hω
    simp only [G]
    rw [abelian_heights_eq_lem_84 σ (hrep ω hω).2]
  have h' : κ' ≤ μ.normDef_24 fun ω => T ω = τ' (σ.core_arithmetic_eq_lem_9530 ω) ∧ G (σ.core_arithmetic_eq_lem_9530 ω) := by
    refine h.trans (abelian_heights_le_lem_20 μ hμ.1 fun ω hω hE => ?_)
    refine ⟨?_, (hG ω hω).2 hE.2⟩
    simp only [τ', T]
    rw [hF ω hω]
    exact hE.1
  have hsq := CoreArithmeticNs792.core_arithmetic_le_lem_3022 μ σ.core_arithmetic_eq_lem_9530 T τ' G hμ hκ' h'
  refine hsq.trans (abelian_heights_le_lem_20 _ (abelian_heights_le_lem_348 μ hμ σ.core_arithmetic_eq_lem_9530) fun x hx hE => ?_)
  have hx' : x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp := by
    simp only [CoreArithmeticNs1810.IsSumEqPred, mem_filter, mem_product] at hx
    exact hx.1
  refine ⟨(hG x.1 hx'.1).1 hE.2, ?_⟩
  have hc0 : x.1.2.2 ≠ 0 := fun h0 => h_log_eq_hyp_24 (h0 ▸ (hsupp _ hx'.1).2.2)
  obtain ⟨hl, hs⟩ := Prod.mk.injEq _ _ _ _ ▸ hE.1
  have hmem : x.2.2.2 ∈ absPrimeSpectrumDef q (lift Δ + artinGaloisDef_40 q m Δ x.1.2.2) x.1.2.2 := by
    rw [hs]
    simp [absPrimeSpectrumDef]
  exact abelian_heights_le_lem_106 q m hΔ hc0 hmem

end Corollaries.SumProduct.AbelianHeightsNs420
