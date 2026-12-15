module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.AbelianHeights.AbelianHeightsNs542ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs616SumMem546
public import Proofs.CoreArithmetic.CoreArithmeticNs3374SumMem1552
public import Proofs.AbelianHeights.AbelianHeightsNs420AbelianHeightsNe

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsNs192
open Finset NumberField IsDedekindDomain AbelianHeightsNs542
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem abelian_heights_le_lem_974 {Ω : Type} (μ : CoreArithmeticNs1810 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (E F : Ω → Prop) :
    μ.normDef_24 E ≤ μ.normDef_24 (fun ω => E ω ∧ F ω) + μ.normDef_24 (fun ω => ¬ F ω) := by
  unfold CoreArithmeticNs1810.normDef_24
  rw [← sum_filter_add_sum_filter_not (μ.supp.filter E) F, filter_filter, filter_filter]
  refine add_le_add (le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)) (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω)
  intro ω hω
  simp only [mem_filter] at hω ⊢
  exact ⟨hω.1, hω.2.2⟩

theorem abelian_heights_mem_lem_108 {Ω : Type} (A' B C s : Finset Ω) (hs : s ⊆ A') (hB : B.Nonempty) (hC : C.Nonempty) :
    (CoreArithmeticNs1810.ncard_eq_lem (A' ×ˢ B ×ˢ C)).normDef_24 (fun ω => ω.1 ∈ s) = #s / #A' := by
  have hf : ((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) = s ×ˢ (B ×ˢ C) := by
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨_, hb, hc⟩, ha⟩; exact ⟨ha, hb, hc⟩
    · rintro ⟨ha, hb, hc⟩; exact ⟨⟨hs ha, hb, hc⟩, ha⟩
  have h0 : (#(B ×ˢ C) : ℝ) ≠ 0 := by exact_mod_cast (hB.product hC).card_pos.ne'
  have h2 : ((#((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) : ℕ) : ℝ) = #s * #(B ×ˢ C) := by
    rw [hf, card_product]; push_cast; ring
  rw [CoreArithmeticNs616.combinatorics_graph_eq_lem_4428]
  calc _ = (#s * #(B ×ˢ C) : ℝ) / #(A' ×ˢ B ×ˢ C) := by congr 1; convert h2 using 3; ext; simp
    _ = _ := by rw [card_product (s := A')]; push_cast; rw [mul_div_mul_right _ _ h0]

theorem polynomial_rings_le_lem_370 {B C : Finset K} {σ : MatrixLinearStateNs K} (R₀ : ℕ) (hB : B.Nonempty) {a : K}
    (ha : a ∉ σ.schemes_curves_prop_lem_1272 B C R₀) (h_le_hyp_12114 : a ∈ σ.A') :
    (#C : ℝ) ≤ 2 * #(C.filter fun c => R₀ ≤ σ.convexMeasureDef_866 C a c) := by
  have hb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.convexMeasureDef_866 C a p.2 < R₀)) := by
    intro h; exact ha (mem_filter.2 ⟨h_le_hyp_12114, h⟩)
  have hf : ((B ×ˢ C).filter fun p => σ.convexMeasureDef_866 C a p.2 < R₀) = B ×ˢ C.filter fun c => σ.convexMeasureDef_866 C a c < R₀ := by
    ext ⟨b, c⟩
    simp only [mem_filter, mem_product]
    tauto
  rw [hf, card_product] at hb
  have hsplit := card_filter_add_card_filter_not (s := C) (fun c => σ.convexMeasureDef_866 C a c < R₀)
  have hpos := hB.card_pos
  have : #(C.filter fun c => σ.convexMeasureDef_866 C a c < R₀) * 2 < #C := by
    by_contra hc; push Not at hc
    exact hb (by nlinarith)
  have heq : (C.filter fun c => ¬ σ.convexMeasureDef_866 C a c < R₀) = C.filter fun c => R₀ ≤ σ.convexMeasureDef_866 C a c := by
    ext c; simp
  rw [heq] at hsplit
  have : #C ≤ 2 * #(C.filter fun c => R₀ ≤ σ.convexMeasureDef_866 C a c) := by omega
  exact_mod_cast this

theorem abelian_heights_le_of_prime_spectrum_lem_16 {ε κ : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : MatrixLinearStateNs K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀)
    (q : HeightOneSpectrum (𝓞 K)) (k : ℤ)
    (h1 : κ < ((σ.schemes_curves_eq_lem_2 B C).IsSumEqPred fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)).normDef_24
      fun p => p.1.1 - p.2.1 ∉ abelianHeightsDef_676 q k) :
    κ / 4 ≤ ((σ.schemes_curves_eq_lem_2 B C).IsSumEqPred fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)).normDef_24
      fun x => x.1.1 - x.2.1 ∉ abelianHeightsDef_676 q k ∧ R₀ ≤ σ.convexMeasureDef_866 C x.1.1 x.1.2.2 := by
  have hμ := AbelianHeightsNs420.abelian_heights_prop_lem_438 hst.1.2.1 hB hC
  set ν := (σ.schemes_curves_eq_lem_2 B C).IsSumEqPred fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1) with hν
  have h_step_hyp_28500 := AbelianHeightsNs420.abelian_heights_le_lem_348 (σ.schemes_curves_eq_lem_2 B C) hμ fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)
  let good : K → Prop := fun a => a ∈ σ.A' ∧ a ∉ σ.schemes_curves_prop_lem_1272 B C R₀
  have hg0 := CoreArithmeticNs3374.core_arithmetic_le_lem_4446 σ.A' B C (fun p : K × K => (p.1 + p.2, combinatoricsGraphDef_30 P σ.n p.1))
    (fun a (_ : K) a' (_ : K) => a - a' ∉ abelianHeightsDef_676 q k) (fun a c => R₀ ≤ σ.convexMeasureDef_866 C a c) good
    (fun a ha => by
      have h := polynomial_rings_le_lem_370 R₀ hB ha.2 ha.1
      convert h using 4
      ext; simp)
  have hg : ν.normDef_24 (fun x => x.1.1 - x.2.1 ∉ abelianHeightsDef_676 q k ∧ good x.1.1) ≤
      2 * ν.normDef_24 (fun x => x.1.1 - x.2.1 ∉ abelianHeightsDef_676 q k ∧ R₀ ≤ σ.convexMeasureDef_866 C x.1.1 x.1.2.2) := hg0
  have hsplit := abelian_heights_le_lem_974 ν h_step_hyp_28500 (fun x => x.1.1 - x.2.1 ∉ abelianHeightsDef_676 q k) (fun x => good x.1.1)
  have h_step_hyp_23802 : ν.normDef_24 (fun x => ¬ good x.1.1) ≤ #(σ.schemes_curves_prop_lem_1272 B C R₀) / #σ.A' := by
    rw [hν, CoreArithmeticNs616.core_arithmetic_eq_lem_17022 (σ.schemes_curves_eq_lem_2 B C) _ hμ (fun ω => ¬ good ω.1)]
    rw [← abelian_heights_mem_lem_108 σ.A' B C (σ.schemes_curves_prop_lem_1272 B C R₀) (filter_subset _ _) hB hC]
    refine AbelianHeightsNs420.abelian_heights_le_lem_20 _ hμ.1 fun ω hω h => ?_
    have h_step_hyp_25444 : ω.1 ∈ σ.A' := by simpa [MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, mem_product] using (mem_product.1 hω).1
    by_contra hb
    exact h ⟨h_step_hyp_25444, hb⟩
  have hA : (0 : ℝ) < #σ.A' := by exact_mod_cast hst.1.2.1.card_pos
  have hlt : (#(σ.schemes_curves_prop_lem_1272 B C R₀) : ℝ) / #σ.A' < κ / 2 := by
    rw [div_lt_iff₀ hA]; exact hst.2.2.1
  linarith

end Corollaries.SumProduct.AbelianHeightsNs192
