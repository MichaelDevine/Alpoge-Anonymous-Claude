module
public import Proofs.WittSubspace.IntegralPrimeNcardAbs

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

private lemma core_arithmetic_prop_lem_2712 {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    {N N' : ℕ} {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))} (h : ConvexMeasureNs58 N' T) (hN : N ≤ N') : ConvexMeasureNs58 N T :=
  fun H hH hd => h H hH (hd.trans hN)

private lemma core_arithmetic_prop_lem_3166 {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [NumberField F] {z : Z → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {E E' : ℝ} (h : IsPrimeSpectrumPropPred6 z x v E)
    (hE : E ≤ E') : IsPrimeSpectrumPropPred6 z x v E' :=
  fun a b ha hb => (h a b ha hb).trans hE

private lemma discr_abs_le_lem_22 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma artin_galois_prop_lem_2676 {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (h : IsMvpolyPolyCardNeZeroPred2 N Q err) (hN : ∀ g, N g ≤ N' g)
    (he : ∀ g (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ err' g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) :
    IsMvpolyPolyCardNeZeroPred2 N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hc hρ F _ _ hQ z T hT hD
  obtain ⟨p, hp, hs⟩ := h g Z σ ν ρ hc hρ F hQ z T hT (core_arithmetic_prop_lem_2712 hD (hN g))
  exact ⟨p, hp, core_arithmetic_prop_lem_3166 hs (by linarith [he g F hQ])⟩

theorem artin_galois_le_lem_1822 {G G' : ℕ → ℕ} (h : IsWittSubspaceEqPred96 G) (hG : ∀ b, G b ≤ G' b) : IsWittSubspaceEqPred96 G' := by
  refine artin_galois_prop_lem_2676 h hG fun g F _ _ _ => ?_
  have hL := discr_abs_le_lem_22 F
  have hc : (G (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast hG _
  exact mul_le_mul_of_nonneg_right hc (by linarith)

theorem artin_galois_prop_lem_2608 {G G' : ℕ → ℕ} (h : IsWittSubspaceLePred134 G) (hG : ∀ b, G b ≤ G' b) :
    IsWittSubspaceLePred134 G' := by
  refine artin_galois_prop_lem_2676 h hG fun g F _ _ _ => ?_
  have hc : (G g : ℝ) ≤ G' g := by exact_mod_cast hG g
  linarith

end Corollaries.Integral
