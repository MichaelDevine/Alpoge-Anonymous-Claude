module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureIntegralMatrix9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3481
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

open Classical in
theorem aux_decl_49 {aux_sym_9065 : ℝ} {m0 : ℕ} (hL : AuxNs263 h aux_sym_9065 m0) (ν : h.AuxNs3) {P₁ P₂ : Finset (aux_sym_360 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) {aux_sym_4990 y₁ f₁ : h.W.M.F} {δ R₁ m : ℝ} (hδ : 0 < δ)
    (h_step_50717 : δ ≤ R₁) (aux_sym_5059 : h.AuxNs1526 aux_sym_4990) (aux_sym_10730 : h.AuxNs1526 y₁) (aux_sym_5926 : h.AuxNs1526 f₁) (aux_sym_6313 : h.AuxNs1526 (aux_sym_4990 ⊞₂ y₁))
    (aux_sym_6263 : AuxNs3783 aux_sym_4990 δ R₁) (my : AuxNs3783 y₁ δ R₁) (aux_sym_2417 : AuxNs3783 f₁ δ R₁) (mp : AuxNs3783 (aux_sym_4990 ⊞₂ y₁) δ R₁)
    (hE : h.aux_decl_136 aux_sym_4990 - m ≤ h.aux_decl_136 ((aux_sym_4990 ⊞₂ y₁) ⊞₂ f₁)) :
    0 ≤ m + 2 * (aux_sym_9065 * R₁ * Real.log (2 * R₁ / δ)) - aux_sym_2836 ν aux_sym_4990 + h.aux_sym_7532 ν y₁ +
      ∑ p ∈ P₁, h.logCardDef_9 p * (h.aux_sym_195 p).b (aux_sym_4990 ⊞₂ y₁) (ν.n p) +
      (h.aux_decl_136 f₁ - ∑ p ∈ P₂, h.logCardDef_9 p * (h.aux_sym_195 p).b f₁ (ν.n p)) +
      ∑ p ∈ P₂, h.logCardDef_9 p * (h.aux_sym_195 p).b ((aux_sym_4990 ⊞₂ y₁) ⊞₂ f₁) (ν.n p) := by
  classical
  have h1 := hL.box aux_sym_4990 y₁ δ R₁ hδ h_step_50717 aux_sym_5059 aux_sym_10730 aux_sym_6263 my ν ∅ (by simp)
  have h2 := hL.box (aux_sym_4990 ⊞₂ y₁) f₁ δ R₁ hδ h_step_50717 aux_sym_6313 aux_sym_5926 mp aux_sym_2417
    (⟨P₂, ν.n, ν.aux_sym_10069⟩ : h.AuxNs3) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero] at h1 h2
  simp only [AuxStruct6.aux_sym_7532, aux_sym_2836, hsupp, Finset.sum_union hdisj] at h1 h2 ⊢
  linarith

end aux_sym_9833.Field.AuxNs305.AuxNs3481
