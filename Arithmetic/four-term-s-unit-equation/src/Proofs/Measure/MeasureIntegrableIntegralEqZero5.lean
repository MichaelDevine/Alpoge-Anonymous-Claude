module

public import Proofs.Measure.MeasureIntegrableIntegralDefs4
import Proofs.Measure.MeasureIntegrableIntegralDefs3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs423
variable {L : Type*} [Lattice L] [AuxNs3889 L]
theorem aux_eq_zero_lem_1023 (F : AuxNs423 L) : aux_sym_6416 F F = 0 := le_antisymm (by
  simpa using aux_le_lem_9514 le_rfl (aux_eq_zero_lem_1007 F le_rfl) (aux_eq_zero_lem_1007 F le_rfl))
  (aux_sym_8853 F F)
theorem aux_eq_lem_16145 (F G : AuxNs423 L) : aux_sym_6416 F G = aux_sym_6416 G F := by simp only [aux_sym_6416, add_comm]
private theorem aux_eq_lem_14098 {F G : AuxNs423 L} (h : aux_sym_6416 F G ≤ 0) : F = G :=
  AuxNs423.ext (AuxStruct315.aux_eq_lem_553 (le_antisymm
    ((aux_le_lem_2842 F G).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)) (AuxStruct315.aux_le_lem_7355 _ _)))
theorem aux_le_lem_10059 (F G H : AuxNs423 L) : aux_sym_6416 F H ≤ aux_sym_6416 F G + aux_sym_6416 G H := by
  rcases le_or_gt (aux_sym_6416 F G) 0 with h₁ | h₁
  · rw [aux_eq_lem_14098 h₁, aux_eq_zero_lem_1023, zero_add]
  rcases le_or_gt (aux_sym_6416 G H) 0 with h₂ | h₂
  · rw [aux_eq_lem_14098 h₂, aux_eq_zero_lem_1023, add_zero]
  exact aux_le_lem_9061 F G H h₁ h₂
theorem aux_eq_lem_12549 {F G : AuxNs423 L} (h : aux_sym_6416 F G = 0) : F = G := aux_eq_lem_14098 h.le
instance : MetricSpace (AuxNs423 L) where
  dist := aux_sym_6416
  dist_self := aux_eq_zero_lem_1023
  dist_comm := aux_eq_lem_16145
  dist_triangle := aux_le_lem_10059
  eq_of_dist_eq_zero := aux_eq_lem_12549
theorem integral_dist_eq_lem_3 (F G : AuxNs423 L) : dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (aux_sym_3447 F G r + aux_sym_3447 G F r)) := rfl
theorem aux_lem_8969 (F G : AuxNs423 L) : ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (AuxNs3889.rank L) ∧
    (∀ r, aux_sym_3447 F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, aux_sym_3447 G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ :=
  (aux_exists_lem_209 F G).imp fun _ h => ⟨h.mass, h.aux_sym_9886, h.integral_eq_lem_24, h.integral_eq_lem_103⟩
theorem integrable_lem_15 (F G : AuxNs423 L) : IntegrableOn (aux_sym_3447 F G) (Set.Ioi 0) := integrable_lem_74 F G
theorem aux_le_lem_9037 (F G : AuxNs423 L) : AuxStruct315.aux_decl_247 F.pt G.pt ≤ √(AuxNs3889.rank L) * dist F G := aux_le_lem_2842 F G
theorem continuous_lem_89 : Continuous (aux_sym_10069 : AuxNs423 L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := √(AuxNs3889.rank L)) fun F G =>
    (AuxStruct315.aux_le_lem_3476 F.pt G.pt).trans (aux_le_lem_9037 F G)).continuous
theorem dist_eq_lem_11 (s : ℝ) (F G : AuxNs423 L) : dist (F.shift s) (G.shift s) = dist F G := by
  simp only [integral_dist_eq_lem_3, aux_sym_3447, aux_eq_lem_8339, AuxNs3889.aux_eq_lem_10226 _ s, AuxNs3889.aux_eq_lem_7064]
theorem dist_eq_lem_37 (s : ℝ) (F G : AuxNs423 L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.aux_sym_10069 - G.aux_sym_10069) + s ^ 2 * AuxNs3889.rank L :=
  aux_eq_lem_7680 s F G
theorem integral_dist_lem_2 (F H : AuxNs423 L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ AuxNs3889.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (AuxNs3889.shift β F.pt) - val (H.pt ⊓ AuxNs3889.shift β F.pt)) := by
  have low : ∀ β, val (AuxNs3889.shift β F.pt) - val (H.pt ⊓ AuxNs3889.shift β F.pt) = aux_sym_3447 F H (-β) := fun β => by
    rw [aux_sym_3447, ← AuxNs3889.aux_eq_lem_7064 β, ← AuxNs3889.shift_add, add_neg_cancel, AuxNs3889.aux_lem_18303, AuxStruct315.rel, inf_comm]
  simp only [low]
  rw [integral_comp_neg_Iic 0 (aux_sym_3447 F H), neg_zero, show dist F H ^ 2 = _ from integral_eq_lem_103 F H,
    integral_add (integrable_lem_15 F H) (integrable_lem_15 H F), mul_div_cancel_left₀ _ two_ne_zero, add_comm]
  rfl
theorem dist_le_lem_375 {F G : AuxNs423 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ AuxNs3889.shift δ G.pt)
    (h₂ : G.pt ≤ AuxNs3889.shift δ F.pt) : dist F G ≤ δ * √(AuxNs3889.rank L) :=
  aux_le_lem_9514 hδ (AuxStruct315.aux_sym_7315 h₁) (AuxStruct315.aux_sym_7315 h₂)
variable {L' : Type*} [Lattice L'] [AuxNs3889 L']
theorem aux_lem_9229 (f : L → L') (hi aux_sym_6589 hs hb) : Isometry (auxDef_64 f hi aux_sym_6589 hs hb) :=
  Isometry.of_dist_eq fun F G => by simp only [integral_dist_eq_lem_3, aux_sym_3447, auxDef_64, ← hs, AuxStruct315.rel, ← hi, aux_sym_6589]
end AuxNs423

end aux_sym_4249
