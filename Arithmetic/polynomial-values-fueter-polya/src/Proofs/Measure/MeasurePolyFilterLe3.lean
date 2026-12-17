module

public import Proofs.Measure.MeasurePolyFilterEq2
public import Proofs.General.AuxModule56
import Proofs.Measure.MeasurePolyDetEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs4528
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : AuxNs4528 Λ M}
theorem aux_le_lem_6423 (ξ η : AuxNs4528 Λ M) : aux_sym_235 (ξ ⊞₂ η) ≤ ξ.aux_sym_235 + η.aux_sym_235 := by
  by_cases h : ξ.aux_sym_235 + η.aux_sym_235 = ∞
  · exact h ▸ le_top
  obtain ⟨hξ, hη⟩ := ENNReal.add_ne_top.1 h
  obtain ⟨fin, le⟩ := AuxNs3080.aux_le_lem_7187 ∅ (fun _ => 0) hξ hη
  simp only [AuxNs6552, aux_sym_92, Finset.sum_empty, zero_sub] at le
  rw [← ENNReal.toReal_le_toReal fin h, ENNReal.toReal_add hξ hη]
  linarith
theorem AuxNs1207.box (h : ξ.AuxNs1207) (h' : η.AuxNs1207) : AuxNs1207 (ξ ⊞₂ η) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (aux_le_lem_6423 ξ η)
theorem AuxNs1207.smul (h : ξ.AuxNs1207) (a : ℝ≥0) : AuxNs1207 (a • ξ) :=
  (aux_eq_lem_6298 ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
theorem aux_le_lem_7187 (h : ξ.AuxNs1207) (h' : η.AuxNs1207) : AuxNs6552 N z ξ + AuxNs6552 N z η ≤ AuxNs6552 N z (ξ ⊞₂ η) :=
  (AuxNs3080.aux_le_lem_7187 N z h h').2
theorem eq_of_nnreal_lem_238 (a : ℝ≥0) (ξ : AuxNs4528 Λ M) : AuxNs6552 N z (a • ξ) = a * AuxNs6552 N z ξ := by
  simp only [AuxNs6552, aux_sym_92, eq_of_nnreal_lem_86, aux_eq_lem_6298, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
theorem sum_eq_lem_863 (y : M.F) : AuxNs6552 N z (aux_sym_2745 Λ y) = ∑ v ∈ N, aux_sym_6129 (z v) y := by
  simp only [AuxNs6552, aux_sym_92, aux_eq_lem_1582, aux_eq_zero_lem_167, ENNReal.toReal_zero, sub_zero]
theorem aux_le_lem_5020 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (h : ξ.AuxNs1207) :
    (ξ.aux_sym_10573 d).AuxNs1207 ∧ AuxNs6552 N z ξ ≤ AuxNs6552 N (fun v => d.aux_sym_4638 (z v)) (ξ.aux_sym_10573 d) := AuxNs3080.aux_le_lem_5020 N z d h
structure AuxNs3240 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : AuxNs4528 Λ M) : Prop where
  fin : h.AuxNs1207
  le : ∀ ξ : AuxNs4528 Λ M, ξ.AuxNs1207 → AuxNs6552 N z ξ ≤ aux_sym_6129 ξ h
  eq : AuxNs6552 N z h = aux_sym_2804 h ^ 2
variable {N z} {h h' : AuxNs4528 Λ M}
theorem AuxNs3240.aux_sym_9212 (H : AuxNs3240 N z h) (hξ : ξ.AuxNs1207) : 2 * AuxNs6552 N z ξ - aux_sym_2804 ξ ^ 2 ≤ aux_sym_2804 h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, dist_lem ξ h]
theorem AuxNs3240.aux_eq_lem_154 (H : AuxNs3240 N z h) (hξ : ξ.AuxNs1207) (h₁ : aux_sym_2804 h ^ 2 ≤ 2 * AuxNs6552 N z ξ - aux_sym_2804 ξ ^ 2) : ξ = h :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [H.aux_sym_9212 hξ]) (sq_nonneg _)))
theorem AuxNs3240.sum_le_lem_2 (H : AuxNs3240 N z h) {x : aux_sym_8690 Λ M} (hx : x.aux_sym_92 ≠ ∞) :
    ∑ v ∈ N, aux_sym_8690.aux_sym_281 v (z v) x - x.aux_sym_92.toReal ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 x) h :=
  (AuxNs3080.aux_eq_lem_737 N z hx).ge.trans (H.le _ (AuxNs3080.aux_lem_28440 hx).aux_sym_4288)
private theorem dist_sum_le_of_finset_lem_13 (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : AuxNs4528 Λ M) :
    (AuxNs6552 N z ξ - AuxNs6552 N z' ξ) - (AuxNs6552 N z η - AuxNs6552 N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => dist_le_lem_66 ξ η v (z v) (z' v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  simp only [AuxNs6552]
  linarith
theorem AuxNs3240.aux_le_lem_87 {z' : OnePoint K → M.F} (H : AuxNs3240 N z h) (H' : AuxNs3240 N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have sq : dist h h' * dist h h' ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [dist_sum_le_of_finset_lem_13 N z z' h h', H.eq, H'.eq, H.le h' H'.fin, H'.le h H.fin, dist_lem h h', aux_sym_876 h h']
  rcases (dist_nonneg (x := h) (y := h')).eq_or_lt with e | pos
  · exact e ▸ Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact le_of_mul_le_mul_right sq pos
theorem AuxNs3240.aux_decl_410 {z' : OnePoint K → M.F} (H : AuxNs3240 N z h) (H' : AuxNs3240 N z' h') :
    0 ≤ aux_sym_2804 h' ^ 2 - aux_sym_2804 h ^ 2 - 2 * (AuxNs6552 N z' h - AuxNs6552 N z h) ∧
      aux_sym_2804 h' ^ 2 - aux_sym_2804 h ^ 2 - 2 * (AuxNs6552 N z' h - AuxNs6552 N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  refine ⟨by linarith [H'.aux_sym_9212 H.fin, H.eq, sq_nonneg (dist h h')], ?_⟩
  linarith [dist_sum_le_of_finset_lem_13 N z z' h h', H.eq, H'.eq, H.le h' H'.fin, dist_lem h h', aux_sym_876 h h',
    sq_nonneg (∑ v ∈ N, dist (z v) (z' v) - dist h h'), sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end AuxNs4528
theorem AuxStruct29.aux_lem_29606 {k : ℕ} (D : AuxStruct29 M k) (Λ : AuxNs1460 K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : AuxNs4528.AuxNs3240 N z (D.aux_sym_228.auxDef_782 Λ 0) := by
  have enum : AuxNs3080.AuxNs170 N nd := ⟨AuxNs3080.aux_injective_lem_216 D hg, hN⟩
  have fin : (D.aux_sym_228.auxDef_782 Λ 0).AuxNs1207 := (D.aux_sym_228.aux_le_lem_6552 0).1
  exact ⟨fin, fun _ => AuxNs3080.aux_le_lem_7124 D Λ hg enum hz,
    ((AuxNs3080.aux_le_lem_7124 D Λ hg enum hz fin).trans_eq (aux_sym_2604 _)).antisymm (AuxNs3080.aux_le_lem_5375 D Λ hg enum hz)⟩
end aux_sym_10033
end aux_sym_4249
