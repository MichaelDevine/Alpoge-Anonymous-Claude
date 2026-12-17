module

public import Proofs.Galois.GaloisNumberFieldLog5
import Proofs.Measure.MeasureIntegrableGaloisEq
import Proofs.Galois.GaloisNumberFieldDist3
import Proofs.Metric.DistNnreal4
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureFilterDistLe15
import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs2966.dist_sum_le_lem_33 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) {y : h.W.M.F} {R B δ : ℝ}
    (hy : h.IsRat y R B) (hδ : 0 < δ) :
    ∃ y' : h.W.M.F, h.AuxNs1526 y' ∧ AuxNs3783 y' δ (R + 2 * δ) ∧ h.aux_decl_136 y' ≤ h.aux_decl_136 y ∧ dist y' y ≤ 2 * δ ∧
      |y'.aux_sym_181| ≤ 2 * δ ∧ aux_sym_2804 (aux_sym_10645 y') ≤ aux_sym_2804 (aux_sym_10645 y) + 2 * δ ∧
      ∀ ν : AuxNs880 S, ν.aux_sym_9779 y' ≤ ν.aux_sym_9779 y +
        4 * δ * (aux_sym_153 S ν.supp + ∑ p ∈ ν.supp, h.logCardDef_9 p * dist (ν.n p) AuxNs423.o) := by
  have hy' : h.IsRat y R (h.aux_decl_136 y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, h_step_35565, h_step_43837, h_step_16362, h_step_40688, h_step_31256⟩ := aux_sym_9833.Field.MeasureIntegrableNs25.aux_decl_82 hy' hδ le_rfl
  have hm := aux_sym_9833.Field.MeasureIntegrableNs25.aux_sym_1852 h.toExt
  have hy0 : y.aux_sym_181 = 0 := hy.mean
  have hyc : y.aux_sym_2728 = y := aux_sym_9833.aux_eq_lem_12444 hy0
  have hdc : dist w.aux_sym_2728 y ≤ 2 * δ := by
    have e := aux_sym_6440.dist_le_lem_184 hm w y
    rw [hyc] at e
    linarith
  refine ⟨w, h_step_35565, ⟨h_step_43837.1, h_step_43837.2.1, h_step_43837.2.2⟩, h_step_16362, h_step_40688, h_step_31256, ?_, ?_⟩
  · have e := AuxNs5947.aux_le_lem_2125 w y
    linarith
  · intro ν
    have key : ∀ p ∈ ν.supp, (S p).off y + (S p).b y (ν.n p) ≤
        (S p).off w + (S p).b w (ν.n p) + 4 * δ * ((S p).len + dist (ν.n p) AuxNs423.o) := by
      intro p _
      have ho := (S p).aux_sym_7543 w.aux_sym_2728 y (aux_sym_6440.aux_eq_zero_lem_991 hm w) hy0
      rw [← (S p).aux_sym_6076 w] at ho
      have hb := aux_sym_9833.dist_le_lem_61 (S p).aux_sym_195 (aux_sym_6440.aux_eq_zero_lem_991 hm w) hy0 (ν.aux_sym_10069 p)
      have hbc : (S p).b w.aux_sym_2728 (ν.n p) = (S p).b w (ν.n p) := by
        have e := (S p).aux_sym_195.aux_sym_1544 1 (-w.aux_sym_181) w (ν.n p)
        rw [one_smul, NNReal.coe_one, one_mul] at e
        exact e
      change |(S p).b w.aux_sym_2728 (ν.n p) - (S p).b y (ν.n p)| ≤ dist w.aux_sym_2728 y * dist (ν.n p) AuxNs423.o at hb
      rw [hbc] at hb
      have hlen := (S p).aux_sym_596
      have aux_sym_6653 : 0 ≤ dist (ν.n p) AuxNs423.o := dist_nonneg
      have e1 : dist w.aux_sym_2728 y * (S p).len ≤ 2 * δ * (S p).len := mul_le_mul_of_nonneg_right hdc hlen
      have e2 : dist w.aux_sym_2728 y * dist (ν.n p) AuxNs423.o ≤ 2 * δ * dist (ν.n p) AuxNs423.o :=
        mul_le_mul_of_nonneg_right hdc aux_sym_6653
      have a1 := (abs_le.1 ho).1
      have a2 := (abs_le.1 hb).1
      have a3 : 0 ≤ δ * (S p).len := mul_nonneg hδ.le hlen
      have aux_sym_6438 : 0 ≤ δ * dist (ν.n p) AuxNs423.o := mul_nonneg hδ.le aux_sym_6653
      nlinarith
    have hwt : ∀ p : aux_sym_360 L, 0 ≤ h.logCardDef_9 p := fun p =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hs : ∑ p ∈ ν.supp, h.logCardDef_9 p * ((S p).off y + (S p).b y (ν.n p)) ≤
        ∑ p ∈ ν.supp, h.logCardDef_9 p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) AuxNs423.o)) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (key p hp) (hwt p)
    have hsplit : ∑ p ∈ ν.supp, h.logCardDef_9 p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) AuxNs423.o)) =
        ∑ p ∈ ν.supp, h.logCardDef_9 p * ((S p).off w + (S p).b w (ν.n p)) +
          (4 * δ * ∑ p ∈ ν.supp, h.logCardDef_9 p * (S p).len +
            4 * δ * ∑ p ∈ ν.supp, h.logCardDef_9 p * dist (ν.n p) AuxNs423.o) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [AuxNs880.aux_sym_9779, aux_sym_153]
    nlinarith [hs, hsplit, h_step_16362]

theorem AuxStruct6.aux_le_lem_355 (h : AuxStruct6 L) (y z : h.W.M.F) : aux_sym_2804 (aux_sym_10645 (y ⊞₂ z)) ≤ aux_sym_2804 (aux_sym_10645 y) + aux_sym_2804 (aux_sym_10645 z) := by
  obtain ⟨h_step_25476, -, hdy⟩ := h.dist_eq_lem_33 y
  obtain ⟨h_step_55697, -, h_step_24935⟩ := h.dist_eq_lem_33 z
  have hN : AuxNs3846 (h.aux_sym_267 y ⊞₂ h.aux_sym_267 z) := h.aux_lem_1820.2.1 _ _ h_step_25476 h_step_55697
  have hp0 : aux_sym_10645 (h.aux_sym_267 y ⊞₂ h.aux_sym_267 z) = 0 := (aux_sym_1256.aux_iff_lem_2107 _).1 hN
  calc aux_sym_2804 (aux_sym_10645 (y ⊞₂ z)) ≤ aux_sym_2804 (aux_sym_10645 (h.aux_sym_267 y ⊞₂ h.aux_sym_267 z)) + dist (y ⊞₂ z) (h.aux_sym_267 y ⊞₂ h.aux_sym_267 z) :=
        AuxNs5947.aux_le_lem_2125 _ _
    _ = dist (y ⊞₂ z) (h.aux_sym_267 y ⊞₂ h.aux_sym_267 z) := by rw [hp0]; simp [aux_sym_2804]
    _ ≤ dist y (h.aux_sym_267 y) + dist z (h.aux_sym_267 z) := dist_lem_19 _ _ _ _
    _ = aux_sym_2804 (aux_sym_10645 y) + aux_sym_2804 (aux_sym_10645 z) := by rw [dist_comm y, hdy, dist_comm z, h_step_24935]

end aux_sym_10207
