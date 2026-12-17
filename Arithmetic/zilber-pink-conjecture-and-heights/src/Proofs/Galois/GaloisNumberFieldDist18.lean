module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureDistLogLe22
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasurableMeasureIntegrableEq50

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem AuxNs1686.aux_sym_49.smul {x : w.W.M.F} {R B e : ℝ} (h : w.aux_sym_49 x R B e) (c : ℝ≥0) :
    w.aux_sym_49 (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, hy.smul c, ?_⟩
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left hd c.coe_nonneg

theorem AuxNs1686.aux_sym_49.g {x : w.W.M.F} {R B e : ℝ} (h : w.aux_sym_49 x R B e) (g : auxDef_4947) : w.aux_sym_49 (g • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨g • y, AuxNs1686.IsRat.g w hy g, by rw [_root_.dist_smul]; exact hd⟩

theorem aux_lem_18208 {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : aux_sym_2804 (w.W.F x) ≤ N) : w.aux_sym_49 (w.W.F x) (10 * N ^ 2 / e) (w.aux_sym_9065 * (N + 1)) e := by
  set z := w.W.F x
  have h_step_18726 : z.aux_sym_181 = 0 := (w.W.aux_eq_zero_lem_665 hx).1
  have hm : aux_sym_127 (w.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact w.W.mass
  have aux_sym_10160 : 0 ≤ w.aux_sym_9065 := le_trans (by positivity) (AuxNs1686.card_le_lem_138 w)
  have hδ : (0 : ℝ) < e / 4 := by positivity
  have aux_sym_6804 : 0 < N := by linarith
  have h_step_37854 : (0 : ℝ) ≤ 7 * N ^ 2 / e := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, h_step_37854⟩
  have h_step_19706 : (a : ℝ) = 7 * N ^ 2 / e := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_pos, h_step_19706]; positivity
  set u := (z.aux_decl_82 (e / 4) 0 hδ).aux_decl_133 a
  obtain ⟨hfin, hD⟩ := w.fld_2853.aux_sym_8746 x (e / 4) 0 hδ a hx
  have h1 : dist u (z.aux_decl_133 a) ≤ e / 4 := by
    have hl := (aux_sym_6440.of_nnreal_lem_366 a).dist_le_mul (z.aux_decl_82 (e / 4) 0 hδ) z
    have hr := aux_sym_6440.dist_le_lem_299 hδ (θ := 0) z
    rw [hm, Real.sqrt_one, mul_one] at hr
    simp only [NNReal.coe_one, one_mul] at hl
    calc dist u (z.aux_decl_133 a) ≤ dist (z.aux_decl_82 (e / 4) 0 hδ) z := hl
      _ = dist z (z.aux_decl_82 (e / 4) 0 hδ) := dist_comm _ _
      _ ≤ e / 4 := hr
  have h2 : dist z (z.aux_decl_133 a) ≤ 4 * e / 7 := by
    have hc := (aux_lem_14043 (W := w.W) hx).dist_of_nnreal_lem_2 hn ha0 (k := 2) (by norm_num)
    have aux_sym_6589 : (a : ℝ) ^ 2 * (2 * (2 : ℕ) * N ^ 2 / (a : ℝ) ^ 2) ^ 2 = (4 * e / 7) ^ 2 := by
      rw [h_step_19706]; field_simp; ring
    rw [aux_sym_6589] at hc
    nlinarith [dist_nonneg (x := z) (y := z.aux_decl_133 a)]
  have hdu : dist u z ≤ e / 4 + 4 * e / 7 := by
    calc dist u z ≤ dist u (z.aux_decl_133 a) + dist (z.aux_decl_133 a) z := dist_triangle _ _ _
      _ ≤ e / 4 + 4 * e / 7 := by rw [dist_comm (z.aux_decl_133 a) z]; linarith
  obtain ⟨hc1, aux_sym_514⟩ := dist_le_lem_184 hm u h_step_18726
  have h_step_9279 : e ≤ 3 * N ^ 2 / e := by
    rw [le_div_iff₀ he]; nlinarith
  refine ⟨u.aux_sym_2728, (Ext.IsRat.aux_sym_2728 hfin (of_nnreal_lem_88 a _)).mono ?_ ?_, ?_⟩
  · rw [h_step_19706]
    have : |u.aux_sym_181| ≤ e := by linarith
    have h_step_42554 : 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e := by ring
    linarith
  · have : aux_sym_2804 z + e / 4 ≤ N + 1 := by linarith
    exact le_trans hD (mul_le_mul_of_nonneg_left this aux_sym_10160)
  · linarith

theorem aux_lem_15272 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.aux_sym_49 (aux_sym_9505 w.W Z) (10 * N ^ 2 / e) (w.aux_sym_9065 * (N + 1)) e := by
  have hn : aux_sym_2804 (aux_sym_9505 w.W Z) ≤ N := by
    have h2 := aux_eq_lem_12804 (W := w.W) aux_sym_5944
    have h0 := aux_sym_6881 (aux_sym_9505 w.W Z)
    nlinarith
  exact aux_lem_18208 w (aux_lem_15041 aux_sym_5944) hN he he1 hn

theorem aux_lem_17305 (B : aux_sym_788) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : aux_sym_2804 (B.aux_sym_191 w.W) ≤ N) :
    w.aux_sym_49 (B.aux_sym_191 w.W) (10 * N ^ 2 / e) (w.aux_sym_9065 * (N + 1)) e := by
  have hneg : B.aux_sym_191 w.W = B.g • w.W.F (aux_sym_1917.aux_sym_8411 ⊤ B.I) := rfl
  have hg : aux_sym_2804 (B.g • w.W.F (aux_sym_1917.aux_sym_8411 ⊤ B.I)) = aux_sym_2804 (w.W.F (aux_sym_1917.aux_sym_8411 ⊤ B.I)) := by
    have h := _root_.dist_smul B.g (w.W.F (aux_sym_1917.aux_sym_8411 ⊤ B.I)) (0 : w.W.M.F)
    rw [aux_sym_9332] at h
    exact h
  have hn' : aux_sym_2804 (w.W.F (aux_sym_1917.aux_sym_8411 ⊤ B.I)) ≤ N := by rw [← hg, ← hneg]; exact hn
  rw [hneg]
  exact AuxNs1686.aux_sym_49.g w (aux_lem_18208 w (of_finset_lem_193 B.I) hN he he1 hn') B.g

theorem eq_of_nnreal_lem_132 (p : aux_sym_360 L) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, aux_sym_1797 → Γ j} (aux_sym_5944 : AuxNs2970 Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.auxDef_6224 p (aux_sym_4646 w.W Z t) = aux_sym_4646 (w.A.res p.1.P) Z t := by
  classical
  set W := w.W
  set ζ := aux_sym_4646 W Z t
  set μ := aux_sym_4646 (w.A.res p.1.P) Z t
  have hKL : ∃ α : L, α ≠ 0 ∧ α ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  have hKP : ∃ α : aux_sym_7243 p.1.P, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7243 p.1.P))
    exact ⟨α, fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
  have h_step_39879 : ∀ j, w.auxDef_6224 p (aux_sym_9505 W (Z j)) = aux_sym_9505 (w.A.res p.1.P) (Z j) := fun j =>
    AuxStruct6.aux_eq_lem_9831 w.toAuxStruct6 p _ (aux_lem_15041 (hL j))
  have hnr : ∀ y : W.M.F, aux_sym_2804 (w.auxDef_6224 p y) = aux_sym_2804 y := fun y => (AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 p y).2
  have hζ : aux_sym_2804 ζ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← aux_sym_2604]; exact eq_of_nnreal_lem_197 W hKL aux_sym_5944 hL t t
  have hμ : aux_sym_2804 μ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← aux_sym_2604]; exact eq_of_nnreal_lem_197 (w.A.res p.1.P) hKP aux_sym_5944 hL t t
  have hj : ∀ j, aux_sym_6129 ζ (aux_sym_9505 W (Z j)) = t j * H (Z j) := by
    intro j
    have h := eq_of_nnreal_lem_197 W hKL aux_sym_5944 hL t (Pi.single j 1)
    rw [eq_of_nnreal_lem_437, one_smul] at h
    rw [h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hip : ∑ j, (t j : ℝ) * t j * H (Z j) ≤ aux_sym_6129 (w.auxDef_6224 p ζ) μ := by
    calc ∑ j, (t j : ℝ) * t j * H (Z j) = ∑ j, (t j : ℝ) * aux_sym_6129 ζ (aux_sym_9505 W (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hj]; ring
      _ ≤ ∑ j, (t j : ℝ) * aux_sym_6129 (w.auxDef_6224 p ζ) (w.auxDef_6224 p (aux_sym_9505 W (Z j))) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (aux_sym_5890.aux_le_lem_2150 (w.res p) _ _) (t j).coe_nonneg
      _ = ∑ j, aux_sym_6129 (w.auxDef_6224 p ζ) (t j • aux_sym_9505 (w.A.res p.1.P) (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h_step_39879 j, eq_of_nnreal_lem_359]
      _ ≤ aux_sym_6129 (w.auxDef_6224 p ζ) μ := sum_lem_175 _ _ _
  have hd : dist (w.auxDef_6224 p ζ) μ ^ 2 ≤ 0 := by
    rw [aux_sym_10020.dist_lem, hnr, hζ, hμ]; linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w.auxDef_6224 p ζ) (y := μ)])

end aux_sym_9833.Field.AuxNs305
