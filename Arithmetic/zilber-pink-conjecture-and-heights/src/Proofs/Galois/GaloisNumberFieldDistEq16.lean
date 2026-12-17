module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Metric.DistLogNnrealEq6
public import Proofs.Measure.MeasureIntegrableIntegralLe53
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasureFilterDistLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_eq_lem_11219 (ν : h.AuxNs3) (y : h.W.M.F) : h.aux_sym_7532 ν y = h.aux_decl_136 y - aux_sym_2836 ν y := rfl

theorem aux_eq_lem_2794 (y : h.W.M.F) : h.aux_decl_136 y.aux_sym_2728 = h.aux_decl_136 y := by
  have e := h.eq_of_nnreal_lem_178 1 (-y.aux_sym_181) y
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [aux_sym_6440.aux_sym_2728]
  exact e

private theorem aux_eq_lem_3957 : aux_sym_127 (h.W.M.Sub Unit) = 1 := by
  rw [aux_sym_3844.aux_sym_10508]
  exact h.W.mass

private theorem aux_le_lem_8551 (p : aux_sym_360 L) : 0 ≤ h.logCardDef_9 p := by
  unfold Ext.logCardDef_9
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

variable {h}

theorem aux_eq_lem_15737 (ν : h.AuxNs3) (y : h.W.M.F) : aux_sym_2836 ν y.aux_sym_2728 = aux_sym_2836 ν y := by
  unfold aux_sym_2836
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := (h.aux_sym_195 p).aux_sym_1544 1 (-y.aux_sym_181) y (ν.n p)
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [aux_sym_6440.aux_sym_2728, e]

variable (h) in
theorem aux_eq_lem_16173 (ν : h.AuxNs3) (y : h.W.M.F) : h.aux_sym_7532 ν y.aux_sym_2728 = h.aux_sym_7532 ν y := by
  rw [aux_eq_lem_11219, aux_eq_lem_11219, aux_eq_lem_2794, aux_eq_lem_15737]

theorem aux_le_lem_9430 (ν : h.AuxNs3) : 0 ≤ h.distSumDef ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (aux_le_lem_8551 h p) dist_nonneg

theorem dist_le_lem_314 (ν : h.AuxNs3) (y y' : h.W.M.F) :
    |aux_sym_2836 ν y - aux_sym_2836 ν y'| ≤ dist y y' * h.distSumDef ν := by
  unfold aux_sym_2836 AuxStruct6.distSumDef
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw : 0 ≤ h.logCardDef_9 p := aux_le_lem_8551 h p
  have key := ((h.aux_sym_195 p).dist_nnreal_eq_zero_lem y y').2.2.2.2 (ν.n p) AuxNs423.o (ν.aux_sym_10069 p) (h.aux_sym_195 p).aux_eq_zero_lem_1065
  simp only [(h.aux_sym_195 p).aux_eq_zero_lem_492, sub_zero] at key
  have hc : dist y.aux_sym_2728 y'.aux_sym_2728 ≤ dist y y' := aux_sym_6440.dist_le_lem_184 (aux_eq_lem_3957 h) y y'
  calc |h.logCardDef_9 p * (h.aux_sym_195 p).b y (ν.n p) - h.logCardDef_9 p * (h.aux_sym_195 p).b y' (ν.n p)|
      = h.logCardDef_9 p * |(h.aux_sym_195 p).b y (ν.n p) - (h.aux_sym_195 p).b y' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.logCardDef_9 p * (dist y y' * dist (ν.n p) AuxNs423.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) hw
    _ = dist y y' * (h.logCardDef_9 p * dist (ν.n p) AuxNs423.o) := by ring

theorem dist_eq_lem_156 (y : h.W.M.F) : dist y.aux_sym_2728 y = |y.aux_sym_181| := by
  rw [dist_comm]
  exact AuxNs1028.AuxNs2793.dist_eq_lem_154 (aux_eq_lem_3957 h) y

theorem of_finset_lem_230 {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) : (aux_sym_4518 s p).aux_sym_181 = ∑ i ∈ s, (p i).aux_sym_181 := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).aux_sym_181 = (l.map aux_sym_6440.aux_sym_181).sum := by
    intro l
    induction l with
    | nil => simpa using aux_sym_6440.aux_sym_8397
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, aux_sym_6440.aux_eq_lem_2289, ih]
  unfold aux_sym_4518
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem aux_sym_4556 (p : aux_sym_360 L) (n : (h.aux_sym_195 p).T.toAuxStruct262.X) : (h.aux_sym_195 p).b 0 n = 0 := by
  have e := (h.aux_sym_195 p).aux_sym_1544 0 0 (0 : h.W.M.F) n
  rw [aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_6440.aux_eq_lem_6083, NNReal.coe_zero, zero_mul] at e
  exact e

variable (h) in
theorem aux_eq_zero_lem_1596 (ν : h.AuxNs3) : h.aux_sym_7532 ν 0 = 0 := by
  rw [aux_eq_lem_11219, h.aux_eq_zero_lem_2119]
  simp [aux_sym_2836, aux_sym_4556]

end Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem dist_le_lem_91 {x : w.W.M.F} {R B e δ : ℝ} (hx : w.aux_sym_49 x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.W.M.F, w.AuxNs1526 q ∧ AuxNs3783 q δ (R + 2) ∧ w.aux_decl_136 q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.aux_sym_181| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, h_step_47938⟩ := hy.aux_decl_82 hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], h_step_47938⟩

theorem log_list_le_lem {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.W.M.F, l.length ≤ N → (∀ q ∈ l, w.AuxNs1526 q ∧ AuxNs3783 q δ (R + 2)) →
      w.AuxNs1526 (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → AuxNs3783 (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : w.AuxNs3, w.aux_sym_7532 ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.aux_sym_7532 ν)).sum + l.length * (w.aux_sym_9065 * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨Ext.IsRat.aux_sym_256.fin, fun h => absurd rfl h, fun ν => ?_⟩
    simp [aux_eq_zero_lem_1596]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have aux_sym_6639 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hc : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
    have hK : 0 ≤ w.aux_sym_9065 * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (mul_nonneg hc (by linarith)) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    by_cases hnil : l = []
    · subst hnil
      refine ⟨by simpa using hx.1, fun _ => by simpa using hx.2, fun ν => ?_⟩
      simp only [List.foldr_cons, List.foldr_nil, aux_sym_4274, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.length_cons, List.length_nil]
      push_cast
      linarith
    · have hm := hl.2.1 hnil
      have h_step_48586 : (l.length : ℝ) * (R + 2) ≤ S := by
        rw [hS]
        have : (l.length : ℝ) ≤ N := by exact_mod_cast (by omega : l.length ≤ N)
        nlinarith
      refine ⟨w.aux_lem_31526 hx.1 hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := AuxNs3783.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.fld_2853.box x (l.foldr (· ⊞₂ ·) 0) δ S hδ (by linarith) hx.1 hl.1 (AuxNs3783.mono' hx.2 aux_sym_6639)
          (AuxNs3783.mono' hm h_step_48586) ν ∅ (by simp)
        simp only [Finset.sum_empty, add_zero] at h
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end aux_sym_9833.Field.AuxNs305
