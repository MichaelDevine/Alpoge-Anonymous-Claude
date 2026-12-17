module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldExists22
public import Proofs.Galois.GaloisNumberFieldMatrix34
public import Proofs.Galois.GaloisNumberFieldNnreal22
public import Proofs.Galois.GaloisNumberFieldDistLe42
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasurableMeasureIntegralEq38
import Proofs.Measure.MeasureIntegralEventually2
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasureFilterDistLe15
import Proofs.Measure.MeasureFilterContinuousEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace GaloisNumberFieldNs22
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_1852 (h : Ext L) : aux_sym_127 (h.W.M.Sub Unit) = 1 := by
  rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass

theorem aux_le_lem_4177 (h : Ext L) (p : aux_sym_360 L) : 0 ≤ h.logCardDef_9 p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

def aux_sym_1249 (h : AuxStruct6 L) : h.AuxNs3 := ⟨∅, fun _ => AuxNs423.o, fun p => (h.aux_sym_195 p).aux_eq_zero_lem_1065⟩

theorem aux_eq_lem_7248 (h : AuxStruct6 L) (y : h.W.M.F) : h.aux_sym_7532 (aux_sym_1249 h) y = h.aux_decl_136 y := by
  simp [AuxStruct6.aux_sym_7532, aux_sym_1249]

theorem dist_le_lem_43 (h : AuxStruct6 L) (p : aux_sym_360 L) (y y' : h.W.M.F) (n : (h.aux_sym_195 p).T.toAuxStruct262.X)
    (hn : (h.aux_sym_195 p).aux_sym_10069 n = 0) :
    |(h.aux_sym_195 p).b y n - (h.aux_sym_195 p).b y' n| ≤ dist y y' * dist n AuxNs423.o := by
  have key := ((h.aux_sym_195 p).dist_nnreal_eq_zero_lem y y').2.2.2.2 n AuxNs423.o hn (h.aux_sym_195 p).aux_eq_zero_lem_1065
  simp only [(h.aux_sym_195 p).aux_eq_zero_lem_492, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (aux_sym_6440.dist_le_lem_184 (aux_sym_1852 h.toExt) y y') dist_nonneg)

theorem dist_le_lem_124 (h : AuxStruct6 L) (ν : h.AuxNs3) (y y' : h.W.M.F) (K : ℝ) (hK : h.aux_decl_136 y' ≤ h.aux_decl_136 y + K) :
    h.aux_sym_7532 ν y' ≤ h.aux_sym_7532 ν y + K + dist y' y * h.distSumDef ν := by
  unfold AuxStruct6.aux_sym_7532 AuxStruct6.distSumDef
  have key : ∑ p ∈ ν.supp, h.logCardDef_9 p * (h.aux_sym_195 p).b y (ν.n p) -
      ∑ p ∈ ν.supp, h.logCardDef_9 p * (h.aux_sym_195 p).b y' (ν.n p) ≤
      dist y' y * ∑ p ∈ ν.supp, h.logCardDef_9 p * dist (ν.n p) AuxNs423.o := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hb := dist_le_lem_43 h p y y' (ν.n p) (ν.aux_sym_10069 p)
    rw [dist_comm y y'] at hb
    have hw := aux_le_lem_4177 h.toExt p
    calc h.logCardDef_9 p * (h.aux_sym_195 p).b y (ν.n p) - h.logCardDef_9 p * (h.aux_sym_195 p).b y' (ν.n p)
        = h.logCardDef_9 p * ((h.aux_sym_195 p).b y (ν.n p) - (h.aux_sym_195 p).b y' (ν.n p)) := by ring
      _ ≤ h.logCardDef_9 p * (dist y' y * dist (ν.n p) AuxNs423.o) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hw
      _ = dist y' y * (h.logCardDef_9 p * dist (ν.n p) AuxNs423.o) := by ring
  linarith

theorem of_finset_lem_184 {h : Ext L} {K K' : Finset aux_sym_247} {x : h.W.M.F} (hK : K ⊆ K') (hx : AuxNs6681 K x) :
    AuxNs6681 K' x :=
  fun g I' hg hd => hx g I' hg (hd.mono_left hK)

theorem of_finset_lem_85 {h : Ext L} {K : Finset aux_sym_247} {x : h.W.M.F} (hx : AuxNs6681 K x) : AuxNs6681 K x.aux_sym_2728 := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [AuxStruct53.aux_eq_lem_22] at e ⊢
  simp only [aux_sym_6440.aux_sym_2728, AuxStruct53.aux_eq_lem_2644, AuxStruct53.aux_eq_lem_14757, e]

theorem of_finset_lem_323 {h : Ext L} {K K' : Finset aux_sym_247} {x x' : h.W.M.F} (hx : AuxNs6681 K x) (hx' : AuxNs6681 K' x') :
    AuxNs6681 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := of_finset_lem_184 Finset.subset_union_left hx g I' hg hd
  have e' := of_finset_lem_184 Finset.subset_union_right hx' g I' hg hd
  rw [AuxStruct53.aux_eq_lem_22] at e e' ⊢
  rw [AuxStruct53.aux_eq_lem_10995, e, e']

theorem aux_le_lem_8841 (h : Ext L) (y : h.W.M.F) : aux_sym_2804 (aux_sym_10645 y) ≤ aux_sym_2804 y := by
  obtain ⟨hN, h_step_42552, -⟩ := h.dist_eq_lem_33 y
  have hip := (h.aux_iff_lem_2107 (h.aux_sym_267 y)).1 hN _ (h.eq_of_nnreal_lem_22 y y 0 1).1
  have hsq := aux_eq_lem_15214 (h.aux_sym_267 y) (aux_sym_10645 y)
  rw [← h_step_42552, hip] at hsq
  nlinarith [aux_sym_6881 (aux_sym_10645 y), aux_sym_6881 y, sq_nonneg (aux_sym_2804 (h.aux_sym_267 y))]

theorem dist_le_lem_297 (h : Ext L) (u u' : h.W.M.F) : aux_sym_2804 (aux_sym_10645 u) ≤ aux_sym_2804 (aux_sym_10645 u') + dist u u' :=
  AuxNs5947.aux_le_lem_2125 u u'

end GaloisNumberFieldNs22

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_exists_lem_409 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.distLogFinsetDef_5 aux_sym_9065 := by
  classical
  obtain ⟨c0, hc0⟩ := h.toExt.finset_card_eq_zero_lem
  obtain ⟨aux_sym_519, h_step_30259⟩ := h.aux_decl_805
  have hd : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have e := Module.finrank_pos (R := ℚ) (M := L)
    rw [Module.finrank_eq_card_basis h.b] at e
    exact_mod_cast e
  set aux_sym_1637 : ℝ := 8 * (Fintype.card h.D : ℝ) ^ 2 with h_step_36997
  have h_step_40315 : 8 ≤ aux_sym_1637 := by nlinarith
  set aux_sym_3389 := max aux_sym_519 0 with h_step_33266
  have aux_sym_989 : 0 ≤ aux_sym_3389 := le_max_right _ _
  have hB0 : h.logDef_47 aux_sym_3389 := h_step_30259 aux_sym_3389 (le_max_left _ _)
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := 1 + Real.log (8 * (aux_sym_1637 + 1)) / Real.log 2 with h_step_20107
  have h_step_10053 : 0 ≤ Real.log (8 * (aux_sym_1637 + 1)) := Real.log_nonneg (by nlinarith)
  have hM : 0 ≤ M := by positivity
  set K : ℝ := aux_sym_3389 * (aux_sym_1637 + 1) * M + |c0| / Real.log 2 with h_step_23840
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * aux_sym_1637 + 3 + K, fun aux_sym_9065 aux_sym_10160 => ?_⟩
  intro y R B δ I I₀ hy hI hR hδ hδ1
  clear_value aux_sym_1637 aux_sym_3389 M K
  have hm := GaloisNumberFieldNs22.aux_sym_1852 h.toExt
  have h_step_12408 : 0 ≤ R := by linarith
  set aux_sym_517 := aux_sym_2804 (aux_sym_10645 y) with h_step_44569
  have h_step_30046 : 0 ≤ aux_sym_517 := aux_sym_6881 _
  have h_step_54337 : aux_sym_517 ≤ R :=
    (GaloisNumberFieldNs22.aux_le_lem_8841 h.toExt y).trans (AuxNs6519.aux_le_lem_1753 hm h_step_12408 hy.range)
  obtain ⟨φ, J, h_step_10959, h_step_32964, h_step_9908, h_step_35628, h_step_4402, hN, h_step_11639⟩ := hc0 y I₀ hy.mean
  rw [← h_step_44569] at h_step_4402 h_step_11639
  set ε := δ / 8 with h_step_14735
  have hε : 0 < ε := by positivity
  set aux_sym_6736 := aux_sym_1637 * R + 2 * ε with h_step_28456
  obtain ⟨yr, h_step_40902, h_step_1888, h_step_18373, h_step_39257, h_step_29321⟩ :=
    GaloisNumberFieldNs55.dist_le_of_finset_lem_3 h.toExt (R' := aux_sym_6736) hε hy.fin hy.range (by nlinarith) hI
  obtain ⟨aux_sym_1453, h_step_35967, h_step_41810, h_step_6246, h_step_18097, h_step_11053⟩ :=
    GaloisNumberFieldNs55.dist_le_of_finset_lem_3 h.toExt (R' := aux_sym_6736) hε h_step_10959 h_step_4402 (by nlinarith) h_step_9908
  have h_step_43718 : ε ≤ aux_sym_6736 := by nlinarith
  clear_value aux_sym_517 ε aux_sym_6736
  have aux_sym_903 := hB0 yr aux_sym_1453 ε aux_sym_6736 hε h_step_43718 h_step_40902 h_step_35967 h_step_1888 h_step_41810 (GaloisNumberFieldNs22.aux_sym_1249 h) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero, GaloisNumberFieldNs22.aux_eq_lem_7248] at aux_sym_903
  set z := yr ⊞₂ aux_sym_1453 with h_step_4499
  have h_step_10735 : h.AuxNs1526 z := h.aux_lem_31526 h_step_40902 h_step_35967
  have h_step_27280 : aux_sym_740 z (2 * aux_sym_6736) := aux_sym_740.aux_lem_32987 ⟨h_step_1888.2.1, h_step_1888.2.2⟩ ⟨h_step_41810.2.1, h_step_41810.2.2⟩
  have h_step_28654 : |yr.aux_sym_181| ≤ 2 * ε := by
    have e := aux_sym_6440.dist_le_lem_339 hm yr y
    rw [hy.mean, sub_zero] at e
    linarith
  have h_step_5502 : |aux_sym_1453.aux_sym_181| ≤ 2 * ε := by
    have e := aux_sym_6440.dist_le_lem_339 hm aux_sym_1453 φ
    rw [h_step_32964, sub_zero] at e
    linarith
  have h_step_9658 : |z.aux_sym_181| ≤ 4 * ε := by
    rw [h_step_4499, aux_sym_6440.aux_eq_lem_2289]
    have := abs_add_le yr.aux_sym_181 aux_sym_1453.aux_sym_181
    linarith
  have hr := Ext.IsRat.aux_sym_2728 (h := h.toExt) h_step_10735 h_step_27280
  set x := y ⊞₂ φ with h_step_5469
  have hxm : x.aux_sym_181 = 0 := by rw [h_step_5469, aux_sym_6440.aux_eq_lem_2289, hy.mean, h_step_32964, add_zero]
  have h_step_24935 : dist z x ≤ 4 * ε := by
    have := dist_lem_19 yr aux_sym_1453 y φ
    linarith
  have h_step_11672 : dist z.aux_sym_2728 x ≤ 4 * ε := ((aux_sym_1256.dist_le_lem_184 hm z hxm).1).trans h_step_24935
  have h_step_27410 : aux_sym_2804 φ ≤ aux_sym_1637 * aux_sym_517 := AuxNs6519.aux_le_lem_1753 hm (by positivity) h_step_4402
  have h_step_24552 : dist x y = aux_sym_2804 φ := by rw [dist_comm]; exact dist_eq_lem_127 y φ
  have hdist : dist z.aux_sym_2728 y ≤ aux_sym_1637 * aux_sym_517 + 4 * ε := by
    have := dist_triangle z.aux_sym_2728 x y
    linarith
  have h_step_48115 : aux_sym_10645 x = 0 := (aux_sym_1256.aux_iff_lem_2107 x).1 hN
  have h_step_11788 : aux_sym_2804 (aux_sym_10645 z.aux_sym_2728) ≤ 4 * ε := by
    have := GaloisNumberFieldNs22.dist_le_lem_297 h.toExt z.aux_sym_2728 x
    rw [h_step_48115, aux_eq_zero_lem_2150] at this
    linarith
  set Λ := Real.log (2 * R / δ) with h_step_35466
  have hΛ : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have h_step_24673 : 0 ≤ Λ := h_step_11388.le.trans hΛ
  clear_value Λ
  have h_step_34907 : 2 * ε ≤ R := by rw [h_step_14735]; linarith
  have h_step_55716 : aux_sym_6736 ≤ (aux_sym_1637 + 1) * R := by rw [h_step_28456]; linarith
  have h_step_27035 : 0 < aux_sym_6736 := hε.trans_le h_step_43718
  have aux_sym_9303 : Real.log (2 * aux_sym_6736 / ε) ≤ Real.log (8 * (aux_sym_1637 + 1)) + Λ := by
    rw [h_step_35466, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    calc 2 * aux_sym_6736 / ε = 16 * aux_sym_6736 / δ := by rw [h_step_14735]; field_simp; ring
      _ ≤ 16 * ((aux_sym_1637 + 1) * R) / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
      _ = 8 * (aux_sym_1637 + 1) * (2 * R / δ) := by    ring
  have hL2 : Real.log (8 * (aux_sym_1637 + 1)) ≤ Real.log (8 * (aux_sym_1637 + 1)) / Real.log 2 * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h_step_11388]
    exact mul_le_mul_of_nonneg_left hΛ h_step_10053
  have hL : Real.log (2 * aux_sym_6736 / ε) ≤ M * Λ := by
    calc Real.log (2 * aux_sym_6736 / ε) ≤ Real.log (8 * (aux_sym_1637 + 1)) + Λ := aux_sym_9303
      _ ≤ Real.log (8 * (aux_sym_1637 + 1)) / Real.log 2 * Λ + Λ := by linarith
      _ = M * Λ := by rw [h_step_20107]; ring
  have h_step_14704 : 0 ≤ Real.log (2 * aux_sym_6736 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h_step_46938 : 0 ≤ aux_sym_1637 + 1 := by linarith only [h_step_40315]
  have h_step_3400 : aux_sym_3389 * aux_sym_6736 * Real.log (2 * aux_sym_6736 / ε) ≤ aux_sym_3389 * (aux_sym_1637 + 1) * M * (R * Λ) := by
    calc aux_sym_3389 * aux_sym_6736 * Real.log (2 * aux_sym_6736 / ε) ≤ aux_sym_3389 * ((aux_sym_1637 + 1) * R) * (M * Λ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_step_55716 aux_sym_989) hL h_step_14704 (mul_nonneg aux_sym_989 (mul_nonneg h_step_46938 h_step_12408))
      _ = aux_sym_3389 * (aux_sym_1637 + 1) * M * (R * Λ) := by ring
  have h_step_6530 : h.aux_decl_136 aux_sym_1453 ≤ |c0| / Real.log 2 * (R * Λ) := by
    have h1 : c0 * aux_sym_517 ≤ |c0| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) h_step_30046).trans (mul_le_mul_of_nonneg_left h_step_54337 (abs_nonneg _))
    have h2 : |c0| * R ≤ |c0| / Real.log 2 * (R * Λ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_step_11388]
      have e := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (abs_nonneg c0) h_step_12408)
      have e' : |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e
      calc |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e'
        _ = |c0| * (R * Λ) := by ring
    linarith only [h1, h2, h_step_18097, h_step_11639]
  have h_step_33656 : 0 ≤ R * Λ := mul_nonneg h_step_12408 h_step_24673
  have h_step_20591 : K ≤ aux_sym_9065 := by linarith only [aux_sym_10160, h_step_40315, hK]
  have h_step_3056 : h.aux_decl_136 z ≤ h.aux_decl_136 y + aux_sym_9065 * R * Λ := by
    have e2 : K * (R * Λ) ≤ aux_sym_9065 * (R * Λ) := mul_le_mul_of_nonneg_right h_step_20591 h_step_33656
    have aux_sym_7858 : K * (R * Λ) = aux_sym_3389 * (aux_sym_1637 + 1) * M * (R * Λ) + |c0| / Real.log 2 * (R * Λ) := by rw [h_step_23840]; ring
    have : aux_sym_9065 * R * Λ = aux_sym_9065 * (R * Λ) := by ring
    rw [this]
    linarith only [e2, aux_sym_7858, aux_sym_903, h_step_39257, h_step_6530, h_step_3400]
  have h_step_43670 : h.aux_decl_136 z.aux_sym_2728 ≤ h.aux_decl_136 y + aux_sym_9065 * R * Λ := hr.ht.trans h_step_3056
  have hcR : (2 * aux_sym_1637 + 3) * R ≤ aux_sym_9065 * R := mul_le_mul_of_nonneg_right (by linarith only [aux_sym_10160, hK]) h_step_12408
  have h_step_39646 : aux_sym_1637 * aux_sym_517 ≤ aux_sym_9065 * aux_sym_517 := mul_le_mul_of_nonneg_right (by linarith only [aux_sym_10160, hK, h_step_40315]) h_step_30046
  have h_step_12429 : 8 * ε = δ := by rw [h_step_14735]; ring
  refine ⟨z.aux_sym_2728, J, h_step_35628, GaloisNumberFieldNs22.of_finset_lem_85 (GaloisNumberFieldNs22.of_finset_lem_323 h_step_18373 h_step_6246), ?_, ?_, ?_, ?_⟩
  · refine hr.mono ?_ ?_
    · have e : 2 * aux_sym_6736 = 2 * (aux_sym_1637 * R) + 4 * ε := by rw [h_step_28456]; ring
      linarith only [e, h_step_9658, hcR, h_step_12429, hδ1, hR]
    · linarith only [hy.ht, h_step_3056]
  · linarith only [hdist, h_step_39646, h_step_12429, hε]
  · linarith only [h_step_11788, h_step_12429, hε]
  · intro ν
    exact GaloisNumberFieldNs22.dist_le_lem_124 h ν y z.aux_sym_2728 _ h_step_43670

end AuxStruct6


end aux_sym_9833.Field
