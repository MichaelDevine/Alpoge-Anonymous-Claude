module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
import Proofs.Measure.MeasureIntegrableGalois
import Proofs.Galois.GaloisNumberFieldNnreal2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {c : FinsetStruct h.toExt}

namespace GaloisNumberFieldNs78

theorem of_finset_lem_323 {I : Finset aux_sym_247} {y z : h.W.M.F} (hy : AuxNs6681 I y) (hz : AuxNs6681 I z) :
    AuxNs6681 I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [AuxStruct53.aux_eq_lem_22] at e e' ⊢
  rw [AuxStruct53.aux_eq_lem_10995, e, e']

theorem aux_lem_11315 (g : aux_sym_4202 aux_sym_247) {y : h.W.M.F} {δ R : ℝ} (hy : AuxNs3783 y δ R) : AuxNs3783 (g • y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  rw [AuxStruct53.aux_eq_lem_22]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [AuxStruct53.aux_sym_4406, AuxStruct53.aux_sym_4406, h1 a]
  · rw [AuxStruct53.aux_sym_4406, h2, map_top]
  · rw [AuxStruct53.aux_sym_4406, h3 a ha, map_bot]

theorem aux_lem_6378 (g : aux_sym_4202 aux_sym_247) {y : h.W.M.F} (hy : h.AuxNs1526 y) : h.AuxNs1526 (g • y) := by
  rw [AuxStruct53.aux_eq_lem_22]
  exact Ext.aux_lem_31271 h.toExt g hy

end GaloisNumberFieldNs78

theorem log_le_lem_733 {S : ∀ p : aux_sym_360 L, AuxNs2966 h c p} (ν : AuxNs880 S) {aux_sym_9065 : ℝ} (hB : h.logDef_47 aux_sym_9065) {y z : h.W.M.F}
    {δ R : ℝ} (hδ : 0 < δ) (h_step_50717 : δ ≤ R) (hy : h.AuxNs1526 y) (hz : h.AuxNs1526 z) (h_step_9341 : AuxNs3783 y δ R)
    (h_step_52167 : AuxNs3783 z δ R) : ν.aux_sym_9779 (y ⊞₂ z) ≤ ν.aux_sym_9779 y + ν.aux_sym_9779 z + aux_sym_9065 * R * Real.log (2 * R / δ) := by
  obtain ⟨I, hI⟩ := Ext.AuxNs1526.aux_sym_6757 hy
  obtain ⟨J, aux_sym_5952⟩ := Ext.AuxNs1526.aux_sym_6757 hz
  obtain ⟨g, hg⟩ := c.spec (I ∪ J)
  have hyI : AuxNs6681 (I ∪ J) y := hI.mono Finset.subset_union_left
  have hzI : AuxNs6681 (I ∪ J) z := aux_sym_5952.mono Finset.subset_union_right
  choose n aux_sym_1930 hnb using fun p => (S p).link (ν.n p) (ν.aux_sym_10069 p)
  let τ : h.AuxNs3 := ⟨ν.supp, n, aux_sym_1930⟩
  have key : ∀ w : h.W.M.F, h.AuxNs1526 w → AuxNs6681 (I ∪ J) w → h.aux_sym_7532 τ (g • w) = ν.aux_sym_9779 w := by
    intro w hw hwI
    have hh : h.aux_decl_136 (g • w) = h.aux_decl_136 w := by
      rw [AuxStruct53.aux_eq_lem_22]; exact Ext.aux_eq_lem_13898 h.toExt g hw
    have hφ : c.φ w = g • w := hg w hwI
    unfold aux_sym_9833.Field.AuxStruct6.aux_sym_7532 AuxNs880.aux_sym_9779
    rw [hh]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    show h.logCardDef_9 p * (h.aux_sym_195 p).b (g • w) (n p) = _
    rw [← hφ]
    exact congrArg (h.logCardDef_9 p * ·) (hnb p w)
  have hB' := hB (g • y) (g • z) δ R hδ h_step_50717 (GaloisNumberFieldNs78.aux_lem_6378 g hy) (GaloisNumberFieldNs78.aux_lem_6378 g hz)
    (GaloisNumberFieldNs78.aux_lem_11315 g h_step_9341) (GaloisNumberFieldNs78.aux_lem_11315 g h_step_52167) τ ∅ (by simp)
  rw [Finset.sum_empty, add_zero] at hB'
  have aux_sym_903 : g • y ⊞₂ g • z = g • (y ⊞₂ z) := by
    simp only [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_10995]
  rw [aux_sym_903, key _ (Ext.aux_lem_31526 h.toExt hy hz) (GaloisNumberFieldNs78.of_finset_lem_323 hyI hzI), key y hy hyI,
    key z hz hzI] at hB'
  exact hB'

end aux_sym_10207.AuxNs2966
