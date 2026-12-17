module

public import Proofs.Galois.GaloisNumberFieldLog5
import Proofs.Measure.MeasureIntegrableGalois
import Proofs.Galois.GaloisNumberFieldNnreal12
import Proofs.Galois.GaloisNumberFieldDist3
import Proofs.Measure.MeasureIntegralFilterIff2
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureSubgroupFinsetEq
import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966.AuxNs4248
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs75

theorem aux_lem_4672 (h : Ext L) (g : aux_sym_4202 aux_sym_247) {y : h.W.M.F} {δ R : ℝ} (hy : AuxNs3783 y δ R) :
    AuxNs3783 (h.W.aux_sym_192 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [AuxStruct53.aux_sym_4406, AuxStruct53.aux_sym_4406, ← h1 a]
  · rw [AuxStruct53.aux_sym_4406, h2]; simp
  · rw [AuxStruct53.aux_sym_4406, h3 a ha]; simp

theorem of_finset_lem_323 {h : Ext L} {I : Finset aux_sym_247} {y z : h.W.M.F} (hy : AuxNs6681 I y) (hz : AuxNs6681 I z) :
    AuxNs6681 I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [AuxStruct53.aux_eq_lem_22] at e e' ⊢
  rw [AuxStruct53.aux_eq_lem_10995, e, e']

def finsetDef_165 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) : AuxNs880 S :=
  ⟨s, fun _ => AuxNs423.o, fun p => (S p).aux_sym_195.aux_eq_zero_lem_1065⟩

theorem eq_of_finset_lem_101 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L))
    (y : h.W.M.F) : (finsetDef_165 S s).aux_sym_9779 y = aux_sym_4240 S s y := by
  simp only [AuxNs880.aux_sym_9779, aux_sym_4240, finsetDef_165]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : (S p).b y AuxNs423.o = 0 := (S p).aux_sym_195.aux_eq_zero_lem_492 y
  rw [e, add_zero]

end GaloisNumberFieldNs75

theorem aux_decl_394 {h : AuxStruct6 L} {aux_sym_9065 : ℝ} (hB : h.logDef_47 aux_sym_9065) {c : FinsetStruct h.toExt} (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p)
    (s : Finset (aux_sym_360 L)) {w : h.W.M.F} {I : Finset aux_sym_247} {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hw : h.AuxNs1526 w) (hI : AuxNs6681 I w) (hM : AuxNs3783 w δ r) :
    ∃ (w' : h.W.M.F) (I' : Finset aux_sym_247), h.AuxNs1526 w' ∧ AuxNs6681 I' w' ∧ AuxNs3783 w' δ (2 * r) ∧
      aux_sym_4240 S s w' ≤ 2 * aux_sym_4240 S s w + aux_sym_9065 * r * Real.log (2 * r / δ) ∧
      aux_sym_2804 (aux_sym_10645 w') ≤ 2 * aux_sym_2804 (aux_sym_10645 w) ∧ aux_sym_2804 w' ^ 2 ≤ 2 * aux_sym_2804 w ^ 2 + 2 * aux_sym_2804 (aux_sym_10645 w) ^ 2 := by
  classical
  obtain ⟨g, I₂, hI₂, hex⟩ := finset_exists_lem_3 I I
  have hud : g • w = h.W.aux_sym_192 g w := AuxStruct53.aux_eq_lem_22 h.W g w
  have huF : h.AuxNs1526 (g • w) := hud ▸ h.toExt.aux_lem_31271 g hw
  have h_step_25400 : AuxNs3783 (g • w) δ r := hud ▸ GaloisNumberFieldNs75.aux_lem_4672 h.toExt g hM
  have h_step_31596 : AuxNs6681 I₂ (g • w) := by
    have e := AuxNs6681.aux_sym_8974 (I := ∅) (by simpa using hI) hex (by simp)
    simpa using e
  have h_step_4738 : Disjoint I I₂ := (hI₂.mono_right Finset.subset_union_left).symm
  have hpu : aux_sym_10645 (g • w) = aux_sym_10645 w := (h.toExt.eq_of_nnreal_lem_22 w w 0 g).2.2.2
  refine ⟨w ⊞₂ g • w, I ∪ I₂, h.toExt.aux_lem_31526 hw huF, ?_, ?_, ?_, ?_, ?_⟩
  · exact GaloisNumberFieldNs75.of_finset_lem_323 (hI.mono Finset.subset_union_left) (h_step_31596.mono Finset.subset_union_right)
  · rw [two_mul]
    exact AuxNs3783.box hδ hM h_step_25400
  · have aux_sym_903 := AuxNs2966.log_le_lem_733 (GaloisNumberFieldNs75.finsetDef_165 S s) hB hδ hδr hw huF hM h_step_25400
    rw [GaloisNumberFieldNs75.eq_of_finset_lem_101, GaloisNumberFieldNs75.eq_of_finset_lem_101, GaloisNumberFieldNs75.eq_of_finset_lem_101] at aux_sym_903
    have hh : h.aux_decl_136 (g • w) = h.aux_decl_136 w := by rw [hud]; exact h.toExt.aux_eq_lem_13898 g hw
    have hu : aux_sym_4240 S s (g • w) = aux_sym_4240 S s w := by
      simp only [aux_sym_4240, hh, (S _).aux_sym_10282]
    linarith
  · rw [(h.toExt.eq_of_nnreal_lem_22 w (g • w) 1 g).2.1, hpu]
    have e := aux_eq_lem_15214 (aux_sym_10645 w) (aux_sym_10645 w)
    rw [aux_sym_2604] at e
    nlinarith [aux_sym_6881 (aux_sym_10645 w ⊞₂ aux_sym_10645 w), aux_sym_6881 (aux_sym_10645 w)]
  · have aux_sym_8200 := h.toExt.aux_decl_263 I I₂ h_step_4738 w w (g • w) (g • w) hI hI h_step_31596 h_step_31596
    have h_step_13830 : aux_sym_2804 (g • w) ^ 2 = aux_sym_2804 w ^ 2 := by
      rw [← aux_sym_2604, ← aux_sym_2604, hud, AuxStruct53.aux_eq_lem_13580]
    have hip : aux_sym_6129 w (g • w) = aux_sym_2804 (aux_sym_10645 w) ^ 2 := by rw [aux_sym_8200.2.1, hpu, aux_sym_2604]
    rw [aux_eq_lem_15214, h_step_13830, hip]
    linarith

end aux_sym_10207.AuxNs2966.AuxNs4248
