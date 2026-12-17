module
public import Proofs.Measure.MeasureGaloisNumberField363
import Proofs.Galois.GaloisNumberFieldMatrix42
import Proofs.Measure.MeasurableMeasureIntegrableEq42
import Proofs.Measure.MeasurableMeasureIntegrableLe44
import Proofs.Measure.MeasureIntegrableIntegralLe42
import Proofs.Finset.FinsetMod34
import Proofs.Measure.MeasureIntegrableGaloisEq2
import Proofs.Measure.MeasureGaloisNumberFieldEq154
import Proofs.Measure.MeasureGaloisNumberField325
import Proofs.Topology.FilterContinuousDistMem2
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasurableMeasureIntegralIff3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.MeasureGaloisNs125
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) (p : aux_sym_360 L) {y z : h.W.M.F}

theorem aux_eq_lem_10165 : aux_sym_4249.aux_sym_127 (h.W.M.Sub Unit) = 1 := aux_sym_3844.aux_sym_10508.trans h.W.mass

theorem aux_eq_lem_14301 (q : aux_sym_360 L) : aux_sym_4249.aux_sym_127 ((h.A.res q.1.P).M.Sub Unit) = 1 :=
  aux_sym_3844.aux_sym_10508.trans (h.A.res q.1.P).mass

theorem dist_lem {X : Type*} [MetricSpace X] [aux_sym_10020 X] (a b : X) :
    dist a b ^ 2 = aux_sym_2804 a ^ 2 + aux_sym_2804 b ^ 2 - 2 * aux_sym_6129 a b := by
  unfold aux_sym_6129; ring

theorem dist_lem_18 (q : aux_sym_360 L) (y z : h.W.M.F) :
    dist (h.auxDef_6224 q (y ⊞₂ z)) (h.auxDef_6224 q y ⊞₂ h.auxDef_6224 q z) ^ 2 +
        2 * (aux_sym_6129 (h.auxDef_6224 q y).aux_sym_2728 (h.auxDef_6224 q z).aux_sym_2728 - aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728) =
      2 * (aux_sym_2804 (h.auxDef_6224 q y ⊞₂ h.auxDef_6224 q z).aux_sym_2728 ^ 2 -
        aux_sym_6129 (h.auxDef_6224 q (y ⊞₂ z)).aux_sym_2728 (h.auxDef_6224 q y ⊞₂ h.auxDef_6224 q z).aux_sym_2728) := by
  have hW := aux_eq_lem_10165 h
  have hR := aux_eq_lem_14301 h q
  obtain ⟨m1, n1⟩ := MeasureGaloisNs98.aux_eq_lem_3563 h q y
  obtain ⟨aux_sym_1112, aux_sym_6544⟩ := MeasureGaloisNs98.aux_eq_lem_3563 h q z
  obtain ⟨aux_sym_9946, aux_sym_1186⟩ := MeasureGaloisNs98.aux_eq_lem_3563 h q (y ⊞₂ z)
  have mv : (h.auxDef_6224 q y ⊞₂ h.auxDef_6224 q z).aux_sym_181 = y.aux_sym_181 + z.aux_sym_181 := by rw [aux_sym_6440.aux_eq_lem_2289, m1, aux_sym_1112]
  have aux_sym_4542 : (h.auxDef_6224 q (y ⊞₂ z)).aux_sym_181 = y.aux_sym_181 + z.aux_sym_181 := by rw [aux_sym_9946, aux_sym_6440.aux_eq_lem_2289]
  have aux_sym_8407 := AuxNs3948.aux_eq_lem_15214 y z
  have aux_sym_6691 := AuxNs3948.aux_eq_lem_15214 (h.auxDef_6224 q y) (h.auxDef_6224 q z)
  rw [n1, aux_sym_6544] at aux_sym_6691
  simp only [aux_sym_6440.aux_eq_lem_6867 hR, aux_sym_6440.aux_eq_lem_6867 hW, aux_sym_6440.aux_eq_lem_10909 hR, mv, aux_sym_4542, m1, aux_sym_1112]
  rw [dist_lem, aux_sym_1186, aux_sym_8407]
  linear_combination -aux_sym_6691

theorem aux_eq_lem_10998 (hy : h.AuxNs1526 y) (hz : h.AuxNs1526 z) {R : ℝ} (hR : 0 < R) :
    dist (h.auxDef_6224 p (y ⊞₂ z)) (h.auxDef_6224 p y ⊞₂ h.auxDef_6224 p z) ^ 2 +
        2 * (aux_sym_6129 (h.auxDef_6224 p y).aux_sym_2728 (h.auxDef_6224 p z).aux_sym_2728 - aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728) = 8 * R * h.auxDef_958 p y z R := by
  rw [dist_lem_18, AuxStruct6.auxDef_958]
  field_simp
  ring

theorem dist_lem_5 (q : aux_sym_360 L) (y z : h.W.M.F) :
    dist y z ^ 2 = dist (h.auxDef_6224 q y) (h.auxDef_6224 q z) ^ 2 +
      2 * (aux_sym_6129 (h.auxDef_6224 q y).aux_sym_2728 (h.auxDef_6224 q z).aux_sym_2728 - aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728) := by
  obtain ⟨m1, n1⟩ := MeasureGaloisNs98.aux_eq_lem_3563 h q y
  obtain ⟨aux_sym_1112, aux_sym_6544⟩ := MeasureGaloisNs98.aux_eq_lem_3563 h q z
  rw [aux_sym_6440.aux_eq_lem_6867 (aux_eq_lem_14301 h q), aux_sym_6440.aux_eq_lem_6867 (aux_eq_lem_10165 h), m1, aux_sym_1112]
  unfold aux_sym_6129
  rw [n1, aux_sym_6544]
  ring

theorem dist_le_lem_271 (hy : h.AuxNs1526 y) (hz : h.AuxNs1526 z) {R : ℝ} (hR : 0 < R) :
    0 ≤ h.auxDef_958 p y z R ∧
      dist (h.auxDef_6224 p (y ⊞₂ z)) (h.auxDef_6224 p y ⊞₂ h.auxDef_6224 p z) ^ 2 ≤ 8 * R * h.auxDef_958 p y z R ∧
        dist y z ^ 2 ≤ dist (h.auxDef_6224 p y) (h.auxDef_6224 p z) ^ 2 + 8 * R * h.auxDef_958 p y z R := by
  have e := aux_eq_lem_10998 h p hy hz hR
  have i := MeasureGaloisNs222.aux_le_lem_10045 h p y z
  have d := dist_lem_5 h p y z
  have s := sq_nonneg (dist (h.auxDef_6224 p (y ⊞₂ z)) (h.auxDef_6224 p y ⊞₂ h.auxDef_6224 p z))
  have h_step_21241 : 0 ≤ 8 * R * h.auxDef_958 p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 h_step_21241, by linarith, by linarith⟩

theorem aux_le_lem_986 (hy : h.AuxNs1526 y) : 0 ≤ h.aux_decl_136 y := by
  unfold Ext.aux_decl_136
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.aux_le_lem_6387 _ (hy.2 a)

theorem aux_lem_6212 (hy : h.AuxNs1526 y) (hz : h.AuxNs1526 z) : h.AuxNs1526 (y ⊞₂ z) :=
  ⟨aux_sym_6440.aux_lem_12887 hy.1 hz.1, aux_sym_6440.aux_mem_lem_1495 (𝒟 := {U | h.W.AuxNs457 U})
    (fun s hs hsub => aux_sym_3844.aux_lem_2566 hs hsub) (fun s hs hsub => aux_sym_3844.aux_lem_10398 hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem aux_lem_26299 {x : h.W.M.F} {δ r S : ℝ} (hx : auxDef_4865 x δ r) (hr : r ≤ S) : AuxNs3783 x δ S := by
  refine ⟨hx.1, ?_, fun a ha => hx.2.2 a (by linarith)⟩
  have e := x.anti (show -S ≤ -r by linarith)
  rw [hx.2.1] at e
  exact top_unique e

def aux_sym_1249 : h.AuxNs3 := ⟨∅, fun _ => AuxNs423.o, fun q => (h.aux_sym_195 q).aux_eq_zero_lem_1065⟩

theorem aux_eq_lem_942 (x : h.W.M.F) : h.aux_sym_7532 (aux_sym_1249 h) x = h.aux_decl_136 x := by
  simp [AuxStruct6.aux_sym_7532, aux_sym_1249]

theorem dist_log_le_lem_22 {aux_sym_9065 : ℝ} (hB : h.logDef_47 aux_sym_9065) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : aux_sym_360 L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.AuxNs1526 (y' ⊞₂ z') ∧ aux_sym_740 (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.aux_decl_136 (y' ⊞₂ z') ≤ B + B' + aux_sym_9065 * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (aux_sym_360 L), ∑ q ∈ T, f q * h.logCardDef_9 q ≤ B + B' + aux_sym_9065 * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.auxDef_6224 q (y' ⊞₂ z')) (h.auxDef_6224 q y' ⊞₂ h.auxDef_6224 q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.auxDef_6224 q y') (h.auxDef_6224 q z') ^ 2 + 8 * S * f q := by
  have hW := aux_eq_lem_10165 h
  have h_step_12408 : 0 ≤ R := hy.range.aux_le_lem_111 hW
  have hS : 0 < S := by linarith
  obtain ⟨y', aux_sym_10730, my, h_step_40749, aux_sym_8322, -⟩ := MeasureIntegrableNs25.aux_decl_82 hy hδ (le_refl (R + 2 * δ))
  obtain ⟨z', aux_sym_403, aux_sym_7331, h_step_16013, aux_sym_9322, -⟩ := MeasureIntegrableNs25.aux_decl_82 hz hδ (le_refl (R' + 2 * δ))
  have fb := aux_lem_6212 h aux_sym_10730 aux_sym_403
  have key : ∀ s : Finset (aux_sym_360 L), h.aux_decl_136 (y' ⊞₂ z') + ∑ q ∈ s, h.logCardDef_9 q * h.auxDef_958 q y' z' S ≤
      h.aux_decl_136 y' + h.aux_decl_136 z' + aux_sym_9065 * S * Real.log (2 * S / δ) := by
    intro s
    have k := hB y' z' δ S hδ (by linarith) aux_sym_10730 aux_sym_403 (aux_lem_26299 h my hR) (aux_lem_26299 h aux_sym_7331 hR')
      (aux_sym_1249 h) s (by intro _ _ _ hq; simp [aux_sym_1249] at hq)
    simpa only [aux_eq_lem_942] using k
  refine ⟨y', z', fun q => h.auxDef_958 q y' z' S, aux_sym_8322, aux_sym_9322, fb, ?_, ?_, fun q => (dist_le_lem_271 h q aux_sym_10730 aux_sym_403 hS).1,
    ?_, fun q => (dist_le_lem_271 h q aux_sym_10730 aux_sym_403 hS).2⟩
  · have e : R + R' + 4 * δ = R + 2 * δ + (R' + 2 * δ) := by ring
    rw [e]
    exact my.2.box aux_sym_7331.2
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    linarith
  · intro T
    have k := key T
    have hn := aux_le_lem_986 h fb
    have e : ∑ q ∈ T, h.auxDef_958 q y' z' S * h.logCardDef_9 q = ∑ q ∈ T, h.logCardDef_9 q * h.auxDef_958 q y' z' S :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    linarith

end aux_sym_9833.Field.MeasureGaloisNs125
