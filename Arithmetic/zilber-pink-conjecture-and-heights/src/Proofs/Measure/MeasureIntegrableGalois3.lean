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
import Proofs.Measure.MeasureGaloisNumberFieldEq122

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem integrable_lem_16 (hy : h.AuxNs1526 y) : Integrable fun a => h.auxDef_6549 (y.step a) := MeasureIntegrableNs25.integrable_lem_16 h hy

theorem aux_sym_5700 (hy : h.AuxNs1526 y) : 0 ≤ h.aux_decl_136 y := MeasureIntegrableNs25.aux_sym_5700 h hy

theorem aux_eq_zero_lem_2119 : h.aux_decl_136 0 = 0 := MeasureIntegrableNs25.aux_eq_zero_lem_2119 h

theorem aux_eq_lem_13898 (g : aux_sym_4202 aux_sym_247) (hy : h.AuxNs1526 y) : h.aux_decl_136 (h.W.aux_sym_192 g y) = h.aux_decl_136 y := MeasureIntegrableNs25.aux_eq_lem_13898 h g hy

theorem eq_of_nnreal_lem_178 (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.aux_decl_136 ((ξ • y).aux_sym_366 c) = ξ * h.aux_decl_136 y :=
  MeasureIntegrableNs25.eq_of_nnreal_lem_178 h ξ c y

theorem aux_lem_9704 (hy : h.AuxNs1526 y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.aux_decl_136 (y.aux_decl_82 δ θ hδ) ≤ h.aux_decl_136 y := MeasureIntegrableNs25.aux_lem_9704 h hy hδ

theorem le_of_nnreal_lem_106 (hy : h.AuxNs1526 y) (a : ℝ≥0) : h.aux_decl_136 (y.aux_decl_133 a) ≤ h.aux_decl_136 y := MeasureIntegrableNs25.le_of_nnreal_lem_106 h hy a

theorem aux_lem_31271 (g : aux_sym_4202 aux_sym_247) (hy : h.AuxNs1526 y) : h.AuxNs1526 (h.W.aux_sym_192 g y) := MeasureIntegrableNs25.aux_lem_31271 h g hy

theorem aux_lem_6378 (ξ : ℝ≥0) (c : ℝ) (hy : h.AuxNs1526 y) : h.AuxNs1526 ((ξ • y).aux_sym_366 c) := MeasureIntegrableNs25.aux_lem_6378 h ξ c hy

theorem aux_lem_24330 {δ θ : ℝ} (hδ : 0 < δ) (hy : h.AuxNs1526 y) : h.AuxNs1526 (y.aux_decl_82 δ θ hδ) := MeasureIntegrableNs25.aux_lem_24330 h hδ hy

theorem of_nnreal_lem_326 (a : ℝ≥0) (hy : h.AuxNs1526 y) : h.AuxNs1526 (y.aux_decl_133 a) := MeasureIntegrableNs25.of_nnreal_lem_326 h a hy

theorem aux_lem_31526 (hy : h.AuxNs1526 y) (hz : h.AuxNs1526 z) : h.AuxNs1526 (y ⊞₂ z) := MeasureIntegrableNs25.aux_lem_31526 h hy hz

namespace IsRat
variable {h} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' :=
  MeasureIntegrableNs25.mono hr hR hB

theorem aux_sym_256 : h.IsRat 0 0 0 := MeasureIntegrableNs25.aux_sym_256

theorem aux_sym_192 (hr : h.IsRat y R B) (g : aux_sym_4202 aux_sym_247) : h.IsRat (h.W.aux_sym_192 g y) R B := MeasureIntegrableNs25.aux_sym_192 hr g

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := MeasureIntegrableNs25.smul hr c

theorem aux_sym_2728 (hy : h.AuxNs1526 y) (hR : aux_sym_740 y R) : h.IsRat y.aux_sym_2728 (R + |y.aux_sym_181|) (h.aux_decl_136 y) := MeasureIntegrableNs25.aux_sym_2728 hy hR

theorem aux_decl_133 (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.aux_decl_133 a).aux_sym_2728 (a + |(y.aux_decl_133 a).aux_sym_181|) B := MeasureIntegrableNs25.aux_decl_133 hr a

theorem aux_decl_82 (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.AuxNs1526 w ∧ auxDef_4865 w δ R' ∧ h.aux_decl_136 w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.aux_sym_181| ≤ 2 * δ :=
  MeasureIntegrableNs25.aux_decl_82 hr hδ hR

end IsRat

end Ext

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) (p : aux_sym_360 L) {y z : h.W.M.F}

theorem aux_lem_31005 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) : h.auxDef_6224 p (h.W.aux_sym_192 g y) = (h.A.res p.1.P).aux_sym_192 g (h.auxDef_6224 p y) :=
  MeasureGaloisNs98.aux_lem_31005 h p g y

theorem aux_eq_lem_3563 (y : h.W.M.F) : (h.auxDef_6224 p y).aux_sym_181 = y.aux_sym_181 ∧ aux_sym_2804 (h.auxDef_6224 p y) = aux_sym_2804 y :=
  MeasureGaloisNs98.aux_eq_lem_3563 h p y

theorem aux_lem_20003 (y z : h.W.M.F) : dist (h.auxDef_6224 p y) (h.auxDef_6224 p z) ≤ dist y z :=
  MeasureGaloisNs98.aux_lem_20003 h p y z

theorem aux_lem_19495 {δ R : ℝ} :
    (aux_sym_740 y R → aux_sym_740 (h.auxDef_6224 p y) R) ∧ (auxDef_4865 y δ R → auxDef_4865 (h.auxDef_6224 p y) δ R) :=
  MeasureGaloisNs98.aux_lem_19495 h p

theorem aux_eq_lem_9831 (x : aux_sym_1917 aux_sym_247) (hx : x.AuxNs392) : h.auxDef_6224 p (h.W.F x) = (h.A.res p.1.P).F x :=
  MeasureGaloisNs98.aux_eq_lem_9831 h p x hx

theorem aux_sym_3378 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) :
    (h.aux_sym_195 p).aux_sym_344 (h.W.aux_sym_192 g y) = (h.aux_sym_2198 p).aux_decl_812 g ((h.aux_sym_195 p).aux_sym_344 y) :=
  MeasureGaloisNs222.aux_sym_3378 h p g y

theorem aux_sym_1591 (g : aux_sym_4202 aux_sym_247) (z : h.W.M.F) (n : (h.aux_sym_195 p).T.toAuxStruct262.X) :
    (h.aux_sym_195 p).b (h.W.aux_sym_192 g z) ((h.aux_sym_2198 p).aux_decl_812 g n) = (h.aux_sym_195 p).b z n :=
  MeasureGaloisNs222.aux_sym_1591 h p g z n

theorem dist_eq_lem_26 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    dist ((h.aux_sym_195 p).aux_sym_344 (h.W.F x)) ((h.aux_sym_195 p).aux_sym_344 (h.W.F x')) = dist (h.W.F x).aux_sym_2728 (h.W.F x').aux_sym_2728 :=
  MeasureGaloisNs222.dist_eq_lem_26 h p hx hx'

theorem aux_le_lem_1175 (y z : h.W.M.F) : aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728 ≤ (h.aux_sym_195 p).b y ((h.aux_sym_195 p).aux_sym_344 z) :=
  MeasureGaloisNs222.aux_le_lem_1175 h p y z

theorem aux_le_lem_10045 (y z : h.W.M.F) : aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728 ≤ aux_sym_6129 (h.auxDef_6224 p y).aux_sym_2728 (h.auxDef_6224 p z).aux_sym_2728 :=
  MeasureGaloisNs222.aux_le_lem_10045 h p y z

theorem aux_eq_lem_10998 (hy : h.AuxNs1526 y) (hz : h.AuxNs1526 z) {R : ℝ} (hR : 0 < R) :
    dist (h.auxDef_6224 p (y ⊞₂ z)) (h.auxDef_6224 p y ⊞₂ h.auxDef_6224 p z) ^ 2 +
        2 * (aux_sym_6129 (h.auxDef_6224 p y).aux_sym_2728 (h.auxDef_6224 p z).aux_sym_2728 - aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728) = 8 * R * h.auxDef_958 p y z R :=
  MeasureGaloisNs125.aux_eq_lem_10998 h p hy hz hR

theorem dist_log_le_lem_22 {aux_sym_9065 : ℝ} (hB : h.logDef_47 aux_sym_9065) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : aux_sym_360 L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.AuxNs1526 (y' ⊞₂ z') ∧ aux_sym_740 (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.aux_decl_136 (y' ⊞₂ z') ≤ B + B' + aux_sym_9065 * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (aux_sym_360 L), ∑ q ∈ T, f q * h.logCardDef_9 q ≤ B + B' + aux_sym_9065 * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.auxDef_6224 q (y' ⊞₂ z')) (h.auxDef_6224 q y' ⊞₂ h.auxDef_6224 q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.auxDef_6224 q y') (h.auxDef_6224 q z') ^ 2 + 8 * S * f q :=
  MeasureGaloisNs125.dist_log_le_lem_22 h hB hy hz hδ hR hR'

end AuxStruct6

end aux_sym_9833.Field
