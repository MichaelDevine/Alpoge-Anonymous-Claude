module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Convex.ConvexIdealDist
public import Proofs.Ideal.IdealFilterContinuousLe
public import Proofs.Matrix.MatrixIdealRingHom
public import Proofs.Galois.GaloisNumberField2
public import Proofs.Finset.FinsetMod30
import Proofs.Measure.MeasureIntegrableGalois

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.GaloisNumberFieldNs24

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824 aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_eq_lem_11117 (h : AuxStruct6 L) {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) : (h.W.F x).aux_sym_2728 = h.W.F x := by
  rw [aux_sym_6440.aux_sym_2728, (h.W.aux_eq_zero_lem_665 hx).1, neg_zero, aux_sym_6440.aux_eq_lem_6083]

private theorem dist_le_of_nnreal_lem_17 (h : AuxStruct6 L) (p : aux_sym_360 L) {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392)
    (h_step_19063 : aux_sym_6440.aux_sym_9799 (h.W.F x) (h.W.F x')) (n : (h.aux_sym_195 p).T.toAuxStruct262.X) (hn : (h.aux_sym_195 p).aux_sym_10069 n = 0)
    (ξ : ℝ≥0) (hξ : ξ ≠ 0) :
    (ξ : ℝ) * ((h.aux_sym_195 p).b (h.W.F x) n + (h.aux_sym_195 p).b (h.W.F x') n) ≤ dist n AuxNs423.o ^ 2 := by
  set y := h.W.F x with hy
  set y' := h.W.F x' with hy'
  have h_step_12211 : (0 : ℝ) < ξ := lt_of_le_of_ne ξ.2 (fun e => hξ (NNReal.coe_eq_zero.mp e.symm))
  obtain ⟨hr, -, hd⟩ := dist_eq_lem_16 (show y ⊞₂ y' = 0 from h_step_19063)
  have hxs : (x.aux_sym_226 ξ).AuxNs392 := aux_sym_10855.scale hx h_step_12211
  have hxs' : (x'.aux_sym_226 ξ).AuxNs392 := aux_sym_10855.scale hx' h_step_12211
  have hs : h.W.F (x.aux_sym_226 ξ) = ξ • y := h.W.scale ξ x hξ hx
  have hs' : h.W.F (x'.aux_sym_226 ξ) = ξ • y' := h.W.scale ξ x' hξ hx'
  have iso := h.dist_eq_lem_26 p hxs hxs'
  rw [aux_eq_lem_11117 h hxs, aux_eq_lem_11117 h hxs', hs, hs', aux_sym_10020.dist_eq_of_nnreal_lem, hd] at iso
  have hc : (ξ • y).aux_sym_2728 = ξ • y := by rw [← hs]; exact aux_eq_lem_11117 h hxs
  have hc' : (ξ • y').aux_sym_2728 = ξ • y' := by rw [← hs']; exact aux_eq_lem_11117 h hxs'
  have B := ((h.aux_sym_195 p).dist_eq_zero_lem_4 (ξ • y) (ξ • y)).2 n hn
  have B' := ((h.aux_sym_195 p).dist_eq_zero_lem_4 (ξ • y') (ξ • y')).2 n hn
  rw [hc, aux_eq_lem_14871] at B
  rw [hc', aux_eq_lem_14871, hr] at B'
  have e := (h.aux_sym_195 p).aux_sym_1544 ξ 0 y n
  have e' := (h.aux_sym_195 p).aux_sym_1544 ξ 0 y' n
  rw [aux_sym_6440.aux_eq_lem_6083] at e e'
  rw [e] at B
  rw [e'] at B'
  have aux_sym_9805 := dist_triangle_left ((h.aux_sym_195 p).aux_sym_344 (ξ • y)) ((h.aux_sym_195 p).aux_sym_344 (ξ • y')) n
  rw [iso] at aux_sym_9805
  have hr0 : 0 ≤ aux_sym_2804 y := aux_sym_6881 y
  have ha := dist_nonneg (x := n) (y := (h.aux_sym_195 p).aux_sym_344 (ξ • y))
  have hb := dist_nonneg (x := n) (y := (h.aux_sym_195 p).aux_sym_344 (ξ • y'))
  nlinarith [sq_nonneg (dist n ((h.aux_sym_195 p).aux_sym_344 (ξ • y)) - dist n ((h.aux_sym_195 p).aux_sym_344 (ξ • y'))),
    mul_nonneg h_step_12211.le hr0, mul_le_mul aux_sym_9805 aux_sym_9805 (by positivity) (by positivity)]

theorem aux_le_lem_6751 (h : AuxStruct6 L) (p : aux_sym_360 L) {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392)
    (h_step_19063 : aux_sym_6440.aux_sym_9799 (h.W.F x) (h.W.F x')) (n : (h.aux_sym_195 p).T.toAuxStruct262.X) (hn : (h.aux_sym_195 p).aux_sym_10069 n = 0) :
    (h.aux_sym_195 p).b (h.W.F x) n + (h.aux_sym_195 p).b (h.W.F x') n ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  set s := (h.aux_sym_195 p).b (h.W.F x) n + (h.aux_sym_195 p).b (h.W.F x') n with h_step_2211
  set N := dist n AuxNs423.o ^ 2 with hN
  have aux_sym_6804 : 0 ≤ N := sq_nonneg _
  set ξ : ℝ≥0 := ⟨(N + 1) / s, by positivity⟩ with h_step_39748
  have hξ : ξ ≠ 0 := by
    intro e
    have : ((N + 1) / s : ℝ) = 0 := congrArg NNReal.toReal e
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1 <;> linarith
  have key := dist_le_of_nnreal_lem_17 h p hx hx' h_step_19063 n hn ξ hξ
  have : (ξ : ℝ) * s = N + 1 := by
    show (N + 1) / s * s = N + 1
    field_simp
  linarith

end aux_sym_10207.AuxNs1824.GaloisNumberFieldNs24
