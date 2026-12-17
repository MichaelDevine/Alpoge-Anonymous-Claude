module

public import Proofs.Topology.DetZmodTendsto2
public import Proofs.Matrix.MatrixDetZmodLe11
public import Proofs.Measure.MeasureIntegrableIntegralEq64
public import Proofs.Measure.MeasureIntegrableIntegralLe73
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasurableMeasureIntegrable89

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033 MeasureTheory

variable {A : aux_sym_279} (P : Nat.Primes)

theorem zmod_sum_le_lem_2 (c : AuxStruct209 A.M) {y : A.M.F} {R : ℕ} (hy : AuxNs2652 y R) (q : ℕ) {p : aux_sym_7243 P × aux_sym_7243 P}
    (hp : p ≠ 0) :
    c.matrixDef_241 (aux_sym_439 OnePoint.infty) y R - c.aux_sym_92 + ∑ v : ZMod P, aux_sym_83 P c v q ≤ aux_sym_6129 (aux_sym_6016 P c p) (A.auxDef_6224 P y) := by
  have hg : (aux_sym_439 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have hF : Integrable fun a => (c.step a).matrixDef_241 (aux_sym_439 OnePoint.infty) y R - if a < 0 then y.aux_sym_181 else 0 :=
    AuxNs784.integrable_lem_91 c (fun 𝔟 => 𝔟.matrixDef_241 (aux_sym_439 OnePoint.infty) y R)
      (by rw [AuxNs784.eq_of_matrix_det_lem_94 hg hy, AuxNs6445.aux_eq_zero_lem_1174])
      (by rw [AuxNs784.eq_of_matrix_det_lem_94 hg hy, aux_sym_6440.aux_eq_lem_4633])
  have hD : Integrable fun a => (c.step a).aux_sym_92 := AuxNs6356.integrable_lem_10 c
  have hO : ∀ v : ZMod P, Integrable fun a => aux_sym_61 P (c.step a) v q := fun v => measure_integrable_lem_4 P c v q
  obtain ⟨hG, hip⟩ := AuxNs784.integral_lem_11 (aux_sym_6016 P c p) (A.auxDef_6224 P y)
  have hm : (A.auxDef_6224 P y).aux_sym_181 = y.aux_sym_181 := (aux_sym_4249.aux_sym_1256.aux_eq_lem_3563 P y).1
  have aux_sym_2202 : ∀ a, ((c.step a).matrixDef_241 (aux_sym_439 OnePoint.infty) y R - if a < 0 then y.aux_sym_181 else 0) -
      (c.step a).aux_sym_92 + ∑ v : ZMod P, aux_sym_61 P (c.step a) v q ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 ((aux_sym_6016 P c p).step a)) (A.auxDef_6224 P y) - if a < 0 then (A.auxDef_6224 P y).aux_sym_181 else 0 := by
    intro a
    have h := sum_le_lem_59 P (c.deg a) hy q hp
    rw [aux_eq_lem_4367 P c hp a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ v : ZMod P, aux_sym_61 P (c.step a) v q = ∑ v : ZMod P, aux_sym_83 P c v q :=
    integral_finset_sum _ fun v _ => hO v
  calc c.matrixDef_241 (aux_sym_439 OnePoint.infty) y R - c.aux_sym_92 + ∑ v : ZMod P, aux_sym_83 P c v q
      = ∫ a, (((c.step a).matrixDef_241 (aux_sym_439 OnePoint.infty) y R - if a < 0 then y.aux_sym_181 else 0) -
          (c.step a).aux_sym_92 + ∑ v : ZMod P, aux_sym_61 P (c.step a) v q) := by
        have e1 := integral_add (hF.sub hD) (integrable_finset_sum Finset.univ fun v _ => hO v)
        have e2 := integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have aux_sym_7858 : c.matrixDef_241 (aux_sym_439 OnePoint.infty) y R =
            ∫ a, ((c.step a).matrixDef_241 (aux_sym_439 OnePoint.infty) y R - if a < 0 then y.aux_sym_181 else 0) := rfl
        have aux_sym_755 : c.aux_sym_92 = ∫ a, (c.step a).aux_sym_92 := rfl
        rw [e1, e2, hsum, aux_sym_7858, aux_sym_755]
    _ ≤ ∫ a, (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((aux_sym_6016 P c p).step a)) (A.auxDef_6224 P y) - if a < 0 then (A.auxDef_6224 P y).aux_sym_181 else 0) :=
        integral_mono ((hF.sub hD).add (integrable_finset_sum _ fun v _ => hO v)) hG aux_sym_2202
    _ = aux_sym_6129 (aux_sym_6016 P c p) (A.auxDef_6224 P y) := hip.symm

theorem zmod_le_lem_18 (c : AuxStruct209 A.M) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : AuxNs2652 x R) {q : ℕ} (hq : 2 * R ≤ q) :
    c.matrixDef_241 (aux_sym_3825 u) x R ≤ aux_sym_6129 (aux_sym_6016 P c (aux_sym_4640 P (u : ZMod P), 1)) (A.auxDef_6224 P x) + aux_sym_83 P c (u : ZMod P) q := by
  have hg : (aux_sym_3825 u).det ≠ 0 := by simp [aux_sym_3825, Matrix.det_fin_two]
  have hp : ((aux_sym_4640 P (u : ZMod P), 1) : aux_sym_7243 P × aux_sym_7243 P) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Prod.snd h)
  have hF : Integrable fun a => (c.step a).matrixDef_241 (aux_sym_3825 u) x R - if a < 0 then x.aux_sym_181 else 0 :=
    AuxNs784.integrable_lem_91 c (fun 𝔟 => 𝔟.matrixDef_241 (aux_sym_3825 u) x R)
      (by rw [AuxNs784.eq_of_matrix_det_lem_94 hg hx, AuxNs6445.aux_eq_zero_lem_1174])
      (by rw [AuxNs784.eq_of_matrix_det_lem_94 hg hx, aux_sym_6440.aux_eq_lem_4633])
  have hO : Integrable fun a => aux_sym_61 P (c.step a) (u : ZMod P) q := measure_integrable_lem_4 P c _ q
  obtain ⟨hG, hip⟩ := AuxNs784.integral_lem_11 (aux_sym_6016 P c (aux_sym_4640 P (u : ZMod P), 1)) (A.auxDef_6224 P x)
  have hm : (A.auxDef_6224 P x).aux_sym_181 = x.aux_sym_181 := (aux_sym_4249.aux_sym_1256.aux_eq_lem_3563 P x).1
  have aux_sym_2202 : ∀ a, ((c.step a).matrixDef_241 (aux_sym_3825 u) x R - if a < 0 then x.aux_sym_181 else 0) ≤
      (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((aux_sym_6016 P c (aux_sym_4640 P (u : ZMod P), 1)).step a)) (A.auxDef_6224 P x) -
        if a < 0 then (A.auxDef_6224 P x).aux_sym_181 else 0) + aux_sym_61 P (c.step a) (u : ZMod P) q := by
    intro a
    have h := zmod_le_lem_25 P (c.deg a) u hx hq
    rw [aux_eq_lem_4367 P c hp a, hm]
    split_ifs <;> linarith
  calc c.matrixDef_241 (aux_sym_3825 u) x R
      = ∫ a, ((c.step a).matrixDef_241 (aux_sym_3825 u) x R - if a < 0 then x.aux_sym_181 else 0) := rfl
    _ ≤ ∫ a, ((aux_sym_6129 (aux_sym_6440.aux_sym_294 ((aux_sym_6016 P c (aux_sym_4640 P (u : ZMod P), 1)).step a)) (A.auxDef_6224 P x) -
          if a < 0 then (A.auxDef_6224 P x).aux_sym_181 else 0) + aux_sym_61 P (c.step a) (u : ZMod P) q) :=
        integral_mono hF (hG.add hO) aux_sym_2202
    _ = aux_sym_6129 (aux_sym_6016 P c (aux_sym_4640 P (u : ZMod P), 1)) (A.auxDef_6224 P x) + aux_sym_83 P c (u : ZMod P) q := by
        rw [integral_add hG hO, ← hip]; rfl

end aux_sym_9833
