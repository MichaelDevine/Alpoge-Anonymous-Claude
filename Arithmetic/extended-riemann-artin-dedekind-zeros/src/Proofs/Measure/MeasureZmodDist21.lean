module
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodLog14
import Proofs.Measure.MeasureNnrealProdEq
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureLinIndepZmodEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

def auxDef_4455 {Γ : Type} [Fintype Γ] {V : aux_sym_1797 → Γ} (hV : AuxNs2909 V) {u : w.A.M.F} (hu : aux_sym_34 V u)
    (hm : u.aux_sym_181 = 0) : AuxStruct302 w Γ where
  Y := auxDef_13770 V u
  eqv := (aux_eq_lem_10563 hV hu).1
  mean := fun E hE => by
    obtain ⟨g, rfl⟩ := AuxNs2909.conj hV hE
    rw [aux_eq_lem_8032 hu g, (aux_eq_lem_2011 (W := w.A.toAuxStruct53) g u).2]
    exact hm
  fix := fun E hE => (aux_eq_lem_10563 hV hu).1.aux_sym_35 hE

theorem le_of_dist_nnreal_lem_7 {u s v : w.A.M.F}
    (h : ∀ t : ℝ≥0, 0 < t → dist s (t • v) ≤ dist u (t • v)) : aux_sym_6129 u v ≤ aux_sym_6129 s v := by
  by_contra hlt
  push_neg at hlt
  set d := aux_sym_6129 u v - aux_sym_6129 s v with hd
  have aux_sym_6653 : 0 < d := by rw [hd]; linarith
  set t : ℝ≥0 := ⟨(aux_sym_2804 u ^ 2 + 1) / (2 * d), div_nonneg (by positivity) (by linarith)⟩ with ht
  have h_step_12154 : (0 : ℝ) < t := by simp only [ht, NNReal.coe_mk]; exact div_pos (by positivity) (by linarith)
  have h1 := h t (by exact_mod_cast h_step_12154)
  have h2 : dist s (t • v) ^ 2 ≤ dist u (t • v) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h1 2
  rw [aux_sym_10020.dist_lem, aux_sym_10020.dist_lem, aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.eq_of_nnreal_lem_359] at h2
  have h3 : (t : ℝ) * (2 * d) = aux_sym_2804 u ^ 2 + 1 := by
    show (aux_sym_2804 u ^ 2 + 1) / (2 * d) * (2 * d) = _
    exact div_mul_cancel₀ _ (mul_pos two_pos aux_sym_6653).ne'
  have h4 : 0 ≤ aux_sym_2804 s ^ 2 := sq_nonneg _
  nlinarith

theorem dist_le_of_zmod_lem_2 {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o))
    {y₀ : AuxStruct302 w (ZMod q × ZMod q')} {y : AuxStruct302 w (ZMod q)} {aux_sym_2748 : w.A.M.F} {ε ε' δ : ℝ}
    (hmid : dist ((aux_sym_314 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o)) aux_sym_2748 ≤ ε)
    (hy : ∀ v : w.A.M.F, aux_sym_34 Z v → v.aux_sym_181 = 0 → aux_sym_6129 aux_sym_2748 v ≤ aux_sym_6129 (y.Y Z) v + ε' * aux_sym_2804 v)
    (hxl : aux_sym_2804 (y.Y Z) ^ 2 - δ ≤ aux_sym_6129 (y₀.Y fun o => (Z o, X' o)) (y.Y Z)) :
    dist (aux_decl_921 Z (y₀.Y fun o => (Z o, X' o))) (y.Y Z) ^ 2 ≤
      (ε + ε') * aux_sym_2804 (aux_decl_921 Z (y₀.Y fun o => (Z o, X' o))) + δ := by
  set V : aux_sym_1797 → ZMod q × ZMod q' := fun o => (Z o, X' o) with h_step_49860
  have hV : AuxNs2909 V := h_step_24688
  have hp3 := aux_sym_3104.mp (show AuxNs2909 (aux_sym_352 Z X') from h_step_24688)
  have aux_sym_5944 : AuxNs2909 Z := hp3.1
  have hI : Indep Z X' := hp3.2.2
  set x := y₀.Y V with h_step_5469
  set m := aux_decl_921 Z x with h_step_20199
  set l := y.Y Z with h_step_249
  have hx0 : x.aux_sym_181 = 0 := y₀.mean V hV
  have hp := dist_le_lem_121 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 x
  have h_step_38147 : aux_sym_34 Z m := hp.1
  have hm0 : m.aux_sym_181 = 0 := AuxNs57.aux_eq_zero_lem_1052 (W := w.A.toAuxStruct53) Z hx0
  have h_step_37881 : aux_sym_34 Z l := y.fix Z aux_sym_5944
  have hxm : aux_sym_6129 x m = aux_sym_2804 m ^ 2 := hp.2.1
  have h_step_41181 : aux_sym_6129 x l ≤ aux_sym_6129 m l := hp.2.2.1 l h_step_37881
  have h_step_25696 : aux_sym_34 V m := h_step_38147.mono (fun ω ω' e => congrArg Prod.fst e)
  have htV : ∀ t : ℝ≥0, aux_sym_34 V (t • m) := fun t => (aux_lem_5172 V).1.smul t _ h_step_25696
  have htm : ∀ t : ℝ≥0, (t • m).aux_sym_181 = 0 := fun t => by rw [aux_sym_6440.aux_sym_1080, hm0, mul_zero]
  have hinj : Function.Injective fun a : ZMod q × ZMod q' => (a.1, a.2) := fun a b e => by
    simpa using e
  have h_step_39829 : ∀ t : ℝ≥0, (auxDef_4455 hV (htV t) (htm t)).Y V = t • m := fun t =>
    (aux_eq_lem_10563 hV (htV t)).2
  have h_step_35187 : ∀ t : ℝ≥0, (aux_sym_314 2 Prod.fst Prod.snd (auxDef_4455 hV (htV t) (htm t))).Y V = t • m := by
    intro t
    refine (eq_of_nnreal_lem_395 2 hinj (auxDef_4455 hV (htV t) (htm t)) V hV hI
      ((aux_lem_5172 Z).1.smul t _ h_step_38147) ((aux_lem_5172 X').1.zero) (htm t) aux_eq_zero_lem_312 ?_).trans (h_step_39829 t)
    rw [h_step_39829 t, aux_sym_10020.aux_sym_4274]
  have h_step_54498 : ∀ t : ℝ≥0, dist ((aux_sym_314 2 Prod.fst Prod.snd y₀).Y V) (t • m) ≤ dist x (t • m) := by
    intro t
    have key : dist ((aux_sym_314 2 Prod.fst Prod.snd y₀).Y V)
        ((aux_sym_314 2 Prod.fst Prod.snd (auxDef_4455 hV (htV t) (htm t))).Y V) ≤
        dist x ((auxDef_4455 hV (htV t) (htm t)).Y V) := by
      show dist (aux_sym_23 w.A.toAuxStruct53 2 ((nnreal_aux 2 Prod.snd (nnreal_aux 2 Prod.fst y₀)).Y V))
        (aux_sym_23 w.A.toAuxStruct53 2 ((nnreal_aux 2 Prod.snd (nnreal_aux 2 Prod.fst (auxDef_4455 hV (htV t) (htm t)))).Y V)) ≤ _
      refine (dist_le_of_nnreal_lem_42 (((nnreal_aux 2 Prod.snd (nnreal_aux 2 Prod.fst y₀)).fix V hV).aux_lem_32935 hV.1)
        (((nnreal_aux 2 Prod.snd (nnreal_aux 2 Prod.fst (auxDef_4455 hV (htV t) (htm t)))).fix V hV).aux_lem_32935 hV.1) 2).trans ?_
      show dist ((x ⊞₂ _) ⊞₂ _) (((auxDef_4455 hV (htV t) (htm t)).Y V ⊞₂ _) ⊞₂ _) ≤ _
      refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
    rwa [h_step_35187 t, h_step_39829 t] at key
  have aux_sym_4595 : aux_sym_6129 x m ≤ aux_sym_6129 ((aux_sym_314 2 Prod.fst Prod.snd y₀).Y V) m :=
    le_of_dist_nnreal_lem_7 (fun t _ => h_step_54498 t)
  have hlip : aux_sym_6129 m ((aux_sym_314 2 Prod.fst Prod.snd y₀).Y V) - aux_sym_6129 m aux_sym_2748 ≤
      aux_sym_2804 m * dist ((aux_sym_314 2 Prod.fst Prod.snd y₀).Y V) aux_sym_2748 := aux_sym_10020.dist_le_lem_5 _ _ _
  have h_step_42919 : aux_sym_2804 m * dist ((aux_sym_314 2 Prod.fst Prod.snd y₀).Y V) aux_sym_2748 ≤ aux_sym_2804 m * ε :=
    mul_le_mul_of_nonneg_left hmid (aux_sym_10020.aux_sym_6881 m)
  have h_step_9341 : aux_sym_6129 aux_sym_2748 m ≤ aux_sym_6129 l m + ε' * aux_sym_2804 m := hy m h_step_38147 hm0
  have hd := aux_sym_10020.dist_lem m l
  rw [aux_sym_10020.aux_sym_876 m ((aux_sym_314 2 Prod.fst Prod.snd y₀).Y V), aux_sym_10020.aux_sym_876 m aux_sym_2748] at hlip
  rw [aux_sym_10020.aux_sym_876 l m] at h_step_9341
  nlinarith

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
