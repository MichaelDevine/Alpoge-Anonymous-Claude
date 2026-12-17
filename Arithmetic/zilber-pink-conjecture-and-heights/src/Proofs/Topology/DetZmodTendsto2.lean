module

public import Proofs.Measure.MeasurableMeasureIntegrableEq55
public import Proofs.Matrix.MatrixZmodNnreal5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

open Classical in
def aux_sym_6019 (𝔟 : AuxNs4727 A.M) (y : A.M.F) (R : ℕ) (s : OnePoint (aux_sym_7243 P)) : (A.res P).M.Sub (Fin (2 * R)) :=
  if s = OnePoint.infty then aux_sym_640 (A.auxDef_6224 P y) R
  else ⨆ e, (auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 s) (2 * R) e)

theorem aux_eq_lem_14401 (y : A.M.F) (R : ℕ) : A.red P (aux_sym_640 y R) = aux_sym_640 (A.auxDef_6224 P y) R := by
  simp only [aux_sym_640, aux_sym_279.aux_eq_lem_7621, aux_sym_279.aux_sym_4084]

theorem aux_le_lem_6053 {𝔟 : AuxNs4727 A.M} (y : A.M.F) (R m : ℕ) (s : OnePoint (aux_sym_7243 P)) :
    A.red P (𝔟.b m ⊓ (aux_sym_640 y R).aux_sym_254 (matrixDef_76 (aux_sym_439 (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      (aux_sym_6019 P 𝔟 y R s).aux_sym_254 (matrixDef_76 (aux_sym_439 s) (2 * R) m) := by
  by_cases hs : s = OnePoint.infty
  · subst hs
    rw [aux_eq_lem_5449, aux_eq_lem_5449]
    unfold aux_sym_6019
    rw [ite_eq_left rfl, ← aux_eq_lem_14401]
    exact (aux_sym_279.le_of_matrix_lem_131 (P := P) (matrixDef_75 (2 * R) m) (𝔟.b m) (aux_sym_640 y R)).trans inf_le_right
  · unfold aux_sym_6019
    rw [ite_eq_right hs]
    refine ((A.red P).monotone inf_le_left).trans ?_
    rw [← AuxStruct26.Sub.iff_of_matrix_lem_7]
    exact le_iSup (fun e => (auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 s) (2 * R) e)) m

theorem card_i_inf_le_lem {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) (y : A.M.F) (R m : ℕ) :
    aux_sym_3844.aux_sym_6360 (M := A.M) (𝔟.b m ⊓ (aux_sym_640 y R).aux_sym_254 (matrixDef_76 (aux_sym_439 (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).b m ⊓ ⨅ i : Fin (finsetDef_247 P).card,
        (aux_sym_6019 P 𝔟 y R ((finsetDef_247 P).equivFin.symm i).1).aux_sym_254
          (matrixDef_76 (aux_sym_439 ((finsetDef_247 P).equivFin.symm i).1) (2 * R) m)) := by
  refine (A.aux_sym_9838 P _).symm.le.trans (aux_sym_3844.aux_le_lem_1915 ?_)
  exact le_inf (((A.red P).monotone inf_le_left).trans ((aux_le_lem_5633 P h).2.2.2 m))
    (le_iInf fun i => aux_le_lem_6053 P y R m _)

theorem zmod_card_lem_2 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) (y : A.M.F) (R : ℕ) :
    ∑ i : Fin (finsetDef_247 P).card, aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).aux_sym_3864
        (aux_sym_439 ((finsetDef_247 P).equivFin.symm i).1) (2 * R) ⊓ aux_sym_6019 P 𝔟 y R ((finsetDef_247 P).equivFin.symm i).1) =
      (auxDef_10034 P 𝔟).matrixDef_241 (aux_sym_439 OnePoint.infty) (A.auxDef_6224 P y) R + R * 𝔟.aux_sym_332 +
        ∑ v : ZMod P, (2 * R * 𝔟.aux_sym_332 - aux_sym_61 P 𝔟 v (2 * R)) := by
  rw [card_sum_eq_of_finset_lem (finsetDef_247 P) (fun s => aux_sym_3844.aux_sym_6360 (M := (A.res P).M)
    ((auxDef_10034 P 𝔟).aux_sym_3864 (aux_sym_439 s) (2 * R) ⊓ aux_sym_6019 P 𝔟 y R s)), zmod_sum_eq_lem_12]
  congr 1
  · unfold aux_sym_6019
    rw [ite_eq_left rfl, AuxNs4727.matrixDef_241, (aux_le_lem_5633 P h).2.1]
    ring
  · refine Finset.sum_congr rfl fun v _ => ?_
    unfold aux_sym_6019
    rw [ite_eq_right (ne_of_zmod_lem_7 P v)]
    change aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).aux_sym_3864 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) ⊓ aux_sym_3935 P 𝔟 v (2 * R)) = _
    rw [inf_eq_right.2 (aux_le_lem_9788 P h v (2 * R)), aux_sym_61]
    push_cast
    ring

theorem card_sum_eq_lem_21 (R : ℕ) : ∑ _i : Fin (finsetDef_247 P).card, 2 * R = P * (2 * R) + 2 * R := by
  rw [card_sum_eq_of_finset_lem (finsetDef_247 P) (fun _ => 2 * R), zmod_sum_eq_lem_12, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  ring

theorem zmod_sum_le_lem_6 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) (y : A.M.F) (R : ℕ) :
    𝔟.matrixDef_241 (aux_sym_439 OnePoint.infty) y R - 𝔟.aux_sym_92 + ∑ v : ZMod P, aux_sym_61 P 𝔟 v (2 * R) ≤
      (auxDef_10034 P 𝔟).matrixDef_241 (aux_sym_439 OnePoint.infty) (A.auxDef_6224 P y) R - (auxDef_10034 P 𝔟).aux_sym_92 := by
  obtain ⟨hfd, hrk, -, -⟩ := aux_le_lem_5633 P h
  have h_step_12521 : ∀ s : OnePoint ℚ, (aux_sym_439 s).det ≠ 0 := fun s => by rw [det_eq_lem_43]; exact one_ne_zero
  have h_step_22608 : ∀ s : OnePoint (aux_sym_7243 P), (aux_sym_439 s).det ≠ 0 := fun s => by rw [det_eq_lem_43]; exact one_ne_zero
  set aux_sym_5369 : ℕ → ℝ := fun m => aux_sym_3844.aux_sym_6360 (M := A.M) (𝔟.b m ⊓ ⨅ _v : Fin 1,
    (aux_sym_640 y R).aux_sym_254 (matrixDef_76 (aux_sym_439 (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) with aux_sym_2568
  set aux_sym_4354 : ℕ → ℝ := fun m => aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).b m ⊓ ⨅ i : Fin (finsetDef_247 P).card,
    (aux_sym_6019 P 𝔟 y R ((finsetDef_247 P).equivFin.symm i).1).aux_sym_254
      (matrixDef_76 (aux_sym_439 ((finsetDef_247 P).equivFin.symm i).1) (2 * R) m)) with aux_sym_4641
  have hQ := 𝔟.tendsto_nhds_lem_122 (k := 1) (fun _ => aux_sym_439 OnePoint.infty) (fun _ => h_step_12521 _)
    (fun v w hvw => absurd (Subsingleton.elim v w) hvw) (fun _ => 2 * R) (fun _ => aux_sym_640 y R)
  have hK := (auxDef_10034 P 𝔟).tendsto_nhds_lem_122 (fun i => aux_sym_439 ((finsetDef_247 P).equivFin.symm i).1) (fun _ => h_step_22608 _)
    (aux_sym_4249.aux_sym_1256.aux_ne_lem_99 (finsetDef_247 P)) (fun _ => 2 * R)
    (fun i => aux_sym_6019 P 𝔟 y R ((finsetDef_247 P).equivFin.symm i).1)
  have hS1 : ∑ _v : Fin 1, 2 * R = 2 * R := by simp
  have hQ' : Filter.Tendsto (fun e => aux_sym_5369 (e + 2 * R) - aux_sym_3844.aux_sym_6360 (M := A.M) (𝔟.b e)) Filter.atTop
      (nhds (aux_sym_3844.aux_sym_6360 (M := A.M) (𝔟.aux_sym_3864 (aux_sym_439 OnePoint.infty) (2 * R) ⊓ aux_sym_640 y R))) := by
    have h1 : Filter.Tendsto (fun e => aux_sym_5369 (e + ∑ _v : Fin 1, 2 * R) - aux_sym_3844.aux_sym_6360 (M := A.M) (𝔟.b e)) Filter.atTop
        (nhds (∑ _v : Fin 1, aux_sym_3844.aux_sym_6360 (M := A.M) (𝔟.aux_sym_3864 (aux_sym_439 OnePoint.infty) (2 * R) ⊓ aux_sym_640 y R))) := hQ
    rw [hS1, Fin.sum_univ_one] at h1
    exact h1
  set K' := P * (2 * R) with hK'
  have h_step_12115 : ∑ _i : Fin (finsetDef_247 P).card, 2 * R = K' + 2 * R := card_sum_eq_lem_21 P R
  have hK2 : Filter.Tendsto (fun e => aux_sym_4354 (e + (K' + 2 * R)) - aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).b e))
      Filter.atTop (nhds ((auxDef_10034 P 𝔟).matrixDef_241 (aux_sym_439 OnePoint.infty) (A.auxDef_6224 P y) R + R * 𝔟.aux_sym_332 +
        ∑ v : ZMod P, (2 * R * 𝔟.aux_sym_332 - aux_sym_61 P 𝔟 v (2 * R)))) := by
    have h2 : Filter.Tendsto (fun e => aux_sym_4354 (e + ∑ _i : Fin (finsetDef_247 P).card, 2 * R) -
        aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).b e)) Filter.atTop
        (nhds (∑ i : Fin (finsetDef_247 P).card, aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).aux_sym_3864
          (aux_sym_439 ((finsetDef_247 P).equivFin.symm i).1) (2 * R) ⊓
            aux_sym_6019 P 𝔟 y R ((finsetDef_247 P).equivFin.symm i).1))) := hK
    rw [h_step_12115, zmod_card_lem_2 P h y R] at h2
    exact h2
  have hA := hQ'.comp (Filter.tendsto_add_atTop_nat K')
  have hB := h.tendsto_nhds_lem_8.comp (Filter.tendsto_add_atTop_nat K')
  have hD : Filter.Tendsto (fun e : ℕ => (e : ℝ) * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).b e))
      Filter.atTop (nhds (auxDef_10034 P 𝔟).aux_sym_92) := by
    have := hfd.tendsto_nhds_lem_8
    rwa [hrk] at this
  have hle : ∀ e : ℕ, ((fun e => aux_sym_5369 (e + 2 * R) - aux_sym_3844.aux_sym_6360 (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e -
      ((fun e : ℕ => (e : ℝ) * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e + K' * 𝔟.aux_sym_332 ≤
      (aux_sym_4354 (e + (K' + 2 * R)) - aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).b e)) -
        ((e : ℝ) * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).b e)) := by
    intro e
    simp only [Function.comp]
    have hm : e + K' + 2 * R = e + (K' + 2 * R) := by omega
    have h12 : aux_sym_5369 (e + (K' + 2 * R)) ≤ aux_sym_4354 (e + (K' + 2 * R)) := by
      simp only [aux_sym_2568, aux_sym_4641, iInf_const]
      exact card_i_inf_le_lem P h y R _
    rw [hm]
    push_cast
    linarith
  have hlim := le_of_tendsto_of_tendsto' ((hA.sub hB).add_const ((K' : ℝ) * 𝔟.aux_sym_332)) (hK2.sub hD) hle
  have hc : aux_sym_3844.aux_sym_6360 (M := A.M) (𝔟.aux_sym_3864 (aux_sym_439 OnePoint.infty) (2 * R) ⊓ aux_sym_640 y R) =
      𝔟.matrixDef_241 (aux_sym_439 OnePoint.infty) y R + R * 𝔟.aux_sym_332 := by
    rw [AuxNs4727.matrixDef_241]; ring
  rw [hc] at hlim
  have hsum : ∑ v : ZMod P, (2 * R * 𝔟.aux_sym_332 - aux_sym_61 P 𝔟 v (2 * R)) =
      (K' : ℝ) * 𝔟.aux_sym_332 - ∑ v : ZMod P, aux_sym_61 P 𝔟 v (2 * R) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hK']
    push_cast
    ring
  rw [hsum] at hlim
  linarith

theorem sum_le_lem_59 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) {y : A.M.F} {R : ℕ} (hy : AuxNs2652 y R) (q : ℕ)
    {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) :
    𝔟.matrixDef_241 (aux_sym_439 OnePoint.infty) y R - 𝔟.aux_sym_92 + ∑ v : ZMod P, aux_sym_61 P 𝔟 v q ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 ((auxDef_10034 P 𝔟).aux_sym_347 p)) (A.auxDef_6224 P y) := by
  obtain ⟨hfd, -, -, -⟩ := aux_le_lem_5633 P h
  set R' := max R q with hR'
  have hyR : AuxNs2652 y R' := hy.mono (le_max_left _ _)
  have h_step_15471 : AuxNs2652 (A.auxDef_6224 P y) R' := aux_sym_279.aux_lem_9393 P hyR
  have h_step_12521 : (aux_sym_439 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have h_step_22608 : (aux_sym_439 (OnePoint.infty : OnePoint (aux_sym_7243 P))).det ≠ 0 := by
    rw [det_eq_lem_43]; exact one_ne_zero
  have hc : 𝔟.matrixDef_241 (aux_sym_439 OnePoint.infty) y R = 𝔟.matrixDef_241 (aux_sym_439 OnePoint.infty) y R' := by
    rw [← AuxNs4727.aux_eq_lem_10030 h_step_12521 𝔟 hy, AuxNs4727.aux_eq_lem_10030 h_step_12521 𝔟 hyR]
  have h_step_26621 : ∑ v : ZMod P, aux_sym_61 P 𝔟 v q ≤ ∑ v : ZMod P, aux_sym_61 P 𝔟 v (2 * R') :=
    Finset.sum_le_sum fun v _ => aux_mono_lem_2 P h v (by omega)
  have key := zmod_sum_le_lem_6 P h y R'
  let D : AuxStruct29 (A.res P).M 1 :=
    { g := fun _ => aux_sym_439 OnePoint.infty
      det := fun _ => h_step_22608
      aux_sym_6434 := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => A.auxDef_6224 P y
      R := fun _ => R'
      int := fun _ => h_step_15471 }
  have hD := D.aux_le_lem_6499 hfd hp
  rw [aux_eq_lem_13103 D p hp] at hD
  have aux_sym_8921 : D.sumDef_209 (auxDef_10034 P 𝔟) =
      (auxDef_10034 P 𝔟).matrixDef_241 (aux_sym_439 OnePoint.infty) (A.auxDef_6224 P y) R' - (auxDef_10034 P 𝔟).aux_sym_92 := by
    simp [AuxStruct29.sumDef_209, D]
  rw [aux_sym_8921] at hD
  linarith

end aux_sym_9833
