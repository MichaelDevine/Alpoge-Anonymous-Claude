module
public import Proofs.Measure.MeasurableMeasureIntegrable163

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem le_of_zmod_log_lem_12 (w : AuxNs1686) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J J' : w.AuxNs3805 sc q a)
    {X X' : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) (hX' : AuxNs2909 X') {Γ : Type} [Fintype Γ]
    (f : ZMod q → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 (f ∘ X)) ≤ aux_sym_6129 (J'.Y X') (aux_sym_9505 w.A.toAuxStruct53 (f ∘ X')) + 40 * sc.e * √sc.T := by
  have aux_sym_4717 : aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 (f ∘ X)) = aux_sym_6129 (J.Y X') (aux_sym_9505 w.A.toAuxStruct53 (f ∘ X')) :=
    Eqv.aux_sym_4277 (x := J.Y) (y := fun E : aux_sym_1797 → ZMod q => aux_sym_9505 w.A.toAuxStruct53 (f ∘ E)) J.eqv
      (fun g E hE => aux_sym_7913 g (hE.1.comp f)) hX' hX
  have hpr : aux_sym_297 (fun ω => aux_sym_1850 X' ω ≠ aux_sym_1850 X' ω) ≤ sc.τ / 2 := by
    have h0 : aux_sym_297 (fun ω => aux_sym_1850 X' ω ≠ aux_sym_1850 X' ω) = 0 := by simp [aux_sym_297]
    rw [h0]; linarith [sc.aux_sym_3445]
  have hdist : dist (J.Y X') (J'.Y X') ≤ 20 * sc.e := AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_51 w J J' hX' hX' hpr
  have hH : H (f ∘ X') ≤ sc.T := by
    have h1 : H (f ∘ X') ≤ H X' := aux_le_lem_9674 hX'.1 (fun ω ω' h => by simp [Function.comp, h])
    rw [hX'.H, ZMod.card] at h1
    exact h1.trans J.log_fld_15
  have aux_sym_4786 : 0 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_14260 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (f ∘ X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (aux_sym_6881 _), aux_eq_lem_12804 (hX'.1.comp f)]
    exact Real.sqrt_le_sqrt hH
  have hsub : |aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (f ∘ X')) (J.Y X') - aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (f ∘ X')) (J'.Y X')| ≤
      aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (f ∘ X')) * dist (J.Y X') (J'.Y X') := aux_le_lem_3977 _ _ _
  rw [aux_sym_876 (aux_sym_9505 _ _) (J.Y X'), aux_sym_876 (aux_sym_9505 _ _) (J'.Y X')] at hsub
  have he : 0 ≤ sc.e := sc.aux_sym_1729.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have aux_sym_8200 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (f ∘ X')) * dist (J.Y X') (J'.Y X') ≤ √sc.T * (20 * sc.e) :=
    mul_le_mul h_step_14260 hdist dist_nonneg hs
  have := (le_abs_self _).trans hsub
  rw [aux_sym_4717]
  nlinarith [mul_nonneg he hs]

end aux_sym_9833
