module

public import Proofs.Measure.MeasurableMeasureIntegrableEq55
public import Proofs.Measure.MeasureMatrixDetEq18

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

theorem zmod_le_lem_25 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : AuxNs2652 x R) {q : ℕ}
    (hq : 2 * R ≤ q) :
    𝔟.matrixDef_241 (aux_sym_3825 u) x R ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 ((auxDef_10034 P 𝔟).aux_sym_347 (aux_sym_4640 P (u : ZMod P), 1))) (A.auxDef_6224 P x) + aux_sym_61 P 𝔟 (u : ZMod P) q := by
  set v : ZMod P := (u : ZMod P) with aux_sym_6589
  have aux_sym_6395 : (aux_sym_3825 u).det ≠ 0 := by simp [aux_sym_3825, Matrix.det_fin_two]
  have hdet' : (aux_sym_439 (aux_sym_2053 P v)).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  obtain ⟨hfin, hrk, -, -⟩ := aux_le_lem_5633 P h
  have hL : A.red P (aux_sym_640 x R) = aux_sym_640 (A.auxDef_6224 P x) R := by
    unfold aux_sym_640
    rw [aux_sym_279.aux_eq_lem_7621]
    congr 1
  have key : ∀ e, aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_3864 (aux_sym_3825 u) (2 * R) ⊓ aux_sym_640 x R) ≤
      aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_3864 (aux_sym_3825 u) (2 * R)) + aux_sym_3844.aux_sym_6360 ((auxDef_10034 P 𝔟).aux_sym_3864 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) ⊓
        aux_sym_640 (A.auxDef_6224 P x) R) - aux_sym_3844.aux_sym_6360 ((auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) e)) := by
    intro e
    have hj := aux_eq_lem_16187 u (2 * R) e
    have h_step_13812 := zmod_eq_lem_69 P u (2 * R) e
    have e1 := eq_of_matrix_lem_107 (matrixDef_76 (aux_sym_3825 u) (2 * R) e) (𝔟.b e) (aux_sym_640 x R)
    have h_step_23599 : A.red P (𝔟.b e ⊓ (aux_sym_640 x R).aux_sym_254 (matrixDef_76 (aux_sym_3825 u) (2 * R) e)) ≤
        A.red P (𝔟.b e) ⊓ (aux_sym_640 (A.auxDef_6224 P x) R).aux_sym_254 (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) e) := by
      rw [hj, h_step_13812, ← hL]
      exact aux_sym_279.le_of_matrix_lem_131 P _ _ _
    have e2 : aux_sym_3844.aux_sym_6360 (𝔟.b e ⊓ (aux_sym_640 x R).aux_sym_254 (matrixDef_76 (aux_sym_3825 u) (2 * R) e)) ≤
        aux_sym_3844.aux_sym_6360 (A.red P (𝔟.b e) ⊓ (aux_sym_640 (A.auxDef_6224 P x) R).aux_sym_254 (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) e)) := by
      rw [← A.aux_sym_9838 P (𝔟.b e ⊓ (aux_sym_640 x R).aux_sym_254 (matrixDef_76 (aux_sym_3825 u) (2 * R) e))]
      exact aux_sym_3844.aux_le_lem_1915 h_step_23599
    have aux_sym_7858 := eq_of_matrix_lem_107 (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) e) (A.red P (𝔟.b e)) (aux_sym_640 (A.auxDef_6224 P x) R)
    have hsub : (A.red P (𝔟.b e)).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) e) ≤
        (auxDef_10034 P 𝔟).aux_sym_3864 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) :=
      (le_iSup (fun e => (auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) e)) e).trans
        (aux_le_lem_9788 P h v (2 * R))
    have aux_sym_755 : aux_sym_3844.aux_sym_6360 ((A.red P (𝔟.b e)).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) e) ⊓ aux_sym_640 (A.auxDef_6224 P x) R) ≤
        aux_sym_3844.aux_sym_6360 ((auxDef_10034 P 𝔟).aux_sym_3864 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) ⊓ aux_sym_640 (A.auxDef_6224 P x) R) :=
      aux_sym_3844.aux_le_lem_1915 (inf_le_inf_right _ hsub)
    have aux_sym_6595 := A.aux_sym_9838 P (𝔟.b e)
    have hX := le_of_matrix_det_lem_34 𝔟 aux_sym_6395 (2 * R) e
    have hm := aux_sym_3844.aux_eq_lem_14465 ((𝔟.b e).map (matrixDef_76 (aux_sym_3825 u) (2 * R) e)) (𝔟.aux_sym_3864 (aux_sym_3825 u) (2 * R) ⊓ aux_sym_640 x R)
    have h7 : (𝔟.b e).map (matrixDef_76 (aux_sym_3825 u) (2 * R) e) ⊓ (𝔟.aux_sym_3864 (aux_sym_3825 u) (2 * R) ⊓ aux_sym_640 x R) =
        (𝔟.b e).map (matrixDef_76 (aux_sym_3825 u) (2 * R) e) ⊓ aux_sym_640 x R := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have h_step_21241 : aux_sym_3844.aux_sym_6360 ((𝔟.b e).map (matrixDef_76 (aux_sym_3825 u) (2 * R) e) ⊔ (𝔟.aux_sym_3864 (aux_sym_3825 u) (2 * R) ⊓ aux_sym_640 x R)) ≤
        aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_3864 (aux_sym_3825 u) (2 * R)) := aux_sym_3844.aux_le_lem_1915 (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - aux_sym_3844.aux_sym_6360 ((A.red P (𝔟.b e)).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) e))
    linarith
  have hlim := (tendsto_nhds_lem_156 P 𝔟 v (2 * R)).const_sub
    (aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_3864 (aux_sym_3825 u) (2 * R)) + aux_sym_3844.aux_sym_6360 ((auxDef_10034 P 𝔟).aux_sym_3864 (aux_sym_439 (aux_sym_2053 P v)) (2 * R) ⊓
      aux_sym_640 (A.auxDef_6224 P x) R))
  have aux_sym_5952 := ge_of_tendsto' hlim key
  have h_step_24806 := AuxNs4727.aux_eq_lem_8157 𝔟 aux_sym_6395 (2 * R)
  have hb := le_of_matrix_det_lem_23 hfin hdet' (aux_sym_279.aux_lem_9393 P hx)
  have hz := eq_of_zmod_lem_381 P v
  simp only [aux_sym_1536] at hz
  rw [hz] at hb
  have hom : aux_sym_61 P 𝔟 v (2 * R) ≤ aux_sym_61 P 𝔟 v q := aux_mono_lem_2 P h v hq
  unfold AuxNs4727.matrixDef_241 at hb ⊢
  unfold aux_sym_61 at hom
  rw [hrk] at hb
  push_cast at h_step_24806 hom ⊢
  unfold aux_sym_61
  linarith

end aux_sym_9833
