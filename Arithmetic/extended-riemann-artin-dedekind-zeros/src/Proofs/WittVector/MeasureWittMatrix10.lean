module
public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Measure.MeasureMatrixZmodEqZero
public import Proofs.Measure.MeasureMatrixDet30
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Proofs.Measure.MeasureSubmoduleLinIndepLe5
import Proofs.Submodule.SubmoduleLinearMapZmod19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs2881
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

namespace MeasureWittNs4

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem aux_lem_24835 : AuxNs2909 fun ω (α : Fin (r + 1)) => aux_sym_2772 (p := p) (m := m) ι r α ω := by
  have h := aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) ω) =
      fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [aux_sym_2772]
    rw [AuxNs1518.aux_lem_32901]
  rwa [e] at h

omit [NeZero p] in
theorem aux_lem_33104 (x : AuxNs265 p) : AuxNs564 (matrixDef_314 r x) := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix (matrixDef_314 r x)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, det_eq_lem_36, map_one]
    exact isUnit_one
  exact Matrix.linearIndependent_rows_of_isUnit unit

omit [NeZero p] in
theorem aux_eq_lem_8296 (v : ℤ) : (matrixDef_314 r v).map (Int.cast : ℤ → AuxNs265 p) = matrixDef_314 r (v : AuxNs265 p) := by
  ext i l
  simp [matrixDef_314, Matrix.map_apply]

omit [Fact p.Prime] [NeZero p] in
theorem zmod_sum_eq_lem_3 {n : ℕ} (v : ℤ) (Z : Fin (r + 1) → ZMod (p ^ n)) (α : Fin (r + 1)) :
    aux_sym_8814 (v : ZMod (p ^ n)) Z α = ∑ β, ((matrixDef_314 r v α β : ℤ) : ZMod (p ^ n)) * Z β := by
  simp [aux_sym_8814, Matrix.mulVec, dotProduct, matrixDef_314]

omit [NeZero p] in
theorem witt_coeff_lem_9 (s : aux_sym_7932 p) (v : ℤ) :
    (WittVector.teichmuller p s + ((v : ℤ) : AuxNs265 p)).coeff 0 =
      (WittVector.teichmuller p (s + (v : aux_sym_7932 p))).coeff 0 := by
  rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  congr 1
  exact map_intCast (WittVector.constantCoeff (p := p) (R := aux_sym_7932 p)) v

omit [NeZero p] in
theorem aux_eq_lem_15320 [DecidableEq (aux_sym_7932 p)] (v s : aux_sym_7932 p) :
    matrixDef_34 v • (s : OnePoint (aux_sym_7932 p)) = ((s + v : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [matrixDef_34, Matrix.GeneralLinearGroup.mkOfDetNeZero]

end MeasureWittNs4

open MeasureWittNs4

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem eq_of_zmod_lem_387 (hic : auxDef_13596 p (aux_sym_10075 c U)) (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c)
    {η : aux_sym_3096 p W.M} (hη : WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η) {g : auxDef_4947} {v : ℤ}
    (hg : aux_decl_574 g (fun ω α => aux_sym_2772 (m := m) ι r α ω) = fun ω => aux_sym_8814 (v : ZMod (p ^ (m + 1))) ((fun ω α => aux_sym_2772 (m := m) ι r α ω) ω)) :
    AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η = AuxNs4528.aux_sym_1354 (matrixDef_34 (v : aux_sym_7932 p)) η := by
  have hunif := aux_lem_24835 (p := p) (m := m) (r := r) ι
  have e : (fun ω α => ∑ β, ((matrixDef_314 r v α β : ℤ) : ZMod (p ^ (m + 1))) * aux_sym_2772 (m := m) ι r β ω) =
      fun ω => aux_sym_8814 (v : ZMod (p ^ (m + 1))) (fun α => aux_sym_2772 (m := m) ι r α ω) := by
    funext ω α
    rw [zmod_sum_eq_lem_3]
  have aux_sym_3777 : AuxNs2909 fun ω α => ∑ β, ((matrixDef_314 r v α β : ℤ) : ZMod (p ^ (m + 1))) * aux_sym_2772 (m := m) ι r β ω := by
    rw [e]
    exact AuxNs1417.of_zmod_lem_269 hunif _
  have hL : (fun α => aux_decl_574 g (aux_sym_2772 (m := m) ι r α)) =
      fun α ω => ∑ β, ((matrixDef_314 r v α β : ℤ) : ZMod (p ^ (m + 1))) * aux_sym_2772 (m := m) ι r β ω := by
    funext α ω
    have h1 := congrFun (congrFun hg ω) α
    exact h1.trans (congrFun (congrFun e ω) α).symm
  have key : ∀ s : aux_sym_7932 p, s ≠ 0 → s ≠ 1 → s + (v : aux_sym_7932 p) ≠ 0 → s + (v : aux_sym_7932 p) ≠ 1 →
      (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η).aux_sym_347 (s : OnePoint (aux_sym_7932 p)) =
        (AuxNs4528.aux_sym_1354 (matrixDef_34 (v : aux_sym_7932 p)) η).aux_sym_347 (s : OnePoint (aux_sym_7932 p)) := by
    intro s h0 h1 h_step_51736 h_step_48525
    rw [AuxNs4528.aux_eq_lem_14799, AuxNs4528.aux_eq_lem_2935, aux_eq_lem_15320]
    have e1 := hη.fib (Units.mk0 s h0) h1
    have e2 := hη.fib (Units.mk0 (s + (v : aux_sym_7932 p)) h_step_51736) h_step_48525
    simp only [Units.val_mk0] at e1 e2
    rw [e1, e2]
    change g • ξ (aux_sym_2772 ι r) (matrixDef_314 r (WittVector.teichmuller p s)) (aux_decl_62 (m + 1) c) = _
    rw [hξ.2.aux_sym_2144 _ _ _ _ hunif (aux_lem_33104 _), hL,
      hξ.2.pull (aux_sym_2772 ι r) (matrixDef_314 r v) (matrixDef_314 r (WittVector.teichmuller p s)) _ hunif aux_sym_3777 (aux_lem_33104 _),
      aux_eq_lem_8296, aux_eq_lem_11843]
    exact eq_of_coeff_lem_12 S hU hUI ok hξ hc hic hunif (witt_coeff_lem_9 s v)
  haveI : Infinite (OnePoint (aux_sym_7932 p)) := Infinite.of_injective _ OnePoint.coe_injective
  set h_step_22741 := AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η with h_step_28908
  set h_step_111 := AuxNs4528.aux_sym_1354 (matrixDef_34 (v : aux_sym_7932 p)) η with h_step_49982
  have aux_sym_398 : ∀ᶠ s in Filter.cofinite, h_step_22741.aux_sym_347 s = h_step_111.aux_sym_347 s := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)),
      ((-(v : aux_sym_7932 p) : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ((1 - (v : aux_sym_7932 p) : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))} :
        Set (OnePoint (aux_sym_7932 p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, aux_sym_6544, aux_sym_1186⟩ := hmem
      refine hs (key t (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])) (fun h => aux_sym_6544 ?_) (fun h => aux_sym_1186 ?_))
      · rw [eq_neg_of_add_eq_zero_left h]
      · rw [eq_sub_of_add_eq h]
  have h_step_11541 : aux_sym_6129 h_step_22741 h_step_111 = aux_sym_6129 h_step_22741 h_step_22741 :=
    tendsto_nhds_unique (AuxNs4528.tendsto_nhds_lem_252 (ξ := h_step_22741) (η := h_step_111))
      ((AuxNs4528.tendsto_nhds_lem_252 (ξ := h_step_22741) (η := h_step_22741)).congr' (aux_sym_398.mono fun s hs => by
        show aux_sym_6129 (h_step_22741.aux_sym_347 s) (h_step_22741.aux_sym_347 s) = aux_sym_6129 (h_step_22741.aux_sym_347 s) (h_step_111.aux_sym_347 s)
        rw [hs]))
  have h_step_11716 : aux_sym_6129 h_step_22741 h_step_111 = aux_sym_6129 h_step_111 h_step_111 :=
    tendsto_nhds_unique (AuxNs4528.tendsto_nhds_lem_252 (ξ := h_step_22741) (η := h_step_111))
      ((AuxNs4528.tendsto_nhds_lem_252 (ξ := h_step_111) (η := h_step_111)).congr' (aux_sym_398.mono fun s hs => by
        show aux_sym_6129 (h_step_111.aux_sym_347 s) (h_step_111.aux_sym_347 s) = aux_sym_6129 (h_step_22741.aux_sym_347 s) (h_step_111.aux_sym_347 s)
        rw [hs]))
  have hd : dist h_step_22741 h_step_111 ^ 2 = 0 := by
    rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604]
    linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

end aux_sym_10207.AuxNs829.AuxNs2881
