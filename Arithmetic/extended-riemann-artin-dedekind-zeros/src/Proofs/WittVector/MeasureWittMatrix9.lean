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

namespace MeasureWittNs2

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

end MeasureWittNs2

open MeasureWittNs2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem of_zmod_nnreal_lem_40 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N)
    {a a' : Fin (r + 1) → ℕ → ℝ≥0} (ha : nnrealDef_51 (m + 1) a) (ha' : nnrealDef_51 (m + 1) a') (h_step_18759 : auxDef_13596 p (aux_sym_10075 a' U))
    {η η' : aux_sym_3096 p W.M} (hη : WittNnrealStruct S ι hφ (X := X) (U := U) ξ a η)
    (aux_sym_600 : WittNnrealStruct S ι hφ (X := X) (U := U) ξ a' η')
    {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ (m + 1))} (aux_sym_5944 : AuxNs2909 Z) {g g' : auxDef_4947} {v₀ h_step_36150 : ℤ}
    (hg : aux_decl_574 g (fun ω α => aux_sym_2772 (m := m) ι r α ω) = fun ω => aux_sym_8814 (v₀ : ZMod (p ^ (m + 1))) (Z ω))
    (hg' : aux_decl_574 g' (fun ω α => aux_sym_2772 (m := m) ι r α ω) = fun ω => aux_sym_8814 (h_step_36150 : ZMod (p ^ (m + 1))) (Z ω)) :
    aux_sym_6129 (AuxNs4528.aux_sym_1354 (matrixDef_34 (-(v₀ : aux_sym_7932 p))) (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η))
             (AuxNs4528.aux_sym_1354 (matrixDef_34 (-(h_step_36150 : aux_sym_7932 p))) (AuxNs4528.hom (W.act.hom g') (W.fld_1840 g' Unit) η')) =
      primeSumDef p (m + 1) (aux_sym_10075 a U) (aux_sym_10075 a' U) := by
  have hunif := MeasureWittNs2.aux_lem_24835 (p := p) (m := m) (r := r) ι
  have hZ' : AuxNs2909 fun ω α => (fun (α : Fin (r + 1)) ω => Z ω α) α ω := aux_sym_5944
  have aux_sym_3777 : ∀ v : ℤ, AuxNs2909 fun ω α => ∑ β, ((matrixDef_314 r v α β : ℤ) : ZMod (p ^ (m + 1))) *
      (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
    intro v
    have e : (fun ω α => ∑ β, ((matrixDef_314 r v α β : ℤ) : ZMod (p ^ (m + 1))) *
        (fun (α : Fin (r + 1)) ω => Z ω α) β ω) = fun ω => aux_sym_8814 (v : ZMod (p ^ (m + 1))) (Z ω) := by
      funext ω α
      exact (MeasureWittNs2.zmod_sum_eq_lem_3 v (Z ω) α).symm
    rw [e]
    exact AuxNs1417.of_zmod_lem_269 aux_sym_5944 _
  have key : ∀ {b : Fin (r + 1) → ℕ → ℝ≥0} {ζ : aux_sym_3096 p W.M}, WittNnrealStruct S ι hφ (X := X) (U := U) ξ b ζ →
      ∀ {k : auxDef_4947} {v : ℤ}, aux_decl_574 k (fun ω α => aux_sym_2772 (m := m) ι r α ω) =
        (fun ω => aux_sym_8814 (v : ZMod (p ^ (m + 1))) (Z ω)) →
      ∀ t : aux_sym_7932 p, t + -(v : aux_sym_7932 p) ≠ 0 → t + -(v : aux_sym_7932 p) ≠ 1 →
      (AuxNs4528.aux_sym_1354 (matrixDef_34 (-(v : aux_sym_7932 p))) (AuxNs4528.hom (W.act.hom k) (W.fld_1840 k Unit) ζ)).aux_sym_347 (t : OnePoint (aux_sym_7932 p)) =
        ξ (fun (α : Fin (r + 1)) ω => Z ω α)
          (matrixDef_314 r (WittVector.teichmuller p (t + -(v : aux_sym_7932 p)) + ((v : ℤ) : AuxNs265 p))) (aux_decl_62 (m + 1) b) := by
    intro b ζ hζ k v hk t h_step_10306 hne1
    have hL : (fun α => aux_decl_574 k (aux_sym_2772 (m := m) ι r α)) =
        fun α ω => ∑ β, ((matrixDef_314 r v α β : ℤ) : ZMod (p ^ (m + 1))) * (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
      funext α ω
      have h1 := congrFun (congrFun hk ω) α
      exact h1.trans (MeasureWittNs2.zmod_sum_eq_lem_3 v (Z ω) α)
    rw [AuxNs4528.aux_eq_lem_2935, MeasureWittNs2.aux_eq_lem_15320, AuxNs4528.aux_eq_lem_14799]
    have e1 := hζ.fib (Units.mk0 (t + -(v : aux_sym_7932 p)) h_step_10306) hne1
    simp only [Units.val_mk0] at e1
    rw [e1]
    change k • ξ (aux_sym_2772 ι r) (matrixDef_314 r (WittVector.teichmuller p (t + -(v : aux_sym_7932 p)))) (aux_decl_62 (m + 1) b) = _
    rw [hξ.2.aux_sym_2144 _ _ _ _ hunif (MeasureWittNs2.aux_lem_33104 _), hL,
      hξ.2.pull (fun (α : Fin (r + 1)) ω => Z ω α) (matrixDef_314 r v)
        (matrixDef_314 r (WittVector.teichmuller p (t + -(v : aux_sym_7932 p)))) _ hZ' (aux_sym_3777 v) (MeasureWittNs2.aux_lem_33104 _),
      MeasureWittNs2.aux_eq_lem_8296, aux_eq_lem_11843]
  haveI : Infinite (OnePoint (aux_sym_7932 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have aux_sym_398 : ∀ᶠ s in Filter.cofinite,
      aux_sym_6129 ((AuxNs4528.aux_sym_1354 (matrixDef_34 (-(v₀ : aux_sym_7932 p))) (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η)).aux_sym_347 s)
        ((AuxNs4528.aux_sym_1354 (matrixDef_34 (-(h_step_36150 : aux_sym_7932 p))) (AuxNs4528.hom (W.act.hom g') (W.fld_1840 g' Unit) η')).aux_sym_347 s) =
      primeSumDef p (m + 1) (aux_sym_10075 a U) (aux_sym_10075 a' U) := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((v₀ : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)),
      (((v₀ : aux_sym_7932 p) + 1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ((h_step_36150 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)),
      (((h_step_36150 : aux_sym_7932 p) + 1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))} : Set (OnePoint (aux_sym_7932 p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, aux_sym_6544, aux_sym_1186⟩ := hmem
      apply hs
      have a0 : t + -(v₀ : aux_sym_7932 p) ≠ 0 := fun h => n0 (by rw [show t = (v₀ : aux_sym_7932 p) by linear_combination h])
      have a1 : t + -(v₀ : aux_sym_7932 p) ≠ 1 := fun h => n1 (by rw [show t = (v₀ : aux_sym_7932 p) + 1 by linear_combination h])
      have aux_sym_3389 : t + -(h_step_36150 : aux_sym_7932 p) ≠ 0 := fun h => aux_sym_6544 (by rw [show t = (h_step_36150 : aux_sym_7932 p) by linear_combination h])
      have aux_sym_8407 : t + -(h_step_36150 : aux_sym_7932 p) ≠ 1 := fun h => aux_sym_1186 (by rw [show t = (h_step_36150 : aux_sym_7932 p) + 1 by linear_combination h])
      have hx : (WittVector.teichmuller p (t + -(h_step_36150 : aux_sym_7932 p)) + ((h_step_36150 : ℤ) : AuxNs265 p)).coeff 0 =
          (WittVector.teichmuller p (t + -(v₀ : aux_sym_7932 p)) + ((v₀ : ℤ) : AuxNs265 p)).coeff 0 := by
        rw [MeasureWittNs2.witt_coeff_lem_9, MeasureWittNs2.witt_coeff_lem_9, neg_add_cancel_right, neg_add_cancel_right]
      rw [key hη hg t a0 a1, key aux_sym_600 hg' t aux_sym_3389 aux_sym_8407, eq_of_coeff_lem_12 S hU hUI ok hξ ha' h_step_18759 hZ' hx]
      exact of_nnreal_lem_52 S hU hUI ok hξ ha ha' hZ' _
  refine tendsto_nhds_unique (AuxNs4528.tendsto_nhds_lem_252 _ _) ?_
  exact tendsto_const_nhds.congr' (aux_sym_398.mono fun s hs => hs.symm)

end aux_sym_10207.AuxNs829.AuxNs2881
