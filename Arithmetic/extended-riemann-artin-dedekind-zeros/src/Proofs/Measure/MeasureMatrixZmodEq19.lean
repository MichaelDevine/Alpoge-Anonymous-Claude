module
public import Proofs.Measure.MeasurePrimeFilter13
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.Measure.MeasureMatrixZmodEq12
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureMatrixPrime6
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Submodule.SubmoduleLinearMapZmod19
public import Proofs.Measure.MeasureSubmoduleLinIndepLe5

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs3775
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)

theorem eq_of_nnreal_lem_221 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) {ξ : matrixZmodNnrealDef_2 W (m + 1)}
    (hξ : auxDef_1628 S U lam m ξ) {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 (m + 1) c) :
    zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) 1 = ξ (fun l : Fin (r + 1) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p m)) (matrixDef_314 r (1 : AuxNs265 p)) (aux_decl_62 (m + 1) c) := by
  have aux_sym_5944 : AuxNs2909 fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p m) ω := by
    have h := aux_lem_18355 (p := p) (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) ω) =
        fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p m) ω := by
      funext ω l
      rw [AuxNs1518.aux_lem_32901]
    rwa [e] at h
  have aux_sym_2202 : ∀ (α : Fin (r + 1)) (ω : aux_sym_1797),
      aux_sym_8814 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p m) ω) α =
        ∑ β, ((matrixDef_314 r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * aux_sym_4243 ι (aux_sym_253 (β : ℕ) : aux_sym_7019 p m) ω := by
    intro α ω
    simp [aux_sym_8814, matrixDef_314, Matrix.mulVec, dotProduct]
  have hE := AuxNs1417.of_zmod_lem_269 aux_sym_5944 ((1 : ℤ) : ZMod (p ^ (m + 1)))
  have h_step_42058 : AuxNs2909 fun ω (α : Fin (r + 1)) =>
      ∑ β, ((matrixDef_314 r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * aux_sym_4243 ι (aux_sym_253 (β : ℕ) : aux_sym_7019 p m) ω := by
    convert hE using 1
    funext ω α
    exact (aux_sym_2202 α ω).symm
  have hframe : AuxNs564 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) := by
    have e : (fun (α l : Fin (r + 1)) => ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) α l).coeff 0) =
        fun α => Pi.basisFun (aux_sym_7932 p) (Fin (r + 1)) α := by
      funext α l
      rw [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
      by_cases h : α = l
      · subst h
        simp
      · simp [h, Ne.symm h]
    unfold AuxNs564
    rw [e]
    exact (Pi.basisFun (aux_sym_7932 p) (Fin (r + 1))).linearIndependent
  have h_step_47478 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) * (matrixDef_314 r (1 : ℤ)).map (Int.cast : ℤ → AuxNs265 p) =
      matrixDef_314 r (1 : AuxNs265 p) := by
    rw [Matrix.one_mul]
    ext i l
    simp [matrixDef_314, Matrix.map_apply]
  have aux_sym_3375 := hξ.2.pull (fun l : Fin (r + 1) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p m)) (matrixDef_314 r (1 : ℤ))
    (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) (aux_decl_62 (m + 1) c) aux_sym_5944 h_step_42058 hframe
  unfold zmodDef_34
  rw [eq_of_zmod_nnreal_lem_42 S hc hU hUI hE,
    ← hξ.2.base (fun (α : Fin (r + 1)) ω => aux_sym_8814 ((1 : ℤ) : ZMod (p ^ (m + 1)))
      (fun l : Fin (r + 1) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p m) ω) α) (aux_decl_62 (m + 1) c) hE,
    ← h_step_47478]
  refine (congrArg (fun E : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1)) => ξ E 1 (aux_decl_62 (m + 1) c))
    (funext fun α => funext fun ω => aux_sym_2202 α ω)).trans ?_
  convert aux_sym_3375 using 1

end aux_sym_10207.AuxNs829.AuxNs3775
