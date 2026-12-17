import Proofs.Matrix.MatrixZmodPrime13
import Proofs.WittVector.WittMatrixRingHom

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs1970

variable {p : ℕ} [Fact p.Prime]

theorem aux_injective_lem_13 {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => algHomZmodDef_7 (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem zmod_dist_le_lem_14 {W : aux_sym_1256.zmodPrimeDef_17 p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F) (s : OnePoint (aux_sym_1256.aux_sym_7932 p)) :
    dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u s) (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := aux_injective_lem_13 hN
  refine (aux_sym_1256.dist_sum_le_lem_6 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem aux_sym_4301 [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}
    (hR : MatrixZmodNnrealStruct ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) {w w' : Matrix σ A (AuxNs265 p)} (a : σ × Fin n → ℝ≥0) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    (hw : AuxNs564 w) (hw' : AuxNs564 w') : aux_sym_2804 (ξ Z w a) = aux_sym_2804 (ξ Z w' a) := by
  have h := hR.gram Z w a a aux_sym_5944 hw
  have h' := hR.gram Z w' a a aux_sym_5944 hw'
  rw [AuxNs3948.aux_sym_2604] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (AuxNs3948.aux_sym_6881 _) (AuxNs3948.aux_sym_6881 _) two_ne_zero).1 h

end AuxNs1970

open AuxNs1970 in
theorem aux_lem_20175 : AuxNs1970 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s aux_sym_5944 hw hinj hI hN hs
  set z : AuxNs265 p → W.M.F := fun t => ξ Z (matrixDef_287 top bot t w) a
  set X := aux_sym_2804 (ξ Z w a)
  have hX : 0 ≤ X := AuxNs3948.aux_sym_6881 _
  have hzs : aux_sym_2804 (z s) = X :=
    aux_sym_4301 hR Z a aux_sym_5944 (AuxNs4887.AuxNs3897.of_matrix_lem_276 hinj s hw) hw
  have hex := hE Z w a top bot k N s aux_sym_5944 hw hinj hI hN hs
  have hd := zmod_dist_le_lem_14 hN u (fun v => z (N v : AuxNs265 p)) (auxDef_5373 s)
  have hip := dist_le_lem_5 (z s) (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) (fun v => z (N v : AuxNs265 p)) (auxDef_5373 s))
    (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s))
  rw [aux_sym_876 (z s), aux_sym_876 (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : AuxNs265 p))) = k * X ^ 2 - X * ∑ v, dist (u v) (z (N v : AuxNs265 p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : AuxNs265 p))) - aux_sym_2564 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold aux_sym_2564 at hex ⊢
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
