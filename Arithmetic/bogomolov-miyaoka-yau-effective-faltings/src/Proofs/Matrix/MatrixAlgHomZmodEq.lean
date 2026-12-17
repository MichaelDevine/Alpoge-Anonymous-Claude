import Proofs.Matrix.MatrixZmodPrime13
import Proofs.WittVector.WittMatrixRingHom

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs5935

theorem eq_of_matrix_zmod_lem_93 {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n}
    {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ} (hR : MatrixZmodNnrealStruct ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] {Z : A → aux_sym_1797 → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) {w w' : Matrix σ A (AuxNs265 p)}
    (hw : AuxNs564 w) (hw' : AuxNs564 w') (a : σ × Fin n → ℝ≥0) :
    aux_sym_6129 (ξ Z w' a) (ξ Z w' a) = aux_sym_2804 (ξ Z w a) ^ 2 := by
  rw [← aux_sym_2604, hR.gram Z w' a a aux_sym_5944 hw', hR.gram Z w a a aux_sym_5944 hw]

theorem sum_le_of_prime_lem_5 {p : ℕ} [Fact p.Prime] (W : aux_sym_1256.zmodPrimeDef_17 p) {k : ℕ}
    {N : Fin k → OnePoint (aux_sym_1256.aux_sym_7932 p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M) (hc : c.AuxNs1207) (s : OnePoint (aux_sym_1256.aux_sym_7932 p)) :
    ∑ v, c.aux_sym_281 (N v) (u v) - c.aux_sym_92 ≤ aux_sym_6129 (aux_decl_254 p N u s) (c.aux_sym_347 s) := by
  classical
  have hle := (aux_sym_1256.aux_lem_17755 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [aux_sym_10033.AuxNs4528.AuxNs6552, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have h_step_23817 := aux_sym_10033.AuxNs4528.aux_le_lem_412 c (aux_sym_1256.aux_sym_48 p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [aux_sym_1256.aux_eq_lem_14502] at h_step_23817
  unfold aux_decl_254
  rw [aux_sym_876]
  linarith

end AuxNs5935

open AuxNs5935 in
theorem aux_lem_32296 : AuxNs5935 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s aux_sym_5944 hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s aux_sym_5944 hw hinj hI hN hs
  have hK : Function.Injective (fun v => algHomZmodDef_7 (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sum_le_of_prime_lem_5 W hK (fun v => ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) c hc.fin (auxDef_5373 s)
  rw [hc.fib] at key
  have aux_sym_8921 := hc.deg
  simp only [eq_of_matrix_zmod_lem_93 hR aux_sym_5944 hw (AuxNs4887.AuxNs3897.of_matrix_lem_276 hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at aux_sym_8921
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
