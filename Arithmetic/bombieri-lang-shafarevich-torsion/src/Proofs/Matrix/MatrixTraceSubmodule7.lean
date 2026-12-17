import Proofs.Polynomial.PolyMatrixSubmodule6
import Proofs.Matrix.MatrixTraceComplexLe2
set_option autoImplicit false

namespace aux_sym_7646.aux_sym_8701
open Matrix hiding vec
open scoped InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

theorem aux_lem_28129 : algHomComplexListDef → matrixTraceComplexDef → matrixSubmoduleComplexDef_7 := by
  intro pl aux_sym_2124 n r p N T Y aux_sym_8744 hN wt on sp
  obtain ⟨aux_sym_8152, v⟩ := aux_sym_2124 r
  have aux_sym_1793 : ∀ X : Matrix (Fin r) (Fin r) ℂ, ‖aux_sym_317 X‖ ^ 2 = (trace (Xᴴ * X)).re := fun X => by
    rw [← (v X X).1]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (aux_sym_317 X)).symm
  obtain ⟨-, p2, aux_sym_838, -⟩ := pl (Matrix (Fin r) (Fin r) ℂ) n N
  obtain ⟨aux_sym_1323, -, aux_sym_1492, aux_sym_4257, -⟩ := aux_sym_838 aux_sym_8744
  have he : ∀ k, (aux_sym_297 n k N)ᴴ = aux_sym_297 n k N := (p2 (fun x x' => xᴴ = x') N conjTranspose_one hN (by
    rintro x _ y _ rfl rfl
    exact ⟨conjTranspose_add x y, conjTranspose_mul x y⟩) (by
    rintro c x _ rfl
    exact (conjTranspose_smul (c : ℂ) x).trans (congrArg (· • xᴴ) (Complex.conj_ofReal c)))).1
  have aux_sym_8407 : ‖aux_sym_317 N‖ ^ 2 ≤ (n : ℝ) ^ 2 * r := by
    rw [aux_sym_1793, hN]
    refine AuxNs195.aux_decl_947 (P := fun k => aux_sym_297 n k N) aux_sym_1492 aux_sym_4257 fun k => (sq_nonneg ‖aux_sym_317 (aux_sym_297 n k N)‖).trans_eq ?_
    rw [aux_sym_1793, he, aux_sym_1323, if_pos rfl]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 sp
  have e : ∑ a, c a • Y a = T := aux_sym_8152.1 (by simpa only [map_sum, map_smul] using hc)
  have e2 : aux_sym_317 (Tᴴ * T - T * Tᴴ) = ∑ a, c a • aux_sym_317 (Tᴴ * Y a - Y a * Tᴴ) := by
    have h := AuxNs195.aux_sym_1126 Tᴴ c Y
    rw [e] at h
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have aux_sym_6691 := AuxNs195.aux_sym_13 on (fun a => aux_sym_317 (Tᴴ * Y a - Y a * Tᴴ)) c
  rw [hc, ← e2] at aux_sym_6691
  have aux_sym_5404 : 2 * ‖aux_sym_317 T‖ ^ 2 ≤ ‖aux_sym_317 N‖ * ‖aux_sym_317 (Tᴴ * T - T * Tᴴ)‖ := by
    refine le_trans (le_of_eq ?_) (re_inner_le_norm (𝕜 := ℂ) _ _)
    rw [(v _ _).1, hN, AuxNs195.aux_sym_752 wt, aux_sym_1793]
    simp
  exact AuxNs195.aux_sym_373 (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _) aux_sym_5404 aux_sym_8407 aux_sym_6691

end aux_sym_7646.aux_sym_8701
