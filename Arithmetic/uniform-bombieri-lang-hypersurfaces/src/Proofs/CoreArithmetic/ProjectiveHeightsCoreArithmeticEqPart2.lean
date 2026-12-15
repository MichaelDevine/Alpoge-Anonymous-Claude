import Proofs.PolynomialRings.ProjectiveHeightsPolynomialRingsExists
import Proofs.CoreArithmetic.AbelianHeightsNs264ArtinGaloisNs206
import Proofs.CoreArithmetic.HeightTransferArtinGaloisEq
import Proofs.MatrixLinear.BrodyCountArtinGaloisEq
import Proofs.ArtinGalois.BrodyBase
import Proofs.MatrixLinear.BrodyMvpolyPolyEq
import Proofs.PolynomialRings.BrodyFinitePolynomialRingsCoeff
import Proofs.MatrixLinear.BrodyPolynomialRingsEq

namespace Arithmetic2.ProjectiveHeights

open V.EffectiveForm HeightTransfer MilnorWood Brody AbelianHeightsNs264

theorem core_arithmetic_eq_lem_22758 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) : CoreArithmeticNs3494 (jump^[5] G) IsMvpolyPolyExistsPred124 := by
  have t := PolynomialRingsNs966.witt_subspace_prop_of_witt_mvpoly_lem_78 (h.abs_le_lem_2052 3) fun _ h' => core_arithmetic_eq_lem_17696 _ _ ⟨h, h'⟩
  have zmod_exists_lem_60 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[5] G = f (f (f^[3] G)) := fun _ => rfl
  rw [zmod_exists_lem_60]
  generalize jump (jump^[3] G) = H at t
  have h₀ := t.good
  have e := PolynomialRingsNs966.core_arithmetic_prop_lem_2590
  have p := Cone.core_arithmetic_prop_lem_2590
  have matrixDetMatrixDef_20 := p.divisors p.present (e.val_fld_3480 t.val_fld_1906 t.val_fld_1438 t.val_fld_5574)
    (e.val_fld_4202 t.val_fld_1438 t.dual t.ext)
  have ul := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => e.val_fld_1480 t.conductor _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0) (t.generator.at h₀ 0)
  have mvpolyPolyIdealDef_138 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => e.IsSubmoduleCoeffWittLtPred t.pole _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0) (t.generator.at h₀ 0)
  have matrix_linear_eq_lem_2250 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => e.cut _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have cl := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.clear _ _ h
  have core_arithmetic_eq_lem_13698 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => p.polynomial_rings_prop_of_finrank_lem p.present _ _ h (ul.at h₀ 1) (mvpolyPolyIdealDef_138.at h₀ 1)
    (e.val_fld_1584 t.pole _ (t.matrix_linear_eq_lem_6808.at h₀ 1)) (matrix_linear_eq_lem_2250.at h₀ 1)
  have ce := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => PolynomialRingsFiniteNs t.pole matrixDetMatrixDef_20 _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 2) (core_arithmetic_eq_lem_13698.at h₀ 2) (cl.at h₀ 2)
  exact (h₀.core_arithmetic_eq_lem_22326 3 fun _ h => MatrixLinearNs890 (MatrixLinearCountNs t.pole) MatrixLinearNs2626 _ _ h (ce.at h₀ 3)).next h₀

theorem core_arithmetic_le_lem_3008 {m k : ℕ} (h : m ≤ k) (b : ℕ) : (ack m)^[5] b ≤ (ack k)^[5] b :=
  (ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x h) 5 b

theorem norm_le_of_sum_lem_22 (k b : ℕ) : (ack k)^[5] b ≤ ack (k + 1) (b + 5) := Nat.add_comm 5 b ▸ abs_le_lem_322 k 5 b

theorem core_arithmetic_eq_lem_19484 {m : ℕ} (hm : 16 ≤ m) : ArtinGaloisNs206 (jump (ack m)^[5]) :=
  core_arithmetic_prop_lem_1806 (core_arithmetic_le_lem_4616 (m := 4) (by norm_num)) (core_arithmetic_le_lem_4616 (by omega))
    (fun b => (abs_le_lem_224 (fun _ => le_rfl) 9 b).trans (core_arithmetic_le_lem_3008 (by omega) b))
    (fun b => (core_arithmetic_le_lem_6440 b).trans (core_arithmetic_le_lem_3008 hm b)) core_arithmetic_eq_lem_3246.1.2.1

theorem core_arithmetic_eq_lem_11036 (mono : IsMvpolyPolyLtPred30) {m : ℕ} (hm : 16 ≤ m) : CoreArithmeticNs3494 (jump (ack m)^[5])^[99 ^ 1] LevelWith :=
  have k := core_arithmetic_eq_lem_19484 hm
  have hK : CoreArithmeticNs3170 (ack m)^[5] := core_arithmetic_le_lem_4616 (by omega)
  k.good.core_arithmetic_eq_lem_22326 0 fun _ h => abelian_heights_prop_lem_62 mono MatrixLinearNs196 core_arithmetic_eq_lem_116 ⟨hK, hK.core_arithmetic_le_lem_926 (i := 1) (by norm_num)⟩
    (core_arithmetic_eq_lem_22758 (core_arithmetic_le_lem_4616 (m := 4) (by norm_num)) _ fun b =>
      (abs_le_lem_224 (fun _ => le_rfl) 5 b).trans (core_arithmetic_le_lem_3008 (by omega) b)) h (k.core_arithmetic_eq_of_log_lem_2 _ fun _ => le_rfl)

theorem core_arithmetic_le_lem_3328 {m : ℕ} (hm : 4 ≤ m) (b : ℕ) : jump (jump (ack m)^[5]) b ≤ ack (m + 3) (b + 5) :=
  (combinatorics_graph_le_lem_828 (by omega) (combinatorics_graph_le_lem_828 hm fun _ => le_rfl) b).trans (norm_le_of_sum_lem_22 _ b)

theorem core_arithmetic_le_lem_4614 (mono : IsMvpolyPolyLtPred30) {m : ℕ} (hm : 16 ≤ m) : LevelWith fun g => ack (m + 3) (g + 5) :=
  (core_arithmetic_eq_lem_11036 mono hm).next (core_arithmetic_eq_lem_19484 hm).good (by norm_num) _ (core_arithmetic_le_lem_3328 (by omega))

theorem core_arithmetic_eq_lem_9484 (mono : IsMvpolyPolyLtPred30) {j m : ℕ} (hj : j ≤ m) (hm : 16 ≤ m) (levels : WittSubspaceNs138 fun n => n * ack j (n + 1)) :
    (IsMvpolyPolyLogHeightExistsPred60 fun g => ack (m + 3) (g + 5)) ∧ (IsMvpolyPolyExistsPred206 fun g => ack (m + 5) (g + 5)) ∧
      (SearchHeights.AbelianHeightsStruct226 → IsArtinGaloisEqPred1988 → IsAbelianHeightsEqZeroPred2 fun g => ack (m + 5) (g + 5)) := by
  have k := core_arithmetic_eq_lem_19484 hm
  have k' := core_arithmetic_eq_lem_19484 (hm.trans m.le_succ)
  have hK : CoreArithmeticNs3170 (ack m)^[5] := core_arithmetic_le_lem_4616 (by omega)
  have hK' : CoreArithmeticNs3170 (ack (m + 1))^[5] := core_arithmetic_le_lem_4616 (by omega)
  have up : ∀ b, jump (ack m)^[5] b ≤ (ack (m + 1))^[5] b := combinatorics_graph_le_lem_828 (by omega) fun _ => le_rfl
  have small : ∀ b, ack j b ≤ jump (ack m)^[5] b := fun b => ((ack_mono_left b hj).trans
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right m x).le) 4 _)).trans (hK.core_arithmetic_le_lem_3312 b)
  have top : ∀ b, jump (jump (jump (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (combinatorics_graph_le_lem_828 (by omega) (combinatorics_graph_le_lem_828 (by omega) (combinatorics_graph_le_lem_828 (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (norm_le_of_sum_lem_22 _ b)
  have two := core_arithmetic_le_lem_3328 (m := m) (by omega)
  have le := core_arithmetic_eq_lem_11036 mono hm
  have mid := hK'.core_arithmetic_le_lem_926 (i := 2) (by norm_num)
  generalize jump (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have artin_galois_mem_lem_526 := hG.core_arithmetic_eq_lem_22326 1 fun _ h => WittSubspaceStruct202 levels (fun n hn => Nat.mul_pos hn (ack_pos _ _))
    (fun n => hG.up (hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 2 n) ((small _).trans (hG.abelian_heights_le_lem_2 (i := 1)
      ((Nat.le_succ _).trans (hG.witt_subspace_le_lem_236 n))))) (by norm_num)) h (le.at hG 1)
  have lift : Lift (jump (jump K)) fun g => ack (m + 5) (g + 5) :=
    ⟨k'.good.jump, fun b => (k'.good.jump.core_arithmetic_le_lem_926 (i := 1) (by norm_num) b).trans (top b)⟩
  have field := artin_galois_mem_lem_526 _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b)
  exact ⟨artin_galois_mem_lem_526.next hG (by norm_num) _ two, abs_lt_lem_188 k'.good k'.good.core_arithmetic_le_lem_3312 lift k'.witt_subspace_eq_of_mvpoly_poly_lem_350 k'.core_arithmetic_eq_lem_18102 field,
    fun dual all => polynomial_rings_prop_lem_1660 dual all k'.good k'.good.core_arithmetic_le_lem_3312 lift k'.witt_subspace_eq_of_mvpoly_poly_lem_350 k'.core_arithmetic_eq_lem_18102 field⟩

end Arithmetic2.ProjectiveHeights
