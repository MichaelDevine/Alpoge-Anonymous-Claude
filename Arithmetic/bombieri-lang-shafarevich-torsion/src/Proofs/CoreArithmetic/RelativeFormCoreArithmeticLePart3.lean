import Proofs.WittSubspace.RelativeFormWittSubspaceStruct94
import Proofs.CoreArithmetic.VCoreArithmeticEqPart4
import Proofs.CoreArithmetic.AllDegreesFormFinrankLt68
import Proofs.MatrixLinear.AllDegreesFormInfPlaceNormPart2
import Proofs.WittSubspace.AllDegreesFormWittSubspaceNe
import Proofs.WittSubspace.WittSubspaceNs612Ideal56
import Proofs.WittSubspace.WittSubspaceNs612MatrixLinear792
import Proofs.WittSubspace.WittSubspaceNs612InfPlace42
import Proofs.WittSubspace.WittSubspaceNs612LogLeInf
import Proofs.MatrixLinear.CoreArithmeticNs3806MvpolyPolyDeriv
import Proofs.ArtinGalois.CoreArithmeticNs3806DegreesArtinGaloisMem
import Proofs.WittSubspace.CoreArithmeticNs3806FinrankLe206
import Proofs.CoreArithmetic.CoreArithmeticNs3806CoreArithmeticLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs3806CoreArithmeticLe

noncomputable section
namespace Arithmetic2.RelativeForm
open Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612

namespace CoreArithmeticNs3514

theorem core_arithmetic_le_lem_6188 {y c i j : ℕ} (hy : 2 ≤ y) (hc : c ≤ 2 ^ j) (hij : i + j ≤ 100) :
    c * y ^ i ≤ y ^ 100 :=
  calc c * y ^ i ≤ y ^ j * y ^ i := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hy j))
    _ = y ^ (j + i) := (pow_add y j i).symm
    _ ≤ y ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)

theorem core_arithmetic_le_lem_3778 {a : ℕ} {G G' : ℕ → ℕ} (hs : CoreArithmeticNs24 a G G') (b : ℕ) : (b + 2) ^ 100 ≤ G' b := by
  obtain ⟨⟨hmono, h_le_hyp_5482⟩, h_step_hyp_28920⟩ := hs
  have coreArithmeticDef_2274 : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      (by omega : x + 2 ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
    have h2 := h_le_hyp_5482 x
    unfold coreArithmeticDef_1626 at h2
    show x ≤ G x
    omega
  have hfb : (b + 2) ^ 100 ≤ G b := by
    have h2 := h_le_hyp_5482 b
    unfold coreArithmeticDef_1626 at h2
    have h3 : 100 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2).trans' (by norm_num)
    calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
      _ ≤ G b := h2
  calc (b + 2) ^ 100 ≤ G b := hfb
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := h_step_hyp_28920 b

theorem core_arithmetic_le_lem_4372 {a : ℕ} {G G' : ℕ → ℕ} (hs : CoreArithmeticNs24 a G G') (b : ℕ) : 16 * (b + 4) ^ 4 ≤ G' b := by
  have h1 : (b + 4) ^ 4 ≤ (2 * (b + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : 16 * (2 * (b + 2)) ^ 4 = 256 * (b + 2) ^ 4 := by ring
  have h3 : 256 * (b + 2) ^ 4 ≤ (b + 2) ^ 100 := core_arithmetic_le_lem_6188 (j := 8) (by omega) (by norm_num) (by norm_num)
  have h4 := core_arithmetic_le_lem_3778 hs b
  have h5 : 16 * (b + 4) ^ 4 ≤ 16 * (2 * (b + 2)) ^ 4 := Nat.mul_le_mul_left 16 h1
  omega

theorem core_arithmetic_le_lem_6402 {a : ℕ} {G G' : ℕ → ℕ} (hs : CoreArithmeticNs24 a G G') (b : ℕ) : 100 * (b + 2) ^ 4 ≤ G' b :=
  (core_arithmetic_le_lem_6188 (j := 7) (by omega) (by norm_num) (by norm_num)).trans (core_arithmetic_le_lem_3778 hs b)

theorem core_arithmetic_le_lem_4818 {a : ℕ} {G G' : ℕ → ℕ} (hs : CoreArithmeticNs24 a G G') (b : ℕ) : 20 * (b + 1) ≤ G' b := by
  have h1 : 32 * (b + 2) ^ 1 ≤ (b + 2) ^ 100 := core_arithmetic_le_lem_6188 (j := 5) (by omega) (by norm_num) (by norm_num)
  have h2 := core_arithmetic_le_lem_3778 hs b
  have h3 : 20 * (b + 1) ≤ 32 * (b + 2) ^ 1 := by rw [pow_one]; omega
  omega

end CoreArithmeticNs3514

open CoreArithmeticNs3514 Variants.CoreArithmeticNs3806 Variants.CoreArithmeticNs3806.CoreArithmeticNs790 Variants.CoreArithmeticNs3806.CoreArithmeticNs2754 in
theorem core_arithmetic_eq_lem_5460 : CoreArithmeticNs3514 := by
  have short := abs_eq_lem_1184 (inf_place_eq_lem_14 core_arithmetic_eq_lem_23668) witt_subspace_ne_zero_lem_8
  have core_arithmetic_prop_lem_2590 := artin_galois_exists_lem_840 V.core_arithmetic_eq_lem_17390
  have merge := witt_subspace_eq_lem_392 (witt_subspace_eq_lem_350 core_arithmetic_eq_lem_23668) (witt_subspace_eq_lem_3306 matrix_linear_eq_lem_11342)
    (witt_subspace_eq_lem_2742 matrix_linear_eq_lem_11342 core_arithmetic_eq_lem_23668)
  refine ⟨fun a G G' hs => ?_, fun a G G' hs => ?_, fun a G G' hs => ?_⟩
  · intro μ _ _
    refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, short μ⟩
    exact_mod_cast core_arithmetic_le_lem_4818 hs (Fintype.card μ)
  · intro N n k a' a'' κ E hn
    refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a'' + 1) + a' + k,
      (abelian_heights_le_lem_322 N k a' a'' κ E _ (by omega)).trans (core_arithmetic_le_lem_4372 hs _),
      fun Γ k' hk' => core_arithmetic_prop_lem_2590 N n k a' a'' κ E hn Γ k' ?_⟩
    exact (core_arithmetic_le_lem_66 N k a' a'' κ E Γ _ (by omega)).trans ((core_arithmetic_le_lem_4372 hs _).trans hk')
  · intro ζ φ _ _ A g C hcard hC
    exact ⟨cardDef_66 ζ φ A C, (core_arithmetic_le_of_card_lem_2 ζ φ A g C hcard hC).trans (core_arithmetic_le_lem_6402 hs g),
      merge ζ φ A C⟩

end Arithmetic2.RelativeForm
