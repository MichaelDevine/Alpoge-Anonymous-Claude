import Proofs.CoreArithmetic.WittSubspaceWeightNs10CoreArithmeticEq
import Proofs.PolynomialRings.WittSubspaceNs38PolynomialRings1128
import Proofs.MatrixLinear.CombinatoricsGraphNs812ArtinGaloisEq

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
open Arithmetic2.E.CoreArithmeticNs156

theorem mono_le_lem_22 {S N S' N' : ℕ} (hS : S ≤ S') (hN : N ≤ N') : coreArithmeticDef_220 S N ≤ coreArithmeticDef_220 S' N' :=
  (Function.monotone_iterate_of_id_le core_arithmetic_le_lem_1564 hS N).trans
    (Monotone.iterate (f := mvpolyPolyDef_420) (fun _ _ h => Nat.mul_le_mul (Nat.succ_le_succ h) h) S' hN)

theorem core_arithmetic_eq_lem_2604 (S N S' N' : ℕ) (hS : S ≤ S') (hN : N ≤ N') : CoreArithmeticNs1322.IsMvpolyPolyPrimeExistsPred70 S N (coreArithmeticDef_220 S' N') := by
  intro p _ hp K _ _ _ ι _ _ dep Q γ h1 h2 h3 h4 h5
  obtain ⟨h, δ, a, b, c, d⟩ := Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812.witt_subspace_eq_lem_3472 S N p ((mono_le_lem_22 hS hN).trans_lt hp) K ι dep Q γ h1 h2 h3 h4 h5
  exact ⟨h, δ, a, b, c.trans (mono_le_lem_22 hS hN), d⟩

theorem tot_deg_le_lem_24 : PolynomialRingsNs270 (polynomialRingsDef_586 coreArithmeticDef_220) (IsMvpolyPolyLePred88 coreArithmeticDef_220) :=
  polynomial_rings_prop_lem_1162 CoreArithmeticNs1322.abs_eq_lem_304 CoreArithmeticNs1322.matrix_linear_le_lem_410 CoreArithmeticNs1322.artin_galois_exists_lem_296 CoreArithmeticNs1322.artin_galois_eq_lem_4924 CoreArithmeticNs1322.inj_eq_lem_212
    WittSubspaceNs344.witt_subspace_prop_lem_2 core_arithmetic_eq_lem_14920 (CombinatoricsGraphNs40.core_arithmetic_lt_lem_394 core_arithmetic_eq_lem_16928) WittSubspaceNs344.matrix_linear_le_lem_1230 WittSubspaceNs344.artin_galois_exists_lem_92
    WittSubspaceNs344.core_arithmetic_ne_zero_lem_704 WittSubspaceNs344.coreArithmeticDef_1096 core_arithmetic_eq_lem_2604

theorem core_arithmetic_eq_lem_14708 : IsWittSubspaceEqPred234 polynomialRingsDef_226 :=
  polynomial_rings_prop_lem_1814 core_arithmetic_eq_lem_14920 WittSubspaceNs344.witt_subspace_eq_lem_3258 WittSubspaceNs344.tot_deg_eq_lem_40 WittSubspaceNs344.coeff_eq_lem_66 WittSubspaceNs344.witt_subspace_lt_lem_72 WittSubspaceNs344.core_arithmetic_eq_lem_304 WittSubspaceNs344.padic_val_log_prime_eq_lem
    WittSubspaceNs344.coreArithmeticDef_1096

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
