import Proofs.MatrixLinear.CoreArithmeticNs2568DecompMatrixLinearDecomp
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix PureShimura.L LieModule LieAlgebra
section SchemeSetting
variable {n : ℕ} (L : MatrixMatrixSumStruct n)
end SchemeSetting
section Decomp
variable {n : ℕ} (L : MatrixMatrixSumStruct n)
variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Decomp
section Roots
open LieAlgebra.IsKilling
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Roots
section FinrankLinIndepSubmoduleStruct2
open Polynomial
variable {n : ℕ}
end FinrankLinIndepSubmoduleStruct2
section Delta
open Polynomial
variable {n : ℕ} (δ : CoreArithmeticNs1920 n ℚ)
end Delta
section CoreArithmeticNs2664
variable {n : ℕ}
end CoreArithmeticNs2664
section Setup
open Polynomial
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (δ : CoreArithmeticNs1920 n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))
variable {L δ 𝔱}
end Setup
section IsPrimeZmodLtPred8
open Polynomial
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end IsPrimeZmodLtPred8
section CoreArithmeticNs518
open Polynomial
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end CoreArithmeticNs518
section Pos
open Complex
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pos
section Pair
open PureShimura
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pair
section CoreArithmeticNs3330
open PureShimura
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end CoreArithmeticNs3330
section Maps
open PureShimura Polynomial
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Maps
section ArtinGaloisNs2148
open PureShimura Polynomial
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end ArtinGaloisNs2148
section h_step_hyp_14944
open PureShimura Polynomial
variable {n : ℕ} {δ : CoreArithmeticNs1920 n ℚ} {N : ℕ} {A : CoreArithmeticNs1920 n ℤ}
end h_step_hyp_14944
section Res
open PureShimura Polynomial
variable {n : ℕ} {δ : CoreArithmeticNs1920 n ℚ} {N : ℕ} {A : CoreArithmeticNs1920 n ℤ}
end Res
section h_step_hyp_63152
open PureShimura Polynomial
variable {n : ℕ} {δ : CoreArithmeticNs1920 n ℚ} {N : ℕ} {A : CoreArithmeticNs1920 n ℤ}
end h_step_hyp_63152
section PolynomialRingsNs712
open PureShimura
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end PolynomialRingsNs712
section CombinatoricsGraphNs366
open PureShimura Polynomial
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end CombinatoricsGraphNs366
section Main
open PureShimura Polynomial
theorem artin_galois_eq_lem_2206 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] [CombinatoricsGraphNs140] : PureShimura.CoreArithmeticNs2568.T.IsPolyLogSuppNeZeroPred := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, prop_fld_860, h_step_hyp_54376⟩, ⟨hhom, ⟨N, h_step_hyp_62672, h_exists_hyp_264⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (matrix_linear_mem_lem_2370 D.L ℚ).det ≠ 0 := det_ne_zero_lem_14 D.mem
  have det_ne_zero_fld : (matrix_linear_mem_lem_2370 D.L ℂ).det ≠ 0 := det_ne_zero_lem_14 D.mem
  obtain ⟨val_fld_4070, diff_det_eq_of_matrix_lem_6, A, -, hA, -⟩ := h_exists_hyp_264
  have hs : PolynomialRingsNs2058.AbelianHeightsNs16 D.L δ 𝔱 := ⟨hk, hhom.1, diff_det_eq_of_matrix_lem_6, h_step_hyp_54376, prop_fld_860, hsep, hreg, hn⟩
  have hxp : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := PolynomialRingsNs2058.polynomial_rings_exists_lem h_step_hyp_54376 hadm.2.2
  have hu : ∀ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := PolynomialRingsNs2058.matrix_linear_exists_lem_936 δ hl
    exact PolynomialRingsNs2058.matrix_linear_eq_lem_208 hs x hxp hfix abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
  have hy : PolynomialRingsNs2058.PolynomialRingsNs2228 D.L δ 𝔱 := ⟨hs, det_ne_zero_fld, hu⟩
  obtain ⟨r, hr0, h_card_le_hyp_374, h_step_hyp_2084⟩ := PolynomialRingsNs2058.tensor_liouville_le_lem_2 hA val_fld_4070 hsep hn hu
  have IsPolyCoeffNatDegLePred6 : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => PolynomialRingsNs2058.poly_coeff_prod_mem_lem_2 μ h
  have hst : ∀ i, (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map star =
      PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i)) := by
    intro i
    rw [show (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map star =
      (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, PolynomialRingsNs2058.matrix_linear_eq_lem_310 hs _ (PolynomialRingsNs2058.card_ne_lem i),
      PolynomialRingsNs2058.card_eq_lem_46 hy]
    rfl
  refine ⟨PolynomialRingsNs2058.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos val_fld_4070 hr0, PolynomialRingsNs2058.sum_iff_lem hy D.mem⟩, fun i => ?_, ?_⟩, IsPolyCoeffNatDegLePred6, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card * (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card) := by exact_mod_cast h_card_le_hyp_374
    have hd : (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card ≤ D.n := by rw [PolynomialRingsNs2058.separable_card_nat_deg_lt_lem δ hsep]; exact     IsPolyCoeffNatDegLePred6
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card * (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨PolynomialRingsNs2058.poly_mem_lem_8 _, fun p j => ?_, fun p j => PolynomialRingsNs2058.matrix_linear_mem_lem_2088 _ hK (PolynomialRingsNs2058.card_ne_lem i) p j, fun j => PolynomialRingsNs2058.matrix_linear_mem_of_card_lem_2 _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_step_hyp_28792 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_step_hyp_28792.mul (h_step_hyp_2084 _ (PolynomialRingsNs2058.card_ne_lem i) p j)
    · have hσ : σ (PolynomialRingsNs2058.lam δ i) ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ := by
        refine Finset.mem_erase.2 ⟨fun h => PolynomialRingsNs2058.inj_ne_of_card_lem i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact PolynomialRingsNs2058.artin_galois_mem_lem_1242 σ.toRingHom (PolynomialRingsNs2058.card_ne_lem i)
      obtain ⟨j, hj⟩ := PolynomialRingsNs2058.sum_exists_lem_246 hσ
      refine ⟨j, ?_⟩
      show (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map σ = PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ j)
      rw [PolynomialRingsNs2058.matrix_linear_eq_lem_310 hs σ (PolynomialRingsNs2058.card_ne_lem i), ← hj]
  · intro c a ha hz
    exact PolynomialRingsNs2058.matrixLinearDef_1292 (PolynomialRingsNs2058.R hy) D.mem (fun i => PolynomialRingsNs2058.card_eq_lem_408 hy i) hst _ (fun i p j => PolynomialRingsNs2058.matrix_linear_mem_lem_2088 _ hK (PolynomialRingsNs2058.card_ne_lem i) p j) c a ha hz
  · intro χ hχ
    rw [PolynomialRingsNs2058.card_lt_lem_46, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (PolynomialRingsNs2058.matrix_linear_prop_lem_1838 hA hχ)
end Main
end PureShimura.CoreArithmeticNs2568
