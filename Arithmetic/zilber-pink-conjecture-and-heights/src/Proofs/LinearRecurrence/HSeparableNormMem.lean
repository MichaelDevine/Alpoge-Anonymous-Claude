import Proofs.ArtinGalois.HAbsExists
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.H
open Polynomial Finset Matrix PolynomialRingsNs280 PureShimura.L
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {S : Finset ℂ} {P : ℚ[X]}
theorem separable_norm_mem_lem (sp : TensorLiouvilleNs180.IsPolyCoeffNatDegNeZeroPred8) (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : IsFinrankSeparableNatDegIffPred := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' IsMatrixLinearLePred76 h₀ h ⟨MatrixLinearNs996, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, LinearRecurrenceNs20 D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, ‖b‖ = 1 := fun δ h =>
    have := artinGaloisDef_260 D x IsMatrixLinearLePred76.1.1 δ h.1.1 h.2.1 ((submodule_iff_lem_198 (W := LinearMap.eqLocus (toLin' (submoduleMatrixMatrixDef_2 δ)) LinearMap.id)).2
      (fun a m => (matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (h.2.2 a m))) IsMatrixLinearLePred76.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨mvpoly_poly_nat_deg_iff_lem _, linear_recurrence_iff_lem_60.1 m⟩)⟩
  have matrix_linear_le_lem_2338 : ∀ {g : CoreArithmeticNs1920 D.n ℚ} {v : IsPolynomialRingsEqPred490 D.n ℂ} {b : ℂ} (N : ℕ), core_arithmetic_eq_lem_20068 ℂ g *ᵥ v = b • v → core_arithmetic_eq_lem_20068 ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, sqrtNormIntegralDef⟩ := polynomial_rings_exists_of_prime_lem s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun WittSubspaceWeightNs10 i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (linear_recurrence_eq_of_separable_lem_2 s).den abs_exists_lem linear_recurrence_exists_lem_54 (R := N) separable_card_nat_deg_le_lem MatrixLinearNs996 (fun i j => by
    have := congrArg (fun B : CoreArithmeticNs1920 D.n ℚ => (B i j : ℂ)) hA
    simp only [PolynomialRingsNs1684.matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ core_arithmetic_eq_lem_16238 _) fun b m => by
      obtain ⟨v, v0, e⟩ := linear_recurrence_exists_lem_80 m
      exact ⟨card_prop_lem_78 (hA ▸ matrix_mem_lem_126 A) (matrix_linear_le_lem_2338 N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x IsMatrixLinearLePred76
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ₀, ∃ a : ℂ, AbsVariant2 (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, core_arithmetic_eq_lem_20068 ℂ δ₀ *ᵥ v = b • v → core_arithmetic_eq_lem_20068 ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := sqrtNormIntegralDef δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := linear_recurrence_exists_lem_80 m
    exact ⟨r, card_prop_lem_78 i (matrix_linear_le_lem_2338 N' (hr v e)) v0, (a δ h).2 r ((linear_recurrence_eq_of_separable_lem_2 (a δ h).1).convex_measure_mem_lem_12 (hr v e) v0), hr⟩
  choose Z IsConvexMeasureExistsPred82 using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => matrix_linear_le_lem_2338 N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => matrix_linear_le_lem_2338 N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 WittSubspaceWeightNs10, h.2.1, of Z, of Z', Matrix.ext fun i j => (IsConvexMeasureExistsPred82 i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩
end PureShimura.CoreArithmeticNs1734.H
