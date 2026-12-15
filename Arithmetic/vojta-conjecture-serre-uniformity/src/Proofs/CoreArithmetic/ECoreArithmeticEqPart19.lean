module

public import Proofs.CoreArithmetic.EConvexMeasureEq
public import Proofs.MatrixLinear.EDiscrLt

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}

private theorem core_arithmetic_eq_of_det_zmod_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) (a : ℤ)
    (b : ZMod p) (d : ℤ) : injDegDef c ψ.matrix_linear_eq_of_matrix_lem_2 a b d = injDegDef c ψ d (-b) a := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * d)) (zmodZmodDef_224 d (-b) a)
  have hX : (zmodZmodDef_224 d (-b) a : matrixZmodDef_32 p).adjugate = zmodZmodDef_224 a b d := by
    simp [zmodZmodDef_224, Matrix.adjugate_fin_two_of]
  rw [hX] at h
  simp only [injDegDef]
  rw [h, mul_comm a d]

private theorem core_arithmetic_eq_of_det_zmod_lem_2 (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hψ : ψ.ArtinGaloisNs846 t) (a : ℤ) (b : ZMod p) (d : ℤ) :
    injDegDef c ψ.matrix_linear_eq_of_matrix_lem_2 a b (-d) = injDegDef c ψ d b (-a) := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * -d)) (-zmodZmodDef_224 d b (-a))
  have hX : (-zmodZmodDef_224 d b (-a) : matrixZmodDef_32 p).adjugate = zmodZmodDef_224 a b (-d) := by
    simp [zmodZmodDef_224, Matrix.adjugate_fin_two_of]
  rw [hX, H.coeff_eq_zero_lem_4 hF hψ] at h
  simp only [injDegDef]
  rw [h]
  congr 1
  ring

private theorem zmod_eq_lem_294 {e : ℤ} (he : (2 * p : ℤ) ∣ e) (b : ZMod p) (u v : ℂ) :
    (u - ZMod.stdAddChar b * v) ^ e = (v - ZMod.stdAddChar (-b) * u) ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h1 : (ZMod.stdAddChar b : ℂ) * ZMod.stdAddChar (-b) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hp : (ZMod.stdAddChar b : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hfac : u - ZMod.stdAddChar b * v =
      -(ZMod.stdAddChar b : ℂ) * (v - ZMod.stdAddChar (-b) * u) := by
    linear_combination (-u) * h1
  have h2 : (-(ZMod.stdAddChar b : ℂ)) ^ (2 * (p : ℤ)) = 1 := by
    rw [show (2 * (p : ℤ)) = ((2 * p : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul, neg_sq,
      ← pow_mul, mul_comm, pow_mul, hp, one_pow]
  rw [hfac, mul_zpow, _root_.zpow_mul, h2, _root_.one_zpow, one_mul]

private theorem core_arithmetic_eq_of_det_lem_8 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) :
    sumZmodDef 0 c ψ.matrix_linear_eq_of_matrix_lem_2 m₀ = sumZmodDef 1 c ψ m₀ := by
  simp only [sumZmodDef, core_arithmetic_eq_of_det_zmod_lem H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem core_arithmetic_eq_of_det_lem_4 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) :
    sumZmodDef 1 c ψ.matrix_linear_eq_of_matrix_lem_2 m₀ = sumZmodDef 0 c ψ m₀ := by
  simp only [sumZmodDef, core_arithmetic_eq_of_det_zmod_lem H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem core_arithmetic_eq_of_det_lem_10 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t)
    (τ₁ τ₂ : ℍ) : prodZmodDef c ψ.matrix_linear_eq_of_matrix_lem_2 m₀ τ₂ τ₁ = prodZmodDef c ψ m₀ τ₁ τ₂ := by
  simp only [prodZmodDef, core_arithmetic_eq_of_det_zmod_lem H hψ]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ fun b => ?_
  exact zmod_eq_lem_294 ((H.2.2 ψ hψ).2.2.1 _ _) b _ _

private def zmodDef_258 (p : ℕ) : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem core_arithmetic_eq_of_det_lem_40 (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hψ : ψ.ArtinGaloisNs846 t) (τ₁ τ₂ : ℍ) : sumZmodDef_16 c ψ.matrix_linear_eq_of_matrix_lem_2 τ₂ τ₁ = sumZmodDef_16 c ψ τ₁ τ₂ := by
  unfold sumZmodDef_16
  conv_rhs => rw [← (zmodDef_258 p).tsum_eq]
  congr 1
  funext x
  rw [core_arithmetic_eq_of_det_zmod_lem_2 hF H hψ]
  simp only [zmodDef_258, Equiv.coe_fn_mk]
  rw [mul_right_comm (ZMod.stdAddChar x.2.1 : ℂ)]

private theorem core_arithmetic_eq_of_det_lem_44 (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hψ : ψ.ArtinGaloisNs846 t) (τ₁ τ₂ : ℍ) : combinatoricsGraphDef_172 c ψ.matrix_linear_eq_of_matrix_lem_2 m₀ τ₂ τ₁ = combinatoricsGraphDef_172 c ψ m₀ τ₁ τ₂ := by
  simp only [combinatoricsGraphDef_172]
  rw [core_arithmetic_eq_of_det_lem_8 H hψ, core_arithmetic_eq_of_det_lem_4 H hψ,
    core_arithmetic_eq_of_det_lem_10 H hψ, core_arithmetic_eq_of_det_lem_40 hF H hψ,
    mul_comm (qParam p τ₂ ^ (-sumZmodDef 1 c ψ m₀))]

private theorem core_arithmetic_eq_of_det_lem_38 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) :
    sumDef_356 c ψ.matrix_linear_eq_of_matrix_lem_2 m₀ = sumDef_356 c ψ m₀ := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1
  simp only [sumDef_356]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa using h (-((p * k : ℕ) : ℤ) ^ 2) 0

theorem CoreArithmeticNs3226.core_arithmetic_eq_of_det_lem_12 (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t)
    (τ₁ τ₂ : ℍ) : discrDef_4 c ψ m₀ N₀ τ₁ τ₂ = discrDef_4 c ψ.matrix_linear_eq_of_matrix_lem_2 m₀ N₀ τ₂ τ₁ := by
  have he : Even (sumDef_356 c ψ m₀) := ⟨12 * ∑ k ∈ Finset.Icc 1 m₀,
    c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0, by simp only [sumDef_356]; ring⟩
  simp only [discrDef_4, matrixLinearDef_374, H.matrix_linear_eq_lem_12130 hψ, matrix_linear_eq_lem_3328]
  rw [core_arithmetic_eq_of_det_lem_44 hF H hψ,
    core_arithmetic_eq_of_det_lem_38 H hψ, ← neg_sub (discrMatrixDef τ₁) (discrMatrixDef τ₂), he.neg_zpow]
  ring

end AbelianHeightsNs304.E
