module
public import Proofs.Matrix.MatrixDetZmodEqZero2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : matrixZmodDef_42 p}

private theorem eq_of_zmod_lem_5 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t) (a : ℤ)
    (b : ZMod p) (d : ℤ) : auxDef_3239 c ψ.adjugate a b d = auxDef_3239 c ψ d (-b) a := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * d)) (zmodDef_243 d (-b) a)
  have hX : (zmodDef_243 d (-b) a : matrixZmodDef_42 p).adjugate = zmodDef_243 a b d := by
    simp [zmodDef_243, Matrix.adjugate_fin_two_of]
  rw [hX] at h
  simp only [auxDef_3239]
  rw [h, mul_comm a d]

private theorem eq_of_zmod_lem_159 (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F)
    (hψ : ψ.det = t) (a : ℤ) (b : ZMod p) (d : ℤ) :
    auxDef_3239 c ψ.adjugate a b (-d) = auxDef_3239 c ψ d b (-a) := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * -d)) (-zmodDef_243 d b (-a))
  have hX : (-zmodDef_243 d b (-a) : matrixZmodDef_42 p).adjugate = zmodDef_243 a b (-d) := by
    simp [zmodDef_243, Matrix.adjugate_fin_two_of]
  rw [hX, H.aux_lem_539 hF hψ] at h
  simp only [auxDef_3239]
  rw [h]
  congr 1
  ring

private theorem zmod_eq_of_complex_lem_2 {e : ℤ} (he : (2 * p : ℤ) ∣ e) (b : ZMod p) (u v : ℂ) :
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

private theorem aux_eq_lem_3509 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t) :
    zmodFinsetSumDef 0 c ψ.adjugate m₀ = zmodFinsetSumDef 1 c ψ m₀ := by
  simp only [zmodFinsetSumDef, eq_of_zmod_lem_5 H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem aux_eq_lem_2476 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t) :
    zmodFinsetSumDef 1 c ψ.adjugate m₀ = zmodFinsetSumDef 0 c ψ m₀ := by
  simp only [zmodFinsetSumDef, eq_of_zmod_lem_5 H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem aux_eq_lem_5264 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : zmodComplexFinsetDef_3 c ψ.adjugate m₀ τ₂ τ₁ = zmodComplexFinsetDef_3 c ψ m₀ τ₁ τ₂ := by
  simp only [zmodComplexFinsetDef_3, eq_of_zmod_lem_5 H hψ]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ fun b => ?_
  exact zmod_eq_of_complex_lem_2 ((H.2.2 ψ hψ).2.2.1 _ _) b _ _

private def zmodDef_210 (p : ℕ) : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem aux_eq_lem_14513 (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F)
    (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) : zmodComplexLogDef c ψ.adjugate τ₂ τ₁ = zmodComplexLogDef c ψ τ₁ τ₂ := by
  unfold zmodComplexLogDef
  conv_rhs => rw [← (zmodDef_210 p).tsum_eq]
  congr 1
  funext x
  rw [eq_of_zmod_lem_159 hF H hψ]
  simp only [zmodDef_210, Equiv.coe_fn_mk]
  rw [mul_right_comm (ZMod.stdAddChar x.2.1 : ℂ)]

private theorem aux_eq_lem_15782 (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F)
    (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) : complexExpDef_6 c ψ.adjugate m₀ τ₂ τ₁ = complexExpDef_6 c ψ m₀ τ₁ τ₂ := by
  simp only [complexExpDef_6]
  rw [aux_eq_lem_3509 H hψ, aux_eq_lem_2476 H hψ,
    aux_eq_lem_5264 H hψ, aux_eq_lem_14513 hF H hψ,
    mul_comm (qParam p τ₂ ^ (-zmodFinsetSumDef 1 c ψ m₀))]

private theorem matrix_eq_lem_180 (τ : ℍ) : complexDef_332 0 ψ.adjugate τ = complexDef_332 1 ψ τ := by
  simp [complexDef_332, Matrix.adjugate_fin_two, div_neg, neg_div]

private theorem matrix_eq_lem_48 (τ : ℍ) : complexDef_332 1 ψ.adjugate τ = complexDef_332 0 ψ τ := by
  simp [complexDef_332, Matrix.adjugate_fin_two, neg_div_neg_eq]

private theorem aux_eq_lem_13690 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t) :
    finsetSumDef_80 c ψ.adjugate m₀ = finsetSumDef_80 c ψ m₀ := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1
  simp only [finsetSumDef_80]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa using h (-((p * k : ℕ) : ℤ) ^ 2) 0

theorem AuxNs5506.aux_eq_lem_5548 (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : complexDef_141 c ψ m₀ N₀ τ₁ τ₂ = complexDef_141 c ψ.adjugate m₀ N₀ τ₂ τ₁ := by
  have h_step_42554 : ψ.adjugate 1 0 = -ψ 1 0 := by simp [Matrix.adjugate_fin_two]
  have he : Even (finsetSumDef_80 c ψ m₀) := ⟨12 * ∑ k ∈ Finset.Icc 1 m₀,
    c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0, by simp only [finsetSumDef_80]; ring⟩
  simp only [complexDef_141]
  rw [aux_eq_lem_15782 hF H hψ, matrix_eq_lem_180, matrix_eq_lem_48,
    aux_eq_lem_13690 H hψ, ← neg_sub (aux_sym_10519 τ₁) (aux_sym_10519 τ₂), he.neg_zpow]
  simp only [h_step_42554, neg_eq_zero]
  ring

end AuxNs3019
