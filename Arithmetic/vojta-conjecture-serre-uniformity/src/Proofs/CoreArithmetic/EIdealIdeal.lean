module

public import Proofs.CoreArithmetic.EZmodLtDet
public import Proofs.MatrixLinear.EDiscrLt
public import Proofs.MatrixLinear.CorollariesDiscrEq40
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart5

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}

theorem CoreArithmeticNs30.ArtinGaloisNs846.idealIdealDef (hψ : ψ.ArtinGaloisNs846 t) (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p) * ψ).ArtinGaloisNs846 t := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  exact hψ.left (h ▸ one_ne_zero)

private lemma CoreArithmeticNs3226.zmod_eq_of_det_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t)
    (g : SL(2, ℤ)) : sumDef_356 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = sumDef_356 c ψ m₀ := by
  unfold sumDef_356
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma matrix_linear_eq_lem_10016 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    combinatoricsGraphDef_172 c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-sumZmodDef 0 c ψ m₀) * combinatoricsGraphDef_58 c ψ m₀ τ₁ τ₂ *
      Complex.exp (-sumZmodDef_18 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (sumZmodDef_18 0 c ψ τ₁)
  rw [combinatoricsGraphDef_172, combinatoricsGraphDef_58, Complex.exp_add, Complex.exp_neg]
  field_simp

theorem CoreArithmeticNs3226.core_arithmetic_eq_lem_25356 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) (τ₁ τ₂ : ℍ) :
    discrDef_4 c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ combinatoricsGraphDef_222 c ψ m₀ N₀ *
      (combinatoricsGraphDef_58 c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (12 * IsAbelianHeightsLePred24 0 c ψ none) * matrixLinearDef_374 1 c ψ N₀ τ₂) *
        ((p : ℂ) ^ (12 * ext 0 ψ N₀ none) * prodZmodZmodDef (ext 0 ψ N₀) τ₁) / (discrMatrixDef τ₁ - discrMatrixDef τ₂) ^ sumDef_356 c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0) := by
  have hU := H.discr_eq_of_det_lem hψ τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hE := zpow_ne_zero (c ψ 0 0) (div_ne_zero (ModularForm.discriminant_ne_zero τ₁) (pow_ne_zero p hT))
  have he := Complex.exp_ne_zero (sumZmodDef_18 0 c ψ τ₁)
  have h_le_hyp_12202 : Complex.exp (24 * sumZmodDef_18 0 c ψ τ₁) = Complex.exp (sumZmodDef_18 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hA : qParam p τ₁ ^ sumZmodDef 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [discrDef_4, matrix_linear_eq_lem_10016, combinatoricsGraphDef_222, zpow_sub₀ hT, mul_comm (24 : ℤ), _root_.zpow_mul, zpow_ofNat,
    _root_.zpow_neg, Complex.exp_neg, matrixLinearDef_374, zmod_eq_lem_440, ← (div_eq_iff hE).2 hU, h_le_hyp_12202]
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0 = E at hE ⊢
  generalize (discrMatrixDef τ₁ - discrMatrixDef τ₂) ^ sumDef_356 c ψ m₀ = J
  generalize qParam p τ₁ ^ sumZmodDef 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  field_simp

theorem CoreArithmeticNs3226.zmod_lt_of_det_lem_4 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (_ht : t ≠ 0)
    (hψ : ψ.ArtinGaloisNs846 t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      discrDef_4 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (combinatoricsGraphDef_222 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          combinatoricsGraphDef_222 c ψ m₀ N₀) * discrDef_4 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.zmod_lt_of_det_lem hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).ArtinGaloisNs846 t := hψ.idealIdealDef g
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.core_arithmetic_eq_lem_25356 hψ', H.core_arithmetic_eq_lem_25356 hψ, h0, hY τ₁ hτ₁,
    H.zmod_eq_lem_818 hψ g τ₂, sum_mem_lem_186 (g := g.1.map ((↑) : ℤ → ZMod p)) (by simp [AbelianHeightsNs304.H.det_zmod_eq_lem]), core_arithmetic_mem_lem_484, H.zmod_eq_of_det_lem hψ g, ← mul_assoc (qParam p τ₁ ^ (_ : ℤ)),
    ← zpow_add₀ hT, sub_add_cancel]

end AbelianHeightsNs304.E
