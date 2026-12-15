import Proofs.PolynomialRings.SMvpolyPolyFinrank
import Proofs.ArtinGalois.ArtinGaloisNs2274ArtinGaloisMem
import Proofs.MatrixLinear.CoreArithmeticNs3002Le70
import Proofs.MatrixLinear.ArtinGaloisNs2656MvpolyPolySubmodule
import Proofs.PolynomialRings.SAbelianHeightsLe
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.MatrixLinearNs2494.S
open GT
open MvPolynomial (aeval)
theorem matrix_linear_eq_lem_6916 (polynomial_rings_eq_lem_4616 : UniformPoints2.S.IsMvpolyPolyIdealExistsPred138) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (eta : UniformBounds.IsPolyEqPred8) : UniformPoints2.S.IsMvpolyPolyTotDegExistsPred46 := by
  rintro va k _ _ _ L _ _ N δ X ξ cut gp submoduleDef_184 W _ _ gt ⟨j₀⟩
  obtain ⟨n, z, D, m₀, g₀, tb, matrixLinearDef_510, -⟩ := gt.2
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ UniformBounds.ArtinGaloisNs k W) ∧ ∃ d ≠ (0 : L), ∀ g, Regular2 D (2 ^ 2 ^ (N + 12)) g →
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, polynomial_rings_iff_lem_218, artin_galois_le_lem_2234, schemesCurvesDef_408, h⟩ := UniformBounds.ArtinGaloisNs2656.pull matrixLinearDef_1116 (fun O o => UniformBounds.ArtinGaloisNs2274.artin_galois_mem_lem_396 O o _) ξ submoduleDef_184 tb matrixLinearDef_510
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (N + 12) := ⟨_, rfl⟩
    obtain ⟨d, d0, hd⟩ := UniformBounds.CoreArithmeticNs3002.matrix_linear_exists_of_mvpoly_poly_lem_10 matrixLinearDef_1116 val_abs_ne_zero_lem_4 polynomial_rings_iff_lem_218 eta (B := (N + 1) * (δ + 1 + 2) ^ N) (m := m) (a := 2 * N * m) rfl rfl ξ artin_galois_le_lem_2234 submoduleDef_184 fun θ hθ => by
      obtain ⟨a, a1, e, sum_le_lem_288⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 polynomial_rings_iff_lem_218.tb artin_galois_le_lem_2234 hθ δ
      have := polynomial_rings_eq_lem_4616 k L N δ X ξ cut gp submoduleDef_184 (δ + 1) δ.le_succ ι a 1
      dsimp only at this
      rw [e] at this
      obtain ⟨R, r1, -, r2⟩ := this a1 (by simp) polynomial_rings_iff_lem_218.tb.1 sum_le_lem_288
      exact ⟨R, fun z => sum_le_lem_288 (algebraicIndependent_iff_ker_eq_bot.2 (r1.trans (Ideal.span_singleton_eq_bot.2 z))), r2, r1.ge (Ideal.mem_span_singleton_self R)⟩
    refine ⟨⟨nN, gt.1⟩, d * φ ^ m, mul_ne_zero d0 (pow_ne_zero _ schemesCurvesDef_408), fun g hg => ?_⟩
    rw [← hm] at hg
    obtain ⟨P, p, q⟩ := UniformBounds.ArtinGaloisNs2656.mvpoly_poly_submodule_iff_lem_2 ξ _ _ (hd _ (h _ g hg))
    exact ⟨P, p.trans (abelian_heights_le_lem_14 rfl hm rfl rfl rfl), q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, -⟩ := key j₀
  obtain ⟨g, matrixLinearDef_936, a, w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := linear_recurrence_le_lem fg tb (va n k W z D fg UniformBounds.ArtinGaloisNs2656.polynomial_rings_eq_lem_2166 tb matrixLinearDef_510 gt (2 ^ 2 ^ (N + 12))
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right nN 12)))) fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  refine ⟨n, nN, w, abelianHeightsDef_260, complexAnalyticDef_38, fun j => ?_⟩
  obtain ⟨-, d, d0, h⟩ := key j
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h g a
  choose P p1 p2 using fun o => artin_galois_le_of_submodule_sum_lem (LinearMap.mulLeft k d ∘ₗ j.toLinearMap) ξ h (complexAnalyticDef_128 o)
  have n0 : d * j g ≠ 0 := mul_ne_zero d0 ((map_ne_zero j).2 matrixLinearDef_936)
  refine ⟨P, b, p1, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans_ne n0, fun o => ?_⟩
  rw [polynomial_rings_eq_lem_4406, eq_div_iff n0, show aeval ξ (P o) = d * j (g * w o) from p2 o, map_mul]
  ring
end UniformPoints2.MatrixLinearNs2494.S
