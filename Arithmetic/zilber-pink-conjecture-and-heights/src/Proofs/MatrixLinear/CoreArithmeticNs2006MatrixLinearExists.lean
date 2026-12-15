import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem
import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.CoreArithmeticNs2006
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimuraBounds PureShimuraBounds.K
open PureShimuraBounds.PolynomialRingsNs736 (matrix_linear_le_lem_2262 matrix_le_lem_198)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : PolynomialRingsNs280}
variable (g : PolynomialRingsNs712 F)
include g
theorem matrix_linear_exists_lem_1496 {c : ℕ} (c1 : c ≤ A 30 R) (h : ∀ U X, MatrixLinearNs1724 U X → ∀ y, D.ArtinGaloisNs1668 U y → ∃ N ≤ (X + 2) ^ c, D.SchemesCurvesNs30 U N) (red : PureShimuraBounds.IsArtinGaloisExistsPred504 F) (s : ArtinGaloisNs818 D R)
    {U V : MatrixLinearNs1520 D.n} {y m n} (u : D.ArtinGaloisNs1668 U y) (v : D.ArtinGaloisNs1668 V y) (w : D.ArtinGaloisNs1668 (U ⊔ V) y)
    (m1 : m ≤ R) (d : D.SchemesCurvesNs30 U m) (n1 : n ≤ R) (e : D.SchemesCurvesNs30 V n) : ∃ N ≤ IsCombinatoricsGraphLePred60 F R, D.SchemesCurvesNs30 (U ⊔ V) N := by
  obtain ⟨γ, hγ, r⟩ := (red D R s).1 y u.1
  have a := fun γ h => (((card_abs_eq_lem_4 D 3).1 γ).1 h).1
  have tr := fun U (o : D.ArtinGaloisNs1668 U y) => (WittSubspaceNs26.mvpoly_poly_eq_lem_4 card_abs_eq_lem_4 matrix_linear_eq_lem_10740 (a γ hγ) o).1
  have k : ∀ U N, D.ArtinGaloisNs1668 U y → N ≤ R → D.SchemesCurvesNs30 U N → MatrixLinearNs1724 (U.map (submoduleDef_162 γ).mulVecLin) ((coreArithmeticDef_1832 g s.1).convex_measure_le_lem_54 2 * R ^ 2) := fun U N o l d => by
    obtain ⟨p, q⟩ := PureShimura.MatrixLinearNs806.submodule_exists_lem_24 (WittSubspaceNs26.matrix_linear_eq_lem_7278 (a γ hγ) d)
    refine MatrixLinearNs160.computable_le_lem_16 q (tr U o) fun i => Submodule.subset_span ⟨(q.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (p *ᵥ Pi.single i 1) j = p j i by simp]
    exact ((red D _ (matrix_linear_le_lem_2262 s (J.core_arithmetic_le_lem_8 g R))).2.1 _ _ N p r (tr U o) q j i).trans
      (by exact_mod_cast Nat.mul_le_mul_left (F (F R)) (Nat.pow_le_pow_left l 2))
  obtain ⟨N, l, deriv_norm_integral_le_lem_2⟩ := h _ _ (MatrixLinearNs1450.abs_eq_lem_14 (k U m u m1 d) (k V n v n1 e)) _ (Submodule.map_sup U V (submoduleDef_162 γ).mulVecLin ▸ tr _ w)
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g s.1) c 4 := ⟨c1.trans (core_arithmetic_le_lem_2526 g (n := 4) (by omega) R)⟩
  refine ⟨N, l.trans (absDef (coreArithmeticDef_1832 g s.1) _ 99), ?_⟩
  have := WittSubspaceNs26.matrix_linear_eq_lem_7278 (a _ (inv_mem hγ)) deriv_norm_integral_le_lem_2
  rwa [← Submodule.map_sup, ← Submodule.map_comp, ← mulVecLin_mul, show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (matrix_linear_eq_lem_8980 γ).2, mulVecLin_one,
    Submodule.map_id] at this
end MixedShimuraBounds.CoreArithmeticNs2006
