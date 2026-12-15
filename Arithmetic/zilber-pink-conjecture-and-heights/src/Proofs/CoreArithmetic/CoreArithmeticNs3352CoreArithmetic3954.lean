import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmetic186
import Proofs.ArtinGalois.CoreArithmeticNs3352SubmoduleExistsPred66
import Proofs.CoreArithmetic.XCoreArithmeticNs1856
import Proofs.CoreArithmetic.JArtinGaloisNs934

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs3352
open PureShimura
theorem core_arithmetic_prop_lem_3954 (x : AbsStruct26) (w : ZetaLSeriesNs26.CoreArithmeticNs2660) (a : X.IsPolynomialRingsEqPred76) {F : ℕ → ℕ} {S : WittSubspaceNs1120} (g : PolynomialRingsNs712 F) (k : J.MonoAbsStruct F) (n : ExplicitInequalities F S) (e : IsPrimeExistsPred6 F S)
    (c : X.IsCoreArithmeticEqPred1204 F) (s : X.IsCardExistsPred134 F S) (d : X.artinGaloisDef_446 F) (h : X.coreArithmeticDef_360 F S) (m : X.MatrixLinearNs2598 F S) : X.IsConvexMeasureEqPred224 (IsCombinatoricsGraphLePred60 F) S := fun D R r₀ _ u v r2 l => by
  have l1 := J.core_arithmetic_le_lem_8 g R
  have u1 := MatrixLinearNs2610.artin_galois_eq_lem_10188 u l1
  have sqrtNormIntegralDef : ack 8 (F (F R)) ≤ IsCombinatoricsGraphLePred60 F R := (k _).trans (MatrixLinearNs2610.artin_galois_le_lem_1132 g (k := 3) (by decide))
  obtain ⟨⟨c₁, c₂, a1, ζ, a2, a3⟩, b⟩ := x w S D (F (F R)) r₀ v ⟨a _ (u1.1.trans (J.core_arithmetic_le_lem_8 g _)), e D _ u1 v,
    (n.nm D 3 _ u1 ⟨by decide, dvd_rfl, le_trans (by decide) u1.1⟩).ζ, fun t => ⟨s D _ (c D R u v t), d D _ (c D R u v t), h D _ (c D R u v t),
      fun j => m D _ j u1⟩⟩ r2 (l.trans (l1.trans (J.core_arithmetic_le_lem_8 g _)))
  exact ⟨⟨c₁, c₂, a1.trans sqrtNormIntegralDef, ζ, ArtinGaloisNs2270.core_arithmetic_eq_lem_17296 a2 sqrtNormIntegralDef, a3⟩, fun t => (b t).imp fun _ y => y.imp fun _ y => ⟨y.1.trans sqrtNormIntegralDef, y.2⟩⟩
end PureShimuraBounds.CoreArithmeticNs3352
