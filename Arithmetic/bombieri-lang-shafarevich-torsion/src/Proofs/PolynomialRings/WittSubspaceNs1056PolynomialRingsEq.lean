import Proofs.MatrixLinear.WittSubspaceNs1056SubmodulePrime10
import Proofs.PolynomialRings.WittSubspaceNs1056TotDegLe

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open MvPolynomial Arithmetic2.AllDegreesForm.PolynomialRingsNs232

namespace PolynomialRingsNs470

theorem polynomial_rings_eq_of_mvpoly_poly_lem_192 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem polynomial_rings_eq_lem_6980 (r : ℕ) : mvpolyPolyAbsDef_48 r WittSubspaceNs82.CoreArithmeticNs2806.coreArithmeticDef_472 = CoreArithmeticNs2806.coreArithmeticDef_472 := rfl

theorem polynomial_rings_eq_lem_3040 (r : ℕ) : mvpolyPolyAbsDef_48 r WittSubspaceNs82.CoreArithmeticNs2806.mvpolyPolyDerivDef = CoreArithmeticNs2806.mvpolyPolyDerivDef := rfl

theorem polynomial_rings_eq_lem_6932 (r : ℕ) : mvpolyPolyAbsDef_48 r WittSubspaceNs82.CoreArithmeticNs2806.wittSubspaceDef_140 = CoreArithmeticNs2806.wittSubspaceDef_140 := rfl

theorem polynomial_rings_eq_lem_3138 (r : ℕ) : mvpolyPolyAbsDef_48 r WittSubspaceNs82.CoreArithmeticNs2806.wittSubspaceDef_288 = CoreArithmeticNs2806.wittSubspaceDef_288 := rfl

end PolynomialRingsNs470

open PolynomialRingsNs470 in
theorem polynomial_rings_eq_lem_4236 : PolynomialRingsNs470 := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.polynomial_rings_eq_lem_1534 K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => mvpolyPolyAbsDef_48 r y.1) Q₁, rename (fun y => mvpolyPolyAbsDef_48 r y.1) Q₂,
    rename (fun y => mvpolyPolyAbsDef_48 r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : WittSubspaceNs82.CoreArithmeticNs2806 r × Fin 1 => mvpolyPolyAbsDef_48 r y.1)) hQ
  simp only [Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.mvpolyPolyMvpolyDef_162, Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.mvpolyPolyDef_144, map_add, map_mul, map_sub, map_pow,
    rename_X, rename_C, polynomial_rings_eq_of_mvpoly_poly_lem_192, polynomial_rings_eq_lem_6980, polynomial_rings_eq_lem_3040, polynomial_rings_eq_lem_6932,
    polynomial_rings_eq_lem_3138] at hR
  have core_arithmetic_eq_lem_15176 : (fun i => rename (fun y : WittSubspaceNs82.CoreArithmeticNs2806 r × Fin 1 => mvpolyPolyAbsDef_48 r y.1)
      (![X (WittSubspaceNs82.CoreArithmeticNs2806.coreArithmeticDef_472, 0), X (WittSubspaceNs82.CoreArithmeticNs2806.mvpolyPolyDerivDef, 0)] i)) =
      ![(X CoreArithmeticNs2806.coreArithmeticDef_472 : MvPolynomial (CoreArithmeticNs2806 r) K), X CoreArithmeticNs2806.mvpolyPolyDerivDef] := by
    funext i
    fin_cases i <;> simp [polynomial_rings_eq_lem_6980, polynomial_rings_eq_lem_3040]
  rw [core_arithmetic_eq_lem_15176] at hR
  exact hR

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
