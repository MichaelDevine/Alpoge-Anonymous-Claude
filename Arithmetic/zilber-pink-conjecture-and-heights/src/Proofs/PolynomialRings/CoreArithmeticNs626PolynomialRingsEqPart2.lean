import Proofs.PolynomialRings.CoreArithmeticNs626TensorLiouville20
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs626
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A PolynomialRingsNs280 MvPolynomial
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsDisjointExistsPred12 coreArithmeticDef_830 ArtinGaloisNs950)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L M N d k : ℕ} {a a' : CoreArithmeticNs3552 e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (CoreArithmeticNs1920 D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : CoreArithmeticNs1920 e.s.N B}
  {α : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {E E' : ArtinGaloisNs1316 e} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : CoreArithmeticNs1920 e.s.N P} (T : coreArithmeticDef_830 a a' 𝓗 B ι ι' ω ζ k c)
include T
end
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : CoreArithmeticNs1920 e.s.N P)
end
variable {a a' : CoreArithmeticNs3552 e (3 * M)} (matrixDef_390 : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include matrixDef_390 m m'
omit matrixDef_390 m m' in
theorem polynomial_rings_eq_lem_4342 : IsPolynomialRingsExistsPred430 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ matrixDef_390 _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := tac_step_34 matrixDef_390 m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := tac_step_34 matrixDef_390 m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    mvpoly_poly_exists_of_ideal_prime_lem matrixDef_390 m m'⟩⟩
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs626
