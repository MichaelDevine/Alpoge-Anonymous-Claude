import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736
import Proofs.MatrixLinear.BMatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352
open Matrix PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1968
open PureShimura.PolynomialRingsNs1684 (ArtinGaloisNs2550)

def PolynomialRingsNs1066 (R : ℕ) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} (g : CoreArithmeticNs3436 D C) : Prop := ArtinGaloisNs818 D R ∧ C.r 3 ≤ R ∧ ConvexMeasurePermNs g.s.L R ∧ ConvexMeasurePermNs g.H₀.L R ∧
  (∀ i j, PolynomialRingsNs410 R (g.P₀ i j)) ∧ g.N₀ ≤ R ∧ ∀ a ∈ g.𝒢, PureShimuraBounds.C.CoreArithmeticNs1386 R a
variable (F : ℕ → ℕ)
def IsPrimeExistsPred6 (S : WittSubspaceNs1120) : Prop := ∀ D R, ArtinGaloisNs818 D R → Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ (g : CoreArithmeticNs3436 D (S.C D)) (ζ : ℂ), PolynomialRingsNs1066 (F R) g ∧ PolynomialRingsNs410 (F R) ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : ArtinGaloisNs2550 p), F R < p → ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → v.σ ζ = ζ → ∃ e : ConvexMeasureNs1330 D (S.C D) p, e.v = v ∧ e.toCoreArithmeticNs3436 = g
def SubmoduleMatrixStruct : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) (X : ℝ), ContainsSpecialLinear R → Fintype.card σ ≤ R → 2 ≤ X →
  (∀ i, ArtinGaloisNs2100 X (x i)) → ArtinGaloisNs2632 ℂ R x z → ∀ i, ArtinGaloisNs2100 (X ^ A 1 R) (z i)
def FinrankStruct40 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), ContainsSpecialLinear R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → (∀ f ∈ 𝓡, PolynomialRingsNs8 R f) → ∀ (x : κ → ℂ) (k : H.AlgClosureLoc10) (X : ℝ), FiniteDimensional ℚ k → 2 ≤ X →
  (∀ i, x i ∈ k ∧ ArtinGaloisNs2100 X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.AlgClosureLoc10), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 3 R * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ ArtinGaloisNs2100 (X ^ A 3 R) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def IsPolynomialRingsEqPred1216 (Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} (s : PolynomialRingsNs1658) {K N}, CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N → ℕ → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (s : PolynomialRingsNs1658) K N (g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N) R, FiniteDimensional ℚ K → ContainsSpecialLinear R → C.r 3 ≤ R → ConvexMeasurePermNs s.s.L R → Q s g R
def IsPolynomialRingsExistsPred100 : Prop := IsPolynomialRingsEqPred1216 fun _ _ _ g R => ∀ n (υ : Fin n → g.R), PureShimuraBounds.C.CoreArithmeticNs2170 R υ → (∀ l, PureShimuraBounds.C.MatrixLinearNs2678 R υ (g.f l)) →
  ∀ x : g.R →+* ℂ, ArtinGaloisNs2632 ℂ (A 4 R) (x ∘ g.f) (x ∘ υ)
def PolynomialRingsNs1888 : Prop := IsPolynomialRingsEqPred1216 fun {_ C} _ _ _ g R => ∀ ζ : ℂ, PureShimuraBounds.C.CoreArithmeticNs1386 R g → PolynomialRingsNs410 R ζ → ∃ n ≤ R, ∃ r : Fin n → g.R,
  (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.ArtinGaloisNs2186 x y E → C.ArtinGaloisNs846 k y → C.PolynomialRingsNs56 k y η →
    ∃ k' : H.AlgClosureLoc10, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 5 R * Module.finrank ℚ k ∧
      ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ ArtinGaloisNs2100 (A 5 R * (η + 1)) (i.elim ζ (x ∘ r))
def IsPolynomialRingsLePred8 : Prop := IsPolynomialRingsEqPred1216 fun s K _ g R => ∀ d J, PureShimuraBounds.C.CoreArithmeticNs1386 R g → d ≤ R → J ≤ R →
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → LinearRecurrenceNs106 (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → ArtinGaloisNs2100 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → ArtinGaloisNs2100 (X ^ A 7 R) ((W i).coeff ν)
def CoreArithmeticNs2106 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (g : CoreArithmeticNs3436 D C) R, PolynomialRingsNs1066 R g → ∀ (q : ℕ) [Fact q.Prime], F R < q → ∀ a b : (CoreArithmeticNs1920 D.n ℚ_[q])ˣ,
  (∀ x ∈ ({a, b} : Set _), x.1.map (algebraMap _ (PadicAlgCl q)) ∈ PureShimura.CoreArithmeticNs1734.B.U D.L (PadicAlgCl q)) → (a * b * a⁻¹ * b⁻¹).1 ∈ PureShimura.CoreArithmeticNs1734.B.U D.L ℚ_[q]

end PureShimuraBounds.CoreArithmeticNs3352
