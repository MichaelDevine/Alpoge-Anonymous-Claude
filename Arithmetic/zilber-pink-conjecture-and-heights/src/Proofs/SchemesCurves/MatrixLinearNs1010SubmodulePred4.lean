import Proofs.CoreArithmetic.PolynomialRingsNs1196PolynomialRingsChain
import Proofs.SchemesCurves.SchemesCurvesNs588PolynomialRingsNs1660
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1010
open Matrix PureShimura.CoreArithmeticNs3762

def IsSubmodulePropPred4 (Q : ∀ (_ : ℕ) {m : ℕ} {R : Type} [CommRing R], (Fin m → Derivation ℤ R R) → Prop) : Prop :=
  ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R) (d : Fin m → Derivation ℤ R R), p.Prime → SchemesCurvesNs588.PolynomialRingsNs1660 p t →
    (∀ i j, d i (t j) = if i = j then 1 else 0) → Q p d
def IsIdealDetEqPred : Prop := IsSubmodulePropPred4 fun p m R _ d => ∀ t : Fin m → R, IsUnit (of fun i j => d i (t j)).det → SchemesCurvesNs588.SchemesCurvesNs856 p t ∧
  ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : R →+* V), IsHausdorff (Ideal.span {(p : V)}) V →
    (∀ f, ¬ IsUnit (x' f - x f)) → (∀ j, x' (t j) = x (t j)) → x' = x
def IsIdealDetExistsPred : Prop := IsSubmodulePropPred4 fun p m R _ d => ∀ (r : ℕ) (f : Fin r → R) (h : (R ⧸ Ideal.span {(p : R)})ˣ),
  h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) →
  (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale →
    ∃ J : Fin m → Fin r, ¬ (p : R) ∣ (of fun i j => d i (f (J j))).det
def IsSchemesCurvesMemPred28 : Prop := MatrixLinearNs1452.CoreArithmeticNs186 fun H c _ => ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k')
  (g : CoreArithmeticNs1920 _ R), IsUnit (c.factorial : R) → Lie.MatrixLinearNs34 H.L g → g.map x ∈ MatrixLinearNs1452.G H ⊤ ⊤ → g.map x' ∈ MatrixLinearNs1452.G H ⊤ ⊤

def zmodDef_386 (D : PolynomialRingsNs280) (α : CoreArithmeticNs1920 D.n ℚ) : Prop := ∀ a, (∀ y ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D y a) → α *ᵥ a = a
def IsSchemesCurvesMemPred24 : Prop := ∀ (D : PolynomialRingsNs280) (_ : D.LinearRecurrenceNs6), (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, zmodDef_386 D (matrixMatrixDef_106 γ.1)) ∧ ∀ s y E d d' α β, Frame s y E → ArtinGaloisNs3002 D D d α → ArtinGaloisNs3002 D D d' β →
  zmodDef_386 D α → zmodDef_386 D β → E * coeff_deg_sum_mem_lem α = E * coeff_deg_sum_mem_lem β → α = β
def IsSchemesCurvesMemPred14 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) p (v : CoreArithmeticNs226 p) α, ∀ y ∈ D.X, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, CoreArithmeticNs3762.MatrixLinearNs718 v C α (arithmeticAction γ y) → CoreArithmeticNs3762.MatrixLinearNs718 v C (α * matrixMatrixDef_106 γ.1) y
def IsAbsExistsPred366 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) p (v : CoreArithmeticNs226 p) r m c 𝔱 δ σ u, p.Prime → 3 < p → MatrixLinearNs30 v C r m c 𝔱 δ → ArtinGaloisNs3002 D D p δ → v.IsValLtPred4 σ →
  mvpoly_poly_eq_lem_4 δ c = c → C.SchemesCurvesNs244 σ c c u → zmodDef_386 D δ ∧ ∀ d α, Nat.Coprime d p → ArtinGaloisNs3002 D D d α → ∃ α' β u', ArtinGaloisNs3002 D D d α' ∧ C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α c) (mvpoly_poly_eq_lem_4 α' c) u' ∧
    CoreArithmeticNs2200 u u' α α' ∧ β * α = α' * δ ∧ β ∈ PolynomialRingsNs1434.submoduleMatrixDef D p 3 δ ∧ zmodDef_386 D β
def IsArtinGaloisExistsPred476 : Prop := ∀ D c 𝔱, ContainsSpecialLinear D c 𝔱 → ∃ (d : ℕ) (δ₀ : CoreArithmeticNs1920 D.n ℚ), ArtinGaloisNs3002 D D d δ₀ ∧ mvpoly_poly_eq_lem_4 δ₀ c = c ∧ ∀ p (v : CoreArithmeticNs226 p) m δ, p.Prime → ¬ p ∣ d →
  WittSubspaceNs24 v 𝔱 m (Complex.I • mvpoly_poly_eq_lem_10 c) δ → mvpoly_poly_eq_lem_4 δ c = c ∧ ∀ (s : WittSubspaceNs8) E (k : CoreArithmeticNs1920 s.N v.V), Frame s c E → E * coeff_deg_sum_mem_lem δ₀ = k.map (↑) * E →
    ∃ g : CoreArithmeticNs1920 s.N v.V, (p : ℂ) • (E * coeff_deg_sum_mem_lem δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def IsMvpolyPolyExistsPred230 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) p (v : CoreArithmeticNs226 p) r m c σ, IsArtinGaloisIffPred56 v → v.IsValLtPred4 σ → σ (C.ζ 3) = C.ζ 3 → ConvexMeasureNs58 v C r m c ⊤ →
  ∀ k h, h.IsHomogeneous k → (∃ y, CoreArithmeticNs1252 v C h y) → ∃ (k' : ℕ) (h' : MvPolynomial _ ℤ), h'.IsHomogeneous k' ∧
    (∃ y, CoreArithmeticNs1252 v C (h'.map (Int.castRingHom _)) y) ∧ ∀ y, CoreArithmeticNs1252 v C (h'.map (Int.castRingHom _)) y → CoreArithmeticNs1252 v C h y
def ComplexAnalyticStruct : Prop := ∀ (D : PolynomialRingsNs280) (s : WittSubspaceNs8) l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (p j : ℕ) β y E, s.L = H.L → MatrixLinearNs1452.Std H → p.Prime → 3 < p →
  ArtinGaloisNs3002 D D (p ^ j) β → Eqv p 3 β 1 → Frame s y E → ∃ g ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), E * coeff_deg_sum_mem_lem β = g * E
def IsSchemesCurvesEqPred92 : Prop := SchemesCurvesNs588.IsIdealPrimeInjExistsPred2 → SchemesCurvesNs588.IsMatrixExistsPred210 → SchemesCurvesNs588.IsIdealDetExistsPred2 → SchemesCurvesNs588.IsAbelianHeightsEqPred958 → SchemesCurvesNs588.IsMatrixEventuallyPred2 → SchemesCurvesNs.AbsStruct34 → MatrixLinearNs832.IsMvpolyPolyValIffPred2 → IsIdealDetEqPred → IsIdealDetExistsPred → IsSchemesCurvesMemPred28 → IsSchemesCurvesMemPred24 → IsSchemesCurvesMemPred14 → IsAbsExistsPred366 →
  IsArtinGaloisExistsPred476 → IsMvpolyPolyExistsPred230 → ComplexAnalyticStruct → ∀ S, PolynomialRingsNs1196.IsMvpolyPolyIffPred12 S

end PureShimura.MatrixLinearNs1010
