module
public import Proofs.PolynomialRings.CoreArithmeticNs758ConvexMeasure208

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

def IsInjSumEqPred : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : SchemesCurvesNs168 B ν g y), Function.Injective (algebraMap B K) →
    (∀ E E' j f, algebraMap B K (P.minor E) * P.field E' j f =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) * P.field E i f) ∧
    (∀ E E' j e, P.minor E * P.minor (Function.update E' j e) =
      ∑ i, P.minor (Function.update E' j (E i)) * P.minor (Function.update E i e)) ∧
    (∀ E i j, P.minor (Function.update E j (E i)) = if i = j then P.minor E else 0) ∧
    ∀ E E', (Matrix.of fun b i => P.minor (Function.update E' b (E i))).det * P.minor E' =
      P.minor E' ^ g * P.minor E

def IsSchemesCurvesIffPred48 : Prop :=
  ∀ (B K ι : Type) [CommRing B] [Field K] [Algebra B K] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι),
    (∀ c (v : convexMeasureDef_208 B y), v ∈ mvpolyPolyIdealDef_158 B (polynomialRingsDef_612 B hy o) c ↔ (v : K) ∈ artin_galois_eq_lem_7100 B y c) ∧
    Algebra.adjoin B (Set.range (fun a => (polynomialRingsDef_612 B hy o a : convexMeasureDef_208 B y)) ∪
      Set.range fun a => (((polynomialRingsDef_612 B hy o a)⁻¹ : (convexMeasureDef_208 B y)ˣ) : convexMeasureDef_208 B y)) = ⊤ ∧
    ∀ c, Algebra.Smooth B (artin_galois_eq_lem_7100 B y c) →
      Algebra.FormallySmooth B (mvpolyPolyIdealDef_158 B (polynomialRingsDef_612 B hy o) c)

def IsSchemesCurvesPropPred18 {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}
    (P : SchemesCurvesNs168 B ν g y) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → convexMeasureDef_208 B y), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (convexMeasureDef_208 B y) (v i) = 0

def IsSchemesCurvesNeZeroPred8 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : SchemesCurvesNs168 B ν g y) (c : ι), (∀ a, y a ≠ 0) → P.IsDerivSumEqZeroPred c → IsSchemesCurvesPropPred18 P

def IsSchemesCurvesExistsPred162 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] [Nonempty ι] (g : ℕ) (y : ι → K)
    (P : SchemesCurvesNs168 B ν g y) (E : Fin g → ν), (∀ a, y a ≠ 0) → IsUnit (P.minor E) →
    IsSchemesCurvesPropPred18 P → ∃ e : Module.Basis (Fin g) (convexMeasureDef_208 B y) Ω[convexMeasureDef_208 B y⁄B],
      (∀ (v : convexMeasureDef_208 B y) i, algebraMap B K (polynomialRingsDef_886 (P.minor E) i) *
        (e.repr (KaehlerDifferential.D B (convexMeasureDef_208 B y) v) i : K) = P.field E i v) ∧
      ∀ c a, ∃ (m : ℕ) (u v : Fin m → convexMeasureDef_208 B y),
        (∀ i, (u i : K) ∈ artin_galois_eq_lem_7100 B y c ∧ (v i : K) ∈ artin_galois_eq_lem_7100 B y c) ∧
          e a = ∑ i, u i • KaehlerDifferential.D B (convexMeasureDef_208 B y) (v i)

def ConvexMeasureNs : Prop :=
  ∀ (A K : Type) [CommRing A] [Field K] [CharZero K] (i : A →+* K) (σ : K →+* K),
    Function.Injective i →
    AddSubgroup.closure (⋃ d : ℤ, {v : A | σ (i v) = 2 ^ d * i v}) = ⊤ →
    ∀ (V : Type) [CommRing V] (ξ : A →+* V) (τ : Vˣ), ∃ val_fld_48 : A →+* V,
      ∀ (d : ℤ) (v : A), σ (i v) = 2 ^ d * i v → val_fld_48 v = (τ ^ d : Vˣ) * ξ v

def IsSubmoduleExistsPred74 : Prop :=
  ∀ (k A L : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Field L] [Algebra A L]
    [IsFractionRing A L] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (t : kˣ),
    ∃ (s : A →ₐ[k] A) (σ : L →+* L), (∀ d, ∀ a ∈ 𝒜 d, s a = (t : k) ^ d • a) ∧
      ∀ a, σ (algebraMap A L a) = algebraMap A L (s a)

def IsSchemesCurvesExistsPred84 : Prop :=
  ∀ (B T S V : Type) [CommRing B] [CommRing T] [CommRing S] [CommRing V] [Algebra B T]
    [Algebra B S] (α : T →+* V) (γ : S →+* V),
    (∀ b, α (algebraMap B T b) = γ (algebraMap B S b)) →
      ∃ ψ : T ⊗[B] S →+* V, ∀ t s, ψ (t ⊗ₜ s) = α t * γ s

theorem schemes_curves_eq_lem_3832 : IsSchemesCurvesExistsPred84 := fun B T S V _ _ _ _ _ _ α γ h => by
  let := (α.comp (algebraMap B T)).toAlgebra
  exact ⟨(Algebra.TensorProduct.lift (R := B) (S := B) ⟨α, fun _ => rfl⟩ ⟨γ, fun b => (h b).symm⟩
    fun _ _ => .all _ _).toRingHom, fun _ _ => rfl⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
