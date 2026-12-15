module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurves

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField Module MvPolynomial

def schemesCurvesDef_662 {k F : Type} [Field k] [NumberField k] [Field F] [Algebra k F] (M : ℕ) (θ : 𝓞 k)
    (y : Fin (M + 1) → F) (j : Fin (2 * M + 1 + 1)) : F :=
  y ⟨j / 2, by have := j.isLt; omega⟩ * algebraMap k F (θ : k) ^ (j.val % 2)

def IsSchemesCurvesPropPred74 {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) (E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K) : Prop :=
  ∀ v : Fin n → K, E (exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (v i)) =
    (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (v i)).det

namespace SchemesCurvesNs610

variable {k : Type} [Field k] [NumberField k] (V : SchemesCurvesNs610 k)

instance witt_eq_lem_2 : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

noncomputable def schemesCurvesDef_318 (θ : 𝓞 k) : Fin (2 * V.M + 1 + 1) → V.K :=
  schemesCurvesDef_662 V.M θ fun i => V.coord i / V.coord 0

theorem schemes_curves_ne_zero_lem_100 (θ : 𝓞 k) : V.schemesCurvesDef_318 θ 0 = 1 := by
  simp [schemesCurvesDef_318, schemesCurvesDef_662, div_self (V.core_arithmetic_ne_zero_lem_780 0)]

theorem schemes_curves_ne_zero_lem_74 (θ : 𝓞 k) (hθ : θ ≠ 0) (j : Fin (2 * V.M + 1 + 1)) :
    V.schemesCurvesDef_318 θ j ≠ 0 := by
  have h : (θ : k) ≠ 0 := by exact_mod_cast hθ
  exact mul_ne_zero (div_ne_zero (V.core_arithmetic_ne_zero_lem_780 _) (V.core_arithmetic_ne_zero_lem_780 0))
    (pow_ne_zero _ ((map_ne_zero (algebraMap k V.K)).2 h))

def IsMvpolyPolyPropPred192 (θ : 𝓞 k) (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) : Prop :=
  ∀ x ∈ D.support, ∀ j : Fin (2 * V.M + 1 + 1),
    x ∈ (V.artin_galois_eq_lem_7100 ⟨j / 2, by have := j.isLt; omega⟩).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.schemesCurvesDef_318 θ i / V.schemesCurvesDef_318 θ j) g

def IsIdealSuppIdealExistsPred (D : V.X.IdealSheafData) (x : V.X) (u : V.K) : Prop :=
  u ≠ 0 ∧ PolynomialRingsNs314 x u ∧ ∀ f : V.K, PolynomialRingsNs314 x f →
    (∀ z : V.X, z ⤳ x → z ∈ D.support →
      ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z), algebraMap _ V.K c = f) →
    PolynomialRingsNs314 x (f * u⁻¹)

structure CoreArithmeticNs244 (D : V.X.IdealSheafData) where
  θ : 𝓞 k
  val_fld_4352 : θ ≠ 0
  prop_fld_1784 : IntermediateField.adjoin ℚ {(θ : k)} = ⊤
  prop_fld_510 : IntermediateField.adjoin ℚ (Set.range (V.schemesCurvesDef_318 θ)) = ⊤
  deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  val_iff_lem_182 : ∀ j, V.IsMvpolyPolyPropPred192 θ D (g j)
  span : ∀ G e, G.IsHomogeneous e → V.IsMvpolyPolyPropPred192 θ D G → G ∈ Ideal.span (Set.range g)
  proper : ∃ j, aeval (V.schemesCurvesDef_318 θ) (g j) ≠ 0

variable {V}

noncomputable def CoreArithmeticNs244.idealDef_2 {D : V.X.IdealSheafData} (d : V.CoreArithmeticNs244 D) : AbcStatement.Pair where
  K := V.K
  M := 2 * V.M + 1
  x := V.schemesCurvesDef_318 d.θ
  x_zero := V.schemes_curves_ne_zero_lem_100 d.θ
  x_ne := V.schemes_curves_ne_zero_lem_74 d.θ d.val_fld_4352
  adjoin_x := d.prop_fld_510
  n := V.dim
  deriv_sum_eq_of_coeff_lem := d.deriv_sum_eq_of_coeff_lem
  r := d.r
  g := d.g
  deg := d.deg
  homogeneous := d.homogeneous
  proper := d.proper

end SchemesCurvesNs610

end Arithmetic2.V.SchemeSetting
