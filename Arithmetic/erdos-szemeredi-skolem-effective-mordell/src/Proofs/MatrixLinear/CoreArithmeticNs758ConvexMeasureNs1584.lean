module
public import Proofs.PolynomialRings.CoreArithmeticNs758MvpolyPolyIdeal
public import Proofs.PolynomialRings.CoreArithmeticNs758InjStruct24
public import Proofs.SchemesCurves.CoreArithmeticNs758InjSumEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

structure ConvexMeasureNs1584 (F : MatrixLinearNs1642 R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K] where
  base : Fin g → F.val_fld_2828
  prop_fld_930 : SchemesCurvesNs168 B F.val_fld_2828 g F.coord
  deriv_eq : ∀ j f, prop_fld_930.deriv j f = F.deriv j f
  prop_fld_2108 : prop_fld_930.val_fld_3646 = F.val_fld_3646
  matrix_det_val_iff_lem_2 : prop_fld_930.volume = F.volume
  polynomial_rings_eq_lem_3164 : ∀ E, prop_fld_930.minor E = algebraMap R B (F.minor E)
  val_fld_2844 : IsUnit (prop_fld_930.minor base)
  injective : Function.Injective (algebraMap B K)
  smooth : ∀ c, Algebra.Smooth B (artin_galois_eq_lem_7100 B F.coord c)
  faithful : ∀ c, prop_fld_930.IsDerivSumEqZeroPred c
  IsMatrixLinearIffPred80 : IsMvpolyPolyIdealEqZeroPred10 B F.coord
  polynomial_rings_le_lem_78 : ∀ (T : Type) [CommRing T] [Algebra B T] (q m : ℕ), F.order ≤ m →
    IsMvpolyPolyPropPred98 (mvpolyPolyIdealDef_150 B T F.coord) q m
  rank_le : Module.rank B (abs_exists_lem_108 B F.coord F.order) ≤ (F.rank + 1 : ℕ)
  form : F.PolynomialRingsNs232 → abs_exists_lem_108 B F.coord (F.order + 2) →ₗ[B] B
  prop_fld_1378 : ∀ l γ, form l ⟨prodDef_62 F.coord γ, matrix_linear_mem_lem_1108 _ _ _⟩ =
    algebraMap R B (F.mvpolyPolyDef_66 l γ)
  sum_exists_fld : ∃ s : F.PolynomialRingsNs232 → abs_exists_lem_108 B F.coord (F.order + 2), ∀ t, t = ∑ l, form l t • s l
  independent : ∀ (A : Type) [Field A] (x : B →+* A), (F.schemes_curves_prop_lem_1272 : A) ≠ 0 →
    ∃ β : Fin F.rank → Fin F.order → F.val_fld_466,
      LinearIndependent A fun b (l : (Fin g → F.val_fld_2828) × Fin g × F.PolynomialRingsNs232) => x (form l.2.2
        ⟨_, prop_fld_930.matrix_linear_mem_lem_2180 F.witt_subspace_ne_zero_lem_272 l.1 l.2.1 F.origin
          (matrix_linear_mem_lem_1108 _ F.coord (β b))⟩)
  exists_point : ∀ (A : Type) [Field A] (x : B →+* A),
    ∃ e : artin_galois_eq_lem_7100 B F.coord F.origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  val_fld_2734 : Algebra.FormallySmooth ℤ B
  val_fld_5350 : Algebra.FormallySmooth R B
  schemesCurvesDef_726 : ∀ f, SchemesCurvesNs160 ℤ (fun i => algebraMap R B (F.frame f i))
    (algebraMap R B (F.jacobian f))

variable (F : MatrixLinearNs1642 R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
  [CommRing T] [Algebra B T]

abbrev MatrixLinearStruct340 : Type := SchemesCurvesNs262 g F.order (F.order + 2) F.val_fld_466 B (convexMeasureDef_208 B F.coord) T
  (T ⊗[B] convexMeasureDef_208 B F.coord)

abbrev IsMatrixLinearEqPred966 : Prop := ArtinGaloisNs20 B T F.witt_subspace_ne_zero_lem_272 F.origin F.order

abbrev matrixLinearDef_360 : F.val_fld_466 → (T ⊗[B] convexMeasureDef_208 B F.coord)ˣ :=
  polynomialRingsDef_374 B T F.witt_subspace_ne_zero_lem_272 F.origin

abbrev matrixLinearDef_1342 (m : ℕ) : T ⊗[B] abs_exists_lem_108 B F.coord m →ₗ[T] T ⊗[B] convexMeasureDef_208 B F.coord :=
  (polynomialRingsDef_474 B F.coord F.origin m).baseChange T

variable {F B T}

abbrev MatrixLinearStruct138 (𝒟 : MatrixLinearStruct340 F B T) : Type :=
  𝒟.MatrixLinearNs1306 (Fin F.order → F.val_fld_466) ((Fin g → F.val_fld_2828) × Fin g × F.PolynomialRingsNs232)

namespace ConvexMeasureNs1584

variable (π : ConvexMeasureNs1584 F B)

def mvpolyPolyIdealDef (i : Fin g) : B := polynomialRingsDef_886 (π.prop_fld_930.minor π.base) i

def mvpoly_poly_tot_deg_exists_lem (E : Fin g → F.val_fld_2828) (j i : Fin g) : B :=
  π.prop_fld_930.minor (Function.update E j (π.base i)) * π.mvpolyPolyIdealDef i

def CombinatoricsGraphNs192 (𝒟 : MatrixLinearStruct340 F B T) : Prop :=
  𝒟.base = algebraMap B T ∧ (∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v) ∧
    𝒟.matrixLinearDef_612 = mvpolyPolyIdealDef_158 B (polynomialRingsDef_612 B F.witt_subspace_ne_zero_lem_272 F.origin) ∧
    𝒟.artin_galois_eq_lem_7100 = mvpolyPolyIdealDef_158 T (matrixLinearDef_360 F B T) ∧
    (∀ c, 𝒟.pole c = ((matrixLinearDef_360 F B T c)⁻¹ : (T ⊗[B] convexMeasureDef_208 B F.coord)ˣ)) ∧
    𝒟.origin = F.origin ∧ ∀ i (v : convexMeasureDef_208 B F.coord),
      algebraMap B K (π.mvpolyPolyIdealDef i) * (𝒟.val_fld_3152 i v : K) = π.prop_fld_930.field π.base i v

def IsSumProdEqPred {𝒟 : MatrixLinearStruct340 F B T} (μ : MatrixLinearStruct138 𝒟) : Prop :=
  (∀ β, (μ.func β : T ⊗[B] convexMeasureDef_208 B F.coord) = ∏ i, (matrixLinearDef_360 F B T (β i) : T ⊗[B] _)) ∧
    ∀ E j l (ω : 𝒟.forms) (t : T ⊗[B] abs_exists_lem_108 B F.coord (F.order + 2)),
      algebraMap B T (π.prop_fld_930.minor π.base) • matrixLinearDef_1342 F B T _ t =
        ∑ i, algebraMap B T (π.mvpoly_poly_tot_deg_exists_lem E j i) • (ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) i →
      μ.form (E, j, l) ω = polynomialRingsDef_1042 B T (π.form l) t

end ConvexMeasureNs1584

def IsDegIffPred4 {𝒟 : MatrixLinearStruct340 F B T} (Γ : 𝒟.DegDegStruct) : Prop :=
  (∀ (d : ℤ) b, b ∈ Γ.val_fld_1308 d ↔ F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b) ∧
    ∀ (d : ℤ) (v : convexMeasureDef_208 B F.coord), v ∈ Γ.degree d ↔ F.scale v = 2 ^ d * (v : K)

variable (F) in
def matrixLinearDef_1494 (i : Fin g) : ℤ :=
  if (i : ℕ) = 0 then F.val_fld_3212 + (g - 1 : ℤ) * F.val_fld_4926 else -F.val_fld_4926

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
