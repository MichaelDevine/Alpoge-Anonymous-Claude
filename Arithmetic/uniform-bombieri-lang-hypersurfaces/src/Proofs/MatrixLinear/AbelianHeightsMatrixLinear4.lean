module
public import Proofs.MatrixLinear.MatrixLinearNs88MatrixLinearEq
public import Proofs.MatrixLinear.MatrixLinearNs24MatrixLinearNs708
public import Proofs.MatrixLinear.MatrixLinearNs8CardSumLt

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

variable (K) in
def matrixLinearDef_4 (h : R) : Subalgebra R K := Algebra.adjoin R {(algebraMap R K h)⁻¹}

def prodDef_62 {ι : Type} (y : ι → K) {m : ℕ} (β : Fin m → ι) : K := ∏ i, y (β i)

theorem matrix_linear_mem_lem_1108 (B : Type) [CommRing B] [Algebra B K] {ι : Type} (y : ι → K) {m : ℕ}
    (β : Fin m → ι) : prodDef_62 y β ∈ abs_exists_lem_108 B y m := by
  induction m with
  | zero => simp [prodDef_62, abs_exists_lem_108, Submodule.one_eq_span]
  | succ m ih =>
    rw [prodDef_62, Fin.prod_univ_castSucc, abs_exists_lem_108, pow_succ]
    exact Submodule.mul_mem_mul (ih _) (Submodule.subset_span ⟨_, rfl⟩)

variable (R K) in
structure MatrixLinearNs1642 (g : ℕ) where
  val_fld_466 : Type
  val_fld_2828 : Type
  Open : Type
  PolynomialRingsNs232 : Type
  Frame : Type
  Member : Type
  [val_fld_6278 : Fintype val_fld_466]
  [val_fld_358 : LinearOrder val_fld_466]
  [val_fld_3848 : Fintype val_fld_2828]
  [val_fld_1882 : Fintype Open]
  [val_fld_4620 : Fintype PolynomialRingsNs232]
  [val_fld_3020 : Fintype Frame]
  [val_fld_1958 : Fintype Member]
  [val_fld_3822 : DecidableEq Member]
  injective : Function.Injective (algebraMap R K)
  scale : K →+* K
  exists_sum : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
    (∀ d, scale (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d
  coord : val_fld_466 → K
  witt_subspace_ne_zero_lem_272 : ∀ a, coord a ≠ 0
  prop_fld_604 : ∀ a, scale (coord a) = coord a
  origin : val_fld_466
  den : Open → R
  den_ne_zero : ∀ k, den k ≠ 0
  prop_fld_80 : ∀ k, ∃ d : ℕ, scale (algebraMap R K (den k)) = 2 ^ d * algebraMap R K (den k)
  deriv : Fin g → Derivation R K K
  val_fld_3646 : val_fld_2828 → Fin g → K
  volume : K
  minor : (Fin g → val_fld_2828) → R
  val_fld_4926 : ℕ
  val_fld_3212 : ℕ
  deriv_eq_fld_2 : ∀ j f, scale (deriv j f) = deriv j (scale f)
  prop_fld_432 : ∀ e j, scale (val_fld_3646 e j) = 2 ^ val_fld_4926 * val_fld_3646 e j
  prop_fld_422 : scale volume = 2 ^ val_fld_3212 * volume
  prop_fld_930 : ∀ k, SchemesCurvesNs168 (matrixLinearDef_4 K (den k)) val_fld_2828 g coord
  deriv_eq_fld_4 : ∀ k j f, (prop_fld_930 k).deriv j f = deriv j f
  prop_fld_1650 : ∀ k, (prop_fld_930 k).val_fld_3646 = val_fld_3646
  prop_fld_1182 : ∀ k, (prop_fld_930 k).volume = volume
  prop_fld_1278 : ∀ k E, (prop_fld_930 k).minor E = algebraMap R _ (minor E)
  smooth : ∀ k c, Algebra.Smooth (matrixLinearDef_4 K (den k)) (artin_galois_eq_lem_7100 (matrixLinearDef_4 K (den k)) coord c)
  faithful : ∀ k c, (prop_fld_930 k).IsDerivSumEqZeroPred c
  IsMatrixLinearIffPred80 : ∀ k, IsMvpolyPolyIdealEqZeroPred10 (matrixLinearDef_4 K (den k)) coord
  order : ℕ
  polynomial_rings_le_lem_78 : ∀ k (B' : Type) [CommRing B'] [Algebra (matrixLinearDef_4 K (den k)) B'] (q m : ℕ), order ≤ m →
    MatrixLinearNs8.WittSubspaceVanishingNs2
      (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := matrixLinearDef_4 K (den k)) coord)) (Unit →₀ B'))
      (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := matrixLinearDef_4 K (den k)) coord)) (Unit →₀ B')) q m
  rank : ℕ
  projective : ∀ k, Module.Projective (matrixLinearDef_4 K (den k)) (abs_exists_lem_108 (matrixLinearDef_4 K (den k)) coord order)
  finrank_eq : ∀ k, Module.finrank (matrixLinearDef_4 K (den k)) (abs_exists_lem_108 (matrixLinearDef_4 K (den k)) coord order) = rank + 1
  mvpolyPolyDef_66 : PolynomialRingsNs232 → (Fin (order + 2) → val_fld_466) → R
  coreArithmeticDef_1082 : ℕ
  prop_fld_286 : ∀ l γ,
    scale (algebraMap R K (mvpolyPolyDef_66 l γ)) = 2 ^ coreArithmeticDef_1082 * algebraMap R K (mvpolyPolyDef_66 l γ)
  form : ∀ k, PolynomialRingsNs232 → abs_exists_lem_108 (matrixLinearDef_4 K (den k)) coord (order + 2) →ₗ[matrixLinearDef_4 K (den k)] matrixLinearDef_4 K (den k)
  prop_fld_1378 : ∀ k l γ, form k l ⟨prodDef_62 coord γ, matrix_linear_mem_lem_1108 _ _ _⟩ = algebraMap R _ (mvpolyPolyDef_66 l γ)
  sum_exists_fld : ∀ k, ∃ s : PolynomialRingsNs232 → abs_exists_lem_108 (matrixLinearDef_4 K (den k)) coord (order + 2), ∀ t, t = ∑ l, form k l t • s l
  schemes_curves_prop_lem_1272 : ℕ
  independent : ∀ k (A : Type) [Field A] (x : matrixLinearDef_4 K (den k) →+* A), (schemes_curves_prop_lem_1272 : A) ≠ 0 → ∃ β : Fin rank → Fin order → val_fld_466,
    LinearIndependent A fun b (l : (Fin g → val_fld_2828) × Fin g × PolynomialRingsNs232) => x (form k l.2.2
      ⟨_, (prop_fld_930 k).matrix_linear_mem_lem_2180 witt_subspace_ne_zero_lem_272 l.1 l.2.1 origin
        (matrix_linear_mem_lem_1108 _ coord (β b))⟩)
  exists_point : ∀ k (A : Type) [Field A] (x : matrixLinearDef_4 K (den k) →+* A),
    ∃ e : artin_galois_eq_lem_7100 (matrixLinearDef_4 K (den k)) coord origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  frame : Frame → Member → R
  jacobian : Frame → R
  val_fld_3806 : ℕ
  prop_fld_1590 : ∀ f i, scale (algebraMap R K (frame f i)) = 2 * algebraMap R K (frame f i)
  prop_fld_1430 : ∀ f, scale (algebraMap R K (jacobian f)) = 2 ^ val_fld_3806 * algebraMap R K (jacobian f)
  val_fld_5350 : ∀ k, Algebra.FormallySmooth ℤ (matrixLinearDef_4 K (den k))
  schemesCurvesDef_726 : ∀ k f, MatrixLinearNs24.SchemesCurvesNs160 ℤ (fun i => algebraMap R (matrixLinearDef_4 K (den k)) (frame f i))
    (algebraMap R (matrixLinearDef_4 K (den k)) (jacobian f))

attribute [instance] MatrixLinearNs1642.val_fld_6278 MatrixLinearNs1642.val_fld_358 MatrixLinearNs1642.val_fld_3848
  MatrixLinearNs1642.val_fld_1882 MatrixLinearNs1642.val_fld_4620 MatrixLinearNs1642.val_fld_3020 MatrixLinearNs1642.val_fld_1958
  MatrixLinearNs1642.val_fld_3822

namespace MatrixLinearNs1642

variable {g : ℕ} (F : MatrixLinearNs1642 R K g)

structure MatrixLinearNs112 (k : Type) [Field k] where
  Red : Type
  [val_fld_5016 : CommRing Red]
  [val_fld_306 : IsDomain Red]
  [val_fld_3254 : Algebra k Red]
  red : R →+* Red
  grade : ℕ → Submodule k Red
  [IsMatrixLinearIffPred80 : GradedAlgebra grade]
  prop_fld_456 : Algebra.adjoin k (Set.range red) = ⊤
  prop_fld_2044 : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r → red r ∈ grade d
  val_fld_2800 : (F.schemes_curves_prop_lem_1272 : k) ≠ 0
  prop_fld_1772 : ∀ i, red (F.den i) ≠ 0
  prop_fld_944 : ∀ f, red (F.jacobian f) ≠ 0
  matrix_linear_mem_of_val_lem : ∀ u v : Red, v ≠ 0 → (∀ i, ∃ n : ℕ, v ∣ red (F.den i) ^ n * u) → v ∣ u
  regular : ∀ (i : F.Open) (L : Type) [Field L] [Algebra Red L] [IsFractionRing Red L]
    [Algebra (matrixLinearDef_4 K (F.den i)) L],
    (∀ r, algebraMap (matrixLinearDef_4 K (F.den i)) L (algebraMap R _ r) = algebraMap Red L (red r)) → ∀ a c,
      (1 : L) ⊗ₜ[matrixLinearDef_4 K (F.den i)] (⟨_, submodule_abs_mem_lem_46 F.coord a c⟩ : artin_galois_eq_lem_7100 (matrixLinearDef_4 K (F.den i)) F.coord c) ∈
        nonZeroDivisors (L ⊗[matrixLinearDef_4 K (F.den i)] artin_galois_eq_lem_7100 (matrixLinearDef_4 K (F.den i)) F.coord c)

attribute [instance] MatrixLinearNs112.val_fld_5016 MatrixLinearNs112.val_fld_306 MatrixLinearNs112.val_fld_3254 MatrixLinearNs112.IsMatrixLinearIffPred80

def matrixLinearDef_604 {k : Type} [Field k] (ρ : F.MatrixLinearNs112 k) : MatrixLinearNs24.MatrixLinearNs708 k where
  Base := R
  Red := ρ.Red
  ComplexAnalyticNs64 := F.val_fld_466
  Func := Fin F.order → F.val_fld_466
  PolynomialRingsNs232 := (Fin g → F.val_fld_2828) × Fin g × F.PolynomialRingsNs232
  Frame := F.Frame
  Coord := F.Member
  dim := g
  order := F.order
  polynomialRingsDef_1236 := F.order + 2
  rank := F.rank
  red := ρ.red
  grade := ρ.grade
  frame := F.frame
  jacobian := F.jacobian
  val_fld_3806 := F.val_fld_3806
  prop_fld_932 f := ρ.prop_fld_2044 _ _ (F.prop_fld_1430 f)
  val_fld_294 := 0
  coreArithmeticDef_1082 := F.coreArithmeticDef_1082 + F.val_fld_3212 + (g - 1 : ℤ) * F.val_fld_4926
  val_fld_3212 := -F.val_fld_3212

end MatrixLinearNs1642

def MatrixLinearStruct20 : Prop :=
  ∀ (R K : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ), 0 < g →
    ∀ (F : MatrixLinearNs1642 R K g) (k : Type) [Field k] (ρ : F.MatrixLinearNs112 k), Nonempty F.Open →
      ∃ 𝒜 : MatrixLinearNs24.MatrixLinearNs52 (F.matrixLinearDef_604 ρ),
        (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i E,
          IsUnit (x (ρ.red (F.den i * F.minor E))) → ρ.red (F.minor E) ≠ 0 → 𝒜.CoreArithmeticNs150 x) ∧
        ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.Regular2 x

end Arithmetic2.AbelianHeights
