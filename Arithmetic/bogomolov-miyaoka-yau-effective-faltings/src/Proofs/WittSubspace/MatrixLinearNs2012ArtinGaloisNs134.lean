import Proofs.CoreArithmetic.SmoothCurvePolyFinrankProd
import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V IsLocalRing Module IntermediateField Filter Height NumberField Polynomial WithZero
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 SchemesCurvesNs522 MilnorWood
open scoped Classical LaurentSeries

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

def ArtinGaloisNs134 (x : CoreArithmeticNs226 K L) (u : L) (J : L →ₐ[K] K⸨X⸩) : Prop := J u = HahnSeries.single 1 1 ∧ ∀ z, (J z).order = x.nat_deg_exists_lem z

def SchemesCurvesNs554 {A : Type} [CommRing A] [Algebra K A] {n : ℕ} (u : A) (c : Fin n → K) (q : Fin n → Fin n → Fin n → K)
    (w : Fin n → A) : Prop := ∀ i, w i = algebraMap K A (c i) + u * ∑ a, ∑ a', q i a a' • (w a * w a')

variable (K L) in
structure ArtinGaloisNs88 : Type where
  n : ℕ
  u : L
  w : Fin n → L
  q : Fin n → Fin n → Fin n → K
  z : ℕ → L

structure ArtinGaloisNs88.CoreArithmeticNs3170 (Δ : ArtinGaloisNs88 K L) (g : ℕ) (x : CoreArithmeticNs226 K L) : Prop where
  ord : x.nat_deg_exists_lem Δ.u = 1
  reg : ∀ i, x.1 (Δ.w i) ≤ 1
  sys : SchemesCurvesNs554 Δ.u (fun i => x.ev (Δ.w i)) Δ.q Δ.w
  pole : ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), Δ.z k ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 x) ∧ Δ.z k * Δ.u ^ k ∈ Set.range Δ.w ∧
    x.ev (Δ.z k * Δ.u ^ k) = 1

def ArtinGaloisNs88.ConvexMeasureNs78 (Δ : ArtinGaloisNs88 K L) (g : ℕ) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L) (b : Set K) : Prop :=
  (∀ i, x.ev (Δ.w i) ∈ b) ∧ (∀ i a a', Δ.q i a a' ∈ b) ∧ ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), ∀ j, (y j).ev (Δ.z k) ∈ b

def CoreArithmeticNs1634 (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L) : Prop := x ∉ Set.range y ∧ Function.Injective y

def IsCoeffMemPred (g : ℕ) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L) (t : L) (z : ℕ → L) (b : Set K) : Prop := ∀ J, ArtinGaloisNs134 x t J →
  ∀ k ∈ Set.Icc (2 * g) (4 * g), z k ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 x) ∧ (J (z k)).coeff (-k) = 1 ∧ (∀ n, (J (z k)).coeff n ∈ b) ∧
    ∀ j, (y j).ev (z k) ∈ b

section
variable {Φ : CoreArithmeticStruct470} {d : Derivation K L L} (S : SchemesCurvesNs40 Φ d)

def CoreArithmeticModelNs2 (U : Set L) (κ : L) : Prop := ∃ i, S.A i ≠ 0 ∧ ∀ j, κ ^ Φ.k * S.B j / S.A i ∈ U

def AbelianHeightsNs112 (y : Fin m → CoreArithmeticNs226 K L) : Prop := (∀ (P : CoreArithmeticNs226 K L) v, P.1 v ≤ 1 → CoreArithmeticModelNs2 S {z | P.1 z ≤ 1} (d v)) ∧
  ∀ j v, CoreArithmeticModelNs2 S {z | (y j).1 z ≤ 1} (d v / v)

def MatrixLinearNs364 (x : CoreArithmeticNs226 K L) (u : L) (b : Set K) : Prop := CoreArithmeticModelNs2 S {z | x.1 z ≤ 1 ∧ x.ev z ∈ b} (d u)

end

section
variable {W : ValuationSubring K} {f : L} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q) (i : Fin m)

abbrev wittSubspaceDef_1042 : Subring L := (ν.core_arithmetic_eq_lem_14220 i).core_arithmetic_eq_lem_236 f

abbrev IsConvexMeasureEventuallyPred28 (P : CoreArithmeticNs226 K L) : Prop := core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = wittSubspaceDef_1042 ν i

end

abbrev convexMeasureDef_242 (P : CoreArithmeticNs226 K L) (f : L) : L := f - algebraMap K L (P.ev f)

def IsInfPlaceFinPlaceNormIffPred (g : ℕ) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L) (τ : L) (T : Finset (ArtinGaloisNs88 K L)) (N : ℕ) (h : ℝ) : Prop :=
  ∃ s : Finset K, ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* K), ↑s ⊆ Set.range σ →
    ∃ (μ : InfinitePlace E → E) (μ' : FinitePlace E → E), (∀ v, ∃ Δ ∈ T, σ (μ v) = x.ev (τ / Δ.u) ∧ ∃ χ : K →+* ℂ,
      (∀ a, ‖χ (σ a)‖ = v a) ∧ Δ.ConvexMeasureNs78 g x y {a | ‖χ a‖ ≤ N}) ∧ (∀ v, ∃ Δ ∈ T, σ (μ' v) = x.ev (τ / Δ.u) ∧
        ∃ W : ValuationSubring K, (∀ a, σ a ∈ W ↔ v a ≤ 1) ∧ Δ.ConvexMeasureNs78 g x y {a | (N : K) * a ∈ W}) ∧
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v))) ≤
        finrank ℚ E * h

variable {F : Type} [Field F] [Algebra F K]

structure TensorLiouvilleNs170 (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (x : CoreArithmeticNs226 K L) (τ : L) : Prop where
  const : ∀ c, ψ (algebraMap F A c) = algebraMap K L (algebraMap F K c)
  finite : Algebra.FiniteType F A
  param : x.nat_deg_exists_lem τ = 1
  lead : ∀ a, x.nat_deg_exists_lem (ψ a) = a.1.order ∧ x.ev (ψ a / τ ^ a.1.order) = algebraMap F K a.1.leadingCoeff
  reg : ∀ a, ∀ P ≠ x, P.1 (ψ a) ≤ 1
  span : ∀ k : ℕ, matrixDef_200 (k • IsConvexMeasureExistsPred2 x) ≤ Submodule.span K (Set.range ψ)

structure DegStruct2 (P : Pair F) (ι : P.C.field →+* L) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L) : Prop where
  const : ∀ c, ι (algebraMap F _ c) = algebraMap K L (algebraMap F K c)
  top : adjoin K (Set.range ι) = ⊤
  genus : ArtinGaloisNs1868.V.genus K L = P.C.genus
  degree : m = P.degree_2
  IsMatrixLePred24 : CoreArithmeticNs1634 x y
  point : ∀ f, x.1 (ι f) ≤ 1 ↔ f ∈ localRing P.x.polynomial_rings_prop_lem_22
  divisor : ∀ f, (∀ z ∈ P.Δ, VanishesAt z f) → ∀ j, (y j).1 (ι f) < 1

end

section
variable (𝒰 : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω)
  (M : IntermediateField K Ω)

variable (E) in
structure IsMvpolyPolyCompactNeZeroPred : Prop where
  fn : CoreArithmeticNs2252 K M
  closed : ∀ z, IsAlgebraic M z → z ∈ M
  bounded : ∀ (n : ℕ) (w : ∀ k, L k), (∀ᶠ k in 𝒰, (val_iff_lem_160 (E k) (w k))⁻.degree ≤ n) → ℓ w ∈ M

structure SurjStruct6 (π : (∀ k, CoreArithmeticNs226 (E k) (L k)) → CoreArithmeticNs226 K M) : Prop where
  surj : Function.Surjective π
  inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k
  val : ∀ P (z : M) w (n : ℤ), z = ℓ w → ((π P).1 z ≤ exp n ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ exp n)
  ev : ∀ P (z : M) w, z = ℓ w → (π P).ev z = e fun k => (P k).ev (w k)
  pole : ∀ P (z : M) w (n : ℕ), z = ℓ w → (z ∈ matrixDef_200 (n • IsConvexMeasureExistsPred2 (π P)) ↔ ∀ᶠ k in 𝒰, w k ∈ matrixDef_200 (n • IsConvexMeasureExistsPred2 (P k)))

end

def IsConvexMeasureEqPred20 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], CoreArithmeticNs226 K L → L → (L →ₐ[K] K⸨X⸩) → Prop) : Prop :=
  MatrixLinearStruct152 fun K L _ _ _ => ∀ (x : CoreArithmeticNs226 K L) u J, ArtinGaloisNs134 x u J → P x u J

def IsWittSubspacePropPred24 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → CoreArithmeticNs226 K L}, ArtinGaloisNs3152 W f Q → Fin m → Prop) : Prop := IsMatrixLinearPropPred114 fun ν => ν.ConvexMeasureAlgebraNs → ∀ i, P ν i

def IsSchemePropPred24 (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → ℕ → Prop) : Prop := IsWittSubspacePropPred6 fun 𝒰 {E L} _ _ _ {K _} _ _ _ e ℓ =>
  ∀ [∀ k, IsAlgClosed (E k)] [∀ k, CharZero (E k)] [∀ k, CoreArithmeticNs2252 (E k) (L k)] [IsAlgClosed K] (g : ℕ),
    (∀ k, genus (E k) (L k) = g) → P 𝒰 e ℓ g

def IsSchemesCurvesPropPred114 (P : ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [Field L] [Algebra F K] [Algebra K L], Prop) :
    Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra.IsAlgebraic F K], P F K L

def IsCoeffIffPred : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (x : CoreArithmeticNs226 K L) (u : L), (x.nat_deg_exists_lem u = 1 ↔ ∃ J, ArtinGaloisNs134 x u J) ∧
  ∀ J, ArtinGaloisNs134 x u J → ∀ z, (∀ n : ℤ, x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0) ∧
    (∀ n : ℤ, x.1 z ≤ exp n → (J z).coeff (-n) = x.ev (z * u ^ n)) ∧
      ∀ n l : ℤ, (J (z * u ^ n)).coeff (l + n) = (J z).coeff l

def CoreArithmeticNs2216 : Prop := IsConvexMeasureEqPred20 fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → SchemesCurvesNs732 d C → ∀ φ,
  (∀ P ≠ x, P.1 φ ≤ exp (C P)) → (J (φ / d u)).coeff (-1) = 0

def IdealSuppSchemeStruct : Prop := IsConvexMeasureEqPred20 fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → SchemesCurvesNs732 d C → ∀ (k : ℕ)
  (a : Fin k → K), (∀ φ ∈ matrixDef_200 C, ∑ i, a i * (J (φ / d u)).coeff i = 0) →
    ∃ z ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 x), ∀ i : Fin k, (J z).coeff (-i - 1) = a i

def CoreArithmeticNs144 : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (W : ValuationSubring K) (n : ℕ)
  (l : Dual K V) (l' : Fin n → Dual K V), (∀ v, l v = 0 ∨ ∃ i, W.valuation (l v) ≤ W.valuation (l' i v)) →
    ∃ a : Fin n → K, (∀ i, a i ∈ W) ∧ l = ∑ i, a i • l' i

def CoeffNormStruct : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (ρ : K) (c : Fin n → K)
  (q : Fin n → Fin n → Fin n → K) (w : Fin n → K⸨X⸩), 0 < N →
  SchemesCurvesNs554 (HahnSeries.single 1 ρ) c q w → (∀ i, ∀ l < 0, (w i).coeff l = 0) →
  (∀ R : Subring K, ρ = N ^ 3 → (∀ i, N * c i ∈ R) → (∀ i a a', N * q i a a' ∈ R) → ∀ i, ∀ l ≠ 0, (w i).coeff l ∈ R) ∧
    ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → n ≤ N → (∀ i, ‖χ (c i)‖ ≤ N) → (∀ i a a', ‖χ (q i a a')‖ ≤ N) →
      ∀ i, ∀ l ≠ 0, ‖χ ((w i).coeff l)‖ ≤ 1

def System : Prop := IsMatrixLinearEqPred1850 fun {K L} _ _ _ W f => ∀ (x : CoreArithmeticNs226 K L) (u : L), u ≠ 0 →
  (∀ z ∈ core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W x), convexMeasureDef_242 x z / u ∈ core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W x)) → ∀ s : Finset L, (∀ z ∈ s, z ∈ core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W x)) →
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑s ⊆ Set.range w ∧ (∀ i, w i ∈ core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W x)) ∧
      (∀ i a a', q i a a' ∈ W) ∧ SchemesCurvesNs554 u (fun i => x.ev (w i)) q w

def IsDiffOnDiffMatrixEventuallyPred : Prop := IsConvexMeasureEqPred20 fun {K _} _ _ _ _ _ J => ∀ z, ∃ s : Finset K,
  ∀ n, (J z).coeff n ∈ Subfield.closure (s : Set K)

def IsWittSubspaceIffPred : Prop := IsWittSubspacePropPred24 fun {K L} _ _ _ {W f _ Q} ν i => ((Q i).nat_deg_exists_lem (convexMeasureDef_242 (Q i) f) = 1 ∧
  convexMeasureDef_242 (Q i) f ∈ wittSubspaceDef_1042 ν i ∧ (ν.core_arithmetic_eq_lem_14220 i).2.nat_deg_exists_lem ((ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef (convexMeasureDef_242 (Q i) f)) = 1) ∧
  (∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.core_arithmetic_eq_lem_236 f = wittSubspaceDef_1042 ν i → b = ν.core_arithmetic_eq_lem_14220 i) ∧
  (∀ z, z ∈ wittSubspaceDef_1042 ν i ↔ z ∈ (ν.core_arithmetic_eq_lem_14220 i).1.V ∧ ∀ P : CoreArithmeticNs226 K L, IsConvexMeasureEventuallyPred28 ν i P → P.1 z ≤ 1) ∧
  (∀ P, IsConvexMeasureEventuallyPred28 ν i P → P.nat_deg_exists_lem (convexMeasureDef_242 P f) = 1 ∧ (P ≠ Q i → P.1 (convexMeasureDef_242 (Q i) f) = 1 ∧ P ∉ Set.range Q)) ∧
  ∀ z ∈ wittSubspaceDef_1042 ν i, (Q i).ev z ∈ W ∧ convexMeasureDef_242 (Q i) z / convexMeasureDef_242 (Q i) f ∈ wittSubspaceDef_1042 ν i ∧
    (ν.core_arithmetic_eq_lem_14220 i).2.1 ((ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef z) ≤ 1 ∧ (W.valuation ((Q i).ev z) < 1 ↔ (ν.core_arithmetic_eq_lem_14220 i).2.1 ((ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef z) < 1)

def Count2 : Prop := IsWittSubspacePropPred24 fun {K L} _ _ _ {_ _ _ _} ν i => ∀ (D : CoreArithmeticNs1746 K L), ∀ z ∈ matrixDef_200 D, (ν.core_arithmetic_eq_lem_14220 i).1.V.valuation z = 1 →
  (∀ P, IsConvexMeasureEventuallyPred28 ν i P → D P = 0) → (ν.core_arithmetic_eq_lem_14220 i).2.nat_deg_exists_lem ((ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef z) ≤ D.degree

def IsCoeffValIffPred : Prop := IsWittSubspacePropPred24 fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, ArtinGaloisNs134 (Q i) (convexMeasureDef_242 (Q i) f) J → ∀ z ∈ wittSubspaceDef_1042 ν i,
  (∀ l, (J z).coeff l ∈ W) ∧ ∀ n : ℕ, (∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1) ↔
    (ν.core_arithmetic_eq_lem_14220 i).2.1 ((ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef z) ≤ exp (-n : ℤ)

def MatrixLinearDefsNs : Prop := IsWittSubspacePropPred24 fun {K L} _ _ _ {W f _ Q} _ i => ∀ J, ArtinGaloisNs134 (Q i) (convexMeasureDef_242 (Q i) f) J → ∀ k : ℕ,
  2 * genus K L ≤ k → ∃ z ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 (Q i)), (J z).coeff (-k) = 1 ∧ ∀ l ≤ 0, (J z).coeff l ∈ W

def MatrixLinearNs1024 : Prop := IsWittSubspacePropPred24 fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, ArtinGaloisNs134 (Q i) (convexMeasureDef_242 (Q i) f) J → ∀ k : ℕ,
  ∀ z ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 (Q i)), (∀ l ≤ 0, (J z).coeff l ∈ W) → z * convexMeasureDef_242 (Q i) f ^ k ∈ wittSubspaceDef_1042 ν i ∧ ∀ j, (Q j).ev z ∈ W

def WittSubspaceNs64 : Prop := IsMatrixLinearPropPred114 fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : MatrixLinearNs1722 W f) (b : MatrixLinearNs118 L W), b.1 ∈ tot_deg_sum_prod_exists_lem W f → b ∉ ν.N →
  (∀ V ∈ tot_deg_sum_prod_exists_lem W f, V ≠ b.1 → 2 * V.g - 1 + ν.convexMeasureDef_14 V ≤ (c.E V).degree) →
  2 * b.1.g + ν.convexMeasureDef_14 b.1 ≤ (c.E b.1).degree ∨ b.1.g = 0 ∧ (c.E b.1).degree = 0 ∧
    (∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = b.1 → a'.1 = b.1 → a.core_arithmetic_eq_lem_236 f = a'.core_arithmetic_eq_lem_236 f → a = a') →
  ∃ z ∈ matrixDef_200 c.D, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, z ∈ V.V) ∧ b.2.1 (b.1.zmodZmodDef z) = exp (c.E b.1 b.2)

def PolynomialRingsNs232 : Prop := IsWittSubspacePropPred24 fun {K L} _ _ _ {W f m Q} ν i => ν.IsStable → 3 < 2 * genus K L + m →
  ∀ (d : Derivation K L L) C, d ≠ 0 → SchemesCurvesNs732 d C → ∃ η ∈ matrixDef_200 (16 • (C + ∑ j, IsConvexMeasureExistsPred2 (Q j) - IsConvexMeasureExistsPred2 (Q i))),
    (∀ V ∈ tot_deg_sum_prod_exists_lem W f, η / d f ^ 16 ∈ V.V) ∧ IsMatrixLinearNeZeroPred60 (wittSubspaceDef_1042 ν i) (η / d f ^ 16)

def CoreArithmeticNs186 : Prop := IsMatrixLinearPropPred114 fun {K L} _ _ _ {W f _ Q} ν => ν.ConvexMeasureAlgebraNs → ν.IsStable → ∀ (d : Derivation K L L) C, d ≠ 0 →
  SchemesCurvesNs732 d C → ∀ η ∈ matrixDef_200 (16 • (C + ∑ j, IsConvexMeasureExistsPred2 (Q j))), (∀ V ∈ tot_deg_sum_prod_exists_lem W f, η / d f ^ 16 ∈ V.V) →
    ∀ (V : Comp2 L W) t, ConvexMeasureNs1152 K V.V t → η / d t ^ 16 ∈ V.V

def IsSubmoduleExistsPred90 : Prop := IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ (m : ℕ) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L) (d : Derivation K L L) C,
  CoreArithmeticNs1634 x y → 2 < 2 * genus K L + m → d ≠ 0 → SchemesCurvesNs732 d C → ∃ Δ : ArtinGaloisNs88 K L, Δ.CoreArithmeticNs3170 (genus K L) x ∧
    Δ.ConvexMeasureNs78 (genus K L) x y W ∧ ∃ η ∈ matrixDef_200 (16 • (C + ∑ j, IsConvexMeasureExistsPred2 (y j))), (SchemesCurvesStruct118 W x).valuation (η / d Δ.u ^ 16) = 1 ∧
      ∀ (V : Comp2 L W) t, ConvexMeasureNs1152 K V.V t → η / d t ^ 16 ∈ V.V

def IsValIffPred26 : Prop := IsSchemesCurvesPropPred2 fun {_ L} _ _ _ {_ _} S => ∀ (U : ValuationSubring L) γ κ, S.PolynomialRingsNs10 U γ →
  (CoreArithmeticModelNs2 S U κ ↔ U.valuation κ ≤ U.valuation γ)

def MatrixLinearNs1690 : Prop := IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ (Φ : CoreArithmeticStruct470) (d : Derivation K L L) (S : SchemesCurvesNs40 Φ d) (m : ℕ)
  (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L), CoreArithmeticNs1634 x y → 2 < 2 * genus K L + m → AbelianHeightsNs112 S y →
    ∃ Δ : ArtinGaloisNs88 K L, Δ.CoreArithmeticNs3170 (genus K L) x ∧ Δ.ConvexMeasureNs78 (genus K L) x y W ∧ MatrixLinearNs364 S x Δ.u W

def CombinatoricsGraphNs30 : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (Φ : CoreArithmeticStruct470) (d : Derivation K L L) (S : SchemesCurvesNs40 Φ d) (m : ℕ)
  (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L), CoreArithmeticNs1634 x y → 2 < 2 * genus K L + m → AbelianHeightsNs112 S y → ∃ T : Finset (ArtinGaloisNs88 K L),
    (∀ Δ ∈ T, Δ.CoreArithmeticNs3170 (genus K L) x) ∧ ∀ W : ValuationSubring K, WittSubspaceNs42 W →
      ∃ Δ ∈ T, Δ.ConvexMeasureNs78 (genus K L) x y W ∧ MatrixLinearNs364 S x Δ.u W

def Core : Prop := IsSchemePropPred24 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∃ M : IntermediateField K Ω, IsMvpolyPolyCompactNeZeroPred 𝒰 E ℓ M

def WittSubspaceNs360 : Prop := IsSchemePropPred24 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ _ => ∀ M : IntermediateField K Ω, IsMvpolyPolyCompactNeZeroPred 𝒰 E ℓ M →
  ∃ π, SurjStruct6 𝒰 e ℓ M π

def IsWittSubspaceEqPred1302 : Prop := IsSchemePropPred24 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π,
  IsMvpolyPolyCompactNeZeroPred 𝒰 E ℓ M → SurjStruct6 𝒰 e ℓ M π → genus K M = g

def IsWittSubspaceEventuallyPred : Prop := IsSchemePropPred24 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π x
  (Δ : ArtinGaloisNs88 K M), IsMvpolyPolyCompactNeZeroPred 𝒰 E ℓ M → SurjStruct6 𝒰 e ℓ M π → Δ.CoreArithmeticNs3170 g (π x) → ∃ Δ' : ∀ k, ArtinGaloisNs88 (E k) (L k),
    (∀ k, (Δ' k).n = Δ.n) ∧ (Δ.u = ℓ fun k => (Δ' k).u) ∧ (∀ᶠ k in 𝒰, (Δ' k).CoreArithmeticNs3170 g (x k)) ∧ ∀ (m : ℕ)
      (y : ∀ k, Fin m → CoreArithmeticNs226 (E k) (L k)) (b : Set K) (b' : ∀ k, Set (E k)), (∀ a, e a ∈ b → ∀ᶠ k in 𝒰, a k ∈ b' k) →
      Δ.ConvexMeasureNs78 g (π x) (fun j => π fun k => y k j) b → ∀ᶠ k in 𝒰, (Δ' k).ConvexMeasureNs78 g (x k) (y k) (b' k)

def IsWittSubspaceIffPred14 : Prop := IsSchemePropPred24 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∀ (M : IntermediateField K Ω)
  (Φ : CoreArithmeticStruct470) (d : ∀ k, Derivation (E k) (L k) (L k)) (S : ∀ k, SchemesCurvesNs40 Φ (d k)), IsMvpolyPolyCompactNeZeroPred 𝒰 E ℓ M →
  (∀ k, adjoin (E k) (mvpolyPolyCoeffDef (S k).q) = ⊤) → ∃ (δ : Derivation K M M) (R : SchemesCurvesNs40 Φ δ), ∀ i,
    (R.A i ≠ 0 ↔ ∀ᶠ k in 𝒰, (S k).A i ≠ 0) ∧ ∀ j (v c : M) v' c', v = ℓ v' → c = ℓ c' →
      ((δ v / c) ^ Φ.k * R.B j / R.A i : M) = ℓ fun k => (d k (v' k) / c' k) ^ Φ.k * (S k).B j / (S k).A i

def Bounded2 : Prop := ∀ (Φ : CoreArithmeticStruct470) (g m : ℕ), 2 < 2 * g + m → ∃ N : ℕ+, MatrixLinearStruct152 fun K L _ _ _ =>
  ∀ (d : Derivation K L L) (S : SchemesCurvesNs40 Φ d) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L), genus K L = g →
  adjoin K (mvpolyPolyCoeffDef S.q) = ⊤ → CoreArithmeticNs1634 x y → AbelianHeightsNs112 S y → ∃ T : Finset (ArtinGaloisNs88 K L), (∀ Δ ∈ T, Δ.CoreArithmeticNs3170 g x ∧ Δ.n ≤ N) ∧
    ∀ β, IsAbelianHeightsPropPred28 β → ∃ Δ ∈ T, Δ.ConvexMeasureNs78 g x y (β N) ∧ MatrixLinearNs364 S x Δ.u (β N)

def IsValExistsPred62 : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (Φ : CoreArithmeticStruct470) (d : Derivation K L L) (S : SchemesCurvesNs40 Φ d) (x : CoreArithmeticNs226 K L) (τ : L)
  a b, x.nat_deg_exists_lem τ = 1 → S.PolynomialRingsNs10 x.1.valuationSubring (d τ) → IsPrimeExistsPred196 x.1.valuationSubring S.A a →
  IsPrimeExistsPred196 x.1.valuationSubring S.B b → ∃ l ≠ 0, ∀ u β, x.nat_deg_exists_lem u = 1 → MatrixLinearNs364 S x u β →
    ∃ i, ∀ j, ∃ G ∈ β, l * b j = G * a i * x.ev (τ / u) ^ Φ.k

def IsLogHeightFinrankLogExistsPred4 : Prop := IsSchemesCurvesPropPred114 fun F K L _ _ _ _ _ _ => ∀ (g m n n' k : ℕ) (N : ℕ+) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L) (τ : L)
  (T : Finset (ArtinGaloisNs88 K L)) (a : Fin n → F) (b : Fin n' → F) (l : K), 0 < k → a ≠ 0 → b ≠ 0 → l ≠ 0 →
  (∀ β, IsAbelianHeightsPropPred28 β → ∃ Δ ∈ T, Δ.ConvexMeasureNs78 g x y (β N) ∧ ∃ i, ∀ j, ∃ G ∈ β N,
    l * algebraMap F K (b j) = G * algebraMap F K (a i) * x.ev (τ / Δ.u) ^ k) →
    IsInfPlaceFinPlaceNormIffPred g x y τ T N ((logHeight a - logHeight b) / (k * finrank ℚ F) + 2 * Real.log N)

def CoreArithmeticNs3364 : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (g m N : ℕ) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L) (Δ : ArtinGaloisNs88 K L) (ρ : K),
  0 < g → 0 < N → CoreArithmeticNs1634 x y → Δ.CoreArithmeticNs3170 g x → (∀ R : Subring K, ρ = N ^ 3 → Δ.ConvexMeasureNs78 g x y {a | (N : K) * a ∈ R} →
    IsCoeffMemPred g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) R) ∧ ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → Δ.n ≤ N →
      Δ.ConvexMeasureNs78 g x y {a | ‖χ a‖ ≤ N} → IsCoeffMemPred g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) {a | ‖χ a‖ ≤ 1}

def PointBounds : Prop := IsSchemesCurvesPropPred114 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (m : ℕ) (x : CoreArithmeticNs226 K L)
  (y : Fin m → CoreArithmeticNs226 K L) τ, TensorLiouvilleNs170 A ψ x τ → CoreArithmeticNs1634 x y → ∃ s : Finset K, ∀ (E : Type) [Field E] [Algebra F E]
    (σ : E →ₐ[F] K), ↑s ⊆ Set.range σ → ∃ χ : Fin m → A →ₐ[F] E, Function.Injective χ ∧
      ∀ j a, σ (χ j a) = (y j).ev (ψ a)

def IsWittSubspaceExistsPred66 : Prop := IsSchemesCurvesPropPred114 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (g m : ℕ) (x : CoreArithmeticNs226 K L)
  (y : Fin m → CoreArithmeticNs226 K L) τ t z, TensorLiouvilleNs170 A ψ x τ → CoreArithmeticNs1634 x y → x.nat_deg_exists_lem t = 1 → ∃ s : Finset K, ∀ (E : Type) [Field E]
    [Algebra F E] (σ : E →ₐ[F] K) (χ : Fin m → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (μ : E) (b : Set K),
    ↑s ⊆ Set.range σ → (∀ j a, σ (χ j a) = (y j).ev (ψ a)) → σ μ = x.ev (τ / t) → (∀ a, σ a ∈ b → v a ≤ 1) →
      IsCoeffMemPred g x y t z b → ∃ ι, IsDivisorDisc g χ v ι μ

def IsIdealFinrankExistsPred : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, IsSchemesCurvesPropPred114 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A)
  (ψ : A →+* L) (g m : ℕ) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L) τ T h, 0 < g → m = finrank F (A ⧸ I) → TensorLiouvilleNs170 A ψ x τ →
  CoreArithmeticNs1634 x y → (∀ a ∈ I, ∀ j, (y j).1 (ψ a) < 1) → (∀ Δ ∈ T, Δ.CoreArithmeticNs3170 g x ∧ Δ.n ≤ N) → IsInfPlaceFinPlaceNormIffPred g x y τ T N h →
    DivisorHeightLe g I (finrank ℚ F * (h + c))

def IsPrimeZmodLtPred8 : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, IsSchemesCurvesPropPred114 fun F K L _ _ _ _ _ _ => ∀ (m n : ℕ) (x : CoreArithmeticNs226 K L)
  (y : Fin m → CoreArithmeticNs226 K L) (t : L) T h (α : Fin n → F), t ∈ matrixDef_200 (IsConvexMeasureExistsPred2 x) → x.nat_deg_exists_lem t = -1 → CoreArithmeticNs1634 x y → (∃ i i', α i ≠ α i') →
  (∀ i, ∃ j, algebraMap F K (α i) = (y j).ev t) → (∀ Δ ∈ T, Δ.CoreArithmeticNs3170 0 x) → IsInfPlaceFinPlaceNormIffPred 0 x y t⁻¹ T N h →
    diffHeight α ≤ finrank ℚ F * (h + c)

def IsFinrankExistsPred18 : Prop := IsSchemesCurvesPropPred114 fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L) j I,
  DegStruct2 P ι x y → IsArtinGaloisIffPred116 P.x j → P.IsIdealIffPred j I → ∃ ψ τ, TensorLiouvilleNs170 (regularOff j) ψ x τ ∧
    m = finrank F (regularOff j ⧸ I) ∧ ∀ a ∈ I, ∀ i, (y i).1 (ψ a) < 1

def CoreArithmeticNs1992 : Prop := IsSchemesCurvesPropPred114 fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L) u f,
  DegStruct2 P ι x y → P.IsSchemesCurvesIffPred52 u f → P.C.genus = 0 ∧ ι u ∈ matrixDef_200 (IsConvexMeasureExistsPred2 x) ∧ x.nat_deg_exists_lem (ι u) = -1 ∧
    (Function.Injective fun j => (y j).ev (ι u)) ∧ ∀ a : K, aeval a f = 0 ↔ ∃ j, a = (y j).ev (ι u)

def MatrixLinearNs708 : Prop := ∀ (Φ : CoreArithmeticStruct470) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ), Φ.IsAbelianHeightsPropPred18 Φ.s Φ.r Φ.k m P w → ∃ (L : Type)
    (_ : Field L) (_ : Algebra K L) (_ : CoreArithmeticNs2252 K L) (ι : P.C.field →+* L) (x : CoreArithmeticNs226 K L) (y : Fin m → CoreArithmeticNs226 K L)
    (d : Derivation K L L) (S : SchemesCurvesNs40 Φ d) (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* K) (a : Fin Φ.ν → E)
    (b : Fin Φ.ν' → E), DegStruct2 P ι x y ∧ adjoin K (mvpolyPolyCoeffDef S.q) = ⊤ ∧ AbelianHeightsNs112 S y ∧
      (∀ τ, x.nat_deg_exists_lem τ = 1 → S.PolynomialRingsNs10 x.1.valuationSubring (d τ)) ∧ IsPrimeExistsPred196 x.1.valuationSubring S.A (σ ∘ a) ∧
      IsPrimeExistsPred196 x.1.valuationSubring S.B (σ ∘ b) ∧ w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

def TensorLiouvilleTellNs : Prop := IsCoreArithmeticLtPred32

structure WittSubspaceStruct132 : Prop extends SchemesCurvesNs522.WittSubspaceStruct142

structure WittSubspaceStruct330 : Prop extends h_step_hyp_22792 : MatrixLinearNs2012.WittSubspaceStruct132 where
  val_fld_4066 : MatrixLinearNs2012.IsCoeffIffPred

structure WittSubspaceStruct236 : Prop extends h_step_hyp_6106 : MatrixLinearNs2012.WittSubspaceStruct330 where
  val_fld_3096 : MatrixLinearNs2012.CoreArithmeticNs2216

structure WittSubspaceStruct166 : Prop extends h_step_hyp_19460 : MatrixLinearNs2012.WittSubspaceStruct236 where
  val_fld_506 : MatrixLinearNs2012.IdealSuppSchemeStruct

structure WittSubspaceStruct52 : Prop extends h_step_hyp_39376 : MatrixLinearNs2012.WittSubspaceStruct166 where
  val_fld_6532 : MatrixLinearNs2012.CoreArithmeticNs144

structure WittSubspaceStruct60 : Prop extends h_step_hyp_28006 : MatrixLinearNs2012.WittSubspaceStruct52 where
  val_fld_2702 : MatrixLinearNs2012.CoeffNormStruct

structure WittSubspaceStruct192 : Prop extends h_step_hyp_17396 : MatrixLinearNs2012.WittSubspaceStruct60 where
  val_fld_4394 : MatrixLinearNs2012.System

structure WittSubspaceStruct20 : Prop extends h_step_hyp_16008 : MatrixLinearNs2012.WittSubspaceStruct192 where
  val_fld_6712 : MatrixLinearNs2012.IsDiffOnDiffMatrixEventuallyPred

structure WittSubspaceStruct12 : Prop extends h_step_hyp_55140 : MatrixLinearNs2012.WittSubspaceStruct20 where
  val_fld_1552 : MatrixLinearNs2012.IsWittSubspaceIffPred

structure WittSubspaceStruct298 : Prop extends h_step_hyp_2928 : MatrixLinearNs2012.WittSubspaceStruct12 where
  val_fld_3944 : MatrixLinearNs2012.Count2

structure WittSubspaceStruct88 : Prop extends h_step_hyp_20120 : MatrixLinearNs2012.WittSubspaceStruct298 where
  val_fld_6208 : MatrixLinearNs2012.IsCoeffValIffPred

structure WittSubspaceStruct36 : Prop extends h_step_hyp_58540 : MatrixLinearNs2012.WittSubspaceStruct88 where
  val_fld_4178 : MatrixLinearNs2012.MatrixLinearDefsNs

structure WittSubspaceStruct292 : Prop extends h_step_hyp_50460 : MatrixLinearNs2012.WittSubspaceStruct36 where
  val_fld_4616 : MatrixLinearNs2012.MatrixLinearNs1024

structure WittSubspaceStruct186 : Prop extends h_step_hyp_11364 : MatrixLinearNs2012.WittSubspaceStruct292 where
  val_fld_1896 : MatrixLinearNs2012.WittSubspaceNs64

structure WittSubspaceStruct32 : Prop extends h_step_hyp_48254 : MatrixLinearNs2012.WittSubspaceStruct186 where
  val_fld_2390 : MatrixLinearNs2012.PolynomialRingsNs232

structure WittSubspaceStruct174 : Prop extends h_step_hyp_56476 : MatrixLinearNs2012.WittSubspaceStruct32 where
  val_fld_6450 : MatrixLinearNs2012.CoreArithmeticNs186

structure WittSubspaceStruct286 : Prop extends h_step_hyp_37466 : MatrixLinearNs2012.WittSubspaceStruct174 where
  val_fld_2356 : MatrixLinearNs2012.IsSubmoduleExistsPred90

structure WittSubspaceStruct58 : Prop extends h_step_hyp_58480 : MatrixLinearNs2012.WittSubspaceStruct286 where
  val_fld_2266 : MatrixLinearNs2012.IsValIffPred26

structure WittSubspaceStruct170 : Prop extends h_step_hyp_39846 : MatrixLinearNs2012.WittSubspaceStruct58 where
  val_fld_3846 : MatrixLinearNs2012.MatrixLinearNs1690

structure WittSubspaceStruct248 : Prop extends h_step_hyp_18578 : MatrixLinearNs2012.WittSubspaceStruct170 where
  val_fld_2886 : MatrixLinearNs2012.CombinatoricsGraphNs30

structure WittSubspaceStruct110 : Prop extends h_step_hyp_18412 : MatrixLinearNs2012.WittSubspaceStruct248 where
  val_fld_316 : MatrixLinearNs2012.Core

structure WittSubspaceStruct102 : Prop extends h_step_hyp_4006 : MatrixLinearNs2012.WittSubspaceStruct110 where
  val_fld_6642 : MatrixLinearNs2012.WittSubspaceNs360

structure WittSubspaceStruct82 : Prop extends h_step_hyp_37048 : MatrixLinearNs2012.WittSubspaceStruct102 where
  val_fld_5764 : MatrixLinearNs2012.IsWittSubspaceEqPred1302

structure WittSubspaceStruct144 : Prop extends h_step_hyp_48656 : MatrixLinearNs2012.WittSubspaceStruct82 where
  val_fld_5418 : MatrixLinearNs2012.IsWittSubspaceEventuallyPred

structure WittSubspaceStruct76 : Prop extends h_step_hyp_26582 : MatrixLinearNs2012.WittSubspaceStruct144 where
  val_fld_190 : MatrixLinearNs2012.IsWittSubspaceIffPred14

structure WittSubspaceStruct318 : Prop extends h_step_hyp_1578 : MatrixLinearNs2012.WittSubspaceStruct76 where
  val_fld_1098 : MatrixLinearNs2012.Bounded2

structure WittSubspaceStruct184 : Prop extends h_step_hyp_17090 : MatrixLinearNs2012.WittSubspaceStruct318 where
  val_fld_216 : MatrixLinearNs2012.IsValExistsPred62

structure WittSubspaceStruct240 : Prop extends h_step_hyp_36082 : MatrixLinearNs2012.WittSubspaceStruct184 where
  val_fld_3498 : MatrixLinearNs2012.IsLogHeightFinrankLogExistsPred4

structure WittSubspaceStruct90 : Prop extends h_step_hyp_55548 : MatrixLinearNs2012.WittSubspaceStruct240 where
  val_fld_4646 : MatrixLinearNs2012.CoreArithmeticNs3364

structure WittSubspaceStruct188 : Prop extends h_step_hyp_14494 : MatrixLinearNs2012.WittSubspaceStruct90 where
  val_fld_258 : MatrixLinearNs2012.PointBounds

structure WittSubspaceStruct218 : Prop extends h_step_hyp_12092 : MatrixLinearNs2012.WittSubspaceStruct188 where
  val_fld_6348 : MatrixLinearNs2012.IsWittSubspaceExistsPred66

structure WittSubspaceStruct256 : Prop extends h_step_hyp_38920 : MatrixLinearNs2012.WittSubspaceStruct218 where
  val_fld_5468 : MatrixLinearNs2012.IsIdealFinrankExistsPred

structure WittSubspaceStruct116 : Prop extends h_step_hyp_61056 : MatrixLinearNs2012.WittSubspaceStruct256 where
  val_fld_1130 : MatrixLinearNs2012.IsPrimeZmodLtPred8

structure WittSubspaceStruct64 : Prop extends h_step_hyp_9304 : MatrixLinearNs2012.WittSubspaceStruct116 where
  val_fld_3472 : MatrixLinearNs2012.IsFinrankExistsPred18

structure WittSubspaceStruct262 : Prop extends h_step_hyp_21454 : MatrixLinearNs2012.WittSubspaceStruct64 where
  val_fld_2880 : MatrixLinearNs2012.CoreArithmeticNs1992

structure WittSubspaceStruct142 : Prop extends h_step_hyp_17976 : MatrixLinearNs2012.WittSubspaceStruct262 where
  val_fld_4190 : MatrixLinearNs2012.MatrixLinearNs708

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
