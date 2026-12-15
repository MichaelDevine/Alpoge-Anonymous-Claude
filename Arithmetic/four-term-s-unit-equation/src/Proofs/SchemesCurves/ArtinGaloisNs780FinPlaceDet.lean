import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe
import Proofs.CoreArithmetic.LevelSevenCoreArithmeticNs2976

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

def FinPlaceDetStruct (w : Valuation F Γ) : Prop := ∀ c c' : K, w (ι c) ≤ w (ι c') ↔ ‖c‖ ≤ ‖c'‖
def PolynomialRingsNs106 (t : F) : Set (Valuation F Γ) :=
  {w | FinPlaceDetStruct K w ∧ ∀ P : K[X], w (aeval t P) = P.support.sup fun n => w (ι (P.coeff n))}
def CoreArithmeticNs912 (t : F) (k : ℕ) : Set F := {g | ∀ u, Place K u → u g ≤ max 1 (u t) ^ k}
def Le (t g : F) (r : ℝ) : Prop := ∀ w ∈ PolynomialRingsNs106 K t, ∀ c : K, r ≤ ‖c‖ → w g ≤ w (ι c)
def ArtinGaloisFramesNs (t g : F) (r : ℝ) : Prop := ∃ r' < r, Le K t g r'
def convex_measure_le_lem_54 (q : ℝ) : ℝ := (2 : ℝ) ^ (-q)

variable {K}
def ArtinGaloisNs1314 (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (sum_eq_lem_2612 : (F → F) → Set F), base.Finite → (∀ δ, (sum_eq_lem_2612 δ).Finite) →
    ∃ C : Complex 2 K F D base sum_eq_lem_2612, Nonempty (Core C) ∧ (∀ x, LevelSeven.IsCoreArithmeticExistsPred284 (C.S x) ∅ ∧ FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) ∧
      (∀ g ∈ base, ∀ h ∈ base, ∀ w ∈ PolynomialRingsNs106 K (g / h), ∃ x, (C.S x).polynomial_rings_lt_lem_158.IsEquiv w) ∧
      ∀ e e', C.Edge e e' → ∀ g ∈ sum_eq_lem_2612 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
        (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1

structure Frame (D : Derivation K F F) (t : F) where
  V : Type
  finite : Finite V
  root : V
  S : V → CoreArithmeticNs212 2 K F D
  matrix_linear_dvd_of_ideal_prime_lem : ∀ x, (S x).polynomial_rings_lt_lem_158 ∈ PolynomialRingsNs106 K t
  combinatorics_graph_eq_lem_462 : ∀ w ∈ PolynomialRingsNs106 K t, ∃ x, (S x).polynomial_rings_lt_lem_158.IsEquiv w
  prop_fld_2232 : ∀ x, LevelSeven.IsCoreArithmeticExistsPred284 (S x) ∅
  Adj : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Adj ⟨y, d⟩ ⟨z, d'⟩) root x

variable {D : Derivation K F F} {t : F}
def Frame.CoreArithmeticNs3170 (Φ : Frame D t) (k : ℕ) (y : Φ.V → F) : Prop :=
  (∀ x d, (Φ.S x).w d (y x) ≤ max 1 ((Φ.S x).w d t) ^ k) ∧
  ∀ e e', Φ.Adj e e' → ∀ m ∈ ({1, t} : Set F), (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t) →
    (Φ.S e'.1).w e'.2 m = max 1 ((Φ.S e'.1).w e'.2 t) ∧ ∃ c : K,
      (Φ.S e.1).w e.2 (y e.1 / m ^ k - ι c) < 1 ∧ (Φ.S e'.1).w e'.2 (y e'.1 / m ^ k - ι c) < 1
def Frame.MatrixLinearNs364 (Φ : Frame D t) (G : Set (ℕ × F)) : Prop :=
  ∀ s ∈ G, s.2 ∈ CoreArithmeticNs912 K t s.1 → Le K t s.2 1 → Φ.CoreArithmeticNs3170 s.1 fun _ => s.2

variable (K t)
structure Spec : Prop where
  val : ∀ k g r u (b c : K), g ∈ CoreArithmeticNs912 K t k → 0 ≤ r → Le K t g r → Place K u → u (t - ι b) < 1 → ‖b‖ ≤ 1 →
    u (g - ι c) < 1 → ‖c‖ ≤ r
  val_iff_lem_392 : ∀ k g, g ∈ CoreArithmeticNs912 K t k → ¬ ArtinGaloisFramesNs K t g 1 → ∃ (u : Valuation F Γ) (b c : K), Place K u ∧ u (t - ι b) < 1 ∧
    ‖b‖ ≤ 1 ∧ u (g - ι c) < 1 ∧ 1 ≤ ‖c‖
  opt : ∀ k n (f : Fin n → F) g, g ∈ CoreArithmeticNs912 K t k → (∀ i, f i ∈ CoreArithmeticNs912 K t k ∧ Le K t (f i) 1) →
    (∀ c : Fin n → K, ArtinGaloisFramesNs K t (∑ i, ι (c i) * f i) 1 → ∀ i, ‖c i‖ < 1) →
    ∃ c : Fin n → K, ∀ (π : K) (c' : Fin n → K),
      ArtinGaloisFramesNs K t ((g - ∑ i, ι (c i) * f i) / ι π - ∑ i, ι (c' i) * f i) 1 → ∀ i, ‖c' i‖ < 1

variable {K} (D) (a : Fin 4 → F) (la : K)
def sum_eq_lem_636 : F := a 2 - 1
def schemesCurvesDef_700 : F := a 0 - a 1
def polynomialRingsDef_1072 (i j : Fin 4) : F := mvpoly_poly_coeff_ne_zero_lem D a j i / ι la
def complexAnalyticDef_42 : F := a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4
structure ConvexMeasureNs30 : Prop where
  flow : IsDerivNormExistsPred D
  polynomial_rings_mem_of_has_deriv_deriv_lem : MatrixLinearNs232 K F
  IsSubmoduleMatrixMatrixIffPred : ArtinGaloisNs1284.CoreArithmeticOneNs D a
  IsConvexMeasureIffPred18 : ArtinGaloisNs1284.IsArtinGaloisNePred2 K a
  one : a 3 = 1
  ne : la ≠ 0
  le : ∀ i j, Le K (a 1) (a i) 1 ∧ Le K (a 1) (polynomialRingsDef_1072 D a la i j) 1
  speed : ArtinGaloisFramesNs K (a 1) (polynomialRingsDef_1072 D a la 0 2 - a 0 * a 2) 1
def CoreArithmeticNs106 : Prop := ∀ (G : Set (ℕ × F)) (μ : ℝ) (κ π : K) (sumDef_200 core_arithmetic_le_lem_1694 : F), G.Finite → convex_measure_le_lem_54 (1 / 4) ≤ μ → μ ≤ 1 →
  Le K (a 1) (sum_eq_lem_636 a) μ → Le K (a 1) (schemesCurvesDef_700 a) μ → ‖2 * κ‖ * μ ^ 2 < ‖π‖ → sumDef_200 ∈ CoreArithmeticNs912 K (a 1) 3 → core_arithmetic_le_lem_1694 ∈ CoreArithmeticNs912 K (a 1) 3 →
  Le K (a 1) (ι κ * complexAnalyticDef_42 a ^ 2 * polynomialRingsDef_1072 D a la 0 2 / 2 - a 1 ^ 7 * sumDef_200 - core_arithmetic_le_lem_1694) ‖π‖ →
  ∃ Φ : Frame D (a 1), Φ.MatrixLinearNs364 G ∧ ∃ y y', Φ.CoreArithmeticNs3170 3 y ∧ Φ.CoreArithmeticNs3170 3 y' ∧ ∀ x, (Φ.S x).polynomial_rings_lt_lem_158
    ((ι κ * complexAnalyticDef_42 a ^ 2 * polynomialRingsDef_1072 D a la 0 2 / 2 - a 1 ^ 7 * sumDef_200 - core_arithmetic_le_lem_1694) / ι π - a 1 ^ 7 * y x - y' x) < 1
def SchemesCurvesNs180 : Prop := ConvexMeasureNs30 D a la ∧ Spec K (a 1) ∧ CoreArithmeticNs106 D a la

variable (K)
def CoreArithmeticNs3258 (v : K) : Prop :=
  ArtinGaloisFramesNs K (a 1) (sum_eq_lem_636 a - ι v * (1 + a 1)) ‖v‖ ∧ ArtinGaloisFramesNs K (a 1) (schemesCurvesDef_700 a - ι v * (1 + a 1)) ‖v‖
def ArtinGaloisNs1996 : Prop := ∃ v : K, ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧ CoreArithmeticNs3258 K a v
def PlaquetteModels : Prop := ArtinGaloisFramesNs K (a 1) (sum_eq_lem_636 a) 1 ∧ ArtinGaloisFramesNs K (a 1) (schemesCurvesDef_700 a) 1
def CoreArithmeticNs2236 : Prop := ∃ (u : Valuation F Γ) (c : K), Place K u ∧ u (a 0) < 1 ∧ u (a 1 - ι c) < 1 ∧ convex_measure_le_lem_54 (1 / 4) ≤ ‖c‖ ∧ ‖c‖ ≤ 1
def IsMatrixLinearPropPred40 : Prop := Le K (a 1) (sum_eq_lem_636 a) (convex_measure_le_lem_54 (1 / 4)) ∧ Le K (a 1) (schemesCurvesDef_700 a) (convex_measure_le_lem_54 (1 / 4))
def WittSubspaceNs1036 : Prop := ∃ (α v₁ v₂ ρ : K) (s : F), α ^ 4 = 2 ∧ ‖α‖ < ‖v₁‖ ∧ ‖v₁‖ < 1 ∧ ‖v₁ - v₂‖ ≤ ‖ρ‖ ∧
  ρ ^ 2 = α * v₁ * (1 + v₂) ∧ sum_eq_lem_636 a = ι v₁ * a 1 + ι v₂ + ι ρ * s ∧ ArtinGaloisFramesNs K (a 1) (s ^ 2 - a 1) 1 ∧
  Le K (a 1) (schemesCurvesDef_700 a - sum_eq_lem_636 a) ‖ρ‖
def CoreArithmeticNs2110 (t x y z : F) (r : ℝ) : Prop := ∃ k c : K, ‖k - 1‖ < 1 ∧ ‖c ^ 4 - 2‖ < 1 / 2 ∧
  Le K t (x ^ 2 + ι k * y ^ 2 - ι c * z) r
def MatrixLinearExpansionNs (r : ℝ) : Prop := CoreArithmeticNs2110 K (a 1) (a 0) (a 1) (a 2) r ∧ CoreArithmeticNs2110 K (a 1) (a 2) 1 (a 0 * a 1) r
variable {K}
def CoreArithmeticNs3040 : Prop := (∃ v : K, ‖v ^ 8 - 2‖ < 1 / 2 ∧ CoreArithmeticNs3258 K a v) ∧ (∃ s, ArtinGaloisFramesNs K (a 1) (s ^ 2 - a 1) 1) ∧
  (∃ k k' : K, Le K (a 1) (a 2 ^ 8 - ι k * a 1 ^ 8 - ι k') (convex_measure_le_lem_54 (7 / 4))) ∧
  ∃ k : K, Le K (a 1) (polynomialRingsDef_1072 D a la 0 2 - ι k * a 0 * a 2) (convex_measure_le_lem_54 (3 / 2))

def IsPolynomialRingsEqPred1046 {R : Type} [Field R] (u : Fin 4 → R) : Prop := ∃ (σ : Equiv.Perm (Fin 4)) (α A B C E : R), α ^ 4 = 2 ∧
  A ^ 8 = u (σ 0) ∧ B ^ 8 = u (σ 1) ∧ C ^ 8 = -u (σ 2) ∧ E ^ 8 = -u (σ 3) ∧
  A ^ 2 + B ^ 2 = α * C * E ∧ C ^ 2 + E ^ 2 = α * A * B
def sum_eq_lem_2612 {R : Type} [Field R] (a : Fin 4 → R) : Fin 4 → R := ![a 0 ^ 8, -a 1 ^ 8, -a 2 ^ 8, a 3 ^ 8]

end Arithmetic2.ArtinGaloisNs780
