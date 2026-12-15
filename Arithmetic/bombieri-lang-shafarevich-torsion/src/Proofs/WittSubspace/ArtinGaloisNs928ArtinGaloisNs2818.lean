import Proofs.PolynomialRings.ArtinGaloisNs928Genus
import Proofs.ArtinGalois.UniformBoundsSurjExistsPred12
import Proofs.PolynomialRings.PolynomialRingsNsPolynomialRingsEq
import Proofs.WittSubspace.PolynomialRingsNsPrimeNormIntegralEq
import Proofs.WittSubspace.ArtinGaloisNs3042FinPlaceAbs
import Proofs.MatrixLinear.ArtinGaloisNs3042AbelianHeightsNs314

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs928
open IntermediateField PolynomialRingsNs ArtinGaloisNs3042 UniformBounds GT Set NumberField Module Height
open Real (log posLog)
section IsCombinatoricsGraphIffPred16
variable {k E F : Type} [Field k] [Field E] [Algebra k E] [Field F]
def ArtinGaloisNs2818 (v : Place k E) (ζ : E) : Prop := v.nat_deg_exists_lem ζ < 0 ∧ ∀ v' : Place k E, v' ≠ v → v'.ArtinGaloisNs3068 ζ 0
variable (k) in
def ArtinGaloisFramesNs (t ω : E) (d : ℕ) : Prop := ∀ v : Place k E, v.ArtinGaloisNs3068 ω (d * min (v.nat_deg_exists_lem t) 0)
def lam (ζ : Place k E → E) (p : E → F) (w : AbsoluteValue F ℝ) (v : Place k E) : ℝ := posLog (w (p (ζ v))) / (-v.nat_deg_exists_lem (ζ v) : ℤ)
def AbelianHeightsNs252 [NumberField F] (ζ : Place k E → E) (p : E → F) (v : Place k E) : ℝ := logHeight₁ (p (ζ v)) / (-v.nat_deg_exists_lem (ζ v) : ℤ)
open Classical in
def core_arithmetic_eq_lem_236 {σ : Type} (j : E) (u : σ → E) (v : Place k E) : ℤ := -v.nat_deg_exists_lem j - if ∃ i, v.nat_deg_exists_lem (u i) ≠ 0 then 1 else 0
def IsInfPlaceFinPlaceEqPred {B σ : Type} [NumberField F] (p : E → F) (j : B → E) (u : B → σ → E) (a : InfinitePlace F → B) (b : FinitePlace F → B) : ℝ :=
  artin_galois_lt_of_sum_lem (fun w => log (norm_integral_eq_of_measurable_lem w)) (p ∘ j) (fun β i => p (u β i)) a b
variable (k E)
def MatrixLinearExpansionNs (q : ∀ (F : Type) [Field F], (E → F) → AbsoluteValue F ℝ → ℝ → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] (p : E → F) (w : AbsoluteValue F ℝ), ArtinGaloisNs1088 ℤ G p → (IsNonarchimedean w ∨ w 2 = 2) →
    q F p w C (C * (posLog (w 2) + ∑ c ∈ T, posLog (w (p (algebraMap k E c)))))
def CoreArithmeticNs2236 (q : ∀ (F : Type) [Field F] [NumberField F], (E → F) → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] [NumberField F] (p : E → F), ArtinGaloisNs1088 ℤ G p → q F p (C * (finrank ℚ F + ∑ c ∈ T, logHeight₁ (p (algebraMap k E c))))
end IsCombinatoricsGraphIffPred16
def IsPolynomialRingsEqPred1054 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], Prop) : Prop :=
  ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [MatrixLinearNs232 k E], q k E
def IsPolynomialRingsEqPred1400 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], E → Prop) : Prop := IsPolynomialRingsEqPred1054 fun k E _ _ _ => ∀ t : E, Transcendental k t → q k E t
def AbelianHeightsNs410 (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (q : ℕ → ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (R → E) → ℕ → Prop) : Prop :=
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ), IsPolynomialRingsEqPred1054 fun k E _ _ _ => ∀ p : R → E, ArtinGaloisNs1088 ℤ G p → q C k E p (∑ c ∈ T, deg_ne_lem k (p (algebraMap Ω R c)))

def IsLinIndepDegSumExistsPred : Prop := IsPolynomialRingsEqPred1400 fun k E _ _ _ t => ∀ (ω : Fin (deg_ne_lem k t) → E) (d : Fin (deg_ne_lem k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, ArtinGaloisFramesNs k t (ω j) (d j)) →
  ∀ D : Place k E →₀ ℕ, ∃ f : Fin (D.degree + deg_ne_lem k t - ∑ j, d j) → E, LinearIndependent k f ∧ ∀ i (v : Place k E), v.ArtinGaloisNs3068 (f i) (-D v)
def IsDiffContNormExistsPred : Prop := IsPolynomialRingsEqPred1054 fun k E _ _ _ => (∀ D : Place k E →₀ ℕ, (∃ f : Fin (D.degree + 1 - genus k E) → E, LinearIndependent k f ∧ ∀ i (v : Place k E), v.ArtinGaloisNs3068 (f i) (-D v)) ∧
    (∀ n (f : Fin n → E), LinearIndependent k f → (∀ i (v : Place k E), v.ArtinGaloisNs3068 (f i) (-D v)) → n ≤ D.degree + 1) ∧
    ∀ D' : Place k E →₀ ℕ, genus k E + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : Place k E, v.ArtinGaloisNs3068 f (D' v - D v)) ∧
  (∀ v : Place k E, ∃ ζ, ArtinGaloisNs2818 v ζ ∧ deg_ne_lem k ζ ≤ genus k E + 1) ∧ ∀ t : E, Transcendental k t → ∀ (ω : Fin (deg_ne_lem k t) → E) (d : Fin (deg_ne_lem k t) → ℕ),
    LinearIndependent k⟮t⟯ ω → (∀ j, ArtinGaloisFramesNs k t (ω j) (d j)) → genus k E + deg_ne_lem k t ≤ ∑ j, d j + 1
def IsArtinGaloisExistsPred504 : Prop := IsPolynomialRingsEqPred1400 fun k E _ _ _ t => ∃ (ω : Fin (deg_ne_lem k t) → E) (d : Fin (deg_ne_lem k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ (∀ j, ArtinGaloisFramesNs k t (ω j) (d j)) ∧
  ∑ j, d j + 1 ≤ genus k E + deg_ne_lem k t ∧ ∀ r f, ArtinGaloisFramesNs k t f r → ∃ c : Fin (deg_ne_lem k t) → Polynomial k, f = ∑ j, Polynomial.aeval t (c j) * ω j ∧ ∀ j, c j ≠ 0 → (c j).natDegree + d j ≤ r
def SubmoduleMatrixStruct6 : Prop := IsPolynomialRingsEqPred1400 fun k E _ _ _ t => ∀ a d, ArtinGaloisFramesNs k t a d → ∃ τ : Polynomial k, τ.natDegree ≤ d ∧ (Algebra.trace k⟮t⟯ E a : E) = Polynomial.aeval t τ
def IsCardExistsPred134 : Prop := IsPolynomialRingsEqPred1054 fun k E _ _ _ => ∀ S : Finset (Place k E), 2 * genus k E + S.card ≤ 2 → ∃ (E' : Type) (_ : Field E') (_ : Algebra k E') (_ : MatrixLinearNs232 k E')
  (φ : E →ₐ[k] E') (S' : Finset (Place k E')), artinGaloisDef_56 φ = 2 ∧ 2 * genus k E' + S'.card ≤ 2 ∧ ∀ v ∈ S, ∀ w : Place k E', (∀ u, v.ArtinGaloisNs3068 u 0 → w.ArtinGaloisNs3068 (φ u) 0) → w ∈ S'
def PolynomialRingsNs1888 : Prop := IsPolynomialRingsEqPred1054 fun k E _ _ _ => polynomial_rings_prop_of_mvpoly_poly_lem_412 k E = 2 - 2 * genus k E

def CoreArithmeticNs1416 : Prop := IsPolynomialRingsEqPred1054 fun k E _ _ _ => ∀ (Y : Finset E) (a : E), (∀ v : Place k E, (∀ y ∈ Y, v.ArtinGaloisNs3068 y 0) → v.ArtinGaloisNs3068 a 0) →
  MatrixLinearExpansionNs k E fun _ _ p w C e => posLog (w (p a)) ≤ C * ∑ y ∈ Y, posLog (w (p y)) + e
def PolynomialRingsStruct224 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (Place k E → E) → Prop) : Prop := IsPolynomialRingsEqPred1054 fun k E _ _ _ => ∀ ζ, (∀ v, ArtinGaloisNs2818 v (ζ v)) → q k E ζ
def IsCompactNormExistsPred : Prop := PolynomialRingsStruct224 fun k E _ _ _ ζ => ∀ (S : Finset (Place k E)) (Y : Finset E), (∀ f ∈ Y, f ≠ 0 ∧ ∀ v ∉ S, v.nat_deg_exists_lem f = 0) → MatrixLinearExpansionNs k E fun _ _ p w _ e =>
  (∀ f ∈ Y, p f ≠ 0 ∧ |log (w (p f)) + ∑ v ∈ S, v.nat_deg_exists_lem f * lam ζ p w v| ≤ e) ∧ ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → min (lam ζ p w v) (lam ζ p w v') ≤ e
def IsArtinGaloisLePred150 : Prop := PolynomialRingsStruct224 fun k E _ _ _ ζ => ∀ (v₀ v : Place k E) (y : E), ∀ δ > (0 : ℝ), CoreArithmeticNs2236 k E fun _ _ _ p e =>
  |AbelianHeightsNs252 ζ p v - AbelianHeightsNs252 ζ p v₀| ≤ δ * AbelianHeightsNs252 ζ p v₀ + e ∧ |logHeight₁ (p y) - deg_ne_lem k y * AbelianHeightsNs252 ζ p v₀| ≤ δ * AbelianHeightsNs252 ζ p v₀ + e
def IsSumExistsPred124 : Prop := PolynomialRingsStruct224 fun k E _ _ _ ζ => ∀ (B σ : Type) [Fintype B] [Fintype σ] (j : B → E) (u : B → σ → E) (b : Place k E → B) (S : Finset (Place k E)),
  (∀ β, j β ≠ 0 ∧ (∀ i, u β i ≠ 0) ∧ ∀ v ∉ S, v.nat_deg_exists_lem (j β) = 0 ∧ ∀ i, v.nat_deg_exists_lem (u β i) = 0) → CoreArithmeticNs2236 k E fun _ _ _ p e =>
    ∃ a b', ∑ v ∈ S, core_arithmetic_eq_lem_236 (j (b v)) (u (b v)) v * AbelianHeightsNs252 ζ p v ≤ IsInfPlaceFinPlaceEqPred p j u a b' + e
def ArtinGaloisStruct436 : Prop := ∀ (F₀ : Type) [Field F₀] [NumberField F₀] (n : ℕ) (M : ℝ), 0 < n → ∃ C : ℝ, ∀ (A : Type) [CommRing A] [Algebra F₀ A] (ω : Basis (Fin n) F₀ A) (r : Fin n → ℝ),
  (∀ i, IsIntegral ℤ (ω i) ∧ 1 ≤ r i) → Algebra.discr F₀ ω ≠ 0 → (∀ (s : F₀ →+* ℂ) i j, ‖s (Algebra.trace F₀ A (ω i * ω j))‖ ≤ M * (r i * r j)) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F₀ F) (_ : A →ₐ[F₀] F), finrank F₀ F ≤ n ∧
      n * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * ∑ i, log (r i) + C)
def IsPolynomialRingsExistsPred100 : Prop := IsPolynomialRingsEqPred1400 fun k E _ _ _ t => ∀ (G : Finset E) (T : Finset k), ∃ C b₀ : ℕ, ∀ b ≥ b₀, ∃ (F : Type) (_ : Field F) (_ : NumberField F) (p : E → F),
  ArtinGaloisNs1088 ℤ G p ∧ p t = b ∧ finrank ℚ F ≤ C ∧ (∀ c ∈ T, logHeight₁ (p (algebraMap k E c)) ≤ C) ∧
    deg_ne_lem k t * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * (genus k E + deg_ne_lem k t - 1 : ℕ) * log b + C)
def ArtinGaloisNs3102 : Prop := IsPolynomialRingsEqPred1054 fun k E _ _ _ => ∀ (B σ ι : Type) [Fintype B] [Fintype σ] [Fintype ι] (j : B → E) (u : B → σ → E) (y : ι → E) (e : ι → ℝ) (C : ℕ) (c : ℕ → ℝ)
  (G : Finset E), (∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) → (∀ (F : Type) [Field F] [NumberField F] (p : E → F), ArtinGaloisNs1088 ℤ G p → ∀ a b,
    IsInfPlaceFinPlaceEqPred p j u a b ≤ ∑ i, e i * logHeight₁ (p (y i)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|) →
  ∀ b : Place k E → B, (∑ᶠ v, core_arithmetic_eq_lem_236 (j (b v)) (u (b v)) v : ℤ) ≤ ∑ i, e i * deg_ne_lem k (y i) + 4 * C * genus k E

def IsArtinGaloisLePred52 (q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Prop) : Prop :=
  MatrixLinearStruct36 fun Ω R _ _ _ => ∀ n z D, ConvexMeasureNs240 z D → q Ω R n z D
def IsLogHeightDiscrFinrankExistsPred36 : Prop := IsArtinGaloisLePred52 fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, IsInfPlaceFinPlaceExistsPred4 D (u β) ≠ 0) → ∀ ε > (0 : ℝ),
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ) (c : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (p : R → F), ArtinGaloisNs1088 ℤ G p → ∀ a b,
    IsInfPlaceFinPlaceEqPred p (fun β => IsInfPlaceFinPlaceExistsPred4 D (u β)) u a b ≤ ε * ∑ i, (logHeight₁ (p (z i)) + ∑ β, logHeight₁ (p (u β i))) +
      C * ∑ t ∈ T, logHeight₁ (p (algebraMap Ω R t)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|
def IsSumLePred30 : Prop := MatrixLinearStruct36 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → R) (y : R), IsAlgebraic (adjoin Ω (range s)) y →
  AbelianHeightsNs410 Ω R fun C k _ _ _ _ p h => deg_ne_lem k (p y) ≤ C * (∑ i, deg_ne_lem k (p (s i)) + h)
def IsSumNeZeroPred30 : Prop := IsArtinGaloisLePred52 fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, IsInfPlaceFinPlaceExistsPred4 D (u β) ≠ 0) → ∀ ε > (0 : ℝ), AbelianHeightsNs410 Ω R fun C k E _ _ _ p h =>
  ∀ b : Place k E → B, (∑ᶠ v, core_arithmetic_eq_lem_236 (p (IsInfPlaceFinPlaceExistsPred4 D (u (b v)))) (p ∘ u (b v)) v : ℤ) ≤ ε * ∑ i, deg_ne_lem k (p (z i)) + C * (genus k E + h)
def ValStruct44 : Prop := ∀ (R E : Type) [Field R] [Field E] (G : Finset R) (p : R → E) (V : ValuationSubring E), ArtinGaloisNs1088 ℤ G p → ∃ O : ValuationSubring R,
  ∀ a ∈ Algebra.adjoin ℤ (G : Set R), ∀ a' ∈ Algebra.adjoin ℤ (G : Set R), p a' ≠ 0 → (O.valuation a ≤ O.valuation a' ↔ V.valuation (p a) ≤ V.valuation (p a'))
def IsExpMonoSuppEventuallyPred : Prop := MatrixLinearStruct36 fun Ω R _ _ _ => (∀ (A : Type) (q : A → ValuationSubring R → Prop), (∀ a, ∃ Y : Finset R, ∀ O O', (∀ y ∈ Y, y ∈ O ↔ y ∈ O') → q a O → q a O') →
    (∀ O, Over Ω O → ∃ a, q a O) → ∃ (U : Finset A) (T : Finset Ω), ∀ O, (∀ c ∈ T, algebraMap Ω R c ∈ O) → ∃ a ∈ U, q a O) ∧
  ∀ (ι : Type) [Fintype ι] (y : ι → R) (f : R), (∀ O, Over Ω O → O.valuation f ≤ valDef_34 O y) →
    ∃ T : Finset Ω, ∀ O : ValuationSubring R, O.valuation f ≤ UniformBounds.ht (fun c : T => algebraMap Ω R c) O * valDef_34 O y
def IsWittSubspaceMemPred8 : Prop := IsArtinGaloisLePred52 fun Ω R _ _ _ _ _ D => ∀ m > 0, ∀ (ι : Type) [Fintype ι] (s : ι → R) c g, ArtinGaloisNs636 D m (fun O => UniformBounds.ht s O ^ c) g →
  ∀ O, Over Ω O → (∀ i, s i ∈ O) → ArtinGaloisNs1958 D O m g 1
def IsConvexMeasureNeZeroPred (q : ∀ (Ω R ι α : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype α] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Set ι → (ι → R) → ι →
    ℕ → (α → R) → Prop) : Prop := IsArtinGaloisLePred52 fun Ω R _ _ _ n z D => ∀ (ι α : Type) [Fintype ι] [Fintype α] J x j₀, j₀ ∈ J → x j₀ ≠ 0 → ∀ m > 0, ∀ a ≠ 0, q Ω R ι α n z D J x j₀ m a
def IsValExistsPred106 : Prop := IsConvexMeasureNeZeroPred fun Ω R _ _ _ _ _ _ _ n _ D J x j₀ m a => ∀ f, Log2 D J x m a f → ∀ A > 0, ∀ O, Over Ω O → ∃ u : Fin n → R, IsInfPlaceFinPlaceExistsPred4 D u ≠ 0 ∧
  (MatrixLinearNs2764 J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation (f ^ A * x j₀) ≤ (valDef_34 O a * O.valuation (IsInfPlaceFinPlaceExistsPred4 D u) ^ m) ^ A * valDef_34 O x
def IsSumLePred2 : Prop := IsConvexMeasureNeZeroPred fun Ω R _ _ _ _ _ _ _ _ z D J x _ m a => ∀ s (f : Fin s → R), (∀ i, Log2 D J x m a (f i)) → ∀ ε > (0 : ℝ), AbelianHeightsNs410 Ω R fun C k E _ _ _ p h =>
  (PolynomialRingsNs.ht k (p ∘ f) : ℝ) ≤ m * count_2 k J (p ∘ x) + PolynomialRingsNs.ht k (p ∘ a) + ε * (PolynomialRingsNs.ht k (p ∘ x) + ∑ i, deg_ne_lem k (p (z i))) + C * (genus k E + h)
def IsWittSubspaceExistsPred244 : Prop := MatrixLinearStruct36 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → IsPolynomialRingsExistsPred52 Ω J x →
  AbelianHeightsNs410 Ω R fun C k E _ _ _ p h => PolynomialRingsNs.ht k (p ∘ x) ≤ (C * (2 * genus k E + count_2 k J (p ∘ x) - 2 + h) : ℕ)
def IsWittSubspaceIffPred6 : Prop := MatrixLinearStruct36 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ι → R), IsPolynomialRingsExistsPred52 Ω univ x ↔ GeneralType Ω R
def IsWittSubspaceEqPred1388 : Prop := IsSumLePred30 → (IsSumLePred2 → WittSubspaceNs612) ∧ (IsWittSubspaceExistsPred244 → IsSumLePred70)
def MatrixStruct62 : Prop := IsMatrixLinearEqPred912 → IsArtinGaloisExistsPred78 → IsWittSubspaceIffPred6 → IsWittSubspaceExistsPred244 → Hyperbolic
def IsMatrixLinearEqPred1916 : Prop := MvpolyPolyCoeffStruct60 → WittSubspaceNs612 → MvpolyPolyFinrankStruct
end ArtinGaloisNs928
