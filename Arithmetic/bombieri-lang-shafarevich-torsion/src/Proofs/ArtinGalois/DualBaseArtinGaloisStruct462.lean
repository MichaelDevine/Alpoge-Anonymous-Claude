module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

abbrev ArtinGaloisStruct462 : Type := AlgebraicClosure ℚ

structure ArtinGaloisDefsNs6 where
  v : Valuation ArtinGaloisStruct462 ℝ≥0
  p : ℕ
  prime : p.Prime
  lt : v p < 1

section Base
variable (L : Type) {F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

def sum_eq_lem_32 (φ : F) (x : Fin g → F) : ⋀[F]^g Ω[F⁄L] :=
  φ • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D L F (x i)

def LinearRecurrenceNs4 (x : Fin g → F) : Prop := AlgebraicIndependent L x ∧ FiniteDimensional (adjoin L (Set.range x)) F

def ConvexMeasureNs2102 (v : Valuation F ℝ≥0) (y : F) : Prop := IsIntegral L y ∧ L⟮y⟯ = ⊤ ∧
  (∀ i, v (algebraMap L F ((minpoly L y).coeff i)) ≤ 1) ∧ v (aeval y (derivative (minpoly L y))) = 1

variable {L}
def ArtinGaloisNs1820 (u : Valuation L ℝ≥0) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop :=
  ∀ P : MvPolynomial (Fin g) L, v (MvPolynomial.aeval T P) = P.support.sup fun d => u (P.coeff d)

def IsDerivCoeffExistsPred2 (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop := ∀ x, v x ≤ 1 → ∃ q : F[X],
  (∀ i, q.coeff i ∈ Subfield.closure (Set.range T) ∧ v (q.coeff i) ≤ 1) ∧ v (q.eval x) < 1 ∧
    v (q.derivative.eval x) = 1
end Base

variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ}

structure CoreArithmeticNs1794 (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0) : Prop where
  const : ∀ c, v (algebraMap ArtinGaloisStruct462 F c) = s.v c
  level : ∀ S : Finset F, ∃ (K : Subfield F) (π : ArtinGaloisStruct462), (S : Set F) ⊆ K ∧ algebraMap ArtinGaloisStruct462 F π ∈ K ∧ π ≠ 0 ∧
    s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

structure IsFrame (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  basis : LinearRecurrenceNs4 ArtinGaloisStruct462 T
  mem : ∀ i, v (T i) ≤ 1
  span : ∀ f, v f ≤ 1 → ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D ArtinGaloisStruct462 F f = ∑ i, a i • KaehlerDifferential.D ArtinGaloisStruct462 F (T i)

structure ArtinGaloisStruct134 (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  place : CoreArithmeticNs1794 s v
  frame : IsFrame v T
  matrix_linear_dvd_of_ideal_prime_lem : ArtinGaloisNs1820 s.v v T
  IsMvpolyPolyExistsPred114 : IsDerivCoeffExistsPred2 v T
  etale : ∃ y, ConvexMeasureNs2102 (adjoin ArtinGaloisStruct462 (Set.range T)) v y

def IsArtinGaloisExistsPred332 (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0) (ω : ⋀[F]^g Ω[F⁄ArtinGaloisStruct462]) (t : ℝ≥0) : Prop :=
  CoreArithmeticNs1794 s v ∧ ∃ T ψ, IsFrame v T ∧ ω = sum_eq_lem_32 ArtinGaloisStruct462 ψ T ∧ v ψ = t

def artinGaloisDef_1520 (s : ArtinGaloisDefsNs6) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨆ (v : Valuation F ℝ≥0) (t : ℝ≥0) (_ : IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t), t

def IsArtinGaloisPropPred150 {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra ArtinGaloisStruct462 F₁] [Algebra ArtinGaloisStruct462 F₂] (i₁ : F₁ →ₐ[ArtinGaloisStruct462] F)
    (i₂ : F₂ →ₐ[ArtinGaloisStruct462] F) : Prop := IsCompositum (algebraMap ArtinGaloisStruct462 F₂) (algebraMap ArtinGaloisStruct462 F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F)

def PolynomialRingsNs88 {J : Type} {E : J → Type} [∀ j, Field (E j)] [∀ j, Algebra ArtinGaloisStruct462 (E j)] (i : ∀ j, E j →ₐ[ArtinGaloisStruct462] F) :
    Prop := ∀ j (n : ℕ) (x : Fin n → E j), LinearIndependent ArtinGaloisStruct462 x →
      LinearIndependent (adjoin ArtinGaloisStruct462 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))) (i j ∘ x)

def ArtinGaloisStruct556 (P : ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F], ArtinGaloisDefsNs6 → Valuation F ℝ≥0 → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] s v, P F s v

def IsArtinGaloisPropPred102 (P : ∀ (E F : Type) [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F] [Algebra E F]
    [IsScalarTower ArtinGaloisStruct462 E F], Prop) : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F] [Algebra E F] [IsScalarTower ArtinGaloisStruct462 E F], P E F

def SchemesCurvesNs386 : Prop := ∀ (L F L' F' : Type) [Field L] [Field F] [Algebra L F] [Field L'] [Field F'] [Algebra L' F']
  [CharZero L] (a : L →+* L') (ψ : F →+* F') (g n : ℕ) (φ : Fin n → F) (x : Fin n → Fin g → F),
  ψ.comp (algebraMap L F) = (algebraMap L' F').comp a →
    (∑ j, sum_eq_lem_32 L (φ j) (x j) = 0 → ∑ j, sum_eq_lem_32 L' (ψ (φ j)) (ψ ∘ x j) = 0) ∧
    ((letI := a.toAlgebra; Algebra.IsAlgebraic L L') → (∃ T : Fin g → F, LinearRecurrenceNs4 L T) →
      ∑ j, sum_eq_lem_32 L' (ψ (φ j)) (ψ ∘ x j) = 0 → ∑ j, sum_eq_lem_32 L (φ j) (x j) = 0)

def MatrixLinearRelationsNs : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L] (g : ℕ) (T : Fin g → F),
  (∀ (φ : F) (f : Fin g → F) (a : Matrix (Fin g) (Fin g) F), (∀ i, KaehlerDifferential.D L F (f i) =
    ∑ j, a i j • KaehlerDifferential.D L F (T j)) → sum_eq_lem_32 L φ f = sum_eq_lem_32 L (φ * a.det) T) ∧
  (AlgebraicIndependent L T ↔ sum_eq_lem_32 L 1 T ≠ 0) ∧
  (LinearRecurrenceNs4 L T → (∀ ω : ⋀[F]^g Ω[F⁄L], ∃! ψ, ω = sum_eq_lem_32 L ψ T) ∧
    (∀ T' : Fin g → F, AlgebraicIndependent L T' → LinearRecurrenceNs4 L T') ∧
    ∃ D : Fin g → Derivation L F F, ∀ f, KaehlerDifferential.D L F f = ∑ j, D j f • KaehlerDifferential.D L F (T j))

def SchemesCurvesNs56 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra ArtinGaloisStruct462 (E j)]
  (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] (i : ∀ j, E j →ₐ[ArtinGaloisStruct462] F) (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (φ ψ : ∀ j, E j) (x f : ∀ j, Fin g → E j), (∀ j, LinearRecurrenceNs4 ArtinGaloisStruct462 (x j)) →
  (∀ j, sum_eq_lem_32 ArtinGaloisStruct462 (φ j) (x j) = sum_eq_lem_32 ArtinGaloisStruct462 (ψ j) (f j)) →
    sum_eq_lem_32 ArtinGaloisStruct462 (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) =
      sum_eq_lem_32 ArtinGaloisStruct462 (∏ j, i j (ψ j)) fun n => i _ (f (e n).1 (e n).2)

def CoreArithmeticNs3038 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [Algebra.IsAlgebraic E F]
  (u : Valuation E ℝ≥0), ∃ v : Valuation F ℝ≥0, ∀ x, v (algebraMap E F x) = u x

def CoreArithmeticNs1666 : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L) (b : K →+* E)
  (c : L →+* F) (ψ : E →+* F) (u : Valuation L ℝ≥0) (w : Valuation E ℝ≥0), IsCompositum a b c ψ →
  (letI := a.toAlgebra; Algebra.IsAlgebraic K L) → (∀ x, u (a x) = w (b x)) →
    ∃ v : Valuation F ℝ≥0, (∀ x, v (c x) = u x) ∧ ∀ x, v (ψ x) = w x

def ArtinGaloisNs2006 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (g : ℕ) (T : Fin g → F)
  (u : Valuation E ℝ≥0), AlgebraicIndependent E T → adjoin E (Set.range T) = ⊤ → ∃ v, ArtinGaloisNs1820 u v T

def ArtinGaloisNs320 : Prop := ∀ s : ArtinGaloisDefsNs6, CoreArithmeticNs1794 s s.v ∧
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) ∧
  (∀ t : ℝ≥0, t < 1 → ∃ c, t < s.v c ∧ s.v c < 1) ∧
  ∀ (l : ℕ) (ζ : ArtinGaloisStruct462), l.Prime → IsPrimitiveRoot ζ l → s.v (ζ - 1) ^ (l - 1) = s.v l ∧ (l ≠ s.p → s.v l = 1)

def ArtinGaloisNs2190 : Prop := IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (T : Fin g → F) s (u : Valuation E ℝ≥0)
  (v : Valuation F ℝ≥0), CoreArithmeticNs1794 s u → adjoin E (Set.range T) = ⊤ → ArtinGaloisNs1820 u v T → CoreArithmeticNs1794 s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) E, (∀ d, u (a.coeff d) ≤ 1 ∧ u (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a

def ArtinGaloisCoreNs4 : Prop := IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F),
  CoreArithmeticNs1794 s (v.comap (algebraMap E F)) → ConvexMeasureNs2102 E v y → CoreArithmeticNs1794 s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧ v (algebraMap E F (b.coeff i)) ≤ 1) ∧
      v (aeval y b) = 1 ∧ x * aeval y b = aeval y a

def ArtinGaloisNs1052 : Prop := (IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F) (g : ℕ) (T : Fin g → E),
  CoreArithmeticNs1794 s (v.comap (algebraMap E F)) → ConvexMeasureNs2102 E v y → IsFrame (v.comap (algebraMap E F)) T →
    IsFrame v (algebraMap E F ∘ T)) ∧ ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
      adjoin ArtinGaloisStruct462 (Set.range T) = ⊤ → ArtinGaloisNs1820 s.v v T → IsFrame v T

def PolynomialRingsNs944 : Prop := ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  CoreArithmeticNs1794 s v → IsFrame v T → ArtinGaloisNs1820 s.v v T

def ArtinGaloisUnitsNs : Prop := ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  LinearRecurrenceNs4 ArtinGaloisStruct462 T → ArtinGaloisNs1820 s.v v T → ∃ T' : Fin g → F, LinearRecurrenceNs4 ArtinGaloisStruct462 T' ∧ ArtinGaloisNs1820 s.v v T' ∧ IsDerivCoeffExistsPred2 v T'

def CombinatoricsGraphNs694 : Prop := ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  CoreArithmeticNs1794 s v → LinearRecurrenceNs4 ArtinGaloisStruct462 T → IsDerivCoeffExistsPred2 v T → ∃ y, ConvexMeasureNs2102 (adjoin ArtinGaloisStruct462 (Set.range T)) v y

def IsArtinGaloisExistsPred468 : Prop := ArtinGaloisStruct556 fun F _ _ s v => ∀ g : ℕ,
  (∀ T : Fin g → F, CoreArithmeticNs1794 s v → LinearRecurrenceNs4 ArtinGaloisStruct462 T → ArtinGaloisNs1820 s.v v T → ∃ T' : Fin g → F, ArtinGaloisStruct134 s v T') ∧
  ∀ (ω : ⋀[F]^g Ω[F⁄ArtinGaloisStruct462]) t, IsArtinGaloisExistsPred332 s v ω t → (∃ T ψ, ArtinGaloisStruct134 s v T ∧ ω = sum_eq_lem_32 ArtinGaloisStruct462 ψ T ∧ v ψ = t) ∧
    ∀ (f : Fin g → F) φ, (∀ i, v (f i) ≤ 1) → ω = sum_eq_lem_32 ArtinGaloisStruct462 φ f → t ≤ v φ

def PolynomialRingsNs888 : Prop := ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (S : Finset F) (c : ArtinGaloisStruct462),
  ArtinGaloisStruct134 s v T → (∀ r ∈ S, v r ≤ 1) → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation F ℝ≥0) (t : Fin g → ArtinGaloisStruct462),
    CoreArithmeticNs1794 s v' ∧ IsFrame v' (fun i => (T i - algebraMap ArtinGaloisStruct462 F (t i)) / algebraMap ArtinGaloisStruct462 F c) ∧
      ∀ r ∈ S, ∃ a, s.v a ≤ 1 ∧ v' (r - algebraMap ArtinGaloisStruct462 F a) ≤ s.v c

def ConvexMeasureNs90 : Prop := ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (f : F) (ζ : ArtinGaloisStruct462) (R : ℝ≥0),
  CoreArithmeticNs1794 s v → IsDerivCoeffExistsPred2 v T → v f = 1 → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) ^ s.p < R → ∃ h, v h = 1 ∧
    (v (f / h ^ s.p - 1) ≤ R ∨ ∃ (c : ArtinGaloisStruct462) (u : F), s.v (ζ - 1) < s.v c ∧ s.v c ≤ 1 ∧ v u ≤ 1 ∧
      f / h ^ s.p = 1 + algebraMap ArtinGaloisStruct462 F c ^ s.p * u ∧ ∀ t, 1 ≤ v (u - t ^ s.p))

def ArtinGaloisNs2296 : Prop := ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (u : F), ArtinGaloisStruct134 s v T →
  v u ≤ 1 → (∀ t, 1 ≤ v (u - t ^ s.p)) → ∃ i, IsFrame v (Function.update T i u)

def ArtinGaloisNs3076 : Prop := IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (g : ℕ) (T : Fin g → E) (i : Fin g)
  (z : F) (ζ c : ArtinGaloisStruct462) (σ : F ≃ₐ[E] F), finrank E F = s.p → CoreArithmeticNs1794 s (v.comap (algebraMap E F)) →
  IsFrame (v.comap (algebraMap E F)) T → (∀ t : E, 1 ≤ v (algebraMap E F (T i - t ^ s.p))) → IsPrimitiveRoot ζ s.p →
  s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v z = 1 → z ^ s.p = 1 + algebraMap ArtinGaloisStruct462 F c ^ s.p * algebraMap E F (T i) →
  σ z = algebraMap ArtinGaloisStruct462 F ζ * z → CoreArithmeticNs1794 s v ∧
    IsFrame v (Function.update (algebraMap E F ∘ T) i ((z - 1) / algebraMap ArtinGaloisStruct462 F c)) ∧
    ∀ x, v (σ x - x) * s.v c ≤ s.v (ζ - 1) * v x

def Lift : Prop := IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ s (l g : ℕ) (φ : E) (x : Fin g → E) (σ : F ≃ₐ[E] F) (t : ℝ≥0),
  l.Prime → finrank E F = l → σ ≠ 1 → t < artinGaloisDef_1520 s φ x → ∃ (v : Valuation F ℝ≥0) (t' ρ : ℝ≥0),
    IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap E F φ) (algebraMap E F ∘ x)) t' ∧ t * ρ ^ (l - 1) ≤ t' ∧
      s.v l ≤ ρ ^ (l - 1) ∧ (ρ = 1 ∨ ρ < 1 ∧ ∀ y, v (σ y - y) ≤ ρ * v y)

def MatrixLinearNs2070 : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra ArtinGaloisStruct462 F₁] [Algebra ArtinGaloisStruct462 F₂]
  [Algebra ArtinGaloisStruct462 F] (i₁ : F₁ →ₐ[ArtinGaloisStruct462] F) (i₂ : F₂ →ₐ[ArtinGaloisStruct462] F) s (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (g : ℕ)
  (T : Fin g → F₂), IsArtinGaloisPropPred150 i₁ i₂ → CoreArithmeticNs1794 s v₁ → ArtinGaloisStruct134 s v₂ T → ∃ v : Valuation F ℝ≥0, CoreArithmeticNs1794 s v ∧
    (∀ x, v (i₁ x) = v₁ x) ∧ (∀ x, v (i₂ x) = v₂ x) ∧ ∀ x, v x ≤ 1 →
      ∃ a ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}),
      ∃ b ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}), v b = 1 ∧ x * b = a

def IsFinrankPrimeNePred : Prop := IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ (s : ArtinGaloisDefsNs6) (l g : ℕ) (φ : E) (x : Fin g → E)
  (σ : F ≃ₐ[E] F), l.Prime → finrank E F = l → σ ≠ 1 →
    s.v l * artinGaloisDef_1520 s φ x ≤ artinGaloisDef_1520 s (algebraMap E F φ) (algebraMap E F ∘ x)

def CoreArithmeticNs2928 : Prop := IsArtinGaloisPropPred102 fun E₁ F₁ _ _ _ _ _ _ => IsArtinGaloisPropPred102 fun E₂ F₂ _ _ _ _ _ _ =>
  ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] (i₁ : F₁ →ₐ[ArtinGaloisStruct462] F) (i₂ : F₂ →ₐ[ArtinGaloisStruct462] F) (s : ArtinGaloisDefsNs6) (l g : ℕ) (φ₁ : E₁)
  (x₁ : Fin g → E₁) (φ₂ : E₂) (x₂ : Fin g → E₂) (σ₁ : F₁ ≃ₐ[E₁] F₁) (σ₂ : F₂ ≃ₐ[E₂] F₂) (σ τ : F ≃ₐ[ArtinGaloisStruct462] F) (y : F)
  (ζ : ArtinGaloisStruct462), l.Prime → finrank E₁ F₁ = l → finrank E₂ F₂ = l → IsArtinGaloisPropPred150 i₁ i₂ → (∀ a, σ (i₁ a) = i₁ (σ₁ a)) →
  (∀ a, σ (i₂ a) = i₂ a) → (∀ a, τ (i₁ a) = i₁ a) → (∀ a, τ (i₂ a) = i₂ (σ₂ a)) → y ≠ 0 → IsPrimitiveRoot ζ l →
  σ (τ y) * y = algebraMap ArtinGaloisStruct462 F ζ * (σ y * τ y) → s.v l * (artinGaloisDef_1520 s φ₁ x₁ * artinGaloisDef_1520 s φ₂ x₂) ≤
    artinGaloisDef_1520 s (algebraMap E₁ F₁ φ₁) (algebraMap E₁ F₁ ∘ x₁) * artinGaloisDef_1520 s (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)

def PolynomialRingsTowerNs : Prop := IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0) (g G : ℕ) (x : Fin g → E)
  (T : Fin G → F), LinearRecurrenceNs4 ArtinGaloisStruct462 x → LinearRecurrenceNs4 ArtinGaloisStruct462 T → ArtinGaloisNs1820 s.v v T →
    ∃ T' : Fin g → E, LinearRecurrenceNs4 ArtinGaloisStruct462 T' ∧ ArtinGaloisNs1820 s.v (v.comap (algebraMap E F)) T'

def ProdStruct12 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra ArtinGaloisStruct462 (E j)]
  (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] (i : ∀ j, E j →ₐ[ArtinGaloisStruct462] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (s : ArtinGaloisDefsNs6)
  (φ : ∀ j, E j) (x : ∀ j, Fin g → E j), (∀ j, LinearRecurrenceNs4 ArtinGaloisStruct462 (x j)) →
    artinGaloisDef_1520 s (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) ≤ ∏ j, artinGaloisDef_1520 s (φ j) (x j)

def IsContCompactNormExistsPred : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F] (s : ArtinGaloisDefsNs6) (g : ℕ) (φ : E)
  (x : Fin g → E), (∀ c : ArtinGaloisStruct462, c ≠ 0 → artinGaloisDef_1520 s (algebraMap ArtinGaloisStruct462 E c * φ) x = s.v c * artinGaloisDef_1520 s φ x) ∧
    ∀ j : E ≃ₐ[ArtinGaloisStruct462] F, artinGaloisDef_1520 s (j φ) (j ∘ x) = artinGaloisDef_1520 s φ x

end Arithmetic2.AbelianHeights.Dual
