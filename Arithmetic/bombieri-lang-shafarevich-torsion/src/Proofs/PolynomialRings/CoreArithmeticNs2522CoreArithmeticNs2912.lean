import Proofs.ArtinGalois.CoreArithmeticNs2522FinrankNeZero
import Proofs.MatrixLinear.CoreArithmeticNs2522InjEq320

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 NumberField MvPolynomial

def CoreArithmeticNs2912 (ζ : AlgebraicNumbers) {g N M s : ℕ} (w : MatrixLinearNs1568 (Fin g) s → MatrixLinearNs1568 (Fin g) N → AlgebraicNumbers) : Prop := ∃ (e : AlgebraicNumbers →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = ex (1 / M ^ 2) ∧ MatrixLinearNs1282 Ω ∧ κ ≠ 0 ∧ ∀ l b, core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (PolynomialRingsNs1402.up l)) b = κ * e (w l b)

abbrev PolynomialRingsStruct432 (g k : ℕ) : Type := MatrixLinearNs1568 (Fin g) (16 * k * artinGaloisDef_112 g k)

def polynomialRingsDef_400 (g q d : ℕ) : ℕ := wittSubspaceDef_174 g (16 * q) * d + 8 * d + d * d + 1

namespace ArtinGaloisNs2698
variable {g k m m' : ℕ} (c : ArtinGaloisNs2698 g k m) (c' : ArtinGaloisNs2698 g k m')

structure ConvexMeasureNs1206 (ζ : AlgebraicNumbers) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, PolynomialRingsNs1402.up a = q • t) → a ∈ c.classes
  table : CoreArithmeticNs2912 ζ (M := artinGaloisDef_112 g k) c.table

def PolynomialRingsNs640 (q d : ℕ) (S : Set (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k)) : Prop :=
  (∀ l, (∃ t, PolynomialRingsNs1402.up l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → AlgebraicNumbers,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t, c.value (μ t) p.1) * c'.value i p.2

def CoreArithmeticNs3616 (s : RingAut AlgebraicNumbers) (l l' : PolynomialRingsStruct432 g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure PolynomialRingsNs114 (K : AlgClosureLoc10) (q d : ℕ) (S : Set (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k)) : Prop where
  zero : ∃ p ∈ S, PolynomialRingsNs1402.up p.1 = 0 ∧ PolynomialRingsNs1402.up p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S, (∃ t, PolynomialRingsNs1402.up p'.1 = 2 • (PolynomialRingsNs1402.up p.1 + (8 * k * artinGaloisDef_112 g k) • t)) ∧
    ∃ t, PolynomialRingsNs1402.up p'.2 = 2 • (PolynomialRingsNs1402.up p.2 + (8 * k * artinGaloisDef_112 g k) • t)
  schemes_curves_eq_lem_248 : ∀ s : CoreArithmeticNs92 K, ∀ p ∈ S, ∃ p' ∈ S, c.CoreArithmeticNs3616 s.1 p.1 p'.1 ∧ c'.CoreArithmeticNs3616 s.1 p.2 p'.2
  forward : c.PolynomialRingsNs640 c' q d S
  backward : c'.PolynomialRingsNs640 c q d (Prod.swap ⁻¹' S)

def CoreArithmeticStruct220 (K : AlgClosureLoc10) (q d : ℕ) : Prop := ∃ S, c.PolynomialRingsNs114 c' K q d S

end ArtinGaloisNs2698

def IsPolynomialRingsEqPred1208 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] n n' g k m m' q d ζ (c : ArtinGaloisNs2698 g k m)
  (c' : ArtinGaloisNs2698 g k m') (A B : SchemesCurvesNs602 K), c.CoreArithmeticModelNs K n → c'.CoreArithmeticModelNs K n' → c.ConvexMeasureNs1206 ζ q (polynomialRingsDef_400 g q d) →
    c'.ConvexMeasureNs1206 ζ q (polynomialRingsDef_400 g q d) → c.ArtinGaloisNs138 A → c'.ArtinGaloisNs138 B → c.CoreArithmeticStruct220 c' K q d → Isomorphic A B

variable (β : ℕ → ℕ)

def CoreArithmeticNs1606 (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, IsDiscrFinrankMatrixLePred (β n) n fun {K A e g} F =>
  ∀ (B : SchemesCurvesNs602 K) (F' : SchemesCurvesNs684 B e g) χ E E', MatrixLinearNs316 χ → MatrixLinearNs780 F.complex E k.factorial →
    MatrixLinearNs780 F'.complex E' k.factorial → (∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E) →
    (∀ s, MatrixLinearNs1224 (F'.law s) (χ s) E' E') → Isomorphic A B → ∃ a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, IsUnit a ∧
      CombinatoricsGraphNs14 F.complex F'.complex a ∧ (∀ s, MatrixLinearNs944 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def IsDiscrFinrankLePred2 (D : ℕ → ℕ → ℕ) : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] n r r' g k m m' q R ζ (c : ArtinGaloisNs2698 g k m)
  (c' : ArtinGaloisNs2698 g k m') (A B : SchemesCurvesNs602 K), Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → g ≤ β n →
    IsArtinGaloisLePred30 (β n) n A → c.CoreArithmeticModelNs K r → c'.CoreArithmeticModelNs K r' → c.ConvexMeasureNs1206 ζ q R → c'.ConvexMeasureNs1206 ζ q R → c.ArtinGaloisNs138 A → c'.ArtinGaloisNs138 B →
      Isomorphic A B → c.CoreArithmeticStruct220 c' K q (D n q)

def IsDiscrFinrankExistsPred4 (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] n (A : SchemesCurvesNs602 K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → IsArtinGaloisLePred30 (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * artinGaloisDef_112 (dim A) k ^ 2) →
      ∃ m, ∃ c : ArtinGaloisNs2698 (dim A) k m, c.CoreArithmeticModelNs K n ∧ c.ConvexMeasurePermNs (H n k) ∧ c.ArtinGaloisNs138 A ∧ c.ConvexMeasureNs1206 ζ (q n) R

structure PolynomialRingsNs254 (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : CombinatoricsGraphNs30 g q C ⊥
  ψ : Fin m → V (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  matrix_linear_eq_of_submodule_lem_32 : cover.SchemesCurvesNs554 ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace PolynomialRingsNs254
variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  (Y : PolynomialRingsNs254 g q m C Γ) (Y' : PolynomialRingsNs254 g q m' C' Γ)

def mvpolyPolyDef_1202 (a : V (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def PolynomialRingsNs412 (e : AlgebraicNumbers →+* ℂ) (c : ArtinGaloisNs2698 g k m) : Prop :=
  ∀ i l, Y.ψ i (core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (PolynomialRingsNs1402.up l)) = e (c.value i l)

structure PolynomialRingsNs2152 (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, convex_measure_exists_lem_240 Y'.cover.Ω (U a) = T *ᵥ convex_measure_exists_lem_240 Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 → Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def IsArtinGaloisExistsPred326 (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.mvpolyPolyDef_1202 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i, eval (Y.mvpolyPolyDef_1202 a) (G i) = c * Y'.mvpolyPolyDef_1202 a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.mvpolyPolyDef_1202 a) Q = 0) → ∀ a, eval (Y.mvpolyPolyDef_1202 a) Q = 0

structure MatrixLinearNs506 (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  schemes_curves_eq_lem_248 : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (polynomialRingsDef_400 g q d) (Prod.fst '' S)
  prop_fld_2166 : ∃ G, Y.IsArtinGaloisExistsPred326 Y' d S G

def matrix_linear_prop_lem_2 (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (C × C') := Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end PolynomialRingsNs254

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g q m : ℕ} (F : SchemesCurvesNs684 A e g)

def SchemesCurvesNs684.SchemesCurvesNs554 (Y : PolynomialRingsNs254 g q m (ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) (ConvexMeasureConeNs2 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, Y.cover.map a = F.exp (N *ᵥ convex_measure_exists_lem_240 Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).artinGaloisDef_16 = CategoryTheory.CategoryStruct.comp (specMap (σ.1 : ℂ →+* ℂ)) P.artinGaloisDef_16

structure SchemesCurvesNs684.IsForm (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (ConvexMeasureNs60 g → ℝ) ≃ₗ[ℝ] V (Fin g))
    (E : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ convex_measure_exists_lem_240 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : ConvexMeasureNs60 g → ℤ, ∃ l, T (fun i => x i) = polynomial_rings_ne_zero_of_matrix_abs_lem l
  form : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end CoreArithmeticNs2522
