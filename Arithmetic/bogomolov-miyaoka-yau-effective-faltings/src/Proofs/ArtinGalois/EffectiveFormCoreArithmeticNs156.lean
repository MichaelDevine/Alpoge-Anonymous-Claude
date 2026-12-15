import Proofs.ArtinGalois.EffectiveFormArtinGaloisExists
import Proofs.ArtinGalois.CoreArithmeticNs3662ContCompactNorm
import Proofs.ArtinGalois.CoreArithmeticNs3662ArtinGalois748

noncomputable section

namespace Arithmetic2.EffectiveForm

open MvPolynomial V.SchemeSetting SearchHeights Encodable Module CoreArithmeticNs3662
open scoped Classical

section
variable {k : Type} [Field k]

def CoreArithmeticNs156 (N : ℕ) (y : k) (z : ℕ → k) : Prop := ∃ M ≤ N, ∃ q : SearchProcedure, encode q ≤ N ∧ (M + 1 : ℕ) * y = q.val (computable_eq_lem_6 y⁻¹ z)

variable (r : ℕ) (x : ℕ → k)

def core_arithmetic_prop_lem_2 (i : ℕ) : k := if i < 2 * r then x i else 0

def CoreArithmeticNs1740 : Prop := (∃ i < r, x (2 * i) ≠ 0) ∧ ∃ i < r, x (2 * i + 1) ≠ 0

def MatrixLinearProductsNs (m n N : ℕ) : Prop := ∃ f ≠ (0 : k), ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * computable_eq_lem_6 1 x j = 0 ∨
  CoreArithmeticNs156 N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * computable_eq_lem_6 1 x j ^ n)) fun u =>
    if u % 2 = 0 then core_arithmetic_prop_lem_2 r x u / x (2 * i) else computable_eq_lem_6 1 (core_arithmetic_prop_lem_2 r x) (u / 2) / computable_eq_lem_6 1 x j

def IsArtinGaloisExistsPred4 (n N : ℕ) (γ : ℕ → k) (τ : k) : Prop := ∃ f ≠ (0 : k), ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨
  CoreArithmeticNs156 N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u =>
    if u % 2 = 0 then γ (u / 2) else core_arithmetic_prop_lem_2 r x u / x (2 * l + 1)

end

def artinGaloisDef_58 (L : Type) {Ω ι : Type} [Field L] [Field Ω] [Algebra L Ω] (τ : Ω) (a : ι → Ω) : ℝ :=
  integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L τ => Real.log (⨆ i, (b.1 (a i) : ℝ))

def Proj (E : List SearchProcedure) (r : ℕ) (x : ℕ → ℂ) : Prop := ∃ y : ℕ → ℂ, IsLinearRecurrenceExistsPred2 E fun i => if i < 2 * r then x i else y i

def IsArtinGaloisExistsPred426 (E : List SearchProcedure) (r n N : ℕ) : Prop := ∃ (γ : ℕ → ℂ) (p : SearchProcedure), encode p ≤ N ∧
  (∃ τ, p.val (computable_eq_lem_6 τ γ) ≠ 0) ∧ ∀ τ, p.val (computable_eq_lem_6 τ γ) ≠ 0 → ∃ x, Proj E r x ∧ CoreArithmeticNs1740 r x ∧ IsArtinGaloisExistsPred4 r x n N γ τ

def ArtinGaloisStruct86 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (τ : Ω), CoreArithmeticValuesNs L τ → p L Ω τ

structure ArtinGaloisStruct430 : Prop where
  mono {k : Type} [Field k] {N N' : ℕ} {y : k} {z} : N ≤ N' → CoreArithmeticNs156 N y z → CoreArithmeticNs156 N' y z
  map {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {N : ℕ} {y : k} {z} : CoreArithmeticNs156 N (σ y) (σ ∘ z) ↔ CoreArithmeticNs156 N y z
  ex {k : Type} [Field k] [CharZero k] (y : k) (z : ℕ → k) : IsIntegral (Algebra.adjoin ℚ (Set.range z)) y ↔
    ∃ N, CoreArithmeticNs156 N y z
  le {k : Type} [Field k] {N : ℕ} {y : k} {z} (v : AbsoluteValue k ℝ) : CoreArithmeticNs156 N y z → (∀ u, v (z u) ≤ 1) →
    v (N + 1).factorial * v y ≤ (N + 2).factorial ∧ (IsNonarchimedean v → v (N + 1).factorial * v y ≤ 1)

def IsArtinGaloisExistsPred592 : Prop := ∀ (r m : ℕ) (x : ℕ → ℂ), CoreArithmeticNs1740 r x → (∃ n N, MatrixLinearProductsNs r x m n N) ∨ ¬ArtinGaloisStruct86 fun L Ω _ _ _ τ =>
  ∀ x' : ℕ → Ω, CombinatoricsGraphNs772 (core_arithmetic_prop_lem_2 r x) x' → artinGaloisDef_58 L τ (fun i : Fin r => x' (2 * i + 1)) ≤ artinGaloisDef_58 L τ fun i : Fin r => x' (2 * i)

def IsArtinGaloisExistsPred232 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ τ => ∀ (r : ℕ) (x : ℕ → Ω), CoreArithmeticNs1740 r x →
  artinGaloisDef_58 L τ (fun i : Fin r => x (2 * i)) < artinGaloisDef_58 L τ (fun i : Fin r => x (2 * i + 1)) →
    ∃ (n N : ℕ) (γ : ℕ → L), IsArtinGaloisExistsPred4 r x n N (fun i => algebraMap L Ω (γ i)) τ

def IsArtinGaloisLtPred78 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ τ => ∀ (r n N : ℕ) (x : ℕ → Ω) (γ : ℕ → L), CoreArithmeticNs1740 r x →
  IsArtinGaloisExistsPred4 r x n N (fun i => algebraMap L Ω (γ i)) τ →
    artinGaloisDef_58 L τ (fun i : Fin r => x (2 * i)) < artinGaloisDef_58 L τ fun i : Fin r => x (2 * i + 1)

def WittSubspaceNs28 : Prop := ∀ (γ : ℕ → ℂ) (τ : ℂ), Transcendental (IntermediateField.adjoin ℚ (Set.range γ)) τ →
  ∃ L : Subfield ℂ, CoreArithmeticValuesNs L τ ∧ ∀ i, γ i ∈ L

structure WittSubspaceNs412 : Prop where
  proj : LinearRecurrenceNs10 fun (a : List SearchProcedure × ℕ) x => Proj a.1 a.2 x
  injSumDef_2 : LinearRecurrenceNs10 fun (r : ℕ) x => CoreArithmeticNs1740 r x
  pos : LinearRecurrenceNs10 fun (a : ℕ × ℕ × ℕ × ℕ) x => MatrixLinearProductsNs a.1 x a.2.1 a.2.2.1 a.2.2.2
  neg : LinearRecurrenceNs10 fun (a : List SearchProcedure × ℕ × ℕ × ℕ) z => ∃ x, Proj a.1 a.2.1 x ∧ CoreArithmeticNs1740 a.2.1 x ∧
    IsArtinGaloisExistsPred4 a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0)
  prop_fld_1304 : LinearRecurrenceNs10 fun (a : List SearchProcedure × ℕ × ℕ × ℕ) _ => IsArtinGaloisExistsPred426 a.1 a.2.1 a.2.2.1 a.2.2.2

def IsArtinGaloisExistsPred410 : Prop := ∀ (E : List SearchProcedure) (r m : ℕ) (x : ℕ → ℂ), Proj E r x → CoreArithmeticNs1740 r x →
  ∃ n N, MatrixLinearProductsNs r x m n N ∨ IsArtinGaloisExistsPred426 E r n N

def IsArtinGaloisExistsPred2 : Prop := ∃ W : ℕ → ℕ, ArtinGaloisNs2378 W ∧ ∀ (E : List SearchProcedure) (r m : ℕ), (∀ (L : Subfield ℂ) (τ : ℂ), CoreArithmeticValuesNs L τ →
  ∀ x, Proj E r x → CoreArithmeticNs1740 r x → artinGaloisDef_58 L τ (fun i : Fin r => x (2 * i + 1)) ≤ artinGaloisDef_58 L τ fun i : Fin r => x (2 * i)) →
    ∀ x, Proj E r x → CoreArithmeticNs1740 r x → ∃ n, MatrixLinearProductsNs r x m n (W (encode E + r + m))

structure ConvexMeasureNs42 (V : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : V → k
  v : AbsoluteValue k ℝ

attribute [instance] ConvexMeasureNs42.field

section
variable {P : Type} [PolynomialRingsNs10 P] (V : P → Type)

structure WittSubspaceNs1056 (φ : ∀ π (τ : ConvexMeasureNs42 (V π)), τ.k) : Prop where
  map : ∀ π (τ τ' : ConvexMeasureNs42 (V π)) (σ : τ.k →+* τ'.k), τ'.φ = σ ∘ τ.φ → φ π τ' = σ (φ π τ)
  core_arithmetic_eq_lem_20320 : PolynomialRingsNs1346 ((ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 V) fun π x => φ π ⟨ℂ, x.2, .trivial⟩

def IsArtinGaloisEqPred1292 (I : P → Type) (φ : ∀ π (τ : ConvexMeasureNs42 (V π)), I π → τ.k) : Prop :=
  FewOptimal I ∧ WittSubspaceNs1056 (fun p : Σ π, I π => V p.1) fun p τ => φ p.1 τ p.2

def CombinatoricsGraphNs4 (f : ∀ π, ConvexMeasureNs42 (V π) → ℝ) : Prop := ∃ I J S T, IsArtinGaloisEqPred1292 V I S ∧ IsArtinGaloisEqPred1292 V J T ∧ ∀ π τ, T π τ ≠ 0 ∧
  f π τ = (⨆ i, τ.v (S π τ i)) / ⨆ j, τ.v (T π τ j)

def MatrixLinearRingNs2 (f : ∀ π, ConvexMeasureNs42 (V π) → ℝ) : Prop := ∃ I J S T, ∃ n : P → ℕ, ArtinGaloisNs2378 n ∧ IsArtinGaloisEqPred1292 V I S ∧ IsArtinGaloisEqPred1292 V J T ∧ ∀ π τ,
  S π τ ≠ 0 ∧ T π τ ≠ 0 ∧ (n π + 1) * f π τ = Real.log (⨆ i, τ.v (S π τ i)) - Real.log (⨆ j, τ.v (T π τ j))

def CoreArithmeticNs198 {V κ : Type} (a : κ → V) (R : (V → ℂ) → Prop) : Prop := ∀ c, {y | R y ∧ y ∘ a = c}.Countable

end

def IsArtinGaloisPropPred106 {P : Type} [PolynomialRingsNs10 P] (J : P → Type) (p : ∀ (P' : Type) [PolynomialRingsNs10 P'] (ρ : P' → P), (∀ π, J (ρ π)) → Prop) :
    Prop := ∀ (P' : Type) [PolynomialRingsNs10 P'] (ρ : P' → P), ArtinGaloisNs2378 ρ → ∀ j, p P' ρ j

structure ArtinGaloisStruct668 : Prop where
  pull {P P' : Type} [PolynomialRingsNs10 P] [PolynomialRingsNs10 P'] {V : P → Type} {φ} {ρ : P' → P} : WittSubspaceNs1056 V φ → ArtinGaloisNs2378 ρ →
    WittSubspaceNs1056 (fun π => V (ρ π)) fun π => φ (ρ π)
  atom {P : Type} [PolynomialRingsNs10 P] {V : P → Type} (a : ∀ π, V π) : WittSubspaceNs1056 V fun π τ => τ.φ (a π)
  nat {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {n : P → ℕ} : ArtinGaloisNs2378 n → WittSubspaceNs1056 V fun π _ => n π
  zero {P : Type} [PolynomialRingsNs10 P] {V : P → Type} : WittSubspaceNs1056 V fun _ _ => 0
  one {P : Type} [PolynomialRingsNs10 P] {V : P → Type} : WittSubspaceNs1056 V fun _ _ => 1
  add {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f g} : WittSubspaceNs1056 V f → WittSubspaceNs1056 V g → WittSubspaceNs1056 V fun π τ => f π τ + g π τ
  sub {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f g} : WittSubspaceNs1056 V f → WittSubspaceNs1056 V g → WittSubspaceNs1056 V fun π τ => f π τ - g π τ
  mul {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f g} : WittSubspaceNs1056 V f → WittSubspaceNs1056 V g → WittSubspaceNs1056 V fun π τ => f π τ * g π τ
  div {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f g} : WittSubspaceNs1056 V f → WittSubspaceNs1056 V g → WittSubspaceNs1056 V fun π τ => f π τ / g π τ
  pow {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f} {n : P → ℕ} : WittSubspaceNs1056 V f → ArtinGaloisNs2378 n → WittSubspaceNs1056 V fun π τ => f π τ ^ n π
  cases {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f : ∀ π (τ : ConvexMeasureNs42 (V π)), τ.k} (p : P → Prop) :
    (WittSubspaceNs1056 (fun π : {π // p π} => V π.1) fun π => f π.1) → (WittSubspaceNs1056 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) → WittSubspaceNs1056 V f
  elim {P : Type} [PolynomialRingsNs10 P] {V I J : P → Type} {f : ∀ π (τ : ConvexMeasureNs42 (V π)), I π ⊕ J π → τ.k} (j : ∀ π, I π ⊕ J π) :
    (IsArtinGaloisPropPred106 I fun _ _ ρ i => WittSubspaceNs1056 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (IsArtinGaloisPropPred106 J fun _ _ ρ i => WittSubspaceNs1056 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → WittSubspaceNs1056 V fun π τ => f π τ (j π)
  ite {P : Type} [PolynomialRingsNs10 P] {V I : P → Type} {S f g} : IsArtinGaloisEqPred1292 V I S → WittSubspaceNs1056 V f → WittSubspaceNs1056 V g →
    WittSubspaceNs1056 V fun π τ => if S π τ = 0 then f π τ else g π τ
  prod {P : Type} [PolynomialRingsNs10 P] {V I : P → Type} [∀ π, Fintype (I π)] {S} : IsArtinGaloisEqPred1292 V I S → WittSubspaceNs1056 V fun π τ => ∏ i, S π τ i
  det {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {n : P → ℕ} {M : ∀ π (τ : ConvexMeasureNs42 (V π)), Matrix (Fin (n π)) (Fin (n π)) τ.k} :
    ArtinGaloisNs2378 n → (IsArtinGaloisPropPred106 (fun π => Fin (n π) × Fin (n π)) fun _ _ ρ j =>
      WittSubspaceNs1056 (fun π => V (ρ π)) fun π τ => M (ρ π) τ (j π).1 (j π).2) → WittSubspaceNs1056 V fun π τ => (M π τ).det

structure ArtinGaloisStruct62 : Prop where
  pull {P P' : Type} [PolynomialRingsNs10 P] [PolynomialRingsNs10 P'] {V : P → Type} {f} {ρ : P' → P} : CombinatoricsGraphNs4 V f → ArtinGaloisNs2378 ρ →
    CombinatoricsGraphNs4 (fun π => V (ρ π)) fun π => f (ρ π)
  atom {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f} : WittSubspaceNs1056 V f → CombinatoricsGraphNs4 V fun π τ => τ.v (f π τ)
  zero {P : Type} [PolynomialRingsNs10 P] {V : P → Type} : CombinatoricsGraphNs4 V fun _ _ => 0
  one {P : Type} [PolynomialRingsNs10 P] {V : P → Type} : CombinatoricsGraphNs4 V fun _ _ => 1
  mul {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f g} : CombinatoricsGraphNs4 V f → CombinatoricsGraphNs4 V g → CombinatoricsGraphNs4 V fun π τ => f π τ * g π τ
  inv {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f} : CombinatoricsGraphNs4 V f → CombinatoricsGraphNs4 V fun π τ => (f π τ)⁻¹
  pow {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f} {n : P → ℕ} : CombinatoricsGraphNs4 V f → ArtinGaloisNs2378 n → CombinatoricsGraphNs4 V fun π τ => f π τ ^ n π
  max {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f g} : CombinatoricsGraphNs4 V f → CombinatoricsGraphNs4 V g → CombinatoricsGraphNs4 V fun π τ => max (f π τ) (g π τ)
  elim {P : Type} [PolynomialRingsNs10 P] {V I J : P → Type} {f : ∀ π, ConvexMeasureNs42 (V π) → I π ⊕ J π → ℝ} (j : ∀ π, I π ⊕ J π) :
    (IsArtinGaloisPropPred106 I fun _ _ ρ i => CombinatoricsGraphNs4 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (IsArtinGaloisPropPred106 J fun _ _ ρ i => CombinatoricsGraphNs4 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → CombinatoricsGraphNs4 V fun π τ => f π τ (j π)
  many {P : Type} [PolynomialRingsNs10 P] {V I : P → Type} {f : ∀ π, ConvexMeasureNs42 (V π) → I π → ℝ} : FewOptimal I →
    (IsArtinGaloisPropPred106 I fun _ _ ρ i => CombinatoricsGraphNs4 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → (CombinatoricsGraphNs4 V fun π τ => ⨆ i, f π τ i) ∧
      (CombinatoricsGraphNs4 V fun π τ => ⨅ i, f π τ i) ∧ ∀ s : ∀ π, Finset (I π), CombinatoricsGraphNs4 V fun π τ => ∏ i ∈ s π, f π τ i

structure LogStruct36 : Prop where
  pull {P P' : Type} [PolynomialRingsNs10 P] [PolynomialRingsNs10 P'] {V : P → Type} {f} {ρ : P' → P} : MatrixLinearRingNs2 V f → ArtinGaloisNs2378 ρ →
    MatrixLinearRingNs2 (fun π => V (ρ π)) fun π => f (ρ π)
  log {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f} : CombinatoricsGraphNs4 V f → MatrixLinearRingNs2 V fun π τ => Real.log (f π τ)
  zero {P : Type} [PolynomialRingsNs10 P] {V : P → Type} : MatrixLinearRingNs2 V fun _ _ => 0
  add {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f g} : MatrixLinearRingNs2 V f → MatrixLinearRingNs2 V g → MatrixLinearRingNs2 V fun π τ => f π τ + g π τ
  sub {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f g} : MatrixLinearRingNs2 V f → MatrixLinearRingNs2 V g → MatrixLinearRingNs2 V fun π τ => f π τ - g π τ
  neg {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f} : MatrixLinearRingNs2 V f → MatrixLinearRingNs2 V fun π τ => -f π τ
  smul {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f} {c : P → ℝ} (n : P → ℕ) : MatrixLinearRingNs2 V f → ArtinGaloisNs2378 c → ArtinGaloisNs2378 n →
    (∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) → MatrixLinearRingNs2 V fun π τ => c π * f π τ
  max {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f g} : MatrixLinearRingNs2 V f → MatrixLinearRingNs2 V g → MatrixLinearRingNs2 V fun π τ => max (f π τ) (g π τ)
  min {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {f g} : MatrixLinearRingNs2 V f → MatrixLinearRingNs2 V g → MatrixLinearRingNs2 V fun π τ => min (f π τ) (g π τ)
  inf {P : Type} [PolynomialRingsNs10 P] {V I : P → Type} {f : ∀ π, ConvexMeasureNs42 (V π) → I π → ℝ} : FewOptimal I →
    (IsArtinGaloisPropPred106 I fun _ _ ρ i => MatrixLinearRingNs2 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → MatrixLinearRingNs2 V fun π τ => ⨅ i, f π τ i

def IsArtinGaloisEqPred204 : Prop := PolynomialRingsNs54 → IsTendstoCoeffNormIffPred → ArtinGaloisStruct430
def IsArtinGaloisEqPred340 : Prop := LinearRecurrenceNs64 → DegStruct10 → ArtinGaloisStruct430 → IsArtinGaloisExistsPred232
def IsArtinGaloisEqPred888 : Prop := LinearRecurrenceNs64 → DegStruct10 → ArtinGaloisStruct430 → IsArtinGaloisLtPred78
def IsCoreArithmeticEqPred2348 : Prop := WittSubspaceNs28
def IsArtinGaloisEqPred1832 : Prop := PolynomialRingsNs54 → MvpolyPolyFinrankStruct → WittSubspaceNs412
def IsArtinGaloisEqPred1514 : Prop := PolynomialRingsNs54 → IsConvexMeasureIffPred20 → CoreArithmeticNs12 → ArtinGaloisStruct430 → IsArtinGaloisExistsPred592 → IsArtinGaloisExistsPred232 → WittSubspaceNs412 → IsArtinGaloisExistsPred410
def IsArtinGaloisEqPred384 : Prop := PolynomialRingsNs54 → IsConvexMeasureIffPred20 → IsTendstoCoeffNormIffPred → MvpolyPolyFinrankStruct → ArtinGaloisNs50 → ArtinGaloisStruct430 → IsArtinGaloisLtPred78 → WittSubspaceNs28 → WittSubspaceNs412 →
  IsArtinGaloisExistsPred410 → IsArtinGaloisExistsPred2
def IsArtinGaloisEqPred1930 : Prop := ArtinGaloisStruct68 → ArtinGaloisStruct208 → ArtinGaloisStruct668
def IsArtinGaloisEqPred914 : Prop := ArtinGaloisStruct668 → ArtinGaloisStruct62
def IsArtinGaloisEqPred1118 : Prop := ArtinGaloisStruct668 → ArtinGaloisStruct62 → LogStruct36

end Arithmetic2.EffectiveForm
