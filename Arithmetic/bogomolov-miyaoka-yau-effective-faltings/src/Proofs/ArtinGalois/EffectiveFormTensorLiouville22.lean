import Proofs.MatrixLinear.EffectiveFormCoreArithmeticNs3454
import Proofs.PolynomialRings.EffectiveFormPolynomialRingsLePart3
import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.ArtinGalois.Data2WittSubspaceLe
import Proofs.CoreArithmetic.MatrixLinearNs28MatrixLinearNs1254

noncomputable section

set_option linter.unusedVariables false

namespace Arithmetic2.EffectiveForm

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48
open Parshin.LinearRecurrenceNs8 (detProdDef coreArithmeticDef_98 val_lt_lem_294)
open scoped Classical

structure tensorLiouvilleDef_22 : Prop where
  defs : ArtinGaloisStruct68
  core_arithmetic_eq_lem_20320 : ArtinGaloisStruct208
  val_fld_6124 : IsNcardAbsExistsPred48
  mvpolyPolyDef_1002 : IsMatrixLinearEqPred566
  form : IsMatrixLinearEqPred118
  CombinatoricsGraphNs350 : IsMvpolyPolyTotDegExistsPred34
  matrix_linear_eq_of_mvpoly_poly_lem_274 : IrredMvpolyPolyStruct
  fn : MatrixLinearStruct66
  pl : MatrixLinearStruct16
  cur : MvpolyPolyStruct160
  alg : ArtinGaloisStruct668
  mon : ArtinGaloisStruct62
  trop : LogStruct36
  height : IsArtinGaloisEventuallyPred18
  clear : IsMvpolyPolyLogHeightExistsPred
  transfer : HeightTransfer

structure CoreArithmeticNs14 : Prop where
  matrix_linear_eq_lem_7804 : ArtinGaloisNs206
  mvpoly_poly_exists_lem_94 : IsCoreArithmeticEqPred2592
  val : Val.CoreArithmeticNs134
  place : WittSubspaceNs2.WittSubspaceNs188
  term : LinearRecurrenceNs8.CoreArithmeticNs134
  MatrixLinearNs2798 : CoreArithmeticNs48.CoreArithmeticNs134

instance : PolynomialRingsNs10 WittSubspaceNs8 := ⟨fun S => S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁⟩

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def ArtinGaloisNs80 {n : ℕ} (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) : Prop :=
  a ≠ 0 ∧ ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) = 0

def IsArtinGaloisExistsPred486 (N : ℕ) (X : Frame k K) {s : ℕ} (b : Fin s → k) : Prop :=
  ∀ i, (∃ n ≤ N, b i = (n : ℕ)) ∨ ∃ y : Place k K, y.suppSumProdDef 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

end

abbrev ArtinGaloisNs2320 (g n₀ n₁ : ℕ) : Type := Σ w : convex_measure_le_of_zmod_lem n₀ n₁, Fin (dim g w)

structure ArtinGaloisStruct368 (Γ : ComplexAnalyticNs64) (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (X : ∀ π x, Frame ℂ (C π x).K) (s : Γ.P → ℕ)
    (b : ∀ π, Γ.X π → Fin (s π) → ℂ) : Prop where
  cur : ConvexMeasureNs1422 Γ C
  x : ArtinGaloisNs1644 Γ C fun π x => (X π x).x
  card : ArtinGaloisNs2378 s
  matrix_linear_nonempty_lem_12 : PolynomialRingsNs1110 Γ (fun π => Fin (s π)) b

structure IsWittSubspaceExistsPred86 : Prop where
  model {Γ : ComplexAnalyticNs64} {C} {n : Γ.P → ℕ} {a} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 n → PolynomialRingsNs1110 Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a →
    PolynomialRingsNs30 Γ fun π x => ArtinGaloisNs80 (a π x) (C π x).z
  branch {Γ C X s b} : ArtinGaloisStruct368 Γ C X s b → PolynomialRingsNs30 Γ fun π x => MatrixLinearNs118 (X π x) (b π x)
  exact {Γ : ComplexAnalyticNs64} {C X s b} {N : Γ.P → ℕ} : ArtinGaloisStruct368 Γ C X s b → ArtinGaloisNs2378 N → PolynomialRingsNs30 Γ fun π x => IsArtinGaloisExistsPred486 (N π) (X π x) (b π x)
  measurableDef_6 {Γ : ComplexAnalyticNs64} {C X s b} {L M : Γ.P → ℕ} {Q} : ArtinGaloisStruct368 Γ C X s b → ArtinGaloisNs2378 L → ArtinGaloisNs2378 M →
    ArtinGaloisNs3060 Γ C (fun π => Fin (M π)) Q → PolynomialRingsNs30 Γ fun π x => Set.range (Q π x) = measurableDef_6 (X π x) (b π x) (L π)
  coreArithmeticDef_826 {Γ : ComplexAnalyticNs64} {C X s b} {w L : Γ.P → ℕ} : ArtinGaloisStruct368 Γ C X s b → ArtinGaloisNs2378 L →
    PolynomialRingsNs30 Γ fun π x => ConvexMeasureNs1206 (X π x) (s π) (w π) (L π)
  basis {Γ : ComplexAnalyticNs64} {C X s b} {w r : Γ.P → ℕ} {f} : ArtinGaloisStruct368 Γ C X s b → ArtinGaloisNs2378 w → ArtinGaloisNs2378 r →
    ArtinGaloisNs2468 Γ C (fun π => Fin (r π)) f → PolynomialRingsNs30 Γ fun π x => LinearRecurrenceNs4 (X π x) (w π) (f π x)
  pair {Γ : ComplexAnalyticNs64} {C X s b u φ} : ArtinGaloisStruct368 Γ C X s b → PolynomialRingsNs1110 Γ (fun π => Fin (s π)) u → ArtinGaloisNs1644 Γ C φ →
    (∀ π x, MatrixLinearNs118 (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) → PolynomialRingsNs1346 Γ fun π x => mvpoly_poly_eq_lem_28 (X π x) (b π x) (u π x) (φ π x)
  fixed {Γ : ComplexAnalyticNs64} {C X s b} {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} :
    ArtinGaloisStruct368 Γ C X s b → ArtinGaloisNs2378 g → ArtinGaloisNs2378 n₀ → ArtinGaloisNs2378 n₁ → ArtinGaloisNs2378 N →
    (ArtinGaloisNs2468 Γ C (fun π => ArtinGaloisNs2320 (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) →
      PolynomialRingsNs30 Γ fun π x => ArtinGaloisNs22 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x)
  artin_galois_prop_lem_2728 {Γ : ComplexAnalyticNs64} {C} {s g n₀ n₁ N : Γ.P → ℕ} {b : ∀ π, Γ.X π → Fin (s π) → ℂ}
    {R : ∀ π x, Frame ℂ (C π x).K → (ArtinGaloisNs2320 (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 s →
    PolynomialRingsNs1110 Γ (fun π => Fin (s π)) b → ArtinGaloisNs2378 g → ArtinGaloisNs2378 n₀ → ArtinGaloisNs2378 n₁ → ArtinGaloisNs2378 N → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.sumDef_12 C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.sumDef_12 C π x).K),
      (ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) fun π x => (X π x).x) → (ArtinGaloisNs2468 Γ' (ρ.sumDef_12 C)
        (fun π => ArtinGaloisNs2320 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, ArtinGaloisNs22 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.sumDef_12 C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → PolynomialRingsNs30 Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) →
      PolynomialRingsNs30 Γ fun π x => ∃ X e, ArtinGaloisNs22 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
        R π x X fun j => e j.1 j.2
  artin_galois_eq_of_mvpoly_poly_lem_104 {Γ : ComplexAnalyticNs64} {s r n' a : Γ.P → ℕ} {b} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) : ArtinGaloisNs2378 s → ArtinGaloisNs2378 r → ArtinGaloisNs2378 n' → ArtinGaloisNs2378 a →
    (∀ π j, linear_recurrence_exists_of_abs_lem (p π j) ≤ a π) → PolynomialRingsNs1110 Γ (fun π => Fin (s π)) b →
    (PolynomialRingsNs1110 Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) → PolynomialRingsNs30 Γ fun π x => IsMvpolyPolyLinIndepIffPred4 (p π) (b π x) (u π x)

def ArtinGaloisNs68 : Prop := CoreArithmeticNs3454 fun k K _ _ _ => ∀ (z : Fin 2 → K) (g n₀ n₁ N s : ℕ),
  {X : Frame k K | ∃ (j : Fin 2) (l l' : ℕ), X.x = l' + (z j - l)⁻¹}.Countable ∧ ∀ X : Frame k K,
    {b : Fin s → k | IsArtinGaloisExistsPred486 N X b}.Countable ∧ ∀ b : Fin s → k, {f : ArtinGaloisNs2320 g n₀ n₁ → K |
      ∃ e, ArtinGaloisNs22 g n₀ n₁ N N z X b e ∧ f = fun j => e j.1 j.2}.Countable

def ArtinGaloisNs3138 : Prop := ∃ c : ℕ × ℕ × ℕ → ℕ, ArtinGaloisNs2378 c ∧ ∀ (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K]
  (z : Fin 2 → K) (G : MvPolynomial (Fin 2) ArtinGaloisStruct462) (g n n₀ n₁ N : ℕ), SmoothCurve.MatrixLinearNs1476 n z G → genus ArtinGaloisStruct462 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → c (n, n₀, n₁) ≤ N → ∃ (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462)
    (e : ∀ w, Fin (dim g w) → K), IsArtinGaloisExistsPred486 N X b ∧ ArtinGaloisNs22 g n₀ n₁ N N z X b e

def IsArtinGaloisExistsPred494 : Prop := Val.IsArtinGaloisPropPred94 fun k K _ _ _ X s b => ∀ L, ∃ M ≤ s * s * (L + 1) * deg_ne_lem X,
  ∃ Q : Fin M → Place k K, Set.range Q = measurableDef_6 X b L

def Lift : Prop := ∀ (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (z : Fin 2 → K) (X : Frame ArtinGaloisStruct462 K),
  adjoin ArtinGaloisStruct462 (Set.range z) = ⊤ → ∃ (σ : ArtinGaloisStruct462 →+* ℂ) (C : ArtinGaloisNs1732) (j : K →+* C.K) (X' : Frame ℂ C.K)
    (sp : Place ArtinGaloisStruct462 K → Place ℂ C.K), C.z = j ∘ z ∧ X'.x = j X.x ∧
    MatrixLinearNs2860 (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) ∧
    PolynomialRingsNs660 (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) (fun _ => sp) ∧
    (∀ (n : ℕ) (a : Fin (n + 1) × Fin (n + 1) → ArtinGaloisStruct462), ArtinGaloisNs80 a z → ArtinGaloisNs80 (σ ∘ a) C.z ∧ C.PolynomialRingsLemmasNs (2 * n)) ∧
    ∀ (N s : ℕ) (b : Fin s → ArtinGaloisStruct462), IsArtinGaloisExistsPred486 N X b → IsArtinGaloisExistsPred486 N X' (σ ∘ b)

def MatrixStruct60 : Prop := ∀ (P : Type) [PolynomialRingsNs10 P] (V J : P → Type) (r : P → ℕ)
  (A : ∀ π (τ : ConvexMeasureNs42 (V π)), Matrix (Fin (r π)) (J π) τ.k) (ω : ∀ π, ConvexMeasureNs42 (V π) → J π → ℝ), ArtinGaloisNs2378 r → FewOptimal J →
  (IsArtinGaloisPropPred106 (fun π => Fin (r π) × J π) fun _ _ ρ j => WittSubspaceNs1056 (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) →
  (IsArtinGaloisPropPred106 J fun _ _ ρ j => CombinatoricsGraphNs4 (fun π => V (ρ π)) fun π τ => ω (ρ π) τ (j π)) →
    (CombinatoricsGraphNs4 V fun π τ => detProdDef τ.v (A π τ) (ω π τ)) ∧ (CombinatoricsGraphNs4 V fun π τ => coreArithmeticDef_98 τ.v (A π τ) (ω π τ)) ∧
      ∀ p : ∀ π (τ : ConvexMeasureNs42 (V π)), Fin (r π) → τ.k, IsArtinGaloisEqPred1292 V (fun π => Fin (r π)) p →
        CombinatoricsGraphNs4 V fun π τ => val_lt_lem_294 τ.v (A π τ) (ω π τ) (p π τ)

def ArtinGaloisStruct188 : Prop := ∀ (P : Type) [PolynomialRingsNs10 P] (V : P → Type) (s M w : P → ℕ) (b : ∀ π, Fin (s π) → V π)
  (ξ : ∀ π, Fin (M π) → V π) (j : ∀ π, Fin (M π)), ArtinGaloisNs2378 s → ArtinGaloisNs2378 w →
    CombinatoricsGraphNs4 V fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π) (j π)

def ArtinGaloisStruct24 : Prop := ∀ (P : Type) [PolynomialRingsNs10 P] (V : P → Type) (S : P → WittSubspaceNs8) (z : ∀ π, CombinatoricsGraphNs (V π) (S π)) (J : P → ℕ),
  ArtinGaloisNs2378 S → ArtinGaloisNs2378 J → MatrixLinearRingNs2 V fun π τ => ((z π).map τ.φ).artinGaloisDef_1260 (J π) τ.v

def ArtinGaloisStruct646 : Prop := ∀ (P : Type) [PolynomialRingsNs10 P] (V : P → Type) (g s M : P → ℕ)
  (z : ∀ π, AbelianHeightsNs112.MatrixLinearNs28.AbelianHeightsNs136 (V π) (g π) (s π) (M π)), ArtinGaloisNs2378 g → ArtinGaloisNs2378 s → ArtinGaloisNs2378 M →
    (MatrixLinearRingNs2 V fun π τ => ((z π).map τ.φ).logDef_28 τ.v) ∧ (MatrixLinearRingNs2 V fun π τ => ((z π).map τ.φ).logDef_44 τ.v) ∧
      MatrixLinearRingNs2 V fun π τ => ((z π).map τ.φ).IsArtinGaloisLtPred2 τ.v

def IsArtinGaloisEqPred1578 : Prop := CoreArithmeticNs14 → tensorLiouvilleDef_22 → IsWittSubspaceExistsPred86
def IsCoreArithmeticEqPred48 : Prop := CoreArithmeticNs14 → tensorLiouvilleDef_22 → ArtinGaloisNs68
def IsArtinGaloisEqPred1400 : Prop := CoreArithmeticNs14 → tensorLiouvilleDef_22 → IsWittSubspaceExistsPred86 → Lift → ArtinGaloisNs3138
def IsArtinGaloisEqPred106 : Prop := CoreArithmeticNs14 → tensorLiouvilleDef_22 → IsArtinGaloisExistsPred494
def ArtinGaloisNs1700 : Prop := CoreArithmeticNs14 → Lift
def IsArtinGaloisEqPred1502 : Prop := ArtinGaloisStruct668 → ArtinGaloisStruct62 → MatrixStruct60 ∧ ArtinGaloisStruct188
def IsArtinGaloisEqPred878 : Prop := ArtinGaloisStruct668 → ArtinGaloisStruct62 → LogStruct36 → MatrixStruct60 → ArtinGaloisStruct188 → ArtinGaloisStruct24
def IsArtinGaloisEqPred996 : Prop := ArtinGaloisStruct668 → ArtinGaloisStruct62 → LogStruct36 → MatrixStruct60 → ArtinGaloisStruct188 → ArtinGaloisStruct646
def IsArtinGaloisEqPred168 : Prop := CoreArithmeticNs14 → tensorLiouvilleDef_22 → IsWittSubspaceExistsPred86 → ArtinGaloisNs68 → ArtinGaloisNs3138 → IsArtinGaloisExistsPred494 → Lift → MatrixStruct60 → ArtinGaloisStruct188 → Data2.ArtinGaloisNs370
def IsArtinGaloisEqPred1612 : Prop := CoreArithmeticNs14 → tensorLiouvilleDef_22 → IsCoreArithmeticEqPred1098 → IsCoreArithmeticEqZeroPred14 → IsWittSubspaceExistsPred86 → ArtinGaloisNs68 → IsArtinGaloisExistsPred494 → Lift → ArtinGaloisStruct24 →
  Data2.ArtinGaloisNs1314.ArtinGaloisNs2430
def IsArtinGaloisEqPred1816 : Prop := CoreArithmeticNs14 → tensorLiouvilleDef_22 → IsArtinGaloisLtPred68 → AbelianHeightsNs112.IsMatrixLinearLePred128 → AbelianHeightsNs112.MatrixLinearNs758 → AbelianHeightsNs112.WittSubspaceNs16 → IsWittSubspaceExistsPred86 → ArtinGaloisNs68 → IsArtinGaloisExistsPred494 → Lift →
  ArtinGaloisStruct646 → Data2.ArtinGaloisNs370 → AbelianHeightsNs112.ArtinGaloisNs482

end Arithmetic2.EffectiveForm
