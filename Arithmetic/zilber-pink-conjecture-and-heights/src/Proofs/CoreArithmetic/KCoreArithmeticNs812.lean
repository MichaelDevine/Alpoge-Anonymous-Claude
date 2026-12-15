import Mathlib
import Proofs.CoreArithmetic.MatrixLinearNs610AbsLe1250

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

structure CoreArithmeticNs812 (X : Type) where
  U : Set X
  G : Set (X → ℝ)

inductive MatrixLinearNs2040 {X : Type} (C : CoreArithmeticNs812 X) : ℕ → (X → ℝ) → Prop
  | const (c : ℝ) : MatrixLinearNs2040 C 0 (fun _ => c)
  | gen {g : X → ℝ} : g ∈ C.G → MatrixLinearNs2040 C 1 g
  | add {d : ℕ} {f g : X → ℝ} : MatrixLinearNs2040 C d f → MatrixLinearNs2040 C d g → MatrixLinearNs2040 C d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : X → ℝ} : MatrixLinearNs2040 C d f → MatrixLinearNs2040 C e g → MatrixLinearNs2040 C (d + e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : X → ℝ} : d ≤ e → MatrixLinearNs2040 C d f → MatrixLinearNs2040 C e f
  | congr {d : ℕ} {f g : X → ℝ} : (∀ x ∈ C.U, g x = f x) → MatrixLinearNs2040 C d f → MatrixLinearNs2040 C d g

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def IsCoreArithmeticEqPred2632 {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (C : CoreArithmeticNs812 X) (d : ℕ) (F : X → V) : Prop :=
  ∀ l : V →L[ℝ] ℝ, MatrixLinearNs2040 C d (fun x => l (F x))
def CoreArithmeticNs1006 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X) (F : X → V) (x : X) : Prop :=
  x ∈ U ∧ F x = 0 ∧ Function.Bijective (fderiv ℝ F x)
def MatrixLinearNs2450 (C : CoreArithmeticNs812 X) (d b : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (F : X → V),
    IsCoreArithmeticEqPred2632 C d F → ∀ Z : Finset X, (∀ x ∈ Z, CoreArithmeticNs1006 C.U F x) → Z.card ≤ b
def CoreArithmeticNs812.ext {X : Type} (C : CoreArithmeticNs812 X) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] : CoreArithmeticNs812 (X × W) :=
  ⟨C.U ×ˢ univ, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ l : W →L[ℝ] ℝ, h = fun p => l p.2}⟩
def IsFinrankLePred52 (C : CoreArithmeticNs812 X) (b : ℕ → ℕ) : Prop :=
  ∀ (M : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    finrank ℝ X + finrank ℝ W ≤ M → MatrixLinearNs2450 (C.ext W) M (b M)
def CoreArithmeticNs812.core_arithmetic_eq_lem_236 {X : Type} (C : CoreArithmeticNs812 X) (g : X → ℝ) : CoreArithmeticNs812 X :=
  ⟨{x | x ∈ C.U ∧ g x ≠ 0}, insert (fun x => (g x)⁻¹) C.G⟩
def CoreArithmeticNs812.matrix_linear_eventually_lem_2 {X : Type} (C : CoreArithmeticNs812 X) (r : X → ℂ) : CoreArithmeticNs812 X :=
  ⟨C.U, insert (fun x => (r x).re) (insert (fun x => (r x).im) C.G)⟩
def CoreArithmeticNs812.sum_prod_mem_of_mvpoly_poly_lem {X Y : Type} (C : CoreArithmeticNs812 X) (D : CoreArithmeticNs812 Y) : CoreArithmeticNs812 (X × Y) :=
  ⟨C.U ×ˢ D.U, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ g ∈ D.G, h = fun p => g p.2}⟩
def Smooth2 (C : CoreArithmeticNs812 X) : Prop := IsOpen C.U ∧ ∀ g ∈ C.G, ContDiffOn ℝ 1 g C.U
structure MatrixLinearNs2216 (C : CoreArithmeticNs812 X) (α : ℕ) (ξ : X → X →L[ℝ] X) : Prop where
  smooth : Smooth2 C
  bij : ∀ x ∈ C.U, Function.Bijective (ξ x)
  frame : ∀ g ∈ C.G, ∀ e : X, MatrixLinearNs2040 C α (fun x => fderiv ℝ g x (ξ x e))
  matrix_linear_prop_lem_1924 : ∃ ρ, MatrixLinearNs2040 C α ρ ∧ (∀ x ∈ C.U, 0 ≤ ρ x) ∧ ∀ R : ℝ, IsCompact {x | x ∈ C.U ∧ ρ x ≤ R}
  sep : ∀ x ∈ C.U, ∀ ζ : X, ζ ≠ 0 → ∃ g ∈ C.G, fderiv ℝ g x ζ ≠ 0
structure PolynomialRingsNs1144 (C : CoreArithmeticNs812 X) (α : ℕ) (ξ : X → X →L[ℝ] X) (K : ℕ) (c : X → ℂ) : Prop where
  diff : ContDiffOn ℝ 1 c C.U
  ex : ∃ (μ : X → ℂ) (A : X → X →L[ℝ] ℂ) (k : ℕ) (g : Fin k → X → ℝ), k ≤ α ∧
    DifferentiableOn ℝ μ C.U ∧ (∀ x ∈ C.U, μ x ≠ 0 ∧ ∀ ζ, fderiv ℝ c x ζ = μ x * A x ζ) ∧
    (∀ e : X, IsCoreArithmeticEqPred2632 C α (fun x => A x (ξ x e))) ∧ (∀ i, MatrixLinearNs2040 C α (g i) ∧ ∀ x ∈ C.U, |g i x| ≤ K) ∧
    ∀ x ∈ C.U, ∀ ζ, |(fderiv ℝ μ x ζ / μ x).im| ≤ ∑ i, |fderiv ℝ (g i) x ζ|
end

def CoreArithmeticNs124 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : CoreArithmeticNs812 X),
    (Smooth2 C → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (F : X → V), IsCoreArithmeticEqPred2632 C d F → ContDiffOn ℝ 1 F C.U) ∧
    (∀ α ξ d f, MatrixLinearNs2216 C α ξ → MatrixLinearNs2040 C d f → ∀ e, MatrixLinearNs2040 C (d + α) (fun x => fderiv ℝ f x (ξ x e))) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (L : X → X →L[ℝ] V), (∀ e, IsCoreArithmeticEqPred2632 C d (fun x => L x e)) →
      (finrank ℝ V = finrank ℝ X → ∃ J, MatrixLinearNs2040 C (finrank ℝ X * d) J ∧
        ∀ x, J x ≠ 0 ↔ Function.Bijective (L x)) ∧
      (finrank ℝ V + 1 = finrank ℝ X → ∃ t : X → X, IsCoreArithmeticEqPred2632 C (finrank ℝ X * d) t ∧
        ∀ x, L x (t x) = 0 ∧ (Function.Surjective (L x) ↔ t x ≠ 0))) ∧
    (∀ d (f : X → ℂ), IsCoreArithmeticEqPred2632 C d f ↔ MatrixLinearNs2040 C d (fun x => (f x).re) ∧ MatrixLinearNs2040 C d (fun x => (f x).im)) ∧
    (∀ d (f : X → ℝ), IsCoreArithmeticEqPred2632 C d f ↔ MatrixLinearNs2040 C d f) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (d e : ℕ) (L : X → X →L[ℝ] V) (t : X → X),
      (∀ v, IsCoreArithmeticEqPred2632 C d (fun x => L x v)) → IsCoreArithmeticEqPred2632 C e t → IsCoreArithmeticEqPred2632 C (d + e) (fun x => L x (t x))) ∧
    ∀ d e (f g : X → ℂ), IsCoreArithmeticEqPred2632 C d f → IsCoreArithmeticEqPred2632 C e g → IsCoreArithmeticEqPred2632 C (d + e) (fun x => f x * g x)
def DiffDerivBijStruct : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : CoreArithmeticNs812 X) (D : CoreArithmeticNs812 Y) (b : ℕ → ℕ),
    (∀ (φ : Y → X) (e : ℕ), 1 ≤ e → Smooth2 C → IsOpen D.U → MapsTo φ D.U C.U → InjOn φ D.U →
      (∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y)) →
      (∀ h ∈ D.G, ∃ f, MatrixLinearNs2040 C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) → IsFinrankLePred52 C b → IsFinrankLePred52 D (fun M => b (e * M))) ∧
    (Smooth2 C → IsFinrankLePred52 C b → IsFinrankLePred52 (C.ext Y) b) ∧
    (Smooth2 C → IsFinrankLePred52 C b → ∀ M, finrank ℝ X ≤ M → MatrixLinearNs2450 C M (b M)) ∧
    ∀ (n : ℕ) (O : Fin n → Set X), C.U ⊆ ⋃ i, O i → (∀ i, IsFinrankLePred52 ⟨C.U ∩ O i, C.G⟩ b) →
      IsFinrankLePred52 C (fun M => n * b M)
def DerivBijStruct : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : CoreArithmeticNs812 X)
    (b : ℕ → ℕ) (e : ℕ), Smooth2 C →
    (∀ (r : X → ℂ) (p : X × ℂ → ℂ), ContDiffOn ℝ 1 r C.U → IsCoreArithmeticEqPred2632 (C.ext ℂ) e p →
      (∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x))) →
      IsFinrankLePred52 C b → IsFinrankLePred52 (C.matrix_linear_eventually_lem_2 r) (fun M => b (M + e + 2))) ∧
    (∀ g, MatrixLinearNs2040 C e g → IsFinrankLePred52 C b → IsFinrankLePred52 (C.core_arithmetic_eq_lem_236 g) (fun M => b (M + e + 3))) ∧
    ∀ (r : X → ℂ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (F : X → V), IsCoreArithmeticEqPred2632 (C.matrix_linear_eventually_lem_2 r) e F →
      ∃ F' : X × ℂ → V, IsCoreArithmeticEqPred2632 (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x)
def CoreArithmeticStruct48 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : CoreArithmeticNs812 X) (α : ℕ)
    (ξ : X → X →L[ℝ] X), 2 ≤ α → MatrixLinearNs2216 C α ξ →
    (∀ e g, MatrixLinearNs2040 C e g → MatrixLinearNs2216 (C.core_arithmetic_eq_lem_236 g) (α + e + 2) ξ ∧
      ∀ K c, PolynomialRingsNs1144 C α ξ K c → PolynomialRingsNs1144 (C.core_arithmetic_eq_lem_236 g) (α + e + 2) ξ K c) ∧
    MatrixLinearNs2216 (C.ext Y) α (fun p => (ξ p.1).prodMap (ContinuousLinearMap.id ℝ Y)) ∧
    ∀ (D : CoreArithmeticNs812 Y) (η : Y → Y →L[ℝ] Y), MatrixLinearNs2216 D α η →
      MatrixLinearNs2216 (C.sum_prod_mem_of_mvpoly_poly_lem D) α (fun p => (ξ p.1).prodMap (η p.2)) ∧
      ∀ K c, PolynomialRingsNs1144 D α η K c → PolynomialRingsNs1144 (C.sum_prod_mem_of_mvpoly_poly_lem D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2)
def PolynomialRingsNs1298 : Prop := IsFinrankLePred52 (⟨univ, ∅⟩ : CoreArithmeticNs812 (Fin 0 → ℂ)) (fun M => (M + 2) ^ (4 * (M + 1) ^ 2))
def Lift {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X)
    (H : X → V) (v d : V) (a b : ℝ) (σ : ℝ → X) : Prop :=
  ContinuousOn σ (Icc a b) ∧ ∀ t ∈ Icc a b, σ t ∈ U ∧ H (σ t) = v + t • d
def IsCoreArithmeticPropPred18 {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (U : Set X) (H : X → V) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, Function.Bijective (fderiv ℝ H x)
def ContStruct10 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V),
    IsCoreArithmeticPropPred18 U H →
    (∀ (a b : ℝ) (σ σ' : ℝ → X), ContinuousOn σ (Icc a b) → ContinuousOn σ' (Icc a b) →
      (∀ t ∈ Icc a b, σ t ∈ U ∧ σ' t ∈ U ∧ H (σ t) = H (σ' t)) → (∃ t ∈ Icc a b, σ t = σ' t) →
        ∀ t ∈ Icc a b, σ t = σ' t) ∧
    (∀ v d a b σ, Lift U H v d a b σ → ∀ t ∈ Ioo a b, ∃ ζ, HasDerivAt σ ζ t ∧ fderiv ℝ H (σ t) ζ = d) ∧
    ∀ MatrixLinearNs650 : Set X, IsCompact MatrixLinearNs650 → MatrixLinearNs650 ⊆ U → ∃ ε > 0, ∀ x ∈ MatrixLinearNs650, ∃ s : V → X,
      ContinuousOn s (ball (H x) ε) ∧ s (H x) = x ∧ ∀ v ∈ ball (H x) ε, s v ∈ U ∧ H (s v) = v
def ConvexMeasureNs200 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V)
    (ρ : X → ℝ) (R₀ : ℝ) (ι : Type) [Fintype ι] (p : ι → X) (d : ι → V), IsCoreArithmeticPropPred18 U H →
    ContDiffOn ℝ 1 ρ U → (∀ R : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ R}) →
    (∀ i, p i ∈ U ∧ ρ (p i) ≤ R₀ ∧ d i ≠ 0) →
      ∃ R, R₀ < R ∧ R < R₀ + 1 ∧ ∀ i, ∃ (τ : ℝ) (σ : ℝ → X), 0 < τ ∧ Lift U H (H (p i)) (d i) 0 τ σ ∧
        σ 0 = p i ∧ ρ (σ τ) = R ∧ ∃ ζ, fderiv ℝ H (σ τ) ζ = d i ∧ fderiv ℝ ρ (σ τ) ζ ≠ 0
def PolynomialRingsNs556 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : CoreArithmeticNs812 X) (M b : ℕ)
    (ξ : X → X →L[ℝ] X) (F : X → V) (u : X → ℝ) (E : Finset X), MatrixLinearNs2216 C M ξ → MatrixLinearNs2450 C M b →
    IsCoreArithmeticEqPred2632 C M F → IsCoreArithmeticPropPred18 C.U (fun x => (F x, u x)) → (∀ x ∈ E, x ∈ C.U ∧ F x = 0) →
      ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b ∧
        (∀ j, Lift C.U (fun x => (F x, u x)) (0, 0) (0, 1) (a j) (a' j) (σ j)) ∧
        ∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x
def MatrixLinearNs2768 : Prop :=
  ∀ (a b V B ε : ℝ) (G : ℕ) (κ κ' h_step_hyp_61990 : ℝ → ℂ) (Φ Φ' : ℝ → ℝ) (E : Fin G → Finset ℝ), 0 < ε → 0 ≤ V →
    0 ≤ B → (∀ t ∈ Ioo a b, HasDerivAt κ (κ' t) t ∧ HasDerivAt κ' (h_step_hyp_61990 t) t ∧ κ' t ≠ 0 ∧
      HasDerivAt Φ (Φ' t) t ∧ |(h_step_hyp_61990 t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ V ∧ ‖κ t‖ ≤ B) →
    (∀ g, ∀ t ∈ E g, t ∈ Ioo a b ∧ (κ t * Complex.exp (-((g : ℝ) / G : ℝ) * Complex.I)).im = 0) →
    (∀ g, ∀ t ∈ E g, ∀ t' ∈ E g, t < t' → ∃ s ∈ Icc t t', ε ≤ ‖κ s - κ t‖) →
      (∑ g, ((E g).card : ℝ)) ≤ (16 * V + 4) * (2 * G + 16 * B / ε + 8)
def ArtinGaloisNs934 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : CoreArithmeticNs812 X) (M K : ℕ) (b : ℕ → ℕ)
    (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V) (Z : Finset X), 10 ≤ M → 1 ≤ K → finrank ℝ X ≤ M →
    Monotone b → IsFinrankLePred52 C b → MatrixLinearNs2216 C M ξ → PolynomialRingsNs1144 C M ξ K c → IsCoreArithmeticEqPred2632 C M F →
    (∀ x ∈ Z, CoreArithmeticNs1006 C.U (fun y => (F y, c y)) x) → Z.card ≤ K * M ^ 4 * b (M ^ 10)
def MonoAbsStruct : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : CoreArithmeticNs812 X) (D : CoreArithmeticNs812 ℂ)
    (K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (η : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (r : ℂ → ℂ)
    (g : ℂ × ℂ → ℝ) (c : ℂ × ℂ → ℂ), 1 ≤ K → Monotone b → MatrixLinearNs2216 C 30 ξ → Smooth2 D →
    ContDiffOn ℝ 1 r D.U → MatrixLinearNs2040 (D.ext ℂ) 2 g →
    MatrixLinearNs2216 ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).core_arithmetic_eq_lem_236 g).G⟩ 30 η →
    PolynomialRingsNs1144 ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).core_arithmetic_eq_lem_236 g).G⟩ 30 η K c →
    (∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0 ∧
      Function.Bijective (fderiv ℝ (fun y => c (z, y)) (r z))) →
    IsFinrankLePred52 (C.sum_prod_mem_of_mvpoly_poly_lem D) b → IsFinrankLePred52 (C.sum_prod_mem_of_mvpoly_poly_lem (D.matrix_linear_eventually_lem_2 r)) (fun M => K * (M + 30) ^ 4 * b ((M + 30) ^ 11))
def Base (D : CoreArithmeticNs812 ℂ) (n : ℕ) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : CoreArithmeticNs812 X) (b : ℕ → ℕ),
    Smooth2 C → Monotone b → IsFinrankLePred52 C b → IsFinrankLePred52 (C.sum_prod_mem_of_mvpoly_poly_lem D) (fun M => b (M + n))
def DerivStruct2 : Prop :=
  (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : CoreArithmeticNs812 X) (α : ℕ)
    (ξ : X → X →L[ℝ] X),
    (∀ α', α ≤ α' → MatrixLinearNs2216 C α ξ → MatrixLinearNs2216 C α' ξ) ∧
    (∀ r : X → ℂ, MatrixLinearNs2216 C α ξ → ContDiffOn ℝ 1 r C.U →
      (∀ e, IsCoreArithmeticEqPred2632 (C.matrix_linear_eventually_lem_2 r) α (fun x => fderiv ℝ r x (ξ x e))) → MatrixLinearNs2216 (C.matrix_linear_eventually_lem_2 r) α ξ) ∧
    ∀ e g, Smooth2 C → MatrixLinearNs2040 C e g → MatrixLinearNs2216 (C.core_arithmetic_eq_lem_236 g) α ξ → MatrixLinearNs2216 ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.core_arithmetic_eq_lem_236 g).G⟩ α ξ) ∧
  (∀ (U : Set ℂ) (x : ℂ → ℂ), IsOpen U → DifferentiableOn ℂ x U → InjOn x U → (∀ z ∈ U, deriv x z ≠ 0) →
    Base ⟨U, {fun z => (x z).re, fun z => (x z).im}⟩ 0) ∧
  ∀ (D : CoreArithmeticNs812 ℂ) (n e : ℕ), Smooth2 D → Base D n →
    (∀ n', n ≤ n' → Base D n') ∧
    (∀ (r : ℂ → ℂ) (p : ℂ × ℂ → ℂ), ContDiffOn ℝ 1 r D.U → IsCoreArithmeticEqPred2632 (D.ext ℂ) e p →
      (∀ z ∈ D.U, p (z, r z) = 0 ∧ ∃ w ≠ 0, HasDerivAt (fun y => p (z, y)) w (r z)) →
      Base (D.matrix_linear_eventually_lem_2 r) (n + e + 2)) ∧
    ∀ g, MatrixLinearNs2040 D e g → (∀ z ∈ D.U, g z ≠ 0) → Base ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩ (n + e + 3)

def coreArithmeticDef_660 (z : ℂ) : ℂ := EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)
def coreArithmeticDef_482 (z : ℂ) : ℂ := ModularForm.E₄ (UpperHalfPlane.ofComplex z)
def coreArithmeticDef_1016 (z : ℂ) : ℂ := ModularForm.E₆ (UpperHalfPlane.ofComplex z)
def coreArithmeticDef_2286 (z : ℂ) : ℂ := ModularForm.eta z ^ 4
def coreArithmeticDef_14 (z : ℂ) : ℂ := coreArithmeticDef_482 z / coreArithmeticDef_2286 z ^ 2
def coreArithmeticDef_2204 (z : ℂ) : ℂ := coreArithmeticDef_1016 z / coreArithmeticDef_2286 z ^ 3
def core_arithmetic_le_lem_14 (z : ℂ) : ℂ := coreArithmeticDef_660 z / coreArithmeticDef_2286 z
def coreArithmeticDef_1614 : ℂ := 2 * Real.pi * Complex.I
def contDef_64 (z : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (coreArithmeticDef_1614 * coreArithmeticDef_2286 z)⁻¹
def ConvexMeasureNs1902 : Prop :=
  (∀ z ∈ PolynomialRingsNs360.MatrixLinearNs4, coreArithmeticDef_2286 z ≠ 0 ∧ coreArithmeticDef_2286 z ^ 6 = discrDef_14 z ∧ coreArithmeticDef_14 z ^ 3 - coreArithmeticDef_2204 z ^ 2 = 1728 ∧ PolynomialRingsNs360.artinGaloisDef_834 z = coreArithmeticDef_14 z ^ 3 ∧
    HasDerivAt coreArithmeticDef_2286 (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (coreArithmeticDef_2286 z * core_arithmetic_le_lem_14 z / 6)) z ∧ HasDerivAt coreArithmeticDef_14 (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3)) z ∧
    HasDerivAt coreArithmeticDef_2204 (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_14 z ^ 2 / 2)) z ∧
    HasDerivAt core_arithmetic_le_lem_14 (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-(core_arithmetic_le_lem_14 z ^ 2 + coreArithmeticDef_14 z) / 12)) z ∧
    HasDerivAt coreArithmeticDef_660 (coreArithmeticDef_1614 * (coreArithmeticDef_660 z ^ 2 - coreArithmeticDef_482 z) / 12) z ∧ HasDerivAt coreArithmeticDef_482 (coreArithmeticDef_1614 * (coreArithmeticDef_660 z * coreArithmeticDef_482 z - coreArithmeticDef_1016 z) / 3) z ∧
    HasDerivAt coreArithmeticDef_1016 (coreArithmeticDef_1614 * (coreArithmeticDef_660 z * coreArithmeticDef_1016 z - coreArithmeticDef_482 z ^ 2) / 2) z) ∧
  ∀ z : ℂ, 7 / 10 ≤ z.im → ‖coreArithmeticDef_660 z - 1‖ ≤ 120 * ‖PolynomialRingsNs360.complexAnalyticDef_42 z‖ ∧ ‖coreArithmeticDef_482 z - 1‖ ≤ 1200 * ‖PolynomialRingsNs360.complexAnalyticDef_42 z‖ ∧
    ‖coreArithmeticDef_1016 z - 1‖ ≤ 2520 * ‖PolynomialRingsNs360.complexAnalyticDef_42 z‖ ∧ ‖coreArithmeticDef_2286 z / PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) - 1‖ ≤ 10 * ‖PolynomialRingsNs360.complexAnalyticDef_42 z‖
structure CoreArithmeticNs3006 (D : CoreArithmeticNs812 ℂ) : Prop where
  sub : D.U ⊆ PolynomialRingsNs360.MatrixLinearNs4
  base : Base D 100
  nice : MatrixLinearNs2216 D 10 contDef_64
  p2 : IsCoreArithmeticEqPred2632 D 1 coreArithmeticDef_14
  core_arithmetic_ne_zero_lem_70 : IsCoreArithmeticEqPred2632 D 1 coreArithmeticDef_2204
  ex : ∃ (sumDef_200 lam h_step_hyp_60558 : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), IsCoreArithmeticEqPred2632 D 2 sumDef_200 ∧ IsCoreArithmeticEqPred2632 D 2 lam ∧ IsCoreArithmeticEqPred2632 D 2 h_step_hyp_60558 ∧
    DifferentiableOn ℂ sumDef_200 D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, MatrixLinearNs2040 D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * h_step_hyp_60558 z = 1 ∧ ‖(core_arithmetic_le_lem_14 z - sumDef_200 z) * h_step_hyp_60558 z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * coreArithmeticDef_2286 z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(coreArithmeticDef_1614 * coreArithmeticDef_660 z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * coreArithmeticDef_2286 w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * coreArithmeticDef_2286 w * (core_arithmetic_le_lem_14 w - sumDef_200 w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|
def ConvexMeasureNs1344 : Prop :=
  ∀ D : CoreArithmeticNs812 ℂ, CoreArithmeticNs3006 D → ∃ D' : CoreArithmeticNs812 ℂ, D'.U = D.U ∧ MatrixLinearNs2216 D' 30 contDef_64 ∧ IsCoreArithmeticEqPred2632 D' 6 id ∧ IsCoreArithmeticEqPred2632 D' 6 coreArithmeticDef_660 ∧
    IsCoreArithmeticEqPred2632 D' 6 coreArithmeticDef_482 ∧ IsCoreArithmeticEqPred2632 D' 6 coreArithmeticDef_1016 ∧ IsCoreArithmeticEqPred2632 D' 6 (fun z => (discrDef_14 z)⁻¹) ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : CoreArithmeticNs812 X)
      (ξ : X → X →L[ℝ] X) (b : ℕ → ℕ), Monotone b → MatrixLinearNs2216 C 30 ξ → IsFinrankLePred52 C b →
        IsFinrankLePred52 (C.sum_prod_mem_of_mvpoly_poly_lem D') (fun M => (M + 100) ^ 2000 * b ((M + 100) ^ 2000))
def CoreArithmeticNs820 : Prop :=
  ∀ z₀ : ℂ, 3 / 4 ≤ z₀.im → z₀.im ≤ 20 → ∃ D, CoreArithmeticNs3006 D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U
def CoreArithmeticNs2978 : Prop := ∀ a : ℝ, ∃ D, CoreArithmeticNs3006 D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U
def IsAbsExistsPred250 (N : ℕ) : CoreArithmeticNs812 (Fin N → ℂ) :=
  ⟨{z | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im},
    {h | ∃ i, ∃ f ∈ ({id, coreArithmeticDef_660, coreArithmeticDef_482, coreArithmeticDef_1016, fun z => (discrDef_14 z)⁻¹} : Set (ℂ → ℂ)),
      (h = fun z => (f (z i)).re) ∨ h = fun z => (f (z i)).im}⟩
def IsCoreArithmeticEqPred2262 : Prop := ∀ N, IsFinrankLePred52 (IsAbsExistsPred250 N) (fun M => absDef_436 6 (M + 16))

end

end MatrixLinearNs610.K
