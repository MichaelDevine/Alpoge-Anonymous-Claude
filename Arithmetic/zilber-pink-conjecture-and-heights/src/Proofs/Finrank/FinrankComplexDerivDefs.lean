import Mathlib
import Proofs.General.ExpEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

open Metric Set Module

noncomputable section

structure AuxStruct76 (X : Type) where
  U : Set X
  G : Set (X → ℝ)

inductive aux_sym_7951 {X : Type} (C : AuxStruct76 X) : ℕ → (X → ℝ) → Prop
  | const (c : ℝ) : aux_sym_7951 C 0 (fun _ => c)
  | gen {g : X → ℝ} : g ∈ C.G → aux_sym_7951 C 1 g
  | add {d : ℕ} {f g : X → ℝ} : aux_sym_7951 C d f → aux_sym_7951 C d g → aux_sym_7951 C d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : X → ℝ} : aux_sym_7951 C d f → aux_sym_7951 C e g → aux_sym_7951 C (d + e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : X → ℝ} : d ≤ e → aux_sym_7951 C d f → aux_sym_7951 C e f
  | congr {d : ℕ} {f g : X → ℝ} : (∀ x ∈ C.U, g x = f x) → aux_sym_7951 C d f → aux_sym_7951 C d g

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def normDef_36 {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (C : AuxStruct76 X) (d : ℕ) (F : X → V) : Prop :=
  ∀ l : V →L[ℝ] ℝ, aux_sym_7951 C d (fun x => l (F x))
def aux_sym_2533 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X) (F : X → V) (x : X) : Prop :=
  x ∈ U ∧ F x = 0 ∧ Function.Bijective (fderiv ℝ F x)
def AuxNs5826 (C : AuxStruct76 X) (d b : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (F : X → V),
    normDef_36 C d F → ∀ Z : Finset X, (∀ x ∈ Z, aux_sym_2533 C.U F x) → Z.card ≤ b
def AuxStruct76.ext {X : Type} (C : AuxStruct76 X) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] : AuxStruct76 (X × W) :=
  ⟨C.U ×ˢ univ, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ l : W →L[ℝ] ℝ, h = fun p => l p.2}⟩
def aux_sym_8569 (C : AuxStruct76 X) (b : ℕ → ℕ) : Prop :=
  ∀ (M : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    finrank ℝ X + finrank ℝ W ≤ M → AuxNs5826 (C.ext W) M (b M)
def AuxStruct76.aux_decl_367 {X : Type} (C : AuxStruct76 X) (g : X → ℝ) : AuxStruct76 X :=
  ⟨{x | x ∈ C.U ∧ g x ≠ 0}, insert (fun x => (g x)⁻¹) C.G⟩
def AuxStruct76.aux_decl_76 {X : Type} (C : AuxStruct76 X) (r : X → ℂ) : AuxStruct76 X :=
  ⟨C.U, insert (fun x => (r x).re) (insert (fun x => (r x).im) C.G)⟩
def AuxStruct76.aux_decl_100 {X Y : Type} (C : AuxStruct76 X) (D : AuxStruct76 Y) : AuxStruct76 (X × Y) :=
  ⟨C.U ×ˢ D.U, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ g ∈ D.G, h = fun p => g p.2}⟩
def auxDef_101 (C : AuxStruct76 X) : Prop := IsOpen C.U ∧ ∀ g ∈ C.G, ContDiffOn ℝ 1 g C.U
structure aux_sym_8530 (C : AuxStruct76 X) (α : ℕ) (ξ : X → X →L[ℝ] X) : Prop where
  smooth : auxDef_101 C
  bij : ∀ x ∈ C.U, Function.Bijective (ξ x)
  frame : ∀ g ∈ C.G, ∀ e : X, aux_sym_7951 C α (fun x => fderiv ℝ g x (ξ x e))
  aux_sym_8427 : ∃ ρ, aux_sym_7951 C α ρ ∧ (∀ x ∈ C.U, 0 ≤ ρ x) ∧ ∀ R : ℝ, IsCompact {x | x ∈ C.U ∧ ρ x ≤ R}
  sep : ∀ x ∈ C.U, ∀ ζ : X, ζ ≠ 0 → ∃ g ∈ C.G, fderiv ℝ g x ζ ≠ 0
structure aux_sym_5238 (C : AuxStruct76 X) (α : ℕ) (ξ : X → X →L[ℝ] X) (K : ℕ) (c : X → ℂ) : Prop where
  diff : ContDiffOn ℝ 1 c C.U
  ex : ∃ (μ : X → ℂ) (A : X → X →L[ℝ] ℂ) (k : ℕ) (g : Fin k → X → ℝ), k ≤ α ∧
    DifferentiableOn ℝ μ C.U ∧ (∀ x ∈ C.U, μ x ≠ 0 ∧ ∀ ζ, fderiv ℝ c x ζ = μ x * A x ζ) ∧
    (∀ e : X, normDef_36 C α (fun x => A x (ξ x e))) ∧ (∀ i, aux_sym_7951 C α (g i) ∧ ∀ x ∈ C.U, |g i x| ≤ K) ∧
    ∀ x ∈ C.U, ∀ ζ, |(fderiv ℝ μ x ζ / μ x).im| ≤ ∑ i, |fderiv ℝ (g i) x ζ|
end

def AuxNs249 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : AuxStruct76 X),
    (auxDef_101 C → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (F : X → V), normDef_36 C d F → ContDiffOn ℝ 1 F C.U) ∧
    (∀ α ξ d f, aux_sym_8530 C α ξ → aux_sym_7951 C d f → ∀ e, aux_sym_7951 C (d + α) (fun x => fderiv ℝ f x (ξ x e))) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (L : X → X →L[ℝ] V), (∀ e, normDef_36 C d (fun x => L x e)) →
      (finrank ℝ V = finrank ℝ X → ∃ J, aux_sym_7951 C (finrank ℝ X * d) J ∧
        ∀ x, J x ≠ 0 ↔ Function.Bijective (L x)) ∧
      (finrank ℝ V + 1 = finrank ℝ X → ∃ t : X → X, normDef_36 C (finrank ℝ X * d) t ∧
        ∀ x, L x (t x) = 0 ∧ (Function.Surjective (L x) ↔ t x ≠ 0))) ∧
    (∀ d (f : X → ℂ), normDef_36 C d f ↔ aux_sym_7951 C d (fun x => (f x).re) ∧ aux_sym_7951 C d (fun x => (f x).im)) ∧
    (∀ d (f : X → ℝ), normDef_36 C d f ↔ aux_sym_7951 C d f) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (d e : ℕ) (L : X → X →L[ℝ] V) (t : X → X),
      (∀ v, normDef_36 C d (fun x => L x v)) → normDef_36 C e t → normDef_36 C (d + e) (fun x => L x (t x))) ∧
    ∀ d e (f g : X → ℂ), normDef_36 C d f → normDef_36 C e g → normDef_36 C (d + e) (fun x => f x * g x)
def normDef_35 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : AuxStruct76 X) (D : AuxStruct76 Y) (b : ℕ → ℕ),
    (∀ (φ : Y → X) (e : ℕ), 1 ≤ e → auxDef_101 C → IsOpen D.U → MapsTo φ D.U C.U → InjOn φ D.U →
      (∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y)) →
      (∀ h ∈ D.G, ∃ f, aux_sym_7951 C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) → aux_sym_8569 C b → aux_sym_8569 D (fun M => b (e * M))) ∧
    (auxDef_101 C → aux_sym_8569 C b → aux_sym_8569 (C.ext Y) b) ∧
    (auxDef_101 C → aux_sym_8569 C b → ∀ M, finrank ℝ X ≤ M → AuxNs5826 C M (b M)) ∧
    ∀ (n : ℕ) (O : Fin n → Set X), C.U ⊆ ⋃ i, O i → (∀ i, aux_sym_8569 ⟨C.U ∩ O i, C.G⟩ b) →
      aux_sym_8569 C (fun M => n * b M)
def complexDerivNormDef_6 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : AuxStruct76 X)
    (b : ℕ → ℕ) (e : ℕ), auxDef_101 C →
    (∀ (r : X → ℂ) (p : X × ℂ → ℂ), ContDiffOn ℝ 1 r C.U → normDef_36 (C.ext ℂ) e p →
      (∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x))) →
      aux_sym_8569 C b → aux_sym_8569 (C.aux_decl_76 r) (fun M => b (M + e + 2))) ∧
    (∀ g, aux_sym_7951 C e g → aux_sym_8569 C b → aux_sym_8569 (C.aux_decl_367 g) (fun M => b (M + e + 3))) ∧
    ∀ (r : X → ℂ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (F : X → V), normDef_36 (C.aux_decl_76 r) e F →
      ∃ F' : X × ℂ → V, normDef_36 (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x)
def normDef_3 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : AuxStruct76 X) (α : ℕ)
    (ξ : X → X →L[ℝ] X), 2 ≤ α → aux_sym_8530 C α ξ →
    (∀ e g, aux_sym_7951 C e g → aux_sym_8530 (C.aux_decl_367 g) (α + e + 2) ξ ∧
      ∀ K c, aux_sym_5238 C α ξ K c → aux_sym_5238 (C.aux_decl_367 g) (α + e + 2) ξ K c) ∧
    aux_sym_8530 (C.ext Y) α (fun p => (ξ p.1).prodMap (ContinuousLinearMap.id ℝ Y)) ∧
    ∀ (D : AuxStruct76 Y) (η : Y → Y →L[ℝ] Y), aux_sym_8530 D α η →
      aux_sym_8530 (C.aux_decl_100 D) α (fun p => (ξ p.1).prodMap (η p.2)) ∧
      ∀ K c, aux_sym_5238 D α η K c → aux_sym_5238 (C.aux_decl_100 D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2)
def aux_sym_5953 : Prop := aux_sym_8569 (⟨univ, ∅⟩ : AuxStruct76 (Fin 0 → ℂ)) (fun M => (M + 2) ^ (4 * (M + 1) ^ 2))
def Lift {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X)
    (H : X → V) (v d : V) (a b : ℝ) (σ : ℝ → X) : Prop :=
  ContinuousOn σ (Icc a b) ∧ ∀ t ∈ Icc a b, σ t ∈ U ∧ H (σ t) = v + t • d
def derivNormDef {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (U : Set X) (H : X → V) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, Function.Bijective (fderiv ℝ H x)
def auxDef_14145 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V),
    derivNormDef U H →
    (∀ (a b : ℝ) (σ σ' : ℝ → X), ContinuousOn σ (Icc a b) → ContinuousOn σ' (Icc a b) →
      (∀ t ∈ Icc a b, σ t ∈ U ∧ σ' t ∈ U ∧ H (σ t) = H (σ' t)) → (∃ t ∈ Icc a b, σ t = σ' t) →
        ∀ t ∈ Icc a b, σ t = σ' t) ∧
    (∀ v d a b σ, Lift U H v d a b σ → ∀ t ∈ Ioo a b, ∃ ζ, HasDerivAt σ ζ t ∧ fderiv ℝ H (σ t) ζ = d) ∧
    ∀ aux_sym_2312 : Set X, IsCompact aux_sym_2312 → aux_sym_2312 ⊆ U → ∃ ε > 0, ∀ x ∈ aux_sym_2312, ∃ s : V → X,
      ContinuousOn s (ball (H x) ε) ∧ s (H x) = x ∧ ∀ v ∈ ball (H x) ε, s v ∈ U ∧ H (s v) = v
def AuxNs864 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V)
    (ρ : X → ℝ) (R₀ : ℝ) (ι : Type) [Fintype ι] (p : ι → X) (d : ι → V), derivNormDef U H →
    ContDiffOn ℝ 1 ρ U → (∀ R : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ R}) →
    (∀ i, p i ∈ U ∧ ρ (p i) ≤ R₀ ∧ d i ≠ 0) →
      ∃ R, R₀ < R ∧ R < R₀ + 1 ∧ ∀ i, ∃ (τ : ℝ) (σ : ℝ → X), 0 < τ ∧ Lift U H (H (p i)) (d i) 0 τ σ ∧
        σ 0 = p i ∧ ρ (σ τ) = R ∧ ∃ ζ, fderiv ℝ H (σ τ) ζ = d i ∧ fderiv ℝ ρ (σ τ) ζ ≠ 0
def aux_sym_2402 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : AuxStruct76 X) (M b : ℕ)
    (ξ : X → X →L[ℝ] X) (F : X → V) (u : X → ℝ) (E : Finset X), aux_sym_8530 C M ξ → AuxNs5826 C M b →
    normDef_36 C M F → derivNormDef C.U (fun x => (F x, u x)) → (∀ x ∈ E, x ∈ C.U ∧ F x = 0) →
      ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b ∧
        (∀ j, Lift C.U (fun x => (F x, u x)) (0, 0) (0, 1) (a j) (a' j) (σ j)) ∧
        ∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x
def aux_sym_10357 : Prop :=
  ∀ (a b V B ε : ℝ) (G : ℕ) (κ κ' h_step_54886 : ℝ → ℂ) (Φ Φ' : ℝ → ℝ) (E : Fin G → Finset ℝ), 0 < ε → 0 ≤ V →
    0 ≤ B → (∀ t ∈ Ioo a b, HasDerivAt κ (κ' t) t ∧ HasDerivAt κ' (h_step_54886 t) t ∧ κ' t ≠ 0 ∧
      HasDerivAt Φ (Φ' t) t ∧ |(h_step_54886 t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ V ∧ ‖κ t‖ ≤ B) →
    (∀ g, ∀ t ∈ E g, t ∈ Ioo a b ∧ (κ t * Complex.exp (-((g : ℝ) / G : ℝ) * Complex.I)).im = 0) →
    (∀ g, ∀ t ∈ E g, ∀ t' ∈ E g, t < t' → ∃ s ∈ Icc t t', ε ≤ ‖κ s - κ t‖) →
      (∑ g, ((E g).card : ℝ)) ≤ (16 * V + 4) * (2 * G + 16 * B / ε + 8)
def aux_sym_3205 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : AuxStruct76 X) (M K : ℕ) (b : ℕ → ℕ)
    (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V) (Z : Finset X), 10 ≤ M → 1 ≤ K → finrank ℝ X ≤ M →
    Monotone b → aux_sym_8569 C b → aux_sym_8530 C M ξ → aux_sym_5238 C M ξ K c → normDef_36 C M F →
    (∀ x ∈ Z, aux_sym_2533 C.U (fun y => (F y, c y)) x) → Z.card ≤ K * M ^ 4 * b (M ^ 10)
def auxDef_2202 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : AuxStruct76 X) (D : AuxStruct76 ℂ)
    (K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (η : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (r : ℂ → ℂ)
    (g : ℂ × ℂ → ℝ) (c : ℂ × ℂ → ℂ), 1 ≤ K → Monotone b → aux_sym_8530 C 30 ξ → auxDef_101 D →
    ContDiffOn ℝ 1 r D.U → aux_sym_7951 (D.ext ℂ) 2 g →
    aux_sym_8530 ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).aux_decl_367 g).G⟩ 30 η →
    aux_sym_5238 ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).aux_decl_367 g).G⟩ 30 η K c →
    (∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0 ∧
      Function.Bijective (fderiv ℝ (fun y => c (z, y)) (r z))) →
    aux_sym_8569 (C.aux_decl_100 D) b → aux_sym_8569 (C.aux_decl_100 (D.aux_decl_76 r)) (fun M => K * (M + 30) ^ 4 * b ((M + 30) ^ 11))
def Base (D : AuxStruct76 ℂ) (n : ℕ) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : AuxStruct76 X) (b : ℕ → ℕ),
    auxDef_101 C → Monotone b → aux_sym_8569 C b → aux_sym_8569 (C.aux_decl_100 D) (fun M => b (M + n))
def complexDerivNormDef_4 : Prop :=
  (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : AuxStruct76 X) (α : ℕ)
    (ξ : X → X →L[ℝ] X),
    (∀ α', α ≤ α' → aux_sym_8530 C α ξ → aux_sym_8530 C α' ξ) ∧
    (∀ r : X → ℂ, aux_sym_8530 C α ξ → ContDiffOn ℝ 1 r C.U →
      (∀ e, normDef_36 (C.aux_decl_76 r) α (fun x => fderiv ℝ r x (ξ x e))) → aux_sym_8530 (C.aux_decl_76 r) α ξ) ∧
    ∀ e g, auxDef_101 C → aux_sym_7951 C e g → aux_sym_8530 (C.aux_decl_367 g) α ξ → aux_sym_8530 ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.aux_decl_367 g).G⟩ α ξ) ∧
  (∀ (U : Set ℂ) (x : ℂ → ℂ), IsOpen U → DifferentiableOn ℂ x U → InjOn x U → (∀ z ∈ U, deriv x z ≠ 0) →
    Base ⟨U, {fun z => (x z).re, fun z => (x z).im}⟩ 0) ∧
  ∀ (D : AuxStruct76 ℂ) (n e : ℕ), auxDef_101 D → Base D n →
    (∀ n', n ≤ n' → Base D n') ∧
    (∀ (r : ℂ → ℂ) (p : ℂ × ℂ → ℂ), ContDiffOn ℝ 1 r D.U → normDef_36 (D.ext ℂ) e p →
      (∀ z ∈ D.U, p (z, r z) = 0 ∧ ∃ w ≠ 0, HasDerivAt (fun y => p (z, y)) w (r z)) →
      Base (D.aux_decl_76 r) (n + e + 2)) ∧
    ∀ g, aux_sym_7951 D e g → (∀ z ∈ D.U, g z ≠ 0) → Base ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩ (n + e + 3)

def aux_sym_2418 (z : ℂ) : ℂ := EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)
def aux_sym_1855 (z : ℂ) : ℂ := ModularForm.E₄ (UpperHalfPlane.ofComplex z)
def aux_sym_3783 (z : ℂ) : ℂ := ModularForm.E₆ (UpperHalfPlane.ofComplex z)
def aux_sym_8567 (z : ℂ) : ℂ := ModularForm.eta z ^ 4
def aux_decl_48 (z : ℂ) : ℂ := aux_sym_1855 z / aux_sym_8567 z ^ 2
def aux_sym_8244 (z : ℂ) : ℂ := aux_sym_3783 z / aux_sym_8567 z ^ 3
def aux_sym_74 (z : ℂ) : ℂ := aux_sym_2418 z / aux_sym_8567 z
def complexDef_343 : ℂ := 2 * Real.pi * Complex.I
def complexDef_610 (z : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (complexDef_343 * aux_sym_8567 z)⁻¹
def aux_sym_9461 : Prop :=
  (∀ z ∈ aux_sym_1422.AuxNs14, aux_sym_8567 z ≠ 0 ∧ aux_sym_8567 z ^ 6 = aux_sym_9486 z ∧ aux_decl_48 z ^ 3 - aux_sym_8244 z ^ 2 = 1728 ∧ aux_sym_1422.aux_sym_5590 z = aux_decl_48 z ^ 3 ∧
    HasDerivAt aux_sym_8567 (complexDef_343 * aux_sym_8567 z * (aux_sym_8567 z * aux_sym_74 z / 6)) z ∧ HasDerivAt aux_decl_48 (complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3)) z ∧
    HasDerivAt aux_sym_8244 (complexDef_343 * aux_sym_8567 z * (-aux_decl_48 z ^ 2 / 2)) z ∧
    HasDerivAt aux_sym_74 (complexDef_343 * aux_sym_8567 z * (-(aux_sym_74 z ^ 2 + aux_decl_48 z) / 12)) z ∧
    HasDerivAt aux_sym_2418 (complexDef_343 * (aux_sym_2418 z ^ 2 - aux_sym_1855 z) / 12) z ∧ HasDerivAt aux_sym_1855 (complexDef_343 * (aux_sym_2418 z * aux_sym_1855 z - aux_sym_3783 z) / 3) z ∧
    HasDerivAt aux_sym_3783 (complexDef_343 * (aux_sym_2418 z * aux_sym_3783 z - aux_sym_1855 z ^ 2) / 2) z) ∧
  ∀ z : ℂ, 7 / 10 ≤ z.im → ‖aux_sym_2418 z - 1‖ ≤ 120 * ‖aux_sym_1422.aux_sym_2758 z‖ ∧ ‖aux_sym_1855 z - 1‖ ≤ 1200 * ‖aux_sym_1422.aux_sym_2758 z‖ ∧
    ‖aux_sym_3783 z - 1‖ ≤ 2520 * ‖aux_sym_1422.aux_sym_2758 z‖ ∧ ‖aux_sym_8567 z / aux_sym_1422.aux_sym_2758 (z / 6) - 1‖ ≤ 10 * ‖aux_sym_1422.aux_sym_2758 z‖
structure aux_sym_8100 (D : AuxStruct76 ℂ) : Prop where
  sub : D.U ⊆ aux_sym_1422.AuxNs14
  base : Base D 100
  nice : aux_sym_8530 D 10 complexDef_610
  p2 : normDef_36 D 1 aux_decl_48
  aux_sym_838 : normDef_36 D 1 aux_sym_8244
  ex : ∃ (aux_sym_3129 lam h_step_53604 : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), normDef_36 D 2 aux_sym_3129 ∧ normDef_36 D 2 lam ∧ normDef_36 D 2 h_step_53604 ∧
    DifferentiableOn ℂ aux_sym_3129 D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, aux_sym_7951 D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * h_step_53604 z = 1 ∧ ‖(aux_sym_74 z - aux_sym_3129 z) * h_step_53604 z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * aux_sym_8567 z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(complexDef_343 * aux_sym_2418 z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * aux_sym_8567 w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * aux_sym_8567 w * (aux_sym_74 w - aux_sym_3129 w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|
def aux_sym_6704 : Prop :=
  ∀ D : AuxStruct76 ℂ, aux_sym_8100 D → ∃ D' : AuxStruct76 ℂ, D'.U = D.U ∧ aux_sym_8530 D' 30 complexDef_610 ∧ normDef_36 D' 6 id ∧ normDef_36 D' 6 aux_sym_2418 ∧
    normDef_36 D' 6 aux_sym_1855 ∧ normDef_36 D' 6 aux_sym_3783 ∧ normDef_36 D' 6 (fun z => (aux_sym_9486 z)⁻¹) ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : AuxStruct76 X)
      (ξ : X → X →L[ℝ] X) (b : ℕ → ℕ), Monotone b → aux_sym_8530 C 30 ξ → aux_sym_8569 C b →
        aux_sym_8569 (C.aux_decl_100 D') (fun M => (M + 100) ^ 2000 * b ((M + 100) ^ 2000))
def aux_sym_2033 : Prop :=
  ∀ z₀ : ℂ, 3 / 4 ≤ z₀.im → z₀.im ≤ 20 → ∃ D, aux_sym_8100 D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U
def aux_sym_8014 : Prop := ∀ a : ℝ, ∃ D, aux_sym_8100 D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U
def complex_aux_3 (N : ℕ) : AuxStruct76 (Fin N → ℂ) :=
  ⟨{z | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im},
    {h | ∃ i, ∃ f ∈ ({id, aux_sym_2418, aux_sym_1855, aux_sym_3783, fun z => (aux_sym_9486 z)⁻¹} : Set (ℂ → ℂ)),
      (h = fun z => (f (z i)).re) ∨ h = fun z => (f (z i)).im}⟩
def auxDef_10674 : Prop := ∀ N, aux_sym_8569 (complex_aux_3 N) (fun M => aux_sym_8248 6 (M + 16))

end

end AuxNs1566.K
