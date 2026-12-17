import Proofs.NumberField.NumberFieldMvpolyMatrix21
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly5

noncomputable section

open MvPolynomial Filter Topology aux_sym_4033
open scoped InnerProductSpace

namespace aux_sym_7646

variable {N p : ℕ} {J : Type}

def aux_sym_14 {A : Type} [CommRing A] {c : ℕ} (G : J → MvPolynomial (Fin N) A) (ι : Fin c → J) (κ : Fin c → Fin N) :
    MvPolynomial (Fin N) A := (Matrix.of fun i j => pderiv (κ j) (G (ι i))).det

def aux_decl_194 (G : J → aux_sym_7951 N) : Set (Fin N → ℂ) := {x | x ≠ 0 ∧ ∀ j, eval x (G j) = 0}

def complexCoeffDef_6 (U : Set (Fin p → ℂ)) (f : (Fin p → ℂ) → aux_sym_7951 N) : Prop := ∀ α, AnalyticOnNhd ℂ (fun y => (f y).coeff α) U

structure aux_decl_738 (n d a b : ℕ) (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → aux_sym_7951 N) : Prop where
  isOpen : IsOpen U
  holo : ∀ j, complexCoeffDef_6 U fun y => G y j
  form : ∀ y ∈ U, ∀ j, (G y j).IsHomogeneous d
  smooth : ∀ y ∈ U, ∀ x ∈ aux_decl_194 (G y), ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
    eval x (aux_sym_14 (G y) ι κ) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (y, x), (∀ i, eval q.2 (G q.1 (ι i)) = 0) → ∀ j, eval q.2 (G q.1 j) = 0
  canonical : ∃ (e : ℕ) (γ : (Fin p → ℂ) → Fin N → (Fin a → Fin (n + 1) → Fin N) → aux_sym_7951 N),
    (∀ l S, complexCoeffDef_6 U fun y => γ y l S) ∧ ∀ y ∈ U, AuxNs3658 n a b e (Ideal.span (Set.range (G y))) (γ y)

def aux_sym_2737 (d : ℕ) (G : (Fin p → ℂ) → J → aux_sym_7951 N) (y v : Fin p → ℂ) : J → aux_sym_7951 N :=
  fun j => ∑ α ∈ finsetDef_141 N d, monomial α (fderiv ℂ (fun y' => (G y' j).coeff α) y v)

def complexAnalyticEventuallyDef_19 (Z : Set (Fin N → ℂ)) (f : (Fin N → ℂ) → ℂ) : Prop :=
  ∀ x ∈ Z, ∃ g : (Fin N → ℂ) → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ x' in 𝓝[Z] x, f x' = g x'

abbrev complexDef_525 : Type := lp (fun _ : ℕ => ℂ) 2

abbrev aux_sym_318 (N : ℕ) (J : Type) : Type := (J → aux_sym_7951 N) → (J → aux_sym_7951 N) →ₗ[ℂ] complexDef_525

def aux_sym_5344 (d : ℕ) (θ : aux_sym_318 N J) (G : (Fin p → ℂ) → J → aux_sym_7951 N) (y v : Fin p → ℂ) : complexDef_525 := θ (G y) (aux_sym_2737 d G y v)

def aux_sym_10069 (d : ℕ) (θ : aux_sym_318 N J) (G : (Fin p → ℂ) → J → aux_sym_7951 N) (y : Fin p → ℂ) : ℝ :=
  matrixDetComplexDef_69 fun i => aux_sym_5344 d θ G y (Pi.single i 1)

structure ComplexNormStruct3 (n d a b : ℕ) (c : ℝ) (θ : aux_sym_318 N J) : Prop where
  pos : 0 < c
  cont : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, aux_decl_738 n d a b U G → ∀ v v',
    ContinuousOn (fun y => ⟪aux_sym_5344 d θ G y v, aux_sym_5344 d θ G y v'⟫_ℂ) U
  support : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, aux_decl_738 n d a b U G → ∀ y ∈ U, 0 < aux_sym_10069 d θ G y → ∀ v,
    complexAnalyticEventuallyDef_2 (fun s => aux_sym_10069 d θ G (y + s • v)) 0 (c * ‖aux_sym_5344 d θ G y v‖ ^ 2)
  invariant : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' (g : (Fin p → ℂ) → Matrix (Fin N) (Fin N) ℂ),
    aux_decl_738 n d a b U G → aux_decl_738 n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ aux_decl_194 (G' y) ↔ (g y).mulVec x ∈ aux_decl_194 (G y)) →
      ∀ y ∈ U, ∀ v, ‖aux_sym_5344 d θ G' y v‖ = ‖aux_sym_5344 d θ G y v‖
  bound : ∃ (B : ℝ) (e e' : ℕ), ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, aux_decl_738 n d a b U G → ∀ y ∈ U, ∀ (v) (R ρ : ℝ), 1 ≤ R →
    0 ≤ ρ → (∀ j α, ‖(G y j).coeff α‖ ≤ R ∧ ‖(aux_sym_2737 d G y v j).coeff α‖ ≤ 1) →
    (∀ x ∈ aux_decl_194 (G y), ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
      ρ ≤ ‖eval x (aux_sym_14 (G y) ι κ)‖) → ‖aux_sym_5344 d θ G y v‖ * ρ ^ e' ≤ B * R ^ e

def mvpolyComplexEvalDef_27 (n d a b : ℕ) (θ : aux_sym_318 N J) : Prop := ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, aux_decl_738 n d a b U G →
  ∀ y ∈ U, ∀ v, aux_sym_5344 d θ G y v = 0 → ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, complexAnalyticEventuallyDef_19 (aux_decl_194 (G y)) (Y i)) ∧
    ∀ x ∈ aux_decl_194 (G y), (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
      ∀ j, ∑ i, eval x (pderiv i (G y j)) * Y i x = eval x (aux_sym_2737 d G y v j)

def AuxNs643 (a b : ℕ) : Prop := ∀ (N n d : ℕ) (J : Type) [Fintype J], ∃ (c : ℝ) (θ : aux_sym_318 N J),
  ComplexNormStruct3 n d a b c θ ∧ mvpolyComplexEvalDef_27 n d a b θ

end aux_sym_7646
