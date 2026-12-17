import Proofs.MvPolynomial.MvpolyMatrixDet55

noncomputable section

open Filter Topology Asymptotics Polynomial Metric
open Matrix hiding vec
open scoped InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

section Grading
variable {A : Type} [Ring A] [Algebra ℂ A]

def aux_sym_118 (n j : ℕ) : ℂ := (n : ℂ) - 2 * (j : ℂ)

def finsetAevalDef_2 (n : ℕ) (T : A) : Prop := aeval T (Lagrange.nodal (Finset.range (n + 1)) (aux_sym_118 n)) = 0

def aux_sym_297 (n k : ℕ) (T : A) : A := aeval T (Lagrange.basis (Finset.range (n + 1)) (aux_sym_118 n) k)

def aux_sym_4638 (n k : ℕ) (T : A) : A := ∑ j ∈ Finset.range k, aux_sym_297 n j T

def aux_sym_178 (n : ℕ) (T : A) : A := ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • aux_sym_297 n k T

def aux_sym_7418 (T X : A) (c : ℂ) : Prop := T * X - X * T = c • X

structure AuxStruct301 (L Λ h : A) : Prop where
  aux_sym_10223 : L * Λ - Λ * L = h
  hL : aux_sym_7418 h L 2
  hΛ : aux_sym_7418 h Λ (-2)
  nil : IsNilpotent Λ

end Grading

def complexDerivNormDef_5 : Prop := ∀ (B F : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (f : B → F) (O : Set B), IsOpen O →
    DifferentiableOn ℂ f O → ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f O

def algHomComplexListDef : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (T : A),
  (∀ T' X : A, T' * X = X * T → (∀ k, aux_sym_297 n k T' * X = X * aux_sym_297 n k T) ∧ aux_sym_178 n T' * X = X * aux_sym_178 n T) ∧
  (∀ (R : A → A → Prop) (T' : A), R 1 1 → R T T' → (∀ x x' y y', R x x' → R y y' → R (x + y) (x' + y') ∧ R (x * y) (y' * x')) →
    (∀ (c : ℝ) x x', R x x' → R ((c : ℂ) • x) ((c : ℂ) • x')) → (∀ k, R (aux_sym_297 n k T) (aux_sym_297 n k T')) ∧ R (aux_sym_178 n T) (aux_sym_178 n T')) ∧
  (finsetAevalDef_2 n T → (∀ j k, aux_sym_297 n j T * aux_sym_297 n k T = if j = k then aux_sym_297 n k T else 0) ∧ (∀ k, n < k → aux_sym_297 n k T = 0) ∧
    aux_sym_4638 n (n + 1) T = 1 ∧ (∀ k, T * aux_sym_297 n k T = aux_sym_118 n k • aux_sym_297 n k T) ∧ aux_sym_178 n T * aux_sym_178 n T = 1 ∧
    (∀ k, aux_sym_178 n T * aux_sym_297 n k T = (-1 : ℂ) ^ k • aux_sym_297 n k T) ∧
    (∀ X, aux_sym_7418 T X (-2) → aux_sym_297 n 0 T * X = 0 ∧ (∀ k, aux_sym_297 n (k + 1) T * X = X * aux_sym_297 n k T) ∧ aux_sym_178 n T * X = -(X * aux_sym_178 n T)) ∧
    (∀ X, aux_sym_7418 T X 2 → X * aux_sym_297 n 0 T = 0 ∧ (∀ k, X * aux_sym_297 n (k + 1) T = aux_sym_297 n k T * X) ∧ aux_sym_178 n T * X = -(X * aux_sym_178 n T)) ∧
    (∀ l : List A, (∀ X ∈ l, aux_sym_7418 T X (-2)) → n < l.length → l.prod = 0)) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V) (k : ℕ) (v : V), k ≤ n →
    ρ T v = aux_sym_118 n k • v → (∀ j, j ≤ n → ρ (aux_sym_297 n j T) v = if j = k then v else 0) ∧ ρ (aux_sym_178 n T) v = (-1 : ℂ) ^ k • v

def complexDef_524 : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (L Λ h X : A) (m : ℕ), AuxStruct301 L Λ h → Commute L X →
  aux_sym_7418 h X (-((m : ℂ) + 1)) → X = 0

section Period
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure AuxNs3684 {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ) (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A)
    (θ' : B → B →ₗ⋆[ℂ] A) : Prop where
  isOpen : IsOpen O
  aux_sym_8744 : ∀ t ∈ O, finsetAevalDef_2 n (N t)
  wt : ∀ t ∈ O, ∀ v, aux_sym_7418 (N t) (θ t v) (-2) ∧ aux_sym_7418 (N t) (θ' t v) 2
  deriv : ∀ s ∈ O, (fun t => N t - N s - (2 : ℂ) • (θ s (t - s) + θ' s (t - s))) =o[𝓝 s] fun t => t - s

structure AuxNs5872 {A : Type} [Ring A] [Algebra ℂ A] [Star A] (small : (B → A) → B → Prop) (n : ℕ) (O : Set B) (N : B → A)
    (θ : B → B →ₗ[ℂ] A) (U U' : B → A) : Prop where
  isOpen : IsOpen O
  aux_sym_8744 : ∀ t ∈ O, finsetAevalDef_2 n (N t) ∧ star (N t) = N t
  wt : ∀ t ∈ O, ∀ v, aux_sym_7418 (N t) (θ t v) (-2)
  inv : ∀ t ∈ O, U t * U' t = 1 ∧ U' t * U t = 1
  flat : ∀ s ∈ O, ∀ t ∈ O, star (U' t) * aux_sym_178 n (N t) * U' t = star (U' s) * aux_sym_178 n (N s) * U' s
  deriv : ∀ s ∈ O, small (fun t => U t * N t * U' t - U s * N s * U' s -
    (2 : ℂ) • (U s * (θ s (t - s) - star (θ s (t - s))) * U' s)) s

def auxDef_12699 {A : Type} [Norm A] (f : B → A) (s : B) : Prop := f =o[𝓝 s] fun t => t - s
def matrixComplexNhdsDef_5 {r : ℕ} (f : B → Matrix (Fin r) (Fin r) ℂ) (s : B) : Prop := ∀ i j, (fun t => f t i j) =o[𝓝 s] fun t => t - s

def complexEventuallyNhdsDef_25 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : B → F) (s : B) : Prop := ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t

structure MatrixLinearMapComplexStruct (n r : ℕ) (O : Set B) (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) : Prop where
  isOpen : IsOpen O
  comm : ∀ t ∈ O, ∀ v w, Commute (θ t v) (θ t w)
  nil : ∀ t ∈ O, ∀ l : List B, n < l.length → (l.map (θ t)).prod = 0
  aux_sym_8744 : ∀ t ∈ O, ∃ N, finsetAevalDef_2 n N ∧ Nᴴ = N ∧ ∀ v, aux_sym_7418 N (θ t v) (-2)
  frame : ∀ s ∈ O, ∃ (C : ℝ) (A Y : B → Matrix (Fin r) (Fin r) ℂ), 0 ≤ C ∧ A s = 1 ∧ Y s = 1 ∧
    (∀ᶠ t in 𝓝 s, AuxNs1177 (θ s (t - s)) (A t) (Y t) (C * ‖t - s‖ ^ 3)) ∧
    (∀ v i j, complexEventuallyNhdsDef_25 (fun t => ((Y t)ᴴ * θ t v * A t) i j) s) ∧ ∀ Ω ∈ 𝓗 s, complexEventuallyNhdsDef_25 (fun t => (Y t)ᴴ *ᵥ Ω t) s

inductive AuxStruct27 {r : ℕ} (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) (s : B) :
    (B → Fin r → ℂ) → Prop
  | base (Ω) : Ω ∈ 𝓗 s → AuxStruct27 θ 𝓗 s Ω
  | field (x) (v : B) : AuxStruct27 θ 𝓗 s x → AuxStruct27 θ 𝓗 s fun t => θ t v *ᵥ x t
  | add (x y) : AuxStruct27 θ 𝓗 s x → AuxStruct27 θ 𝓗 s y → AuxStruct27 θ 𝓗 s (x + y)
  | smul (x) (f : B → ℂ) : complexEventuallyNhdsDef_25 f s → AuxStruct27 θ 𝓗 s x → AuxStruct27 θ 𝓗 s fun t => f t • x t

end Period

def complexNormDef_35 (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], Prop) : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], p B

def linearMapComplexDef_35 : Prop := complexNormDef_35 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), AuxNs3684 n O N θ θ' → ∀ k, ∀ s ∈ O,
    auxDef_12699 (fun t => aux_sym_4638 n k (N t) - aux_sym_4638 n k (N s) - ((1 - aux_sym_4638 n k (N s)) * θ s (t - s) * aux_sym_4638 n k (N s) +
      aux_sym_4638 n k (N s) * θ' s (t - s) * (1 - aux_sym_4638 n k (N s)))) s

def linearMapComplexDerivDef : Prop := complexNormDef_35 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  (O : Set B) (P : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), IsOpen O → (∀ t ∈ O, P t * P t = P t) →
  (∀ s ∈ O, auxDef_12699 (fun t => P t - P s - ((1 - P s) * θ s (t - s) * P s + P s * θ' s (t - s) * (1 - P s))) s) →
    ∀ s ∈ O, ∃ G : B → A, G s = P s ∧ (∀ v, fderiv ℂ G s v = (1 - P s) * θ s v * P s) ∧
      ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ G t ∧ G t * P t = P t ∧ P t * G t = G t ∧ P s * G t = P s ∧ G t * P s = G t ∧
        ∀ v, (1 - P t) * fderiv ℂ G t v = (1 - P t) * θ t v * G t

def linearMapComplexEventuallyDef_2 : Prop := complexNormDef_35 fun B _ _ _ => ∀ (A : Type) [CStarAlgebra A] (n : ℕ) (O : Set B) (N : B → A)
  (θ : B → B →ₗ[ℂ] A) (U U' : B → A), AuxNs5872 auxDef_12699 n O N θ U U' → ∀ s ∈ O, ∃ (C : ℝ) (X Y : B → A),
    0 ≤ C ∧ X s = 1 ∧ Y s = 1 ∧ (∀ v, complexEventuallyNhdsDef_25 (fun t => star (Y t) * θ t v * X t) s) ∧
    ∀ᶠ t in 𝓝 s, star (Y t) * X t = 1 ∧ star (Y t) * aux_sym_297 n 0 (N t) = aux_sym_297 n 0 (N s) * U' s * U t * aux_sym_297 n 0 (N t) ∧
      ‖star (X t) * X t - (1 + θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3 ∧
      ‖star (Y t) * Y t - (1 - θ s (t - s) * star (θ s (t - s)) + star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3

def linearMapComplexDef_4 : Prop := complexNormDef_35 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), AuxNs3684 n O N θ θ' → ∀ s ∈ O, ∀ v w,
    Commute (θ s v) (θ s w)

def matrixLinearMapComplexDef_16 : Prop := complexNormDef_35 fun B _ _ _ => ∀ (n r : ℕ) (O : Set B) (N : B → Matrix (Fin r) (Fin r) ℂ)
  (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (U U' : B → Matrix (Fin r) (Fin r) ℂ), AuxNs5872 matrixComplexNhdsDef_5 n O N θ U U' →
    MatrixLinearMapComplexStruct n r O θ fun s => {Ω | (∀ᶠ t in 𝓝 s, N t *ᵥ Ω t = (n : ℂ) • Ω t) ∧ complexEventuallyNhdsDef_25 (fun t => U t *ᵥ Ω t) s}

def matrixLinearMapComplexDef_25 (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (_n r : ℕ) (h_step_38973 : Set B)
    (h_step_12181 : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (h_step_40327 : B → Set (B → Fin r → ℂ)), Prop) : Prop :=
  complexNormDef_35 fun B _ _ _ => ∀ n r O θ 𝓗, MatrixLinearMapComplexStruct n r O θ 𝓗 → p B n r O θ 𝓗

abbrev ev {r : ℕ} (x : Fin r → ℂ) : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 x

def complexContinuousDef_6 : Prop := matrixLinearMapComplexDef_25 fun _ _ _ _ n r O θ 𝓗 => MatrixLinearMapComplexStruct n r O θ (fun s => {x | AuxStruct27 θ 𝓗 s x}) ∧ ∀ s ∈ O,
  (∀ v w, ContinuousAt (fun t => ⟪aux_sym_317 (θ t v), aux_sym_317 (θ t w)⟫_ℂ) s) ∧
    ∀ x ∈ 𝓗 s, ∀ y ∈ 𝓗 s, ContinuousAt (fun t => ⟪ev (x t), ev (y t)⟫_ℂ) s

def complexAnalyticDef : Prop := matrixLinearMapComplexDef_25 fun B _ _ _ _ r O θ 𝓗 => ∀ (p : ℕ) (Φ : ℂ → B) (t₀ : ℂ) (x : Fin p → B → Fin r → ℂ),
  AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, x a ∈ 𝓗 (Φ t₀) ∧ ∀ v, θ (Φ t₀) v *ᵥ x a (Φ t₀) = 0) →
  0 < matrixDetComplexDef_69 (fun a => ev (x a (Φ t₀))) → complexAnalyticEventuallyDef_2 (fun t => matrixDetComplexDef_69 fun a => ev (x a (Φ t))) t₀ 0

def matrixSubmoduleComplexDef_7 : Prop := ∀ (n r p : ℕ) (N T : Matrix (Fin r) (Fin r) ℂ) (Y : Fin p → Matrix (Fin r) (Fin r) ℂ), finsetAevalDef_2 n N →
  Nᴴ = N → aux_sym_7418 N T (-2) → Orthonormal ℂ (fun a => aux_sym_317 (Y a)) → aux_sym_317 T ∈ Submodule.span ℂ (Set.range fun a => aux_sym_317 (Y a)) →
    4 / ((n : ℝ) + 1) ^ 2 * (‖aux_sym_317 T‖ ^ 2 / r) ≤ ∑ a, ‖aux_sym_317 (Tᴴ * Y a - Y a * Tᴴ)‖ ^ 2

def submoduleComplexAnalyticDef : Prop := matrixLinearMapComplexDef_25 fun B _ _ _ n r O θ _ =>
  ∀ (p : ℕ) (Φ : ℂ → B) (ξ : Fin p → ℂ → B) (t₀ : ℂ), AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, AnalyticAt ℂ (ξ a) t₀) →
    0 < matrixDetComplexDef_69 (fun a => aux_sym_317 (θ (Φ t₀) (ξ a t₀))) →
      complexAnalyticEventuallyDef_2 (fun t => matrixDetComplexDef_69 fun a => aux_sym_317 (θ (Φ t) (ξ a t))) t₀ 0 ∧
      (θ (Φ t₀) (deriv Φ t₀) ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        complexAnalyticEventuallyDef_2 (fun t => matrixDetComplexDef_69 fun a => aux_sym_317 (θ (Φ t) (ξ a t))) t₀
          (4 / ((n : ℝ) + 1) ^ 2 * (‖aux_sym_317 (θ (Φ t₀) (deriv Φ t₀))‖ ^ 2 / r)))

def complexDerivDistDef_3 : Prop := matrixLinearMapComplexDef_25 fun B _ _ _ n r O θ _ =>
  ∀ (Φ : ℂ → B) (t₀ t : ℂ) (R : ℝ), DifferentiableOn ℂ Φ (ball t₀ R) → Set.MapsTo Φ (ball t₀ R) O → t ∈ ball t₀ R →
    4 / ((n : ℝ) + 1) ^ 2 * (‖aux_sym_317 (θ (Φ t) (deriv Φ t))‖ ^ 2 / r) ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

end aux_sym_7646.aux_sym_8701
