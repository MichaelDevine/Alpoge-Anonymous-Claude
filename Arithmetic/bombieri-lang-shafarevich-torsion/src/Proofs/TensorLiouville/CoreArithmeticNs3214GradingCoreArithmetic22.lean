import Proofs.MatrixLinear.CoreArithmeticNs3214SuppCoeff

noncomputable section

open Filter Topology Asymptotics Polynomial Metric
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

section Grading
variable {A : Type} [Ring A] [Algebra ℂ A]

def coreArithmeticDef_22 (n j : ℕ) : ℂ := (n : ℂ) - 2 * (j : ℂ)

def IsTensorLiouvilleEqZeroPred2 (n : ℕ) (T : A) : Prop := aeval T (Lagrange.nodal (Finset.range (n + 1)) (coreArithmeticDef_22 n)) = 0

def card_abs_prod_le_lem (n k : ℕ) (T : A) : A := aeval T (Lagrange.basis (Finset.range (n + 1)) (coreArithmeticDef_22 n) k)

def convexMeasureDef_370 (n k : ℕ) (T : A) : A := ∑ j ∈ Finset.range k, card_abs_prod_le_lem n j T

def sumDef_8 (n : ℕ) (T : A) : A := ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • card_abs_prod_le_lem n k T

def ConvexMeasureNs1494 (T X : A) (c : ℂ) : Prop := T * X - X * T = c • X

structure TensorLiouvilleStruct50 (L Λ h : A) : Prop where
  prop_fld_2216 : L * Λ - Λ * L = h
  hL : ConvexMeasureNs1494 h L 2
  hΛ : ConvexMeasureNs1494 h Λ (-2)
  nil : IsNilpotent Λ

end Grading

def DiffOnDiffStruct4 : Prop := ∀ (B F : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (f : B → F) (O : Set B), IsOpen O →
    DifferentiableOn ℂ f O → ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f O

def TensorLiouvilleStruct28 : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (T : A),
  (∀ T' X : A, T' * X = X * T → (∀ k, card_abs_prod_le_lem n k T' * X = X * card_abs_prod_le_lem n k T) ∧ sumDef_8 n T' * X = X * sumDef_8 n T) ∧
  (∀ (R : A → A → Prop) (T' : A), R 1 1 → R T T' → (∀ x x' y y', R x x' → R y y' → R (x + y) (x' + y') ∧ R (x * y) (y' * x')) →
    (∀ (c : ℝ) x x', R x x' → R ((c : ℂ) • x) ((c : ℂ) • x')) → (∀ k, R (card_abs_prod_le_lem n k T) (card_abs_prod_le_lem n k T')) ∧ R (sumDef_8 n T) (sumDef_8 n T')) ∧
  (IsTensorLiouvilleEqZeroPred2 n T → (∀ j k, card_abs_prod_le_lem n j T * card_abs_prod_le_lem n k T = if j = k then card_abs_prod_le_lem n k T else 0) ∧ (∀ k, n < k → card_abs_prod_le_lem n k T = 0) ∧
    convexMeasureDef_370 n (n + 1) T = 1 ∧ (∀ k, T * card_abs_prod_le_lem n k T = coreArithmeticDef_22 n k • card_abs_prod_le_lem n k T) ∧ sumDef_8 n T * sumDef_8 n T = 1 ∧
    (∀ k, sumDef_8 n T * card_abs_prod_le_lem n k T = (-1 : ℂ) ^ k • card_abs_prod_le_lem n k T) ∧
    (∀ X, ConvexMeasureNs1494 T X (-2) → card_abs_prod_le_lem n 0 T * X = 0 ∧ (∀ k, card_abs_prod_le_lem n (k + 1) T * X = X * card_abs_prod_le_lem n k T) ∧ sumDef_8 n T * X = -(X * sumDef_8 n T)) ∧
    (∀ X, ConvexMeasureNs1494 T X 2 → X * card_abs_prod_le_lem n 0 T = 0 ∧ (∀ k, X * card_abs_prod_le_lem n (k + 1) T = card_abs_prod_le_lem n k T * X) ∧ sumDef_8 n T * X = -(X * sumDef_8 n T)) ∧
    (∀ l : List A, (∀ X ∈ l, ConvexMeasureNs1494 T X (-2)) → n < l.length → l.prod = 0)) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V) (k : ℕ) (v : V), k ≤ n →
    ρ T v = coreArithmeticDef_22 n k • v → (∀ j, j ≤ n → ρ (card_abs_prod_le_lem n j T) v = if j = k then v else 0) ∧ ρ (sumDef_8 n T) v = (-1 : ℂ) ^ k • v

def TensorLiouvilleStruct42 : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (L Λ h X : A) (m : ℕ), TensorLiouvilleStruct50 L Λ h → Commute L X →
  ConvexMeasureNs1494 h X (-((m : ℂ) + 1)) → X = 0

section Period
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure ConvexMeasureNs1152 {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ) (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A)
    (θ' : B → B →ₗ⋆[ℂ] A) : Prop where
  isOpen : IsOpen O
  matrixLinearDef_1292 : ∀ t ∈ O, IsTensorLiouvilleEqZeroPred2 n (N t)
  wt : ∀ t ∈ O, ∀ v, ConvexMeasureNs1494 (N t) (θ t v) (-2) ∧ ConvexMeasureNs1494 (N t) (θ' t v) 2
  deriv : ∀ s ∈ O, (fun t => N t - N s - (2 : ℂ) • (θ s (t - s) + θ' s (t - s))) =o[𝓝 s] fun t => t - s

structure MatrixLinearNs2484 {A : Type} [Ring A] [Algebra ℂ A] [Star A] (small : (B → A) → B → Prop) (n : ℕ) (O : Set B) (N : B → A)
    (θ : B → B →ₗ[ℂ] A) (U U' : B → A) : Prop where
  isOpen : IsOpen O
  matrixLinearDef_1292 : ∀ t ∈ O, IsTensorLiouvilleEqZeroPred2 n (N t) ∧ star (N t) = N t
  wt : ∀ t ∈ O, ∀ v, ConvexMeasureNs1494 (N t) (θ t v) (-2)
  inv : ∀ t ∈ O, U t * U' t = 1 ∧ U' t * U t = 1
  flat : ∀ s ∈ O, ∀ t ∈ O, star (U' t) * sumDef_8 n (N t) * U' t = star (U' s) * sumDef_8 n (N s) * U' s
  deriv : ∀ s ∈ O, small (fun t => U t * N t * U' t - U s * N s * U' s -
    (2 : ℂ) • (U s * (θ s (t - s) - star (θ s (t - s))) * U' s)) s

def IsExpAbsExistsPred16 {A : Type} [Norm A] (f : B → A) (s : B) : Prop := f =o[𝓝 s] fun t => t - s
def IsMatrixEqPred38 {r : ℕ} (f : B → Matrix (Fin r) (Fin r) ℂ) (s : B) : Prop := ∀ i j, (fun t => f t i j) =o[𝓝 s] fun t => t - s

def IsMatrixLinearEventuallyPred26 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : B → F) (s : B) : Prop := ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t

structure MatrixStruct64 (n r : ℕ) (O : Set B) (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) : Prop where
  isOpen : IsOpen O
  comm : ∀ t ∈ O, ∀ v w, Commute (θ t v) (θ t w)
  nil : ∀ t ∈ O, ∀ l : List B, n < l.length → (l.map (θ t)).prod = 0
  matrixLinearDef_1292 : ∀ t ∈ O, ∃ N, IsTensorLiouvilleEqZeroPred2 n N ∧ Nᴴ = N ∧ ∀ v, ConvexMeasureNs1494 N (θ t v) (-2)
  frame : ∀ s ∈ O, ∃ (C : ℝ) (A Y : B → Matrix (Fin r) (Fin r) ℂ), 0 ≤ C ∧ A s = 1 ∧ Y s = 1 ∧
    (∀ᶠ t in 𝓝 s, TorusFourierNs6 (θ s (t - s)) (A t) (Y t) (C * ‖t - s‖ ^ 3)) ∧
    (∀ v i j, IsMatrixLinearEventuallyPred26 (fun t => ((Y t)ᴴ * θ t v * A t) i j) s) ∧ ∀ Ω ∈ 𝓗 s, IsMatrixLinearEventuallyPred26 (fun t => (Y t)ᴴ *ᵥ Ω t) s

inductive GeneralPosition {r : ℕ} (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) (s : B) :
    (B → Fin r → ℂ) → Prop
  | base (Ω) : Ω ∈ 𝓗 s → GeneralPosition θ 𝓗 s Ω
  | field (x) (v : B) : GeneralPosition θ 𝓗 s x → GeneralPosition θ 𝓗 s fun t => θ t v *ᵥ x t
  | add (x y) : GeneralPosition θ 𝓗 s x → GeneralPosition θ 𝓗 s y → GeneralPosition θ 𝓗 s (x + y)
  | smul (x) (f : B → ℂ) : IsMatrixLinearEventuallyPred26 f s → GeneralPosition θ 𝓗 s x → GeneralPosition θ 𝓗 s fun t => f t • x t

end Period

def TensorLiouvilleStruct46 (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], Prop) : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], p B

def IsTensorLiouvilleMemPred12 : Prop := TensorLiouvilleStruct46 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), ConvexMeasureNs1152 n O N θ θ' → ∀ k, ∀ s ∈ O,
    IsExpAbsExistsPred16 (fun t => convexMeasureDef_370 n k (N t) - convexMeasureDef_370 n k (N s) - ((1 - convexMeasureDef_370 n k (N s)) * θ s (t - s) * convexMeasureDef_370 n k (N s) +
      convexMeasureDef_370 n k (N s) * θ' s (t - s) * (1 - convexMeasureDef_370 n k (N s)))) s

def IsDiffDerivEventuallyPred : Prop := TensorLiouvilleStruct46 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  (O : Set B) (P : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), IsOpen O → (∀ t ∈ O, P t * P t = P t) →
  (∀ s ∈ O, IsExpAbsExistsPred16 (fun t => P t - P s - ((1 - P s) * θ s (t - s) * P s + P s * θ' s (t - s) * (1 - P s))) s) →
    ∀ s ∈ O, ∃ G : B → A, G s = P s ∧ (∀ v, fderiv ℂ G s v = (1 - P s) * θ s v * P s) ∧
      ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ G t ∧ G t * P t = P t ∧ P t * G t = G t ∧ P s * G t = P s ∧ G t * P s = G t ∧
        ∀ v, (1 - P t) * fderiv ℂ G t v = (1 - P t) * θ t v * G t

def IsNormEventuallyPred8 : Prop := TensorLiouvilleStruct46 fun B _ _ _ => ∀ (A : Type) [CStarAlgebra A] (n : ℕ) (O : Set B) (N : B → A)
  (θ : B → B →ₗ[ℂ] A) (U U' : B → A), MatrixLinearNs2484 IsExpAbsExistsPred16 n O N θ U U' → ∀ s ∈ O, ∃ (C : ℝ) (X Y : B → A),
    0 ≤ C ∧ X s = 1 ∧ Y s = 1 ∧ (∀ v, IsMatrixLinearEventuallyPred26 (fun t => star (Y t) * θ t v * X t) s) ∧
    ∀ᶠ t in 𝓝 s, star (Y t) * X t = 1 ∧ star (Y t) * card_abs_prod_le_lem n 0 (N t) = card_abs_prod_le_lem n 0 (N s) * U' s * U t * card_abs_prod_le_lem n 0 (N t) ∧
      ‖star (X t) * X t - (1 + θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3 ∧
      ‖star (Y t) * Y t - (1 - θ s (t - s) * star (θ s (t - s)) + star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3

def IsTensorLiouvilleMemPred : Prop := TensorLiouvilleStruct46 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), ConvexMeasureNs1152 n O N θ θ' → ∀ s ∈ O, ∀ v w,
    Commute (θ s v) (θ s w)

def IsMatrixAbsEventuallyPred2 : Prop := TensorLiouvilleStruct46 fun B _ _ _ => ∀ (n r : ℕ) (O : Set B) (N : B → Matrix (Fin r) (Fin r) ℂ)
  (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (U U' : B → Matrix (Fin r) (Fin r) ℂ), MatrixLinearNs2484 IsMatrixEqPred38 n O N θ U U' →
    MatrixStruct64 n r O θ fun s => {Ω | (∀ᶠ t in 𝓝 s, N t *ᵥ Ω t = (n : ℂ) • Ω t) ∧ IsMatrixLinearEventuallyPred26 (fun t => U t *ᵥ Ω t) s}

def IsMatrixPropPred46 (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (_n r : ℕ) (h_step_hyp_44118 : Set B)
    (h_step_hyp_13814 : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (h_step_hyp_45666 : B → Set (B → Fin r → ℂ)), Prop) : Prop :=
  TensorLiouvilleStruct46 fun B _ _ _ => ∀ n r O θ 𝓗, MatrixStruct64 n r O θ 𝓗 → p B n r O θ 𝓗

abbrev ev {r : ℕ} (x : Fin r → ℂ) : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 x

def IsContAbsMemPred2 : Prop := IsMatrixPropPred46 fun _ _ _ _ n r O θ 𝓗 => MatrixStruct64 n r O θ (fun s => {x | GeneralPosition θ 𝓗 s x}) ∧ ∀ s ∈ O,
  (∀ v w, ContinuousAt (fun t => ⟪suppCoeffDef (θ t v), suppCoeffDef (θ t w)⟫_ℂ) s) ∧
    ∀ x ∈ 𝓗 s, ∀ y ∈ 𝓗 s, ContinuousAt (fun t => ⟪ev (x t), ev (y t)⟫_ℂ) s

def IsTensorLiouvilleEqZeroPred : Prop := IsMatrixPropPred46 fun B _ _ _ _ r O θ 𝓗 => ∀ (p : ℕ) (Φ : ℂ → B) (t₀ : ℂ) (x : Fin p → B → Fin r → ℂ),
  AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, x a ∈ 𝓗 (Φ t₀) ∧ ∀ v, θ (Φ t₀) v *ᵥ x a (Φ t₀) = 0) →
  0 < matrixDetDef_84 (fun a => ev (x a (Φ t₀))) → IsEuclidExpNormEventuallyPred (fun t => matrixDetDef_84 fun a => ev (x a (Φ t))) t₀ 0

def IsSubmoduleMatrixNormLePred : Prop := ∀ (n r p : ℕ) (N T : Matrix (Fin r) (Fin r) ℂ) (Y : Fin p → Matrix (Fin r) (Fin r) ℂ), IsTensorLiouvilleEqZeroPred2 n N →
  Nᴴ = N → ConvexMeasureNs1494 N T (-2) → Orthonormal ℂ (fun a => suppCoeffDef (Y a)) → suppCoeffDef T ∈ Submodule.span ℂ (Set.range fun a => suppCoeffDef (Y a)) →
    4 / ((n : ℝ) + 1) ^ 2 * (‖suppCoeffDef T‖ ^ 2 / r) ≤ ∑ a, ‖suppCoeffDef (Tᴴ * Y a - Y a * Tᴴ)‖ ^ 2

def IsSubmoduleDerivLtPred : Prop := IsMatrixPropPred46 fun B _ _ _ n r O θ _ =>
  ∀ (p : ℕ) (Φ : ℂ → B) (ξ : Fin p → ℂ → B) (t₀ : ℂ), AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, AnalyticAt ℂ (ξ a) t₀) →
    0 < matrixDetDef_84 (fun a => suppCoeffDef (θ (Φ t₀) (ξ a t₀))) →
      IsEuclidExpNormEventuallyPred (fun t => matrixDetDef_84 fun a => suppCoeffDef (θ (Φ t) (ξ a t))) t₀ 0 ∧
      (θ (Φ t₀) (deriv Φ t₀) ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        IsEuclidExpNormEventuallyPred (fun t => matrixDetDef_84 fun a => suppCoeffDef (θ (Φ t) (ξ a t))) t₀
          (4 / ((n : ℝ) + 1) ^ 2 * (‖suppCoeffDef (θ (Φ t₀) (deriv Φ t₀))‖ ^ 2 / r)))

def IsDiffOnDiffDerivLePred : Prop := IsMatrixPropPred46 fun B _ _ _ n r O θ _ =>
  ∀ (Φ : ℂ → B) (t₀ t : ℂ) (R : ℝ), DifferentiableOn ℂ Φ (ball t₀ R) → Set.MapsTo Φ (ball t₀ R) O → t ∈ ball t₀ R →
    4 / ((n : ℝ) + 1) ^ 2 * (‖suppCoeffDef (θ (Φ t) (deriv Φ t))‖ ^ 2 / r) ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

end ProjectiveVarieties.CoreArithmeticNs3214
