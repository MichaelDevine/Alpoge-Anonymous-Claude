import Proofs.MvPolynomial.MvpolyMatrixTrace7

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def matrixComplexDerivDef_4 (u : aux_sym_3628 g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ aux_sym_5808 g}
structure ComplexNormStruct2 (M b : ℕ) (u : aux_sym_3628 g → ℂ) : Prop where
  aux_sym_5811 : matrixComplexDerivDef_4 u
  inv : ∀ τ ∈ aux_sym_5808 g, ∀ τ' ∈ aux_sym_5808 g, ∀ s : ℂ, aux_sym_9136 M τ' = s • aux_sym_9136 M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ aux_sym_5808 g, ‖u τ‖ ≤ C * ‖aux_sym_9136 M τ‖ ^ b
def aux_sym_4076 (M : ℕ) (T : Finset (aux_sym_6119 g M)) (τ : aux_sym_3628 g) : ℂ := ∏ i ∈ T, aux_sym_9136 M τ i
def AuxNs465 (g : ℕ) (c c' η : ℝ) : Prop := ∀ (U : Submodule ℝ (AuxNs196 g ℝ)) (J₀ : AuxNs196 g ℝ), ∃ R : ℝ,
  ∀ τ : aux_sym_3628 g, AuxNs143 c τ → aux_sym_822 τ - J₀ ∈ U → R ≤ sumDef_219 τ → ∃ S : Matrix (Fin g) (Fin g) ℝ,
    aux_sym_209 S ∈ U ∧ η * sumDef_219 τ ≤ S.trace ∧ ∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ,
      B.IsSymm ∧ AuxNs143 c' (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))
def AuxNs5727 (g M : ℕ) (𝒯 : Finset (Finset (aux_sym_6119 g M))) : Prop := 0 < M ∧ 4 ∣ M ∧ ∃ c c' η : ℝ,
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ (∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ)) ∧ AuxNs465 g c c' η ∧ Base g M c' 𝒯
def auxDef_1590 : Prop := ∀ g, AuxNs1460 fun M => ∃ 𝒯, AuxNs5727 g M 𝒯
structure AuxStruct121 (X : Set (aux_sym_3628 g)) (τ₀ : aux_sym_3628 g) (m : ℕ) (D : Set (Fin m → ℂ)) (Φ : (Fin m → ℂ) → aux_sym_3628 g) : Prop where
  op : IsOpen D
  conv : Convex ℝ D
  zero : (0 : Fin m → ℂ) ∈ D
  val : Φ 0 = τ₀
  aux_sym_5811 : DifferentiableOn ℂ (fun w i j => Φ w i j) D
  aux_sym_4418 : Φ '' D = X
  inv : ∃ Ψ : aux_sym_3628 g → Fin m → ℂ, ContinuousOn Ψ (aux_sym_5808 g) ∧ ∀ w ∈ D, Ψ (Φ w) = w
  aux_sym_8220 : Function.Injective (fderiv ℂ (fun w i j => Φ w i j) 0)
def aux_decl_194 {κ : Type} (b : κ → ℕ) (u : κ → aux_sym_3628 g → ℂ) (X : Set (aux_sym_3628 g)) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ τ ∈ X, ∀ i, x i = s ^ b i * u i τ}

def auxDef_12978 : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (f : (Fin n → ℂ) → κ → ℂ) (D : Set (Fin n → ℂ)),
  IsOpen D → DifferentiableOn ℂ f D → ContDiffOn ℂ 1 f D
def auxDef_1447 : Prop := auxDef_12978 → mvpolyIdealComplexDef_48
def AuxNs76 : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' η : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < η ∧ AuxNs465 g c c' η
def auxDef_10366 : Prop := auxDef_369 → auxDef_12687 → AuxNs76 → auxDef_1590
def aux_sym_10 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 →
  (∀ γ : aux_sym_5458 g, γ ∈ aux_sym_472 g M ↔ ∀ τ ∈ aux_sym_5808 g, aux_sym_5591 (aux_sym_9136 M τ) (aux_sym_9136 M (aux_sym_47 γ.1 τ))) ∧
  (aux_sym_472 g M).Normal ∧ (aux_sym_472 g M).FiniteIndex ∧ (∀ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ ≠ 0) ∧
  (∀ (γ : aux_sym_5458 g) W, aux_sym_223 (complexDef_327 M) W → aux_sym_223 (complexDef_327 M) (aux_sym_47 γ.1 '' W)) ∧
  (∀ W, aux_sym_223 (complexDef_327 M) W → aux_sym_1032 (aux_sym_472 g M) W = W) ∧
  (∀ (γ : aux_sym_5458 g), ∀ τ ∈ aux_sym_5808 g, ‖aux_sym_9136 M (aux_sym_47 γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖aux_sym_9136 M τ‖ ^ 2) ∧
  ∀ k (P : MvPolynomial (aux_sym_6119 g M) ℂ), P.IsHomogeneous k → ComplexNormStruct2 M k fun τ => eval (aux_sym_9136 M τ) P
def aux_sym_8971 : Prop := ∀ g (𝔩 : Lie g) τ₀, aux_sym_5787 𝔩 τ₀ → ∃ D Φ, AuxStruct121 (aux_sym_179 𝔩 τ₀) τ₀ (aux_sym_5355 𝔩 τ₀) D Φ
def aux_sym_705 : Prop := ∀ (m : ℕ) (D : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  DifferentiableOn ℂ f D → (∀ w ∈ D, (∀ᶠ w' in nhds w, f w' = 0) → ∀ w' ∈ D, f w' = 0) ∧
  ∀ f', DifferentiableOn ℂ f' D → (∀ w ∈ D, f w * f' w = 0) → (∀ w ∈ D, f w = 0) ∨ ∀ w ∈ D, f' w = 0
def aux_sym_8648 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, aux_sym_5787 𝔩 τ₀ → ∀ T ∈ 𝒯, ∃ K ⊆ aux_sym_179 𝔩 τ₀, IsCompact K ∧
  ∀ (k : ℕ) (u : aux_sym_3628 g → ℂ) (s : ℝ), ComplexNormStruct2 M k u → 0 ≤ s →
    (∀ τ ∈ aux_sym_179 𝔩 τ₀, ‖aux_sym_4076 M T τ ^ (k + 1) * u τ‖ ≤ s * ‖aux_sym_9136 M τ‖ ^ (4 ^ g * (k + 1) + k)) →
    ∀ τ ∈ aux_sym_179 𝔩 τ₀, τ ∈ aux_sym_1032 (aux_sym_472 g M) K ∨
      ‖aux_sym_4076 M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖aux_sym_9136 M τ‖ ^ (4 ^ g * (k + 1) + k)
def complexDerivDistDef_7 : Prop := ∀ (f : ℂ → ℂ) (L : ℕ) (ρ s ε : ℝ), 0 < L → 0 < ρ → ρ ≤ 1 / 2 →
  DifferentiableOn ℂ f (Metric.ball 0 2) → (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ s) →
  (∀ l : Fin L, ‖f (ρ * ex ((l : ℕ) / L))‖ ≤ ε) → ∀ z : ℂ, ‖z‖ ≤ ρ → ‖f z‖ ≤ 5 * L * ε + 4 * ρ ^ L * s
def aux_sym_5345 : Prop := ∀ (m : ℕ) (D K : Set (Fin m → ℂ)) (w : (Fin m → ℂ) → ℝ), IsOpen D → IsCompact K → K ⊆ D →
  ContinuousOn w D → (∀ x ∈ D, 0 < w x) → ∃ C : ℕ, ∀ n : ℕ, ∃ E : Finset (Fin m → ℂ), ↑E ⊆ D ∧
    E.card ≤ C * (n + 1) ^ m ∧ ∀ (f : (Fin m → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f D → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ D, ‖f x‖ ≤ s * w x ^ n) → ∀ x ∈ K, ‖f x‖ ≤ s / 2 * w x ^ n
def auxDef_10271 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, aux_sym_5787 𝔩 τ₀ → ∃ C : ℕ, ∀ k : ℕ,
  ∃ E : Finset (aux_sym_3628 g), ↑E ⊆ aux_sym_179 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ aux_sym_5355 𝔩 τ₀ ∧
    ∀ u, ComplexNormStruct2 M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ aux_sym_179 𝔩 τ₀, u τ = 0
def aux_sym_10471 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, aux_sym_5787 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → aux_sym_3628 g → ℂ), (∀ i, ComplexNormStruct2 M (b i) (u i)) → (vanishingIdeal ℂ (aux_decl_194 b u (aux_sym_179 𝔩 τ₀))).IsPrime ∧
    ∀ q : Fin (aux_sym_5355 𝔩 τ₀ + 1 + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (aux_sym_5355 𝔩 τ₀ + 1 + 1)) ℂ,
      R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (aux_decl_194 b u (aux_sym_179 𝔩 τ₀))
def aux_sym_672 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ ε : ℝ, 0 < ε → ∃ K ⊆ aux_sym_5808 g, IsCompact K ∧
  ∀ T ∈ 𝒯, ∀ τ ∈ aux_sym_5808 g, ε * ‖aux_sym_9136 M τ‖ ^ 4 ^ g ≤ ‖aux_sym_4076 M T τ‖ → τ ∈ aux_sym_1032 (aux_sym_472 g M) K
def AuxNs6134 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ (X : Set (aux_sym_3628 g)) τ₀ m D Φ, X ⊆ aux_sym_5808 g → AuxStruct121 X τ₀ m D Φ →
  (∀ u, matrixComplexDerivDef_4 u → DifferentiableOn ℂ (fun w => u (Φ w)) D) ∧ ∀ s : ℂ, s ≠ 0 → Function.Injective
    (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (s + w 0) • aux_sym_9136 M (Φ (Fin.tail w))) 0)
def auxDef_10560 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, aux_sym_5787 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → aux_sym_3628 g → ℂ), (∀ i, ComplexNormStruct2 M (b i) (u i)) →
  let A := aux_decl_194 (Sum.elim (fun _ => 1) b) (Sum.elim (fun i τ => aux_sym_9136 M τ i) u) (aux_sym_179 𝔩 τ₀)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def aux_sym_3867 : Prop := ∀ (m : ℕ) (κ : Type) [Fintype κ] (f : (Fin m → ℂ) → κ → ℂ) (r : ℝ), 0 < r →
  DifferentiableOn ℂ f (Metric.ball 0 r) → Function.Injective (fderiv ℂ f 0) → ∃ j : Fin m → κ,
    ∀ P : MvPolynomial (Fin m) ℂ, (∀ w ∈ Metric.ball (0 : Fin m → ℂ) r, eval (fun i => f w (j i)) P = 0) → P = 0

end aux_sym_9078
