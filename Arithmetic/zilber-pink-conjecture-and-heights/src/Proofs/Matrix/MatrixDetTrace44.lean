import Proofs.Matrix.MatrixDetSubmodule35
import Proofs.Matrix.MatrixDetTrace28
import Proofs.Convex.ConvexMvpolyMatrix3

set_option autoImplicit false
noncomputable section
namespace AuxNs383.aux_sym_3673
open Matrix Complex aux_sym_9078
open AuxNs383.AuxNs4960 (aux_sym_8406 aux_decl_194 aux_sym_192 AuxNs2406 matrixComplexDef_170 auxDef_143 AuxNs6434)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}

abbrev AuxNs4330 (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R
structure AuxStruct249 (Q : AuxNs4330 m ℤ) (g : ℕ) where
  c : Fin m → AuxNs196 g ℚ
  sp : ∀ i, aux_sym_2941 (c i)
  cl : ∀ i j, c i * c j + c j * c i = (-2 * Q i j : ℚ) • 1
  pos : 0 < g
  sig : auxDef_143 Q
section
variable (R : Type) [Field R] (K : AuxStruct249 Q g)
def aux_sym_154 (Q : AuxNs4330 m ℤ) : AuxNs4330 m R := Q.map (Int.cast : ℤ → R)
def auxDef_3651 {R : Type} [Field R] (Q : AuxNs4330 m ℤ) (A : AuxNs4330 m R) : Prop := Aᵀ * aux_sym_154 R Q + aux_sym_154 R Q * A = 0
def AuxStruct249.aux_sym_3836 : (Fin m → R) →ₗ[R] AuxNs196 g R := Fintype.linearCombination R fun i => (K.c i).map (Rat.cast : ℚ → R)
def AuxStruct249.aux_sym_7793 (A : AuxNs4330 m R) : AuxNs196 g R := (-4 : R)⁻¹ • ∑ j, K.aux_sym_3836 R ((A * (aux_sym_154 R Q)⁻¹)ᵀ j) * K.aux_sym_3836 R (Pi.single j 1)
def AuxStruct249.aux_sym_260 : Lie g := LieSubalgebra.lieSpan ℚ _ {Y | ∃ A, auxDef_3651 Q A ∧ Y = K.aux_sym_7793 ℚ A}
def AuxStruct249.aux_sym_4731 (z : Fin m → ℂ) : AuxNs196 g ℝ :=
  (-2 / (aux_sym_8406 Q z (star z)).re) • (K.aux_sym_3836 ℝ (fun i => (z i).re) * K.aux_sym_3836 ℝ fun i => (z i).im)
def AuxStruct249.lo (z : Fin m → ℂ) : aux_sym_3628 g := (K.aux_sym_3836 ℂ z).toBlocks₂₁
def AuxStruct249.aux_sym_1211 (z : Fin m → ℂ) : aux_sym_3628 g := (K.aux_sym_3836 ℂ z).toBlocks₁₁ * (K.lo z)⁻¹
def AuxStruct249.AuxNs11 : Set (Fin m → ℂ) := {z ∈ aux_decl_194 Q | ∃ τ ∈ aux_sym_5808 g, aux_sym_822 τ = K.aux_sym_4731 z}
def AuxStruct249.Lift (x : AuxNs196 g ℚ) (h : AuxNs4330 m ℤ) (ε : ℚ) : Prop :=
  ∀ v, x * K.aux_sym_3836 ℚ v = ε • K.aux_sym_3836 ℚ (aux_sym_154 ℚ h *ᵥ v) * x
def AuxStruct249.aux_sym_4509 (σ : aux_sym_3628 g → Fin m → ℂ) : Prop := (∀ i, AuxNs383.aux_sym_8435 (aux_sym_5808 g) fun τ => σ τ i) ∧
  ∀ z ∈ K.AuxNs11, ∃ t : ℂ, t ≠ 0 ∧ σ (K.aux_sym_1211 z) = t • z
def AuxStruct249.aux_sym_1895 (σ : aux_sym_3628 g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : aux_sym_3628 g) : aux_sym_3628 g := K.aux_sym_1211 (aux_sym_192 γ.1 (σ τ))
def AuxStruct249.aux_sym_4775 (σ : aux_sym_3628 g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : aux_sym_3628 g) : ℂ :=
  (K.lo (aux_sym_192 γ.1 (σ τ))).det / (K.lo (σ τ)).det
end

def auxDef_9491 : Prop := ∀ m g (Q : AuxNs4330 m ℤ) (K : AuxStruct249 Q g), Q.IsSymm ∧ Q.det ≠ 0 ∧ (∀ (R : Type) [Field R] [CharZero R],
    Function.Injective (K.aux_sym_3836 R) ∧ (∀ v, aux_sym_2941 (K.aux_sym_3836 R v) ∧ ∀ w,
      K.aux_sym_3836 R v * K.aux_sym_3836 R w + K.aux_sym_3836 R w * K.aux_sym_3836 R v = (-2 * v ⬝ᵥ aux_sym_154 R Q *ᵥ w) • 1 ∧
      (K.aux_sym_3836 R v * K.aux_sym_3836 R w).trace = -2 * g * v ⬝ᵥ aux_sym_154 R Q *ᵥ w ∧ auxDef_3651 Q ((vecMulVec v w - vecMulVec w v) * aux_sym_154 R Q) ∧
      K.aux_sym_3836 R v * K.aux_sym_3836 R w - K.aux_sym_3836 R w * K.aux_sym_3836 R v = (-4 : R) • K.aux_sym_7793 R ((vecMulVec v w - vecMulVec w v) * aux_sym_154 R Q)) ∧
    IsLinearMap R (K.aux_sym_7793 R) ∧ ∀ A, auxDef_3651 Q A → aux_sym_2941 (K.aux_sym_7793 R A) ∧
      (∀ v, K.aux_sym_7793 R A * K.aux_sym_3836 R v - K.aux_sym_3836 R v * K.aux_sym_7793 R A = K.aux_sym_3836 R (A *ᵥ v)) ∧
      K.aux_sym_7793 R A ∈ Submodule.span R {Y | ∃ v w, Y = K.aux_sym_3836 R v * K.aux_sym_3836 R w - K.aux_sym_3836 R w * K.aux_sym_3836 R v} ∧
      ∀ B, auxDef_3651 Q B → auxDef_3651 Q (A * B - B * A) ∧
        K.aux_sym_7793 R (A * B - B * A) = K.aux_sym_7793 R A * K.aux_sym_7793 R B - K.aux_sym_7793 R B * K.aux_sym_7793 R A) ∧
  (∀ Y, Y ∈ K.aux_sym_260 ↔ ∃ A, auxDef_3651 Q A ∧ Y = K.aux_sym_7793 ℚ A) ∧ (∀ Y, Y ∈ aux_sym_4713 K.aux_sym_260 ↔ ∃ A, auxDef_3651 Q A ∧ Y = K.aux_sym_7793 ℝ A) ∧
  ∀ (𝔨 : LieSubalgebra ℚ (AuxNs4330 m ℚ)) (𝔩 : Lie g), (∀ A, auxDef_3651 Q A → (A ∈ 𝔨 ↔ K.aux_sym_7793 ℚ A ∈ 𝔩)) → ∀ A : AuxNs4330 m ℝ, auxDef_3651 Q A →
    (A ∈ Submodule.span ℝ ((fun A : AuxNs4330 m ℚ => A.map (Rat.cast : ℚ → ℝ)) '' (𝔨 : Set (AuxNs4330 m ℚ))) ↔ K.aux_sym_7793 ℝ A ∈ aux_sym_4713 𝔩)
def auxDef_424 : Prop := ∀ n (Q : AuxNs4330 (n + 2) ℤ), auxDef_143 Q → ∀ z₀ ∈ aux_decl_194 Q, ∃ (g : ℕ) (K : AuxStruct249 Q g),
  ∃ z₁ ∈ connectedComponentIn (aux_decl_194 Q) z₀, ∃ τ ∈ aux_sym_5808 g, aux_sym_822 τ = K.aux_sym_4731 z₁ ∧ aux_sym_5355 K.aux_sym_260 τ = n
def auxDef_6681 : Prop := ∀ m g (Q : AuxNs4330 m ℤ) (K : AuxStruct249 Q g),
  (∀ z ∈ aux_decl_194 Q, K.aux_sym_4731 z * K.aux_sym_4731 z = -1 ∧ aux_sym_2941 (K.aux_sym_4731 z) ∧ (∀ t : ℂ, t ≠ 0 → t • z ∈ aux_decl_194 Q ∧ K.aux_sym_4731 (t • z) = K.aux_sym_4731 z) ∧
    ∃ A, auxDef_3651 Q A ∧ K.aux_sym_4731 z = (2 : ℝ) • K.aux_sym_7793 ℝ A ∧ (∀ B, matrixComplexDef_170 Q z B ↔ B = A) ∧
      ∀ v, K.aux_sym_4731 z * K.aux_sym_3836 ℝ v * K.aux_sym_4731 z = -K.aux_sym_3836 ℝ (v + (2 : ℝ) • A *ᵥ A *ᵥ v)) ∧
  (∀ z ∈ K.AuxNs11, K.aux_sym_1211 z ∈ aux_sym_5808 g ∧ aux_sym_822 (K.aux_sym_1211 z) = K.aux_sym_4731 z ∧ (K.lo z).det ≠ 0 ∧
    2 ^ g * (‖(K.lo z).det‖ * ((K.aux_sym_1211 z).map im).det) ^ 2 = (-(aux_sym_8406 Q z (star z)).re) ^ g ∧
    ∀ (δ : aux_sym_5458 g) (h : GL (Fin m) ℤ), K.Lift (aux_sym_345 δ.1) h.1 1 → aux_sym_192 h z ∈ K.AuxNs11 ∧ K.aux_sym_1211 (aux_sym_192 h z) = aux_sym_47 δ.1 (K.aux_sym_1211 z) ∧
      (K.lo (aux_sym_192 h z)).det = (den δ.1 (K.aux_sym_1211 z)).det ^ 2 * (K.lo z).det) ∧ ∃ σ, K.aux_sym_4509 σ
def auxDef_9543 : Prop := ∀ m g (Q : AuxNs4330 m ℤ) (K : AuxStruct249 Q g), ∃ C : ℝ, ∀ z ∈ aux_decl_194 Q, aux_sym_8406 Q z (star z) = -1 →
  1 + ((K.aux_sym_4731 z)ᵀ * K.aux_sym_4731 z).trace ≤ C * ‖z‖ ^ 4 ∧ ‖z‖ ^ 2 ≤ C * (1 + ((K.aux_sym_4731 z)ᵀ * K.aux_sym_4731 z).trace)
def auxDef_2286 : Prop := ∀ m g (Q : AuxNs4330 m ℤ) (K : AuxStruct249 Q g), K.aux_sym_1211 '' K.AuxNs11 = aux_sym_108 K.aux_sym_260 ∧
  ∀ z ∈ K.AuxNs11, connectedComponentIn (aux_decl_194 Q) z = K.AuxNs11
def aux_sym_4261 : Prop := ∀ m g (Q : AuxNs4330 m ℤ) (K : AuxStruct249 Q g) (h : GL (Fin m) ℤ), h.1ᵀ * Q * h.1 = Q →
  ∃ (x : AuxNs196 g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧ K.Lift x h.1 ε ∧
    (∀ z, K.aux_sym_4731 (aux_sym_192 h z) = toR x * K.aux_sym_4731 z * (toR x)⁻¹) ∧ ∃ φ : K.aux_sym_260 ≃ₗ⁅ℚ⁆ K.aux_sym_260, ∀ A, (φ A).1 = x * A.1 * x⁻¹
def AuxStruct134 : Prop := ∀ m g (Q : AuxNs4330 m ℤ) (K : AuxStruct249 Q g), K.AuxNs11.Nonempty → ∃ F : Finset (GL (Fin m) ℤ), ∀ h, AuxNs2406 Q K.AuxNs11 h →
  ∃ h' ∈ F, AuxNs2406 Q K.AuxNs11 h' ∧ ∃ δ : aux_sym_5458 g, K.Lift (aux_sym_345 δ.1) (h * h'⁻¹).1 1
def aux_sym_1559 : Prop := ∀ m g (Q : AuxNs4330 m ℤ) (K : AuxStruct249 Q g) (N : ℕ), 0 < N → ∀ z ∈ K.AuxNs11, ∃ N' : ℕ, 0 < N' ∧ ∀ δ : aux_sym_5458 g,
  AuxNs1940 N' δ.1 1 → aux_sym_47 δ.1 (K.aux_sym_1211 z) ∈ K.aux_sym_1211 '' K.AuxNs11 → ∃ h : GL (Fin m) ℤ, AuxNs2406 Q K.AuxNs11 h ∧
    (∀ i j, (N : ℤ) ∣ (h.1 - 1) i j) ∧ K.Lift (aux_sym_345 δ.1) h.1 1
def auxDef_12049 : Prop := ∀ m g (Q : AuxNs4330 m ℤ) (K : AuxStruct249 Q g) G, AuxNs4960.AuxNs248 Q K.AuxNs11 G → ∀ z ∈ K.AuxNs11,
  ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ : aux_sym_5458 g, K.Lift (aux_sym_345 δ.1) γ.1.1 1) ∧
    ∀ δ : aux_sym_5458 g, AuxNs1940 N δ.1 1 → aux_sym_47 δ.1 (K.aux_sym_1211 z) ∈ K.aux_sym_1211 '' K.AuxNs11 → ∃ γ ∈ G₀, K.Lift (aux_sym_345 δ.1) γ.1.1 1
def auxDef_8773 : Prop := ∀ m g (Q : AuxNs4330 m ℤ) (K : AuxStruct249 Q g) G σ, AuxNs4960.AuxNs248 Q K.AuxNs11 G → K.AuxNs11.Nonempty → K.aux_sym_4509 σ →
  aux_sym_2482 K.aux_sym_260 (K.aux_sym_1895 σ G) (K.aux_sym_4775 σ G) 2
def auxDef_12483 : Prop := ∀ m g (Q : AuxNs4330 m ℤ) (K : AuxStruct249 Q g) (G : Subgroup (GL (Fin m) ℤ)) σ (Λ : Subgroup G) (n : ℕ), (∀ γ ∈ G, AuxNs2406 Q K.AuxNs11 γ) → K.aux_sym_4509 σ →
  AuxNs6434 (aux_sym_108 K.aux_sym_260) (AuxNs383.aux_sym_4531 K.aux_sym_260 (K.aux_sym_1895 σ G) (K.aux_sym_4775 σ G) 2 Λ) (AuxNs383.AuxNs5216 K.aux_sym_260 (K.aux_sym_1895 σ G) Λ)
    (fun τ τ' => ∃ γ ∈ Λ, τ' = K.aux_sym_1895 σ G γ τ) n →
  AuxNs6434 K.AuxNs11 (AuxNs4960.aux_sym_4531 Q K.AuxNs11 (Λ.map G.subtype)) (AuxNs4960.AuxNs5216 Q K.AuxNs11 (Λ.map G.subtype)) (AuxNs4960.Eqv (Λ.map G.subtype)) n
def auxDef_13247 : Prop := ∀ (A B : Type) (X : Set A) (Y : Set B) (φ : A → B) 𝓕 𝓖 (S : Set A → Prop) (T : Set B → Prop)
  (R : A → A → Prop) (R' : B → B → Prop) (n : ℕ), φ '' X = Y →
  (∀ f ∈ 𝓕, ∃ f' ∈ 𝓖, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) → (∀ f' ∈ 𝓖, ∃ f ∈ 𝓕, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) →
  (∀ W, S W ↔ ∃ W', T W' ∧ W = X ∩ φ ⁻¹' W') → (∀ p ∈ X, ∀ q, R p q ↔ q ∈ X ∧ R' (φ p) (φ q)) →
  AuxNs6434 Y 𝓖 T R' n → AuxNs6434 X 𝓕 S R n

end AuxNs383.aux_sym_3673
