import Proofs.Matrix.MatrixDetSubmodule2

noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev aux_sym_6975 (g : ℕ) := Fin g ⊕ Fin g
abbrev Lie (g : ℕ) := LieSubalgebra ℚ (AuxNs196 g ℚ)
abbrev aux_sym_6119 (g M : ℕ) := aux_sym_6975 g → Fin M
abbrev aux_decl_822 (g : ℕ) (R : Type) := Matrix (aux_sym_6975 g × aux_sym_6975 g) (aux_sym_6975 g × aux_sym_6975 g) R
variable {g : ℕ}

def ex (z : ℂ) : ℂ := exp (2 * Real.pi * I * z)
def aux_sym_5344 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def aux_sym_9136 (M : ℕ) (τ : aux_sym_3628 g) (c : aux_sym_6119 g M) : ℂ := aux_sym_5344 τ fun i => ((c i : ℕ) : ℚ) / M
def mvpolyComplexCoeffDef_4 (K : Set ℂ) (M : ℕ) : Set (aux_sym_3628 g → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial (aux_sym_6119 g M) ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
    f = fun τ => eval (aux_sym_9136 M τ) P}
def complexDef_327 (M : ℕ) : Set (aux_sym_3628 g → ℂ) := mvpolyComplexCoeffDef_4 Set.univ M
def aux_sym_5591 {κ : Type} (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x
def aux_sym_472 (g M : ℕ) : Subgroup (aux_sym_5458 g) :=
  Subgroup.closure {γ | ∀ τ ∈ aux_sym_5808 g, aux_sym_5591 (aux_sym_9136 M τ) (aux_sym_9136 M (aux_sym_47 γ.1 τ))}
def aux_sym_1032 (Γ : Subgroup (aux_sym_5458 g)) (X : Set (aux_sym_3628 g)) : Set (aux_sym_3628 g) := {τ | ∃ γ ∈ Γ, ∃ τ' ∈ X, τ = aux_sym_47 γ.1 τ'}
def AuxNs1460 (P : ℕ → Prop) : Prop := ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
def aux_sym_177 (M : ℕ) (c₀ : aux_sym_6119 g M) (τ : aux_sym_3628 g) (c : aux_sym_6119 g M) : ℂ := aux_sym_9136 M τ c / aux_sym_9136 M τ c₀
def AuxNs823 (F : Subfield ℂ) (M d : ℕ) (τ : aux_sym_3628 g) : Prop :=
  ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ Module.finrank F L ≤ d ∧
    ∀ c₀ c, aux_sym_177 M c₀ τ c ∈ L
def complexDef_601 (α : AuxNs196 g ℚ) (τ : aux_sym_3628 g) : aux_sym_3628 g :=
  ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₂) *
    ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂)⁻¹
def AuxNs143 (c : ℝ) (τ : aux_sym_3628 g) : Prop :=
  τ ∈ aux_sym_5808 g ∧ (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧ ∀ i j, |(τ i j).re| ≤ 1 / 2

def aux_sym_822 (τ : aux_sym_3628 g) : AuxNs196 g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def toR (A : AuxNs196 g ℚ) : AuxNs196 g ℝ := A.map (Rat.cast : ℚ → ℝ)
def aux_sym_345 (A : AuxNs196 g ℤ) : AuxNs196 g ℚ := A.map (Int.cast : ℤ → ℚ)
def aux_sym_2941 {R : Type} [CommRing R] (A : AuxNs196 g R) : Prop := Aᵀ * J (Fin g) R + J (Fin g) R * A = 0
def auxDef_7669 (𝔩 : Lie g) : Prop := ∀ A ∈ 𝔩, aux_sym_2941 A
abbrev aux_sym_4713 (𝔩 : Lie g) : Submodule ℝ (AuxNs196 g ℝ) := submoduleDef_92 (𝔩 : Set (AuxNs196 g ℚ))
def aux_sym_5787 (𝔩 : Lie g) (τ : aux_sym_3628 g) : Prop :=
  τ ∈ aux_sym_5808 g ∧ auxDef_7669 𝔩 ∧ ∀ A ∈ 𝔩, aux_sym_822 τ * toR A - toR A * aux_sym_822 τ ∈ aux_sym_4713 𝔩
def aux_sym_19 (τ : aux_sym_3628 g) : Submodule ℝ (AuxNs196 g ℝ) :=
  LinearMap.ker (LinearMap.mulLeft ℝ (aux_sym_822 τ) + LinearMap.mulRight ℝ (aux_sym_822 τ))
def aux_sym_179 (𝔩 : Lie g) (τ₀ : aux_sym_3628 g) : Set (aux_sym_3628 g) := {τ ∈ aux_sym_5808 g | aux_sym_822 τ - aux_sym_822 τ₀ ∈ aux_sym_4713 𝔩}
def aux_sym_5355 (𝔩 : Lie g) (τ : aux_sym_3628 g) : ℕ := Module.finrank ℝ ↥(aux_sym_4713 𝔩 ⊓ aux_sym_19 τ) / 2
def AuxNs458 (𝔩 : Lie g) (τ : aux_sym_3628 g) : Prop := aux_sym_5787 𝔩 τ ∧ ∀ h_step_24355 : Lie g, aux_sym_4713 𝔩 ⊓ aux_sym_19 τ ≤ aux_sym_4713 h_step_24355 → 𝔩 ≤ h_step_24355
def aux_sym_7570 (𝔥 : Lie g) (τ : aux_sym_3628 g) : Prop := τ ∈ aux_sym_5808 g ∧ auxDef_7669 𝔥 ∧ aux_sym_822 τ ∈ aux_sym_4713 𝔥
def aux_decl_364 (τ : aux_sym_3628 g) : Lie g := sInf {𝔥 | aux_sym_822 τ ∈ aux_sym_4713 𝔥}
def sd (τ : aux_sym_3628 g) : ℕ := aux_sym_5355 (aux_decl_364 τ) τ
def AuxNs313 (U : Set (AuxNs196 g ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : AuxNs196 g ℤ, ∃ B : AuxNs196 g ℤ, aux_sym_345 B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • aux_sym_345 A - aux_sym_345 B) * Y).trace = 0
def aux_sym_3590 (τ : aux_sym_3628 g) : Prop := τ ∈ aux_sym_5808 g ∧ ∃ t : AuxNs196 g ℚ, aux_sym_2941 t ∧
  ∀ A : AuxNs196 g ℚ, aux_sym_2941 A → A * t = t * A → aux_sym_822 τ * toR A = toR A * aux_sym_822 τ

def AuxNs1940 (N : ℕ) (A B : AuxNs196 g ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
structure AuxNs1714 (σ : ℂ ≃+* ℂ) (τ τ' : aux_sym_3628 g) (u : ℕ → AuxNs196 g ℤ) : Prop where
  src : τ ∈ aux_sym_5808 g
  tgt : τ' ∈ aux_sym_5808 g
  aux_sym_6375 : ∀ N N', 0 < N' → N ∣ N' → AuxNs1940 N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    AuxNs1940 N ((u N)ᵀ * J (Fin g) ℤ * u N) (k • J (Fin g) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : aux_sym_6975 g → ℤ,
    σ (aux_sym_5344 τ fun i => (y i : ℚ) / N) = κ * aux_sym_5344 τ' fun i => ((u N' *ᵥ y) i : ℚ) / N
def aux_sym_5838 (u₁ aux_sym_2424 : ℕ → AuxNs196 g ℤ) (α β : AuxNs196 g ℚ) : Prop :=
  ∃ (D : ℕ) (A B : AuxNs196 g ℤ), 0 < D ∧ aux_sym_345 A = (D : ℚ) • α ∧ aux_sym_345 B = (D : ℚ) • β ∧
    ∀ N, 0 < N → AuxNs1940 N (aux_sym_2424 N * A) (B * u₁ N)
def AuxNs339 (u : ℕ → AuxNs196 g ℤ) (U U' : Set (AuxNs196 g ℚ)) : Prop :=
  ∀ N, 0 < N → ∀ A : AuxNs196 g ℤ, aux_sym_345 A ∈ U → ∃ B : AuxNs196 g ℤ, aux_sym_345 B ∈ U' ∧ AuxNs1940 N (u N * A) (B * u N)

def aux_sym_8435 {κ : Type} (f : ℂ → κ → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun t => f t i) (Metric.ball 0 1)
def mvpolyComplexDistDef_12 {κ : Type} (r : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (r + 1) → κ, ∃ P : MvPolynomial (Fin (r + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun i => f t (j i)) P = 0
def aux_sym_6188 {κ : Type} (A : ℂ → Matrix κ κ ℂ) (t : ℂ) (p : κ × κ) : ℂ := A t p.1 p.2
def AuxNs4853 (τ : ℂ → aux_sym_3628 g) : Prop :=
  aux_sym_8435 (aux_sym_6188 τ) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ aux_sym_5808 g) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0
def aux_sym_387 {R : Type} [CommRing R] (v : aux_decl_822 g R) (Y : AuxNs196 g R) : AuxNs196 g R :=
  Matrix.of fun i j => ∑ q : aux_sym_6975 g × aux_sym_6975 g, v (i, j) q * Y q.1 q.2
def aux_sym_9036 (τ : aux_sym_3628 g) : Matrix (Fin g) (aux_sym_6975 g) ℂ := fromCols (1 : aux_sym_3628 g) (-τ)
def aux_sym_1179 (τ : aux_sym_3628 g) : Matrix (aux_sym_6975 g) (Fin g) ℂ := fromRows τ (1 : aux_sym_3628 g)
def AuxNs5301 (v : aux_decl_822 g ℂ) (τ : aux_sym_3628 g) : Prop := ∀ Y : AuxNs196 g ℂ,
  (aux_sym_9036 τ * Y * aux_sym_1179 τ = 0 → aux_sym_9036 τ * aux_sym_387 v Y * aux_sym_1179 τ = 0) ∧
  (aux_sym_9036 τ * Y = 0 ∧ Y * aux_sym_1179 τ = 0 → aux_sym_9036 τ * aux_sym_387 v Y = 0 ∧ aux_sym_387 v Y * aux_sym_1179 τ = 0)

structure Base (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (aux_sym_6119 g M))) : Prop where
  aux_sym_5811 : ∀ i, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => aux_sym_9136 M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ aux_sym_5808 g}
  card : ∀ T ∈ 𝒯, T.card = 4 ^ g
  mono : ∀ γ : aux_sym_5458 g, ∃ (π : aux_sym_6119 g M ≃ aux_sym_6119 g M) (ζ : aux_sym_6119 g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
    (∀ T ∈ 𝒯, T.map π.toEmbedding ∈ 𝒯) ∧ ∀ τ ∈ aux_sym_5808 g, ∃ s : ℂ, s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
      ∀ i, aux_sym_9136 M (aux_sym_47 γ.1 τ) (π i) = s * ζ i * aux_sym_9136 M τ i
  aux_sym_4076 : ∀ τ ∈ aux_sym_5808 g, ∃ T ∈ 𝒯, ∏ i ∈ T, aux_sym_9136 M τ i ≠ 0
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ τ, AuxNs143 c τ → (∃ i, δ ≤ ‖aux_sym_9136 M τ i‖) ∧ (∀ i, ‖aux_sym_9136 M τ i‖ ≤ C) ∧
    ∀ T ∈ 𝒯, ‖∏ i ∈ T, aux_sym_9136 M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))
  image : ∀ x : aux_sym_6119 g M → ℂ, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial (aux_sym_6119 g M) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ aux_sym_5808 g, eval (aux_sym_9136 M τ) P = 0) → eval x P = 0) → ∃ τ ∈ aux_sym_5808 g, aux_sym_5591 (aux_sym_9136 M τ) x
  sep : ∀ τ ∈ aux_sym_5808 g, ∀ τ' ∈ aux_sym_5808 g, aux_sym_5591 (aux_sym_9136 M τ) (aux_sym_9136 M τ') → ∃ γ ∈ aux_sym_472 g M, τ' = aux_sym_47 γ.1 τ
  aux_sym_6874 : ∀ γ ∈ aux_sym_472 g M, AuxNs1940 (2 * M) γ.1 1 ∨ AuxNs1940 (2 * M) γ.1 (-1)
  aux_sym_8220 : ∀ τ ∈ aux_sym_5808 g, ∀ (Δ : aux_sym_3628 g) (s : ℂ), Δ.IsSymm →
    (∀ i, deriv (fun t : ℂ => aux_sym_9136 M (τ + t • Δ) i) 0 = s * aux_sym_9136 M τ i) → Δ = 0
def auxDef_369 : Prop := ∀ g (c : ℝ), 0 < c → AuxNs1460 fun M => 4 ∣ M ∧ ∃ 𝒯, Base g M c 𝒯
def auxDef_12687 : Prop := ∀ g, ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ)
def mvpolyIdealComplexDef_48 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ)
  (n : ℕ) (A : Set (κ → ℂ)), P.IsPrime → vanishingIdeal ℂ A = P →
  (∀ q : Fin (n + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ P) →
  (∀ x ∈ closure A, eval x h ≠ 0 → x ∈ A) →
  (∀ x ∈ A, eval x h ≠ 0 → ∃ (Φ : (Fin n → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
    DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
    ∀ w ∈ Metric.ball (0 : Fin n → ℂ) r, Φ w ∈ A) →
  ∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 → x ∈ A

def aux_sym_5475 : Prop := ∀ g, AuxNs1460 fun M => ∀ (τ : ℂ → aux_sym_3628 g) (c₀ : aux_sym_6119 g M), AuxNs4853 τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, aux_sym_9136 M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, aux_sym_5787 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ aux_sym_179 𝔩 (τ 0)) ∧
    ∀ a b, mvpolyComplexDistDef_12 a (aux_sym_6188 τ) → mvpolyComplexDistDef_12 b (fun t => aux_sym_177 M c₀ (τ t)) → aux_sym_5355 𝔩 (τ 0) + 1 ≤ a + b
def aux_sym_122 : Prop := ∀ g, AuxNs1460 fun M => ∀ W : Set (aux_sym_3628 g), auxDef_14139 (complexDef_327 M) W →
  ∃ (B : Set (aux_sym_3628 g)) (h : aux_sym_3628 g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ complexDef_327 M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ aux_sym_1032 (aux_sym_472 g M) B) ∧
    (∀ M', ∀ f ∈ complexDef_327 M', ∀ f' ∈ complexDef_327 M', (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) ∧
    (∀ τ ∈ B, AuxNs458 𝔩 τ ∧ B ⊆ aux_sym_179 𝔩 τ) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → aux_sym_5458 g),
      (∀ i, γ i ∈ aux_sym_472 g M ∧ ∀ τ ∈ B, aux_sym_47 (γ i).1 τ ∈ B) ∧ ∀ Y : AuxNs196 g ℚ, aux_sym_2941 Y →
        A * Y - Y * A = ∑ i, c i • (aux_sym_345 (γ i).1 * Y * aux_sym_345 (γ i)⁻¹.1 - Y)
def auxDef_12337 : Prop := ∀ g, AuxNs1460 fun M => ∀ (V : Set (aux_sym_3628 g)) (c ε : ℝ), aux_sym_223 (complexDef_327 M) V → 0 < c → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (aux_sym_3628 g)) (v : aux_sym_3628 g → aux_decl_822 g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ AuxNs143 c p ∧ AuxNs5301 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → aux_sym_3628 g) (w : ℂ → aux_decl_822 g ℂ),
      AuxNs4853 τ ∧ aux_sym_8435 (aux_sym_6188 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ mvpolyComplexDistDef_12 1 (aux_sym_6188 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ AuxNs5301 (w t) (τ t)
def subfieldComplexDef_12 (F : Subfield ℂ) (M : ℕ) (V : Set (aux_sym_3628 g)) : Prop := ∃ c κ : ℕ, ∀ d : ℕ, ∀ τ ∈ V, AuxNs823 F M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), aux_sym_7570 𝔥 τ ∧ aux_sym_5355 𝔥 τ = sd τ ∧ AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N ∧ N ≤ c * d ^ κ
def aux_sym_7375 : Prop := ∀ g, AuxNs1460 fun M => subfieldComplexDef_12 ⊥ M (aux_sym_5808 g)

def auxDef_7294 : Prop := ∀ g, AuxNs1460 fun M => ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ aux_sym_5808 g, ∃ τ' u, AuxNs1714 σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def auxDef_5313 : Prop := ∀ g σ (τ τ' τ'' : aux_sym_3628 g) u u'' (α : AuxNs196 g ℚ), α ∈ symplecticGroup (Fin g) ℚ →
  AuxNs1714 σ τ τ' u → AuxNs1714 σ (complexDef_601 α τ) τ'' u'' →
    ∃ β ∈ symplecticGroup (Fin g) ℚ, aux_sym_5838 u u'' α β ∧ τ'' = complexDef_601 β τ'
def auxDef_798 : Prop := ∀ g σ (τ τ' : aux_sym_3628 g) u, AuxNs1714 σ τ τ' u →
  (∃ u', AuxNs1714 σ.symm τ' τ u' ∧ ∀ N, 0 < N → AuxNs1940 N (u' N * u N) 1) ∧
  ∀ φ : AuxNs196 g ℚ, aux_sym_822 τ * toR φ = toR φ * aux_sym_822 τ → ∃ φ', aux_sym_5838 u u φ φ' ∧ aux_sym_822 τ' * toR φ' = toR φ' * aux_sym_822 τ'
def ringHomComplexDef_24 : Prop := ∀ g, (∀ σ σ' (τ τ' τ'' : aux_sym_3628 g) u u', AuxNs1714 σ τ τ' u → AuxNs1714 σ' τ' τ'' u' →
    AuxNs1714 (σ.trans σ') τ τ'' fun N => u' N * u N) ∧
  ∀ γ : aux_sym_5458 g, ∀ τ ∈ aux_sym_5808 g, AuxNs1940 4 γ.1 1 ∨ AuxNs1940 4 γ.1 (-1) → AuxNs1714 (RingEquiv.refl ℂ) τ (aux_sym_47 γ.1 τ) fun _ => γ.1
def auxDef_9491 : Prop := ∀ g, AuxNs1460 fun M => ∀ (𝔩 : Lie g) τ, aux_sym_5787 𝔩 τ →
  auxDef_14139 (complexDef_327 M) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ)) ∧ dim (complexDef_327 M) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ)) = aux_sym_5355 𝔩 τ
def finrankDef_51 : Prop := ∀ g σ (τ τ' : aux_sym_3628 g) u, AuxNs1714 σ τ τ' u → sd τ' = sd τ ∧
  ∀ 𝔩 : Lie g, AuxNs458 𝔩 τ → ∃ h_step_24355 : Lie g, AuxNs458 h_step_24355 τ' ∧ AuxNs339 u 𝔩 h_step_24355 ∧
    Module.finrank ℚ h_step_24355 = Module.finrank ℚ 𝔩 ∧ aux_sym_5355 h_step_24355 τ' = aux_sym_5355 𝔩 τ ∧ (𝔩 ≤ aux_decl_364 τ → h_step_24355 ≤ aux_decl_364 τ') ∧
    ∀ τ₁ ∈ aux_sym_179 𝔩 τ, ∃ τ₁' ∈ aux_sym_179 h_step_24355 τ', ∃ u₁, AuxNs1714 σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : aux_sym_5458 g,
      AuxNs1940 4 γ.1 1 ∧ aux_sym_47 γ.1 '' aux_sym_179 h_step_24355 τ' = aux_sym_179 h_step_24355 τ' ∧ AuxNs1940 N (u₁ N) (γ.1 * u N)
def auxDef_1901 : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔩 : Lie g) τ N, AuxNs143 c τ → aux_sym_5787 𝔩 τ →
  AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N → ∃ v : aux_decl_822 g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : AuxNs196 g ℤ, aux_sym_345 (aux_sym_387 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • aux_sym_345 A - aux_sym_345 (aux_sym_387 v A)) * Y).trace = 0
def auxDef_9695 : Prop := ∀ g, AuxNs1460 fun M => auxDef_3 (complexDef_327 M) (aux_sym_472 g M) ∧ auxDef_7149 (complexDef_327 M) (aux_sym_472 g M)

end aux_sym_9078
