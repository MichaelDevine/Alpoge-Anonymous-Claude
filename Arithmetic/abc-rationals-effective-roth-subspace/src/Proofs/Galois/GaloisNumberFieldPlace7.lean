import Proofs.NumberField.NumberFieldPlaceMatrixDefs5
import Proofs.NumberField.NumberFieldPlaceMatrix45
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix

def numberFieldPlaceFinsetDef_2 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R)
    (aux_sym_5389 : FinitePlace K → Fin n → Fin R), AuxNs100 L T h_step_14247 aux_sym_5389 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ), AuxNs1993 (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b x lam

def matrixComplexNormDef_10 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

def numberFieldPlaceFinrankDef_75 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), expDef_13 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R)
      (aux_sym_5389 : FinitePlace K → Fin n → Fin R), AuxNs100 L T h_step_14247 aux_sym_5389 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), AuxNs1993 (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b| ≤ C n R d * numberFieldLogDef_7 K h₁

def numberFieldPlaceFinrankDef_41 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))

def numberFieldPlaceFinrankDef_39 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), expDef_13 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R)
      (aux_sym_5389 : FinitePlace K → Fin n → Fin R), AuxNs100 L T h_step_14247 aux_sym_5389 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), AuxNs1993 (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b x lam →
      ∃ (g : Fin n → Fin n → K) (π : InfinitePlace K → Equiv.Perm (Fin n)),
        (∀ j, g j ∈ aux_sym_5846 (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a) ∧
        (∀ j, ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i, j ≤ i → t i = 0) ∧
          g j = x j + ∑ i, t i • x i) ∧
        ∀ w i j, Real.exp (-b w (π w i)) * w (((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w *ᵥ g j) (π w i)) ≤
          Real.exp (C n R d * numberFieldLogDef_7 K h₁) * min (lam i) (lam j)

def matrixDef_249 : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    matrixDetDef_40 s (M * N) = matrixDetDef_40 s M * matrixDetDef_40 s N ∧ matrixDetDef_40 s (1 : Matrix (Fin n) (Fin n)
        A) = 1 ∧
    ∀ u : Fin s → Fin n → A, aux_sym_245 (fun b => M *ᵥ u b) = matrixDetDef_40 s M *ᵥ aux_sym_245 u

def matrixDetProdDef_8 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)

def matrixDetProdDef_6 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i

def numberFieldLinIndepFinsetDef : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K) (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) →
        K),
      ξ ≠ 0 ∧ aux_decl_372 ξ = aux_decl_372 (aux_sym_245 (auxDef_3289 u k hk.le)) ∧ LinearIndependent K y ∧
      (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ aux_sym_5952 : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = aux_sym_245 (fun a : Fin (n - k) => u (J.orderEmbOfFin aux_sym_5952 a))

def numberFieldPlaceFinrankDef_96 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), expDef_13 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R)
      (aux_sym_5389 : FinitePlace K → Fin n → Fin R), AuxNs100 L T h_step_14247 aux_sym_5389 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), AuxNs1993 (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (numberFieldLogDef_7 K h₁ + Real.log (placeIdealFinsetDef T) + S₀) ≤ h →
      aux_decl_372 (aux_sym_245 (auxDef_3289 x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def aux_decl_586 (aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_4249 : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + h_step_4249 n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, aux_sym_10419 (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def auxDef_2406 : Prop :=
  ∀ (aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_4249 : ℕ → ℕ → ℕ → ℕ), numberFieldPlaceMatrixDef_5 aux_sym_10419 → numberFieldPlaceFinrankDef_75 C₃ →
    numberFieldPlaceFinrankDef_39 h_step_4249 → matrixDef_249 → matrixDetProdDef_8 → matrixDetProdDef_6 →
        numberFieldLinIndepFinsetDef → numberFieldPlaceFinrankDef_96 (aux_decl_586 aux_sym_10419 C₃ h_step_4249)

def numberFieldPlaceFinrankDef_18 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), expDef_13 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R)
      (aux_sym_5389 : FinitePlace K → Fin n → Fin R), AuxNs100 L T h_step_14247 aux_sym_5389 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), AuxNs1993 (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b x lam →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (R : ℝ) ^ n * aux_decl_372 (aux_sym_245 (auxDef_3289 x k hk.le)) + C n R d * numberFieldLogDef_7 K h₁ <
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      submoduleDef_34 L (aux_sym_245 (auxDef_3289 x k hk.le)) = Submodule.span K {aux_sym_245 (auxDef_3289 x k hk.le)}

def numberFieldSubmoduleDef_4 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    expDef_13 L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), auxDef_12003 L T →
      submoduleDef_2 T ≤ (4 : ℝ) ^ n * n * (h₁ + n)

def numberFieldSubmoduleDef_5 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ aux_decl_372 y ≤ submoduleDef_2 T

def numberFieldFinrankLogDef_18 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      expDef_13 (fun r j => (m r : K) * L r j) (C n R d * (1 + aux_sym_2782 L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + aux_sym_2782 L)

def numberFieldPlaceFinrankDef_83 (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K, placeISupDef_2 w (μ • x) ≤ Real.exp (aux_decl_372 x + C d * (1 + Real.log |(discr K :
          ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, placeISupDef v (μ • x)

def aux_decl_678 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_39155 : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + h_step_39155 d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

def auxDef_5200 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_39155 : ℕ → ℕ), numberFieldPlaceFinsetDef_2 →
    numberFieldPlaceFinrankDef_75 C₃ → numberFieldPlaceFinrankDef_18 C₇ → numberFieldSubmoduleDef_4 → numberFieldSubmoduleDef_5 →
        numberFieldFinrankLogDef_18 Cₛ → numberFieldPlaceFinrankDef_83 h_step_39155 →
    numberFieldPlaceFinrankDef_96 G → auxDef_8861 (aux_decl_678 G C₃ C₇ Cₛ h_step_39155)

def galoisNumberFieldFinrankDef_21 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)

def numberFieldRingHomDef_4 : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), aux_decl_372 (fun i => ι (x i)) = aux_decl_372 x

def numberFieldRingHomDef_18 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    aux_decl_372 (fun i => g (x i)) = aux_decl_372 x

def numberFieldFinrankLogDef_7 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (aux_sym_7327 z) ≤ (Module.finrank ℚ M : ℝ) * aux_decl_372 y + Real.log (Module.finrank ℚ M)

def aux_sym_3147 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e
      t) + d.factorial + 1

def auxDef_12148 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ →
      ℕ), auxDef_8861 A → galoisNumberFieldFinrankDef_21 C → numberFieldRingHomDef_4 →
    numberFieldRingHomDef_18 → numberFieldFinrankLogDef_7 → auxDef_3766 (aux_sym_3147 A C)

end aux_sym_4781.AuxNs4098
