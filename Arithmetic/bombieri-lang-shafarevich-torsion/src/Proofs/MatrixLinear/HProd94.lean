import Mathlib
import Proofs.PolynomialRings.PolynomialRingsNs360AlgebraicNumbers
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H

open Metric Finset

noncomputable section

def prodDef_94 (x : Fin 8 → ℤ) (β : Fin 8 → ℕ) : ℂ := ∏ j, ((x j : ℂ)) ^ (β j)

def ω (δ : ℕ) (β : Fin 8 → ℕ) : ℕ := ∑ j, β j * (δ + 1) ^ (j : ℕ)

def PolynomialRingsNs6 (y δ D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter
    (fun β => (Finset.univ.filter (fun j => δ ≤ β j)).card ≤ y)

def IsMatrixLinearEqZeroPred6 (J : Finset (Fin 8)) (D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ J → β j = 0)

def MatrixLinearStateNs (z δ : ℕ) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : Prop :=
  ∀ J : Finset (Fin 8), J.card = z + 1 →
    ∃ G : MvPolynomial (Fin 8) ℂ, G ≠ 0 ∧ G.IsHomogeneous δ ∧
      G ∈ MvPolynomial.supported ℂ (J : Set (Fin 8)) ∧
        ∀ u ∈ U, MvPolynomial.eval (fun j => (x u j : ℂ)) G = 0

def mono {n : ℕ} (τ : ℂ → Fin n → ℂ) (x : ℂ → Fin 8 → ℤ) (β : Fin 8 → ℕ) (a : Fin n → ℕ)
    (u : ℂ) : ℂ :=
  prodDef_94 (x u) β * ∏ k, τ u k ^ a k

def submoduleDef_58 {n : ℕ} (τ : ℂ → Fin n → ℂ) (MatrixLinearNs1282 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (D E : ℕ)
    (S' : Finset (Fin n)) : Submodule ℂ (MatrixLinearNs1282 → ℂ) :=
  Submodule.span ℂ {f | ∃ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ a : Fin n → ℕ,
    (∀ k, k ∉ S' → a k = 0) ∧ (∀ k, a k ≤ E) ∧ f = fun u : MatrixLinearNs1282 => mono τ x β a (u : ℂ)}

def matrixDef_700 (s : Fin 2) (x : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b => x ⟨4 * s.val + 2 * a.val + b.val, by
    have := s.isLt; have := a.isLt; have := b.isLt; omega⟩

def IsMatrixMatrixExistsPred10 (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop := ¬ ∃ m : ℤ, g = Matrix.scalar (Fin 2) m

def IsMatrixLinearPropPred32 {n : ℕ} (τ : ℂ → Fin n → ℂ) (MatrixLinearNs1282 : Finset ℂ) (x : ℂ → Fin 8 → ℤ)
    (S' : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ p p' p'' : MatrixLinearNs1282 → ℂ, p ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 1 S' ∧ p' ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 1 S' ∧
    p'' ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 1 S' ∧ (∀ u, p u ≠ 0) ∧
      ∀ u : MatrixLinearNs1282, p u * τ u v ^ 2 = p' u * τ u v + p'' u

def CoreArithmeticNs38 {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) : Finset (Fin n) := S ∩ {i, k, i', k'}

abbrev CardStruct152 (m : ℕ) : Type := {J : Finset (Fin 8) // J.card = m}

abbrev MatrixLinearStruct356 (J : Finset (Fin 8)) (d : ℕ) : Type := ↥(IsMatrixLinearEqZeroPred6 J d)

def IsMvpolyPolyTotDegExistsPred24 (z δ' : ℕ) (c : (J' : CardStruct152 (z - 1)) → ℂ → MatrixLinearStruct356 J'.1 δ' → ℂ) (x : ℂ → Fin 8 → ℤ)
    (U : Set ℂ) : Prop :=
  ∀ J' : CardStruct152 (z - 1), ∀ u ∈ U, ∑ α : MatrixLinearStruct356 J'.1 δ', c J' u α * prodDef_94 (x u) α.1 = 0

def IsMatrixLinearPropPred104 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (t : ℂ → ℂ)
    (ch : (a : ι) → ℂ → κ a → ℂ) : Prop :=
  (∀ u ∈ U, ‖t u‖ ≤ r) ∧
    (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
      (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
        (∀ a, ‖ch a 0‖ = 1) ∧
          ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def prodDef_112 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (β : Fin 8 → ℕ) : ℂ :=
  ∏ j, ((x u j : ℂ) / (lam j : ℂ)) ^ (β j)

def matrixLinearDef_1290 (ε : ℝ) : ℕ := ⌈16 / ε⌉₊
def matrixLinearDef_1360 (δ' : ℕ) (ε : ℝ) : ℕ := 2 ^ 26 * δ' ^ 8 * matrixLinearDef_1290 ε - 1
def matrixLinearDef_982 (δ' : ℕ) (ε : ℝ) : ℕ := 8 * matrixLinearDef_1360 δ' ε

def IsMatrixDetAbsExistsPred2 {n : ℕ} (P : ArtinGaloisNs1844 n) (i k i' k' : Fin n) (X : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
    IsDetMatrixLtPred g (P.β u i) (P.β u k) ∧ IsDetMatrixLtPred g' (P.β u i') (P.β u k') ∧
      (i = k → IsMatrixMatrixExistsPred10 g) ∧ (i' = k' → IsMatrixMatrixExistsPred10 g')}

def IsMatrixLinearLePred120 : Prop :=
  ∀ (δ : ℕ) (β β' : Fin 8 → ℕ), (∀ j, β j ≤ δ) → (∀ j, β' j ≤ δ) → ω δ β = ω δ β' → β = β'

def IsCardLePred40 : Prop :=
  ∀ y δ D : ℕ, 1 ≤ y → y ≤ 8 → 1 ≤ δ → (PolynomialRingsNs6 y δ D).card ≤ 2 ^ 8 * δ ^ 8 * (D + 1) ^ (y - 1)

def IsCardLePred20 : Prop :=
  ∀ (J : Finset (Fin 8)) (E : ℕ), J.Nonempty → (E + 1) ^ (J.card - 1) ≤ (IsMatrixLinearEqZeroPred6 J (8 * E)).card

def PolynomialRingsNs38 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (MatrixLinearNs1282 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ), 1 ≤ δ →
    MatrixLinearStateNs z δ (MatrixLinearNs1282 : Set ℂ) x → Module.finrank ℂ (submoduleDef_58 τ MatrixLinearNs1282 x D 0 ∅) ≤ (PolynomialRingsNs6 z δ D).card

def IsFinrankLePred62 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (MatrixLinearNs1282 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (S' : Finset (Fin n))
    (v : Fin n) (D E : ℕ), IsMatrixLinearPropPred32 τ MatrixLinearNs1282 x S' v →
      Module.finrank ℂ (submoduleDef_58 τ MatrixLinearNs1282 x D E (insert v S')) ≤
        2 * Module.finrank ℂ (submoduleDef_58 τ MatrixLinearNs1282 x (D + E) (2 * E) S')

def IsMatrixLinearExistsPred386 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (MatrixLinearNs1282 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (s : Fin 2)
    (i k v : Fin n) (S' : Finset (Fin n)),
    (v = i ∨ v = k) →
    (∀ u ∈ MatrixLinearNs1282, 0 < (τ u i).im ∧ 0 < (τ u k).im) →
    (∀ u ∈ MatrixLinearNs1282, IsDetMatrixLtPred (matrixDef_700 s (x u)) (τ u i) (τ u k)) →
    (i = k → ∀ u ∈ MatrixLinearNs1282, IsMatrixMatrixExistsPred10 (matrixDef_700 s (x u))) →
    (i ≠ k → v = k → i ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ MatrixLinearNs1282, τ u i = w) →
    (i ≠ k → v = i → k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ MatrixLinearNs1282, τ u k = w) →
      IsMatrixLinearPropPred32 τ MatrixLinearNs1282 x S' v

def ArtinGaloisNs2688 : Prop :=
  ∀ (n : ℕ) (P : ArtinGaloisNs1844 n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (MatrixLinearNs1282 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ MatrixLinearNs4, P.β u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (MatrixLinearNs1282 : Set ℂ) ⊆ MatrixLinearNs4 →
    (∀ u ∈ MatrixLinearNs1282, IsDetMatrixLtPred (matrixDef_700 0 (x u)) (P.β u i) (P.β u k)) →
    (∀ u ∈ MatrixLinearNs1282, IsDetMatrixLtPred (matrixDef_700 1 (x u)) (P.β u i') (P.β u k')) →
    (i = k → ∀ u ∈ MatrixLinearNs1282, IsMatrixMatrixExistsPred10 (matrixDef_700 0 (x u))) →
    (i' = k' → ∀ u ∈ MatrixLinearNs1282, IsMatrixMatrixExistsPred10 (matrixDef_700 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → MatrixLinearStateNs z δ (MatrixLinearNs1282 : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (CoreArithmeticNs38 S i k i' k') ℂ,
        (∃ α ∈ IsMatrixLinearEqZeroPred6 J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ MatrixLinearNs1282, ∑ α ∈ IsMatrixLinearEqZeroPred6 J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : CoreArithmeticNs38 S i k i' k' => P.β u s) (Q α) * prodDef_94 (x u) α = 0

def PolynomialRingsNs1640 : Prop :=
  ∀ δ' m : ℕ, 1 ≤ δ' → ∃ Λ h_step_hyp_18308 : ℝ, 1 ≤ Λ ∧ 0 < h_step_hyp_18308 ∧
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℝ) (U : Set ℂ)
      (c : (J' : CardStruct152 (z - 1)) → ℂ → MatrixLinearStruct356 J'.1 δ' → ℂ) (r η : ℝ) (t : ℂ → ℂ)
      (ch : (J' : CardStruct152 (z - 1)) → ℂ → MatrixLinearStruct356 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : CardStruct152 (z - 1), Fintype.card (MatrixLinearStruct356 J'.1 δ') ≤ m) →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ T) → IsMvpolyPolyTotDegExistsPred24 z δ' c x U → IsMatrixLinearPropPred104 c r η U t ch →
      r ≤ h_step_hyp_18308 / 2 →
        ∃ lam : Fin 8 → ℝ, (∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) ∧
          ∀ (D n' : ℕ), ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D,
            ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
              (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 h_step_hyp_18308)) ∧
              (∀ w ∈ ball (0 : ℂ) h_step_hyp_18308, ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
              ∀ u ∈ U, ‖prodDef_112 x lam u β - ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, φ γ (t u) * prodDef_112 x lam u γ‖ ≤
                ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D

def ArtinGaloisNs122 : Prop :=
  ∀ δ' m : ℕ, ∀ ε : ℝ, 1 ≤ δ' → 0 < ε → ∃ h_step_hyp_18308 : ℝ, 0 < h_step_hyp_18308 ∧ ∃ MatrixLinearNs2180 : ℕ,
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℕ) (U : Set ℂ)
      (c : (J' : CardStruct152 (z - 1)) → ℂ → MatrixLinearStruct356 J'.1 δ' → ℂ) (t : ℂ → ℂ)
      (ch : (J' : CardStruct152 (z - 1)) → ℂ → MatrixLinearStruct356 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : CardStruct152 (z - 1), Fintype.card (MatrixLinearStruct356 J'.1 δ') ≤ m) → MatrixLinearNs2180 ≤ T →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T : ℝ)) → IsMvpolyPolyTotDegExistsPred24 z δ' c x U →
      IsMatrixLinearPropPred104 c (h_step_hyp_18308 * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (matrixLinearDef_982 δ' ε : ℝ) + 2))) U t ch →
        MatrixLinearStateNs (z - 1) (matrixLinearDef_982 δ' ε) U x

def IsMatrixDetAbsExistsPred8 : Prop :=
  ∀ (n : ℕ) (P : ArtinGaloisNs1844 n), ∃ C : ℝ, ∀ (X : ℝ) (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (i k : Fin n),
    1 ≤ X → u ∈ R → IsDetMatrixLtPred g (P.β u i) (P.β u k) → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ C * X ^ 2

def IsMatrixDetAbsExistsPred14 : Prop :=
  ∀ (n : ℕ) (P : ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (i k : Fin n), Indep P S₀ →
    (i ∈ S₀ ∨ P.e i = 0) → (k ∈ S₀ ∨ P.e k = 0) → (0 < P.e i ∨ 0 < P.e k) →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            IsDetMatrixLtPred g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → IsMatrixMatrixExistsPred10 g)}.Finite ∧
        ({u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            IsDetMatrixLtPred g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → IsMatrixMatrixExistsPred10 g)}.ncard : ℝ) ≤ C

def PolynomialRingsNs128 : Prop :=
  ∀ (n : ℕ) (P : ArtinGaloisNs1844 n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ MatrixLinearNs4, P.β u k₀ = w) → Indep P (CoreArithmeticNs38 S i k i' k') →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (IsMatrixDetAbsExistsPred2 P i k i' k' X).Finite ∧ ((IsMatrixDetAbsExistsPred2 P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

theorem matrix_linear_iff_lem_1278 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) :
    WittSubspaceNs76 c r η U ↔ ∃ t ch, IsMatrixLinearPropPred104 c r η U t ch := Iff.rfl

theorem matrix_linear_eq_lem_3724 (z δ : ℕ) (x : ℂ → Fin 8 → ℤ) : MatrixLinearStateNs z δ ∅ x := by
  intro J matrix_eq_zero_lem_168
  have coeff_ne_zero_of_val_lem : J.Nonempty := by
    rw [← Finset.card_pos, matrix_eq_zero_lem_168]; omega
  obtain ⟨j, hj⟩ := coeff_ne_zero_of_val_lem
  refine ⟨MvPolynomial.X j ^ δ, ?_, ?_, ?_, ?_⟩
  · exact pow_ne_zero _ (MvPolynomial.X_ne_zero j)
  · simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow δ
  · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.2 (by simpa using hj)) _
  · intro u hu; exact absurd hu (Set.notMem_empty u)

theorem matrix_linear_eq_lem_3850 (z δ : ℕ) (hz : 8 ≤ z) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : MatrixLinearStateNs z δ U x := by
  intro J matrix_eq_zero_lem_168
  have := J.card_le_univ
  simp at this
  omega

theorem matrix_linear_nonempty_lem (J : Finset (Fin 8)) (matrix_eq_zero_lem_168 : J.Nonempty) (E : ℕ) :
    (IsMatrixLinearEqZeroPred6 J (8 * E)).Nonempty := by
  obtain ⟨j, hj⟩ := matrix_eq_zero_lem_168
  refine ⟨Pi.single j (8 * E), ?_⟩
  simp only [IsMatrixLinearEqZeroPred6, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

example (x : Fin 8 → ℤ) : matrixDef_700 1 x 1 0 = x 6 := rfl

end

end PolynomialRingsNs360.H
