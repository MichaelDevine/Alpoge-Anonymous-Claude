import Mathlib
import Proofs.MvPolynomial.MvpolyPolyIdeal13
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H

open Metric Finset

noncomputable section

def aux_decl_790 (x : Fin 8 → ℤ) (β : Fin 8 → ℕ) : ℂ := ∏ j, ((x j : ℂ)) ^ (β j)

def ω (δ : ℕ) (β : Fin 8 → ℕ) : ℕ := ∑ j, β j * (δ + 1) ^ (j : ℕ)

def aux_sym_22 (y δ D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter
    (fun β => (Finset.univ.filter (fun j => δ ≤ β j)).card ≤ y)

def finsetDef_62 (J : Finset (Fin 8)) (D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ J → β j = 0)

def AuxNs343 (z δ : ℕ) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : Prop :=
  ∀ J : Finset (Fin 8), J.card = z + 1 →
    ∃ G : MvPolynomial (Fin 8) ℂ, G ≠ 0 ∧ G.IsHomogeneous δ ∧
      G ∈ MvPolynomial.supported ℂ (J : Set (Fin 8)) ∧
        ∀ u ∈ U, MvPolynomial.eval (fun j => (x u j : ℂ)) G = 0

def mono {n : ℕ} (τ : ℂ → Fin n → ℂ) (x : ℂ → Fin 8 → ℤ) (β : Fin 8 → ℕ) (a : Fin n → ℕ)
    (u : ℂ) : ℂ :=
  aux_decl_790 (x u) β * ∏ k, τ u k ^ a k

def submoduleComplexFinsetDef {n : ℕ} (τ : ℂ → Fin n → ℂ) (aux_sym_4990 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (D E : ℕ)
    (S' : Finset (Fin n)) : Submodule ℂ (aux_sym_4990 → ℂ) :=
  Submodule.span ℂ {f | ∃ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ a : Fin n → ℕ,
    (∀ k, k ∉ S' → a k = 0) ∧ (∀ k, a k ≤ E) ∧ f = fun u : aux_sym_4990 => mono τ x β a (u : ℂ)}

def matrixDef_264 (s : Fin 2) (x : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b => x ⟨4 * s.val + 2 * a.val + b.val, by
    have := s.isLt; have := a.isLt; have := b.isLt; omega⟩

def matrixDef_149 (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop := ¬ ∃ m : ℤ, g = Matrix.scalar (Fin 2) m

def complexFinsetDef_2 {n : ℕ} (τ : ℂ → Fin n → ℂ) (aux_sym_4990 : Finset ℂ) (x : ℂ → Fin 8 → ℤ)
    (S' : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ p p' p'' : aux_sym_4990 → ℂ, p ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 1 S' ∧ p' ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 1 S' ∧
    p'' ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 1 S' ∧ (∀ u, p u ≠ 0) ∧
      ∀ u : aux_sym_4990, p u * τ u v ^ 2 = p' u * τ u v + p'' u

def AuxNs78 {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) : Finset (Fin n) := S ∩ {i, k, i', k'}

abbrev finsetCardDef_90 (m : ℕ) : Type := {J : Finset (Fin 8) // J.card = m}

abbrev finsetDef_436 (J : Finset (Fin 8)) (d : ℕ) : Type := ↥(finsetDef_62 J d)

def auxDef_7513 (z δ' : ℕ) (c : (J' : finsetCardDef_90 (z - 1)) → ℂ → finsetDef_436 J'.1 δ' → ℂ) (x : ℂ → Fin 8 → ℤ)
    (U : Set ℂ) : Prop :=
  ∀ J' : finsetCardDef_90 (z - 1), ∀ u ∈ U, ∑ α : finsetDef_436 J'.1 δ', c J' u α * aux_decl_790 (x u) α.1 = 0

def complexDerivDistDef_21 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (t : ℂ → ℂ)
    (ch : (a : ι) → ℂ → κ a → ℂ) : Prop :=
  (∀ u ∈ U, ‖t u‖ ≤ r) ∧
    (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
      (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
        (∀ a, ‖ch a 0‖ = 1) ∧
          ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def complexProdDef_17 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (β : Fin 8 → ℕ) : ℂ :=
  ∏ j, ((x u j : ℂ) / (lam j : ℂ)) ^ (β j)

def auxDef_11217 (ε : ℝ) : ℕ := ⌈16 / ε⌉₊
def auxDef_11900 (δ' : ℕ) (ε : ℝ) : ℕ := 2 ^ 26 * δ' ^ 8 * auxDef_11217 ε - 1
def auxDef_8821 (δ' : ℕ) (ε : ℝ) : ℕ := 8 * auxDef_11900 δ' ε

def matrixDetComplexDef_30 {n : ℕ} (P : AuxStruct203 n) (i k i' k' : Fin n) (X : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
    matrixDetComplexDef_46 g (P.β u i) (P.β u k) ∧ matrixDetComplexDef_46 g' (P.β u i') (P.β u k') ∧
      (i = k → matrixDef_149 g) ∧ (i' = k' → matrixDef_149 g')}

def auxDef_10562 : Prop :=
  ∀ (δ : ℕ) (β β' : Fin 8 → ℕ), (∀ j, β j ≤ δ) → (∀ j, β' j ≤ δ) → ω δ β = ω δ β' → β = β'

def cardDef_52 : Prop :=
  ∀ y δ D : ℕ, 1 ≤ y → y ≤ 8 → 1 ≤ δ → (aux_sym_22 y δ D).card ≤ 2 ^ 8 * δ ^ 8 * (D + 1) ^ (y - 1)

def finsetCardDef_15 : Prop :=
  ∀ (J : Finset (Fin 8)) (E : ℕ), J.Nonempty → (E + 1) ^ (J.card - 1) ≤ (finsetDef_62 J (8 * E)).card

def AuxNs138 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (aux_sym_4990 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ), 1 ≤ δ →
    AuxNs343 z δ (aux_sym_4990 : Set ℂ) x → Module.finrank ℂ (submoduleComplexFinsetDef τ aux_sym_4990 x D 0 ∅) ≤ (aux_sym_22 z δ D).card

def finrankComplexFinsetDef_4 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (aux_sym_4990 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (S' : Finset (Fin n))
    (v : Fin n) (D E : ℕ), complexFinsetDef_2 τ aux_sym_4990 x S' v →
      Module.finrank ℂ (submoduleComplexFinsetDef τ aux_sym_4990 x D E (insert v S')) ≤
        2 * Module.finrank ℂ (submoduleComplexFinsetDef τ aux_sym_4990 x (D + E) (2 * E) S')

def complexFinsetDef_10 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (aux_sym_4990 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (s : Fin 2)
    (i k v : Fin n) (S' : Finset (Fin n)),
    (v = i ∨ v = k) →
    (∀ u ∈ aux_sym_4990, 0 < (τ u i).im ∧ 0 < (τ u k).im) →
    (∀ u ∈ aux_sym_4990, matrixDetComplexDef_46 (matrixDef_264 s (x u)) (τ u i) (τ u k)) →
    (i = k → ∀ u ∈ aux_sym_4990, matrixDef_149 (matrixDef_264 s (x u))) →
    (i ≠ k → v = k → i ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ aux_sym_4990, τ u i = w) →
    (i ≠ k → v = i → k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ aux_sym_4990, τ u k = w) →
      complexFinsetDef_2 τ aux_sym_4990 x S' v

def aux_sym_9345 : Prop :=
  ∀ (n : ℕ) (P : AuxStruct203 n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (aux_sym_4990 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ AuxNs14, P.β u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (aux_sym_4990 : Set ℂ) ⊆ AuxNs14 →
    (∀ u ∈ aux_sym_4990, matrixDetComplexDef_46 (matrixDef_264 0 (x u)) (P.β u i) (P.β u k)) →
    (∀ u ∈ aux_sym_4990, matrixDetComplexDef_46 (matrixDef_264 1 (x u)) (P.β u i') (P.β u k')) →
    (i = k → ∀ u ∈ aux_sym_4990, matrixDef_149 (matrixDef_264 0 (x u))) →
    (i' = k' → ∀ u ∈ aux_sym_4990, matrixDef_149 (matrixDef_264 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → AuxNs343 z δ (aux_sym_4990 : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (AuxNs78 S i k i' k') ℂ,
        (∃ α ∈ finsetDef_62 J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ aux_sym_4990, ∑ α ∈ finsetDef_62 J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : AuxNs78 S i k i' k' => P.β u s) (Q α) * aux_decl_790 (x u) α = 0

def aux_sym_7683 : Prop :=
  ∀ δ' m : ℕ, 1 ≤ δ' → ∃ Λ h_step_16186 : ℝ, 1 ≤ Λ ∧ 0 < h_step_16186 ∧
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℝ) (U : Set ℂ)
      (c : (J' : finsetCardDef_90 (z - 1)) → ℂ → finsetDef_436 J'.1 δ' → ℂ) (r η : ℝ) (t : ℂ → ℂ)
      (ch : (J' : finsetCardDef_90 (z - 1)) → ℂ → finsetDef_436 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : finsetCardDef_90 (z - 1), Fintype.card (finsetDef_436 J'.1 δ') ≤ m) →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ T) → auxDef_7513 z δ' c x U → complexDerivDistDef_21 c r η U t ch →
      r ≤ h_step_16186 / 2 →
        ∃ lam : Fin 8 → ℝ, (∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) ∧
          ∀ (D n' : ℕ), ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D,
            ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
              (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 h_step_16186)) ∧
              (∀ w ∈ ball (0 : ℂ) h_step_16186, ∑ γ ∈ aux_sym_22 (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
              ∀ u ∈ U, ‖complexProdDef_17 x lam u β - ∑ γ ∈ aux_sym_22 (z - 2) δ' D, φ γ (t u) * complexProdDef_17 x lam u γ‖ ≤
                ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D

def aux_sym_515 : Prop :=
  ∀ δ' m : ℕ, ∀ ε : ℝ, 1 ≤ δ' → 0 < ε → ∃ h_step_16186 : ℝ, 0 < h_step_16186 ∧ ∃ aux_sym_8380 : ℕ,
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℕ) (U : Set ℂ)
      (c : (J' : finsetCardDef_90 (z - 1)) → ℂ → finsetDef_436 J'.1 δ' → ℂ) (t : ℂ → ℂ)
      (ch : (J' : finsetCardDef_90 (z - 1)) → ℂ → finsetDef_436 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : finsetCardDef_90 (z - 1), Fintype.card (finsetDef_436 J'.1 δ') ≤ m) → aux_sym_8380 ≤ T →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T : ℝ)) → auxDef_7513 z δ' c x U →
      complexDerivDistDef_21 c (h_step_16186 * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (auxDef_8821 δ' ε : ℝ) + 2))) U t ch →
        AuxNs343 (z - 1) (auxDef_8821 δ' ε) U x

def matrixDetComplexDef_51 : Prop :=
  ∀ (n : ℕ) (P : AuxStruct203 n), ∃ C : ℝ, ∀ (X : ℝ) (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (i k : Fin n),
    1 ≤ X → u ∈ R → matrixDetComplexDef_46 g (P.β u i) (P.β u k) → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ C * X ^ 2

def matrixDetFinsetDef_4 : Prop :=
  ∀ (n : ℕ) (P : AuxStruct203 n) (S₀ : Finset (Fin n)) (i k : Fin n), Indep P S₀ →
    (i ∈ S₀ ∨ P.e i = 0) → (k ∈ S₀ ∨ P.e k = 0) → (0 < P.e i ∨ 0 < P.e k) →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            matrixDetComplexDef_46 g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → matrixDef_149 g)}.Finite ∧
        ({u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            matrixDetComplexDef_46 g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → matrixDef_149 g)}.ncard : ℝ) ≤ C

def aux_sym_428 : Prop :=
  ∀ (n : ℕ) (P : AuxStruct203 n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ AuxNs14, P.β u k₀ = w) → Indep P (AuxNs78 S i k i' k') →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (matrixDetComplexDef_30 P i k i' k' X).Finite ∧ ((matrixDetComplexDef_30 P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

theorem iff_of_complex_lem_125 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) :
    aux_sym_371 c r η U ↔ ∃ t ch, complexDerivDistDef_21 c r η U t ch := Iff.rfl

theorem of_complex_lem_232 (z δ : ℕ) (x : ℂ → Fin 8 → ℤ) : AuxNs343 z δ ∅ x := by
  intro J aux_sym_5952
  have aux_sym_8036 : J.Nonempty := by
    rw [← Finset.card_pos, aux_sym_5952]; omega
  obtain ⟨j, hj⟩ := aux_sym_8036
  refine ⟨MvPolynomial.X j ^ δ, ?_, ?_, ?_, ?_⟩
  · exact pow_ne_zero _ (MvPolynomial.X_ne_zero j)
  · simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow δ
  · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.2 (by simpa using hj)) _
  · intro u hu; exact absurd hu (Set.notMem_empty u)

theorem of_complex_lem_244 (z δ : ℕ) (hz : 8 ≤ z) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : AuxNs343 z δ U x := by
  intro J aux_sym_5952
  have := J.card_le_univ
  simp at this
  omega

theorem nonempty_of_finset_lem (J : Finset (Fin 8)) (aux_sym_5952 : J.Nonempty) (E : ℕ) :
    (finsetDef_62 J (8 * E)).Nonempty := by
  obtain ⟨j, hj⟩ := aux_sym_5952
  refine ⟨Pi.single j (8 * E), ?_⟩
  simp only [finsetDef_62, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

example (x : Fin 8 → ℤ) : matrixDef_264 1 x 1 0 = x 6 := rfl

end

end aux_sym_1422.H
