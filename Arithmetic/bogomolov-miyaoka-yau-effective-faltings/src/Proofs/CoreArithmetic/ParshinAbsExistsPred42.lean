import Proofs.ArtinGalois.ParshinMvpolyPolyEq

noncomputable section

namespace Arithmetic2.Parshin

open Module CoreArithmeticNs3662
open scoped NNReal Classical

section

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def IsAbsExistsPred42 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (P : Finset S.CoreArithmeticNs3758) (w : Ω) : Set F :=
  {η | η ∈ X.R 2 0 ∧ IsAbsExistsPred188 X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ e, b e ≤ b w ∧ ∃ a ∈ M.CoreArithmeticNs16 β, ∃ a' ∈ M.CoreArithmeticNs16 β,
    η * M.gen X β ^ 2 - algebraMap Ω F e = M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a'}

variable (L) in
def IsSumExistsPred50 {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S)
  (P : Finset S.CoreArithmeticNs3758) (w : Ω), CoreArithmeticStruct400 X b M P ∧ (∀ β ∈ P, M.CoreArithmeticNs2922 b β w) ∧
    (2 * genus Ω F - 2) * drop (expDef_2 b (IsAbsExistsPred42 X b M P w))
      (expDef_2 b (IsAbsExistsPred42 X b M P w) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
        3 * ∑ β ∈ P, matrixLinearDef_900 (b w) ^ 2 / M.mvpolyPolySuppDef β ≤ y + ε

end

def IsCoreArithmeticEqZeroPred14 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω)
  (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → ConvexMeasureNs256 d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → sumDef_80 C.X a η = 0) →
    ∀ φ : ArtinGaloisDefsNs6 L t → ℝ, ConvexMeasureNs18 φ → (∀ b, IsSumExistsPred50 L C.X b.1 ξ (φ b)) → C.matrixLinearDef_800 ≤ integrable_integral_eq_of_tendsto_lem φ

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K)

def ConvexMeasureNs240 {n : ℕ} (e : Fin n → K) (ν : ℕ) (t : ℕ → ℝ) (φ : K) : Prop :=
  ∃ c : Fin n → k, φ = ∑ j, c j • e j ∧ ∀ j : Fin n, j < ν → v (c j) ≤ t j

structure MatrixLinearReductionNs {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ) (m : ℕ → ℕ) (δ : ℝ) : Prop where
  wr : ∀ i i' l, ConvexMeasureNs240 v (G (2 * n₀ + n₁ + 1)) ν (fun j => Real.exp δ * v q ^ m j)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, ν ≤ i → ConvexMeasureNs240 v (G (2 * n₀ + n₁ + 1)) ν (fun _ => Real.exp δ * v q)
    (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

def IsCoreArithmeticMemPred10 : Prop := IsArtinGaloisPropPred4 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = mvpoly_poly_eq_lem_28 X b (u a) η) →
    IsSumExistsPred50 L X β ξ ((2 * genus Ω F - 2) * artin_galois_exists_lem_16 (fun a => β a) b u r)

def IsCoreArithmeticExistsPred244 : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  IsArtinGaloisPropPred4 fun L Ω F _ _ _ _ _ X β s b => genus Ω F = g → ∀ (r ν : ℕ) (m : ℕ → ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (α δ θ : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    0 ≤ α → α ≤ 1 → 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = mvpoly_poly_eq_lem_28 X b (u a) η) →
    CoreArithmeticNs156 (fun a => β a) X b n₀ n₁ G q ν u δ θ → MatrixLinearReductionNs (fun a => β a) X n₀ n₁ G q ν m δ →
      IsSumExistsPred50 L X β ξ ((2 * g - 2) * (max θ (artin_galois_exists_lem_16 (fun a => β a) b u 1 - α * tau_2 (fun a => β a) q) +
        artin_galois_exists_lem_16 (fun a => β a) b u r - artin_galois_exists_lem_16 (fun a => β a) b u 1) +
          3 * (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * tau_2 (fun a => β a) q + A * δ)

def IsCoreArithmeticEqPred1098 : Prop := ArtinGaloisStruct60 ∧ IsArtinGaloisLtPred68 ∧ IsCoreArithmeticMemPred10 ∧ IsCoreArithmeticExistsPred244

end Arithmetic2.Parshin
