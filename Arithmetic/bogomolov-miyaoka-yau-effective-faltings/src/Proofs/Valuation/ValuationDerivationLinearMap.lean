import Proofs.IntermediateField.IntermediateFieldValuationDerivation44

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module AuxNs6291
open scoped NNReal Classical

section

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def algHomFinsetDef {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (P : Finset S.aux_sym_10325) (w : Ω) : Set F :=
  {η | η ∈ X.R 2 0 ∧ aux_sym_5384 X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ e, b e ≤ b w ∧ ∃ a ∈ M.AuxStruct4 β, ∃ a' ∈ M.AuxStruct4 β,
    η * M.gen X β ^ 2 - algebraMap Ω F e = M.par β * a + M.par (S.aux_sym_2786 β) * a'}

variable (L) in
def linearMapFinsetSumDef_2 {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S)
  (P : Finset S.aux_sym_10325) (w : Ω), AuxStruct266 X b M P ∧ (∀ β ∈ P, M.aux_sym_7899 b β w) ∧
    (2 * aux_sym_2928 Ω F - 2) * drop (aux_sym_156 b (algHomFinsetDef X b M P w))
      (aux_sym_156 b (algHomFinsetDef X b M P w) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
        3 * ∑ β ∈ P, aux_sym_6360 (b w) ^ 2 / M.aux_sym_272 β ≤ y + ε

end

def derivationLinearMapAlgHomDef : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω)
  (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → AuxNs1031 d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → aux_sym_1211 C.X a η = 0) →
    ∀ φ : aux_sym_3292 L t → ℝ, AuxNs46 φ → (∀ b, linearMapFinsetSumDef_2 L C.X b.1 ξ (φ b)) → C.aux_sym_5702 ≤ aux_sym_181 φ

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K)

def AuxNs985 {n : ℕ} (e : Fin n → K) (ν : ℕ) (t : ℕ → ℝ) (φ : K) : Prop :=
  ∃ c : Fin n → k, φ = ∑ j, c j • e j ∧ ∀ j : Fin n, j < ν → v (c j) ≤ t j

structure AuxNs5263 {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ) (m : ℕ → ℕ) (δ : ℝ) : Prop where
  wr : ∀ i i' l, AuxNs985 v (G (2 * n₀ + n₁ + 1)) ν (fun j => Real.exp δ * v q ^ m j)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, ν ≤ i → AuxNs985 v (G (2 * n₀ + n₁ + 1)) ν (fun _ => Real.exp δ * v q)
    (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

def linearMapDef_18 : Prop := valuationNnrealDef_4 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = aux_sym_352 X b (u a) η) →
    linearMapFinsetSumDef_2 L X β ξ ((2 * aux_sym_2928 Ω F - 2) * aux_sym_308 (fun a => β a) b u r)

def linearMapFinsetSumDef_4 : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  valuationNnrealDef_4 fun L Ω F _ _ _ _ _ X β s b => aux_sym_2928 Ω F = g → ∀ (r ν : ℕ) (m : ℕ → ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (α δ θ : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    0 ≤ α → α ≤ 1 → 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = aux_sym_352 X b (u a) η) →
    AuxNs306 (fun a => β a) X b n₀ n₁ G q ν u δ θ → AuxNs5263 (fun a => β a) X n₀ n₁ G q ν m δ →
      linearMapFinsetSumDef_2 L X β ξ ((2 * g - 2) * (max θ (aux_sym_308 (fun a => β a) b u 1 - α * aux_sym_358 (fun a => β a) q) +
        aux_sym_308 (fun a => β a) b u r - aux_sym_308 (fun a => β a) b u 1) +
          3 * (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * aux_sym_358 (fun a => β a) q + A * δ)

def auxDef_5254 : Prop := derivationLinearMapDef_4 ∧ auxDef_9735 ∧ linearMapDef_18 ∧ linearMapFinsetSumDef_4

end aux_sym_5167.AuxNs6225
