module
public import Proofs.NumberField.NumberFieldPlaceMvpoly45

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037

def numberFieldPlaceMvpolyDef_14 (e C : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), AuxNs332 ρ x v →
      aux_sym_6190 (e g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, matrixDetDef_2 x v (b w) ≠ 0) →
        aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| + C g

def numberFieldPlaceFinrankDef_95 (e C : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ x : Fin n → F, aux_sym_6190 (e g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      ((∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AuxNs6103.aux_sym_4393 w) +
        Real.log |(discr F : ℝ)|) + C g

def auxDef_9033 (e C : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AuxNs6103.aux_sym_280 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), auxDef_4018 g P T → auxDef_12278 g 𝒞 →
    (∀ i, aux_sym_388 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, AuxNs3351 P.x y →
      aux_sym_6190 (e g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.logSumDef_13 y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + C g

end aux_sym_5167.V.AuxNs1934
