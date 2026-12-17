module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48
public import Proofs.NumberField.NumberFieldMvpolyMatrix57
public import Proofs.NumberField.NumberFieldPlaceMvpoly32

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037
open aux_sym_4157 NumberField Height MvPolynomial Module

def AuxNs332 {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval x (ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0

def matrixDetDef_2 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] (x : ι → F) (v : σ → ι → F) (I : σ → ι) : F :=
  (Matrix.of fun s t => v s (I t) / x (I t)).det

def numberFieldSumDef_15 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), AuxNs332 ρ x v →
      aux_sym_6190 (e g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, matrixDetDef_2 x v (b w) ≠ 0) →
        aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldPlaceFinrankDef_30 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), aux_sym_6190 (e g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AuxNs6103.aux_sym_4393 w) +
      C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AuxNs587 (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ aux_sym_388 (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (aux_sym_9553 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)

def AuxNs1390 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → aux_sym_388 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ aux_sym_388 (e g) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxDef_4018 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, aux_sym_9536 g (P.x ∘ T) (P.x b)) ∧ ∀ j, aux_sym_388 g (P.g j)

def auxDef_12278 (g : ℕ) {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : AuxNs6103.aux_sym_280 P m k f) : Prop :=
  m + k + N + 𝒞.aux_sym_5798 + 𝒞.aux_sym_10853 + 𝒞.den ≤ g ∧ (∀ t, aux_sym_388 g (𝒞.s t) ∧ aux_sym_388 g (𝒞.r t)) ∧
    (∀ t i a, aux_sym_388 g (𝒞.c t i a)) ∧ ∀ t a l i, AuxNs6360 g P.x (𝒞.u t a l i)

def AuxNs2905 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AuxNs6103.aux_sym_280 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), auxDef_4018 g P T → auxDef_12278 g 𝒞 →
    (∀ i, aux_sym_388 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y → aux_sym_6190 (e g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.logSumDef_13 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end aux_sym_5167.V.aux_sym_7037
