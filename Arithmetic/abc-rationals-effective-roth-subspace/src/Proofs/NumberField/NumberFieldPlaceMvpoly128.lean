import Proofs.NumberField.NumberFieldPlaceMvpoly129
import Proofs.NumberField.NumberFieldMvpolyMatrix109
import Proofs.NumberField.NumberFieldPlaceMvpoly130
import Proofs.MvPolynomial.MvpolyPolyMatrix144

noncomputable section

namespace aux_sym_4781.AuxNs508

open aux_sym_5167.V.aux_sym_7037 aux_sym_4157 _root_.NumberField Height MvPolynomial Module

def numberFieldLogCardDef (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      aux_sym_5167.V.aux_sym_7037.AuxNs332 ρ x v → aux_sym_6190 (e g) (x ∘ .inl) ∨
        ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
          (∀ w, aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 x v (b w) ≠ 0) →
          aux_sym_5167.V.aux_sym_5267 (aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 x v) (fun I s => x (I s)) a b ≤
            (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
              C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldPlaceFinrankDef_60 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    aux_sym_6190 (e g) x ∨
      logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
        (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          aux_sym_5167.V.AuxNs6103.aux_sym_4393 w) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def mvpolyFinsetEvalDef_3 (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ aux_sym_388 (e g) H ∧
        eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (aux_sym_9553 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)

def numberFieldMvpolyFinrankDef_2 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N →
    aux_sym_388 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
      aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ aux_sym_388 (e g) H ∧
          aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinrankDef_80 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : aux_sym_5167.V.AuxNs6103.aux_sym_280 P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    aux_sym_5167.V.aux_sym_7037.auxDef_4018 g P T → aux_sym_5167.V.aux_sym_7037.auxDef_12278 g 𝒞 → (∀ i, aux_sym_388 g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y →
      aux_sym_6190 (e g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.logSumDef_13 y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end aux_sym_4781.AuxNs508
