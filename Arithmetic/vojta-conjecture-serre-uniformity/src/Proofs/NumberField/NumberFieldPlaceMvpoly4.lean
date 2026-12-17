import Proofs.NumberField.NumberFieldPlaceMvpoly45
import Proofs.NumberField.NumberFieldMvpolyFinrank39

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open NumberField Height MvPolynomial Module aux_sym_5167.V
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 aux_sym_6190 AuxNs3351 AuxNs332 matrixDetDef_2 auxDef_4018 auxDef_12278)

variable (G : ℕ → ℕ)

def numberFieldSumDef_15 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), AuxNs332 ρ x v →
      aux_sym_6190 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, matrixDetDef_2 x v (b w) ≠ 0) →
        aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * auxDef_26 (G g) F

def AuxNs2475 : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, AuxNs2565.aux_sym_270 β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), AuxNs332 ρ x v →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ AuxNs2565.aux_sym_270 (β ∘ .inl) (G n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, AuxNs2565.numberFieldDef_113 β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, AuxNs2565.numberFieldDef_113 β x b +
            finrank ℚ F * auxDef_26 (G n) F

def numberFieldPlaceFinrankDef_30 : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), aux_sym_6190 (G g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AuxNs6103.aux_sym_4393 w) +
      finrank ℚ F * auxDef_26 (G g) F

def AuxNs1390 : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → aux_sym_388 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ aux_sym_388 (G g) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ finrank ℚ F * auxDef_26 (G g) F

def AuxNs2905 : Prop :=
  ∀ (g : ℕ) (P : aux_sym_4157.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AuxNs6103.aux_sym_280 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), auxDef_4018 g P T → auxDef_12278 g 𝒞 →
    (∀ i, aux_sym_388 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y → aux_sym_6190 (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.logSumDef_13 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + auxDef_26 (G g) F

def AuxNs6293 : Prop := numberFieldSumDef_15 G ∧ AuxNs2475 G ∧ numberFieldPlaceFinrankDef_30 G ∧ AuxNs1390 G ∧ AuxNs2905 G

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
