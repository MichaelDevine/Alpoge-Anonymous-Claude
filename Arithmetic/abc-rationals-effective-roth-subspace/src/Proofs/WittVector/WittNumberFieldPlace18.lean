import Proofs.WittVector.WittMvpolySubmodule86
import Proofs.WittVector.WittNumberFieldPlace14

noncomputable section

namespace aux_sym_4781.aux_sym_5681.aux_sym_309

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module _root_.aux_sym_4157
open aux_sym_4781.aux_sym_8528 (auxDef_4972 coeffDef_44 aux_decl_258 coeffDef_10 coeffDef_7
    auxDef_402)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def AuxNs2862 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (auxDef_4972 K n (α ⊕ β)), 𝒳 ≤ submoduleDef_45 p _ K 1 k ∧ 𝒳 ≤ submoduleDef_45 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 k,
      coeffDef_10 p K n den ^ E * (Q - coeffDef_7 p K n u ^ a * B) ∈
        aux_sym_5167.aux_sym_8787 p K n k (auxDef_402 p K n den num) * submoduleDef_45 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      coeffDef_10 p K n den ^ E * aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ aux_sym_5167.aux_sym_8787 p K n k (auxDef_402 p K n den num)) * submoduleDef_45 p _ K 1 k

def auxDef_2253 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → auxDef_4972 K n (α ⊕ β)) (A : Fin m → auxDef_4972 K n α)
      (h : MvPolynomial σ K),
    (∀ i, P i ∈ submoduleDef_45 p _ K τ γ ∧ P i ∈ submoduleDef_45 p _ K 1 k ∧ R i ∈ submoduleDef_45 p _ K 1 k ∧ A i ∈ submoduleDef_45 p _ K 1 k ∧
      coeffDef_44 p K n den num (P i - coeffDef_7 p K n u * R i)) ∧
    h ≠ 0 ∧ h.IsHomogeneous κ ∧
    coeffDef_44 p K n den num
      (coeffDef_10 p K n den * aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) h) -
        ∑ i, aux_decl_258 p K n .inl (A i) * P i)

structure AuxNs6790 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) : Prop where
  discr : aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ ρ * J
  small : ∀ g, aux_sym_5167.aux_sym_349.aux_sym_2211 (c g) ≤ ρ * J
  size : ∀ l, aux_sym_5167.aux_sym_349.aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k
  aux_sym_3930 : aux_sym_416 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, aux_sym_416 c (z ∘ .inl) den * z (.inr l) = aux_sym_416 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ aux_sym_5167.aux_sym_17 M ≤ k * J

def numberFieldMvpolyCoeffDef_4 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧
    (∀ a, aux_sym_5167.aux_sym_349.aux_sym_2211 (H.coeff a) ≤ r) ∧ eval y H = 0

abbrev auxDef_3118 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def mvpolyDef_41 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    β ⊕ Bool ⊕ μ × μ → MvPolynomial (auxDef_3118 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev aux_sym_758 (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2

abbrev optionDef_102 (ζ φ : Type) : Type := Option (φ × Bool × ζ)

def aux_sym_758.aux_decl_360 {ι φ : Type} (f : φ) (s : Bool) : aux_sym_758 ι φ :=
  .inr (.inl (f, if s then 1 else 0))

def aux_sym_758.aux_sym_167 {σ ν φ : Type} (o : Option σ) : aux_sym_758 (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def auxDef_8776 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : aux_sym_758 ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4) (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (aux_sym_758.aux_decl_360 f s) ^ A * D *
    ∏ f' ∈ Finset.univ.erase f, β f'

def AuxNs5676 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : AuxNs3197 γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ aux_sym_758 ι φ) ℤ)
    (num : optionDef_102 ζ φ → MvPolynomial (Option γ ⊕ aux_sym_758 ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_758 ι φ → R),
    (IsUnit (aux_sym_416 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → mvpolyPolyEvalDef_8 c t Θ 𝒜.W = 0 →
      let D := aux_sym_416 c t 𝒜.D
      let β := fun f => mvpolyPolyEvalDef_8 c t Θ (𝒜.β f)
      (IsUnit (aux_sym_416 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
        (∀ f, IsUnit (β f)) ∧ (∀ f s, IsUnit (x (aux_sym_758.aux_decl_360 f s))) ∧
        (∀ j, IsUnit (x (.inr (.inr j)))) ∧ IsUnit (auxDef_8776 A x D β 2 true)) ∧
      aux_sym_416 c' x den * x (.inl none) ^ e * ∏ f, β f =
        aux_sym_416 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) *
          auxDef_8776 A x D β 2 true ∧
      (IsUnit (aux_sym_416 c' x den) → ∀ w : optionDef_102 ζ φ → R,
        (∀ l, aux_sym_416 c' x den * w l = aux_sym_416 c' x (num l)) ↔
          (∀ f s i, D * w (some (f, s, i)) =
              x (aux_sym_758.aux_decl_360 f s) * mvpolyPolyEvalDef_8 c t Θ (𝒜.z f i)) ∧
          x (.inr (.inr 1)) * auxDef_8776 A x D β 2 true =
            x (.inr (.inr 0)) *
              (auxDef_8776 A x D β 3 false + w none * auxDef_8776 A x D β 2 true))

def numberFieldPlaceFinrankDef_87 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F

def numberFieldFinrankLogDef_115 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

end aux_sym_4781.aux_sym_5681.aux_sym_309
