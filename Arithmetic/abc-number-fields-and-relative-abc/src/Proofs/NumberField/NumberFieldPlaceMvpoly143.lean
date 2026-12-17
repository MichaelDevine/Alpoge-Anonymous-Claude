import Proofs.NumberField.NumberFieldMvpolyCoeff2

noncomputable section
namespace aux_sym_5167.AuxNs409
open NumberField Height MvPolynomial Module

section
variable {F : Type} [Field F]

open Classical in
def numberFieldIdealLogDef_6 [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) : ℝ :=
  ∑ᶠ w : FinitePlace F, if ∃ l ∈ Λ, ∃ l', β l' = β l ∧ w (x l) < w (x l') then
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

def aux_decl_970 [NumberField F] {ι τ : Type} (f : ι → MvPolynomial τ F) : ℝ :=
  logHeight fun p : Σ i, (f i).support => (f p.1).coeff p.2

def AuxNs410 {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F)
    (x y : τ → L) : Prop :=
  ∀ i, ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

open Classical in
structure AuxNs134 (F : Type) [Field F] {τ : Type} (Λ : Set τ) where
  m : ℕ
  W : ℕ
  k : ℕ
  N : ℕ
  σ : Fin N × τ → MvPolynomial (τ ⊕ τ) F
  pos : 0 < m
  homogeneous : ∀ p, (σ p).IsWeightedHomogeneous
    (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun l => (if l ∈ Λ then 0 else 1, 1)) (W, m)

open Classical in
def AuxNs134.aux_sym_42 {τ L : Type} {Λ : Set τ} (s : AuxNs134 F Λ) [Field L] [Algebra F L]
    (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))

structure AuxNs134.MvpolyAlgHomStruct2 {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : AuxNs134 F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, AuxNs410 ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.aux_sym_42 a b z y =
      z b ^ (s.W + s.k) * s.aux_sym_42 a c z y
  aux_sym_931 : ∀ y, AuxNs410 ρ z y → ∀ a b (t : F), s.aux_sym_42 a b z (y + t • z) = s.aux_sym_42 a b z y
  free : ∀ y : τ → AlgebraicClosure F, AuxNs410 ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.aux_sym_42 a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y =
        t • (algebraMap F _ ∘ z)

def mvpolyFinsetAevalDef_11 (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧
      (c ∈ Λ → P c ≠ 0)
end

def numberFieldMvpolyFinrankDef_98 (aux_sym_889 : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
      (ρ : ι → MvPolynomial τ F)
    (s : AuxNs134 F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → aux_sym_889 ∨ Λ = ∅ → Fintype.card ι ≤ n →
        Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.MvpolyAlgHomStruct2 ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ numberFieldIdealLogDef_6 (fun _ => ()) Λ z +
        A n * (aux_decl_970 ρ + aux_decl_970 s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def finsetDef_166 (aux_sym_889 : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
      (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → aux_sym_889 ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → mvpolyFinsetAevalDef_11 Λ G →
        (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤
          numberFieldIdealLogDef_6 (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (aux_decl_970 (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

end aux_sym_5167.AuxNs409

end

namespace aux_sym_5167.AuxNs409

def aux_sym_6938 (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
def auxDef_12808 (e : ℕ → ℕ) (n j : ℕ) : ℕ := (aux_sym_6938 e)^[j] n
def finsetDef_171 (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun j => B (auxDef_12808 e n j) d
def auxDef_10462 (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
def auxDef_4517 (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
def auxDef_743 (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
def auxDef_13330 (q m : ℕ) : ℕ := (auxDef_743 q m + 1) ^ (2 * q)
def AuxNs336 (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * auxDef_10462 (auxDef_12808 e (auxDef_4517 n) (auxDef_4517 n)) + auxDef_4517 n + 1 + 8 *
      (n + 1) ^ 3 +
    auxDef_13330 3 (n + 2) * (n + 1)
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := finsetDef_171 e B (auxDef_4517 n) d

end aux_sym_5167.AuxNs409

noncomputable section
namespace aux_sym_5167.AuxNs409
open NumberField Height MvPolynomial Module AuxNs2565

open Classical in
def matrixDef_211 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F)
    (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t,
        if I t ∈ Λ then x (J t) / x (I t) else 1

def numberFieldMvpolyMatrixDef_3 (aux_sym_889 : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L]
      [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), aux_sym_889 ∨ Λ = ∅ →
        Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, aux_sym_270 β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) →
          (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ aux_sym_270 (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 =
            β ∘ .inl} =>
          matrixDef_211 Λ x v p.1.1 p.1.2) ≤
          ∑ s, numberFieldDef_113 β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b,
              numberFieldDef_113 β x b + numberFieldIdealLogDef_6 β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

end State

end aux_sym_5167.AuxNs409

end
