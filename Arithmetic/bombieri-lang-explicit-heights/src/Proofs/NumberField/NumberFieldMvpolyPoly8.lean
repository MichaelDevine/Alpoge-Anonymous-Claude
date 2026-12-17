import Proofs.NumberField.NumberFieldPlaceMvpoly16

namespace aux_sym_5167.AuxNs409

def aux_sym_6938 (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
def auxDef_12808 (e : ℕ → ℕ) (n j : ℕ) : ℕ := (aux_sym_6938 e)^[j] n
def finsetDef_171 (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun j => B (auxDef_12808 e n j) d
def auxDef_10462 (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
def auxDef_4517 (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
def auxDef_743 (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
def auxDef_13330 (q m : ℕ) : ℕ := (auxDef_743 q m + 1) ^ (2 * q)
def AuxNs336 (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * auxDef_10462 (auxDef_12808 e (auxDef_4517 n) (auxDef_4517 n)) + auxDef_4517 n + 1 + 8 * (n + 1) ^ 3 +
    auxDef_13330 3 (n + 2) * (n + 1)
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := finsetDef_171 e B (auxDef_4517 n) d

end aux_sym_5167.AuxNs409

noncomputable section
namespace aux_sym_5167.AuxNs409
open NumberField Height MvPolynomial Module AuxNs2565

open Classical in
def matrixDef_211 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F) (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t, if I t ∈ Λ then x (J t) / x (I t) else 1

def numberFieldMvpolyMatrixDef_3 (aux_sym_889 : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L] [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), aux_sym_889 ∨ Λ = ∅ → Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, aux_sym_270 β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ aux_sym_270 (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 = β ∘ .inl} =>
          matrixDef_211 Λ x v p.1.1 p.1.2) ≤
          ∑ s, numberFieldDef_113 β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, numberFieldDef_113 β x b + numberFieldIdealLogDef_6 β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def AuxNs6847 : Prop := ∀ e C, AuxNs2475 e C → numberFieldMvpolyMatrixDef_3 False Set.univ e C C

section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

structure AuxNs343 (β : τ → Bool) (x : τ → F) (n : ℕ) where
  D : Finset τ
  R : τ → MvPolynomial τ ℤ
  small : ∀ l ∈ D, aux_sym_270 β n (R l)
  zero : ∀ l ∈ D, aeval x (R l) = 0
  jacobian : (Matrix.of fun i j : D => aeval x (pderiv j.1 (R i.1))).det ≠ 0
  base : ∀ l ∈ D, β l = true → ∀ l' ∈ (R l).vars, β l' = true

def AuxNs343.Dual {β : τ → Bool} {x : τ → F} {n : ℕ} (S : AuxNs343 β x n) (v : τ → τ → F) : Prop :=
  ∀ s ∉ S.D, (∀ t ∉ S.D, v s t = if s = t then 1 else 0) ∧ ∀ i ∈ S.D, ∑ l, v s l * aeval x (pderiv l (S.R i)) = 0
end State

def auxDef_12438 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n : ℕ)
  (S : AuxNs343 β x n), ∃ v, S.Dual v

def AuxNs2879 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n : ℕ)
  (S : AuxNs343 β x n) (v : τ → τ → F), S.Dual v → (∀ s ∉ S.D, β s = false → ∀ l, β l = true → v s l = 0) ∧
    ∀ l, β l = false → x l = ∑ s ∈ Finset.univ.filter (fun s => s ∉ S.D ∧ β s = false), x s * v s l

def AuxNs6304 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n n' : ℕ)
  (S : AuxNs343 β x n) (v : τ → τ → F) (H : MvPolynomial τ ℤ) (s : τ), S.Dual v → n ≤ n' → aux_sym_270 β n' H → aeval x H = 0 →
    s ∉ S.D → ∑ l, v s l * aeval x (pderiv l H) ≠ 0 → (β s = true → ∀ l ∈ H.vars, β l = true) →
    ∃ S' : AuxNs343 β x n', S'.D = insert s S.D

def mvpolyAevalDef_16 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool) (x : τ → F)
  (e : ℕ) (H : MvPolynomial τ ℤ), H ≠ 0 → aux_sym_270 β e H → aeval x H = 0 →
    ∃ (H' : MvPolynomial τ ℤ) (s : τ), s ∈ H.vars ∧ H'.vars ⊆ H.vars ∧ aux_sym_270 β ((e + 1) ^ (e + 1)) H' ∧ aeval x H' = 0 ∧
      aeval x (pderiv s H') ≠ 0 ∧ (β s = true → ∀ l ∈ H'.vars, β l = true)

def numberFieldMvpolyFinrankDef_49 : Prop := ∀ aux_sym_889 𝒟 e B C, numberFieldMvpolyMatrixDef_3 aux_sym_889 𝒟 e B C →
  ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [NumberField F] (β : τ → Bool) (x : τ → F) (n : ℕ)
    (S : AuxNs343 β x n) (v : τ → τ → F) (Λ : Set τ), S.Dual v → aux_sym_889 ∨ Λ = ∅ → Fintype.card τ ≤ n → finrank ℚ F ∈ 𝒟 →
    (∀ l ∈ Λ, x l ≠ 0) →
    (∃ H : MvPolynomial τ ℤ, H ≠ 0 ∧ aux_sym_270 β (e n) H ∧ (∀ l ∈ H.vars, l ∉ S.D) ∧ aeval x H = 0) ∨
      logHeight (fun p : {p : ({s // s ∉ S.D} → τ) × ({s // s ∉ S.D} → τ) //
          β ∘ p.1 = β ∘ Subtype.val ∧ β ∘ p.2 = β ∘ Subtype.val} => matrixDef_211 Λ x (fun s => v s.1) p.1.1 p.1.2) ≤
        ∑ s : {s // s ∉ S.D}, numberFieldDef_113 β x (β s.1) + (1 / (n + 1) : ℝ) * ∑ b, numberFieldDef_113 β x b + numberFieldIdealLogDef_6 β Λ x +
          B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def auxDef_12036 {τ F : Type} [Field F] [NumberField F] {q : ℕ} (Λ : Set τ) (z : τ → F) (y : Fin q → τ → F) : ℝ :=
  logHeight fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) => matrixDef_211 Λ z (Fin.cons z y) p.1 p.2

def AuxNs5234 : Prop := AuxNs2879 → ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
  [Field F] [NumberField F] (c : κ → F) (z : τ → F) (n : ℕ) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n)
  (v : κ ⊕ τ → κ ⊕ τ → F) (Λ : Set τ), S.Dual v → z ≠ 0 →
    ∃ (q : ℕ) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}), z (s 0) ≠ 0 ∧
      LinearIndependent F (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) ∧
      auxDef_12036 Λ z (fun j : Fin q => v (.inr (s j.succ)) ∘ .inr) ≤
        logHeight (fun p : {p : ({s // s ∉ S.D} → κ ⊕ τ) × ({s // s ∉ S.D} → κ ⊕ τ) //
          Sum.isLeft ∘ p.1 = Sum.isLeft ∘ Subtype.val ∧ Sum.isLeft ∘ p.2 = Sum.isLeft ∘ Subtype.val} =>
            matrixDef_211 (Sum.inr '' Λ) (Sum.elim c z) (fun s => v s.1) p.1.1 p.1.2)

def AuxNs2985 : Prop := ∀ (μ ν F : Type) [Fintype μ] [Fintype ν] [Field F] (M : Matrix μ ν F),
  Fintype.card μ < Fintype.card ν → ∃ (r : ℕ) (u : ν → F), r ≤ Fintype.card μ ∧ u ≠ 0 ∧ M.mulVec u = 0 ∧
    ∀ j, u j = 0 ∨ ∃ (a : Fin r → μ) (b : Fin r → ν), u j = (M.submatrix a b).det ∨ u j = -(M.submatrix a b).det

def AuxNs1932 : Prop := ∀ (ν F : Type) [Fintype ν] [DecidableEq ν] [Field F] (f : ν → MvPolynomial ν F)
  (g : MvPolynomial ν F) (x : ν → F) (P : MvPolynomial ν (Polynomial F)), P ≠ 0 → (∀ i, eval x (f i) = 0) →
    (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0 → eval₂ (Polynomial.aeval g).toRingHom f P = 0 →
    ∃ α, P.coeff α ≠ 0 ∧ (P.coeff α).eval (eval x g) = 0

def AuxNs3282 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F] [NumberField F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : AuxNs343 Sum.isLeft (Sum.elim c z) n) (s : τ), Fintype.card (κ ⊕ τ) ≤ n → z s ≠ 0 →
    (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → logHeight z ≤ auxDef_10462 n * (logHeight c + finrank ℚ F)
def auxDef_6258 : Prop := AuxNs2985 → AuxNs1932 → AuxNs3282

def numberFieldMvpolyFinrankDef_76 (aux_sym_889 : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (z : τ → F), finrank ℚ F ∈ 𝒟 → aux_sym_889 ∨ Λ = ∅ → Fintype.card ι ≤ n + 3 → Fintype.card τ ≤ n + 3 →
    (∀ i, ∃ δ ≤ n + 3, (ρ i).IsHomogeneous δ) → (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) →
      logHeight z ≤ auxDef_10462 (auxDef_12808 e (auxDef_4517 n) (auxDef_4517 n)) * (aux_decl_970 ρ + finrank ℚ F) ∨
      ∃ (q : ℕ) (y : Fin q → τ → F), 0 < q ∧ (∀ j, AuxNs410 ρ z (y j)) ∧
        LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) ∧
        auxDef_12036 Λ z y ≤ (q + 1 + 1 / (n + 1) : ℝ) * logHeight z + (auxDef_4517 n + 1) * aux_decl_970 ρ +
          numberFieldIdealLogDef_6 (fun _ => ()) Λ z + lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + lift e C n (finrank ℚ F)
def auxDef_7868 : Prop := auxDef_12438 → AuxNs2879 → AuxNs6304 → mvpolyAevalDef_16 → numberFieldMvpolyFinrankDef_49 → AuxNs5234 → AuxNs3282 →
  ∀ aux_sym_889 𝒟 e B C, numberFieldMvpolyMatrixDef_3 aux_sym_889 𝒟 e B C → numberFieldMvpolyFinrankDef_76 aux_sym_889 𝒟 e B C

def AuxNs952 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
  (ρ : ι → MvPolynomial τ F) (s : AuxNs134 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F),
  Fintype.card τ ≤ n → s.m ≤ n → s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.MvpolyAlgHomStruct2 ρ z →
    (∀ j, AuxNs410 ρ z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) →
    (q + 1 + q * s.k / s.m : ℝ) * logHeight z ≤
      auxDef_12036 Λ z y + q / s.m * aux_decl_970 s.σ + 8 * (n + 1) ^ 3 * finrank ℚ F

def mvpolyAevalDef_2 : Prop := ∀ (q m : ℕ) (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin q) K),
  (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
  ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous (auxDef_743 q m) → g ∈ Ideal.span (Set.range f)
def numberFieldMvpolyFinrankDef_16 : Prop := ∀ (q m : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (f : ι → MvPolynomial (Fin q) F),
  (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) → ∀ x : Fin q → F,
    m * logHeight x ≤ logHeight (fun a => eval x (f a)) + auxDef_13330 q m * (aux_decl_970 f + finrank ℚ F)
def auxDef_694 : Prop := mvpolyAevalDef_2 → numberFieldMvpolyFinrankDef_16
def auxDef_2556 : Prop := ∀ (N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
  (z : Fin 3 → F) (q : ℕ) (y : Fin q → Fin 3 → F), G.IsHomogeneous N → mvpolyFinsetAevalDef_11 Λ G → (∀ l ∈ Λ, z l ≠ 0) →
    eval z G = 0 → 0 < q → (∀ j, AuxNs410 (fun _ : Unit => G) z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → Fin 3 → F) → q = 1 ∧
      (N - 1 + Λ.card : ℝ) * logHeight z ≤ auxDef_12036 (Λ : Set (Fin 3)) z y +
        (auxDef_13330 3 (N + 2) * (N + 1) : ℕ) * (aux_decl_970 (fun _ : Unit => G) + finrank ℚ F)
def auxDef_4173 : Prop := numberFieldMvpolyFinrankDef_16 → auxDef_2556

def AuxNs3951 : Prop := AuxNs952 → auxDef_2556 → ∀ aux_sym_889 𝒟 e B C, numberFieldMvpolyFinrankDef_76 aux_sym_889 𝒟 e B C →
  numberFieldMvpolyFinrankDef_98 aux_sym_889 𝒟 (AuxNs336 e) (lift e B) (lift e C) ∧ finsetDef_166 aux_sym_889 𝒟 (AuxNs336 e) (lift e B) (lift e C)
def AuxNs5328 : Prop := ∀ e C, Computable e → Computable₂ C → Computable (AuxNs336 e) ∧ Computable₂ (lift e C)

end aux_sym_5167.AuxNs409
