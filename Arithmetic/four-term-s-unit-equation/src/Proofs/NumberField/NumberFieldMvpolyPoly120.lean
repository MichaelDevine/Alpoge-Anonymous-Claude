import Proofs.NumberField.NumberFieldAlgHomExp2

noncomputable section
namespace aux_sym_5167.AuxNs2095
open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899

section AuxNs5246
variable {R : Type} [CommRing R]

def aux_sym_3862 (m p t : R) : R :=
  m ^ 4 - p * t * (5248 * m ^ 2 + 81920 * m * (p + t) + 262144 * (p ^ 2 + t ^ 2) + 192512 * p * t)

def auxDef_523 (u : Fin 4 → R) : R := aux_sym_3862 ((u 0 - u 1) ^ 2 - 4 * (u 2 * u 3)) (u 0 * u 1) (u 2 * u 3)

def aux_sym_71 (j : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 j.succ

def auxDef_13978 (u : Fin 4 → R) : Prop := ∃ j, auxDef_523 (u ∘ aux_sym_71 j) = 0

variable (R) in
def aux_sym_7777 : Set (R × R) := {P | P.2 ^ 2 = P.1 ^ 3 + P.1 + 2}

def aux_sym_187 (P : R × R) : Fin 4 → R :=
  ![(P.1 ^ 2 + 3 - 2 * P.2) ^ 2, (P.1 ^ 2 + 3 + 2 * P.2) ^ 2, -2 * (P.1 + 1) ^ 4, -32]

end AuxNs5246

def AuxNs3403 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K),
  (∑ i, u i = 0 ∧ auxDef_523 u = 0) ↔ ∃ c : K, u = c • ![1, 1, -2, 0] ∨ ∃ P ∈ aux_sym_7777 K, u = c • aux_sym_187 P

def AuxNs164 : Prop := ∃ d : Polynomial ℚ, d ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (F : Subfield K),
  ∀ P ∈ aux_sym_7777 K, Polynomial.aeval P.1 d ≠ 0 → (∀ i, aux_sym_187 P i ∈ F) → P.1 ∈ F ∧ P.2 ∈ F

def mvpolySumDef_32 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  Irreducible (auxDef_523 ![.X 0, .X 1, .X 2, -(.X 0 + .X 1 + .X 2)] : MvPolynomial (Fin 3) K) ∧
    Function.Injective fun j => {u : Fin 4 → K | ∑ i, u i = 0 ∧ auxDef_523 (u ∘ aux_sym_71 j) = 0}

def aux_sym_142 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (a : Fin 4 → F) : Prop :=
  ∀ v ∉ S, ∀ k, (∀ j, v.valuation F (a j) ≤ v.valuation F (a k)) →
    ∀ i, v.valuation F (a i / a k) = 1 ∨ v.valuation F (a i / a k) ≤ WithZero.exp (-7 : ℤ)

def numberFieldFinrankLogDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  ∀ a : Fin 4 → F, auxDef_210 a → aux_sym_142 S a → auxDef_13978 a ∨
    logHeight a ≤ ack 13 28 * aux_decl_297 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldDef_221 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  (∀ v ∉ S, v.valuation F 2 = 1) → ({a : Fin 4 → F | a 0 = 1 ∧ auxDef_210 a ∧ aux_sym_142 S a}.Infinite ↔ (aux_sym_7777 F).Infinite)

def auxDef_10273 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = WithZero.exp (-1 : ℤ)) →
    {P : Projectivization F (Fin 4 → F) | P.rep 0 ^ 8 + P.rep 1 ^ 8 = P.rep 2 ^ 8 + P.rep 3 ^ 8 ∧
      P.rep 0 ^ 8 + P.rep 1 ^ 8 ≠ 0 ∧ P.rep 0 ^ 8 ≠ P.rep 2 ^ 8 ∧ P.rep 0 ^ 8 ≠ P.rep 3 ^ 8}.Finite

def auxDef_7252 {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (aux_decl_297 fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def OffLinesInternal : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → auxDef_7252 29 N c x

section AuxNs6255
variable (k : Type) [Field k]

def AuxNs2755 {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Prop := ∃ i j, Transcendental k (a i / a j)

def aux_decl_194 {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Set (Fin 4 → k) :=
  {x | ∀ (n : ℕ) (G : MvPolynomial (Fin 4) k), G.IsHomogeneous n → MvPolynomial.aeval a G = 0 →
    MvPolynomial.eval x G = 0}

def sumDef_28 (N : ℕ) : Set (Set (Fin 4 → k)) := {C | ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L),
  AuxNs699 k L ∧ aux_sym_2928 k L ≤ 1 ∧ AuxNs2755 k a ∧ ∑ i, a i ^ N = 0 ∧ C = aux_decl_194 k a}

variable {k} in
def auxDef_2049 {L : Type} [Field L] [Algebra k L] (ζ η : k) (y : Fin 4 → L) : Prop := y 0 = ζ • y 1 ∧ y 2 = η • y 3

variable {k} in
def auxDef_7056 {L : Type} [Field L] [Algebra k L] (δ β γ : k) (y : Fin 4 → L) : Prop :=
  δ • y 0 ^ 2 - γ ^ 2 • y 1 ^ 2 = (δ * β) • (y 2 * y 3) ∧ δ • y 2 ^ 2 + β ^ 2 • y 3 ^ 2 = (δ * γ) • (y 0 * y 1)

def aux_sym_51 (N : ℕ) : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (ζ η : k), ζ ^ N = -1 ∧ η ^ N = -1 ∧ C = {x | auxDef_2049 ζ η (x ∘ aux_sym_71 j)}}

def auxDef_556 : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ C = {x | auxDef_7056 δ β γ (x ∘ aux_sym_71 j)}}

end AuxNs6255

def auxDef_10016 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (N : ℕ), 7 ≤ N →
  sumDef_28 k N = if N = 8 then aux_sym_51 k N ∪ auxDef_556 k else aux_sym_51 k N

def AuxNs4497 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
  (∀ N, 0 < N → (aux_sym_51 k N).ncard = 3 * N ^ 2) ∧ (auxDef_556 k).ncard = 384 ∧ Disjoint (aux_sym_51 k 8) (auxDef_556 k)

end aux_sym_5167.AuxNs2095
