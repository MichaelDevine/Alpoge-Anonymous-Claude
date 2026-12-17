import Proofs.NumberField.NumberFieldPlaceFinrank22

noncomputable section
namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349 MvPolynomial
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

structure AuxNs5907 (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  aux_sym_692 : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  aux_sym_10152 : Fin (r ^ 2 + 1) → 𝓞 F
  aux_sym_2268 : ℤ
  nb : ℤ
  aux_sym_6833 : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  aux_sym_6198 : ℤ
  aux_sym_6682 : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  aux_sym_10896 : (aux_sym_2268 : 𝓞 F) * a = (∏ j, aux_sym_692 j ^ ex r j) * a₂
  aux_sym_8738 : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  aux_sym_4538 : (aux_sym_6833 : 𝓞 F) * c = (∏ j, aux_sym_10152 j ^ ex r j) * c₂
  eα : ζ * α = aux_sym_6198
  eβ : ξ * β = aux_sym_6682
  aux_sym_8077 : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : aux_sym_2268 ≠ 0 ∧ nb ≠ 0 ∧ aux_sym_6833 ≠ 0 ∧ aux_sym_6198 ≠ 0 ∧ aux_sym_6682 ≠ 0 ∧ M₀ ≠ 0

namespace AuxNs5907
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxNs5907 F r)
def M₁ : ℤ := R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833
def μ : ℤ := R.M₀ * R.M₁
def U : 𝓞 F := ∏ j, R.aux_sym_692 j ^ ex r j
def V : 𝓞 F := ∏ j, R.ub j ^ ex r j
def W : 𝓞 F := ∏ j, R.aux_sym_10152 j ^ ex r j
def a₁ : 𝓞 F := R.ζ ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.nb * R.aux_sym_6833 * R.a₂
def b₁ : 𝓞 F := R.ξ ^ r * (R.aux_sym_6198 : 𝓞 F) ^ r * R.aux_sym_2268 * R.aux_sym_6833 * R.b₂
def c₁ : 𝓞 F := (R.aux_sym_6198 : 𝓞 F) ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.aux_sym_2268 * R.nb * R.c₂
def s' : 𝓞 F := (R.s₀ + R.t₀) * R.a₁
def t' : 𝓞 F := R.t₀ * R.b₁
def φ : 𝓞 F := (∏ j, R.aux_sym_692 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.aux_sym_10152 j ^ (ex r j - 1))
end AuxNs5907

def auxDef_2471 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxNs5907 F r) : AuxStruct24 r → 𝓞 F
  | Sum.inl i => ![R.α, R.β, (R.μ : 𝓞 F) * R.U * R.a₁, (R.μ : 𝓞 F) * R.V * R.b₁,
      (R.μ : 𝓞 F) * R.M₁ * R.a, (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a), (R.μ : 𝓞 F) * R.M₁ * R.c,
      (R.μ : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.φ] i
  | Sum.inr (Sum.inl i) => ![R.t' * R.c₁, R.s' * R.c₁, R.t' * R.a₁ - R.s' * R.b₁] i
  | Sum.inr (Sum.inr vj) => ![R.aux_sym_692, R.ub, R.aux_sym_10152] vj.1 vj.2

def numberFieldFinrankIdealDef_17 {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * aux_sym_7133 F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → aux_sym_2211 (∏ j, u j ^ k j) ≤ aux_sym_2211 y + (r : ℝ) ^ 4 * aux_sym_7133 F) ∧
    (1 - 2 / (r : ℝ)) * aux_sym_4393 y - numberFieldIdealLogDef_5 (Ideal.span {y}) ≤ aux_sym_4393 (∏ j, u j ^ (ex r j - 1))

def numberFieldFinrankLogDef_95 {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * aux_sym_7133 F ∧ aux_sym_2211 (y * ζ ^ r) ≤ aux_sym_4393 y / finrank ℚ F + r * aux_sym_7133 F ∧
    aux_sym_2211 α ≤ aux_sym_2211 y / r + finrank ℚ F * aux_sym_7133 F

structure NumberFieldFinrankIdealStruct {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxNs5907 F r) (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  aux_sym_10091 : aux_sym_2211 R.c ≤ aux_sym_4157.ht X + aux_sym_7133 F
  aux_sym_10261 : aux_sym_2211 R.a ≤ aux_sym_4157.ht X + aux_sym_7133 F + (3 * finrank ℚ F + 1)
  aux_sym_1749 : aux_sym_2211 (R.c - R.a) ≤ aux_sym_4157.ht X + aux_sym_7133 F + (3 * finrank ℚ F + 1) + 1
  aux_sym_6833 : finrank ℚ F * (aux_sym_4157.ht X - (3 * finrank ℚ F + 1)) ≤ aux_sym_4393 R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * aux_sym_7133 F
  aux_sym_6549 : numberFieldIdealLogDef_5 (Ideal.span {R.a}) + numberFieldIdealLogDef_5 (Ideal.span {R.c - R.a}) + numberFieldIdealLogDef_5 (Ideal.span {R.c}) ≤
    finrank ℚ F * aux_sym_4157.finrankIdealLogDef_6 X + 3 * (finrank ℚ F * aux_sym_7133 F)
  aux_sym_6198 : numberFieldFinrankIdealDef_17 r R.aux_sym_692 R.aux_sym_2268 R.a
  aux_sym_6682 : numberFieldFinrankIdealDef_17 r R.ub R.nb (R.c - R.a)
  sc : numberFieldFinrankIdealDef_17 r R.aux_sym_10152 R.aux_sym_6833 R.c
  aux_sym_5893 : numberFieldFinrankLogDef_95 r R.ζ R.α R.aux_sym_6198 R.a
  aux_sym_6092 : numberFieldFinrankLogDef_95 r R.ξ R.β R.aux_sym_6682 (R.c - R.a)
  aux_sym_9591 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) + auxDef_12330 (finrank ℚ F) * aux_sym_7133 F
  aux_sym_2143 : aux_sym_2211 R.s₀ ≤ finrank ℚ F * aux_sym_2211 R.c + auxDef_12330 (finrank ℚ F) * aux_sym_7133 F

def numberFieldDef_80 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ X : F, X ≠ 0 → X ≠ 1 →
  (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) → ∃ R : AuxNs5907 F r, NumberFieldFinrankIdealStruct R X

def AuxNs5622 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (R : AuxNs5907 F r) (i : Fin 7),
  aeval (auxDef_2471 R) (rel r i) = 0

def numberFieldFinrankDef_67 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : AuxNs5907 F r),
  NumberFieldFinrankIdealStruct R X → δ * aux_sym_4157.ht X - (7 * finrank ℚ F + 5) ≤ aux_sym_4157.ht X - aux_sym_4157.finrankIdealLogDef_6 X →
  (auxDef_4394 (finrank ℚ F) r : ℝ) * aux_sym_7133 F ≤ aux_sym_4157.ht X →
  aux_sym_4804 (finrank ℚ F) r δ (aux_sym_4157.ht X) (auxDef_4394 (finrank ℚ F) r * aux_sym_7133 F) (auxDef_2471 R)

def numberFieldFinrankDef_49 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (X : F) (R : AuxNs5907 F r),
  NumberFieldFinrankIdealStruct R X → (auxDef_4394 (finrank ℚ F) r : ℝ) * aux_sym_7133 F ≤ aux_sym_4157.ht X →
  (∀ x, aux_sym_2211 (auxDef_2471 R x) ≤ 10 * finrank ℚ F * aux_sym_4157.ht X) ∧
  (∀ x ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.a, AuxStruct24.b, AuxStruct24.c} : Set (AuxStruct24 r)), aux_sym_2211 (auxDef_2471 R x) ≤ aux_sym_4157.ht X + auxDef_4394 (finrank ℚ F) r * aux_sym_7133 F) ∧
  (aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_decl_274) ≤ aux_sym_4157.ht X / r + auxDef_4394 (finrank ℚ F) r * aux_sym_7133 F ∧
    aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_sym_246) ≤ aux_sym_4157.ht X / r + auxDef_4394 (finrank ℚ F) r * aux_sym_7133 F) ∧
  aux_sym_2211 (auxDef_2471 R AuxStruct24.m) ≤ auxDef_4394 (finrank ℚ F) r * aux_sym_7133 F

def numberFieldFinrankNormDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : AuxNs5907 F r),
  NumberFieldFinrankIdealStruct R X → δ * aux_sym_4157.ht X - (7 * finrank ℚ F + 5) ≤ aux_sym_4157.ht X - aux_sym_4157.finrankIdealLogDef_6 X →
  (auxDef_4394 (finrank ℚ F) r : ℝ) * aux_sym_7133 F ≤ aux_sym_4157.ht X →
  auxDef_2471 R AuxStruct24.c ≠ 0 ∧ auxDef_2471 R AuxStruct24.m ≠ 0 ∧
  finrank ℚ F * (aux_sym_4157.ht X - auxDef_4394 (finrank ℚ F) r * aux_sym_7133 F) ≤ aux_sym_17 (Algebra.norm ℤ (auxDef_2471 R AuxStruct24.c)) ∧
  finrank ℚ F * (aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_decl_275) + aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_sym_3389) + aux_sym_4157.ht X * (δ - 6 / r) - auxDef_4394 (finrank ℚ F) r * aux_sym_7133 F) ≤
    aux_sym_17 (Algebra.norm ℤ (auxDef_2471 R AuxStruct24.aux_sym_18)) ∧
  aux_sym_17 (Algebra.norm ℤ (auxDef_2471 R AuxStruct24.aux_sym_18)) ≤ 10 * finrank ℚ F * aux_sym_4157.ht X

def auxDef_2263 : Prop := numberFieldPlaceFinrankDef_24 → auxDef_917 → AuxStruct11 → numberFieldFinrankLogDef_46 → numberFieldFinrankIdealDef → numberFieldDef_80
def auxDef_6232 : Prop := auxDef_4380 → numberFieldFinrankDef_49
def auxDef_14099 : Prop := auxDef_4380 → numberFieldFinrankNormDef_2

end aux_sym_5167.F
