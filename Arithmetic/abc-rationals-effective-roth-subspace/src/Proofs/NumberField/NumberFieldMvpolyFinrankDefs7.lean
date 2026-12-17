import Proofs.NumberField.NumberFieldIdealNorm
import Proofs.NumberField.NumberFieldMvpolyFinrank128

section

noncomputable section

namespace aux_sym_4781.AuxNs3872

open _root_.NumberField Module
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

structure AuxNs5025 (F : Type) [Field F] [NumberField F] (r : ℕ) where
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

namespace AuxNs5025

variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxNs5025 F r)

def auxDef_5125 : ℤ := R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833

def aux_sym_226 : ℤ := R.M₀ * R.auxDef_5125

def aux_decl_734 : 𝓞 F := ∏ j, R.aux_sym_692 j ^ ex r j

def aux_decl_531 : 𝓞 F := ∏ j, R.ub j ^ ex r j

def prodDef_2 : 𝓞 F := ∏ j, R.aux_sym_10152 j ^ ex r j

def auxDef_11349 : 𝓞 F := R.ζ ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.nb * R.aux_sym_6833 * R.a₂

def auxDef_12474 : 𝓞 F := R.ξ ^ r * (R.aux_sym_6198 : 𝓞 F) ^ r * R.aux_sym_2268 * R.aux_sym_6833 * R.b₂

def auxDef_8950 : 𝓞 F := (R.aux_sym_6198 : 𝓞 F) ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.aux_sym_2268 * R.nb * R.c₂

def auxDef_9746 : 𝓞 F := (R.s₀ + R.t₀) * R.auxDef_11349

def auxDef_5789 : 𝓞 F := R.t₀ * R.auxDef_12474

def prodDef_60 : 𝓞 F :=
  (∏ j, R.aux_sym_692 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.aux_sym_10152 j ^ (ex r j - 1))

private theorem aux_eq_lem_10014 :
    (R.auxDef_5125 : 𝓞 F) = (R.aux_sym_6198 : 𝓞 F) ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833 := by
  push_cast [auxDef_5125]; ring

private theorem aux_eq_lem_9951 :
    R.α ^ r * (R.aux_decl_734 * R.auxDef_11349) = R.auxDef_5125 * R.a := by
  have hz : R.ζ ^ r * R.α ^ r = (R.aux_sym_6198 : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  have aux_sym_10896 : (R.aux_sym_2268 : 𝓞 F) * R.a = R.aux_decl_734 * R.a₂ := R.aux_sym_10896
  rw [aux_eq_lem_10014, auxDef_11349]
  linear_combination (R.aux_decl_734 * (R.aux_sym_6682 : 𝓞 F) ^ r * R.nb * R.aux_sym_6833 * R.a₂) * hz -
    ((R.aux_sym_6198 : 𝓞 F) ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.nb * R.aux_sym_6833) * aux_sym_10896

private theorem aux_eq_lem_7728 :
    R.β ^ r * (R.aux_decl_531 * R.auxDef_12474) = R.auxDef_5125 * (R.c - R.a) := by
  have hx : R.ξ ^ r * R.β ^ r = (R.aux_sym_6682 : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  have aux_sym_8738 : (R.nb : 𝓞 F) * (R.c - R.a) = R.aux_decl_531 * R.b₂ := R.aux_sym_8738
  rw [aux_eq_lem_10014, auxDef_12474]
  linear_combination (R.aux_decl_531 * (R.aux_sym_6198 : 𝓞 F) ^ r * R.aux_sym_2268 * R.aux_sym_6833 * R.b₂) * hx -
    ((R.aux_sym_6198 : 𝓞 F) ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.aux_sym_2268 * R.aux_sym_6833) * aux_sym_8738

private theorem aux_eq_lem_4950 : R.prodDef_2 * R.auxDef_8950 = R.auxDef_5125 * R.c := by
  have aux_sym_4538 : (R.aux_sym_6833 : 𝓞 F) * R.c = R.prodDef_2 * R.c₂ := R.aux_sym_4538
  rw [aux_eq_lem_10014, auxDef_8950]
  linear_combination -((R.aux_sym_6198 : 𝓞 F) ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.aux_sym_2268 * R.nb) * aux_sym_4538

end AuxNs5025

def auxDef_2471 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxNs5025 F r) : aux_sym_5167.aux_sym_349.AuxStruct24 r → 𝓞
    F
  | Sum.inl i => ![R.α, R.β, (R.aux_sym_226 : 𝓞 F) * R.aux_decl_734 * R.auxDef_11349,
      (R.aux_sym_226 : 𝓞 F) * R.aux_decl_531 * R.auxDef_12474, (R.aux_sym_226 : 𝓞 F) * R.auxDef_5125 * R.a,
      (R.aux_sym_226 : 𝓞 F) * R.auxDef_5125 * (R.c - R.a), (R.aux_sym_226 : 𝓞 F) * R.auxDef_5125 * R.c,
      (R.aux_sym_226 : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.prodDef_60] i
  | Sum.inr (Sum.inl i) => ![R.auxDef_5789 * R.auxDef_8950, R.auxDef_9746 * R.auxDef_8950,
      R.auxDef_5789 * R.auxDef_11349 - R.auxDef_9746 * R.auxDef_12474] i
  | Sum.inr (Sum.inr vj) => ![R.aux_sym_692, R.ub, R.aux_sym_10152] vj.1 vj.2

theorem mvpoly_aeval_eq_zero_of_number_field_lem {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxNs5025 F r)
    (i : Fin 7) : MvPolynomial.aeval (auxDef_2471 R) (aux_sym_5167.aux_sym_349.rel r i) = 0 := by
  have hμ : (R.aux_sym_226 : 𝓞 F) = R.M₀ * R.auxDef_5125 := by push_cast [AuxNs5025.aux_sym_226]; rfl
  have hA := R.aux_eq_lem_9951
  have hB := R.aux_eq_lem_7728
  have hC := R.aux_eq_lem_4950
  have hM : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.aux_sym_8077
  fin_cases i <;>
    simp [aux_sym_5167.aux_sym_349.rel, aux_sym_5167.aux_sym_349.aux_sym_9569, aux_sym_5167.aux_sym_349.aux_sym_5421, auxDef_2471, AuxNs5025.prodDef_60,
        Fin.prod_univ_three,
      AuxNs5025.auxDef_9746, AuxNs5025.auxDef_5789, ← AuxNs5025.aux_decl_734.eq_1,
      ← AuxNs5025.aux_decl_531.eq_1, ← AuxNs5025.prodDef_2.eq_1]
  · linear_combination (R.aux_decl_734 * R.auxDef_11349) * hμ - (R.aux_decl_734 * R.auxDef_11349 * R.auxDef_5125) * hM -
      (R.aux_decl_734 * ((R.s₀ + R.t₀) * R.auxDef_11349)) * hC +
      (R.aux_decl_734 * ((R.s₀ + R.t₀) * R.auxDef_11349) - R.aux_decl_734 * R.t₀ * R.auxDef_11349) * hB
  · linear_combination (R.aux_decl_531 * R.auxDef_12474) * hμ - (R.aux_decl_531 * R.auxDef_12474 * R.auxDef_5125) * hM -
      (R.aux_decl_531 * R.t₀ * R.auxDef_12474) * hC +
      (R.aux_decl_531 * R.t₀ * R.auxDef_12474 - R.aux_decl_531 * (R.s₀ + R.t₀) * R.auxDef_12474) * hA
  · linear_combination -(R.aux_sym_226 : 𝓞 F) * hA
  · linear_combination -(R.aux_sym_226 : 𝓞 F) * hB
  · ring
  · linear_combination (R.aux_sym_226 : 𝓞 F) * hμ - (R.aux_sym_226 * R.auxDef_5125 : 𝓞 F) * hM

def numberFieldFinrankIdealDef_17 {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ)
    (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
      aux_sym_5167.aux_sym_349.aux_sym_2211 (∏ j, u j ^ k j) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 y + (r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F) ∧
    (1 - 2 / (r : ℝ)) * aux_sym_4393 y - numberFieldIdealLogDef_7 (Ideal.span {y}) ≤
      aux_sym_4393 (∏ j, u j ^ (ex r j - 1))

def numberFieldFinrankLogDef_95 {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) :
    Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 (y * ζ ^ r) ≤ aux_sym_4393 y /
      finrank ℚ F + r * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
    aux_sym_5167.aux_sym_349.aux_sym_2211 α ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 y / r + finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F

structure AuxNs5025.AuxNs377 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxNs5025 F r)
    (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  aux_sym_10091 : aux_sym_5167.aux_sym_349.aux_sym_2211 R.c ≤ aux_sym_4157.ht X + aux_sym_5167.aux_sym_349.aux_sym_7133 F
  aux_sym_10261 : aux_sym_5167.aux_sym_349.aux_sym_2211 R.a ≤ aux_sym_4157.ht X + aux_sym_5167.aux_sym_349.aux_sym_7133 F + (3 * finrank ℚ F + 1)
  aux_sym_1749 : aux_sym_5167.aux_sym_349.aux_sym_2211 (R.c - R.a) ≤ aux_sym_4157.ht X + aux_sym_5167.aux_sym_349.aux_sym_7133 F + (3 * finrank ℚ F + 1) + 1
  aux_sym_6833 : finrank ℚ F * (aux_sym_4157.ht X - (3 * finrank ℚ F + 1)) ≤ aux_sym_4393 R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F
  aux_sym_6549 : numberFieldIdealLogDef_7 (Ideal.span {R.a}) + numberFieldIdealLogDef_7 (Ideal.span {R.c - R.a}) +
          numberFieldIdealLogDef_7 (Ideal.span {R.c}) ≤ finrank ℚ F * aux_sym_4157.finrankIdealLogDef_6 X + 3 * (finrank ℚ F *
              aux_sym_5167.aux_sym_349.aux_sym_7133 F)
  aux_sym_6198 : numberFieldFinrankIdealDef_17 r R.aux_sym_692 R.aux_sym_2268 R.a
  aux_sym_6682 : numberFieldFinrankIdealDef_17 r R.ub R.nb (R.c - R.a)
  sc : numberFieldFinrankIdealDef_17 r R.aux_sym_10152 R.aux_sym_6833 R.c
  aux_sym_5893 : numberFieldFinrankLogDef_95 r R.ζ R.α R.aux_sym_6198 R.a
  aux_sym_6092 : numberFieldFinrankLogDef_95 r R.ξ R.β R.aux_sym_6682 (R.c - R.a)
  aux_sym_9591 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) +
          auxDef_12330 (finrank ℚ F) * aux_sym_5167.aux_sym_349.aux_sym_7133 F
  aux_sym_2143 : aux_sym_5167.aux_sym_349.aux_sym_2211 R.s₀ ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_2211 R.c + auxDef_12330 (finrank ℚ F) * aux_sym_5167.aux_sym_349.aux_sym_7133
          F

end aux_sym_4781.AuxNs3872
