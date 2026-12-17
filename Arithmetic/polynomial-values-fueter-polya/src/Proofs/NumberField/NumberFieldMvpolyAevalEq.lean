import Proofs.NumberField.NumberFieldPlaceMvpolyDefs2

noncomputable section
namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349 MvPolynomial
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

namespace AuxNs5907
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxNs5907 F r)

theorem aux_eq_lem_12108 : (R.M₁ : 𝓞 F) = (R.aux_sym_6198 : 𝓞 F) ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.aux_sym_2268 * R.nb * R.aux_sym_6833 := by
  simp only [M₁]; push_cast; ring

theorem aux_eq_lem_3804 : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring

theorem aux_sym_5822 : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have aux_sym_10896 : (R.aux_sym_2268 : 𝓞 F) * R.a = R.U * R.a₂ := R.aux_sym_10896
  have hz : R.ζ ^ r * R.α ^ r = (R.aux_sym_6198 : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [aux_eq_lem_12108]; simp only [a₁]
  linear_combination (R.U * (R.aux_sym_6682 : 𝓞 F) ^ r * R.nb * R.aux_sym_6833 * R.a₂) * hz -
    ((R.aux_sym_6198 : 𝓞 F) ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.nb * R.aux_sym_6833) * aux_sym_10896

theorem aux_sym_878 : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have aux_sym_8738 : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.aux_sym_8738
  have hx : R.ξ ^ r * R.β ^ r = (R.aux_sym_6682 : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [aux_eq_lem_12108]; simp only [b₁]
  linear_combination (R.V * (R.aux_sym_6198 : 𝓞 F) ^ r * R.aux_sym_2268 * R.aux_sym_6833 * R.b₂) * hx -
    ((R.aux_sym_6198 : 𝓞 F) ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.aux_sym_2268 * R.aux_sym_6833) * aux_sym_8738

theorem aux_sym_8232 : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have aux_sym_4538 : (R.aux_sym_6833 : 𝓞 F) * R.c = R.W * R.c₂ := R.aux_sym_4538
  rw [aux_eq_lem_12108]; simp only [c₁]
  linear_combination -((R.aux_sym_6198 : 𝓞 F) ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.aux_sym_2268 * R.nb) * aux_sym_4538

end AuxNs5907

section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxNs5907 F r)

theorem aux_eq_lem_7486 : auxDef_2471 R AuxStruct24.aux_decl_274 = R.α := rfl
theorem aux_eq_lem_8019 : auxDef_2471 R AuxStruct24.aux_sym_246 = R.β := rfl
theorem aux_eq_lem_7177 : auxDef_2471 R AuxStruct24.aux_decl_275 = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
theorem aux_eq_lem_1966 : auxDef_2471 R AuxStruct24.aux_sym_3389 = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
theorem aux_eq_lem_7806 : auxDef_2471 R AuxStruct24.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
theorem aux_eq_lem_4593 : auxDef_2471 R AuxStruct24.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
theorem aux_eq_lem_10132 : auxDef_2471 R AuxStruct24.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
theorem aux_eq_lem_16662 : auxDef_2471 R AuxStruct24.m = (R.μ : 𝓞 F) ^ 2 := rfl
theorem aux_eq_lem_13998 : auxDef_2471 R AuxStruct24.s = R.t₀ := rfl
theorem aux_eq_lem_1827 : auxDef_2471 R AuxStruct24.t = R.s₀ + R.t₀ := rfl
theorem aux_eq_lem_10093 : auxDef_2471 R AuxStruct24.aux_sym_18 = R.φ := rfl
theorem aux_eq_lem_14111 : auxDef_2471 R (AuxStruct24.q 0) = R.t' * R.c₁ := rfl
theorem aux_eq_lem_15884 : auxDef_2471 R (AuxStruct24.q 1) = R.s' * R.c₁ := rfl
theorem aux_eq_lem_12319 : auxDef_2471 R (AuxStruct24.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl

theorem aeval_eq_lem_64 : aeval (auxDef_2471 R) (aux_sym_9569 r 0) = R.U := by
  simp only [aux_sym_9569, map_prod, map_pow, aeval_X]; rfl
theorem aeval_eq_lem_93 : aeval (auxDef_2471 R) (aux_sym_9569 r 1) = R.V := by
  simp only [aux_sym_9569, map_prod, map_pow, aeval_X]; rfl
theorem aeval_eq_lem_48 : aeval (auxDef_2471 R) (aux_sym_9569 r 2) = R.W := by
  simp only [aux_sym_9569, map_prod, map_pow, aeval_X]; rfl
theorem aeval_eq_lem_36 : aeval (auxDef_2471 R) (aux_sym_5421 r) = R.φ := by
  simp only [aux_sym_5421, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl

theorem aeval_eq_zero_lem_10 : aeval (auxDef_2471 R) (rel r 0) = 0 := by
  have e : rel r 0 = X AuxStruct24.aux_decl_275 - aux_sym_9569 r 0 * (aux_sym_9569 r 2 * X (AuxStruct24.q 1) + X AuxStruct24.aux_sym_246 ^ r * aux_sym_9569 r 1 * X (AuxStruct24.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_eq_lem_64, aeval_eq_lem_93, aeval_eq_lem_48, aux_eq_lem_7177, aux_eq_lem_15884,
    aux_eq_lem_12319, aux_eq_lem_8019, AuxNs5907.s', AuxNs5907.t']
  linear_combination (R.U * R.a₁) * R.aux_eq_lem_3804 - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.aux_sym_8077 -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.aux_sym_8232 + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.aux_sym_878

theorem aeval_eq_zero_lem_30 : aeval (auxDef_2471 R) (rel r 1) = 0 := by
  have e : rel r 1 = X AuxStruct24.aux_sym_3389 - aux_sym_9569 r 1 * (aux_sym_9569 r 2 * X (AuxStruct24.q 0) - X AuxStruct24.aux_decl_274 ^ r * aux_sym_9569 r 0 * X (AuxStruct24.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_eq_lem_64, aeval_eq_lem_93, aeval_eq_lem_48, aux_eq_lem_1966, aux_eq_lem_14111,
    aux_eq_lem_12319, aux_eq_lem_7486, AuxNs5907.s', AuxNs5907.t']
  linear_combination (R.V * R.b₁) * R.aux_eq_lem_3804 - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.aux_sym_8077 -
    (R.V * R.t₀ * R.b₁) * R.aux_sym_8232 + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.aux_sym_5822

theorem aeval_eq_zero_lem_33 : aeval (auxDef_2471 R) (rel r 2) = 0 := by
  have e : rel r 2 = X AuxStruct24.a - X AuxStruct24.aux_decl_274 ^ r * X AuxStruct24.aux_decl_275 := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, aux_eq_lem_7806, aux_eq_lem_7486, aux_eq_lem_7177]
  linear_combination (-(R.μ : 𝓞 F)) * R.aux_sym_5822

theorem aeval_eq_zero_lem_26 : aeval (auxDef_2471 R) (rel r 3) = 0 := by
  have e : rel r 3 = X AuxStruct24.b - X AuxStruct24.aux_sym_246 ^ r * X AuxStruct24.aux_sym_3389 := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, aux_eq_lem_4593, aux_eq_lem_8019, aux_eq_lem_1966]
  linear_combination (-(R.μ : 𝓞 F)) * R.aux_sym_878

theorem aeval_eq_zero_lem_31 : aeval (auxDef_2471 R) (rel r 4) = 0 := by
  have e : rel r 4 = X AuxStruct24.c - (X AuxStruct24.a + X AuxStruct24.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, aux_eq_lem_7806, aux_eq_lem_4593, aux_eq_lem_10132]
  ring

theorem aeval_eq_zero_lem_15 : aeval (auxDef_2471 R) (rel r 5) = 0 := by
  have e : rel r 5 = X AuxStruct24.m - (X AuxStruct24.s * X AuxStruct24.b + X AuxStruct24.t * X AuxStruct24.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, aux_eq_lem_16662, aux_eq_lem_13998, aux_eq_lem_1827, aux_eq_lem_7806, aux_eq_lem_4593]
  linear_combination (R.μ : 𝓞 F) * R.aux_eq_lem_3804 - ((R.μ : 𝓞 F) * R.M₁) * R.aux_sym_8077

theorem aeval_eq_zero_lem_23 : aeval (auxDef_2471 R) (rel r 6) = 0 := by
  have e : rel r 6 = X AuxStruct24.aux_sym_18 - aux_sym_5421 r := rfl
  rw [e]
  simp only [map_sub, aeval_X, aux_eq_lem_10093, aeval_eq_lem_36, sub_self]

end

theorem aux_lem_6099 : AuxNs5622 := by
  intro F _ _ r R i
  fin_cases i
  exacts [aeval_eq_zero_lem_10 R, aeval_eq_zero_lem_30 R, aeval_eq_zero_lem_33 R, aeval_eq_zero_lem_26 R, aeval_eq_zero_lem_31 R, aeval_eq_zero_lem_15 R, aeval_eq_zero_lem_23 R]

end aux_sym_5167.F
