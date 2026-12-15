import Mathlib

namespace CoreArithmeticNs1168.K

open MvPolynomial

def PolynomialRingsNs1530 {A Ω J : Type} [CommRing A] [Field Ω] {ι : J → Type} (e : A →+* Ω)
    (S : Finset (MvPolynomial (Σ j, ι j) A)) (P : ∀ j, ι j → Ω) : Prop :=
  ∀ c : J → Ω, ∀ m ∈ S, eval₂ e (fun x => c x.1 * P x.1 x.2) m = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Cone {ι : Type} [Fintype ι] (U : Set E) (f : E → ι → ℂ) : Prop where
  isOpen : IsOpen U
  conn : IsPreconnected U
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ f U
  ne : ∀ u ∈ U, f u ≠ 0
  matrix_linear_exists_lem_198 : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ u ∈ U, ∃ k ∈ K, ∃ c : ℂ, f u = c • f k
  core_arithmetic_eq_lem_19028 : ∀ u ∈ U, ∀ (t : E) (c : ℂ), fderiv ℂ f u t = c • f u → t = 0

structure ComplexAnalyticNs {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)] (U : Set E)
    (f : ∀ j, E → ι j → ℂ) : Prop where
  isOpen : IsOpen U
  conn : IsPreconnected U
  matrix_linear_eq_lem_6810 : ∀ j, AnalyticOnNhd ℂ (f j) U
  ne : ∀ u ∈ U, ∀ j, f j u ≠ 0
  matrix_linear_exists_lem_198 : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ u ∈ U, ∃ k ∈ K, ∀ j, ∃ c : ℂ, f j u = c • f j k
  core_arithmetic_eq_lem_19028 : ∀ u ∈ U, ∀ t : E, (∀ j, ∃ c : ℂ, fderiv ℂ (f j) u t = c • f j u) → t = 0

end CoreArithmeticNs1168.K
