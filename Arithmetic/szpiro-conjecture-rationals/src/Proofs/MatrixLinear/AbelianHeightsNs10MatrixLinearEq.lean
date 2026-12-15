module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.V.WittSubspaceNs1084.AbelianHeightsNs10
open Polynomial

theorem matrix_linear_eq_lem_1494 (a : ℚ) :
    algebraMap ℚ[X] (RatFunc ℚ) (C a) = algebraMap ℚ (RatFunc ℚ) a := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ), Polynomial.algebraMap_eq]

theorem combinatorics_graph_ne_zero_of_mvpoly_poly_lem {p : ℚ[X]} (hp : p ≠ 0) : algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hp

theorem matrix_linear_ne_zero_lem_420 : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
  exact combinatorics_graph_ne_zero_of_mvpoly_poly_lem (by simpa using X_sub_C_ne_zero (1 : ℚ))

def derivDef_66 (p q : ℚ[X]) : RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ) (derivative p) * algebraMap ℚ[X] (RatFunc ℚ) q -
    algebraMap ℚ[X] (RatFunc ℚ) p * algebraMap ℚ[X] (RatFunc ℚ) (derivative q)) /
    algebraMap ℚ[X] (RatFunc ℚ) q ^ 2

def matrixLinearDef_286 (f : RatFunc ℚ) : RatFunc ℚ := derivDef_66 f.num f.denom

theorem matrix_linear_eq_lem_9538 {p q p₁ q₁ : ℚ[X]} (hq : q ≠ 0) (hq₁ : q₁ ≠ 0) (h : p * q₁ = p₁ * q) :
    derivDef_66 p q = derivDef_66 p₁ q₁ := by
  have e2 : derivative p * q₁ + p * derivative q₁ = derivative p₁ * q + p₁ * derivative q := by
    have := congrArg derivative h
    rwa [derivative_mul, derivative_mul] at this
  have CoreArithmeticNs3744 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) h
  have E2 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) e2
  simp only [map_mul, map_add] at CoreArithmeticNs3744 E2
  unfold derivDef_66
  rw [div_eq_div_iff (pow_ne_zero _ (combinatorics_graph_ne_zero_of_mvpoly_poly_lem hq)) (pow_ne_zero _ (combinatorics_graph_ne_zero_of_mvpoly_poly_lem hq₁))]
  linear_combination (algebraMap ℚ[X] (RatFunc ℚ) q * algebraMap ℚ[X] (RatFunc ℚ) q₁) * E2 -
    (algebraMap ℚ[X] (RatFunc ℚ) (derivative q₁) * algebraMap ℚ[X] (RatFunc ℚ) q +
      algebraMap ℚ[X] (RatFunc ℚ) (derivative q) * algebraMap ℚ[X] (RatFunc ℚ) q₁) * CoreArithmeticNs3744

theorem matrix_linear_eq_lem_5738 (p : ℚ[X]) {q : ℚ[X]} (hq : q ≠ 0) :
    matrixLinearDef_286 (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) = derivDef_66 p q := by
  apply matrix_linear_eq_lem_9538 (RatFunc.denom_ne_zero _) hq
  apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have h1 := RatFunc.num_div_denom (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q)
  rw [div_eq_div_iff (combinatorics_graph_ne_zero_of_mvpoly_poly_lem (RatFunc.denom_ne_zero _)) (combinatorics_graph_ne_zero_of_mvpoly_poly_lem hq)] at h1
  rw [map_mul, map_mul]
  exact h1

theorem matrix_linear_eq_lem_2080 (f : RatFunc ℚ) :
    matrixLinearDef_286 f = derivDef_66 f.num f.denom := rfl

theorem matrix_linear_eq_lem_3466 (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    derivDef_66 (a * e + b * c) (b * e) = derivDef_66 a b + derivDef_66 c e := by
  have hb' := combinatorics_graph_ne_zero_of_mvpoly_poly_lem hb
  have matrix_linear_eq_zero_lem_1192 := combinatorics_graph_ne_zero_of_mvpoly_poly_lem he
  unfold derivDef_66
  simp only [map_mul, map_add, derivative_mul, derivative_add]
  field_simp
  ring

theorem matrix_linear_eq_lem_8802 (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    derivDef_66 (a * c) (b * e) =
      algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b * derivDef_66 c e +
        algebraMap ℚ[X] (RatFunc ℚ) c / algebraMap ℚ[X] (RatFunc ℚ) e * derivDef_66 a b := by
  have hb' := combinatorics_graph_ne_zero_of_mvpoly_poly_lem hb
  have matrix_linear_eq_zero_lem_1192 := combinatorics_graph_ne_zero_of_mvpoly_poly_lem he
  unfold derivDef_66
  simp only [map_mul, map_add, derivative_mul]
  field_simp
  ring

theorem matrix_linear_eq_lem_13494 (f g : RatFunc ℚ) : matrixLinearDef_286 (f + g) = matrixLinearDef_286 f + matrixLinearDef_286 g := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have hb := combinatorics_graph_ne_zero_of_mvpoly_poly_lem (RatFunc.denom_ne_zero f)
  have he := combinatorics_graph_ne_zero_of_mvpoly_poly_lem (RatFunc.denom_ne_zero g)
  have hsum : f + g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.denom + f.denom * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_add_div _ _ hb he, map_add, map_mul, map_mul, map_mul]
  rw [hsum, matrix_linear_eq_lem_5738 _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    matrix_linear_eq_lem_3466 _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)]
  rfl

theorem matrix_linear_eq_lem_6042 (f g : RatFunc ℚ) :
    matrixLinearDef_286 (f * g) = f * matrixLinearDef_286 g + g * matrixLinearDef_286 f := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have mvpoly_poly_tot_deg_le_lem_206 : f * g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [mvpoly_poly_tot_deg_le_lem_206, matrix_linear_eq_lem_5738 _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    matrix_linear_eq_lem_8802 _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g), hf, hg]
  rfl

theorem matrix_linear_eq_zero_lem_408 (r : ℚ) : matrixLinearDef_286 (algebraMap ℚ (RatFunc ℚ) r) = 0 := by
  have h : algebraMap ℚ (RatFunc ℚ) r = algebraMap ℚ[X] (RatFunc ℚ) (C r) / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, matrix_linear_eq_lem_1494]
  rw [h, matrix_linear_eq_lem_5738 _ one_ne_zero]
  simp [derivDef_66]

def matrixLinearDef_196 : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
  Derivation.mk'
    { toFun := matrixLinearDef_286
      map_add' := matrix_linear_eq_lem_13494
      map_smul' := fun r f => by
        rw [Algebra.smul_def, matrix_linear_eq_lem_6042, matrix_linear_eq_zero_lem_408, mul_zero, add_zero,
          RingHom.id_apply, Algebra.smul_def] }
    (fun f g => by
      show matrixLinearDef_286 (f * g) = f • matrixLinearDef_286 g + g • matrixLinearDef_286 f
      rw [matrix_linear_eq_lem_6042, smul_eq_mul, smul_eq_mul])

theorem matrix_linear_eq_lem_4318 (f : RatFunc ℚ) : matrixLinearDef_196 f = matrixLinearDef_286 f := rfl

theorem matrix_linear_eq_lem_11164 : matrixLinearDef_196 RatFunc.X = 1 := by
  have h : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  rw [matrix_linear_eq_lem_4318, h, matrix_linear_eq_lem_5738 _ one_ne_zero]
  simp [derivDef_66]

theorem schemes_curves_eq_zero_lem_48 (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (p : ℚ[X]) : D (algebraMap ℚ[X] (RatFunc ℚ) p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, matrix_linear_eq_lem_1494,
      Derivation.leibniz, Derivation.leibniz_pow, hD, Derivation.map_algebraMap]
    simp

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (f : RatFunc ℚ) : D f = 0 := by
  have hb := combinatorics_graph_ne_zero_of_mvpoly_poly_lem (RatFunc.denom_ne_zero f)
  have h1 := (div_eq_iff hb).mp (RatFunc.num_div_denom f)
  have h2 := congrArg D h1
  rw [Derivation.leibniz, schemes_curves_eq_zero_lem_48 D hD, schemes_curves_eq_zero_lem_48 D hD,
    smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left hb

theorem matrix_linear_ne_zero_lem_466 : matrixLinearDef_196 ≠ 0 := by
  intro h
  have := matrix_linear_eq_lem_11164
  rw [h, Derivation.zero_apply] at this
  exact zero_ne_one this

def matrixLinearDef_142 : Module.Basis (Fin 1) (RatFunc ℚ) (Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) :=
  Module.Basis.mk (v := fun _ => matrixLinearDef_196) (linearIndependent_unique_iff.mpr matrix_linear_ne_zero_lem_466) (by
    intro D _
    have hD : D = D RatFunc.X • matrixLinearDef_196 := by
      have h := polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 (D - D RatFunc.X • matrixLinearDef_196) (by
        rw [Derivation.sub_apply, Derivation.smul_apply, matrix_linear_eq_lem_11164, smul_eq_mul, mul_one, sub_self])
      ext f
      have hf := h f
      rw [Derivation.sub_apply, sub_eq_zero] at hf
      exact hf
    rw [hD]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

theorem matrix_linear_eq_lem_2090 (i : Fin 1) : matrixLinearDef_142 i = matrixLinearDef_196 := by
  simp [matrixLinearDef_142]

end Arithmetic2.V.WittSubspaceNs1084.AbelianHeightsNs10
