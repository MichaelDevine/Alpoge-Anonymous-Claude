module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.AuxNs6103.AuxNs155
open Polynomial

theorem poly_alg_hom_eq_lem_10 (a : ℚ) :
    algebraMap ℚ[X] (RatFunc ℚ) (C a) = algebraMap ℚ (RatFunc ℚ) a := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ), Polynomial.algebraMap_eq]

theorem alg_hom_ne_zero_lem {p : ℚ[X]} (hp : p ≠ 0) : algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hp

theorem aux_ne_zero_lem_558 : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
  exact alg_hom_ne_zero_lem (by simpa using X_sub_C_ne_zero (1 : ℚ))

def polyAlgHomDef_8 (p q : ℚ[X]) : RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ) (derivative p) * algebraMap ℚ[X] (RatFunc ℚ) q -
    algebraMap ℚ[X] (RatFunc ℚ) p * algebraMap ℚ[X] (RatFunc ℚ) (derivative q)) /
    algebraMap ℚ[X] (RatFunc ℚ) q ^ 2

def auxDef_2548 (f : RatFunc ℚ) : RatFunc ℚ := polyAlgHomDef_8 f.num f.denom

theorem eq_of_poly_lem_200 {p q p₁ q₁ : ℚ[X]} (hq : q ≠ 0) (hq₁ : q₁ ≠ 0) (h : p * q₁ = p₁ * q) :
    polyAlgHomDef_8 p q = polyAlgHomDef_8 p₁ q₁ := by
  have e2 : derivative p * q₁ + p * derivative q₁ = derivative p₁ * q + p₁ * derivative q := by
    have := congrArg derivative h
    rwa [derivative_mul, derivative_mul] at this
  have aux_sym_10280 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) h
  have E2 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) e2
  simp only [map_mul, map_add] at aux_sym_10280 E2
  unfold polyAlgHomDef_8
  rw [div_eq_div_iff (pow_ne_zero _ (alg_hom_ne_zero_lem hq)) (pow_ne_zero _ (alg_hom_ne_zero_lem hq₁))]
  linear_combination (algebraMap ℚ[X] (RatFunc ℚ) q * algebraMap ℚ[X] (RatFunc ℚ) q₁) * E2 -
    (algebraMap ℚ[X] (RatFunc ℚ) (derivative q₁) * algebraMap ℚ[X] (RatFunc ℚ) q +
      algebraMap ℚ[X] (RatFunc ℚ) (derivative q) * algebraMap ℚ[X] (RatFunc ℚ) q₁) * aux_sym_10280

theorem poly_alg_hom_eq_lem_32 (p : ℚ[X]) {q : ℚ[X]} (hq : q ≠ 0) :
    auxDef_2548 (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) = polyAlgHomDef_8 p q := by
  apply eq_of_poly_lem_200 (RatFunc.denom_ne_zero _) hq
  apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have h1 := RatFunc.num_div_denom (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q)
  rw [div_eq_div_iff (alg_hom_ne_zero_lem (RatFunc.denom_ne_zero _)) (alg_hom_ne_zero_lem hq)] at h1
  rw [map_mul, map_mul]
  exact h1

theorem aux_eq_lem_2583 (f : RatFunc ℚ) :
    auxDef_2548 f = polyAlgHomDef_8 f.num f.denom := rfl

theorem eq_of_poly_lem_64 (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    polyAlgHomDef_8 (a * e + b * c) (b * e) = polyAlgHomDef_8 a b + polyAlgHomDef_8 c e := by
  have hb' := alg_hom_ne_zero_lem hb
  have aux_sym_7719 := alg_hom_ne_zero_lem he
  unfold polyAlgHomDef_8
  simp only [map_mul, map_add, derivative_mul, derivative_add]
  field_simp
  ring

theorem poly_alg_hom_lem_23 (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    polyAlgHomDef_8 (a * c) (b * e) =
      algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b * polyAlgHomDef_8 c e +
        algebraMap ℚ[X] (RatFunc ℚ) c / algebraMap ℚ[X] (RatFunc ℚ) e * polyAlgHomDef_8 a b := by
  have hb' := alg_hom_ne_zero_lem hb
  have aux_sym_7719 := alg_hom_ne_zero_lem he
  unfold polyAlgHomDef_8
  simp only [map_mul, map_add, derivative_mul]
  field_simp
  ring

theorem aux_eq_lem_15980 (f g : RatFunc ℚ) : auxDef_2548 (f + g) = auxDef_2548 f + auxDef_2548 g := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have hb := alg_hom_ne_zero_lem (RatFunc.denom_ne_zero f)
  have he := alg_hom_ne_zero_lem (RatFunc.denom_ne_zero g)
  have hsum : f + g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.denom + f.denom * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_add_div _ _ hb he, map_add, map_mul, map_mul, map_mul]
  rw [hsum, poly_alg_hom_eq_lem_32 _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    eq_of_poly_lem_64 _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)]
  rfl

theorem aux_eq_lem_7083 (f g : RatFunc ℚ) :
    auxDef_2548 (f * g) = f * auxDef_2548 g + g * auxDef_2548 f := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have aux_sym_8200 : f * g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [aux_sym_8200, poly_alg_hom_eq_lem_32 _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    poly_alg_hom_lem_23 _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g), hf, hg]
  rfl

theorem alg_hom_eq_zero_lem_6 (r : ℚ) : auxDef_2548 (algebraMap ℚ (RatFunc ℚ) r) = 0 := by
  have h : algebraMap ℚ (RatFunc ℚ) r = algebraMap ℚ[X] (RatFunc ℚ) (C r) / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, poly_alg_hom_eq_lem_10]
  rw [h, poly_alg_hom_eq_lem_32 _ one_ne_zero]
  simp [polyAlgHomDef_8]

def aux_sym_1376 : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
  Derivation.mk'
    { toFun := auxDef_2548
      map_add' := aux_eq_lem_15980
      map_smul' := fun r f => by
        rw [Algebra.smul_def, aux_eq_lem_7083, alg_hom_eq_zero_lem_6, mul_zero, add_zero,
          RingHom.id_apply, Algebra.smul_def] }
    (fun f g => by
      show auxDef_2548 (f * g) = f • auxDef_2548 g + g • auxDef_2548 f
      rw [aux_eq_lem_7083, smul_eq_mul, smul_eq_mul])

theorem aux_eq_lem_5177 (f : RatFunc ℚ) : aux_sym_1376 f = auxDef_2548 f := rfl

theorem aux_eq_lem_13118 : aux_sym_1376 RatFunc.X = 1 := by
  have h : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  rw [aux_eq_lem_5177, h, poly_alg_hom_eq_lem_32 _ one_ne_zero]
  simp [polyAlgHomDef_8]

theorem alg_hom_eq_zero_of_derivation_lem_3 (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (p : ℚ[X]) : D (algebraMap ℚ[X] (RatFunc ℚ) p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, poly_alg_hom_eq_lem_10,
      Derivation.leibniz, Derivation.leibniz_pow, hD, Derivation.map_algebraMap]
    simp

theorem aux_eq_zero_lem_433 (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (f : RatFunc ℚ) : D f = 0 := by
  have hb := alg_hom_ne_zero_lem (RatFunc.denom_ne_zero f)
  have h1 := (div_eq_iff hb).mp (RatFunc.num_div_denom f)
  have h2 := congrArg D h1
  rw [Derivation.leibniz, alg_hom_eq_zero_of_derivation_lem_3 D hD, alg_hom_eq_zero_of_derivation_lem_3 D hD,
    smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left hb

theorem aux_ne_zero_lem_641 : aux_sym_1376 ≠ 0 := by
  intro h
  have := aux_eq_lem_13118
  rw [h, Derivation.zero_apply] at this
  exact zero_ne_one this

def derivationSubmoduleDef_3 : Module.Basis (Fin 1) (RatFunc ℚ) (Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) :=
  Module.Basis.mk (v := fun _ => aux_sym_1376) (linearIndependent_unique_iff.mpr aux_ne_zero_lem_641) (by
    intro D _
    have hD : D = D RatFunc.X • aux_sym_1376 := by
      have h := aux_eq_zero_lem_433 (D - D RatFunc.X • aux_sym_1376) (by
        rw [Derivation.sub_apply, Derivation.smul_apply, aux_eq_lem_13118, smul_eq_mul, mul_one, sub_self])
      ext f
      have hf := h f
      rw [Derivation.sub_apply, sub_eq_zero] at hf
      exact hf
    rw [hD]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

theorem aux_eq_lem_2586 (i : Fin 1) : derivationSubmoduleDef_3 i = aux_sym_1376 := by
  simp [derivationSubmoduleDef_3]

end aux_sym_5167.V.AuxNs6103.AuxNs155
