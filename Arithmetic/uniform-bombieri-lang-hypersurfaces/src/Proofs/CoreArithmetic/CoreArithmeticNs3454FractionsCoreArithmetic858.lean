module
public import Proofs.CoreArithmetic.CoreArithmeticNs3454ArtinGaloisNs2936

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open scoped TensorProduct

namespace CoreArithmeticFractionsNs

section Fractions

variable {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]

def coreArithmeticDef_858 (δ : Derivation k A A) (a s : A) : FractionRing A :=
  (algebraMap A (FractionRing A) (δ a) * algebraMap A (FractionRing A) s -
      algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) (δ s)) /
    algebraMap A (FractionRing A) s ^ 2

omit [IsDomain A] in
theorem combinatorics_graph_ne_zero_of_mvpoly_poly_lem {s : A} (hs : s ≠ 0) : algebraMap A (FractionRing A) s ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hs

theorem core_arithmetic_eq_lem_3638 (δ : Derivation k A A) {a s b t : A} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : a * t = b * s) : coreArithmeticDef_858 δ a s = coreArithmeticDef_858 δ b t := by
  have h2 := congrArg δ h
  simp only [Derivation.leibniz, smul_eq_mul] at h2
  have h1 := congrArg (algebraMap A (FractionRing A)) h
  have h2' := congrArg (algebraMap A (FractionRing A)) h2
  simp only [map_mul, map_add] at h1 h2'
  unfold coreArithmeticDef_858
  rw [div_eq_div_iff (pow_ne_zero 2 (combinatorics_graph_ne_zero_of_mvpoly_poly_lem hs)) (pow_ne_zero 2 (combinatorics_graph_ne_zero_of_mvpoly_poly_lem ht))]
  linear_combination (algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) t) * h2' -
    (algebraMap A (FractionRing A) t * algebraMap A (FractionRing A) (δ s) +
      algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) (δ t)) * h1

def extend_2 (δ : Derivation k A A) (z : FractionRing A) : FractionRing A :=
  coreArithmeticDef_858 δ (IsLocalization.sec (nonZeroDivisors A) z).1 (IsLocalization.sec (nonZeroDivisors A) z).2

theorem schemes_curves_eq_lem_4098 (δ : Derivation k A A) {a s : A} (hs : s ≠ 0) :
    extend_2 δ (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s) = coreArithmeticDef_858 δ a s := by
  unfold extend_2
  set p := IsLocalization.sec (nonZeroDivisors A)
    (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s)
  have hp : algebraMap A (FractionRing A) p.1 / algebraMap A (FractionRing A) p.2 =
      algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s := by
    rw [← IsFractionRing.mk'_eq_div, IsLocalization.mk'_sec]
  have hp2 : (p.2 : A) ≠ 0 := nonZeroDivisors.coe_ne_zero p.2
  rw [div_eq_div_iff (combinatorics_graph_ne_zero_of_mvpoly_poly_lem hp2) (combinatorics_graph_ne_zero_of_mvpoly_poly_lem hs)] at hp
  apply core_arithmetic_eq_lem_3638 δ hp2 hs
  apply IsFractionRing.injective A (FractionRing A)
  simpa only [map_mul] using hp

theorem core_arithmetic_eq_lem_11648 (δ : Derivation k A A) (a : A) :
    extend_2 δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) := by
  have h := schemes_curves_eq_lem_4098 δ (a := a) one_ne_zero
  rw [map_one, div_one] at h
  rw [h]
  simp [coreArithmeticDef_858]

theorem matrix_linear_eq_lem_5194 (δ : Derivation k A A) (x y : FractionRing A) :
    extend_2 δ (x + y) = extend_2 δ x + extend_2 δ y := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := combinatorics_graph_ne_zero_of_mvpoly_poly_lem hs
  have ht' := combinatorics_graph_ne_zero_of_mvpoly_poly_lem ht
  have hsum : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s +
      algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t =
      algebraMap A (FractionRing A) (a * t + b * s) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  rw [hsum, schemes_curves_eq_lem_4098 δ (mul_ne_zero hs ht), schemes_curves_eq_lem_4098 δ hs, schemes_curves_eq_lem_4098 δ ht]
  unfold coreArithmeticDef_858
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem matrix_linear_eq_lem_5802 (δ : Derivation k A A) (x y : FractionRing A) :
    extend_2 δ (x * y) = x * extend_2 δ y + y * extend_2 δ x := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := combinatorics_graph_ne_zero_of_mvpoly_poly_lem hs
  have ht' := combinatorics_graph_ne_zero_of_mvpoly_poly_lem ht
  have mvpoly_poly_tot_deg_le_lem_206 : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s *
      (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t) =
      algebraMap A (FractionRing A) (a * b) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_mul, map_mul]
    field_simp
  rw [mvpoly_poly_tot_deg_le_lem_206, schemes_curves_eq_lem_4098 δ (mul_ne_zero hs ht), schemes_curves_eq_lem_4098 δ hs, schemes_curves_eq_lem_4098 δ ht]
  unfold coreArithmeticDef_858
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem core_arithmetic_eq_lem_22100 (δ : Derivation k A A) (c : k) (x : FractionRing A) :
    extend_2 δ (c • x) = c • extend_2 δ x := by
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k A (FractionRing A), matrix_linear_eq_lem_5802,
    core_arithmetic_eq_lem_11648, Derivation.map_algebraMap, map_zero, mul_zero, add_zero]

def coreArithmeticDef_1052 (δ : Derivation k A A) : Derivation k (FractionRing A) (FractionRing A) :=
  Derivation.mk' { toFun := extend_2 δ, map_add' := matrix_linear_eq_lem_5194 δ, map_smul' := core_arithmetic_eq_lem_22100 δ }
    fun x y => by simpa only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using matrix_linear_eq_lem_5802 δ x y

theorem core_arithmetic_eq_lem_16170 (δ : Derivation k A A) (a : A) :
    coreArithmeticDef_1052 δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) :=
  core_arithmetic_eq_lem_11648 δ a

end Fractions

section Tensor

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def polynomialRingsDef_446 (D₁ : Derivation k L L) (D₂ : Derivation k K K) : L ⊗[k] K →ₗ[k] L ⊗[k] K :=
  TensorProduct.map (D₁ : L →ₗ[k] L) LinearMap.id + TensorProduct.map LinearMap.id (D₂ : K →ₗ[k] K)

theorem polynomial_rings_eq_lem_5696 (D₁ : Derivation k L L) (D₂ : Derivation k K K) (x : L) (y : K) :
    polynomialRingsDef_446 D₁ D₂ (x ⊗ₜ y) = D₁ x ⊗ₜ y + x ⊗ₜ D₂ y := by
  simp [polynomialRingsDef_446]

theorem core_arithmetic_eq_lem_7044 (D₁ : Derivation k L L) (D₂ : Derivation k K K) (u v : L ⊗[k] K) :
    polynomialRingsDef_446 D₁ D₂ (u * v) = u * polynomialRingsDef_446 D₁ D₂ v + v * polynomialRingsDef_446 D₁ D₂ u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ tensorLiouvilleDef_56 h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
    | tmul x' y' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, polynomial_rings_eq_lem_5696, Derivation.leibniz, smul_eq_mul,
        mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      rw [mul_comm y' y, mul_comm x' x]
      abel

def coreArithmeticDef_1308 (D₁ : Derivation k L L) (D₂ : Derivation k K K) : Derivation k (L ⊗[k] K) (L ⊗[k] K) :=
  Derivation.mk' (polynomialRingsDef_446 D₁ D₂) fun u v => by
    simpa only [smul_eq_mul] using core_arithmetic_eq_lem_7044 D₁ D₂ u v

end Tensor

end CoreArithmeticFractionsNs

open CoreArithmeticFractionsNs in
theorem core_arithmetic_eq_lem_1462 : CoreArithmeticFractionsNs := by
  intro k K L _ _ _ _ _ _ D₁ D₂
  refine ⟨coreArithmeticDef_1052 (coreArithmeticDef_1308 D₁ D₂), fun c => ?_, fun f => ?_⟩
  · rw [core_arithmetic_eq_lem_16170]
    simp [coreArithmeticDef_1308, polynomial_rings_eq_lem_5696]
  · rw [core_arithmetic_eq_lem_16170]
    simp [coreArithmeticDef_1308, polynomial_rings_eq_lem_5696]

end Arithmetic2.CoreArithmeticNs3454
