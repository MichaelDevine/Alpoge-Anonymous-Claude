import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920
import Proofs.MatrixLinear.MatrixLinearNs68DetSumEq

set_option autoImplicit false

noncomputable section

open Complex
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs68
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V)

theorem propIndicator {P : V → Prop} (h0 : P G.deg_prod_eq_lem) (z : P 0) (ad : ∀ u v, P u → P v → P (u + v)) (matrix_linear_le_lem_2338 : ∀ (c : ℂ) u, P u → P (c • u))
    (he : ∀ ξ u, P u → P (G.e ξ u)) (u : V) : P u :=
  (G.cyc ⟨⟨⟨{u | P u}, fun {a b} => ad a b⟩, z⟩, fun c {a} => matrix_linear_le_lem_2338 c a⟩ h0 he).ge Submodule.mem_top

theorem suppSumProdDef (A : E n →L[ℝ] E n) (ξ : E n →L[ℝ] ℂ) (u : V) : G.Γ A (G.e ξ u) = G.e (ξ ∘L A) (G.Γ A u) :=
  DFunLike.congr_fun (G.prop_fld_206 A ξ) u

theorem matrix_linear_eq_lem_2184 (ξ : E n →L[ℝ] ℂ) (X : E n) (u : V) : G.i X (G.e ξ u) = ξ X • u - G.e ξ (G.i X u) :=
  eq_sub_of_add_eq' (DFunLike.congr_fun (G.matrixLinearDef_166 ξ X) u)

theorem complexAnalyticDef_42 (ξ ζ : E n →L[ℝ] ℂ) (u : V) : G.e ξ (G.e ζ u) = -G.e ζ (G.e ξ u) :=
  eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (G.complexAnalyticDef_42 ξ ζ) u)

theorem ext {S T : V →L[ℂ] V} (h0 : S G.deg_prod_eq_lem = T G.deg_prod_eq_lem) (he : ∀ ξ u, S u = T u → S (G.e ξ u) = T (G.e ξ u)) : S = T :=
  ContinuousLinearMap.ext (propIndicator G (P := fun u => S u = T u) h0 ((map_zero S).trans (map_zero T).symm)
    (fun u v (a : S u = T u) (b : S v = T v) => show S (u + v) = T (u + v) by rw [map_add, map_add, a, b])
    (fun c u (a : S u = T u) => show S (c • u) = T (c • u) by rw [map_smul, map_smul, a]) he)

theorem cont_eq_lem_10 (A : E n →L[ℝ] E n) (X : E n) : G.Γ A * G.i (A X) = G.i X * G.Γ A := by
  refine ext G ?_ fun ξ u h => ?_
  · rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, G.prop_fld_1386, G.prop_fld_1552, G.prop_fld_1552, map_zero]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [matrix_linear_eq_lem_2184, map_sub, map_smul, suppSumProdDef, suppSumProdDef, matrix_linear_eq_lem_2184, h]
    rfl

def absDef_16 {m : ℕ} (ξ : Fin m → E n →L[ℝ] ℂ) : V := (List.ofFn fun j => G.e (ξ j)).prod G.deg_prod_eq_lem

theorem matrix_linear_eq_lem_7710 (ξ : Fin 0 → E n →L[ℝ] ℂ) : absDef_16 G ξ = G.deg_prod_eq_lem := by
  rw [absDef_16, List.ofFn_zero]
  rfl

theorem matrix_linear_eq_lem_12694 {m : ℕ} (ξ : Fin (m + 1) → E n →L[ℝ] ℂ) : absDef_16 G ξ = G.e (ξ 0) (absDef_16 G fun j => ξ j.succ) := by
  rw [absDef_16, List.ofFn_succ]
  rfl

theorem matrix_linear_eq_lem_10494 (A : E n →L[ℝ] E n) (m : ℕ) : ∀ ξ : Fin m → E n →L[ℝ] ℂ, G.Γ A (absDef_16 G ξ) = absDef_16 G fun j => ξ j ∘L A := by
  induction m with
  | zero => exact fun ξ => by rw [matrix_linear_eq_lem_7710, matrix_linear_eq_lem_7710, G.prop_fld_1386]
  | succ m ih => exact fun ξ => by rw [matrix_linear_eq_lem_12694, matrix_linear_eq_lem_12694, suppSumProdDef, ih]

theorem det_eq_of_matrix_sum_lem_4 {m : ℕ} (ξ ζ : Fin m → E n →L[ℝ] ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (h : ∀ j, ζ j = ∑ k, C j k • ξ k) :
    absDef_16 G ζ = C.det • absDef_16 G ξ := by
  rw [show ζ = _ from funext h]
  exact DFunLike.congr_fun (det_sum_eq_of_matrix_lem G.e.toLinearMap (fun x => (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1
    ((two_smul ℂ _).trans (G.complexAnalyticDef_42 x x))) ξ C) G.deg_prod_eq_lem

theorem submodule_abs_exists_lem_26 (u : V) : u ∈ Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = absDef_16 G ξ} := by
  refine (G.cyc (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = absDef_16 G ξ})
    (Submodule.subset_span ⟨0, 0, (matrix_linear_eq_lem_7710 G _).symm⟩) fun ζ v core_arithmetic_eq_lem_15176 => ?_).ge Submodule.mem_top
  have le : Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = absDef_16 G ξ} ≤
      (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = absDef_16 G ξ}).comap (G.e ζ).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨m, ξ, rfl⟩
      exact Submodule.subset_span ⟨m + 1, Fin.cons ζ ξ, (matrix_linear_eq_lem_12694 G (Fin.cons ζ ξ)).symm⟩)
  exact le core_arithmetic_eq_lem_15176

theorem deg_prod_eq_lem (A : E n →L[ℝ] E n) (v : V) : G.q G.deg_prod_eq_lem (G.Γ A v) = (A.det : ℝ) * G.q G.deg_prod_eq_lem v := by
  obtain ⟨m, X, η, h1, h2, h3⟩ := det_sum_exists_lem (E n)
  have num : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), ∑ k, G.e (η k) (G.i (X k) (absDef_16 G ξ)) = (r : ℂ) • absDef_16 G ξ := fun r => by
    induction r with
    | zero => exact fun ξ => by simp [matrix_linear_eq_lem_7710, G.prop_fld_1552]
    | succ r ih =>
      intro ξ
      have a : ∀ u, ∑ k, ξ 0 (X k) • G.e (η k) u = G.e (ξ 0) u := fun u => by
        conv_rhs => rw [h2 (ξ 0)]
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      rw [matrix_linear_eq_lem_12694]
      simp only [matrix_linear_eq_lem_2184, map_sub, map_smul, fun k => complexAnalyticDef_42 G (η k) (ξ 0), sub_neg_eq_add, Finset.sum_add_distrib]
      rw [a, ← map_sum, ih, map_smul, Nat.cast_succ, add_smul, one_smul, add_comm]
  have low : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), r ≠ m → G.q G.deg_prod_eq_lem (absDef_16 G ξ) = 0 := fun r ξ ne => by
    have a := congrArg (G.q G.deg_prod_eq_lem) (num r ξ)
    have b : ∀ k u, G.q G.deg_prod_eq_lem (G.e (η k) (G.i (X k) u)) = G.q G.deg_prod_eq_lem u := fun k u => by
      have c := G.sumDef_142 (X k) G.deg_prod_eq_lem (G.e (η k) u)
      rw [G.prop_fld_1552, map_zero, ContinuousLinearMap.zero_apply, matrix_linear_eq_lem_2184, h1, one_smul, map_sub] at c
      exact (sub_eq_zero.1 c.symm).symm
    simp only [map_sum, b, map_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at a
    exact (mul_eq_mul_right_iff.1 a).resolve_left fun e => ne (Nat.cast_injective e).symm
  refine LinearMap.eqOn_span (f := (G.q G.deg_prod_eq_lem).toLinearMap ∘ₗ (G.Γ A).toLinearMap)
    (g := ((A.det : ℝ) : ℂ) • (G.q G.deg_prod_eq_lem).toLinearMap) ?_ (submodule_abs_exists_lem_26 G v)
  rintro _ ⟨r, ξ, rfl⟩
  change G.q G.deg_prod_eq_lem (G.Γ A (absDef_16 G ξ)) = (A.det : ℝ) * G.q G.deg_prod_eq_lem (absDef_16 G ξ)
  rw [matrix_linear_eq_lem_10494]
  by_cases e : r = m
  · subst e
    rw [det_eq_of_matrix_sum_lem_4 G η _ (Matrix.of fun j k => ξ j (A (X k))) fun j => h2 _, det_eq_of_matrix_sum_lem_4 G η ξ (Matrix.of fun j k => ξ j (X k)) fun j => h2 _,
      h3, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  · rw [low r _ e, low r _ e, mul_zero]

theorem mvpoly_poly_eq_lem_28 (A : E n →L[ℝ] E n) (u : V) : ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v := by
  refine propIndicator G (P := fun u => ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) (fun v => ?_) (fun v => ?_)
    (fun u u' a b v => ?_) (fun c u a v => ?_) (fun ξ u a v => ?_) u
  · rw [G.prop_fld_1386, deg_prod_eq_lem]
  · simp
  · simp only [map_add, ContinuousLinearMap.add_apply, a v, b v, mul_add]
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, a, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  · rw [suppSumProdDef, G.polynomial_rings_eq_lem_5644, G.polynomial_rings_eq_lem_5644, ← a, suppSumProdDef]
    rfl

end MatrixLinearNs68

open MatrixLinearNs68 in
theorem cont_eq_lem_94 : IsDetNormNeZeroPred → IsContDetNormEqPred := by
  intro matrix_linear_eq_lem_6526 n V _ _ _ G
  refine ⟨ext G (G.prop_fld_1386 _) fun ξ u h => ?_, fun A B => ext G ?_ fun ξ u h => ?_, matrix_linear_prop_lem_10 _ fun u => ?_, cont_eq_lem_10 G, mvpoly_poly_eq_lem_28 G,
    fun A hA => ⟨(matrix_linear_eq_lem_10494 G A n mvpoly_poly_tot_deg_le_lem_236).trans (det_eq_of_matrix_sum_lem_4 G mvpoly_poly_tot_deg_le_lem_236 _ _ fun j => ContinuousLinearMap.ext fun w => ?_), ((matrix_linear_eq_lem_6526 n).1 A hA).1,
      fun w => ?_, fun B g _ => (((matrix_linear_eq_lem_6526 n).1 A hA).2.2.2.2.2 g).1 B⟩⟩
  · rw [suppSumProdDef, h]
    rfl
  · rw [ContinuousLinearMap.mul_apply, G.prop_fld_1386, G.prop_fld_1386, G.prop_fld_1386]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [suppSumProdDef, suppSumProdDef, suppSumProdDef, h]
    rfl
  · refine propIndicator G (P := fun u => ContDiff ℝ ∞ fun A => G.Γ A u) ?_ ?_ (fun u v a b => ?_) (fun c u a => ?_) (fun ξ u a => ?_) u
    · simp only [G.prop_fld_1386]
      exact contDiff_const
    · simp only [map_zero]
      exact contDiff_const
    · simp only [map_add]
      exact a.add b
    · simp only [map_smul]
      exact a.const_smul c
    · simp only [suppSumProdDef]
      exact matrix_linear_eq_lem_192 G.e ξ _ a
  · rw [ContinuousLinearMap.comp_apply, ((matrix_linear_eq_lem_6526 n).1 A hA).2.1, ContinuousLinearMap.sum_apply]
    rfl
  · rw [ConvexMeasureNs1070.core_arithmetic_iff_lem_206, ConvexMeasureNs1070.core_arithmetic_iff_lem_206, ← hA, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, cont_eq_lem_10, cont_eq_lem_10]

end ProjectiveVarieties.CoreArithmeticNs3214
