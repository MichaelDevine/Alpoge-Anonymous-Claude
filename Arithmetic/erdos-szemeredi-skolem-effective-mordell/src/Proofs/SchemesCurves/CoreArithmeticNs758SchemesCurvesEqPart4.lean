module
public import Proofs.SchemesCurves.CoreArithmeticNs758InjSumEq
import Mathlib.Tactic.Module

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private theorem schemes_curves_eq_lem_850 {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [Module B M] [Algebra B A] (D : Derivation B A M) (s u v : A) :
    (s ^ 3 * u) • D v = (s * (s * u)) • D (s * v) - (s * u * (s * v)) • D s := by
  rw [D.leibniz]
  module

private def SchemesCurvesNs152 (y : ι → K) (c : ι) (s : K) : Prop :=
  s ∈ artin_galois_eq_lem_7100 B y c ∧ s ≠ 0 ∧ s⁻¹ ∈ convexMeasureDef_208 B y

private theorem SchemesCurvesNs152.mul {y : ι → K} {c : ι} {s t : K} (hs : SchemesCurvesNs152 (B := B) y c s)
    (ht : SchemesCurvesNs152 (B := B) y c t) : SchemesCurvesNs152 (B := B) y c (s * t) :=
  ⟨mul_mem hs.1 ht.1, mul_ne_zero hs.2.1 ht.2.1, mul_inv s t ▸ mul_mem hs.2.2 ht.2.2⟩

private theorem schemes_curves_exists_lem_174 (y : ι → K) (c : ι) : SchemesCurvesNs152 (B := B) y c 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

private theorem schemes_curves_exists_lem_84 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) {t : K}
    (ht : t ∈ convexMeasureDef_208 B y) : ∃ s, SchemesCurvesNs152 (B := B) y c s ∧ s * t ∈ artin_galois_eq_lem_7100 B y c := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    refine ⟨y b / y c, ⟨submodule_abs_mem_lem_46 y b c, div_ne_zero (hy b) (hy c), ?_⟩, ?_⟩
    · rw [inv_div]
      exact polynomial_rings_le_lem_258 B y c b
    · rw [mul_comm, div_mul_div_cancel₀ (hy b)]
      exact submodule_abs_mem_lem_46 y a c
  | algebraMap r =>
    exact ⟨1, schemes_curves_exists_lem_174 y c, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add t t' _ _ ht ht' =>
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨s', hs', hst'⟩ := ht'
    refine ⟨s * s', hs.mul hs', ?_⟩
    rw [show s * s' * (t + t') = s' * (s * t) + s * (s' * t') by ring]
    exact add_mem (mul_mem hs'.1 hst) (mul_mem hs.1 hst')
  | mul t t' _ _ ht ht' =>
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨s', hs', hst'⟩ := ht'
    refine ⟨s * s', hs.mul hs', ?_⟩
    rw [mul_mul_mul_comm]
    exact mul_mem hst hst'

private theorem schemes_curves_exists_lem_144 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι)
    (F : Finset K) (hF : ∀ t ∈ F, t ∈ convexMeasureDef_208 B y) :
    ∃ s, SchemesCurvesNs152 (B := B) y c s ∧ ∀ t ∈ F, s * t ∈ artin_galois_eq_lem_7100 B y c := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, schemes_curves_exists_lem_174 y c, by simp⟩
  | insert t F _ ih =>
    obtain ⟨s, hs, hst⟩ := schemes_curves_exists_lem_84 hy c (hF t (Finset.mem_insert_self t F))
    obtain ⟨s', hs', h_step_hyp_57536⟩ := ih fun t' ht' => hF t' (Finset.mem_insert_of_mem ht')
    refine ⟨s * s', hs.mul hs', fun t' ht' => ?_⟩
    rcases Finset.mem_insert.1 ht' with rfl | ht'
    · rw [mul_right_comm]
      exact mul_mem hst hs'.1
    · rw [mul_assoc]
      exact mul_mem hs.1 (h_step_hyp_57536 t' ht')

private theorem sum_eq_lem_746 {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [Module B M] [Algebra B A] (D : Derivation B A M) (s : A) {m : ℕ} (u v : Fin m → A) :
    s ^ 3 • ∑ i, u i • D (v i) =
      ∑ i, (s * (s * u i)) • D (s * v i) - (∑ i, s * u i * (s * v i)) • D s := by
  simp_rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, smul_smul,
    schemes_curves_eq_lem_850]

theorem schemes_curves_eq_lem_450 : IsSchemesCurvesNeZeroPred8 := by
  intro B K ι ν _ _ _ g y P c hy hP m u v h
  classical
  obtain ⟨s, ⟨hsC, hs0, h_sum_hyp_338⟩, hsF⟩ := schemes_curves_exists_lem_144 (B := B) hy c
    (Finset.univ.image (fun i => (u i : K)) ∪ Finset.univ.image fun i => (v i : K)) (by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [(u i).2, (v i).2])
  let IsCoreArithmeticEqPred2394 : artin_galois_eq_lem_7100 B y c := ⟨s, hsC⟩
  let r i : artin_galois_eq_lem_7100 B y c := ⟨s * u i, hsF _ (by simp)⟩
  let x i : artin_galois_eq_lem_7100 B y c := ⟨s * v i, hsF _ (by simp)⟩
  have hC := hP (m + 1) (Fin.cons (-∑ i, r i * x i) fun i => IsCoreArithmeticEqPred2394 * r i) (Fin.cons IsCoreArithmeticEqPred2394 x) fun j => by
    have hK := sum_eq_lem_746 (P.deriv j) s (fun i => (u i : K)) fun i => (v i : K)
    simp only [smul_eq_mul] at hK
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, r, x, IsCoreArithmeticEqPred2394, Subalgebra.coe_mul,
      Subalgebra.coe_neg, AddSubmonoidClass.coe_finsetSum]
    linear_combination s ^ 3 * h j - hK
  let _ : Algebra (artin_galois_eq_lem_7100 B y c) (convexMeasureDef_208 B y) := (polynomialRingsDef_1202 B y c).toAlgebra
  have : IsScalarTower B (artin_galois_eq_lem_7100 B y c) (convexMeasureDef_208 B y) := .of_algebraMap_eq fun _ => rfl
  let h_step_hyp_38604 : convexMeasureDef_208 B y := ⟨s, polynomial_rings_ne_zero_lem_258 B y c hsC⟩
  have hunit : IsUnit h_step_hyp_38604 := isUnit_iff_exists_inv.2 ⟨⟨s⁻¹, h_sum_hyp_338⟩, Subtype.ext (mul_inv_cancel₀ hs0)⟩
  have supp_deg_mem_lem (a : artin_galois_eq_lem_7100 B y c) (ω : Ω[convexMeasureDef_208 B y⁄B]) :
      a • ω = algebraMap (artin_galois_eq_lem_7100 B y c) (convexMeasureDef_208 B y) a • ω :=
    (algebraMap_smul _ a ω).symm
  have hs : algebraMap (artin_galois_eq_lem_7100 B y c) (convexMeasureDef_208 B y) IsCoreArithmeticEqPred2394 = h_step_hyp_38604 := rfl
  have hr i : algebraMap (artin_galois_eq_lem_7100 B y c) (convexMeasureDef_208 B y) (r i) = h_step_hyp_38604 * u i := rfl
  have hx i : algebraMap (artin_galois_eq_lem_7100 B y c) (convexMeasureDef_208 B y) (x i) = h_step_hyp_38604 * v i := rfl
  have hT := congrArg (KaehlerDifferential.map B B (artin_galois_eq_lem_7100 B y c) (convexMeasureDef_208 B y)) hC
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add, map_sum, map_zero,
    LinearMap.map_smul, KaehlerDifferential.map_D, supp_deg_mem_lem, map_neg, map_mul, hs, hr, hx] at hT
  rw [← (hunit.pow 3).smul_eq_zero, sum_eq_lem_746, ← hT, neg_smul]
  abel

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
