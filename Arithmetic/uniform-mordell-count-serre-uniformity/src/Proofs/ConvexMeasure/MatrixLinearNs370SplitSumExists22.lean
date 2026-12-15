module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16
import Proofs.CoreArithmetic.CoreArithmeticNs3556CoreArithmetic282

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370

section Split
variable {k : Type} [Field k] {ι : Type}
theorem sum_exists_lem_22 (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ IsNatDegEqZeroPred n N b l (∑ v ∈ N, n v - G) x y ∧
      IsNatDegEqZeroPred n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = prodZmodDef_2 n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := CoreArithmeticNs3556.sum_exists_lem (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hsum
  refine ⟨∑ v ∈ N, n v - D, x, y, x', y', Nat.sub_le _ _, CoreArithmeticNs3556.nat_deg_iff_lem_14.2 ?_, CoreArithmeticNs3556.nat_deg_iff_lem_14.2 ?_,
    hd.trans (CoreArithmeticNs3556.core_arithmetic_eq_lem_24302 n N b)⟩
  · rwa [show ∑ v ∈ N, n v - (∑ v ∈ N, n v - D) = D by omega]
  · rwa [show ∑ v ∈ N, n v + (∑ v ∈ N, n v - D) = D' by omega]
theorem convex_measure_ne_of_coprime_sum_lem {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N) {G : ℕ}
    {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : IsNatDegEqZeroPred n N b l (∑ v ∈ N, n v - G) x y)
    (h' : IsNatDegEqZeroPred n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = prodZmodDef_2 n N b) {f g : k[X]}
    (hfg : IsCoprime f g) : (f * y = g * x → sumDef_72 (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → sumDef_72 (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  rw [CoreArithmeticNs3556.nat_deg_iff_lem_14] at h h'
  have hsum : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum _ _ _).symm
  have core_arithmetic_exists_lem_828 : x * y' - y * x' ≠ 0 := by
    rw [hd, ← CoreArithmeticNs3556.core_arithmetic_eq_lem_24302]
    exact CoreArithmeticNs3556.nat_deg_sum_ne_zero_lem_8 _ N b
  rw [CoreArithmeticNs3556.sum_mem_lem_812]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := CoreArithmeticNs3556.core_arithmetic_eq_of_coprime_sum_lem_4 hb h h' (by omega) core_arithmetic_exists_lem_828 hfg e
    omega
  · have := CoreArithmeticNs3556.sum_le_lem_590 hb h e
    omega
private theorem coprime_exists_lem_20 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → convexMeasureDef_200 a N f g = 2 * G) ∧ (f * y ≠ g * x → convexMeasureDef_200 a N f g ≤ -(2 * G)) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint k → ℕ, a = fun v => 2 * n v :=
    ⟨fun v => a v / 2, funext fun v => (Nat.two_mul_div_two_of_even (ha v)).symm⟩
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := sum_exists_lem_22 n N id id (Set.injOn_id _)
  refine ⟨G, x, y, ?_, fun f g hfg => convex_measure_ne_of_coprime_sum_lem (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! h0
  rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero, ← CoreArithmeticNs3556.core_arithmetic_eq_lem_24302] at hd
  exact CoreArithmeticNs3556.nat_deg_sum_ne_zero_lem_8 _ _ _ hd.symm
theorem convex_measure_exists_lem_402 (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, IsCoprimeLePred18 a N f g ∧ 0 ≤ convexMeasureDef_200 a N f g := by
  obtain ⟨G, x, y, -, abelian_heights_eq_lem_3072⟩ := coprime_exists_lem_20 ha N
  obtain ⟨f, g, hfg, e⟩ := CoreArithmeticNs3556.coprime_eq_lem x y
  have hG := (abelian_heights_eq_lem_3072 f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [hG, (abelian_heights_eq_lem_3072 f' g' h').1 e']
  · have := (abelian_heights_eq_lem_3072 f' g' h').2 e'
    omega
theorem convex_measure_eq_of_coprime_lem {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)} {f g f' g' : k[X]}
    (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < convexMeasureDef_200 a N f g) (hp' : 0 < convexMeasureDef_200 a N f' g') :
    f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, abelian_heights_eq_lem_3072⟩ := coprime_exists_lem_20 ha N
  have par : ∀ {f g : k[X]}, IsCoprime f g → 0 < convexMeasureDef_200 a N f g → f * y = g * x := fun {f g} h hp => by
    by_contra e
    have := (abelian_heights_eq_lem_3072 f g h).2 e
    omega
  have e := par h hp
  have e' := par h' hp'
  rcases hxy with hx | hy
  · exact mul_right_cancel₀ hx (by linear_combination f' * e - f * e')
  · exact mul_right_cancel₀ hy (by linear_combination g' * e - g * e')
theorem convex_measure_eq_of_coprime_lem_2 {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (e : f * g' = f' * g) :
    coeffDef_78 f g = coeffDef_78 f' g' := by
  obtain ⟨c, rfl, rfl⟩ := CoreArithmeticNs3556.core_arithmetic_exists_of_coprime_lem_4 h (e.trans (mul_comm _ _))
  obtain ⟨u, hu, rfl⟩ := isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f) (dvd_mul_right c g))
  exact (CoreArithmeticNs3556.nat_deg_abs_le_lem_6 hu.ne_zero f g).symm
theorem abs_sum_le_lem_222 (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |convexMeasureDef_200 a N f g - convexMeasureDef_200 a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  rw [convexMeasureDef_200, convexMeasureDef_200, sumDef_72, sumDef_72, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => CoreArithmeticNs3556.abs_le_lem_1734 _ _ _ _ f g)
end Split

end PlacedTensorLiouville.MatrixLinearNs370
