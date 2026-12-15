module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3556CoreArithmetic282Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370

section Split
variable {k : Type} [Field k] {ι : Type}
open CoreArithmeticNs3556 in
theorem sum_exists_lem_22 (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ IsNatDegEqZeroPred n N b l (∑ v ∈ N, n v - G) x y ∧
      IsNatDegEqZeroPred n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = prodZmodDef_2 n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := sum_exists_lem (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hs
  exact ⟨∑ v ∈ N, n v - D, x, y, x', y', by omega, nat_deg_iff_lem_14.2 (by convert h using 1; omega),
    nat_deg_iff_lem_14.2 (by convert h' using 1; omega), core_arithmetic_eq_lem_24302 n N b ▸ hd⟩
open CoreArithmeticNs3556 in
theorem convex_measure_ne_of_coprime_sum_lem {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N)
    {G : ℕ} {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : IsNatDegEqZeroPred n N b l (∑ v ∈ N, n v - G) x y)
    (h' : IsNatDegEqZeroPred n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = prodZmodDef_2 n N b)
    {f g : k[X]} (hfg : IsCoprime f g) :
    (f * y = g * x → sumDef_72 (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → sumDef_72 (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  have hs : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum ..).symm
  have h0 : x * y' - y * x' ≠ 0 := hd ▸ core_arithmetic_eq_lem_24302 n N b ▸ nat_deg_sum_ne_zero_lem_8 _ N b
  rw [sum_mem_lem_812]
  have s := nat_deg_iff_lem_14.1 h; have s' := nat_deg_iff_lem_14.1 h'
  exact ⟨fun e => by have := core_arithmetic_eq_of_coprime_sum_lem_4 hb s s' (by omega) h0 hfg e; omega,
    fun e => by have := sum_le_lem_590 hb s e; omega⟩
private theorem coprime_exists_lem_20 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → convexMeasureDef_200 a N f g = 2 * G) ∧ (f * y ≠ g * x → convexMeasureDef_200 a N f g ≤ -(2 * G)) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ :=
    sum_exists_lem_22 (fun v => a v / 2) N id id (Set.injOn_id _)
  have matrix_linear_eq_lem_13958 : (fun v => 2 * (a v / 2)) = a := funext fun v => Nat.two_mul_div_two_of_even (ha v)
  refine ⟨G, x, y, ?_, fun f g hfg => matrix_linear_eq_lem_13958 ▸ convex_measure_ne_of_coprime_sum_lem (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! hxy
  exact CoreArithmeticNs3556.nat_deg_sum_ne_zero_lem_8 (fun v => 2 * (a v / 2)) N id
    (by rw [CoreArithmeticNs3556.core_arithmetic_eq_lem_24302, ← hd, hxy.1, hxy.2]; ring)
theorem convex_measure_exists_lem_402 (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, IsCoprimeLePred18 a N f g ∧ 0 ≤ convexMeasureDef_200 a N f g := by
  obtain ⟨G, x, y, -, hax⟩ := coprime_exists_lem_20 ha N
  obtain ⟨f, g, hfg, e⟩ := CoreArithmeticNs3556.coprime_eq_lem x y
  have hG := (hax f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [(hax f' g' h').1 e', hG]
  · have := (hax f' g' h').2 e'; omega
theorem convex_measure_eq_of_coprime_lem {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)}
    {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < convexMeasureDef_200 a N f g)
    (hp' : 0 < convexMeasureDef_200 a N f' g') : f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, hax⟩ := coprime_exists_lem_20 ha N
  have e : f * y = g * x := by_contra fun e => by have := (hax _ _ h).2 e; omega
  have e' : f' * y = g' * x := by_contra fun e => by have := (hax _ _ h').2 e; omega
  rw [← sub_eq_zero]
  rcases hxy with hx | hy
  · exact (mul_eq_zero.1 (by linear_combination f' * e - f * e' :
      (f * g' - f' * g) * x = 0)).resolve_right hx
  · exact (mul_eq_zero.1 (by linear_combination g' * e - g * e' :
      (f * g' - f' * g) * y = 0)).resolve_right hy
theorem convex_measure_eq_of_coprime_lem_2 {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g')
    (e : f * g' = f' * g) : coeffDef_78 f g = coeffDef_78 f' g' := by
  obtain ⟨c, rfl, rfl⟩ :=
    CoreArithmeticNs3556.core_arithmetic_exists_of_coprime_lem_4 h (by rw [e, mul_comm] : f * g' = g * f')
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f)
    (dvd_mul_right c g))
  exact (CoreArithmeticNs3556.nat_deg_abs_le_lem_6 hu.ne_zero f g).symm
theorem abs_sum_le_lem_222 (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |convexMeasureDef_200 a N f g - convexMeasureDef_200 a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  simp only [convexMeasureDef_200, sumDef_72, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun v _ => CoreArithmeticNs3556.abs_le_lem_1734 _ _ _ _ f g)
end Split

end PlacedTensorLiouville.MatrixLinearNs370
