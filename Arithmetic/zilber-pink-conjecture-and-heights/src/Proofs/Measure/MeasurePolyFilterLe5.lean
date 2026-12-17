module

public import Proofs.Measure.MeasurePolyZmod4
import Proofs.Polynomial.PolyFinsetSum6

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256

section Split
variable {k : Type} [Field k] {ι : Type}
open AuxNs6099 in
theorem poly_sum_le_of_finset_lem (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ auxDef_8598 n N b l (∑ v ∈ N, n v - G) x y ∧
      auxDef_8598 n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = polyProdDef_10 n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := aux_lem_44 (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hs
  exact ⟨∑ v ∈ N, n v - D, x, y, x', y', by omega, aux_iff_lem_793.2 (by convert h using 1; omega),
    aux_iff_lem_793.2 (by convert h' using 1; omega), eq_of_finset_lem_419 n N b ▸ hd⟩
open AuxNs6099 in
theorem le_of_poly_finset_lem_9 {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N)
    {G : ℕ} {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : auxDef_8598 n N b l (∑ v ∈ N, n v - G) x y)
    (h' : auxDef_8598 n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = polyProdDef_10 n N b)
    {f g : k[X]} (hfg : IsCoprime f g) :
    (f * y = g * x → auxDef_1133 (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → auxDef_1133 (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  have hs : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum ..).symm
  have h0 : x * y' - y * x' ≠ 0 := hd ▸ eq_of_finset_lem_419 n N b ▸ ne_zero_of_finset_lem_40 _ N b
  rw [sum_eq_of_poly_finset_lem_8]
  have s := aux_iff_lem_793.1 h; have s' := aux_iff_lem_793.1 h'
  exact ⟨fun e => by have := eq_of_sum_lem_39 hb s s' (by omega) h0 hfg e; omega,
    fun e => by have := sum_le_lem_176 hb s e; omega⟩
private theorem poly_ne_zero_lem_28 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → aux_sym_2569 a N f g = 2 * G) ∧ (f * y ≠ g * x → aux_sym_2569 a N f g ≤ -(2 * G)) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ :=
    poly_sum_le_of_finset_lem (fun v => a v / 2) N id id (Set.injOn_id _)
  have aux_sym_10896 : (fun v => 2 * (a v / 2)) = a := funext fun v => Nat.two_mul_div_two_of_even (ha v)
  refine ⟨G, x, y, ?_, fun f g hfg => aux_sym_10896 ▸ le_of_poly_finset_lem_9 (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! hxy
  exact AuxNs6099.ne_zero_of_finset_lem_40 (fun v => 2 * (a v / 2)) N id
    (by rw [AuxNs6099.eq_of_finset_lem_419, ← hd, hxy.1, hxy.2]; ring)
theorem aux_lem_23328 (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, auxDef_13083 a N f g ∧ 0 ≤ aux_sym_2569 a N f g := by
  obtain ⟨G, x, y, -, hax⟩ := poly_ne_zero_lem_28 ha N
  obtain ⟨f, g, hfg, e⟩ := AuxNs6099.aux_lem_52 x y
  have hG := (hax f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [(hax f' g' h').1 e', hG]
  · have := (hax f' g' h').2 e'; omega
theorem eq_of_poly_finset_lem_2 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)}
    {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < aux_sym_2569 a N f g)
    (hp' : 0 < aux_sym_2569 a N f' g') : f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, hax⟩ := poly_ne_zero_lem_28 ha N
  have e : f * y = g * x := by_contra fun e => by have := (hax _ _ h).2 e; omega
  have e' : f' * y = g' * x := by_contra fun e => by have := (hax _ _ h').2 e; omega
  rw [← sub_eq_zero]
  rcases hxy with hx | hy
  · exact (mul_eq_zero.1 (by linear_combination f' * e - f * e' :
      (f * g' - f' * g) * x = 0)).resolve_right hx
  · exact (mul_eq_zero.1 (by linear_combination g' * e - g * e' :
      (f * g' - f' * g) * y = 0)).resolve_right hy
theorem eq_of_poly_lem_170 {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g')
    (e : f * g' = f' * g) : polyCoeffEvalDef_11 f g = polyCoeffEvalDef_11 f' g' := by
  obtain ⟨c, rfl, rfl⟩ :=
    AuxNs6099.aux_eq_lem_2731 h (by rw [e, mul_comm] : f * g' = g * f')
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f)
    (dvd_mul_right c g))
  exact (AuxNs6099.eq_of_poly_lem_72 hu.ne_zero f g).symm
theorem sum_le_of_poly_finset_lem_9 (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |aux_sym_2569 a N f g - aux_sym_2569 a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  simp only [aux_sym_2569, auxDef_1133, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun v _ => AuxNs6099.le_of_poly_lem_95 _ _ _ _ f g)
end Split

end aux_sym_4249.aux_sym_1256
