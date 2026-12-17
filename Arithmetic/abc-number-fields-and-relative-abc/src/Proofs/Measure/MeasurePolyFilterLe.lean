module

public import Proofs.Measure.MeasurePolyZmod
import Proofs.Polynomial.PolyFinsetSum

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256

section Split
variable {k : Type} [Field k] {ι : Type}
theorem poly_sum_le_of_finset_lem (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ auxDef_8598 n N b l (∑ v ∈ N, n v - G) x y ∧
      auxDef_8598 n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = polyProdDef_10 n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := AuxNs6099.aux_lem_44 (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hsum
  refine ⟨∑ v ∈ N, n v - D, x, y, x', y', Nat.sub_le _ _, AuxNs6099.aux_iff_lem_793.2 ?_, AuxNs6099.aux_iff_lem_793.2 ?_,
    hd.trans (AuxNs6099.eq_of_finset_lem_419 n N b)⟩
  · rwa [show ∑ v ∈ N, n v - (∑ v ∈ N, n v - D) = D by omega]
  · rwa [show ∑ v ∈ N, n v + (∑ v ∈ N, n v - D) = D' by omega]
theorem le_of_poly_finset_lem_9 {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N) {G : ℕ}
    {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : auxDef_8598 n N b l (∑ v ∈ N, n v - G) x y)
    (h' : auxDef_8598 n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = polyProdDef_10 n N b) {f g : k[X]}
    (hfg : IsCoprime f g) : (f * y = g * x → auxDef_1133 (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → auxDef_1133 (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  rw [AuxNs6099.aux_iff_lem_793] at h h'
  have hsum : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum _ _ _).symm
  have aux_sym_6653 : x * y' - y * x' ≠ 0 := by
    rw [hd, ← AuxNs6099.eq_of_finset_lem_419]
    exact AuxNs6099.ne_zero_of_finset_lem_40 _ N b
  rw [AuxNs6099.sum_eq_of_poly_finset_lem_8]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := AuxNs6099.eq_of_sum_lem_39 hb h h' (by omega) aux_sym_6653 hfg e
    omega
  · have := AuxNs6099.sum_le_lem_176 hb h e
    omega
private theorem poly_ne_zero_lem_28 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → aux_sym_2569 a N f g = 2 * G) ∧ (f * y ≠ g * x → aux_sym_2569 a N f g ≤ -(2 * G)) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint k → ℕ, a = fun v => 2 * n v :=
    ⟨fun v => a v / 2, funext fun v => (Nat.two_mul_div_two_of_even (ha v)).symm⟩
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := poly_sum_le_of_finset_lem n N id id (Set.injOn_id _)
  refine ⟨G, x, y, ?_, fun f g hfg => le_of_poly_finset_lem_9 (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! h0
  rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero, ← AuxNs6099.eq_of_finset_lem_419] at hd
  exact AuxNs6099.ne_zero_of_finset_lem_40 _ _ _ hd.symm
theorem aux_lem_23328 (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, auxDef_13083 a N f g ∧ 0 ≤ aux_sym_2569 a N f g := by
  obtain ⟨G, x, y, -, aux_sym_10411⟩ := poly_ne_zero_lem_28 ha N
  obtain ⟨f, g, hfg, e⟩ := AuxNs6099.aux_lem_52 x y
  have hG := (aux_sym_10411 f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [hG, (aux_sym_10411 f' g' h').1 e']
  · have := (aux_sym_10411 f' g' h').2 e'
    omega
theorem eq_of_poly_finset_lem_2 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)} {f g f' g' : k[X]}
    (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < aux_sym_2569 a N f g) (hp' : 0 < aux_sym_2569 a N f' g') :
    f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, aux_sym_10411⟩ := poly_ne_zero_lem_28 ha N
  have par : ∀ {f g : k[X]}, IsCoprime f g → 0 < aux_sym_2569 a N f g → f * y = g * x := fun {f g} h hp => by
    by_contra e
    have := (aux_sym_10411 f g h).2 e
    omega
  have e := par h hp
  have e' := par h' hp'
  rcases hxy with hx | hy
  · exact mul_right_cancel₀ hx (by linear_combination f' * e - f * e')
  · exact mul_right_cancel₀ hy (by linear_combination g' * e - g * e')
theorem eq_of_poly_lem_170 {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (e : f * g' = f' * g) :
    polyCoeffEvalDef_11 f g = polyCoeffEvalDef_11 f' g' := by
  obtain ⟨c, rfl, rfl⟩ := AuxNs6099.aux_eq_lem_2731 h (e.trans (mul_comm _ _))
  obtain ⟨u, hu, rfl⟩ := isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f) (dvd_mul_right c g))
  exact (AuxNs6099.eq_of_poly_lem_72 hu.ne_zero f g).symm
theorem sum_le_of_poly_finset_lem_9 (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |aux_sym_2569 a N f g - aux_sym_2569 a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  rw [aux_sym_2569, aux_sym_2569, auxDef_1133, auxDef_1133, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => AuxNs6099.le_of_poly_lem_95 _ _ _ _ f g)
end Split

end aux_sym_4249.aux_sym_1256
