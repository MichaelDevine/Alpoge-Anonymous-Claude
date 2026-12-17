module

public import Proofs.Polynomial.PolyMatrixSubmodule5
public import Proofs.Measure.MeasurePolyMatrixDefs3
public import Proofs.Measure.MeasurePolyFilterLe

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem aux_sym_7718 (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j :=
  (Matrix.mul_apply (M := g.1) (N := g'.1)).trans (Fin.sum_univ_two _)
theorem aux_eq_lem_14531 : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem aux_eq_lem_6675 (j : Fin 2) :
    ((auxDef_11672 t)⁻¹ * g) 0 j = t * g 0 j ∧ ((auxDef_11672 t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := aux_eq_lem_14531 (auxDef_11672 t)
  rw [aux_sym_7718, aux_sym_7718, h₀, h₁, h₂, h₃]
  simp [auxDef_11672]
theorem aux_eq_lem_5122 (i : Fin 2) :
    (g * (auxDef_11672 t)⁻¹) i 0 = t * g i 0 ∧ (g * (auxDef_11672 t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := aux_eq_lem_14531 (auxDef_11672 t)
  rw [aux_sym_7718, aux_sym_7718, h₀, h₁, h₂, h₃]
  simp [auxDef_11672, mul_comm]
end Entries

theorem finset_eq_lem_11 : polyProdDef_10 n Finset.univ (fun v => (b v : OnePoint K)) = polyProdDef_2 b n * polyProdDef_2 b n := by
  rw [polyProdDef_10, polyProdDef_2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by simp [two_mul, pow_add]

theorem of_poly_finset_lem_10 {D : ℕ} {x y : K[X]} (h : auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((auxDef_7944 (l v))⁻¹ 1 0) * x + C ((auxDef_7944 (l v))⁻¹ 1 1) * y := by
  have hd : (X - C (b v)) ^ (2 * n v) ∣ aux_sym_5435 (l v) x y := by
    rcases eq_or_ne (aux_sym_5435 (l v) x y) 0 with h₀ | h₀
    · simp [h₀]
    · exact (le_rootMultiplicity_iff h₀).1 ((h.2.2 v (Finset.mem_univ v)).resolve_left h₀)
  rw [(aux_eq_lem_14531 _).2.2.1, (aux_eq_lem_14531 _).2.2.2]
  generalize l v = s at hd
  induction s using OnePoint.rec with
  | infty =>
    change _ ∣ C (-1) * x + C 0 * y
    simpa [aux_sym_5435] using hd
  | coe c =>
    change _ ∣ C (-c) * x + C 1 * y
    convert hd using 1
    simp [aux_sym_5435, sub_eq_neg_add]

theorem of_poly_finset_lem_8 (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = aux_sym_5331 (x j) / aux_sym_5331 (polyProdDef_2 b n)) (h₁ : ∀ j, g 1 j = aux_sym_5331 (y j) / aux_sym_5331 (polyProdDef_2 b n)) (v : Fin k) :
    auxDef_5161 (b v : OnePoint K) ((aux_sym_2745 (auxDef_7944 (l v)) * auxDef_11672 (aux_decl_634 (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, e⟩ := poly_eval_ne_zero_lem_4 n hb v
  have hu := pow_ne_zero (n v) (aux_ne_zero_lem_234 (b v))
  have hq₀ : aux_sym_5331 q ≠ 0 := aux_lem_23658 (by rintro rfl; simp at hq)
  have row (i j) : ((aux_sym_2745 (auxDef_7944 (l v)))⁻¹ * g) i j =
      aux_sym_5331 (C ((auxDef_7944 (l v))⁻¹ i 0) * x j + C ((auxDef_7944 (l v))⁻¹ i 1) * y j) / (aux_sym_3790 (b v) ^ n v * aux_sym_5331 q) := by
    rw [← map_inv, aux_sym_7718, h₀, h₁, e]
    simp only [map_add, map_mul, map_pow, aux_eq_lem_2693, RatFunc.algebraMap_C, add_div, mul_div_assoc]
    rfl
  rw [_root_.mul_inv_rev, mul_assoc]
  refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
  · rw [(aux_eq_lem_6675 _ _ j).1, row, aux_decl_634, Units.val_mk0, ← mul_div_assoc, mul_div_mul_left _ _ hu]
    exact aux_lem_535 _ hq
  · obtain ⟨p, hp⟩ := of_poly_finset_lem_10 (h j) v
    rw [(aux_eq_lem_6675 _ _ j).2, row, hp, aux_decl_634, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow, aux_eq_lem_2693]
    convert aux_lem_535 p hq using 1
    field_simp
    ring

theorem aux_lem_24495 (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = polyProdDef_10 n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, aux_sym_9908 b (fun v => auxDef_7944 (l v)) n G g ∧ g 0 0 = aux_sym_5331 x / aux_sym_5331 (polyProdDef_2 b n) ∧ g 1 0 = aux_sym_5331 y / aux_sym_5331 (polyProdDef_2 b n) := by
  have hQ := aux_lem_23658 (aux_ne_zero_lem_532 b n)
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![aux_sym_5331 x / aux_sym_5331 (polyProdDef_2 b n), aux_sym_5331 x' / aux_sym_5331 (polyProdDef_2 b n); aux_sym_5331 y / aux_sym_5331 (polyProdDef_2 b n), aux_sym_5331 y' / aux_sym_5331 (polyProdDef_2 b n)], by
      have := congrArg aux_sym_5331 hd
      rw [finset_eq_lem_11, map_sub, map_mul, map_mul, map_mul] at this
      rw [det_fin_two_of]
      field_simp
      linear_combination this⟩
  refine ⟨g, ⟨fun v => ⟨_, of_poly_finset_lem_8 (l := l) (n := n) hb g (D := ![∑ v, n v - G, ∑ v, n v + G])
    (x := ![x, x']) (y := ![y, y']) ?_ ?_ ?_ v, ?_⟩,
    fun s hs i j => ?_, g * (auxDef_11672 (aux_sym_7238 K G))⁻¹, ?_, ?_⟩, rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨h, h'⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [mul_inv_cancel_left]
  · fin_cases i <;> fin_cases j <;> exact aux_lem_535 _ (eval_ne_zero_lem_11 n hs)
  · have up {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v - G) := mem_of_poly_lem_14 (G : ℤ) (p := p) (aux_ne_zero_lem_532 b n)
      (by rw [poly_sum_eq_lem_3]; omega)
    have down {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v + G) := mem_of_poly_lem_14 (-G : ℤ) (p := p) (aux_ne_zero_lem_532 b n)
      (by rw [poly_sum_eq_lem_3]; omega)
    have hX : ((aux_sym_7238 K G)⁻¹ : (RatFunc K)ˣ) = (RatFunc.X : RatFunc K) ^ (-G : ℤ) := by simp [aux_sym_7238]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (aux_eq_lem_5122 g _ 0).1 ▸ up h.1
    · rw [(aux_eq_lem_5122 g _ 0).2, hX]; exact down h'.1
    · exact (aux_eq_lem_5122 g _ 1).1 ▸ up h.2.1
    · rw [(aux_eq_lem_5122 g _ 1).2, hX]; exact down h'.2.1
  · rw [inv_mul_cancel_right]

theorem aux_lem_52 {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  have hd : gcd x y ≠ 0 := fun h₀ => by simp [gcd_eq_zero_iff] at h₀; tauto
  obtain ⟨f, hf⟩ := gcd_dvd_left x y
  obtain ⟨f', hf'⟩ := gcd_dvd_right x y
  refine ⟨f, f', ?_, by linear_combination f * hf' - f' * hf⟩
  obtain ⟨u, u', e⟩ := exists_gcd_eq_mul_add_mul x y
  exact ⟨u, u', mul_left_cancel₀ hd (by linear_combination -e - u * hf - u' * hf')⟩

theorem aux_lem_6728 {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : aux_sym_5331 f * g 1 0 = aux_sym_5331 f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, auxDef_6210 (s : OnePoint K) ((g * (auxDef_11672 t * auxDef_6312 β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (auxDef_11672 t * auxDef_6312 β)) i j) := by
  obtain ⟨u, u', e⟩ := hf
  let κ : SpecialLinearGroup (Fin 2) K[X] := ⟨!![f, -u'; f', u], by rw [det_fin_two_of]; linear_combination e⟩
  obtain ⟨t, β, ht⟩ := aux_eq_lem_11508 (g⁻¹ * SpecialLinearGroup.map aux_sym_5331 κ) <| by
    rw [aux_sym_7718, (aux_eq_lem_14531 g).2.2.1, (aux_eq_lem_14531 g).2.2.2]
    change _ * aux_sym_5331 f + _ * aux_sym_5331 f' = 0
    linear_combination -h
  refine ⟨t, β, SpecialLinearGroup.map (evalRingHom s) κ, rfl, rfl, fun i j => ?_⟩
  rw [← ht, mul_inv_cancel_left]
  exact ⟨mem_of_poly_lem_28 s (κ i j), by simp [RatFunc.eval_algebraMap]⟩

end aux_sym_4249.aux_sym_1256.AuxNs5370
