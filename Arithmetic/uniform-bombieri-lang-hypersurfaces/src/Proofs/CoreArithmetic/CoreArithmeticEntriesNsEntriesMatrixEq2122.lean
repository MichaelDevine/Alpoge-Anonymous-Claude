module

public import Proofs.MatrixLinear.CoreArithmeticEntriesNsMatrixLinearMem
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem matrix_eq_lem_2122 (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j :=
  (Matrix.mul_apply (M := g.1) (N := g'.1)).trans (Fin.sum_univ_two _)
theorem core_arithmetic_eq_lem_22528 : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem core_arithmetic_eq_lem_10370 (j : Fin 2) :
    ((detDef_24 t)⁻¹ * g) 0 j = t * g 0 j ∧ ((detDef_24 t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := core_arithmetic_eq_lem_22528 (detDef_24 t)
  rw [matrix_eq_lem_2122, matrix_eq_lem_2122, h₀, h₁, h₂, h₃]
  simp [detDef_24]
theorem core_arithmetic_eq_lem_7922 (i : Fin 2) :
    (g * (detDef_24 t)⁻¹) i 0 = t * g i 0 ∧ (g * (detDef_24 t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := core_arithmetic_eq_lem_22528 (detDef_24 t)
  rw [matrix_eq_lem_2122, matrix_eq_lem_2122, h₀, h₁, h₂, h₃]
  simp [detDef_24, mul_comm]
end Entries

theorem core_arithmetic_dvd_lem_4 : prodZmodDef_2 n Finset.univ (fun v => (b v : OnePoint K)) = prodDef_20 b n * prodDef_20 b n := by
  rw [prodZmodDef_2, prodDef_20, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by simp [two_mul, pow_add]

theorem core_arithmetic_dvd_lem_134 {D : ℕ} {x y : K[X]} (h : IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((detDef_18 (l v))⁻¹ 1 0) * x + C ((detDef_18 (l v))⁻¹ 1 1) * y := by
  have hd : (X - C (b v)) ^ (2 * n v) ∣ convexMeasureDef_430 (l v) x y := by
    rcases eq_or_ne (convexMeasureDef_430 (l v) x y) 0 with h₀ | h₀
    · simp [h₀]
    · exact (le_rootMultiplicity_iff h₀).1 ((h.2.2 v (Finset.mem_univ v)).resolve_left h₀)
  rw [(core_arithmetic_eq_lem_22528 _).2.2.1, (core_arithmetic_eq_lem_22528 _).2.2.2]
  generalize l v = s at hd
  induction s using OnePoint.rec with
  | infty =>
    change _ ∣ C (-1) * x + C 0 * y
    simpa [convexMeasureDef_430] using hd
  | coe c =>
    change _ ∣ C (-c) * x + C 1 * y
    convert hd using 1
    simp [convexMeasureDef_430, sub_eq_neg_add]

theorem core_arithmetic_prop_of_inj_lem_40 (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = matrix_linear_eq_of_mvpoly_poly_lem_274 (x j) / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n)) (h₁ : ∀ j, g 1 j = matrix_linear_eq_of_mvpoly_poly_lem_274 (y j) / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n)) (v : Fin k) :
    IsMatrixLinearMemPred32 (b v : OnePoint K) ((IsAbelianHeightsLePred24 (detDef_18 (l v)) * detDef_24 (matrixLinearDef_558 (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, e⟩ := core_arithmetic_ne_zero_of_inj_lem_4 n hb v
  have hu := pow_ne_zero (n v) (core_arithmetic_ne_zero_lem_172 (b v))
  have hq₀ : matrix_linear_eq_of_mvpoly_poly_lem_274 q ≠ 0 := artin_galois_iff_lem_594 (by rintro rfl; simp at hq)
  have row (i j) : ((IsAbelianHeightsLePred24 (detDef_18 (l v)))⁻¹ * g) i j =
      matrix_linear_eq_of_mvpoly_poly_lem_274 (C ((detDef_18 (l v))⁻¹ i 0) * x j + C ((detDef_18 (l v))⁻¹ i 1) * y j) / (threeSiteGhzOrWittVar (b v) ^ n v * matrix_linear_eq_of_mvpoly_poly_lem_274 q) := by
    rw [← map_inv, matrix_eq_lem_2122, h₀, h₁, e]
    simp only [map_add, map_mul, map_pow, core_arithmetic_ne_zero_lem_144, RatFunc.algebraMap_C, add_div, mul_div_assoc]
    rfl
  rw [_root_.mul_inv_rev, mul_assoc]
  refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
  · rw [(core_arithmetic_eq_lem_10370 _ _ j).1, row, matrixLinearDef_558, Units.val_mk0, ← mul_div_assoc, mul_div_mul_left _ _ hu]
    exact core_arithmetic_mem_lem_34 _ hq
  · obtain ⟨p, hp⟩ := core_arithmetic_dvd_lem_134 (h j) v
    rw [(core_arithmetic_eq_lem_10370 _ _ j).2, row, hp, matrixLinearDef_558, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow, core_arithmetic_ne_zero_lem_144]
    convert core_arithmetic_mem_lem_34 p hq using 1
    field_simp
    ring

theorem core_arithmetic_exists_of_inj_sum_lem_2 (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = prodZmodDef_2 n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, CoreArithmeticNs3616 b (fun v => detDef_18 (l v)) n G g ∧ g 0 0 = matrix_linear_eq_of_mvpoly_poly_lem_274 x / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n) ∧ g 1 0 = matrix_linear_eq_of_mvpoly_poly_lem_274 y / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n) := by
  have hQ := artin_galois_iff_lem_594 (nat_deg_sum_ne_zero_lem_4 b n)
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![matrix_linear_eq_of_mvpoly_poly_lem_274 x / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n), matrix_linear_eq_of_mvpoly_poly_lem_274 x' / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n); matrix_linear_eq_of_mvpoly_poly_lem_274 y / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n), matrix_linear_eq_of_mvpoly_poly_lem_274 y' / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n)], by
      have := congrArg matrix_linear_eq_of_mvpoly_poly_lem_274 hd
      rw [core_arithmetic_dvd_lem_4, map_sub, map_mul, map_mul, map_mul] at this
      rw [det_fin_two_of]
      field_simp
      linear_combination this⟩
  refine ⟨g, ⟨fun v => ⟨_, core_arithmetic_prop_of_inj_lem_40 (l := l) (n := n) hb g (D := ![∑ v, n v - G, ∑ v, n v + G])
    (x := ![x, x']) (y := ![y, y']) ?_ ?_ ?_ v, ?_⟩,
    fun s hs i j => ?_, g * (detDef_24 (matrixLinearDef_1072 K G))⁻¹, ?_, ?_⟩, rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨h, h'⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [mul_inv_cancel_left]
  · fin_cases i <;> fin_cases j <;> exact core_arithmetic_mem_lem_34 _ (inj_exists_lem_26 n hs)
  · have up {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v - G) := core_arithmetic_mem_of_nat_deg_lem_6 (G : ℤ) (p := p) (nat_deg_sum_ne_zero_lem_4 b n)
      (by rw [nat_deg_sum_ne_zero_lem]; omega)
    have down {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v + G) := core_arithmetic_mem_of_nat_deg_lem_6 (-G : ℤ) (p := p) (nat_deg_sum_ne_zero_lem_4 b n)
      (by rw [nat_deg_sum_ne_zero_lem]; omega)
    have hX : ((matrixLinearDef_1072 K G)⁻¹ : (RatFunc K)ˣ) = (RatFunc.X : RatFunc K) ^ (-G : ℤ) := by simp [matrixLinearDef_1072]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (core_arithmetic_eq_lem_7922 g _ 0).1 ▸ up h.1
    · rw [(core_arithmetic_eq_lem_7922 g _ 0).2, hX]; exact down h'.1
    · exact (core_arithmetic_eq_lem_7922 g _ 1).1 ▸ up h.2.1
    · rw [(core_arithmetic_eq_lem_7922 g _ 1).2, hX]; exact down h'.2.1
  · rw [inv_mul_cancel_right]

theorem coprime_eq_lem {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  have hd : gcd x y ≠ 0 := fun h₀ => by simp [gcd_eq_zero_iff] at h₀; tauto
  obtain ⟨f, hf⟩ := gcd_dvd_left x y
  obtain ⟨f', hf'⟩ := gcd_dvd_right x y
  refine ⟨f, f', ?_, by linear_combination f * hf' - f' * hf⟩
  obtain ⟨u, u', e⟩ := exists_gcd_eq_mul_add_mul x y
  exact ⟨u, u', mul_left_cancel₀ hd (by linear_combination -e - u * hf - u' * hf')⟩

theorem factor_zeros_in_closed_ball {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : matrix_linear_eq_of_mvpoly_poly_lem_274 f * g 1 0 = matrix_linear_eq_of_mvpoly_poly_lem_274 f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, IsSubmoduleNeZeroPred4 (s : OnePoint K) ((g * (detDef_24 t * detDef_8 β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (detDef_24 t * detDef_8 β)) i j) := by
  obtain ⟨u, u', e⟩ := hf
  let κ : SpecialLinearGroup (Fin 2) K[X] := ⟨!![f, -u'; f', u], by rw [det_fin_two_of]; linear_combination e⟩
  obtain ⟨t, β, ht⟩ := convex_measure_exists_lem_400 (g⁻¹ * SpecialLinearGroup.map matrix_linear_eq_of_mvpoly_poly_lem_274 κ) <| by
    rw [matrix_eq_lem_2122, (core_arithmetic_eq_lem_22528 g).2.2.1, (core_arithmetic_eq_lem_22528 g).2.2.2]
    change _ * matrix_linear_eq_of_mvpoly_poly_lem_274 f + _ * matrix_linear_eq_of_mvpoly_poly_lem_274 f' = 0
    linear_combination -h
  refine ⟨t, β, SpecialLinearGroup.map (evalRingHom s) κ, rfl, rfl, fun i j => ?_⟩
  rw [← ht, mul_inv_cancel_left]
  exact ⟨core_arithmetic_mem_lem_1258 s (κ i j), by simp [RatFunc.eval_algebraMap]⟩

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
