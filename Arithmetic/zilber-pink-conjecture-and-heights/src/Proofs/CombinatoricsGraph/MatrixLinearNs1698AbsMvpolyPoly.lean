import Proofs.MatrixLinear.MatrixLinearNs1698DerivNormIntegral
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_38 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_linear_mem_of_submodule_matrix_lem_30 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 matrix_linear_iff_lem_1230 mvpoly_poly_det_exists_lem_2 primeDef pp MatrixLinearSpanNs2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def IsAbsMvpolyPolyEqZeroPred (x : ℂ) : ℝ := absDef_560 ![1, x]
section
variable (h0 : CardStruct) (k : AlgClosureLoc10) [NumberField k] {x y : ℂ}
include h0
theorem log_height_finrank_le_lem_48 (x : k) : IsAbsMvpolyPolyEqZeroPred x = Height.logHeight₁ x / Module.finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![1, x], 1, one_ne_zero, Function.ne_iff.2 ⟨0, by simp⟩,
    fun i => by fin_cases i <;> simp, by
      rw [Height.logHeight_swap, Height.logHeight₁_eq_logHeight,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]⟩).1
theorem log_height_le_lem_66 (hx : x ∈ k) : 0 ≤ IsAbsMvpolyPolyEqZeroPred x :=
  (log_height_finrank_le_lem_48 h0 k ⟨x, hx⟩).symm ▸ div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem polynomial_rings_eq_lem_5390 (hx : x ∈ k) (hy : y ∈ k) : IsAbsMvpolyPolyEqZeroPred (x * y) ≤ IsAbsMvpolyPolyEqZeroPred x + IsAbsMvpolyPolyEqZeroPred y := by
  rw [log_height_finrank_le_lem_48 h0 k ⟨x, hx⟩, log_height_finrank_le_lem_48 h0 k ⟨y, hy⟩, ← add_div]
  rw [show x * y = ((⟨x, hx⟩ * ⟨y, hy⟩ : k) : ℂ) from rfl, log_height_finrank_le_lem_48 h0 k]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)
theorem log_height_ne_zero_lem_6 (hx : x ∈ k) (n : ℤ) : IsAbsMvpolyPolyEqZeroPred (x ^ n) = n.natAbs * IsAbsMvpolyPolyEqZeroPred x := by
  rw [log_height_finrank_le_lem_48 h0 k ⟨x, hx⟩, ← mul_div_assoc, ← Height.logHeight₁_zpow, ← log_height_finrank_le_lem_48 h0 k]
  exact congrArg IsAbsMvpolyPolyEqZeroPred (map_zpow₀ (algebraMap k ℂ) ⟨x, hx⟩ n).symm
theorem polynomial_rings_prop_of_mvpoly_poly_lem_1076 (hx : x ∈ k) {n : ℤ} (n0 : n ≠ 0) : IsAbsMvpolyPolyEqZeroPred x ≤ IsAbsMvpolyPolyEqZeroPred (x ^ n) := by
  rw [log_height_ne_zero_lem_6 h0 k hx]
  exact le_mul_of_one_le_left (log_height_le_lem_66 h0 k hx) (Nat.one_le_cast.2 (Int.natAbs_pos.2 n0))
variable {k} {κ : Type} [Fintype κ]
theorem finrank_lt_lem_86 (y : κ → k) : ht y = ∑ i, IsAbsMvpolyPolyEqZeroPred (y i) := by simp only [ht, log_height_finrank_le_lem_48 h0 k, Finset.sum_div]
theorem combinatorics_graph_le_lem_2938 (y : κ → k) (i : κ) : IsAbsMvpolyPolyEqZeroPred (y i) ≤ ht y :=
  finrank_lt_lem_86 h0 y ▸ Finset.single_le_sum (f := fun i => IsAbsMvpolyPolyEqZeroPred (y i)) (fun j _ => log_height_le_lem_66 h0 k (y j).2) (Finset.mem_univ i)
end

theorem InjMvpolyPolyStruct {a : ℤ} (a0 : a ≠ 0) (b : ℂ) : ∃ S : Finset ℂ, S.card ≤ a.natAbs ∧ ∀ x, x ^ a = b → x ∈ S := by
  have key : ∀ (n : ℕ) (b : ℂ), 0 < n → ∃ S : Finset ℂ, S.card ≤ n ∧ ∀ x, x ^ n = b → x ∈ S := fun n b h =>
    ⟨(Polynomial.nthRoots n b).toFinset, (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n b),
      fun x e => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots h).2 e)⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simpa using key n b (by omega)
  · simpa [inv_eq_iff_eq_inv] using key n b⁻¹ (by omega)
theorem finrank_le_lem_286 (k : AlgClosureLoc10) [FiniteDimensional ℚ k] {a : ℤ} (a0 : a ≠ 0) {x : ℂ} (h : x ^ a ∈ k) : ∃ K : AlgClosureLoc10,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * a.natAbs ∧ x ∈ K := by
  classical
  obtain ⟨S, c, m⟩ := InjMvpolyPolyStruct a0 (x ^ a)
  obtain ⟨K, a, b, d, e⟩ := linear_recurrence_eq_lem_6 k Unit (fun _ => x) (S.image fun y _ => y) fun σ hσ =>
    Finset.mem_image_of_mem (fun y (_ : Unit) => y) (m _ (by rw [← map_zpow₀, hσ _ h]))
  exact ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans c)), e ()⟩
theorem artin_galois_eq_lem_10166 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem polynomial_rings_eq_lem_1718 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by rw [ex, ex, ← exp_int_mul]; congr 1; ring
theorem torus_fourier_ne_zero_lem_4 (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem torus_fourier_ne_zero_lem : ex 0 = 1 := by simp [ex]
theorem combinatorics_graph_exists_lem_406 {x : ℂ} (h : x ≠ 0) : ∃ w, ex w = x :=
  ⟨log x / (2 * Real.pi * I), by rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log h]⟩

def combinatoricsGraphDef_494 {R : Type} [CommRing R] (f : CombinatoricsGraphNs978 r → R) : MatrixLinearNs1734 r R := of fun i j =>
  if i = j then 2 * f ⟨(i, i), le_rfl⟩ else f ⟨(min i j, max i j), min_le_max⟩ - f ⟨(i, i), le_rfl⟩ - f ⟨(j, j), le_rfl⟩
theorem combinatorics_graph_eq_lem_2880 {R : Type} [CommRing R] (f : CombinatoricsGraphNs978 r → R) : (combinatoricsGraphDef_494 f).IsSymm := IsSymm.ext fun i j => by
  by_cases e : i = j
  · rw [e]
  · simp only [combinatoricsGraphDef_494, of_apply, if_neg e, if_neg (Ne.symm e), min_comm j, max_comm j]; ring
theorem combinatorics_graph_eq_lem_2302 {R : Type} [CommRing R] (f : CombinatoricsGraphNs978 r → R) (m : CombinatoricsGraphNs978 r) :
    (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : R) else 0) ⬝ᵥ combinatoricsGraphDef_494 f *ᵥ (fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0) =
      2 * f m := by
  obtain ⟨⟨i, j⟩, h⟩ := m
  rcases eq_or_ne i j with rfl | mvpolyPolyAbsDef_78
  · have e : (fun k => if k = i ∨ k = i then (1 : R) else 0) = Pi.single i 1 := by ext k; simp [Pi.single_apply]
    simp only [e, single_dotProduct, mulVec_single_one, col_apply, one_mul]
    simp [combinatoricsGraphDef_494]
  have e : (fun k => if k = i ∨ k = j then (1 : R) else 0) = Pi.single i 1 + Pi.single j 1 := by
    ext k
    by_cases a : k = i
    · subst a; simp [mvpolyPolyAbsDef_78]
    · by_cases b : k = j
      · subst b; simp [a]
      · simp [a, b]
  simp only [e, mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, col_apply, Pi.add_apply]
  simp [combinatoricsGraphDef_494, mvpolyPolyAbsDef_78, mvpolyPolyAbsDef_78.symm, min_eq_left h, max_eq_right h, min_eq_right h, max_eq_left h]
  ring
def mvpoly_poly_tot_deg_eq_lem_16 (S : ArtinGaloisNs1088 r) (o : complexAnalyticDef_96 r) : ℂ := (fun j => (suppCoeffDef o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (suppCoeffDef o j : ℂ)
theorem matrix_linear_eq_zero_lem_1112 (c : ℂ) (S : ArtinGaloisNs1088 r) (o : complexAnalyticDef_96 r) : mvpoly_poly_tot_deg_eq_lem_16 (c • S) o = c * mvpoly_poly_tot_deg_eq_lem_16 S o := by simp [mvpoly_poly_tot_deg_eq_lem_16, smul_mulVec]
theorem matrix_linear_eq_zero_lem_480 (S : ArtinGaloisNs1088 r) : mvpoly_poly_tot_deg_eq_lem_16 S none = 0 := by simp [mvpoly_poly_tot_deg_eq_lem_16, suppCoeffDef, dotProduct]
theorem combinatorics_graph_mem_lem_340 (f : CombinatoricsGraphNs978 r → ℂ) (m : CombinatoricsGraphNs978 r) : mvpoly_poly_tot_deg_eq_lem_16 (combinatoricsGraphDef_494 f) (some m) = 2 * f m := by
  rw [← combinatorics_graph_eq_lem_2302]; simp only [mvpoly_poly_tot_deg_eq_lem_16, suppCoeffDef, Option.elim, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one, Rat.cast_zero]

section
variable (E : Ext)
include E
theorem matrix_linear_eq_lem_11548 (M : ℕ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {S : ArtinGaloisNs1088 r} (hS : S.IsSymm) (k : tensorLiouvilleDef_74 g r M) :
    co M (T + IsMatrixCoeffMatrixEqZeroPred g S) k = co M T k * ex (mvpoly_poly_tot_deg_eq_lem_16 S k.1 / 2) := by
  obtain ⟨m, e1, e2, matrix_linear_eq_lem_9940, -⟩ := shift E hT hS
  rw [(((E.b.2.1 g r).1 _ m).2.2.2 M k).1, (((E.b.2.1 g r).1 _ hT).2.2.2 M k).1, e1, e2, matrix_linear_eq_lem_9940, mul_assoc, ← artin_galois_eq_lem_10166,
    ← add_div, add_mulVec, dotProduct_add]
  rfl
theorem combinatorics_graph_le_of_card_lem {𝔲 𝔳 : Sub r} (h : 𝔲 ≤ 𝔳) : subsetEqualIndicator g 𝔲 ≤ subsetEqualIndicator g 𝔳 := fun _ x =>
  ((core_arithmetic_iff_lem_988 E).1 x).elim fun S s => (core_arithmetic_iff_lem_988 E).2 ⟨S, h s.1, s.2⟩
theorem submodule_eq_lem_108 {𝔳 : Sub r} (h : PolynomialRingsNs2078 𝔳) : IsInjEqZeroPred id (subsetEqualIndicator g 𝔳) ∧ ∀ N, MatrixLinearNs1724 𝔳 N → MatrixLinearNs1724 (subsetEqualIndicator g 𝔳).toSubmodule N := by
  have t : CoreArithmeticNs1322 (⊥ : Lie 0) (⊥ : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 0 r ℚ)) 𝔳 := ⟨fun _ _ => Subsingleton.elim _ _, h,
    fun _ _ _ _ => Subsingleton.elim _ _, fun v _ w _ => by rw [Subsingleton.elim v w, matrixLinearDef_962, sub_self]; exact zero_mem _⟩
  have i : Function.Injective (Fin.elim0 : Fin 0 → Fin g) := fun a => a.elim0
  have e : subsetEqualIndicator g 𝔳 = matrixLinearDef_1424 (ih r Fin.elim0) (mk false ⊥ ⊥ 𝔳) := LieSubalgebra.ext _ _ fun A => by
    simp [core_arithmetic_iff_lem_988 E, matrix_linear_iff_of_inj_lem_6 (inj_lt_lem_26 i), matrix_linear_iff_lem_86 E t, core_arithmetic_eq_lem_22468, tensor_liouville_eq_lem_944]
  rw [e]
  exact ⟨matrix_linear_prop_of_inj_lem_20 E t i fun _ b => b.elim0, fun N s => submodule_eq_lem_298 (inj_lt_lem_26 i) (submodule_eq_lem_36 E ⟨t, bot_le, bot_le, s⟩)⟩
theorem artin_galois_le_lem_2424 {𝔲 𝔳 : Sub r} (hu : PolynomialRingsNs2078 𝔲) {T T₁ : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (le : subsetEqualIndicator g 𝔳 ≤ tensorLiouvilleDef_70 𝔲 T)
    (h : T₁ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔳) T) : tensorLiouvilleDef_70 (𝔲 ⊔ 𝔳) T₁ ≤ tensorLiouvilleDef_70 𝔲 T := by
  refine sup_le (((E.artin_galois_le_lem_818.2.2.2.2.1 g r).2.2 T₁ h.1).2.1 _ ?_) fun x y => ?_
  · simpa using add_mem (linear_recurrence_iff_lem_90 le h.2) (((E.artin_galois_le_lem_818.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1.2.2
  · obtain ⟨_, s0, rfl⟩ := (core_arithmetic_iff_lem_988 E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    simpa [tensorLiouvilleDef_70, matrix_linear_eq_lem_9472 _ _ _ _ _ _ _ _ E.artin_galois_le_lem_818.1] using add_mem ((le_sup_right : subsetEqualIndicator g 𝔲 ≤ tensorLiouvilleDef_70 𝔲 T) ((core_arithmetic_iff_lem_988 E).2 ⟨S, s, rfl⟩) :
      _ ∈ tensorLiouvilleDef_70 𝔲 T) (le ((core_arithmetic_iff_lem_988 E).2 ⟨S', s', rfl⟩))
theorem val_exists_lem_86 {𝔳 : Sub r} (h : PolynomialRingsNs2078 𝔳) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {A : AbelianHeightsNs14 (g + r) ℂ}
    (x : matrixLinearDef_1292 T - A ∈ OptimalSubvarieties.core_arithmetic_le_lem (subsetEqualIndicator g 𝔳)) : ∃ X ∈ absDef_574 g r, matrixLinearDef_1292 X = A := by
  obtain ⟨S, s, e⟩ := (matrix_linear_iff_lem_1254 E).1 (neg_mem x)
  obtain ⟨X, a, b⟩ := artin_galois_eq_of_prime_lem_122 E hT (submodule_abs_eq_lem_4 h s)
  exact ⟨X, a, by rw [b, ← e]; abel⟩
theorem combinatorics_graph_prop_lem_1388 (val_fld_146 : IsMatrixLinearIffPred48) {𝔲 𝔳 : Sub r} (hu : PolynomialRingsNs2078 𝔲) (core_arithmetic_eq_lem_15176 : PolynomialRingsNs2078 𝔳) {N : ℕ} (s : MatrixLinearNs1724 𝔳 N) {T T' T₁ T₁' : ArtinGaloisNs1088 (g + r)}
    (hT : T ∈ absDef_574 g r) (hT' : T' ∈ absDef_574 g r) (le : subsetEqualIndicator g 𝔳 ≤ tensorLiouvilleDef_70 𝔲 T') (h : T₁ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔳) T)
    (h' : T₁' ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔳) T') {Y : ℝ} (nb : IsCoreArithmeticExistsPred424 (𝔲 ⊔ 𝔳) Y T₁ T₁') : IsCoreArithmeticExistsPred424 𝔲 (N + Y) T T' := by
  obtain ⟨𝔞, N₀, hN, ad, sz, fib⟩ := nb
  obtain ⟨nil, sp⟩ := submodule_eq_lem_108 E (g := g) core_arithmetic_eq_lem_15176
  have gb : ∀ {X X' : ArtinGaloisNs1088 (g + r)}, X ∈ absDef_574 g r → X' ∈ absDef_574 g r →
      zmodDef_96 X X' ∈ absDef_574 _ _ ∧ matrixLinearDef_1292 (zmodDef_96 X X') = matrixLinearDef_806 (matrixLinearDef_1292 X) (matrixLinearDef_1292 X') := fun x y =>
    ⟨((val_fld_146 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((val_fld_146 _ r _ r).1 _ _).2.2 (((val_fld_146 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, matrix_linear_prop_of_prime_lem_26⟩ := matrix_linear_eq_zero_of_diff_lem Function.injective_id nil nil ad.2.1 (convex_measure_eventually_lem_94 sz (Nat.le_add_left N₀ N))
    (sp _ (matrix_linear_eq_of_matrix_lem_1150 s (Nat.le_add_right N N₀))) (sp _ (matrix_linear_eq_of_matrix_lem_1150 s (Nat.le_add_right N N₀)))
  simp only [inj_lt_lem_14, core_arithmetic_eq_lem_20430] at matrix_linear_prop_of_prime_lem_26
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb hT hT').1, par, (gb hT hT').2 ▸ (matrix_linear_prop_of_prime_lem_26 _ _).2
    ⟨_, _, (gb h.1 h'.1).2 ▸ ad.2.2, by simpa using neg_mem h.2, by simpa using neg_mem h'.2⟩⟩, z,
    fun U ⟨mU, hU⟩ W coreArithmeticDef_1512 core_arithmetic_le_lem_4580 => ⟨coreArithmeticDef_1512, ?_⟩⟩
  obtain ⟨A', A, hA, n', n⟩ := (matrix_linear_prop_of_prime_lem_26 _ _).1 ((gb mU coreArithmeticDef_1512).2 ▸ core_arithmetic_le_lem_4580.2.2)
  obtain ⟨X', x', rfl⟩ := val_exists_lem_86 E core_arithmetic_eq_lem_15176 mU n'
  obtain ⟨X, x, rfl⟩ := val_exists_lem_86 E core_arithmetic_eq_lem_15176 coreArithmeticDef_1512 n
  have := (fib X' ⟨x', by
    convert sub_mem (linear_recurrence_iff_lem_90 (combinatorics_graph_le_of_card_lem E le_sup_left) hU) (linear_recurrence_iff_lem_90 (combinatorics_graph_le_of_card_lem E le_sup_right) (add_mem n' h.2)) using 1
    abel⟩ X x ⟨(gb x' x).1, ad.2.1, (gb x' x).2 ▸ hA⟩).2
  convert add_mem (linear_recurrence_iff_lem_90 (artin_galois_le_lem_2424 E hu hT' le h') this) (linear_recurrence_iff_lem_90 le (add_mem n h'.2)) using 1
  abel
theorem combinatorics_graph_prop_lem_338 {𝔲 𝔳 : Sub r} (hu : PolynomialRingsNs2078 𝔲) (le : 𝔳 ≤ 𝔲) {N B : ℕ} (s : MatrixLinearNs1724 𝔳 N) {T T₁ : ArtinGaloisNs1088 (g + r)}
    (hT : T ∈ absDef_574 g r) (h : T₁ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔳) T) (i : IsCoreArithmeticExistsPred482 𝔲 B T₁) : IsCoreArithmeticExistsPred482 𝔲 (N + B) T := by
  obtain ⟨𝔫, matrix_linear_prop_lem_2132, sub, deriv_norm_integral_le_lem, sz⟩ := i
  have core_arithmetic_eq_lem_15176 : PolynomialRingsNs2078 𝔳 := fun S x => hu S (le x)
  obtain ⟨nil, sp⟩ := submodule_eq_lem_108 E (g := g) core_arithmetic_eq_lem_15176
  obtain ⟨𝔮, par, z, matrix_linear_prop_of_prime_lem_26⟩ := norm_ne_zero_of_deriv_inj_lem Function.injective_id nil matrix_linear_prop_lem_2132.2.1 (convex_measure_eventually_lem_94 sz (Nat.le_add_left B N))
    (sp _ (matrix_linear_eq_of_matrix_lem_1150 s (Nat.le_add_right N B)))
  simp only [inj_lt_lem_14, core_arithmetic_eq_lem_20430] at matrix_linear_prop_of_prime_lem_26
  have sqrtNormIntegralDef : subsetEqualIndicator g 𝔳 ≤ tensorLiouvilleDef_70 𝔲 T := (combinatorics_graph_le_of_card_lem E le).trans le_sup_right
  have ad : ∀ {𝔩 : Lie (g + r)} {X}, OptimalSubvarieties.ArtinGaloisNs1668 𝔩 X → ∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩, matrixLinearDef_1292 X * a - a * matrixLinearDef_1292 X ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 := fun x a y =>
    matrix_linear_mem_of_submodule_lem_40 (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) _ x.2.2 y
  refine ⟨𝔮, ⟨hT, par, fun A x => ?_⟩, fun X x => ⟨x.1, ?_⟩, fun x => deriv_norm_integral_le_lem fun X y => ⟨y.1, ?_⟩, z⟩
  · obtain ⟨a, y, n⟩ := (matrix_linear_prop_of_prime_lem_26 _).1 (submodule_le_lem_112 x)
    refine (matrix_linear_prop_of_prime_lem_26 _).2 ⟨_, ad matrix_linear_prop_lem_2132 a y, ?_⟩
    have b := matrix_linear_mem_of_submodule_matrix_lem_30 (matrix_linear_exists_lem_826 Function.injective_id nil matrix_linear_prop_lem_2132.2.1) a ((matrix_linear_iff_of_inj_lem_8 (inj_lt_lem_26 Function.injective_id)).2
      ⟨a, y, by rw [inj_lt_lem_14, core_arithmetic_eq_lem_20430]⟩) _ h.2
    convert add_mem (ad (((E.artin_galois_le_lem_818.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔳 core_arithmetic_eq_lem_15176).2.1 _ n) b using 1
    noncomm_ring
  · obtain ⟨a, y, n⟩ := (matrix_linear_prop_of_prime_lem_26 _).1 x.2
    obtain ⟨X₁, x₁, e⟩ := val_exists_lem_86 E core_arithmetic_eq_lem_15176 x.1 (A := matrixLinearDef_1292 T₁ + a) (by convert sub_mem n h.2 using 1; abel)
    have := (sub ⟨x₁, by simpa [e] using y⟩).2
    rw [e, add_sub_cancel_left, ← sup_eq_left.2 le] at this
    simpa using add_mem (linear_recurrence_iff_lem_90 (artin_galois_le_lem_2424 E hu hT sqrtNormIntegralDef h) this) (linear_recurrence_iff_lem_90 sqrtNormIntegralDef n)
  · have := (x ⟨y.1, (matrix_linear_prop_of_prime_lem_26 _).2 ⟨_, y.2, by simpa using h.2⟩⟩).2
    simpa using sub_mem this (linear_recurrence_iff_lem_90 (combinatorics_graph_le_of_card_lem E le) h.2)
theorem combinatorics_graph_mem_lem_276 {𝔲 : Sub r} {Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))} (hΓ : ∀ γ ∈ Γ, MatrixLinearNs1276 γ) {T T' T₁ T₁' : ArtinGaloisNs1088 (g + r)}
    (hT' : T' ∈ absDef_574 g r) (h : T₁ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T) (h' : T₁' ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T')
    (o : T₁' ∈ abelian_heights_le_lem_94 Γ (OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T₁)) : T' ∈ abelian_heights_le_lem_94 Γ (OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T) := by
  obtain ⟨γ, hγ, X, x, rfl⟩ := o
  obtain ⟨-, a, -, b⟩ := E.artin_galois_le_lem_818.2.2.2.2.2.1 g r _ ((E.artin_galois_le_lem_818.2.1 g r).2.2.1 γ (hΓ γ hγ)).1
  have : T' ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) (arithmeticAction γ.1 X) := ⟨hT', by simpa using neg_mem h'.2⟩
  rw [(E.fr.hL2 _).1, ← ((b _ _ (a 𝔲)).2.2 X x.1).2.2.1] at this
  obtain ⟨X', x', rfl⟩ := this
  exact ⟨γ, hγ, X', ⟨x'.1, by simpa using add_mem (add_mem x'.2 x.2) h.2⟩, ((E.fr.hL2 _).1 _ _).symm⟩
end
end OptimalSubvarieties.MatrixLinearNs1698
