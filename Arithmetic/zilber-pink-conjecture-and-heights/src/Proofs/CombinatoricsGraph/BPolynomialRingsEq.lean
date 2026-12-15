import Proofs.CombinatoricsGraph.BWittSubspaceNs754
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.BCoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix PolynomialRingsNs280 K
open PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {D : PolynomialRingsNs280} {p N : ℕ} {a b t t' κ γ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} [Fact p.Prime] {C : D.LinearRecurrenceNs6}
variable {e : ConvexMeasureNs1330 D C p} {P Q P' Q' : ArtinGaloisNs1088 e}
namespace WittSubspaceNs754
variable (k : WittSubspaceNs754 e)
include k
end WittSubspaceNs754
variable (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : IsPolyDetAbsExistsPred) (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) (red : IsCoreArithmeticExistsPred260) (core_arithmetic_eq_lem_4600 : IsCoreArithmeticExistsPred286)
include matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 artin_galois_exists_lem_806 red core_arithmetic_eq_lem_4600
abbrev polynomial_rings_eq_lem_4284 (r n N₀ n₀ : ℕ) : ℕ := r + ((3 * n₀ ^ 2) ^ (n * n)).factorial * r + ((2 + n₀ ^ 2) * n * n + (3 * n₀ ^ 2 * n * n + (2 * n * n + N₀)))
theorem prime_exists_lem_42 (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (g : CoreArithmeticNs3436 D C) (s : Top.IsMvpolyPolyMvpolyExistsPred18 D) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 C).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 g))) (PureShimuraBounds.Y.convex_measure_le_lem_54 12) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∃ F ≤ c, ∀ (p : ℕ) [Fact p.Prime] (e : ConvexMeasureNs1330 D C p),
    e.toCoreArithmeticNs3436 = g → c < p → ∀ n₀ M N, PolynomialRingsNs1770 e n₀ M N ((M * N * p) ^ polynomial_rings_eq_lem_4284 (C.r 3) D.n F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, core_arithmetic_eq_lem_4600⟩ := core_arithmetic_eq_lem_4600 D C g s
  obtain ⟨N₀, -, primeDef_258⟩ := core_arithmetic_mem_lem_672 artin_galois_exists_lem_268 combinatoricsGraphDef_234 g
  refine ⟨c₁ + c₂ + 3 + N₀, N₀, by omega, fun p _ e eg l n₀ M N γ θ ι S P a lv card convexMeasureDef_216 h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  unfold polynomial_rings_eq_lem_4284 at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := red p e eg (by omega)
  replace core_arithmetic_eq_lem_4600 := core_arithmetic_eq_lem_4600 p e eg (by omega) 1
  rw [pow_one] at core_arithmetic_eq_lem_4600
  have k : WittSubspaceNs754 e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (matrix_linear_le_lem_238 _ _ _ _ a).2.2.1,
    fun a => (core_arithmetic_eq_lem_4600 _).1 _ _ _ a, fun a b => (((core_arithmetic_eq_lem_4600 _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := matrix_eq_lem_888 p
  obtain ⟨-, cl, polynomial_rings_eq_lem_148⟩ := primeDef_258 p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have MatrixLinearNs996 := (h i₀ m₀).2.2.2.2.1
  have h_eq_hyp_9554 := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ MatrixLinearNs806 D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ MatrixLinearNs806 D p, (a i)⁻¹ * t * a i ∈ MatrixLinearNs806 D p := fun i t m => core_arithmetic_mem_lem_1212 (core_arithmetic_mem_lem_1212 (core_arithmetic_mem_lem_938 h3 (ga i)).2 m) (ga i)
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 polynomial_rings_eq_lem_2634 using fun i : S => k.norm (ga i) convexMeasureDef_216 (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 using fun i : S => k.finrank_abs_zmod_ne_zero_lem (core_arithmetic_exists_lem_182 i) (matrix_linear_ne_zero_lem_334 i) (gc i _ h_eq_hyp_9554) (core_arithmetic_exists_lem_1208 i) (core_arithmetic_mem_lem_598 h3 (gc i _ h_eq_hyp_9554) fun j => by
    rw [core_arithmetic_eq_lem_21700 (core_arithmetic_mem_lem_406 h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at core_arithmetic_le_lem_5916
  obtain ⟨R, ArtinGaloisNs1956, ArtinGaloisNs2232⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have linear_recurrence_eq_lem_96 : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ linear_recurrence_eq_lem_96 (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ linear_recurrence_eq_lem_96 (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ matrix_linear_exists_lem_1216 D p 3, PolynomialRingsNs6 (Q i) ((Q j).core_arithmetic_eq_lem_134 κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, ArtinGaloisNs2232 _ (core_arithmetic_le_lem_5916 i j)⟩), fun i j c => k.combinatorics_graph_exists_lem_348 (matrix_linear_ne_zero_lem_334 i) (matrix_linear_ne_zero_lem_334 j) ((e.prod_mem_of_submodule_lem_12.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (artin_galois_eq_lem_202 _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [core_arithmetic_le_lem_5742] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos MatrixLinearNs996 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨h_eq_hyp_3782, hκ⟩ := IsSubmoduleIffPred D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨h_step_hyp_18350, hγ⟩ := IsSubmoduleIffPred D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨h_coeff_hyp_84, hθ⟩ := IsSubmoduleIffPred D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, h_eq_hyp_3782 (κ i),
      h_step_hyp_18350 ((n₀ : PolynomialRingsNs402 p) • ((a i)⁻¹ * γ * a i)), h_coeff_hyp_84 ((N : PolynomialRingsNs402 p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have LinearRecurrenceNs110 := Nat.le_of_dvd lv.1 lv.2.1
    have abelianHeightsDef_260 : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 MatrixLinearNs996)
    have complexAnalyticDef_38 : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have complexAnalyticDef_128 := (Nat.mul_le_mul_right (N ^ 2) LinearRecurrenceNs110).trans complexAnalyticDef_38
    have complexAnalyticDef_66 := ArtinGaloisNs1956.trans (Nat.pow_le_pow_left abelianHeightsDef_260 f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66
    refine lt_of_le_of_lt ?_ card
    have h_le_hyp_11112 : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have mvpolyPolyDef_388 := (Nat.mul_le_mul complexAnalyticDef_38 (h_le_hyp_11112 (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have core_arithmetic_eq_lem_9966 := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (h_le_hyp_11112 _) (Nat.pow_le_pow_left complexAnalyticDef_66 _)) (Nat.mul_le_mul (core_arithmetic_eq_lem_9966 _ _ mvpolyPolyDef_388) (Nat.mul_le_mul
      (core_arithmetic_eq_lem_9966 _ _ (h_le_hyp_11112 _)) (Nat.mul_le_mul (core_arithmetic_eq_lem_9966 _ _ complexAnalyticDef_128) (h_le_hyp_11112 _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := E
  have v := norm_le_lem_928 h3 (matrix_linear_mem_lem_2758 (one_dvd _) (linear_recurrence_eq_lem_486 i)) (matrix_linear_mem_lem_2758 (one_dvd _) (linear_recurrence_eq_lem_486 j)) (hκ _ _ (core_arithmetic_iff_lem_468.2 fun _ => core_arithmetic_mem_lem_518 (linear_recurrence_eq_lem_486 i))
    (core_arithmetic_iff_lem_468.2 fun _ => core_arithmetic_mem_lem_518 (linear_recurrence_eq_lem_486 j)) e2)
  have r := k.hk (core_arithmetic_mem_lem_938 h3 (linear_recurrence_eq_lem_486 j).1).2 (k.trans (k.symm (linear_recurrence_eq_lem_500 i)) (e1 ▸ linear_recurrence_eq_lem_500 j))
  rw [core_arithmetic_eq_lem_19172, core_arithmetic_eq_lem_19172, core_arithmetic_mem_lem_406 h3 (linear_recurrence_eq_lem_486 j).1, core_arithmetic_eq_lem_14808] at r
  have v' := matrix_linear_mem_lem_2758 ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := matrix_exists_lem_78 h3 (core_arithmetic_exists_lem_182 i)
  obtain ⟨B, fb, -⟩ := matrix_exists_lem_78 h3 (core_arithmetic_exists_lem_182 j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, core_arithmetic_le_lem_3474⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, matrix_linear_mem_lem_2758 ((dvd_mul_right _ _).mul_right _) v, ?_, k.abs_le_of_sum_lem (ga i) (ga j) (k.matrix_linear_mem_lem_14 (gc i _ h_eq_hyp_9554)
    (gc j _ h_eq_hyp_9554) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 matrix_linear_eq_lem_9940.symm) (matrix_linear_mem_lem_2758 (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (core_arithmetic_exists_lem_1208 i _ fa) (core_arithmetic_exists_lem_1208 j _ fb)
    (k.combinatorics_graph_exists_lem_214 r (fa.core_arithmetic_eq_lem_134 _) fb)), k.abs_le_of_sum_lem (ga i) (ga j) (k.matrix_linear_mem_lem_14 (gc i _ convexMeasureDef_216) (gc j _ convexMeasureDef_216) d2 core_arithmetic_le_lem_3474 (hθ _ _ core_arithmetic_le_lem_3474.2.2.1 d2.2.2.1 matrix_linear_eq_lem_662.symm) v' r
    (polynomial_rings_eq_lem_2634 i) (polynomial_rings_eq_lem_2634 j) r), ?_⟩
  · have := polynomial_rings_eq_lem_148 _ _ (core_arithmetic_eq_lem_15986 h3 (core_arithmetic_mem_lem_1212 (ga i) (linear_recurrence_eq_lem_486 i).1)) (core_arithmetic_eq_lem_15986 h3 (core_arithmetic_mem_lem_1212 (ga j) (linear_recurrence_eq_lem_486 j).1)) matrix_linear_eq_lem_8308
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (det_iff_lem_10 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 (artin_galois_exists_lem_806 D _ s g.matrix_linear_mem_of_mvpoly_poly_lem_134).1 e q).2 ⟨core_arithmetic_mem_lem_1212 (core_arithmetic_mem_lem_1212 (ga i) v.1) (core_arithmetic_mem_lem_938 h3 (ga j)).2, this⟩
  · have := k.hk (core_arithmetic_mem_lem_938 h3 (ga j)).2 (artin_galois_eq_of_prime_lem_52 ((witt_subspace_eq_lem_336 i).core_arithmetic_eq_lem_134 _) (witt_subspace_eq_lem_336 j) r)
    rwa [core_arithmetic_eq_lem_19172 (P j), core_arithmetic_mem_lem_406 h3 (ga j), core_arithmetic_eq_lem_14808, core_arithmetic_eq_lem_19172 (P i), core_arithmetic_eq_lem_19172] at this
theorem combinatorics_graph_eq_lem_5570 : IsCardExistsPred46 := fun D C g s => let (.intro (b := _) c ⟨_, _, h⟩) := prime_exists_lem_42 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 artin_galois_exists_lem_806 red core_arithmetic_eq_lem_4600 D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem combinatorics_graph_eq_lem_2570 (n₀ : ℕ) : CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 13)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs3798 n₀) fun {_ _ p _} e c => ∀ M N, PolynomialRingsNs1770 e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let (.intro (b := _) c ⟨F, hF, h⟩) := prime_exists_lem_42 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 artin_galois_exists_lem_806 red core_arithmetic_eq_lem_4600 D C g s
  have := PureShimuraBounds.Y.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 hF
  ⟨c + 1 + polynomial_rings_eq_lem_4284 (C.r 3) D.n F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) combinatorics_graph_prop_lem_2.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem combinatorics_graph_eq_lem_5160 : IsCardExistsPred70 := fun D C g s => (combinatorics_graph_eq_lem_2570 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 artin_galois_exists_lem_806 red core_arithmetic_eq_lem_4600 1 D C g s).core_arithmetic_eq_lem_240 fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, core_arithmetic_eq_lem_10684 v, w⟩⟩
end PureShimura.CoreArithmeticNs1734.B
