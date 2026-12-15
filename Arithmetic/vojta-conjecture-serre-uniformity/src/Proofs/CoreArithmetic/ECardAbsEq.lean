module
public import Proofs.MatrixLinear.EAbsVariant
public import Proofs.CoreArithmetic.ECoreArithmeticEqPart20
public import Proofs.CoreArithmetic.EComputableAbsExists
public import Proofs.CombinatoricsGraph.EDetEq382
public import Proofs.CombinatoricsGraph.EMatrixDetZmod
public import Proofs.CoreArithmetic.ECoprimeZmod
import all Proofs.MatrixLinear.CorollariesMatrixLinearLePart3
import all Proofs.CoreArithmetic.CorollariesDiscrDetCard

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p} {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p}
  {m : CoreArithmeticNs30 p → Fin r → Fin r → matrixZmodPrimeDef p} {R : CoreArithmeticNs30 p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {W : Sub p} {i y : ℕ} {τ w : ℍ}

theorem card_abs_eq_zero_of_det_lem (X : matrixZmodDef_32 p) {K : ℝ} (h : #{A | A ∈ W ∧ A.det = X.det} ≤ K) :
    (#{z : SL(2, ZMod p) × SL(2, ZMod p) | z.1.1 * X * (z.2⁻¹).1 ∈ W} : ℝ) ≤
      Fintype.card SL(2, ZMod p) ^ 2 * (2 * K / p ^ 3 + if X = 0 then 1 else 0) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have K0 := (Nat.cast_nonneg _).trans h
  split_ifs with e
  · exact (Nat.cast_le.2 (card_le_univ _)).trans (le_of_eq_of_le (by rw [Fintype.card_prod, Nat.cast_mul, sq]) (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))))
  refine le_trans ?_ ((sum_le_card_nsmul {A | A ∈ W ∧ A.det = X.det} (fun A => (#{z : SL(2, ZMod p) × SL(2, ZMod p) |
    z.1.1 * X * (z.2⁻¹).1 = A} : ℝ)) _ fun A _ => (le_div_iff₀ (by positivity)).2 (convex_measure_eq_lem_120 e A).2).trans
    ((nsmul_eq_mul _ _).trans_le ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))))
  rw [← Nat.cast_sum, Nat.cast_le]
  refine le_trans (card_le_card fun z a => ?_) card_biUnion_le
  exact mem_biUnion.2 ⟨z.1.1 * X * (z.2⁻¹).1, mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2, by
    rw [det_mul, det_mul, z.1.2, (z.2⁻¹).2, one_mul, mul_one]⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

theorem matrix_le_of_zmod_lem (g u : SL(2, ZMod p)) : u.1 * abelian_heights_le_lem_94 ψ (g * u, 1) = abelian_heights_le_lem_94 ψ (g, 1) := by
  rw [abelian_heights_le_lem_94, abelian_heights_le_lem_94, CoreArithmeticNs30.matrix_linear_eq_lem_4176, CoreArithmeticNs30.matrix_linear_eq_lem_13380, ← Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, mul_inv_cancel_left]

variable (H : CoreArithmeticNs3226 (i, y) N₀ m₀ c F) (core_arithmetic_le_lem_1694 : 1 ≤ y) (hy : y ≤ p ^ (4 - i)) (hψ : ψ.ArtinGaloisNs846 (i, y))
include H core_arithmetic_le_lem_1694 hy hψ

omit H in
theorem prime_abs_le_lem_8 : 1 ≤ √y ∧ √y ≤ p := ⟨le_sqrt_of_sq_le (by exact_mod_cast core_arithmetic_le_lem_1694), sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by
  exact_mod_cast hy.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by rcases hψ.2 with a | a <;> have := a.1 <;> omega))⟩⟩

theorem card_zmod_le_lem_30 {k : ℕ} (hk : 1 ≤ k) {x : ℕ × ℕ × ℕ} (hx : x ∈ IsCoreArithmeticLtPred88 k) :
    ((24 * sumDef_384 c (abelian_heights_le_lem_94 ψ) !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℝ) ≤ 48 * N₀ * Fintype.card SL(2, ZMod p) ^ 2 *
      (4 / p ^ (4 - i) * exp (-(k : ℝ) / √y) + 4 * y / p ^ 4 * exp (-(k : ℝ) / (p * (p / √y))) + 2 * y / p ^ 3 *
        (if p ∣ k then exp (-(k : ℝ) / (p * (p / √y))) else 0) +
        2 * if p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 then exp (-(k : ℝ) / p ^ 2) else 0) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  obtain ⟨s1, s2⟩ := prime_abs_le_lem_8 core_arithmetic_le_lem_1694 hy hψ
  have z : zmodZmodDef p (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = 0 ↔ p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 := by
    simp [← Matrix.ext_iff, Fin.forall_fin_two, ZMod.natCast_eq_zero_iff]; tauto
  have d : (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate.det = k := by simp [← (mem_filter.1 hx).2.1, mul_comm]
  simp only [sumDef_384, ← z]
  generalize (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = X at d
  have r := fun z => det_le_lem_28 H ((matrix_linear_eq_lem_8302 hψ).1 z) (X := X) (by omega)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun z _ => (r z).1))]
  push_cast
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => (r z).2) (by norm_num)).trans ?_
  simp only [abelian_heights_le_lem_94, core_arithmetic_eq_of_zmod_lem_192, ← mul_sum, sum_exists_lem_40 (U := ψ), d, Int.cast_natCast]
  have c1 := card_abs_eq_zero_of_det_lem (zmodZmodDef p X) ((le_div_iff₀ (by positivity)).2 (finrank_det_le_of_zmod_lem _ (.inr (convex_measure_mem_lem_6 hψ).1)))
  have c2 := card_abs_eq_zero_of_det_lem (W := CoreArithmeticNs170 ψ) (zmodZmodDef p X) (K := p ^ (4 - i) * (2 / p + if p ∣ k then 1 else 0)) (by
    rw [← show finrank (ZMod p) (CoreArithmeticNs170 ψ) = 4 - i by rw [finrank_det_zmod_eq_lem ψ, hψ.1]]
    split_ifs with e
    · exact (finrank_det_le_of_zmod_lem_2 _ _).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
    · exact ((le_div_iff₀ (by positivity)).2 (finrank_det_le_of_zmod_lem _ (.inl (by
        rwa [AbelianHeightsNs304.H.det_zmod_eq_lem, d, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff])))).trans_eq (by ring))
  rw [hψ.1] at c1
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e1 : exp (-(2 * π / √y * k)) ≤ exp (-(k : ℝ) / √y) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have e2 : exp (-(2 * π * √y / p ^ 2 * k)) ≤ exp (-(k : ℝ) / (p * (p / √y))) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have matrix_linear_eq_lem_9940 : exp (-(k : ℝ) / √y) ≤ exp (-(k : ℝ) / p ^ 2) := exp_le_exp.2 (by field_simp; nlinarith)
  have matrix_linear_eq_lem_662 : y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y))) ≤ exp (-(k : ℝ) / p ^ 2) := (mul_le_of_le_one_left (exp_pos _).le
    (div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity))).trans (exp_le_exp.2 (by field_simp; linarith))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul e1 c1 (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul e2 c2 (by positivity) (by positivity)) (by positivity))) (by positivity))
    (by norm_num)).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (add_le_add_right (show (if zmodZmodDef p X = 0 then 1 else 0) *
      (exp (-(k : ℝ) / √y) + y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y)))) ≤ _ by split_ifs <;> linarith) _) (by positivity)))
  generalize exp (-(k : ℝ) / √y) = u
  generalize exp (-(k : ℝ) / (p * (p / √y))) = v
  rcases (hψ.2.imp And.left And.left : i = 3 ∨ i = 2) with rfl | rfl <;> split_ifs <;> field_simp <;> ring

theorem prod_le_lem (hp : 37 ≤ p) (h : ComplexAnalyticNs148 c m₀ N₀ (i, y) A r b β n m R) (hτ : AbelianHeightsNs112 τ) (hw : AbelianHeightsNs112 w) :
    log⁺ ‖∏ z, R (abelian_heights_le_lem_94 ψ z) τ w‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (10 ^ 10 * N₀ * log p ^ 3) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ log (p : ℝ) := by rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  obtain ⟨s1, s2⟩ := prime_abs_le_lem_8 core_arithmetic_le_lem_1694 hy hψ
  have O := matrix_linear_eq_lem_8302 hψ
  choose L₀ l₀ h_ne_zero_hyp_810 using fun z => norm_exists_lem_78 0 c N₀ (abelian_heights_le_lem_94 ψ z)
  choose L₁ l₁ hu₁ using fun z => norm_exists_lem_210 H hy (O.1 z)
  have q : ∀ {L : SL(2, ZMod p) × SL(2, ZMod p) → ℂ} {e : ℕ}, (∀ z, ‖L z‖ ≤ p ^ e) →
      log⁺ ‖∏ z, L z‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (e * log p) := fun a => by
    rw [norm_prod]
    exact (posLog_prod _ _).trans ((sum_le_card_nsmul _ _ _ fun z _ => posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) (a z)).trans_eq
      (by simp [posLog_pow, log_of_nat_eq_posLog, sq]))
  rw [h.prod_eq core_arithmetic_eq_lem_20694.1 H O h_ne_zero_hyp_810 hu₁ fun _ => H.zmod_eq_lem_818, norm_mul, norm_mul, norm_prod (Icc 1 m₀)]
  refine (posLog_mul.trans (add_le_add (posLog_mul.trans (add_le_add (q l₀) (q l₁))) ((posLog_prod _ _).trans (sum_le_sum fun k hk =>
    (congrArg _ (norm_prod _ _)).trans_le ((posLog_prod _ _).trans (sum_le_sum fun x hx => ((congrArg _ (norm_pow _ _)).trans
    (posLog_pow _ _)).trans_le (mul_le_mul_of_nonneg_right (card_zmod_le_lem_30 H core_arithmetic_le_lem_1694 hy hψ (mem_Icc.1 hk).1 hx) (sum_le_lem_304 x)))))))).trans ?_
  have mvpoly_poly_eq_lem_1986 : 1 ≤ p / √y := (one_le_div (by positivity)).2 s2
  have polynomial_rings_eq_lem_4406 : p / √y ≤ p := div_le_self (by positivity) s1
  have matrixLinearDef_900 : ∀ b : ℝ, 1 ≤ b → b ≤ p * p → 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) ≤ b ^ 2 * (6 * 10 ^ 6 * log p) := fun b u v => by
    have := log_le_log (by positivity) (show 2 * b ≤ p ^ 3 by nlinarith)
    rw [log_pow] at this
    push_cast at this
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg b)]
  have sumDef_200 : (0 : ℝ) < y := Nat.cast_pos.2 core_arithmetic_le_lem_1694
  have t1 := mul_le_mul_of_nonneg_left ((sum_le_lem_1202 hτ hw s1 m₀).trans ((matrixLinearDef_900 _ s1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right
    ((sq_sqrt sumDef_200.le).trans_le (show (y : ℝ) ≤ p ^ (4 - i) by exact_mod_cast hy)) (by positivity)))) (show 0 ≤ 4 / (p : ℝ) ^ (4 - i) by positivity)
  have t2 := mul_le_mul_of_nonneg_left ((sum_le_lem_1202 hτ hw (b := p * (p / √y)) (by nlinarith) m₀).trans (matrixLinearDef_900 _ (by nlinarith) (by gcongr)))
    (show 0 ≤ 4 * y / (p : ℝ) ^ 4 by positivity)
  have matrix_linear_le_lem_2088 := mul_le_mul_of_nonneg_left ((sum_eq_lem_334 hτ hw hL mvpoly_poly_eq_lem_1986 m₀).trans (mul_le_mul_of_nonneg_left (matrixLinearDef_900 _ mvpoly_poly_eq_lem_1986 (by nlinarith))
    (by positivity))) (show 0 ≤ 2 * y / (p : ℝ) ^ 3 by positivity)
  have t := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (t1.trans_eq (c := 24 * 10 ^ 6 * log p) (by field_simp; ring))
    (t2.trans_eq (c := 24 * 10 ^ 6 * log p) (by rw [mul_pow, div_pow, sq_sqrt sumDef_200.le]; field_simp; ring)))
    (matrix_linear_le_lem_2088.trans_eq (c := 72 * 10 ^ 6 * log p ^ 2) (by rw [div_pow, sq_sqrt sumDef_200.le]; field_simp; ring)))
    (mul_le_mul_of_nonneg_left (sum_ne_zero_lem (p := p) hτ hw m₀) two_pos.le))
    (show 0 ≤ 48 * N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 by positivity)
  refine (add_le_add_right (le_of_eq_of_le ?_ t) _).trans ?_
  · simp only [mul_sum (Icc 1 m₀), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp only [mul_zero, add_zero, sum_filter, mul_sum, ← sum_add_distrib] <;>
      exact sum_congr rfl fun x _ => by unfold computable_abs_exists_lem; split_ifs <;> ring
  · have g : (0 : ℝ) ≤ N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 := by positivity
    push_cast
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hL three_ne_zero) g, mul_le_mul_of_nonneg_left hL g,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show 2 ≤ 3 by omega)) g]

omit H core_arithmetic_le_lem_1694 hy in
theorem core_arithmetic_eq_lem_244 (h : ComplexAnalyticNs148 c m₀ N₀ (i, y) A r b β n m R) (τ : ℍ) :
    (IsBoundedAtImInfty fun z => R ψ τ z * ModularForm.discriminant z ^ (10 ^ 8 * N₀)) ∧
      IsBoundedAtImInfty fun z => R ψ z τ * ModularForm.discriminant z ^ (10 ^ 8 * N₀) := by
  have k := fun j => PolynomialRingsNs2194.discr_eq_lem (a := 10 ^ 8 * N₀) (h.expansion j) (h.pole.trans_eq (by ring))
  simp only [h.sum_eq_of_det_lem hψ, sum_mul]
  exact ⟨IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j') _).congr_left fun z => (mul_assoc _ _ _).symm,
    IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j) ((n : ℂ)⁻¹ * m ψ j j' * b j' τ)).congr_left fun z => by ring⟩

theorem size (hp : 37 ≤ p) (h : ComplexAnalyticNs148 c m₀ N₀ (i, y) A r b β n m R) (τ₁ τ₂ : ℍ) :
    log ‖R ψ τ₁ τ₂‖ ≤ 10 ^ 30 * N₀ * (log⁺ ‖discrMatrixDef τ₁‖ + log⁺ ‖discrMatrixDef τ₂‖ + log p ^ 3) := by
  have O := (matrix_linear_eq_lem_8302 hψ).1
  have hΔ : MDiff ModularForm.discriminant := CuspForm.discriminant.holo'
  obtain ⟨w, hw, h1⟩ := core_arithmetic_le_lem_60 hp (fun g => R (abelian_heights_le_lem_94 ψ (g, 1)) τ₁) _ (fun g => ⟨(core_arithmetic_prop_of_det_lem_6 h (O _) τ₁).2.mul (hΔ.pow _),
    (core_arithmetic_eq_lem_244 (O _) h τ₁).1⟩) fun g γ z => by
      have := (h.zmod_eq_lem_226 _ 1 γ τ₁ z (O (g * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ, 1))).1
      rwa [show γ.1.map ((↑) : ℤ → ZMod p) * abelian_heights_le_lem_94 ψ _ = _ from matrix_le_of_zmod_lem g (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)] at this
  obtain ⟨v, core_arithmetic_eq_lem_15176, h2⟩ := core_arithmetic_le_lem_60 hp (fun k z => ∏ g, R (abelian_heights_le_lem_94 ψ (g, k)) z w) (10 ^ 8 * N₀ * Fintype.card SL(2, ZMod p))
    (fun k => ⟨(prod_mem_lem_144 fun g _ => (core_arithmetic_prop_of_det_lem_6 h (O _) w).1).mul (hΔ.pow _),
      (IsBigO.finsetProd (s := univ) fun g _ => (core_arithmetic_eq_lem_244 (O (g, k)) h w).2).congr (fun z => by
        rw [prod_mul_distrib, prod_const, ← pow_mul, card_univ]) (by simp)⟩)
    fun k γ z => prod_congr rfl fun g _ => (h.zmod_eq_lem_226 _ γ 1 z w (O _)).2.trans (congrArg (R · z w) (CoreArithmeticNs30.matrix_linear_eq_lem_6282 _ _ _))
  have h3 := prod_le_lem H core_arithmetic_le_lem_1694 hy hψ hp h core_arithmetic_eq_lem_15176 hw
  rw [Fintype.prod_prod_type_right] at h3
  replace h1 := h1 τ₂
  replace h2 := h2 τ₁
  rw [show abelian_heights_le_lem_94 ψ (1, 1) = ψ by simp [abelian_heights_le_lem_94]] at h1
  have MatrixLinearNs1222 : (0 : ℝ) < Fintype.card SL(2, ZMod p) := Nat.cast_pos.2 Fintype.card_pos
  push_cast at h1 h2
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  refine (le_max_right 0 _).trans (le_of_mul_le_mul_left (show G * G * log⁺ _ ≤ _ from ?_) (mul_pos MatrixLinearNs1222 MatrixLinearNs1222))
  have g : (0 : ℝ) ≤ G * G * N₀ := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 MatrixLinearNs1222.le, mul_nonneg g (posLog_nonneg (x := ‖discrMatrixDef τ₁‖)),
    mul_nonneg g (posLog_nonneg (x := ‖discrMatrixDef τ₂‖)), mul_nonneg g (pow_nonneg (log_natCast_nonneg p) 3)]

omit H core_arithmetic_le_lem_1694 hy hψ in
theorem core_arithmetic_eq_lem_1528 (hI : AbelianHeightsNs304.ArtinGaloisHomogenizeNs) : SchemesCurvesNs854 := fun p _ i y hp core_arithmetic_le_lem_1694 hy => by
  obtain ⟨N, m₀, c, F, h0, h1, h2⟩ := hI p i y hp core_arithmetic_le_lem_1694 hy
  have H := matrix_linear_prop_lem_1012 h0 h1 h2
  have ht : (i, y) ≠ 0 := fun e => absurd (Prod.mk.inj e).2 (by omega)
  have E := core_arithmetic_eq_lem_1906 p _ _ _ c F hp ht H
  obtain ⟨r, b, β, n, m, R, h⟩ := matrix_linear_eq_lem_11690 p _ _ _ c F _ hp ht H (fun ψ a => Fin.forall_fin_two.2 ⟨core_arithmetic_le_of_zmod_lem_4 (E ψ a).2 H core_arithmetic_le_lem_1694 hy a,
    (E ψ a).1.trans_le (core_arithmetic_le_of_zmod_lem_4 (E _ a.matrix_linear_eventually_lem_2).2 H core_arithmetic_le_lem_1694 hy a.matrix_linear_eventually_lem_2)⟩) le_rfl
  exact ⟨N, _, r, b, β, n, m, R, h.toCore, fun U τ₁ τ₂ a => combinatorics_graph_le_of_sum_lem_16 H a core_arithmetic_le_lem_1694 hy τ₁ τ₂ _
    (h.analytic_order_sum_le_of_matrix_det_lem_4 core_arithmetic_eq_lem_25800 H a τ₁ τ₂) (h.sum_le_lem_1094 H hy (fun _ => H.zmod_eq_lem_818) a τ₁ τ₂),
    fun U τ₁ τ₂ a => size H core_arithmetic_le_lem_1694 hy a hp h τ₁ τ₂⟩

end AbelianHeightsNs304.E
