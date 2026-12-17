module
public import Proofs.Matrix.MatrixDetZmod13
public import Proofs.Matrix.MatrixDetZmodEq17
public import Proofs.Matrix.MatrixZmodPrime23
public import Proofs.Matrix.MatrixDetPrime2
public import Proofs.Matrix.MatrixDetRingHomEq16
public import Proofs.Matrix.MatrixDetZmod9
import all Proofs.Matrix.MatrixDetSubmoduleLe9
import all Proofs.Matrix.MatrixDetZmodEqZero4

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p} {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p}
  {m : AuxStruct7 p → Fin r → Fin r → aux_sym_540 p} {R : AuxStruct7 p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {W : Sub p} {i y : ℕ} {τ w : ℍ}

theorem zmod_card_eq_zero_of_det_lem (X : matrixZmodDef_42 p) {K : ℝ} (h : #{A | A ∈ W ∧ A.det = X.det} ≤ K) :
    (#{z : SL(2, ZMod p) × SL(2, ZMod p) | z.1.1 * X * (z.2⁻¹).1 ∈ W} : ℝ) ≤
      Fintype.card SL(2, ZMod p) ^ 2 * (2 * K / p ^ 3 + if X = 0 then 1 else 0) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have K0 := (Nat.cast_nonneg _).trans h
  split_ifs with e
  · exact (Nat.cast_le.2 (card_le_univ _)).trans (le_of_eq_of_le (by rw [Fintype.card_prod, Nat.cast_mul, sq]) (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))))
  refine le_trans ?_ ((sum_le_card_nsmul {A | A ∈ W ∧ A.det = X.det} (fun A => (#{z : SL(2, ZMod p) × SL(2, ZMod p) |
    z.1.1 * X * (z.2⁻¹).1 = A} : ℝ)) _ fun A _ => (le_div_iff₀ (by positivity)).2 (aux_sym_347 e A).2).trans
    ((nsmul_eq_mul _ _).trans_le ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))))
  rw [← Nat.cast_sum, Nat.cast_le]
  refine le_trans (card_le_card fun z a => ?_) card_biUnion_le
  exact mem_biUnion.2 ⟨z.1.1 * X * (z.2⁻¹).1, mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2, by
    rw [det_mul, det_mul, z.1.2, (z.2⁻¹).2, one_mul, mul_one]⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

theorem eq_of_zmod_lem_127 (g u : SL(2, ZMod p)) : u.1 * aux_sym_1032 ψ (g * u, 1) = aux_sym_1032 ψ (g, 1) := by
  rw [aux_sym_1032, aux_sym_1032, AuxStruct7.aux_eq_lem_4970, AuxStruct7.aux_eq_lem_15848, ← Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, mul_inv_cancel_left]

variable (H : AuxNs5506 (i, y) N₀ m₀ c F) (aux_sym_2778 : 1 ≤ y) (hy : y ≤ p ^ (4 - i)) (hψ : ψ.AuxStruct101 (i, y))
include H aux_sym_2778 hy hψ

omit H in
theorem aux_le_lem_6396 : 1 ≤ √y ∧ √y ≤ p := ⟨le_sqrt_of_sq_le (by exact_mod_cast aux_sym_2778), sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by
  exact_mod_cast hy.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by rcases hψ.2 with a | a <;> have := a.1 <;> omega))⟩⟩

theorem zmod_exp_le_lem_6 {k : ℕ} (hk : 1 ≤ k) {x : ℕ × ℕ × ℕ} (hx : x ∈ finsetDef_423 k) :
    ((24 * matrixSumDef_11 c (aux_sym_1032 ψ) !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℝ) ≤ 48 * N₀ * Fintype.card SL(2, ZMod p) ^ 2 *
      (4 / p ^ (4 - i) * exp (-(k : ℝ) / √y) + 4 * y / p ^ 4 * exp (-(k : ℝ) / (p * (p / √y))) + 2 * y / p ^ 3 *
        (if p ∣ k then exp (-(k : ℝ) / (p * (p / √y))) else 0) +
        2 * if p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 then exp (-(k : ℝ) / p ^ 2) else 0) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  obtain ⟨s1, s2⟩ := aux_le_lem_6396 aux_sym_2778 hy hψ
  have z : aux_sym_27 p (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = 0 ↔ p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 := by
    simp [← Matrix.ext_iff, Fin.forall_fin_two, ZMod.natCast_eq_zero_iff]; tauto
  have d : (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate.det = k := by simp [← (mem_filter.1 hx).2.1, mul_comm]
  simp only [matrixSumDef_11, ← z]
  generalize (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = X at d
  have r := fun z => det_le_lem_15 H ((aux_lem_19605 hψ).1 z) (X := X) (by omega)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun z _ => (r z).1))]
  push_cast
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => (r z).2) (by norm_num)).trans ?_
  simp only [aux_sym_1032, eq_of_zmod_lem_270, ← mul_sum, sum_lem_50 (U := ψ), d, Int.cast_natCast]
  have c1 := zmod_card_eq_zero_of_det_lem (aux_sym_27 p X) ((le_div_iff₀ (by positivity)).2 (det_finrank_le_lem _ (.inr (aux_lem_242 hψ).1)))
  have c2 := zmod_card_eq_zero_of_det_lem (W := AuxStruct26 ψ) (aux_sym_27 p X) (K := p ^ (4 - i) * (2 / p + if p ∣ k then 1 else 0)) (by
    rw [← show finrank (ZMod p) (AuxStruct26 ψ) = 4 - i by rw [finrank_zmod_eq_lem_3 ψ, hψ.1]]
    split_ifs with e
    · exact (det_finrank_le_lem_2 _ _).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
    · exact ((le_div_iff₀ (by positivity)).2 (det_finrank_le_lem _ (.inl (by
        rwa [AuxNs3512.H.aux_sym_615, d, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff])))).trans_eq (by ring))
  rw [hψ.1] at c1
  have aux_sym_5270 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e1 : exp (-(2 * π / √y * k)) ≤ exp (-(k : ℝ) / √y) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have e2 : exp (-(2 * π * √y / p ^ 2 * k)) ≤ exp (-(k : ℝ) / (p * (p / √y))) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have aux_sym_7858 : exp (-(k : ℝ) / √y) ≤ exp (-(k : ℝ) / p ^ 2) := exp_le_exp.2 (by field_simp; nlinarith)
  have aux_sym_755 : y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y))) ≤ exp (-(k : ℝ) / p ^ 2) := (mul_le_of_le_one_left (exp_pos _).le
    (div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity))).trans (exp_le_exp.2 (by field_simp; linarith))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul e1 c1 (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul e2 c2 (by positivity) (by positivity)) (by positivity))) (by positivity))
    (by norm_num)).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (add_le_add_right (show (if aux_sym_27 p X = 0 then 1 else 0) *
      (exp (-(k : ℝ) / √y) + y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y)))) ≤ _ by split_ifs <;> linarith) _) (by positivity)))
  generalize exp (-(k : ℝ) / √y) = u
  generalize exp (-(k : ℝ) / (p * (p / √y))) = v
  rcases (hψ.2.imp And.left And.left : i = 3 ∨ i = 2) with rfl | rfl <;> split_ifs <;> field_simp <;> ring

theorem aux_le_lem_9 (hp : 37 ≤ p) (h : AuxNs4997 c m₀ N₀ (i, y) A r b β n m R) (hτ : AuxNs1402 τ) (hw : AuxNs1402 w) :
    log⁺ ‖∏ z, R (aux_sym_1032 ψ z) τ w‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (10 ^ 10 * N₀ * log p ^ 3) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ log (p : ℝ) := by rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  obtain ⟨s1, s2⟩ := aux_le_lem_6396 aux_sym_2778 hy hψ
  have O := aux_lem_19605 hψ
  choose L₀ l₀ h_step_22970 using fun z => norm_le_lem_120 0 c N₀ (aux_sym_1032 ψ z)
  choose L₁ l₁ hu₁ using fun z => norm_le_lem_280 H hy (O.1 z)
  have q : ∀ {L : SL(2, ZMod p) × SL(2, ZMod p) → ℂ} {e : ℕ}, (∀ z, ‖L z‖ ≤ p ^ e) →
      log⁺ ‖∏ z, L z‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (e * log p) := fun a => by
    rw [norm_prod]
    exact (posLog_prod _ _).trans ((sum_le_card_nsmul _ _ _ fun z _ => posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) (a z)).trans_eq
      (by simp [posLog_pow, log_of_nat_eq_posLog, sq]))
  rw [h.prod_eq aux_lem_26786.1 H O h_step_22970 hu₁ fun _ => H.zmod_complex_lem_15, norm_mul, norm_mul, norm_prod (Icc 1 m₀)]
  refine (posLog_mul.trans (add_le_add (posLog_mul.trans (add_le_add (q l₀) (q l₁))) ((posLog_prod _ _).trans (sum_le_sum fun k hk =>
    (congrArg _ (norm_prod _ _)).trans_le ((posLog_prod _ _).trans (sum_le_sum fun x hx => ((congrArg _ (norm_pow _ _)).trans
    (posLog_pow _ _)).trans_le (mul_le_mul_of_nonneg_right (zmod_exp_le_lem_6 H aux_sym_2778 hy hψ (mem_Icc.1 hk).1 hx) (aux_le_lem_2091 x)))))))).trans ?_
  have aux_sym_8407 : 1 ≤ p / √y := (one_le_div (by positivity)).2 s2
  have aux_sym_6691 : p / √y ≤ p := div_le_self (by positivity) s1
  have aux_sym_6360 : ∀ b : ℝ, 1 ≤ b → b ≤ p * p → 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) ≤ b ^ 2 * (6 * 10 ^ 6 * log p) := fun b u v => by
    have := log_le_log (by positivity) (show 2 * b ≤ p ^ 3 by nlinarith)
    rw [log_pow] at this
    push_cast at this
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg b)]
  have aux_sym_3129 : (0 : ℝ) < y := Nat.cast_pos.2 aux_sym_2778
  have t1 := mul_le_mul_of_nonneg_left ((exp_log_le_lem_109 hτ hw s1 m₀).trans ((aux_sym_6360 _ s1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right
    ((sq_sqrt aux_sym_3129.le).trans_le (show (y : ℝ) ≤ p ^ (4 - i) by exact_mod_cast hy)) (by positivity)))) (show 0 ≤ 4 / (p : ℝ) ^ (4 - i) by positivity)
  have t2 := mul_le_mul_of_nonneg_left ((exp_log_le_lem_109 hτ hw (b := p * (p / √y)) (by nlinarith) m₀).trans (aux_sym_6360 _ (by nlinarith) (by gcongr)))
    (show 0 ≤ 4 * y / (p : ℝ) ^ 4 by positivity)
  have aux_sym_9222 := mul_le_mul_of_nonneg_left ((sum_lem_29 hτ hw hL aux_sym_8407 m₀).trans (mul_le_mul_of_nonneg_left (aux_sym_6360 _ aux_sym_8407 (by nlinarith))
    (by positivity))) (show 0 ≤ 2 * y / (p : ℝ) ^ 3 by positivity)
  have t := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (t1.trans_eq (c := 24 * 10 ^ 6 * log p) (by field_simp; ring))
    (t2.trans_eq (c := 24 * 10 ^ 6 * log p) (by rw [mul_pow, div_pow, sq_sqrt aux_sym_3129.le]; field_simp; ring)))
    (aux_sym_9222.trans_eq (c := 72 * 10 ^ 6 * log p ^ 2) (by rw [div_pow, sq_sqrt aux_sym_3129.le]; field_simp; ring)))
    (mul_le_mul_of_nonneg_left (aux_lem_480 (p := p) hτ hw m₀) two_pos.le))
    (show 0 ≤ 48 * N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 by positivity)
  refine (add_le_add_right (le_of_eq_of_le ?_ t) _).trans ?_
  · simp only [mul_sum (Icc 1 m₀), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp only [mul_zero, add_zero, sum_filter, mul_sum, ← sum_add_distrib] <;>
      exact sum_congr rfl fun x _ => by unfold aux_sym_111; split_ifs <;> ring
  · have g : (0 : ℝ) ≤ N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 := by positivity
    push_cast
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hL three_ne_zero) g, mul_le_mul_of_nonneg_left hL g,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show 2 ≤ 3 by omega)) g]

omit H aux_sym_2778 hy in
theorem aux_decl_379 (h : AuxNs4997 c m₀ N₀ (i, y) A r b β n m R) (τ : ℍ) :
    (IsBoundedAtImInfty fun z => R ψ τ z * ModularForm.discriminant z ^ (10 ^ 8 * N₀)) ∧
      IsBoundedAtImInfty fun z => R ψ z τ * ModularForm.discriminant z ^ (10 ^ 8 * N₀) := by
  have k := fun j => AuxNs6518.of_complex_lem_6 (a := 10 ^ 8 * N₀) (h.expansion j) (h.pole.trans_eq (by ring))
  simp only [h.complex_sum_eq_lem_20 hψ, sum_mul]
  exact ⟨IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j') _).congr_left fun z => (mul_assoc _ _ _).symm,
    IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j) ((n : ℂ)⁻¹ * m ψ j j' * b j' τ)).congr_left fun z => by ring⟩

theorem size (hp : 37 ≤ p) (h : AuxNs4997 c m₀ N₀ (i, y) A r b β n m R) (τ₁ τ₂ : ℍ) :
    log ‖R ψ τ₁ τ₂‖ ≤ 10 ^ 30 * N₀ * (log⁺ ‖aux_sym_10519 τ₁‖ + log⁺ ‖aux_sym_10519 τ₂‖ + log p ^ 3) := by
  have O := (aux_lem_19605 hψ).1
  have hΔ : MDiff ModularForm.discriminant := CuspForm.discriminant.holo'
  obtain ⟨w, hw, h1⟩ := aux_le_lem_51 hp (fun g => R (aux_sym_1032 ψ (g, 1)) τ₁) _ (fun g => ⟨(aux_lem_26293 h (O _) τ₁).2.mul (hΔ.pow _),
    (aux_decl_379 (O _) h τ₁).1⟩) fun g γ z => by
      have := (h.aux_sym_2144 _ 1 γ τ₁ z (O (g * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ, 1))).1
      rwa [show γ.1.map ((↑) : ℤ → ZMod p) * aux_sym_1032 ψ _ = _ from eq_of_zmod_lem_127 g (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)] at this
  obtain ⟨v, aux_sym_6589, h2⟩ := aux_le_lem_51 hp (fun k z => ∏ g, R (aux_sym_1032 ψ (g, k)) z w) (10 ^ 8 * N₀ * Fintype.card SL(2, ZMod p))
    (fun k => ⟨(prod_mem_of_complex_finset_lem_6 fun g _ => (aux_lem_26293 h (O _) w).1).mul (hΔ.pow _),
      (IsBigO.finsetProd (s := univ) fun g _ => (aux_decl_379 (O (g, k)) h w).2).congr (fun z => by
        rw [prod_mul_distrib, prod_const, ← pow_mul, card_univ]) (by simp)⟩)
    fun k γ z => prod_congr rfl fun g _ => (h.aux_sym_2144 _ γ 1 z w (O _)).2.trans (congrArg (R · z w) (AuxStruct7.aux_eq_lem_7372 _ _ _))
  have h3 := aux_le_lem_9 H aux_sym_2778 hy hψ hp h aux_sym_6589 hw
  rw [Fintype.prod_prod_type_right] at h3
  replace h1 := h1 τ₂
  replace h2 := h2 τ₁
  rw [show aux_sym_1032 ψ (1, 1) = ψ by simp [aux_sym_1032]] at h1
  have aux_sym_4746 : (0 : ℝ) < Fintype.card SL(2, ZMod p) := Nat.cast_pos.2 Fintype.card_pos
  push_cast at h1 h2
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  refine (le_max_right 0 _).trans (le_of_mul_le_mul_left (show G * G * log⁺ _ ≤ _ from ?_) (mul_pos aux_sym_4746 aux_sym_4746))
  have g : (0 : ℝ) ≤ G * G * N₀ := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 aux_sym_4746.le, mul_nonneg g (posLog_nonneg (x := ‖aux_sym_10519 τ₁‖)),
    mul_nonneg g (posLog_nonneg (x := ‖aux_sym_10519 τ₂‖)), mul_nonneg g (pow_nonneg (log_natCast_nonneg p) 3)]

omit H aux_sym_2778 hy hψ in
theorem aux_lem_2155 (hI : AuxNs3512.AuxNs6365) : AuxNs6016 := fun p _ i y hp aux_sym_2778 hy => by
  obtain ⟨N, m₀, c, F, h0, h1, h2⟩ := hI p i y hp aux_sym_2778 hy
  have H := aux_lem_13966 h0 h1 h2
  have ht : (i, y) ≠ 0 := fun e => absurd (Prod.mk.inj e).2 (by omega)
  have E := aux_lem_2623 p _ _ _ c F hp ht H
  obtain ⟨r, b, β, n, m, R, h⟩ := aux_sym_9221 p _ _ _ c F _ hp ht H (fun ψ a => Fin.forall_fin_two.2 ⟨le_of_zmod_lem_18 (E ψ a).2 H aux_sym_2778 hy a,
    (E ψ a).1.trans_le (le_of_zmod_lem_18 (E _ a.aux_decl_76).2 H aux_sym_2778 hy a.aux_decl_76)⟩) le_rfl
  exact ⟨N, _, r, b, β, n, m, R, h.toCore, fun U τ₁ τ₂ a => le_of_finset_sum_lem_17 H a aux_sym_2778 hy τ₁ τ₂ _
    (h.complex_sum_le_of_matrix_lem_7 aux_lem_33497 H a τ₁ τ₂) (h.finset_sum_le_lem_96 H hy (fun _ => H.zmod_complex_lem_15) a τ₁ τ₂),
    fun U τ₁ τ₂ a => size H aux_sym_2778 hy a hp h τ₁ τ₂⟩

end AuxNs3512.E
