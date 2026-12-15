import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLePart5

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville

private theorem core_arithmetic_eq_lem_1046 {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast matrix_eq_zero_lem_168]
  congr 1
  ring

private theorem exp_le_lem_154 {u : ℕ} (hu : 5 ≤ u) :
    ((2 ^ (u + 2) : ℕ) : ℝ) ≤ Real.exp u := by
  have hl := Real.log_two_lt_d9
  have h_ne_zero_hyp_608 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (5 : ℝ) ≤ u := by exact_mod_cast hu
  have hle : ((u + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
    push_cast
    nlinarith
  calc ((2 ^ (u + 2) : ℕ) : ℝ) = Real.exp (Real.log 2) ^ (u + 2) := by
        rw [Real.exp_log (by norm_num)]; push_cast; ring
    _ = Real.exp (((u + 2 : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp u := Real.exp_le_exp.2 hle

private theorem core_arithmetic_le_of_exp_lem_30 {u N x t q : ℝ} (hu : 100 ≤ u) (hN : 1 ≤ N)
    (h_le_hyp_1094 : N ≤ Real.exp u) (hx : 1 ≤ x) (hxu : x ≤ u) (hut : u ^ 20 ≤ t) (h2u : 2 * u ≤ t)
    (hxt : 2 + 11 * x * t ≤ t ^ 2)
    (polynomial_rings_eq_lem_1442 : 0 ≤ q) (hq : q ≤ 300 * Real.exp (-10 * t)) :
    √(Real.binEntropy q + q * (x * (11 * t))) ≤ 1 / (40 * u ^ 6 * N * x) := by
  have matrix_linear_exists_lem_1318 : 0 ≤ t := le_trans (by positivity) hut
  have hu0 : 0 < u := by linarith
  have he : Real.exp (-10 * t) ≤ 1 / 1000 := by
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    have h1 := Real.add_one_le_exp (10 * t)
    have hu2 : (100 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
    have : u ^ 2 ≤ u ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact inv_anti₀ (by norm_num) (by linarith)
  have polynomial_rings_eq_lem_774 : q ≤ 1 := by linarith
  have hs0 := Real.sqrt_nonneg q
  have hss := Real.mul_self_sqrt polynomial_rings_eq_lem_1442
  have hs1 : √q ≤ 1 := Real.sqrt_le_one.mpr polynomial_rings_eq_lem_774
  have hqs : q ≤ √q :=
    calc q = √q * √q := hss.symm
      _ ≤ √q * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = √q := mul_one _
  have artin_galois_ne_zero_lem_828 : Real.exp (-5 * t) ^ 2 = Real.exp (-10 * t) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hsq : √q ≤ 18 * Real.exp (-5 * t) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, artin_galois_ne_zero_lem_828]; linarith [Real.exp_pos (-10 * t)]⟩
  have hY : Real.binEntropy q + q * (x * (11 * t)) ≤ 18 * t ^ 2 * Real.exp (-5 * t) :=
    calc Real.binEntropy q + q * (x * (11 * t)) ≤ 2 * √q + √q * (x * (11 * t)) :=
          add_le_add (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.log_le_lem_1468 polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774)
            (mul_le_mul_of_nonneg_right hqs (by positivity))
      _ = √q * (2 + 11 * x * t) := by ring
      _ ≤ (18 * Real.exp (-5 * t)) * t ^ 2 := mul_le_mul hsq hxt (by positivity) (by positivity)
      _ = 18 * t ^ 2 * Real.exp (-5 * t) := by ring
  have hc : 40 * u ^ 6 * N * x ≤ 40 * u ^ 7 * Real.exp u :=
    calc 40 * u ^ 6 * N * x ≤ 40 * u ^ 6 * Real.exp u * u := by gcongr
      _ = 40 * u ^ 7 * Real.exp u := by ring
  have hu3 : (28800 : ℝ) ≤ u ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hu 3
    norm_num at this
    linarith
  have h_exp_le_hyp_34 : Real.exp u ^ 2 ≤ Real.exp t := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hT : 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ Real.exp (5 * t) :=
    calc 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ 18 * t ^ 2 * (40 * u ^ 7 * Real.exp u) ^ 2 := by
          gcongr
      _ = (28800 * u ^ 14) * t ^ 2 * Real.exp u ^ 2 := by ring
      _ ≤ (u ^ 3 * u ^ 14) * t ^ 2 * Real.exp t := by gcongr
      _ = u ^ 17 * t ^ 2 * Real.exp t := by ring
      _ ≤ t * t ^ 2 * Real.exp t := by
          gcongr
          exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hut
      _ = t ^ 3 * Real.exp t := by ring
      _ ≤ Real.exp t ^ 3 * Real.exp t := by gcongr
      _ ≤ Real.exp (5 * t) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hcpos : 0 < 40 * u ^ 6 * N * x := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, hY.trans ?_⟩
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  calc 18 * t ^ 2 * Real.exp (-5 * t) * (40 * u ^ 6 * N * x) ^ 2
      = 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 * Real.exp (-5 * t) := by ring
    _ ≤ Real.exp (5 * t) * Real.exp (-5 * t) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; norm_num

private theorem log_prime_le_of_exp_lem {d J t : ℝ} {U : ℕ} (hd : d ≤ Real.exp t) (hJ1 : 1 ≤ J)
    (matrix_eq_zero_lem_168 : J ≤ Real.exp t) (hU : (2 * U ^ 13 : ℝ) < Real.exp t) (ht : 100 ≤ t) :
    ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      d * J ^ 6 < 𝒬.card := by
  set e := Real.exp t with he
  have he1 : 1 ≤ e := Real.one_le_exp (by linarith)
  have he0 : 0 ≤ e := by linarith
  have hte : 1 + t ≤ e := by linarith [Real.add_one_le_exp t]
  have h_le_hyp_1706 : (361 : ℝ) ^ 2 ≤ e := by
    have : (361 : ℝ) ^ 2 ≤ t ^ 6 / 720 := by
      have := pow_le_pow_left₀ (by norm_num) ht 6
      linarith
    have core_arithmetic_eq_lem_23628 := Real.pow_div_factorial_le_exp (x := t) (by linarith) 6
    norm_num [Nat.factorial] at core_arithmetic_eq_lem_23628
    linarith
  refine ⟨Arithmetic2.E.primeDef_198 e, fun q hq => ?_, ?_⟩
  · obtain ⟨-, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := Arithmetic2.E.CombinatoricsGraphNs232.combinatorics_graph_le_of_prime_lem_24 he0 hq
    have h_eq_hyp_4850 : e ≤ e ^ 10 := le_self_pow₀ he1 (by norm_num)
    refine ⟨by exact_mod_cast hU.trans_le (h_eq_hyp_4850.trans polynomial_rings_eq_lem_774), ?_⟩
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    rw [Real.log_le_iff_le_exp polynomial_rings_eq_lem_1442]
    calc ((q : ℕ) : ℝ) ≤ 2 * e ^ 10 := norm_le_lem_540
      _ ≤ Real.exp 1 * Real.exp (10 * t) := by
          gcongr
          · linarith [Real.add_one_le_exp 1]
          · rw [he, ← Real.exp_nat_mul]; norm_num
      _ = Real.exp (1 + 10 * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (t ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  · rw [Arithmetic2.E.CombinatoricsGraphNs232.prime_card_abs_eq_lem]
    have hc := Arithmetic2.E.CombinatoricsGraphNs232.CombinatoricsGraphNs812.combinatorics_graph_le_lem_584 e h_le_hyp_1706
    have h_lt_hyp_1600 : 1 < e := by linarith
    calc d * J ^ 6 ≤ e * e ^ 6 := by
          gcongr
      _ = e ^ 7 := by ring
      _ < e ^ 9 := pow_lt_pow_right₀ h_lt_hyp_1600 (by norm_num)
      _ ≤ _ := hc

theorem core_arithmetic_eq_lem_1836 : IsCoreArithmeticEqPred536 := by
  intro hB A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨val_fld_4140, h_le_hyp_1962, -, ⟨h_step_hyp_14244, -, -⟩, -, h_step_hyp_62520, h_le_hyp_4226, matrix_linear_mem_lem_1702, hcard, h_step_hyp_24248, h_step_hyp_49172, hnt⟩ := hB hP
  obtain ⟨⟨hQ, hn, h_le_hyp_4534, h_le_hyp_2052, hUt⟩, -, -, ⟨h_step_hyp_27402, IsPolyCoeffNatDegLePred6⟩, ⟨-, -, -, log_height_finrank_log_le_lem_8⟩, -⟩ := hP.par
  have h_log_le_hyp_1168 := hP.matrix_linear_mem_of_mvpoly_poly_lem_134.log_le_lem_222
  obtain ⟨mvpoly_poly_eq_lem_1066, h_step_hyp_27876, mvpoly_poly_eq_lem_1774, h_step_hyp_61842, h_step_hyp_62068, -, h_step_hyp_46368, eη⟩ := hP.above.eq
  have hN := hP.num
  have h_le_hyp_14126 : (20 : ℝ) ≤ J := hP.matrix_linear_mem_of_mvpoly_poly_lem_134.combinatorics_graph_le_lem_480
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  set w : ℝ := J ^ (1 / 20 : ℝ)
  have deriv_coeff_nat_deg_le_lem_6 := core_arithmetic_eq_lem_1046 h_lt_hyp_1466
  have artin_galois_ne_zero_lem_586 : w ^ 20 = J := by rw [deriv_coeff_nat_deg_le_lem_6]; norm_num
  have e2 : J ^ (1 / 10 : ℝ) = w ^ 2 := by rw [deriv_coeff_nat_deg_le_lem_6]; norm_num
  have matrix_linear_eq_lem_662 : J ^ (1 / 5 : ℝ) = w ^ 4 := by rw [deriv_coeff_nat_deg_le_lem_6]; norm_num
  have matrix_linear_eq_lem_8308 : J ^ (1 / 4 : ℝ) = w ^ 5 := by rw [deriv_coeff_nat_deg_le_lem_6]; norm_num
  have h_step_hyp_16598 : J ^ (11 / 2 : ℝ) = w ^ 110 := by rw [deriv_coeff_nat_deg_le_lem_6]; norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hVU : V ≤ U := (Nat.le_mul_of_pos_left V (by positivity)).trans h_step_hyp_14244
  have h_le_hyp_166 : 100 ≤ U :=
    calc 100 ≤ Q := hQ
      _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := h_step_hyp_14244
  have hu : (100 : ℝ) ≤ U := by exact_mod_cast h_le_hyp_166
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hu0 : (0 : ℝ) < U := by linarith
  have core_arithmetic_eq_lem_15176 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have h_le_hyp_7926 : (8 : ℝ) ≤ V := by exact_mod_cast h_le_hyp_2052
  have h_le_hyp_8254 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) h_le_hyp_4534
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := h_step_hyp_14244
  have h_eq_hyp_2426 : (n : ℝ) ≤ U := by exact_mod_cast (show n ≤ U by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_le_hyp_7606 : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have hut : (U : ℝ) ≤ t := by simpa using h_le_hyp_7606 1 (by norm_num)
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := hu1.trans hut
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have val_fld_1682 : (1 : ℝ) ≤ S.lam := (one_le_pow₀ core_arithmetic_eq_lem_1284).trans val_fld_4140
  rw [e2] at h_le_hyp_1962
  rw [matrix_linear_eq_lem_662] at h_step_hyp_24248
  rw [matrix_linear_eq_lem_8308] at h_step_hyp_49172
  have h_step_hyp_57022 : t ≤ w := by
    have h_le_hyp_4540 : t ^ 2 ≤ w ^ 2 :=
      calc t ^ 2 ≤ t ^ 20 * t ^ 29 := by
            rw [← pow_add]; exact pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
        _ ≤ S.lam * t ^ 29 := by gcongr
        _ ≤ w ^ 2 := h_le_hyp_1962
    nlinarith only [h_le_hyp_4540, matrix_linear_exists_lem_1318, hw1]
  have h_log_height_eq_hyp_10 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ core_arithmetic_eq_lem_1284)).trans h_le_hyp_1962
  have huw : ∀ k ≤ 60, (U : ℝ) ^ k ≤ w := fun k hk => (h_le_hyp_7606 k hk).trans h_step_hyp_57022
  have hmul : ∀ (c : ℝ) (k : ℕ), c ≤ 100 → k < 60 → c * (U : ℝ) ^ k ≤ w := fun c k hc hk =>
    calc c * (U : ℝ) ^ k ≤ U * (U : ℝ) ^ k := by gcongr; linarith
      _ = (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := huw (k + 1) (by omega)
  have h_step_hyp_39012 : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → c ≤ 100 → k < 59 → c * (U : ℝ) ^ k * V ≤ w :=
    fun c k hc0 hc hk =>
    calc c * (U : ℝ) ^ k * V ≤ c * (U : ℝ) ^ k * U := by gcongr
      _ = c * (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := hmul c (k + 1) hc (by omega)
  have h_le_hyp_210 : J ≤ V * J := le_mul_of_one_le_left h_lt_hyp_1466 (by linarith)
  have h_le_hyp_14224 : (2000 : ℝ) ≤ t := by
    have := pow_le_pow_left₀ (by norm_num) hu 2
    linarith [h_le_hyp_7606 2 (by norm_num)]
  have h_exp_le_hyp_80 : (1000 : ℝ) ≤ Real.exp (10 * t) := by linarith [Real.add_one_le_exp (10 * t)]
  have h_eq_hyp_7422 := mul_le_mul_of_nonneg_right hnt matrix_linear_exists_lem_1318
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hNe : (((2 ^ (U + 2) : ℕ) : ℝ)) ≤ Real.exp U := exp_le_lem_154 (by omega)
  have hN1 : (1 : ℝ) ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine ⟨⟨h_le_hyp_166, hn, h_le_hyp_8254⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩,
    ⟨Real.exp_pos _, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, core_arithmetic_eq_lem_1284, ?_⟩, ⟨?_, IsPolyCoeffNatDegLePred6, ?_, ?_⟩, ?_⟩
  · change (U : ℝ) ^ 30 ≤ S.lam
    exact (h_le_hyp_7606 30 (by norm_num)).trans ((le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)).trans val_fld_4140)
  · change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ
    rw [h_step_hyp_62068, h_step_hyp_61842]
    linarith [hN.ackermannBound.1, hN.ackermannBound.2.1]
  · change S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [h_step_hyp_62068, h_step_hyp_61842]
    exact hN.ackermannBound.2.2.2
  · change U ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.CombinatoricsGraphNs470
    have hx : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) val_fld_1682
    have hc : (⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℝ) ≤ 2 * ((U : ℝ) ^ 9 * S.lam) := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (U : ℝ) ^ 9 * S.lam)]
    have h_le_hyp_12202 : 2 * (U : ℝ) ^ 24 ≤ t ^ 29 :=
      calc 2 * (U : ℝ) ^ 24 ≤ U * (U : ℝ) ^ 24 := by gcongr; linarith
        _ = (U : ℝ) ^ 25 := by ring
        _ ≤ t := h_le_hyp_7606 25 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
    have : (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.CombinatoricsGraphNs470 :=
      calc (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ (U : ℝ) ^ 15 * (2 * ((U : ℝ) ^ 9 * S.lam)) := by
            gcongr
        _ = 2 * (U : ℝ) ^ 24 * S.lam := by ring
        _ ≤ t ^ 29 * S.lam := by gcongr
        _ ≤ w ^ 2 := by linarith
        _ ≤ w ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
        _ ≤ S.CombinatoricsGraphNs470 := h_step_hyp_24248
    exact_mod_cast this
  · change (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.AbelianHeightsNs490
    rw [h_step_hyp_46368, hN.AbelianHeightsNs490, ← artin_galois_ne_zero_lem_586]
    have h_le_hyp_4630 := h_step_hyp_39012 1 17 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 17 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.mvpoly_poly_eq_lem_4 ≤ 1
    exact matrix_linear_mem_lem_1702.trans ((div_le_one (by linarith)).2 core_arithmetic_eq_lem_1284)
  · change 2 * U ^ 13 < S.pmin
    rw [h_step_hyp_27876]
    have hp := hN.pmin
    rw [← artin_galois_ne_zero_lem_586] at hp
    have : (2 * U ^ 13 : ℝ) < S₀.pmin :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ w := huw 14 (by norm_num)
        _ ≤ (w ^ 20) ^ 10 := by rw [← pow_mul]; exact le_self_pow₀ hw1 (by norm_num)
        _ ≤ S₀.pmin := hp
    exact_mod_cast this
  · change (U : ℝ) ^ 60 * (S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 3) ≤ V * J
    rw [mvpoly_poly_eq_lem_1066]
    have h_le_hyp_4054 := h_le_hyp_7606 60 le_rfl
    refine le_trans ?_ h_le_hyp_210
    calc (U : ℝ) ^ 60 * (2000 * (S.CombinatoricsGraphNs470 : ℝ) ^ 3) = ((U : ℝ) ^ 60 * 2000) * (S.CombinatoricsGraphNs470 : ℝ) ^ 3 := by ring
      _ ≤ (t * t) * (w ^ 5) ^ 3 := by gcongr
      _ ≤ (w * w) * (w ^ 5) ^ 3 := by gcongr
      _ = w ^ 17 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := artin_galois_ne_zero_lem_586
  · change (U : ℝ) ^ 15 * S.coreArithmeticDef_1400 ≤ J ^ (11 / 2 : ℝ)
    rw [h_step_hyp_16598]
    have hl' : S.coreArithmeticDef_1400 ≤ 24 * (w ^ 20) ^ 5 := by rw [artin_galois_ne_zero_lem_586]; exact h_le_hyp_4226
    have h_le_hyp_12202 := hmul 24 15 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 15 * S.coreArithmeticDef_1400 ≤ (U : ℝ) ^ 15 * (24 * (w ^ 20) ^ 5) := by gcongr
      _ = (24 * (U : ℝ) ^ 15) * w ^ 100 := by ring
      _ ≤ w * w ^ 100 := by gcongr
      _ = w ^ 101 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change 40 * S.CombinatoricsGraphNs470 * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * J))) / S.η ≤ J ^ (11 / 2 : ℝ)
    rw [eη, hN.η, inv_pow, div_inv_eq_mul, h_step_hyp_16598, ← artin_galois_ne_zero_lem_586]
    have h_eq_hyp_5498 := h_step_hyp_39012 40 15 (by norm_num) (by norm_num) (by norm_num)
    calc 40 * S.CombinatoricsGraphNs470 * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))) * (w ^ 20) ^ 2
        = (40 * (U : ℝ) ^ 15 * V) * S.CombinatoricsGraphNs470 * (S.lam : ℝ) ^ 2 * w ^ 60 := by ring
      _ ≤ w * w ^ 5 * (w ^ 2) ^ 2 * w ^ 60 := by gcongr
      _ = w ^ 70 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 15 * (V * J) ^ 2 ≤ J ^ (11 / 2 : ℝ)
    rw [h_step_hyp_16598, ← artin_galois_ne_zero_lem_586]
    have h_norm_lt_hyp_10 := h_step_hyp_39012 1 15 (by norm_num) (by norm_num) (by norm_num)
    have hV2 : (V : ℝ) ^ 2 ≤ (U : ℝ) * V := by rw [sq]; gcongr
    calc (U : ℝ) ^ 15 * (V * w ^ 20) ^ 2 = (U : ℝ) ^ 15 * V ^ 2 * (w ^ 20) ^ 2 := by ring
      _ ≤ (U : ℝ) ^ 15 * (U * V) * (w ^ 20) ^ 2 := by gcongr
      _ = (1 * (U : ℝ) ^ 16 * V) * (w ^ 20) ^ 2 := by ring
      _ ≤ w * (w ^ 20) ^ 2 := by gcongr; exact h_step_hyp_39012 1 16 (by norm_num) (by norm_num) (by norm_num)
      _ = w ^ 41 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 2 * J ^ (11 / 2 : ℝ) < S.card
    rw [h_step_hyp_16598]
    have hc' : (w ^ 20) ^ 8 ≤ S.card := by rw [artin_galois_ne_zero_lem_586]; exact hcard
    calc (U : ℝ) ^ 2 * w ^ 110 < (U : ℝ) ^ 3 * w ^ 110 :=
          mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by linarith) (by norm_num)) (by positivity)
      _ ≤ w * w ^ 110 := by gcongr; exact huw 3 (by norm_num)
      _ = w ^ 111 := by ring
      _ ≤ w ^ 160 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 8 := by ring
      _ ≤ S.card := hc'
  · change Real.exp (-10 * t) ≤ 1 / 1000
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h_exp_le_hyp_80
  · change (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * S.artinGaloisDef_1300 - t ^ 2) ≤
      Real.exp (-10 * t)
    rw [mvpoly_poly_eq_lem_1774, hN.artinGaloisDef_1300]
    have h_inj_hyp_258 : n * (11 * t) - t ^ 2 ≤ -20 * t := by linarith
    have hA : (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ Real.exp (10 * t) :=
      calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ t * Real.exp U := by
            gcongr; exact h_le_hyp_7606 20 (by norm_num)
        _ ≤ Real.exp t * Real.exp t := by
            gcongr
        _ = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (10 * t) := Real.exp_le_exp.2 (by linarith)
    calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * (11 * t) - t ^ 2)
        ≤ Real.exp (10 * t) * Real.exp (-20 * t) := by gcongr
      _ = Real.exp (-10 * t) := by rw [← Real.exp_add]; ring_nf
  · change 0 ≤ S.artinGaloisDef_1300
    rw [mvpoly_poly_eq_lem_1774, hN.artinGaloisDef_1300]
    linarith
  · change 1 ≤ 2 ^ (U + 2)
    exact Nat.one_le_two_pow
  · change ∀ q, 0 ≤ q → q ≤ 300 * Real.exp (-10 * t) →
      (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) * S.coreArithmeticDef_620 q ≤ (S.lam : ℝ) / (U : ℝ) ^ 5 / 10
    intro q polynomial_rings_eq_lem_1442 hq
    have hxt : 2 + 11 * (n : ℝ) * t ≤ t ^ 2 := by linarith
    have h2u : 2 * (U : ℝ) ≤ t := by
      have := mul_le_mul_of_nonneg_right hu hu0.le
      linarith [h_le_hyp_7606 2 (by norm_num)]
    have hs := core_arithmetic_le_of_exp_lem_30 hu hN1 hNe hn1 h_eq_hyp_2426 (h_le_hyp_7606 20 (by norm_num)) h2u hxt polynomial_rings_eq_lem_1442 hq
    rw [← hN.artinGaloisDef_1300, ← mvpoly_poly_eq_lem_1774] at hs
    have hc0 : (0 : ℝ) < 40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n := by positivity
    unfold CoreArithmeticNs106.coreArithmeticDef_620
    calc (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * √(Real.binEntropy q + q * (n * S.artinGaloisDef_1300)))
        ≤ (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * (1 / (40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n))) := by
          gcongr
      _ = (S.lam : ℝ) / (U : ℝ) ^ 5 / 10 := by
          field_simp
          ring
  · change (U : ℝ) ^ 36 * (t + t ^ 2) ≤ V * J
    refine le_trans ?_ h_le_hyp_210
    have h_eq_hyp_8478 := hmul 2 36 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 36 * (t + t ^ 2) ≤ (U : ℝ) ^ 36 * (t ^ 2 + t ^ 2) := by
          gcongr
          exact le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
      _ = (2 * (U : ℝ) ^ 36) * t ^ 2 := by ring
      _ ≤ w * w ^ 2 := by gcongr
      _ = w ^ 3 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := artin_galois_ne_zero_lem_586
  · change finrankLogDef_16 A.F ≤ V * J
    refine le_trans ?_ h_le_hyp_210
    have h_eq_hyp_4292 : 0 ≤ coreArithmeticDef_722 A.F n := by unfold coreArithmeticDef_722; positivity
    have hdiff := hP.par.size.2.1
    have h_step_hyp_9322 : (1 : ℝ) ≤ (Q : ℝ) ^ 100 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Q))
    rcases le_or_gt 0 (finrankLogDef_16 A.F) with h0 | h0
    · calc finrankLogDef_16 A.F ≤ (Q : ℝ) ^ 100 * finrankLogDef_16 A.F := le_mul_of_one_le_left h0 h_step_hyp_9322
        _ ≤ (Q : ℝ) ^ 100 * (logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n) := by
            gcongr
            linarith
        _ ≤ J := log_height_finrank_log_le_lem_8
    · linarith
  · change (U : ℝ) ≤ t ^ 2
    exact hut.trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
  · change PrimeCoprimeStruct A S.c₀
    rw [mvpoly_poly_eq_lem_1066]
    exact hP.core_arithmetic_eq_lem_20108
  · change (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.AbelianHeightsNs490
    rw [h_step_hyp_46368, hN.AbelianHeightsNs490, ← artin_galois_ne_zero_lem_586]
    have h_le_hyp_14014 := h_step_hyp_39012 1 51 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 51 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.η ≤ 1
    rw [eη, hN.η, inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · change ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      A.dim * J ^ (11 / 2 : ℝ) < 𝒬.card
    have h_step_hyp_48280 : J ≤ Real.exp t := (Real.log_le_iff_le_exp (by linarith)).1 h_log_le_hyp_1168
    have hdU : A.dim ≤ (2 : ℝ) ^ U := by
      have hd := Nat.le_pow_clog (by norm_num : 1 < 2) (Module.finrank ℚ A.F)
      have hc : Nat.clog 2 (Module.finrank ℚ A.F) ≤ U := by
        have := h_step_hyp_27402
        unfold zmod_eq_of_measurable_lem at this
        omega
      unfold ConvexMeasureReductionNs.dim
      exact_mod_cast hd.trans (Nat.pow_le_pow_right (by norm_num) hc)
    have hde : A.dim ≤ Real.exp t :=
      calc A.dim ≤ (2 : ℝ) ^ U := hdU
        _ ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by
            push_cast
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Real.exp U := hNe
        _ ≤ Real.exp t := Real.exp_le_exp.2 hut
    have h_mem_hyp_2146 : (2 * U ^ 13 : ℝ) < Real.exp t :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ t := h_le_hyp_7606 14 (by norm_num)
        _ < Real.exp t := by linarith [Real.add_one_le_exp t]
    obtain ⟨𝒬, val_fld_2712, h_step_hyp_58106⟩ := log_prime_le_of_exp_lem hde (by linarith) h_step_hyp_48280 h_mem_hyp_2146 (by linarith)
    refine ⟨𝒬, val_fld_2712, lt_of_le_of_lt ?_ h_step_hyp_58106⟩
    have h0 : 0 ≤ A.dim := by linarith [A.finrank_le_lem_336]
    gcongr
    rw [h_step_hyp_16598, ← artin_galois_ne_zero_lem_586, ← pow_mul]
    exact pow_le_pow_right₀ hw1 (by norm_num)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
