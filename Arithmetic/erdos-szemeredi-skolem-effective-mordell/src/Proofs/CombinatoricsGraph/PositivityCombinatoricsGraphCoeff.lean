import Proofs.CoreArithmetic.PositivityComputableCoreArithmetic1546
import Proofs.ArtinGalois.PositivityArtinGaloisFinrank
import Proofs.WittSubspace.Subspace2InfPlaceBij
import Proofs.WittSubspace.Subspace2NormLe796
import Proofs.WittSubspace.Subspace2WittSubspaceEqPart6

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem combinatorics_graph_prop_of_coeff_nat_deg_lem_8 {K : Type} [Field K] {k B : ℕ} (P : K[X])
    (IsPolyCoeffNatDegLePred6 : P.natDegree ≤ k) (hP : ∀ j, IsNormLePred10 ((B : ℝ) + 1) (P.coeff j)) (m : ℕ) :
    IsNormLePred10 ((k + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k) (P.eval (m : K)) := by
  have hsum : P.eval (m : K) = ∑ j ∈ Finset.range (k + 1), P.coeff j * (m : K) ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6) _
  refine ⟨?_, fun σ => ?_⟩
  · rw [hsum]
    exact IsIntegral.sum _ fun j _ => (hP j).1.mul ((isIntegral_natCast m).pow j)
  · rw [hsum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h_abs_hyp_36 : ∀ j ∈ Finset.range (k + 1),
        ‖σ (P.coeff j * (m : K) ^ j)‖ ≤ ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k := by
      intro j hj
      rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      have h2 : (m : ℝ) ^ j ≤ ((m : ℝ) + 1) ^ k :=
        (pow_le_pow_left₀ hm0 (by linarith) j).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      exact mul_le_mul ((hP j).2 σ) h2 (by positivity) (by positivity)
    refine (Finset.sum_le_sum h_abs_hyp_36).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

theorem finrank_norm_le_lem_6 {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {X : ℝ} {x : K} (hX : 1 ≤ X) (hx : IsNormLePred10 X x) (hx0 : x ≠ 0) :
    (X ^ Module.finrank ℚ K)⁻¹ ≤ ‖σ x‖ := by
  have hL := witt_subspace_eq_lem_2784 K σ x hx0
  have hH : formHeight ![x] ≤ Real.log X :=
    witt_subspace_eq_lem_1016 K 1 X ![x] hX fun j => by fin_cases j; simpa using hx
  refine le_trans ?_ hL
  rw [← Real.exp_log (by positivity : (0 : ℝ) < X ^ Module.finrank ℚ K), ← Real.exp_neg,
    Real.log_pow]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)))

theorem exp_lt_lem_38 {c K₀ E G m : ℕ} (hG : 0 < G)
    (hm : 4 * G * (K₀ * c * (4 * G) ^ E * E.factorial) + 1 ≤ m) :
    (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E < Real.exp (m / (2 * G)) := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  set M : ℝ := (K₀ : ℝ) * c * (4 * G) ^ E * E.factorial with h_step_hyp_22732
  have prop_fld_1538 : 0 ≤ M := by positivity
  have h_abs_hyp_162 : 4 * G * M + 1 ≤ (m : ℝ) := by
    rw [h_step_hyp_22732]
    exact_mod_cast hm
  have hx : 0 ≤ ((m : ℝ) + 1) / (4 * G) := by positivity
  have deriv_coeff_nat_deg_le_lem_6 := Real.pow_div_factorial_le_exp _ hx E
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at deriv_coeff_nat_deg_le_lem_6
  have h1 : (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E ≤ M * Real.exp (((m : ℝ) + 1) / (4 * G)) := by
    have h0 : (0 : ℝ) ≤ (K₀ : ℝ) * c := by positivity
    calc (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E
        ≤ (K₀ : ℝ) * c * (Real.exp (((m : ℝ) + 1) / (4 * G)) * ((4 * G) ^ E * E.factorial)) :=
          mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 h0
      _ = M * Real.exp (((m : ℝ) + 1) / (4 * G)) := by rw [h_step_hyp_22732]; ring
  have h2 : M < Real.exp (((m : ℝ) - 1) / (4 * G)) := by
    have h3 : M ≤ ((m : ℝ) - 1) / (4 * G) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith [Real.add_one_le_exp (((m : ℝ) - 1) / (4 * G))]
  have h4 : Real.exp ((m : ℝ) / (2 * G)) =
      Real.exp (((m : ℝ) - 1) / (4 * G)) * Real.exp (((m : ℝ) + 1) / (4 * G)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h4]
  exact h1.trans_lt (mul_lt_mul_of_pos_right h2 (Real.exp_pos _))

theorem combinatorics_graph_le_lem_1096 {d k B : ℕ} (hd : d ≤ k.factorial) :
    linearRecurrenceDef_52 d (B + 1) ≤ coreArithmeticDef_1546 k B := by
  unfold coreArithmeticDef_1546 linearRecurrenceDef_52
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hd))

theorem finrank_ne_zero_lem_10 (k B : ℕ) : 0 < coreArithmeticDef_1546 k B := by
  unfold coreArithmeticDef_1546 linearRecurrenceDef_52
  positivity

theorem combinatorics_graph_prop_of_finrank_nat_deg_lem {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : IsWittSubspaceLePred78 A) (hC : IsWittSubspaceEqPred1516 C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) (τ : K →+* K) (hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) {k B n : ℕ}
    (α : Fin n → K) (P : Fin n → K[X]) (hnk : n ≤ k) (h_det_mem_hyp : Module.finrank ℚ K ≤ k.factorial)
    (hα : IsWittSubspaceNeZeroPred44 α) (hP0 : ∀ i, P i ≠ 0) (IsPolyCoeffNatDegLePred6 : ∀ i, (P i).natDegree ≤ k)
    (h_step_hyp_61214 : ∀ i, IsNormLePred10 ((B : ℝ) + 1) (α i))
    (h_le_hyp_15198 : ∀ i j, IsNormLePred10 ((B : ℝ) + 1) ((P i).coeff j)) {R : ℝ}
    (hR : ∃ i, ‖σ (α i)‖ = R) (h_step_hyp_35234 : ∀ i, ‖σ (α i)‖ ≤ R) (m : ℕ)
    (hm : computableDef_42 A C k B ≤ m) :
    ‖∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
        σ ((P i).eval (m : K)) * σ (α i) ^ m‖ <
      ‖∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = R),
        σ ((P i).eval (m : K)) * σ (α i) ^ m‖ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hR
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_step_hyp_14068 : 0 < R := hi₀ ▸ norm_pos_iff.mpr ((map_ne_zero σ).mpr (hα.1 i₀))
  set G := coreArithmeticDef_1546 k B with h_step_hyp_17858
  have h_lt_hyp_2122 : 0 < G := finrank_ne_zero_lem_10 k B
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G := by exact_mod_cast h_lt_hyp_2122
  set X : ℝ := (k + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k with h_step_hyp_53260
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h2 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hB1) h2
  have h_step_hyp_38152 : ∀ i, IsNormLePred10 X ((P i).eval (m : K)) := fun i =>
    combinatorics_graph_prop_of_coeff_nat_deg_lem_8 (P i) (IsPolyCoeffNatDegLePred6 i) (h_le_hyp_15198 i) m
  have h_le_hyp_3382 : B + 4 ≤ m := le_trans (by unfold computableDef_42; omega) hm
  have h_step_hyp_1450 : ∀ i, (P i).eval (m : K) ≠ 0 := by
    intro i h
    have witt_subspace_prop_of_mvpoly_poly_lem_138 := coeff_ne_zero_lem_42 K ((B : ℝ) + 1) (P i) (hP0 i) hB1 (h_le_hyp_15198 i) (m : ℤ)
      (by simpa using h)
    rw [Int.cast_natCast, abs_of_nonneg hm0] at witt_subspace_prop_of_mvpoly_poly_lem_138
    have h_abs_hyp_162 : (B : ℝ) + 4 ≤ m := by exact_mod_cast h_le_hyp_3382
    linarith
  have h_eq_hyp_7622 : ∀ i, wittSubspaceDef_416 (α i) ≤ ((B + 1 : ℕ) : ℝ) := by
    intro i
    have h := witt_subspace_eq_lem_1016 K 1 ((B : ℝ) + 1) ![α i] hB1 fun j => by
      fin_cases j; simpa using h_step_hyp_61214 i
    have diff_on_diff_exists_lem_8 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    unfold wittSubspaceDef_416
    push_cast
    linarith
  have h_le_hyp_14222 : (linearRecurrenceDef_52 (Module.finrank ℚ K) (B + 1) : ℝ) ≤ G := by
    exact_mod_cast combinatorics_graph_le_lem_1096 h_det_mem_hyp
  have h_abs_hyp_36 : ∀ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
      ‖σ ((P i).eval (m : K)) * σ (α i) ^ m‖ ≤ X * ((1 - 1 / (G : ℝ)) * R) ^ m := by
    intro i hi
    have coeff_ne_zero_of_val_lem : ¬ ‖σ (α i)‖ = R := (Finset.mem_filter.mp hi).2
    have hlt : ‖σ (α i)‖ < ‖σ (α i₀)‖ := hi₀ ▸ lt_of_le_of_ne (h_step_hyp_35234 i) coeff_ne_zero_of_val_lem
    have val_fld_2332 := witt_subspace_eq_lem_3232 K σ τ hστ (α i) (α i₀) (B + 1) (hα.1 i) (hα.1 i₀) (h_eq_hyp_7622 i)
      (h_eq_hyp_7622 i₀) hlt
    rw [hi₀] at val_fld_2332
    have h_step_hyp_27264 : ‖σ (α i)‖ ≤ (1 - 1 / (G : ℝ)) * R :=
      val_fld_2332.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (one_div_le_one_div_of_le
          (Nat.cast_pos.mpr (by unfold linearRecurrenceDef_52; positivity)) h_le_hyp_14222) 1) h_step_hyp_14068.le)
    rw [norm_mul, norm_pow]
    exact mul_le_mul ((h_step_hyp_38152 i).2 σ) (pow_le_pow_left₀ (norm_nonneg _) h_step_hyp_27264 m) (by positivity)
      (by linarith)
  have val_fld_2938 : 0 ≤ 1 - 1 / (G : ℝ) := by
    rw [sub_nonneg, div_le_one h_ne_zero_hyp_1506]
    exact_mod_cast h_lt_hyp_2122
  have h_exp_le_hyp_94 : (1 - 1 / (G : ℝ)) ^ m ≤ Real.exp (-(m / G)) := by
    calc (1 - 1 / (G : ℝ)) ^ m ≤ Real.exp (-(1 / G)) ^ m :=
          pow_le_pow_left₀ val_fld_2938 (Real.one_sub_le_exp_neg _) m
      _ = Real.exp (-(m / G)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have h_prod_mem_hyp_4 : ‖∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
      σ ((P i).eval (m : K)) * σ (α i) ^ m‖ ≤ k * X * Real.exp (-(m / G)) * R ^ m := by
    have hcard : ((Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R)).card : ℝ) ≤ k := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp)).trans hnk
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
            ‖σ ((P i).eval (m : K)) * σ (α i) ^ m‖ := norm_sum_le _ _
      _ ≤ (Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R)).card •
            (X * ((1 - 1 / (G : ℝ)) * R) ^ m) := Finset.sum_le_card_nsmul _ _ _ h_abs_hyp_36
      _ ≤ k * (X * ((1 - 1 / (G : ℝ)) * R) ^ m) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ k * (X * (Real.exp (-(m / G)) * R ^ m)) := by
          rw [mul_pow]
          gcongr
      _ = k * X * Real.exp (-(m / G)) * R ^ m := by ring
  have h_eq_hyp_322 : (k : ℝ) * X ^ (k.factorial + 1) < Real.exp (m / (2 * G)) := by
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : 4 * G * (k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) *
        (4 * G) ^ (k * (k.factorial + 1)) * (k * (k.factorial + 1)).factorial) + 1 ≤ m :=
      le_trans (by rw [h_step_hyp_17858]; unfold computableDef_42 coreArithmeticDef_700; omega) hm
    have h := exp_lt_lem_38 (c := ((k + 1) * (B + 1)) ^ (k.factorial + 1)) (K₀ := k)
      (E := k * (k.factorial + 1)) h_lt_hyp_2122 matrix_linear_eq_of_mvpoly_poly_lem_444
    have h_mvpoly_poly_eq_hyp_38 : X ^ (k.factorial + 1) = (((k + 1) * (B + 1)) ^ (k.factorial + 1) : ℕ) *
        ((m : ℝ) + 1) ^ (k * (k.factorial + 1)) := by
      rw [h_step_hyp_53260, mul_pow, pow_mul]
      push_cast
      ring
    rw [h_mvpoly_poly_eq_hyp_38, ← mul_assoc]
    exact h
  have h_step_hyp_7792 : X ≤ X ^ (k.factorial + 1) := le_self_pow₀ hX1 (by omega)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have matrix_linear_eq_lem_5150 : Real.exp (m / (2 * G)) * Real.exp (-(m / G)) = Real.exp (-(m / (2 * G))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  set I := Finset.univ.filter (fun i => ‖σ (α i)‖ = R) with h_step_hyp_26416
  have hmem : i₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
  have h_card_hyp_100 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hmem⟩
  refine lt_of_le_of_lt h_prod_mem_hyp_4 ?_
  rcases Nat.lt_or_ge 1 I.card with h2 | h1
  ·
    obtain ⟨ι, hι, hsum, j₀, prop_fld_236⟩ : ∃ ι : Fin I.card → Fin n, Function.Injective ι ∧
        (∀ f : Fin n → ℂ, ∑ j, f (ι j) = ∑ i ∈ I, f i) ∧ ∃ j₀, ι j₀ = i₀ := by
      refine ⟨fun j => (I.equivFin.symm j : Fin n),
        fun i j hij => I.equivFin.symm.injective (Subtype.ext hij), fun f => ?_,
        I.equivFin ⟨i₀, hmem⟩, by simp⟩
      rw [← Finset.sum_coe_sort I f]
      exact Equiv.sum_comp I.equivFin.symm (fun x => f x)
    have h_card_le_hyp_48 : I.card ≤ k := ((Finset.card_filter_le _ _).trans (by simp)).trans hnk
    have h_step_hyp_52054 : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d (2 * G * (B + 1)) ≤ coreArithmeticDef_1514 A k B :=
      fun n' hn' d hd => (Finset.le_sup (f := fun d => A n' k d (2 * G * (B + 1)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans
          (Finset.le_sup (f := fun n' => (Finset.range (k.factorial + 1)).sup fun d =>
            A n' k d (2 * G * (B + 1))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn')))
    have h_eq_hyp_7304 : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ coreArithmeticDef_512 C k :=
      fun N hN d hd => (Finset.le_sup (f := fun d => C N d)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans
          (Finset.le_sup (f := fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))
    have ideal_iff_lem_88 : ((coreArithmeticDef_1514 A k B : ℕ) : ℝ) *
        (1 + (k + 1) * ((B : ℝ) + 1) + (coreArithmeticDef_512 C k : ℕ) * ((B : ℝ) + 2)) ≤ m := by
      have : coreArithmeticDef_1514 A k B * (1 + (k + 1) * (B + 1) + coreArithmeticDef_512 C k * (B + 2)) ≤ m :=
        le_trans (by unfold computableDef_42; omega) hm
      exact_mod_cast this
    have hnr : IsWittSubspaceNeZeroPred44 fun j => α (ι j) :=
      ⟨fun j => hα.1 _, fun i j hij => hα.2 _ _ (hι.ne hij)⟩
    have h_mem_hyp_3442 := artin_galois_prop_of_finrank_coeff_lem hA hC σ (fun j => α (ι j)) (fun j => P (ι j)) h2
      h_card_le_hyp_48 h_det_mem_hyp hnr (fun j => IsPolyCoeffNatDegLePred6 _) (fun j => h_step_hyp_61214 _) (fun j l => h_le_hyp_15198 _ l) h_step_hyp_52054 h_eq_hyp_7304 m ideal_iff_lem_88 j₀
      (by rw [prop_fld_236]; exact h_step_hyp_1450 i₀)
    have hs := hsum fun i => σ ((P i).eval (m : K)) * σ (α i) ^ m
    beta_reduce at h_mem_hyp_3442 hs
    rw [prop_fld_236, hi₀, hs] at h_mem_hyp_3442
    refine lt_of_lt_of_le ?_ h_mem_hyp_3442
    have hq : 1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1) * Real.log ((B : ℝ) + 1) ≤ 1 / (2 * G) := by
      have diff_on_diff_exists_lem_8 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity : (0 : ℝ) ≤ 2 * G)]
    have h_le_hyp_1510 : Real.exp (-(m / (2 * G))) ≤
        Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hq hm0
      have e1 : -(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1) =
          -(m * (1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1) * Real.log ((B : ℝ) + 1))) := by ring
      rw [e1, neg_le_neg_iff]
      calc _ ≤ (m : ℝ) * (1 / (2 * G)) := this
        _ = m / (2 * G) := by ring
    have hlt : (k : ℝ) * X * Real.exp (-(m / G)) < Real.exp (-(m / (2 * G))) := by
      rw [← matrix_linear_eq_lem_5150]
      refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
      calc (k : ℝ) * X ≤ k * X ^ (k.factorial + 1) := mul_le_mul_of_nonneg_left h_step_hyp_7792 core_arithmetic_exists_lem_758
        _ < _ := h_eq_hyp_322
    calc (k : ℝ) * X * Real.exp (-(m / G)) * R ^ m < Real.exp (-(m / (2 * G))) * R ^ m :=
          mul_lt_mul_of_pos_right hlt (pow_pos h_step_hyp_14068 m)
      _ ≤ Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) *
            R ^ m := mul_le_mul_of_nonneg_right h_le_hyp_1510 (pow_nonneg h_step_hyp_14068.le m)
      _ = R ^ m *
            Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) :=
          mul_comm _ _
  ·
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm h1 h_card_hyp_100)
    have convex_measure_prop_lem_1812 : a = i₀ := by
      rw [ha] at hmem
      exact (Finset.mem_singleton.mp hmem).symm
    subst convex_measure_prop_lem_1812
    rw [ha, Finset.sum_singleton, norm_mul, norm_pow, hi₀]
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := finrank_norm_le_lem_6 σ hX1 (h_step_hyp_38152 a) (h_step_hyp_1450 a)
    have h_mem_hyp_2866 : (X ^ k.factorial)⁻¹ ≤ (X ^ Module.finrank ℚ K)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hX1 h_det_mem_hyp)
    have hlt : (k : ℝ) * X * Real.exp (-(m / G)) < (X ^ k.factorial)⁻¹ := by
      have h_le_hyp_15196 : 0 < X ^ k.factorial := by positivity
      rw [inv_eq_one_div, lt_div_iff₀ h_le_hyp_15196]
      have e1 : (k : ℝ) * X * Real.exp (-(m / G)) * X ^ k.factorial =
          (k * X ^ (k.factorial + 1)) * Real.exp (-(m / G)) := by ring
      rw [e1]
      calc _ < Real.exp (m / (2 * G)) * Real.exp (-(m / G)) :=
            mul_lt_mul_of_pos_right h_eq_hyp_322 (Real.exp_pos _)
        _ = Real.exp (-(m / (2 * G))) := matrix_linear_eq_lem_5150
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
    calc (k : ℝ) * X * Real.exp (-(m / G)) * R ^ m < (X ^ k.factorial)⁻¹ * R ^ m :=
          mul_lt_mul_of_pos_right hlt (pow_pos h_step_hyp_14068 m)
      _ ≤ ‖σ ((P a).eval (m : K))‖ * R ^ m :=
          mul_le_mul_of_nonneg_right (h_mem_hyp_2866.trans polynomial_rings_le_of_mvpoly_poly_lem_152) (pow_nonneg h_step_hyp_14068.le m)

end Arithmetic2.Roth.Positivity
