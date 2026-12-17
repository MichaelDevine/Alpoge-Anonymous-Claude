import Proofs.Computability.ComputableFinset3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe46
import Proofs.NumberField.NumberFieldPlaceMatrixBijective
import Proofs.NumberField.NumberFieldPlacePolyLe20
import Proofs.NumberField.NumberFieldPlaceFinrankEq31

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

theorem eval_of_poly_coeff_lem_3 {K : Type} [Field K] {k B : ℕ} (P : K[X])
    (aux_sym_8921 : P.natDegree ≤ k) (hP : ∀ j, ringHomComplexNormDef_2 ((B : ℝ) + 1) (P.coeff j)) (m : ℕ) :
    ringHomComplexNormDef_2 ((k + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k) (P.eval (m : K)) := by
  have hsum : P.eval (m : K) = ∑ j ∈ Finset.range (k + 1), P.coeff j * (m : K) ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le aux_sym_8921) _
  refine ⟨?_, fun σ => ?_⟩
  · rw [hsum]
    exact IsIntegral.sum _ fun j _ => (hP j).1.mul ((isIntegral_natCast m).pow j)
  · rw [hsum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h_step_12338 : ∀ j ∈ Finset.range (k + 1),
        ‖σ (P.coeff j * (m : K) ^ j)‖ ≤ ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k := by
      intro j hj
      rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      have h2 : (m : ℝ) ^ j ≤ ((m : ℝ) + 1) ^ k :=
        (pow_le_pow_left₀ hm0 (by linarith) j).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      exact mul_le_mul ((hP j).2 σ) h2 (by positivity) (by positivity)
    refine (Finset.sum_le_sum h_step_12338).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

theorem finrank_norm_le_of_number_field_lem_7 {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {X : ℝ} {x : K} (hX : 1 ≤ X) (hx : ringHomComplexNormDef_2 X x) (hx0 : x ≠ 0) :
    (X ^ Module.finrank ℚ K)⁻¹ ≤ ‖σ x‖ := by
  have hL := aux_lem_26263 K σ x hx0
  have hH : aux_sym_9179 ![x] ≤ Real.log X :=
    aux_lem_9652 K 1 X ![x] hX fun j => by fin_cases j; simpa using hx
  refine le_trans ?_ hL
  rw [← Real.exp_log (by positivity : (0 : ℝ) < X ^ Module.finrank ℚ K), ← Real.exp_neg,
    Real.log_pow]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)))

theorem exp_lt_lem_23 {c K₀ E G m : ℕ} (hG : 0 < G)
    (hm : 4 * G * (K₀ * c * (4 * G) ^ E * E.factorial) + 1 ≤ m) :
    (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E < Real.exp (m / (2 * G)) := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  set M : ℝ := (K₀ : ℝ) * c * (4 * G) ^ E * E.factorial with h_step_20107
  have aux_sym_7333 : 0 ≤ M := by positivity
  have h_step_53201 : 4 * G * M + 1 ≤ (m : ℝ) := by
    rw [h_step_20107]
    exact_mod_cast hm
  have hx : 0 ≤ ((m : ℝ) + 1) / (4 * G) := by positivity
  have aux_sym_5406 := Real.pow_div_factorial_le_exp _ hx E
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at aux_sym_5406
  have h1 : (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E ≤ M * Real.exp (((m : ℝ) + 1) / (4 * G)) := by
    have h0 : (0 : ℝ) ≤ (K₀ : ℝ) * c := by positivity
    calc (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E
        ≤ (K₀ : ℝ) * c * (Real.exp (((m : ℝ) + 1) / (4 * G)) * ((4 * G) ^ E * E.factorial)) :=
          mul_le_mul_of_nonneg_left aux_sym_5406 h0
      _ = M * Real.exp (((m : ℝ) + 1) / (4 * G)) := by rw [h_step_20107]; ring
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

theorem aux_le_lem_3835 {d k B : ℕ} (hd : d ≤ k.factorial) :
    auxDef_3594 d (B + 1) ≤ auxDef_7357 k B := by
  unfold auxDef_7357 auxDef_3594
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hd))

theorem aux_lt_lem_449 (k B : ℕ) : 0 < auxDef_7357 k B := by
  unfold auxDef_7357 auxDef_3594
  positivity

theorem norm_finset_eq_of_number_field_lem {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : auxDef_4331 A) (hC : auxDef_13448 C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) (τ : K →+* K) (hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) {k B n : ℕ}
    (α : Fin n → K) (P : Fin n → K[X]) (hnk : n ≤ k) (h_step_2288 : Module.finrank ℚ K ≤ k.factorial)
    (hα : auxDef_11405 α) (hP0 : ∀ i, P i ≠ 0) (aux_sym_8921 : ∀ i, (P i).natDegree ≤ k)
    (h_step_54163 : ∀ i, ringHomComplexNormDef_2 ((B : ℝ) + 1) (α i))
    (h_step_55255 : ∀ i j, ringHomComplexNormDef_2 ((B : ℝ) + 1) ((P i).coeff j)) {R : ℝ}
    (hR : ∃ i, ‖σ (α i)‖ = R) (h_step_31068 : ∀ i, ‖σ (α i)‖ ≤ R) (m : ℕ)
    (hm : auxDef_12974 A C k B ≤ m) :
    ‖∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
        σ ((P i).eval (m : K)) * σ (α i) ^ m‖ <
      ‖∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = R),
        σ ((P i).eval (m : K)) * σ (α i) ^ m‖ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hR
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_step_12408 : 0 < R := hi₀ ▸ norm_pos_iff.mpr ((map_ne_zero σ).mpr (hα.1 i₀))
  set G := auxDef_7357 k B with h_step_15761
  have h_step_51548 : 0 < G := aux_lt_lem_449 k B
  have h_step_41509 : (0 : ℝ) < G := by exact_mod_cast h_step_51548
  set X : ℝ := (k + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k with h_step_47152
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h2 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hB1) h2
  have h_step_33693 : ∀ i, ringHomComplexNormDef_2 X ((P i).eval (m : K)) := fun i =>
    eval_of_poly_coeff_lem_3 (P i) (aux_sym_8921 i) (h_step_55255 i) m
  have h_step_12318 : B + 4 ≤ m := le_trans (by unfold auxDef_12974; omega) hm
  have h_step_1237 : ∀ i, (P i).eval (m : K) ≠ 0 := by
    intro i h
    have aux_sym_5102 := aux_lem_24035 K ((B : ℝ) + 1) (P i) (hP0 i) hB1 (h_step_55255 i) (m : ℤ)
      (by simpa using h)
    rw [Int.cast_natCast, abs_of_nonneg hm0] at aux_sym_5102
    have h_step_53201 : (B : ℝ) + 4 ≤ m := by exact_mod_cast h_step_12318
    linarith
  have h_step_43670 : ∀ i, numberFieldDef_78 (α i) ≤ ((B + 1 : ℕ) : ℝ) := by
    intro i
    have h := aux_lem_9652 K 1 ((B : ℝ) + 1) ![α i] hB1 fun j => by
      fin_cases j; simpa using h_step_54163 i
    have aux_sym_5417 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    unfold numberFieldDef_78
    push_cast
    linarith
  have h_step_51441 : (auxDef_3594 (Module.finrank ℚ K) (B + 1) : ℝ) ≤ G := by
    exact_mod_cast aux_le_lem_3835 h_step_2288
  have h_step_12338 : ∀ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
      ‖σ ((P i).eval (m : K)) * σ (α i) ^ m‖ ≤ X * ((1 - 1 / (G : ℝ)) * R) ^ m := by
    intro i hi
    have aux_sym_8036 : ¬ ‖σ (α i)‖ = R := (Finset.mem_filter.mp hi).2
    have hlt : ‖σ (α i)‖ < ‖σ (α i₀)‖ := hi₀ ▸ lt_of_le_of_ne (h_step_31068 i) aux_sym_8036
    have aux_sym_3898 := aux_lem_30153 K σ τ hστ (α i) (α i₀) (B + 1) (hα.1 i) (hα.1 i₀) (h_step_43670 i)
      (h_step_43670 i₀) hlt
    rw [hi₀] at aux_sym_3898
    have h_step_24109 : ‖σ (α i)‖ ≤ (1 - 1 / (G : ℝ)) * R :=
      aux_sym_3898.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (one_div_le_one_div_of_le
          (Nat.cast_pos.mpr (by unfold auxDef_3594; positivity)) h_step_51441) 1) h_step_12408.le)
    rw [norm_mul, norm_pow]
    exact mul_le_mul ((h_step_33693 i).2 σ) (pow_le_pow_left₀ (norm_nonneg _) h_step_24109 m) (by positivity)
      (by linarith)
  have aux_sym_4939 : 0 ≤ 1 - 1 / (G : ℝ) := by
    rw [sub_nonneg, div_le_one h_step_41509]
    exact_mod_cast h_step_51548
  have h_step_37117 : (1 - 1 / (G : ℝ)) ^ m ≤ Real.exp (-(m / G)) := by
    calc (1 - 1 / (G : ℝ)) ^ m ≤ Real.exp (-(1 / G)) ^ m :=
          pow_le_pow_left₀ aux_sym_4939 (Real.one_sub_le_exp_neg _) m
      _ = Real.exp (-(m / G)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have h_step_12352 : ‖∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
      σ ((P i).eval (m : K)) * σ (α i) ^ m‖ ≤ k * X * Real.exp (-(m / G)) * R ^ m := by
    have hcard : ((Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R)).card : ℝ) ≤ k := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp)).trans hnk
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
            ‖σ ((P i).eval (m : K)) * σ (α i) ^ m‖ := norm_sum_le _ _
      _ ≤ (Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R)).card •
            (X * ((1 - 1 / (G : ℝ)) * R) ^ m) := Finset.sum_le_card_nsmul _ _ _ h_step_12338
      _ ≤ k * (X * ((1 - 1 / (G : ℝ)) * R) ^ m) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ k * (X * (Real.exp (-(m / G)) * R ^ m)) := by
          rw [mul_pow]
          gcongr
      _ = k * X * Real.exp (-(m / G)) * R ^ m := by ring
  have h_step_2030 : (k : ℝ) * X ^ (k.factorial + 1) < Real.exp (m / (2 * G)) := by
    have aux_sym_8159 : 4 * G * (k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) *
        (4 * G) ^ (k * (k.factorial + 1)) * (k * (k.factorial + 1)).factorial) + 1 ≤ m :=
      le_trans (by rw [h_step_15761]; unfold auxDef_12974 auxDef_3232; omega) hm
    have h := exp_lt_lem_23 (c := ((k + 1) * (B + 1)) ^ (k.factorial + 1)) (K₀ := k)
      (E := k * (k.factorial + 1)) h_step_51548 aux_sym_8159
    have h_step_40050 : X ^ (k.factorial + 1) = (((k + 1) * (B + 1)) ^ (k.factorial + 1) : ℕ) *
        ((m : ℝ) + 1) ^ (k * (k.factorial + 1)) := by
      rw [h_step_47152, mul_pow, pow_mul]
      push_cast
      ring
    rw [h_step_40050, ← mul_assoc]
    exact h
  have h_step_6856 : X ≤ X ^ (k.factorial + 1) := le_self_pow₀ hX1 (by omega)
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have aux_sym_4200 : Real.exp (m / (2 * G)) * Real.exp (-(m / G)) = Real.exp (-(m / (2 * G))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  set I := Finset.univ.filter (fun i => ‖σ (α i)‖ = R) with h_step_23368
  have hmem : i₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
  have h_step_32069 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hmem⟩
  refine lt_of_le_of_lt h_step_12352 ?_
  rcases Nat.lt_or_ge 1 I.card with h2 | h1
  ·
    obtain ⟨ι, hι, hsum, j₀, aux_sym_1391⟩ : ∃ ι : Fin I.card → Fin n, Function.Injective ι ∧
        (∀ f : Fin n → ℂ, ∑ j, f (ι j) = ∑ i ∈ I, f i) ∧ ∃ j₀, ι j₀ = i₀ := by
      refine ⟨fun j => (I.equivFin.symm j : Fin n),
        fun i j hij => I.equivFin.symm.injective (Subtype.ext hij), fun f => ?_,
        I.equivFin ⟨i₀, hmem⟩, by simp⟩
      rw [← Finset.sum_coe_sort I f]
      exact Equiv.sum_comp I.equivFin.symm (fun x => f x)
    have h_step_8109 : I.card ≤ k := ((Finset.card_filter_le _ _).trans (by simp)).trans hnk
    have h_step_46096 : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d (2 * G * (B + 1)) ≤ finsetDef_231 A k B :=
      fun n' hn' d hd => (Finset.le_sup (f := fun d => A n' k d (2 * G * (B + 1)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans
          (Finset.le_sup (f := fun n' => (Finset.range (k.factorial + 1)).sup fun d =>
            A n' k d (2 * G * (B + 1))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn')))
    have h_step_41877 : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ finsetDef_79 C k :=
      fun N hN d hd => (Finset.le_sup (f := fun d => C N d)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans
          (Finset.le_sup (f := fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))
    have aux_sym_6613 : ((finsetDef_231 A k B : ℕ) : ℝ) *
        (1 + (k + 1) * ((B : ℝ) + 1) + (finsetDef_79 C k : ℕ) * ((B : ℝ) + 2)) ≤ m := by
      have : finsetDef_231 A k B * (1 + (k + 1) * (B + 1) + finsetDef_79 C k * (B + 2)) ≤ m :=
        le_trans (by unfold auxDef_12974; omega) hm
      exact_mod_cast this
    have hnr : auxDef_11405 fun j => α (ι j) :=
      ⟨fun j => hα.1 _, fun i j hij => hα.2 _ _ (hι.ne hij)⟩
    have h_step_44704 := norm_exp_le_of_number_field_lem_4 hA hC σ (fun j => α (ι j)) (fun j => P (ι j)) h2
      h_step_8109 h_step_2288 hnr (fun j => aux_sym_8921 _) (fun j => h_step_54163 _) (fun j l => h_step_55255 _ l) h_step_46096 h_step_41877 m aux_sym_6613 j₀
      (by rw [aux_sym_1391]; exact h_step_1237 i₀)
    have hs := hsum fun i => σ ((P i).eval (m : K)) * σ (α i) ^ m
    beta_reduce at h_step_44704 hs
    rw [aux_sym_1391, hi₀, hs] at h_step_44704
    refine lt_of_lt_of_le ?_ h_step_44704
    have hq : 1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1) * Real.log ((B : ℝ) + 1) ≤ 1 / (2 * G) := by
      have aux_sym_5417 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity : (0 : ℝ) ≤ 2 * G)]
    have h_step_5570 : Real.exp (-(m / (2 * G))) ≤
        Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hq hm0
      have e1 : -(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1) =
          -(m * (1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1) * Real.log ((B : ℝ) + 1))) := by ring
      rw [e1, neg_le_neg_iff]
      calc _ ≤ (m : ℝ) * (1 / (2 * G)) := this
        _ = m / (2 * G) := by ring
    have hlt : (k : ℝ) * X * Real.exp (-(m / G)) < Real.exp (-(m / (2 * G))) := by
      rw [← aux_sym_4200]
      refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
      calc (k : ℝ) * X ≤ k * X ^ (k.factorial + 1) := mul_le_mul_of_nonneg_left h_step_6856 aux_sym_6142
        _ < _ := h_step_2030
    calc (k : ℝ) * X * Real.exp (-(m / G)) * R ^ m < Real.exp (-(m / (2 * G))) * R ^ m :=
          mul_lt_mul_of_pos_right hlt (pow_pos h_step_12408 m)
      _ ≤ Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) *
            R ^ m := mul_le_mul_of_nonneg_right h_step_5570 (pow_nonneg h_step_12408.le m)
      _ = R ^ m *
            Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) :=
          mul_comm _ _
  ·
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm h1 h_step_32069)
    have aux_sym_10975 : a = i₀ := by
      rw [ha] at hmem
      exact (Finset.mem_singleton.mp hmem).symm
    subst aux_sym_10975
    rw [ha, Finset.sum_singleton, norm_mul, norm_pow, hi₀]
    have aux_sym_8976 := finrank_norm_le_of_number_field_lem_7 σ hX1 (h_step_33693 a) (h_step_1237 a)
    have h_step_37235 : (X ^ k.factorial)⁻¹ ≤ (X ^ Module.finrank ℚ K)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hX1 h_step_2288)
    have hlt : (k : ℝ) * X * Real.exp (-(m / G)) < (X ^ k.factorial)⁻¹ := by
      have h_step_55233 : 0 < X ^ k.factorial := by positivity
      rw [inv_eq_one_div, lt_div_iff₀ h_step_55233]
      have e1 : (k : ℝ) * X * Real.exp (-(m / G)) * X ^ k.factorial =
          (k * X ^ (k.factorial + 1)) * Real.exp (-(m / G)) := by ring
      rw [e1]
      calc _ < Real.exp (m / (2 * G)) * Real.exp (-(m / G)) :=
            mul_lt_mul_of_pos_right h_step_2030 (Real.exp_pos _)
        _ = Real.exp (-(m / (2 * G))) := aux_sym_4200
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
    calc (k : ℝ) * X * Real.exp (-(m / G)) * R ^ m < (X ^ k.factorial)⁻¹ * R ^ m :=
          mul_lt_mul_of_pos_right hlt (pow_pos h_step_12408 m)
      _ ≤ ‖σ ((P a).eval (m : K))‖ * R ^ m :=
          mul_le_mul_of_nonneg_right (h_step_37235.trans aux_sym_8976) (pow_nonneg h_step_12408.le m)

end aux_sym_5167.AuxNs191.AuxNs80
