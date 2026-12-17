module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom43

public section

noncomputable section

namespace AuxNs3019

open Polynomial Finset aux_sym_4157

private theorem aux_lt_lem_226 (n : ℕ) : 0 < aux_sym_9553 n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem of_prime_lem_55 {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ^ 2 ∣ n) :
    p * aux_sym_9553 n ∣ n := by
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p two_ne_zero).trans h, hn⟩
  unfold aux_sym_9553
  rw [← mul_prod_erase _ _ hmem, ← mul_assoc, ← pow_two]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro q hq
    have hq' := mem_erase.1 hq
    exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq'.2)).2 (Ne.symm hq'.1)
  · exact h
  · exact (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

private theorem aux_le_lem_9680 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_9553 (a * b) ≤ aux_sym_9553 a * aux_sym_9553 b := by
  have hpos := Nat.mul_pos (aux_lt_lem_226 a) (aux_lt_lem_226 b)
  unfold aux_sym_9553 at hpos ⊢
  rw [Nat.primeFactors_mul ha hb]
  apply Nat.le_of_dvd hpos
  rw [← prod_union_inter]
  exact dvd_mul_right _ _

private theorem aux_lem_10045 (N : ℕ → ℕ) (J : ℕ) (h : ∀ i < J, N i ≠ 0) :
    aux_sym_9553 (∏ i ∈ range J, N i) ≤ ∏ i ∈ range J, aux_sym_9553 (N i) := by
  induction J with
  | zero => simp [aux_sym_9553]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    have h1 : ∏ i ∈ range J, N i ≠ 0 :=
      prod_ne_zero_iff.2 fun i hi => h i (by rw [mem_range] at hi; omega)
    calc _ ≤ aux_sym_9553 (∏ i ∈ range J, N i) * aux_sym_9553 (N J) := aux_le_lem_9680 h1 (h J (by omega))
      _ ≤ _ := Nat.mul_le_mul_right _ (ih fun i hi => h i (by omega))

open scoped Classical in
private theorem prime_prod_le_lem_4 (N : ℕ → ℕ) (J : ℕ) (hN : ∀ i < J, N i ≠ 0) (P : ℝ)
    (hP : 1 ≤ P) :
    P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} *
        (aux_sym_9553 (∏ i ∈ range J, N i) : ℝ) ≤ ∏ i ∈ range J, (N i : ℝ) := by
  set B := {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  have aux_sym_1386 : ∀ i ∈ range J, 1 ≤ (N i : ℝ) / aux_sym_9553 (N i) := by
    intro i hi
    have hpos := aux_lt_lem_226 (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos), one_mul]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hN i (mem_range.1 hi)))
      (Nat.prod_primeFactors_dvd _)
  have h_step_40234 : ∀ i ∈ B, P ≤ (N i : ℝ) / aux_sym_9553 (N i) := by
    intro i hi
    obtain ⟨hi, p, hp, hPp, hdvd⟩ := mem_filter.1 hi
    have h_step_25440 := hN i (mem_range.1 hi)
    have hpos := aux_lt_lem_226 (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    have hle : p * aux_sym_9553 (N i) ≤ N i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h_step_25440) (of_prime_lem_55 h_step_25440 hp hdvd)
    calc P * aux_sym_9553 (N i) ≤ p * aux_sym_9553 (N i) :=
          mul_le_mul_of_nonneg_right hPp.le (Nat.cast_nonneg _)
      _ ≤ N i := by exact_mod_cast hle
  have hsplit := prod_filter_mul_prod_filter_not (range J)
    (fun i => ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i) (fun i => (N i : ℝ) / aux_sym_9553 (N i))
  have h_step_12352 : 1 ≤ ∏ i ∈ range J with ¬ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i,
      (N i : ℝ) / aux_sym_9553 (N i) :=
    one_le_prod₀ fun i hi => aux_sym_1386 i (mem_filter.1 hi).1
  have h1 : P ^ #B ≤ ∏ i ∈ range J, (N i : ℝ) / aux_sym_9553 (N i) := by
    rw [← hsplit]
    calc P ^ #B = ∏ i ∈ B, P := (prod_const P).symm
      _ ≤ ∏ i ∈ B, (N i : ℝ) / aux_sym_9553 (N i) := prod_le_prod₀ (fun _ _ => by linarith) h_step_40234
      _ ≤ _ := le_mul_of_one_le_right
          (prod_nonneg fun i hi => le_trans zero_le_one (aux_sym_1386 i (mem_filter.1 hi).1)) h_step_12352
  have hR : (0 : ℝ) < ∏ i ∈ range J, (aux_sym_9553 (N i) : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast aux_lt_lem_226 _
  have h2 : (∏ i ∈ range J, (N i : ℝ) / aux_sym_9553 (N i)) * (aux_sym_9553 (∏ i ∈ range J, N i) : ℝ) ≤
      ∏ i ∈ range J, (N i : ℝ) := by
    rw [prod_div_distrib, div_mul_eq_mul_div, div_le_iff₀ hR]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => Nat.cast_nonneg _)
    exact_mod_cast aux_lem_10045 N J hN
  exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h2

private theorem eval_le_lem_15 (g : ℤ[X]) (x : ℤ) :
    |((g.eval x : ℤ) : ℝ)| ≤
      (∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)|) * (|(x : ℝ)| + 1) ^ g.natDegree := by
  rw [eval_eq_sum_range, sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h0 := abs_nonneg (x : ℝ)
  calc |(x : ℝ)| ^ i ≤ (|(x : ℝ)| + 1) ^ i := pow_le_pow_left₀ h0 (by linarith) i
    _ ≤ (|(x : ℝ)| + 1) ^ g.natDegree :=
      pow_le_pow_right₀ (by linarith) (by rw [mem_range] at hi; omega)

private theorem of_poly_lem_165 {K : Type*} [Field K] {h : K[X]} (hh : h.Separable)
    (a : K) : (h.comp (X + C a)).Separable := by
  have hc := IsCoprime.map hh (compRingHom (X + C a))
  unfold Separable
  rw [derivative_comp]
  simpa using hc

private theorem of_poly_complex_lem_29 {h : ℂ[X]} (hh : h ≠ 0) {a b : ℂ}
    (hab : 2 * ∑ w ∈ h.roots.toFinset, ‖w‖ < ‖a - b‖) :
    IsCoprime (h.comp (X + C a)) (h.comp (X + C b)) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  by_contra hcon
  simp only [ne_eq, not_or, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [coe_aeval_eq_eval] at h1 h2
  simp only [eval_comp, eval_add, eval_X, eval_C] at h1 h2
  have hle : ∀ w : ℂ, h.eval w = 0 → ‖w‖ ≤ ∑ w ∈ h.roots.toFinset, ‖w‖ := fun w hw =>
    single_le_sum (f := fun w => ‖w‖) (fun w _ => norm_nonneg w)
      (Multiset.mem_toFinset.2 ((mem_roots hh).2 hw))
  have hsub : a - b = (z + a) - (z + b) := by ring
  have := norm_sub_le (z + a) (z + b)
  rw [← hsub] at this
  linarith [hle _ h1, hle _ h2]

theorem aux_lem_5214 : auxDef_3797 := by
  intro h_step_3470 f hf
  classical
  set h : ℂ[X] := f.map (Int.castRingHom ℂ) with h_step_20419
  have h_step_20136 : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = h := by
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  have hsep : h.Separable := h_step_20136 ▸ hf.map
  have aux_sym_8602 : h ≠ 0 := hsep.ne_zero
  set aux_sym_7579 := ∑ w ∈ h.roots.toFinset, ‖w‖
  refine ⟨⌈2 * aux_sym_7579⌉₊ + 1, Nat.succ_pos _, fun J => ?_⟩
  set l := ⌈2 * aux_sym_7579⌉₊ + 1 with h_step_6068
  have hl : 2 * aux_sym_7579 < l := by
    rw [h_step_6068]; push_cast; linarith [Nat.le_ceil (2 * aux_sym_7579)]
  set g : ℤ[X] := ∏ i ∈ range J, f.comp (X + C ((i * l : ℕ) : ℤ)) with h_step_39327
  have h_step_46364 : g.map (Int.castRingHom ℂ) = ∏ i ∈ range J, h.comp (X + C ((i : ℂ) * l)) := by
    simp [g, h, Polynomial.map_prod, Polynomial.map_comp]
  have hg : (g.map (Int.castRingHom ℚ)).Separable := by
    rw [← separable_map (algebraMap ℚ ℂ), Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ), h_step_46364]
    apply separable_prod'
    · intro x _ y _ hxy
      apply of_poly_complex_lem_29 aux_sym_8602
      have hxy' : (1 : ℝ) ≤ |(x : ℝ) - y| := by
        have := Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne hxy : (x : ℤ) ≠ y))
        exact_mod_cast this
      have heq : (x : ℂ) * l - (y : ℂ) * l = (((x : ℝ) - y) * l : ℝ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      nlinarith
    · intro x _
      exact of_poly_lem_165 hsep _
  obtain ⟨c, hc, hcb⟩ := h_step_3470 g hg 1 one_pos
  set D := g.natDegree
  set S := ∑ i ∈ range (D + 1), |(g.coeff i : ℝ)|
  refine ⟨max (S * 2 ^ D / c) S, fun m P hP hnz => ?_⟩
  set N : ℕ → ℕ := fun i => (f.eval (m + ((i * l : ℕ) : ℤ))).natAbs with h_step_11421
  have hN : ∀ i < J, N i ≠ 0 := fun i hi => Int.natAbs_ne_zero.2 (hnz i hi)
  have hgm : g.eval m = ∏ i ∈ range J, f.eval (m + ((i * l : ℕ) : ℤ)) := by
    simp [g, eval_prod, eval_comp]
  have h_step_26496 : (g.eval m).natAbs = ∏ i ∈ range J, N i := by
    rw [hgm]; exact map_prod Int.natAbsHom _ _
  have h_step_39012 : |((g.eval m : ℤ) : ℝ)| = ∏ i ∈ range J, (N i : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, h_step_26496]; push_cast; rfl
  have h_step_40890 : {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} =
      {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} := by
    apply filter_congr
    intro i _
    simp only [N, ← Int.natCast_dvd, Nat.cast_pow]
  have h_step_2030 := prime_prod_le_lem_4 N J hN P hP
  rw [← h_step_39012, ← h_step_26496] at h_step_2030
  rw [h_step_40890]
  set j := #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  set R := (aux_sym_9553 (g.eval m).natAbs : ℝ)
  have hR1 : 1 ≤ R := Nat.one_le_cast.2 (aux_lt_lem_226 _)
  have h_step_48230 : 0 ≤ P ^ j := pow_nonneg (by linarith) _
  have aux_sym_10764 := eval_le_lem_15 g m
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  by_cases hm : m = 0
  · subst hm
    calc P ^ j ≤ P ^ j * R := le_mul_of_one_le_right h_step_48230 hR1
      _ ≤ |((g.eval 0 : ℤ) : ℝ)| := h_step_2030
      _ ≤ S * (|((0 : ℤ) : ℝ)| + 1) ^ D := aux_sym_10764
      _ = S := by simp
      _ ≤ max (S * 2 ^ D / c) S := le_max_right _ _
      _ = max (S * 2 ^ D / c) S * (|((0 : ℤ) : ℝ)| + 1) ^ 2 := by simp
  · set t := |(m : ℝ)| with h_step_26333
    have ht : 1 ≤ t := by
      rw [h_step_26333, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have hgne : g.eval m ≠ 0 := by
      rw [hgm]; exact prod_ne_zero_iff.2 fun i hi => hnz i (mem_range.1 hi)
    have hc' := hcb m hm hgne
    set u := t ^ ((D : ℝ) - 1 - 1) with h_step_24134
    have hu : 0 < u := Real.rpow_pos_of_pos (by linarith) _
    have h_step_13995 : t ^ D = u * t ^ 2 := by
      rw [h_step_24134, ← Real.rpow_natCast, ← Real.rpow_natCast t 2, ← Real.rpow_add (by linarith)]
      congr 1; ring
    have h2t : (t + 1) ^ D ≤ 2 ^ D * t ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) D
    have main : P ^ j * c * u ≤ S * 2 ^ D * t ^ 2 * u :=
      calc P ^ j * c * u = P ^ j * (c * u) := by ring
        _ ≤ P ^ j * R := mul_le_mul_of_nonneg_left hc' h_step_48230
        _ ≤ |((g.eval m : ℤ) : ℝ)| := h_step_2030
        _ ≤ S * (t + 1) ^ D := aux_sym_10764
        _ ≤ S * (2 ^ D * t ^ D) := mul_le_mul_of_nonneg_left h2t hS
        _ = S * 2 ^ D * t ^ 2 * u := by rw [h_step_13995]; ring
    have aux_sym_1678 : P ^ j * c ≤ S * 2 ^ D * t ^ 2 := le_of_mul_le_mul_right main hu
    calc P ^ j = P ^ j * c / c := by field_simp
      _ ≤ S * 2 ^ D * t ^ 2 / c := div_le_div_of_nonneg_right aux_sym_1678 hc.le
      _ = S * 2 ^ D / c * t ^ 2 := by ring
      _ ≤ S * 2 ^ D / c * (t + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2)
          (by positivity)
      _ ≤ max (S * 2 ^ D / c) S * (t + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end AuxNs3019
