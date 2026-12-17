module
public import Proofs.Polynomial.PolyPrimeComplex
public import Proofs.NumberField.NumberFieldPolyRingHomEq4

@[expose] public section

namespace AuxNs482

open aux_sym_4157 AuxNs3019 Polynomial NumberField IsDedekindDomain Module

private lemma aux_eq_lem_8207 (q : ℚ) : ht q = Height.logHeight₁ q := by
  simp [ht, Module.finrank_self]

private lemma log_eq_lem_61 (m : ℤ) : ht (m : ℚ) = Real.log (max |(m : ℝ)| 1) := by
  rw [aux_eq_lem_8207, Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast, Nat.cast_max,
    Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]

private lemma log_eq_lem_54 {a b : ℤ} (hb : b ≠ 0) (h : Int.gcd a b = 1) :
    ht ((a : ℚ) / b) = Real.log (max |(a : ℝ)| |(b : ℝ)|) := by
  wlog aux_sym_989 : 0 < b generalizing a b
  · have := this (a := -a) (b := -b) (by omega) (by simpa using h) (by omega)
    simpa [neg_div_neg_eq] using this
  have hc : Nat.Coprime a.natAbs b.natAbs := h
  have hden := Rat.den_div_eq_of_coprime aux_sym_989 hc
  have hd : ((((a : ℚ) / b).den : ℕ) : ℝ) = |(b : ℝ)| := by
    rw [abs_of_pos (by exact_mod_cast aux_sym_989)]; exact_mod_cast hden
  rw [aux_eq_lem_8207, Rat.logHeight₁_eq_log_max, Rat.num_div_eq_of_coprime aux_sym_989 hc, Nat.cast_max, hd,
    Nat.cast_natAbs, Int.cast_abs]

private lemma complex_eq_of_poly_lem_2 (n : ℕ) (f : ℤ[X]) :
    polyDef_22 (AlgebraicClosure ℚ) n (f.map (Int.castRingHom ℚ)) = polyDef_22 ℂ n f := by
  have aux_sym_8921 : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hsplit : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
    IsAlgClosed.splits _
  have h_step_5657 := hsplit.image_rootSet (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
  have hC : (f.map (Int.castRingHom ℚ)).rootSet ℂ = f.rootSet ℂ := by
    rw [← algebraMap_int_eq]; exact rootSet_map _ _ f
  unfold polyDef_22
  rw [aux_sym_8921, ← hC, ← h_step_5657]
  congr 1
  exact (Set.ncard_image_of_injective _
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom.injective).symm

private lemma eq_of_poly_lem_245 (n : ℕ) (f : ℤ[X]) (x y : ℤ) :
    auxDef_426 n (f.map (Int.castRingHom ℚ)) (x : ℚ) (y : ℚ) = ((auxDef_426 n f x y : ℤ) : ℚ) := by
  simp [auxDef_426, coeff_map]

private lemma eq_of_poly_lem_112 {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (g a b : R) :
    auxDef_426 n f (g * a) (g * b) = g ^ n * auxDef_426 n f a b := by
  unfold auxDef_426
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hg : g ^ n = g ^ i * g ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [hg, mul_pow, mul_pow]
  ring

private lemma coeff_eq_of_poly_lem_45 {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x : R) :
    auxDef_426 n f x 0 = f.coeff n * x ^ n := by
  unfold auxDef_426
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_eq_right]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)), mul_zero]

private lemma aux_le_lem_6587 {d m : ℤ} {n : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (h : d ^ n ∣ m) :
    |(d : ℝ)| ≤ |(m : ℝ)| := by
  have h1 : d.natAbs ^ n ∣ m.natAbs := by
    rw [← Int.natAbs_pow]; exact Int.natAbs_dvd_natAbs.mpr h
  have h2 : d.natAbs ≤ m.natAbs :=
    (Nat.le_self_pow hn _).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hm) h1)
  have h3 : (d.natAbs : ℝ) ≤ m.natAbs := by exact_mod_cast h2
  simpa [Nat.cast_natAbs, Int.cast_abs] using h3

private lemma of_finset_lem_291 (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (x : ℤ) :
    AuxNs6231 S (x : ℚ) := fun v _ => by
  simpa using v.valuation_le_one (K := ℚ) (x : 𝓞 ℚ)

def auxDef_13885 (c : ℕ → ℕ) (n : ℕ) : ℕ := 3 + c n * (n + 3)

theorem aux_le_lem_5624 {c c' : ℕ → ℕ} (h : ∀ n, c n ≤ c' n) (n : ℕ) :
    auxDef_13885 c n ≤ auxDef_13885 c' n :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (h n)) 3

theorem computable_lem_130 {c : ℕ → ℕ} (hc : Computable c) : Computable (auxDef_13885 c) :=
  Primrec.nat_add.to_comp.comp (Computable.const 3)
    (Primrec.nat_mul.to_comp.comp hc (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 3)))

theorem aux_lem_33446 {c : ℕ → ℕ} (hc : ∀ n, 3 ≤ n → numberFieldPolyFinrankDef_22 1 n 1 (c n)) :
    auxDef_10317 (auxDef_13885 c) := by
  intro n hn f h_step_30869 hroots H m x y hH hm hxy
  have hcc := hc n hn
  have hc0 : (0 : ℝ) ≤ (c n : ℝ) := Nat.cast_nonneg _
  unfold auxDef_13885
  push_cast
  set L := Real.log (max (max H |(m : ℝ)|) 2) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (le_max_right _ _)
  have h_step_11388 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have h_step_49257 : |(m : ℝ)| ≤ max (max H |(m : ℝ)|) 2 := (le_max_right _ _).trans (le_max_left _ _)
  have h_step_27957 : Real.log |(m : ℝ)| ≤ L := Real.log_le_log (by linarith) h_step_49257
  have aux_sym_1930 : n ≠ 0 := by omega
  have aux_sym_7077 : 0 ≤ (c n : ℝ) * ((n : ℝ) + 3) := by positivity
  by_cases hy : y = 0
  · subst hy
    rw [coeff_eq_of_poly_lem_45] at hxy
    have hdvd : x ^ n ∣ m := ⟨f.coeff n, by rw [← hxy]; ring⟩
    have hx := aux_le_lem_6587 aux_sym_1930 hm hdvd
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow aux_sym_1930, mul_zero] at hxy
      exact hm hxy.symm
    have hxpos : 0 < |(x : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx0)
    rw [Int.cast_zero, abs_zero, max_eq_left (abs_nonneg _)]
    calc Real.log |(x : ℝ)| ≤ Real.log |(m : ℝ)| := Real.log_le_log hxpos hx
      _ ≤ L := h_step_27957
      _ ≤ (3 + (c n : ℝ) * (n + 3)) * L := by nlinarith
  · set g : ℕ := Int.gcd x y with hg
    have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right x hy
    obtain ⟨a, ha⟩ : (g : ℤ) ∣ x := Int.gcd_dvd_left x y
    obtain ⟨b, hb⟩ : (g : ℤ) ∣ y := Int.gcd_dvd_right x y
    have hab : Int.gcd a b = 1 := by
      have h1 : g = g * Int.gcd a b := by
        conv_lhs => rw [hg, ha, hb]
        rw [Int.gcd_mul_left]
        simp
      exact (Nat.eq_of_mul_eq_mul_left hg0 (h1.symm.trans (mul_one g).symm))
    have aux_sym_989 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      exact hy hb
    have hdvd : (g : ℤ) ^ n ∣ m := by
      rw [← hxy, ha, hb, eq_of_poly_lem_112]
      exact dvd_mul_right _ _
    have hgm : (g : ℝ) ≤ |(m : ℝ)| := by simpa using aux_le_lem_6587 aux_sym_1930 hm hdvd
    have h_step_25605 : (0 : ℝ) < g := by exact_mod_cast hg0
    have key := hcc ℚ (Module.finrank_self ℚ) (f.map (Int.castRingHom ℚ))
      (by rwa [natDegree_map_eq_of_injective (RingHom.injective_int _)])
      (by rw [complex_eq_of_poly_lem_2]; exact hroots)
      (fun i => by simpa [coeff_map] using isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := f.coeff i))
      ∅ (m : ℚ) 1 (x : ℚ) (y : ℚ) (by exact_mod_cast hm) ⟨one_ne_zero, fun v _ => map_one _⟩
      (by exact_mod_cast hy) (of_finset_lem_291 _ x) (of_finset_lem_291 _ y)
      (by rw [eq_of_poly_lem_245, hxy, mul_one])
    have h_step_36023 : ∀ i, ht ((f.map (Int.castRingHom ℚ)).coeff i) =
        Real.log (max |(f.coeff i : ℝ)| 1) := fun i => by
      rw [coeff_map, eq_intCast, log_eq_lem_61]
    have h_step_54353 : 0 ≤ polyFinsetCoeffDef_5 (f.map (Int.castRingHom ℚ)) :=
      Finset.sum_nonneg fun i _ => by rw [h_step_36023]; exact Real.log_nonneg (le_max_right _ _)
    have hX : polyFinsetCoeffDef_5 (f.map (Int.castRingHom ℚ)) ≤ (n + 1) * L := by
      unfold polyFinsetCoeffDef_5
      have hd : (f.map (Int.castRingHom ℚ)).natDegree ≤ n := by
        rwa [natDegree_map_eq_of_injective (RingHom.injective_int _)]
      calc _ ≤ ∑ i ∈ Finset.range ((f.map (Int.castRingHom ℚ)).natDegree + 1), L :=
            Finset.sum_le_sum fun i _ => by
              rw [h_step_36023]
              refine Real.log_le_log (lt_max_of_lt_right one_pos) (max_le ?_ ?_)
              · exact (hH i).trans ((le_max_left _ _).trans (le_max_left _ _))
              · exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)
        _ = ((f.map (Int.castRingHom ℚ)).natDegree + 1) * L := by simp
        _ ≤ (n + 1) * L := by
          have h : (((f.map (Int.castRingHom ℚ)).natDegree : ℕ) : ℝ) ≤ n := by exact_mod_cast hd
          exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h_step_15711 : ht (m : ℚ) ≤ L := by
      rw [log_eq_lem_61]
      refine Real.log_le_log (lt_max_of_lt_right one_pos) (max_le h_step_49257 ?_)
      exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)
    have hS : aux_decl_841 (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) = 0 := by simp [aux_decl_841]
    rw [hS, NumberField.discr_rat] at key
    simp only [Int.cast_one, abs_one, Real.log_one, add_zero, zero_add] at key
    have hq : (x : ℚ) / y = (a : ℚ) / b := by
      rw [ha, hb]; push_cast
      exact mul_div_mul_left _ _ (by exact_mod_cast hg0.ne')
    rw [hq, log_eq_lem_54 aux_sym_989 hab] at key
    have h_step_52482 : 0 < max |(a : ℝ)| |(b : ℝ)| :=
      lt_max_of_lt_right (abs_pos.mpr (Int.cast_ne_zero.mpr aux_sym_989))
    have hmax : max |(x : ℝ)| |(y : ℝ)| = g * max |(a : ℝ)| |(b : ℝ)| := by
      rw [ha, hb]; push_cast
      rw [abs_mul, abs_mul, abs_of_pos h_step_25605]
      exact (mul_max_of_nonneg _ _ h_step_25605.le).symm
    rw [hmax, Real.log_mul h_step_25605.ne' h_step_52482.ne']
    have h_step_28347 : Real.log g ≤ L := (Real.log_le_log h_step_25605 hgm).trans h_step_27957
    have h_step_31711 : (c n : ℝ) * (1 + polyFinsetCoeffDef_5 (f.map (Int.castRingHom ℚ))) ≤ (c n : ℝ) * ((n + 3) * L) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    nlinarith

end AuxNs482
