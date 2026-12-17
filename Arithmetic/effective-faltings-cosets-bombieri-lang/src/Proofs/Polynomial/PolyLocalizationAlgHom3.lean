module
public import Proofs.NumberField.NumberFieldPolyCoeff2
public import Proofs.NumberField.NumberFieldPolyFinrank6
public import Proofs.Polynomial.PolyRingHomNormLe

@[expose] public section

noncomputable section

namespace AuxNs3019

open Polynomial aux_sym_4157

def polyCoeffEvalDef_7 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α : ℝ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable →
    (∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0) → (f.map (Int.castRingHom ℝ)).eval α = 0 →
    ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (a : ℤ) (b : ℕ), 0 < b →
      1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) ≤ |α - a / b|

def auxDef_5979 (K : ℕ → ℕ → ℕ → ℕ) (e H n : ℕ) : ℕ := (K e H n + 1) * (e + 1) ^ 2 * (H + 3) ^ (e + 1)

private lemma poly_eval_eq_lem_4 {F : Type*} [Field F] (f : ℤ[X]) (a b : ℤ) (hb : (b : F) ≠ 0) :
    (aux_decl_911 f a b : F) = (b : F) ^ f.natDegree * (f.map (Int.castRingHom F)).eval ((a : F) / b) := by
  rw [eval_eq_sum_range' (n := f.natDegree + 1) (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _)),
    Finset.mul_sum, aux_decl_911]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have aux_sym_6026 : (b : F) ^ i ≠ 0 := pow_ne_zero _ hb
  rw [coeff_map, eq_intCast, div_pow, ← pow_sub_mul_pow (b : F) hi]
  field_simp

private lemma aux_le_lem_6141 (K : ℕ → ℕ → ℕ → ℕ) (e H n : ℕ) : 1 ≤ auxDef_5979 K e H n := by
  unfold auxDef_5979
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma poly_le_of_coeff_eval_lem_2 {K : ℕ → ℕ → ℕ → ℕ} (h : polyCoeffDef_47 K) {α : ℝ} {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (aux_sym_5102 : ∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0)
    (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) (aux_sym_706 : f ≠ 0) (hf2 : 2 ≤ f.natDegree) {H n : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {a b : ℤ} (hab : IsCoprime a b) (hb : 0 < b) :
    1 / ((auxDef_5979 K f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) ≤ |α - a / b| := by
  set s : ℝ := 1 / ((n : ℝ) + 1) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hc : (auxDef_5979 K f.natDegree H n : ℝ) =
      ((K f.natDegree H n : ℝ) + 1) * (((f.natDegree + 1) ^ 2 * (H + 3) ^ (f.natDegree + 1) : ℕ) : ℝ) := by
    simp only [auxDef_5979]
    push_cast
    ring
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h_step_41952 : (0 : ℝ) < b := by linarith
  have aux_sym_9197 : (1 : ℝ) ≤ auxDef_5979 K f.natDegree H n := by exact_mod_cast aux_le_lem_6141 K _ H n
  have hQ : 1 ≤ (b : ℝ) ^ (2 + s) := Real.one_le_rpow hb1 (by linarith)
  by_cases ht : 1 ≤ |α - a / b|
  · refine le_trans ?_ ht
    rw [div_le_one (by positivity)]
    nlinarith
  rw [not_le] at ht
  have h_step_52576 : aux_decl_911 f a b ≠ 0 := by
    intro h0
    have h_step_53993 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have h := poly_eval_eq_lem_4 (F := ℚ) f a b h_step_53993
    rw [h0, Int.cast_zero] at h
    exact aux_sym_5102 _ ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ h_step_53993))
  have hbF : b * aux_decl_911 f a b ≠ 0 := mul_ne_zero hb.ne' h_step_52576
  have h1 := h f hsep H n hH a b hab hbF
  have h_step_3470 : (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ) ≤ (b : ℝ) * |(aux_decl_911 f a b : ℝ)| := by
    have h : aux_sym_9553 (b * aux_decl_911 f a b).natAbs ≤ (b * aux_decl_911 f a b).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hbF) (Nat.prod_primeFactors_dvd _)
    calc (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ) ≤ ((b * aux_decl_911 f a b).natAbs : ℝ) := by
          exact_mod_cast h
      _ = (b : ℝ) * |(aux_decl_911 f a b : ℝ)| := by
          rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul, abs_of_pos h_step_41952]
  have hL := eval_le_of_poly_coeff_lem_5 aux_sym_706 le_rfl hH hα (x := (a : ℝ) / b)
    (by rw [abs_sub_comm]; exact ht.le)
  set M : ℝ := (((f.natDegree + 1) ^ 2 * (H + 3) ^ (f.natDegree + 1) : ℕ) : ℝ) with hM
  have hF : |(aux_decl_911 f a b : ℝ)| ≤ (b : ℝ) ^ f.natDegree * (M * |α - a / b|) := by
    rw [poly_eval_eq_lem_4 f a b h_step_41952.ne', abs_mul, abs_of_pos (pow_pos h_step_41952 _), abs_sub_comm α]
    exact mul_le_mul_of_nonneg_left hL (pow_pos h_step_41952 _).le
  have hE : (0 : ℝ) ≤ (f.natDegree : ℝ) - 1 - s := by
    have : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast hf2
    linarith
  have hmax : (b : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_right (le_abs_self _)
  have hP : 0 < (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) := Real.rpow_pos_of_pos h_step_41952 _
  have aux_sym_5406 : (b : ℝ) * (b : ℝ) ^ f.natDegree =
      (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * (b : ℝ) ^ (2 + s) := by
    rw [← Real.rpow_add h_step_41952, ← pow_succ', ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ K f.natDegree H n := Nat.cast_nonneg _
  have h_step_27379 : (0 : ℝ) ≤ aux_sym_9553 (b * aux_decl_911 f a b).natAbs := Nat.cast_nonneg _
  have h_step_7688 : (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * 1 ≤ (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) *
      (((K f.natDegree H n : ℝ) + 1) * M * (b : ℝ) ^ (2 + s) * |α - a / b|) :=
    calc (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * 1 ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - s) := by
          rw [mul_one]
          exact Real.rpow_le_rpow h_step_41952.le hmax hE
      _ ≤ (K f.natDegree H n : ℝ) * (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ) := h1
      _ ≤ ((K f.natDegree H n : ℝ) + 1) * (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ) := by nlinarith
      _ ≤ ((K f.natDegree H n : ℝ) + 1) * ((b : ℝ) * ((b : ℝ) ^ f.natDegree * (M * |α - a / b|))) := by
          gcongr
          exact h_step_3470.trans (mul_le_mul_of_nonneg_left hF h_step_41952.le)
      _ = ((K f.natDegree H n : ℝ) + 1) * (((b : ℝ) * (b : ℝ) ^ f.natDegree) * (M * |α - a / b|)) := by ring
      _ = _ := by rw [aux_sym_5406]; ring
  have h2 := le_of_mul_le_mul_left h_step_7688 hP
  have h_step_52482 : (0 : ℝ) < M := by rw [hM]; positivity
  rw [hc, div_le_iff₀ (mul_pos (mul_pos (by positivity) h_step_52482) (by positivity))]
  linarith

theorem aux_lem_6614 {K : ℕ → ℕ → ℕ → ℕ} (h : polyCoeffDef_47 K) :
    polyCoeffEvalDef_7 (auxDef_5979 K) := by
  intro α f hsep aux_sym_5102 hα H n hH a b hb
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hsep)
  have h_step_49229 : f.map (Int.castRingHom ℚ) ≠ 0 := fun h0 => not_separable_zero (h0 ▸ hsep)
  have aux_sym_8921 := natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective f
  have hf2 : 2 ≤ f.natDegree := by
    by_contra hlt
    rw [not_le] at hlt
    rcases Nat.lt_succ_iff.mp hlt |>.lt_or_eq with h0 | h1
    · have hfd : f.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hfd, Polynomial.map_C, eval_C] at hα
      apply aux_sym_706
      rw [eq_C_of_natDegree_eq_zero hfd]
      simpa using hα
    · have h_step_48525 : (f.map (Int.castRingHom ℚ)).degree = 1 := by
        rw [degree_eq_natDegree h_step_49229, aux_sym_8921, h1]
        rfl
      obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one h_step_48525
      exact aux_sym_5102 r hr
  have hC : (0 : ℝ) < auxDef_5979 K f.natDegree H n := by exact_mod_cast aux_le_lem_6141 K _ H n
  have hg : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hb.ne')
  obtain ⟨g, a', b', hg0, hcop, ha, hb'⟩ := Int.exists_gcd_one' hg
  have h_step_52882 : (0 : ℝ) < g := by exact_mod_cast hg0
  have h_step_19706 : (a : ℝ) = a' * g := by exact_mod_cast ha
  have h_step_25814 : ((b : ℤ) : ℝ) = b' * g := by exact_mod_cast hb'
  have h_step_2154 : (b : ℝ) = b' * g := by exact_mod_cast h_step_25814
  have h_step_7092 : 0 < b' := by
    have h : (0 : ℤ) < b' * g := by rw [← hb']; exact_mod_cast hb
    by_contra h'
    rw [not_lt] at h'
    have : (0 : ℤ) ≤ g := by exact_mod_cast hg0.le
    nlinarith
  have h_step_52990 : (0 : ℝ) < b' := by exact_mod_cast h_step_7092
  have hle : (b' : ℝ) ≤ b := by
    rw [h_step_2154]
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg0
    nlinarith
  have hab : (a : ℝ) / b = a' / b' := by
    rw [h_step_19706, h_step_2154]
    exact mul_div_mul_right _ _ h_step_52882.ne'
  calc 1 / ((auxDef_5979 K f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)))
        ≤ 1 / ((auxDef_5979 K f.natDegree H n : ℝ) * (b' : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        one_div_le_one_div_of_le (mul_pos hC (Real.rpow_pos_of_pos h_step_52990 _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h_step_52990.le hle (by positivity)) hC.le)
    _ ≤ |α - a' / b'| := poly_le_of_coeff_eval_lem_2 h hsep aux_sym_5102 hα aux_sym_706 hf2 hH
          (Int.isCoprime_iff_gcd_eq_one.mpr hcop) h_step_7092
    _ = |α - a / b| := by rw [hab]

theorem aux_lem_30663 {c : ℕ → ℕ → ℕ → ℕ} (hc : ∀ e H n, 0 < c e H n)
    (h : polyCoeffEvalDef_7 c) : auxDef_9072 := by
  intro α hα hirr ε hε
  have hint : IsIntegral ℚ α := hα.isIntegral
  have h_step_42953 : Irreducible (minpoly ℚ α) := minpoly.irreducible hint
  have h_step_11032 : ∀ r : ℚ, (minpoly ℚ α).eval r ≠ 0 := by
    intro r hr
    have h1 : minpoly ℚ α = minpoly ℚ r :=
      minpoly.eq_of_irreducible_of_monic h_step_42953 (by simpa [aeval_def] using hr) (minpoly.monic hint)
    rw [minpoly.eq_X_sub_C'] at h1
    have h2 := minpoly.aeval ℚ α
    rw [h1] at h2
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
    exact hirr ⟨r, h2.symm⟩
  obtain ⟨d, hd, hf⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ α)
  set f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α) with h_step_3303
  have aux_sym_6653 : (d : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd
  have h_step_34161 : f.map (Int.castRingHom ℚ) = C (d : ℚ) * minpoly ℚ α := by
    rw [← algebraMap_int_eq, hf, ← smul_eq_C_mul, Int.cast_smul_eq_zsmul]
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    rw [h_step_34161]
    exact ((irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr aux_sym_6653))).mpr h_step_42953).separable
  have aux_sym_5102 : ∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0 := by
    intro q
    rw [h_step_34161, eval_mul, eval_C]
    exact mul_ne_zero aux_sym_6653 (h_step_11032 q)
  have h_step_55245 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    have hfR : f.map (Int.castRingHom ℝ) = (C (d : ℚ) * minpoly ℚ α).map (algebraMap ℚ ℝ) := by
      rw [← h_step_34161, map_map]
      congr 1
    rw [hfR, eval_map_algebraMap, map_mul, aeval_C, minpoly.aeval, mul_zero]
  set H : ℕ := f.support.sup fun i => (f.coeff i).natAbs with h_step_13139
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    by_cases hi : i ∈ f.support
    · have := Finset.le_sup (f := fun i => (f.coeff i).natAbs) hi
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this
    · rw [notMem_support_iff.mp hi]
      simp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hC : (0 : ℝ) < c f.natDegree H n := by exact_mod_cast hc _ H n
  refine ⟨1 / (c f.natDegree H n : ℝ), by positivity, fun a b hb => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  calc 1 / (c f.natDegree H n : ℝ) / (b : ℝ) ^ (2 + ε) = 1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + ε)) := by
        rw [div_div]
    _ ≤ 1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        one_div_le_one_div_of_le (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)) hC.le)
    _ ≤ |α - a / b| := h α f hsep aux_sym_5102 h_step_55245 H n hH a b hb

theorem computable_lem_524 {K : ℕ → ℕ → ℕ → ℕ} (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ => auxDef_5979 K p.1 p.2.1 p.2.2 := by
  have aux_sym_5406 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have aux_sym_1264 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have he : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have he1 : Computable fun p : ℕ × ℕ × ℕ => p.1 + 1 := aux_sym_1264.comp he (Computable.const 1)
  exact hmul.comp (hmul.comp (aux_sym_1264.comp hK (Computable.const 1)) (aux_sym_5406.comp he1 (Computable.const 2)))
    (aux_sym_5406.comp (aux_sym_1264.comp hH (Computable.const 3)) he1)

end AuxNs3019
