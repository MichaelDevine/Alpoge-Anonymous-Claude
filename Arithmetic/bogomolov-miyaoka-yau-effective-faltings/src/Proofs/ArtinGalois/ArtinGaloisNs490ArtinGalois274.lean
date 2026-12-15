import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

theorem artin_galois_prop_lem_274 {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    (D : Derivation ℤ L M) (O : ValuationSubring L) (s : Set L) {a u : L}
    (ha : a ∈ O) (hu : u ∈ O) (hus : u ∈ Subfield.closure s) : CoreArithmeticNs2844 O D s (a • D u) :=
  AddSubgroup.subset_closure ⟨a, ha, u, hu, hus, rfl⟩

theorem artin_galois_prop_lem_2162 {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    (D : Derivation ℤ L M) (O : ValuationSubring L) (s : Set L) {η : M}
    (h : CoreArithmeticNs2844 O D s η) (m : ℤ) : CoreArithmeticNs2844 O D s ((m : L) • η) := by
  rw [Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ h m

theorem artin_galois_mem_lem_716 {L : Type} [Field L] (O : ValuationSubring L) {x : L}
    (hx : x ∈ O) (p : ℤ[X]) : aeval x p ∈ O := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast]
    exact mul_mem (intCast_mem O c) (pow_mem hx n)

theorem artin_galois_mem_lem_440 {L : Type} [Field L] (O : ValuationSubring L) {y : L}
    (h : y ^ 2 ∈ O) : y ∈ O := by
  rw [← O.valuation_le_one_iff, map_pow] at h
  rw [← O.valuation_le_one_iff]
  exact (pow_le_one_iff (by norm_num)).1 h

theorem deriv_eq_lem_106 {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    (D : Derivation ℤ L M) {x y : L} (G : ℤ[X]) (h : y ^ 2 = aeval x G) :
    (2 * y) • D y = aeval x (derivative G) • D x := by
  have h' := congrArg D h
  rw [D.leibniz_pow, D.map_aeval, ← Nat.cast_smul_eq_nsmul L, smul_smul] at h'
  simpa using h'

theorem artin_galois_prop_of_deriv_lem_4 {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    (D : Derivation ℤ L M) (O : ValuationSubring L) (s : Set L) {x y A B r : L} (G : ℤ[X])
    (hy : y ≠ 0) (hG : y ^ 2 = aeval x G) (hA : A ∈ O) (hB : B ∈ O) (hx : x ∈ O)
    (h_mem_hyp_2612 : y ∈ O) (hxs : x ∈ Subfield.closure s) (core_arithmetic_eq_lem_9086 : y ∈ Subfield.closure s)
    (coreArithmeticDef_2274 : A * aeval x G + B * aeval x (derivative G) = r) : CoreArithmeticNs2844 O D s ((r / y) • D x) := by
  have hd := deriv_eq_lem_106 D G hG
  have e1 : (2 * B) • D y = (B / y * aeval x (derivative G)) • D x := by
    rw [show (B / y * aeval x (derivative G)) • D x = (B / y) • ((2 * y) • D y) by
      rw [hd, smul_smul], smul_smul]
    congr 1
    field_simp
  have e : (r / y) • D x = (A * y) • D x + (2 * B) • D y := by
    rw [e1, ← add_smul]
    congr 1
    rw [← coreArithmeticDef_2274, ← hG]
    field_simp
  rw [e]
  have h2 : (2 : L) ∈ O := by simp
  exact add_mem (artin_galois_prop_lem_274 D O s (mul_mem hA h_mem_hyp_2612) hx hxs)
    (artin_galois_prop_lem_274 D O s (mul_mem h2 hB) h_mem_hyp_2612 core_arithmetic_eq_lem_9086)

theorem artin_galois_prop_lem_644 {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    (D : Derivation ℤ L M) (O : ValuationSubring L) {x y w r : L} (n : ℕ) (hn : 0 < n)
    (hy : y ≠ 0) (hw : w ≠ 0) (h1 : y ^ 2 = x ^ 3 - 2) (h2 : w ^ 2 = aeval x (artin_galois_eq_lem_34 n))
    (hx : x ∉ O) (hr : r ∈ O) :
    CoreArithmeticNs2844 O D {x, y, w} ((r / y) • D x) ∧ CoreArithmeticNs2844 O D {x, y, w} ((r / (y * w)) • D x) := by
  set v := O.valuation with core_arithmetic_eq_lem_15176
  have hle : ∀ z : L, z ∈ O → v z ≤ 1 := fun z hz => (O.valuation_le_one_iff z).2 hz
  have hvx : 1 < v x := lt_of_not_ge (fun h => hx ((O.valuation_le_one_iff x).1 h))
  have h_step_hyp_39212 : (2 : L) ∈ O := by simp
  have h_mem_hyp_2068 : (3 : L) ∈ O := by simp
  have h_mem_hyp_176 : (6 : L) ∈ O := by simp
  have hx3 : 1 < v x ^ 3 := (one_lt_pow_iff (by norm_num)).2 hvx
  have hy2 : v (y ^ 2) = v x ^ 3 := by
    rw [h1, v.map_sub_eq_of_lt_left (lt_of_le_of_lt (hle 2 h_step_hyp_39212) (by rwa [map_pow])), map_pow]
  have core_arithmetic_eq_lem_23628 : v (y ^ 2 + 6) = v (y ^ 2) :=
    v.map_add_eq_of_lt_left (lt_of_le_of_lt (hle 6 h_mem_hyp_176) (hy2 ▸ hx3))
  have h_ne_zero_hyp_1786 : y ^ 2 + 6 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at core_arithmetic_eq_lem_23628
    rw [← core_arithmetic_eq_lem_23628] at hy2
    exact absurd hx3 (by rw [← hy2]; exact not_lt.2 zero_le)
  have hu : y ^ 2 / (y ^ 2 + 6) ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, core_arithmetic_eq_lem_23628, div_self (by simpa using pow_ne_zero 2 hy)]
  have hq : x / y ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀]
    have hvy : 0 < v y := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hy)
    rw [div_le_one₀ hvy]
    have : v x ^ 2 ≤ v y ^ 2 := by
      rw [← map_pow v y, hy2]
      exact pow_le_pow_right₀ hvx.le (by norm_num)
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 this
  have hwi : w⁻¹ ∈ O := by
    have h_step_hyp_29478 : v (x - 3) = v x := v.map_sub_eq_of_lt_left (lt_of_le_of_lt (hle 3 h_mem_hyp_2068) hvx)
    have deriv_coeff_nat_deg_le_lem_6 : 1 < v ((x - 3) ^ n) := by
      rw [map_pow, h_step_hyp_29478]
      exact (one_lt_pow_iff (Nat.pos_iff_ne_zero.1 hn)).2 hvx
    have core_arithmetic_exists_lem_718 : 1 < v w ^ 2 := by
      rw [← map_pow, h2]
      simp only [artin_galois_eq_lem_34, map_add, map_pow, map_sub, aeval_X, map_one, map_ofNat]
      rwa [v.map_add_eq_of_lt_left (by rwa [map_one])]
    have hw1 : 1 < v w := (one_lt_pow_iff (by norm_num)).1 core_arithmetic_exists_lem_718
    rw [← O.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ hw1.le
  have hd : (2 * y) • D y = (3 * x ^ 2) • D x := by
    have matrix_linear_eq_lem_2406 : aeval x (2 : ℤ[X]) = 2 := by simpa using aeval_natCast x 2
    have polynomial_rings_eq_lem_5864 : aeval x (3 : ℤ[X]) = 3 := by simpa using aeval_natCast x 3
    have := deriv_eq_lem_106 D (X ^ 3 - 2 : ℤ[X]) (x := x) (y := y) (by simp [h1, matrix_linear_eq_lem_2406])
    simpa [polynomial_rings_eq_lem_5864] using this
  have hl := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy] at hl
  have key : (2 * y ^ 2) • D (x / y) = (-(y ^ 2 + 6) / y) • D x := by
    calc (2 * y ^ 2) • D (x / y) = (2 * y) • (y • D (x / y)) := by rw [smul_smul]; ring_nf
      _ = (2 * y) • (D x - (x / y) • D y) := by rw [hl, add_sub_cancel_left]
      _ = (2 * y) • D x - (x / y) • ((2 * y) • D y) := by
        rw [smul_sub, smul_smul, smul_smul, mul_comm (2 * y) (x / y)]
      _ = (-(y ^ 2 + 6) / y) • D x := by
        rw [hd, smul_smul, ← sub_smul]
        congr 1
        have hx3 : x ^ 3 = y ^ 2 + 2 := by rw [h1]; ring
        field_simp
        linear_combination (-3) * hx3
  have hc : -(2 * r) * (y ^ 2 / (y ^ 2 + 6)) ∈ O := mul_mem (neg_mem (mul_mem h_step_hyp_39212 hr)) hu
  have e : (r / y) • D x = (-(2 * r) * (y ^ 2 / (y ^ 2 + 6))) • D (x / y) := by
    rw [show -(2 * r) * (y ^ 2 / (y ^ 2 + 6)) = r / y * (-y / (y ^ 2 + 6)) * (2 * y ^ 2) by
      field_simp, mul_smul, key, smul_smul]
    congr 1
    field_simp
  have hqs : x / y ∈ Subfield.closure ({x, y, w} : Set L) :=
    div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp))
  refine ⟨?_, ?_⟩
  · rw [e]
    exact artin_galois_prop_lem_274 D O _ hc hq hqs
  · rw [show r / (y * w) = w⁻¹ * (r / y) by field_simp, mul_smul, e, smul_smul]
    exact artin_galois_prop_lem_274 D O _ (mul_mem hwi hc) hq hqs

theorem artin_galois_eq_lem_682 : IsWittSubspaceEqPred14 := by
  intro b matrix_linear_le_of_matrix_lem_2 n hn
  obtain ⟨N, hN, hsep⟩ := matrix_linear_le_of_matrix_lem_2 n hn
  obtain ⟨e, he⟩ := b.radical ℤ ((X ^ 3 - 2) * artin_galois_eq_lem_34 n) N (fun κ _ ρ hρ => by
    have h_le_hyp_10960 : ρ = Int.castRingHom κ := Subsingleton.elim _ _
    subst h_le_hyp_10960
    exact (hsep κ (by simpa using hρ)).2)
  obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.1 he
  have hNe : N ^ e ≠ 0 := pow_ne_zero e hN
  refine ⟨6 * (N ^ e).natAbs ^ 2,
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (Int.natAbs_ne_zero.2 hNe)), ?_⟩
  intro L M _ _ _ D O x y w hyw h1 h2
  have hy : y ≠ 0 := left_ne_zero_of_mul hyw
  have hw : w ≠ 0 := right_ne_zero_of_mul hyw
  have hR : ((6 * (N ^ e).natAbs ^ 2 : ℕ) : L) = ((6 * (N ^ e) ^ 2 : ℤ) : L) := by
    rw [← Int.cast_natCast]
    congr 1
    push_cast
    rw [sq_abs]
  by_cases hx : x ∈ O
  · have h_step_hyp_39212 : (2 : L) ∈ O := by simp
    have h_mem_hyp_2612 : y ∈ O := artin_galois_mem_lem_440   O (by rw [h1]; exact sub_mem (pow_mem hx 3) h_step_hyp_39212)
    have h_ideal_mem_hyp_32 : w ∈ O :=
      artin_galois_mem_lem_440 O (by                   rw [h2]; exact artin_galois_mem_lem_716 O hx _)
    have hxs : x ∈ Subfield.closure   ({x, y, w} : Set L) := Subfield.subset_closure (by simp)
    have core_arithmetic_eq_lem_9086 : y ∈ Subfield.closure ({x, y, w} : Set L) := Subfield.subset_closure (by simp)
    have hws : w ∈ Subfield.closure   ({x, y, w} : Set L) := Subfield.subset_closure (by simp)
    have matrix_linear_eq_lem_2406 : aeval x (2 : ℤ[X]) = 2 := by simpa using aeval_natCast x 2
    have polynomial_rings_eq_lem_5864 : aeval x (3 : ℤ[X]) = 3 := by simpa using aeval_natCast x 3
    refine ⟨?_, ?_⟩
    · have k := artin_galois_prop_of_deriv_lem_4               D O ({x, y, w} : Set L) (X ^ 3 - 2 : ℤ[X])
        (A := -3) (B := x)
        (r := 6) hy (by simp [h1,     matrix_linear_eq_lem_2406]) (by simp) hx hx h_mem_hyp_2612 hxs
        core_arithmetic_eq_lem_9086 (by simp [matrix_linear_eq_lem_2406, polynomial_rings_eq_lem_5864]; ring)
      have linear_recurrence_eq_lem_500 := artin_galois_prop_lem_2162         D O _ k ((N ^ e) ^ 2)
      convert linear_recurrence_eq_lem_500 using 1
      rw [smul_smul, hR]
      congr 1
      push_cast
      ring
    · have coreArithmeticDef_2274 := congrArg (aeval x) hac
      rw [map_add, map_mul (aeval     x) a, map_mul (aeval x) c, aeval_C, algebraMap_int_eq,
        eq_intCast] at coreArithmeticDef_2274
      have k := artin_galois_prop_of_deriv_lem_4               D O ({x, y, w} : Set L) ((X ^ 3 - 2) * artin_galois_eq_lem_34 n)
        (A := aeval x a) (B := aeval  x c) (r := ((N ^ e : ℤ) : L)) hyw
        (by rw [mul_pow, h1, h2];     simp [matrix_linear_eq_lem_2406]) (artin_galois_mem_lem_716 O hx a)
        (artin_galois_mem_lem_716 O                    hx c) hx (mul_mem h_mem_hyp_2612 h_ideal_mem_hyp_32) hxs (mul_mem core_arithmetic_eq_lem_9086 hws) coreArithmeticDef_2274
      have linear_recurrence_eq_lem_500 := artin_galois_prop_lem_2162         D O _ k (6 * N ^ e)
      convert linear_recurrence_eq_lem_500 using 1
      rw [smul_smul, hR]
      congr 1
      push_cast
      ring
  · exact artin_galois_prop_lem_644 D O n hn hy hw h1 h2 hx (natCast_mem O _)

end Arithmetic2.MilnorWood.ArtinGaloisNs490
