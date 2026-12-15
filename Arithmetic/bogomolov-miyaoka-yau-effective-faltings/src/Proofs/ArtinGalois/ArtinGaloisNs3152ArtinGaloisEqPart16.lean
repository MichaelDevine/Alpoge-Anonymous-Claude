import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_5776 : IsArtinGaloisEqPred2194 := by
  intro hC hK hD L Ω F _ _ _ _ _ _ b S V hb hV β hβ C g g' a ha a' ha' matrix_linear_le_lem_2040 s2 polynomial_rings_le_lem_1078 s1 r hr
  have k := hK L Ω F b S V hb hV
  have mvpoly_poly_tot_deg_exists_lem_18 : V.red β.1 a ≠ 0 := fun h0 => by rw [h0, Place.artin_galois_eq_zero_lem_4] at matrix_linear_le_lem_2040; exact zero_ne_one matrix_linear_le_lem_2040
  have ra' : V.red (S.matrix_linear_eq_lem_3368 β).1 a' ≠ 0 := fun h0 => by rw [h0, Place.artin_galois_eq_zero_lem_4] at polynomial_rings_le_lem_1078; exact zero_ne_one polynomial_rings_le_lem_1078
  have hu : a + a' ∈ V.Loc β C := (coreArithmeticDef_346 V hC β C).add_mem ha ha'
  have e1 : V.red β.1 (a + a') = V.red β.1 a := by
    rw [hV.zmod_le_lem_42 _ _ _ ha.2.1 ha'.2.1, (hV.core_arithmetic_eq_zero_lem_196 _ _ s1.le).2 s1, add_zero]
  have e2 : V.red (S.matrix_linear_eq_lem_3368 β).1 (a + a') = V.red (S.matrix_linear_eq_lem_3368 β).1 a' := by
    rw [hV.zmod_le_lem_42 _ _ _ ha.2.2 ha'.2.2, (hV.core_arithmetic_eq_zero_lem_196 _ _ s2.le).2 s2, zero_add]
  have u1 := (hV.core_arithmetic_iff_lem_1046 hu.2.1).2 (e1 ▸ mvpoly_poly_tot_deg_exists_lem_18)
  have core_arithmetic_eq_lem_20322 := (hV.core_arithmetic_iff_lem_1046 hu.2.2).2 (e2 ▸ ra')
  have u0 : a + a' ≠ 0 := fun h => by simp [h] at u1
  have hs := g.slope _ u0
  rw [if_pos hβ, k.matrix_linear_eq_of_ideal_lem_72 β _ 1 (by simpa using u1), k.matrix_linear_eq_of_ideal_lem_72 (S.matrix_linear_eq_lem_3368 β) _ 1 (by simpa using core_arithmetic_eq_lem_20322), one_smul, e1, e2, matrix_linear_le_lem_2040,
    polynomial_rings_le_lem_1078] at hs
  obtain ⟨c, c0, hc⟩ := hD Ω F C (a + a') 2 ![r, 1, a] u0 (fun x hx => ⟨hu.1 x hx, fun j => by
    fin_cases j
    exacts [hr.1 x hx, (coreArithmeticDef_346 V hC β C).one_mem.1 x hx, ha.1 x hx]⟩) hs
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => b (c j)) Finset.univ_nonempty
  have val_lt_lem_128 : 0 < b (c j) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 c0
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (hj i (Finset.mem_univ _))
  have le : ∀ i, b (c i / c j) ≤ 1 := fun i => by rw [map_div₀]; exact (div_le_one₀ val_lt_lem_128).2 (hj i (Finset.mem_univ _))
  have one : ∃ i, b (c i / c j) = 1 := ⟨j, by rw [map_div₀, div_self val_lt_lem_128.ne']⟩
  have hc' : ∀ x, C x → x.suppSumProdDef 0 ((algebraMap Ω F (c 0 / c j) * r + algebraMap Ω F (c 1 / c j) +
      algebraMap Ω F (c 2 / c j) * a) / (a + a')) := fun x hx => by
    have := x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.artin_galois_eq_lem_1500 hC.val_fld_270 (c j)⁻¹) (hc x hx)
    rw [add_zero] at this
    convert this using 1
    rw [Fin.sum_univ_three]
    simp only [Algebra.smul_def, map_div₀, map_inv₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have cm := fun i => matrix_linear_mem_lem_1210 V hC hV β C (le i)
  obtain ⟨d, hd⟩ : ∃ d : Fin 3 → Ω, ∀ i, c i / c j = d i := ⟨_, fun _ => rfl⟩
  simp only [hd] at le one hc' cm
  set N := algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) + algebraMap Ω F (d 2) * a with hN
  let R := coreArithmeticDef_346 V hC β C
  have h_eq_hyp_1912 : N ∈ V.Loc β C := R.add_mem (R.add_mem (R.mul_mem (cm 0) hr) (cm 1)) (R.mul_mem (cm 2) ha)
  have hr' : N / (a + a') ∈ V.Loc β C :=
    ⟨hc', by rw [map_div₀, u1, div_one]; exact h_eq_hyp_1912.2.1, by rw [map_div₀, core_arithmetic_eq_lem_20322, div_one]; exact h_eq_hyp_1912.2.2⟩
  have hq : (a + a') * (N / (a + a')) = N := mul_div_cancel₀ _ u0
  generalize N / (a + a') = q at hr' hq
  rcases (le 0).lt_or_eq with h | h
  · exfalso
    have matrix_linear_le_lem_2338 : ∀ (i) (y z : F), V.v i y < 1 → V.v i z ≤ 1 → V.v i (y * z) < 1 := fun i y z h1 h2 => by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
    have l1 := matrix_linear_le_lem_2338 β.1 _ r (by rwa [hV.ext]) hr.2.1
    have sqrtNormIntegralDef := matrix_linear_le_lem_2338 (S.matrix_linear_eq_lem_3368 β).1 _ r (by rwa [hV.ext]) hr.2.2
    have polynomial_rings_not_lem_24 := matrix_linear_le_lem_2338 _ _ _ s2 (cm 2).2.2
    have finrank_log_ne_zero_of_inf_place_lem := artin_galois_prop_lem_1614 hC hV (β := S.matrix_linear_eq_lem_3368 β) ⟨hu.2.2, Or.inr (e2 ▸ polynomial_rings_le_lem_1078.ge)⟩ hr'.2.2 (g'.value q (by rwa [core_arithmetic_eq_lem_23090])).1
    have m : b (d 1) < 1 := (artin_galois_iff_lem_546 (β := S.matrix_linear_eq_lem_3368 β) hC hb hV).1 (by
      convert artin_galois_prop_lem_588 hC hV (artin_galois_prop_lem_588 hC hV finrank_log_ne_zero_of_inf_place_lem (artin_galois_eq_lem_1008 hV sqrtNormIntegralDef)) (artin_galois_eq_lem_1008 hV polynomial_rings_not_lem_24) using 1
      rw [hq, hN]; ring)
    have core_arithmetic_exists_lem_182 : V.v (S.matrix_linear_eq_lem_3368 β).1 q < 1 := by
      have := Valuation.map_add_lt _ (Valuation.map_add_lt _ sqrtNormIntegralDef ((hV.ext _ _).trans_lt m)) polynomial_rings_not_lem_24
      rwa [mul_comm a, ← hN, ← hq, map_mul, core_arithmetic_eq_lem_20322, one_mul] at this
    have polynomialRingsDef_1212 : V.PolynomialRingsNs2168 β q := (polynomial_rings_iff_lem_258 hC).2 ⟨hr'.2.1, (g.value q hr').1, by
      rw [core_arithmetic_eq_lem_15978 hb g g' hr']; exact ((polynomial_rings_iff_lem_258 hC).1 (artin_galois_eq_lem_1008 hV core_arithmetic_exists_lem_182)).2.2⟩
    have witt_subspace_eq_lem_336 : V.v β.1 (q - algebraMap Ω F (d 2)) < 1 := by
      have := Valuation.map_sub_lt _ (Valuation.map_add_lt _ l1 ((hV.ext _ _).trans_lt m)) (matrix_linear_le_lem_2338 _ _ _ s1 (cm 2).2.1)
      have matrix_linear_eq_lem_9940 : algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) - a' * algebraMap Ω F (d 2) =
          (a + a') * (q - algebraMap Ω F (d 2)) := by rw [mul_sub, hq, hN]; ring
      rwa [matrix_linear_eq_lem_9940, map_mul, u1, one_mul] at this
    have n : b (d 2) < 1 := (artin_galois_iff_lem_546 (β := β) hC hb hV).1 (by simpa using artin_galois_prop_lem_588 hC hV polynomialRingsDef_1212 (artin_galois_eq_lem_1008 hV witt_subspace_eq_lem_336))
    obtain ⟨i, hi⟩ := one
    fin_cases i
    exacts [h.ne hi, m.ne hi, n.ne hi]
  · have d0 : algebraMap Ω F (d 0) ≠ 0 := (_root_.map_ne_zero _).2 fun h0 => by simp [h0] at h
    have im := matrix_linear_mem_lem_1210 V hC hV β C (c := (d 0)⁻¹) (by simp [h])
    refine ⟨-(d 1) / d 0, by simpa [h] using le 1, _, R.mul_mem (R.sub_mem hr' (cm 2)) im, _, R.mul_mem hr' im, ?_⟩
    simp only [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -hq - hN

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
