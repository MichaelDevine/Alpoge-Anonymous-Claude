import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem matrix_linear_eq_lem_3810 : IsMatrixLinearEqPred1066 := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have sp := (T.loc.split L Ω F t₀ hB X b S M hM β).2
  obtain ⟨-, -, -, core_arithmetic_eq_lem_9840, prop_fld_68, -⟩ := hI L Ω F t₀ hB X b S M hM β
  have := hB.char
  have := MatrixLinearNs232.val_fld_5046 (k := Ω) (F := F)
  have polynomial_rings_eq_lem_4406 : b.1 2⁻¹ = 1 := by simpa [map_ofNat] using b.core_arithmetic_le_lem_50 (inv_ne_zero (two_ne_zero' L))
  obtain ⟨c, c0, c1, c2⟩ := (hM.par β).2.2 hn
  have matrix_linear_eq_lem_12938 := congrArg (M.v (S.matrix_linear_eq_lem_3368 β).1) c2
  rw [map_mul, (co _).2.2.1, mul_one, hM.ext] at matrix_linear_eq_lem_12938
  obtain ⟨ξ, rfl⟩ := hB.polynomial_rings_ne_zero_lem_2 c two_pos
  have h_step_hyp_62758 : ξ ≠ 0 := fun h => c0 (by simp [h])
  have h_eq_hyp_4026 : b.1 ξ < 1 := by
    rw [map_pow] at c1
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (by rwa [one_pow])
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have core_arithmetic_le_lem_1694 : M.par (S.matrix_linear_eq_lem_3368 β) ∈ M.ring hC β := by
    have := (hM.par (S.matrix_linear_eq_lem_3368 β)).1
    rwa [M.artin_galois_iff_lem_772] at this
  have pt : ∀ ζ, ζ ^ 2 = ξ ^ 2 → b.1 ζ = b.1 ξ → ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.ring hC β,
      b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ ∀ a' ∈ M.ring hC β,
        l (M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a') = ζ * l (a + a') := fun ζ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => by
    obtain ⟨p, ⟨p1, p2⟩, -⟩ := (co β).2.1 ζ ⟨matrix_linear_ne_zero_lem_38 ▸ h_eq_hyp_4026, fun _ => by
      rw [matrix_linear_eq_lem_12938, matrix_linear_ne_zero_lem_38, map_pow, sq]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr h_step_hyp_62758)) h_eq_hyp_4026⟩
    let U : Submodule Ω F := ⟨⟨⟨{a | p.suppSumProdDef 0 a}, hC.artinGaloisDef_482 Ω F p 0 _ _⟩, .inl rfl⟩, fun e a h => by
      simpa [Algebra.smul_def] using p.matrix_linear_le_lem_176 hC.val_eq_lem_308 (p.artin_galois_eq_lem_1500 hC.val_fld_270 e) h⟩
    have va := fun {a a'} => p.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (a := a) (b := a')
    have polynomial_rings_eq_lem_7108 := fun {a a'} => p.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (a := a) (b := a')
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := U)
      ⟨⟨fun a => p.val a.1, fun a a' => va a.2 a'.2⟩, fun e a => p.val_eq_of_prime_spectrum_ideal_lem hC e a.2⟩
    have l1 : ∀ a ∈ M.ring hC β, l a = p.val a := fun a h => LinearMap.congr_fun hl ⟨a, h.1 p p1⟩
    have core_arithmetic_ne_zero_lem_70 : p.val (M.par (S.matrix_linear_eq_lem_3368 β)) = ζ := mul_left_cancel₀ (show ζ ≠ 0 from fun h => c0 (by simp [← matrix_linear_mem_lem_1776, h])) <| by
      rw [← sq, matrix_linear_mem_lem_1776, ← p2, ← polynomial_rings_eq_lem_7108 (x1.1 p p1) (core_arithmetic_le_lem_1694.1 p p1), c2, p.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
    refine ⟨l, (l1 1 (one_mem _)).trans (p.tensor_liouville_eq_zero_lem_2 hC), fun a h => ⟨l1 a h ▸ (hm.value β a h).2 p p1, fun a' h' => ?_⟩⟩
    rw [map_add, map_add, l1 _ (mul_mem x1 h), l1 _ (mul_mem core_arithmetic_le_lem_1694 h'), polynomial_rings_eq_lem_7108 (x1.1 p p1) (h.1 p p1),
      polynomial_rings_eq_lem_7108 (core_arithmetic_le_lem_1694.1 p p1) (h'.1 p p1), p2, core_arithmetic_ne_zero_lem_70, l1 a h, l1 a' h', mul_add]
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := pt ξ rfl rfl
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := pt (-ξ) (neg_sq ξ) (b.1.map_neg ξ)
  have le : ∀ l : F →ₗ[Ω] Ω, ∀ a, b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 → b.1 (l a) ≤ 1 := fun l a h => by
    simpa using b.1.map_add_le h.le (b.artin_galois_exists_lem_4 (M.ev β a))
  have polynomial_rings_prop_lem_664 : ∀ a ∈ M.ring hC β, b.1 (l a - m a) ≤ b.1 ξ := fun a h => by
    obtain ⟨e, -, u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := sp a h
    have k := (M.ring hC β).add_mem hu core_arithmetic_eq_lem_15176
    have : l (algebraMap Ω F e + M.par β * u + M.par (S.matrix_linear_eq_lem_3368 β) * v) -
        m (algebraMap Ω F e + M.par β * u + M.par (S.matrix_linear_eq_lem_3368 β) * v) = ξ * (l (u + v) + m (u + v)) := by
      rw [add_assoc, l.map_add, m.map_add, (sqrtNormIntegralDef u hu).2 v core_arithmetic_eq_lem_15176, (log_sum_prod_exists_lem u hu).2 v core_arithmetic_eq_lem_15176, Algebra.algebraMap_eq_smul_one,
        map_smul, map_smul, l1, m1]
      ring
    rw [this, map_mul]
    exact mul_le_of_le_one_right' (b.1.map_add_le (le l _ (sqrtNormIntegralDef _ k).1) (le m _ (log_sum_prod_exists_lem _ k).1))
  have matrix_linear_le_lem_2338 : ∀ a, IsMatrixLinearExistsPred226 M β a → b.1 (((2⁻¹ : Ω) • (l + m)) a) ≤ b.1 (ξ ^ 2) := by
    rintro _ ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩
    rw [LinearMap.smul_apply, LinearMap.add_apply, (sqrtNormIntegralDef u hu).2 v core_arithmetic_eq_lem_15176, (log_sum_prod_exists_lem u hu).2 v core_arithmetic_eq_lem_15176, smul_eq_mul, map_mul, polynomial_rings_eq_lem_4406,
      one_mul, neg_mul, ← sub_eq_add_neg, ← mul_sub, sq, map_mul, map_mul]
    exact mul_le_mul_right (polynomial_rings_prop_lem_664 _ ((M.ring hC β).add_mem hu core_arithmetic_eq_lem_15176)) _
  have matrix_linear_le_lem_2040 : ((2⁻¹ : Ω) • (l + m)) 1 = 1 := by
    rw [LinearMap.smul_apply, LinearMap.add_apply, l1, m1, smul_eq_mul]
    norm_num
  refine ⟨(2⁻¹ : Ω) • (l + m), matrix_linear_le_lem_2040, fun a h => ⟨?_, matrix_linear_eq_lem_12938 ▸ ⟨matrix_linear_le_lem_2338 a, fun h' => ?_⟩⟩⟩
  · have : ((2⁻¹ : Ω) • (l + m)) a - algebraMap L Ω (M.ev β a) =
        2⁻¹ * (l a - algebraMap L Ω (M.ev β a) + (m a - algebraMap L Ω (M.ev β a))) := by
      rw [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      ring
    rw [this, map_mul, polynomial_rings_eq_lem_4406, one_mul]
    exact b.1.map_add_lt (sqrtNormIntegralDef a h).1 (log_sum_prod_exists_lem a h).1
  · obtain ⟨e, -, u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := sp a h
    have k := b.1.map_sub_le h' (matrix_linear_le_lem_2338 _ ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩)
    rw [← map_sub, add_assoc, add_sub_cancel_right, Algebra.algebraMap_eq_smul_one, map_smul, matrix_linear_le_lem_2040, smul_eq_mul,
      mul_one] at k
    refine ⟨u + M.par (S.matrix_linear_eq_lem_3368 β) * algebraMap Ω F (e / ξ ^ 2), (M.ring hC β).add_mem hu (mul_mem core_arithmetic_le_lem_1694
      (M.core_arithmetic_mem_lem_1034 hC hM.toCoreArithmeticNs1792 β (by rw [map_div₀]; exact div_le_one_of_le₀ k zero_le))), v, core_arithmetic_eq_lem_15176, ?_⟩
    rw [mul_add, ← mul_assoc, c2, ← map_mul, mul_div_cancel₀ _ c0]
    ring

end Arithmetic2.Parshin.Loc
