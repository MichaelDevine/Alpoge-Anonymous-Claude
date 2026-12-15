import Proofs.ArtinGalois.ArtinGaloisNs774ArtinGaloisMem
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticLePart3
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticEqPart7
import Proofs.MatrixLinear.ArtinGaloisNs780MatrixLinearLt

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem core_arithmetic_eq_lem_4940 (q : ℝ) (n m : ℕ) (h : q * n = m) : convex_measure_le_lem_54 q ^ n = (1 / 2) ^ m := by
  rw [convex_measure_le_lem_54, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]

theorem core_arithmetic_eq_lem_23420 : CoreArithmeticNs3856.NormStruct28 := by
  intro K F _ _ _ _ _ _ D a ζ B C X L i h2 hζ hD hC hS hM hB h_step_hyp_54766 hN hR h_card_hyp_78 h_le_hyp_604 h_mem_hyp_3848 hcyc
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_ne_zero_hyp_210 : (algebraMap K F ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have h_norm_hyp_168 : ‖ζ‖ = 1 := by
    have e := congrArg norm hζ
    rw [norm_pow, norm_neg, norm_one] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by norm_num)).1 e
  have z0 : ζ ≠ 0 := fun z => by rw [z, norm_zero] at h_norm_hyp_168; exact zero_ne_one h_norm_hyp_168
  obtain ⟨p, q, ε, p0, q0, ε0, h_le_hyp_6248, e0, e1, matrix_linear_eq_lem_9940⟩ : ∃ (p q : Fin 4) (ε : K), p ≠ 0 ∧ q ≠ 0 ∧ ε ≠ 0 ∧
      ‖ε‖ = 1 ∧ ArtinGaloisNs1284.lin_indep_exists_lem (algebraMap K F ζ) i a 0 = a 0 ∧
      ArtinGaloisNs1284.lin_indep_exists_lem (algebraMap K F ζ) i a 1 = algebraMap K F ε * a p ∧
      ArtinGaloisNs1284.lin_indep_exists_lem (algebraMap K F ζ) i a 3 = algebraMap K F ε * a q := by
    fin_cases i
    · exact ⟨1, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [ArtinGaloisNs1284.lin_indep_exists_lem], by simp [ArtinGaloisNs1284.lin_indep_exists_lem]⟩
    · exact ⟨2, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [ArtinGaloisNs1284.lin_indep_exists_lem], by simp [ArtinGaloisNs1284.lin_indep_exists_lem]⟩
    · exact ⟨3, 1, ζ, by decide, by decide, z0, h_norm_hyp_168, rfl, by simp [ArtinGaloisNs1284.lin_indep_exists_lem], by simp [ArtinGaloisNs1284.lin_indep_exists_lem]⟩
  set b := ArtinGaloisNs1284.lin_indep_exists_lem (algebraMap K F ζ) i a with hb
  have artin_galois_le_lem_2234 : ArtinGaloisNs1284.CoreArithmeticOneNs D b := by
    have h := (h_card_hyp_78 K F D (C.S C.root).polynomial_rings_lt_lem_158 (C.S C.root).δ0 a (algebraMap K F ζ) (by simpa using (C.S C.root).small)
      (C.S C.root).matrix_linear_eq_lem_1908 h_ne_zero_hyp_210 hS (i, false)).1
    simpa [ArtinGaloisNs1284.complex_analytic_eq_lem_4, ArtinGaloisNs1284.fourCycleEndpoints] using h
  have matrix_linear_eq_lem_6810 : ∀ j, a j ≠ 0 := hS.ne
  have h_ne_zero_hyp_1988 : algebraMap K F ε ≠ 0 := (map_ne_zero _).2 ε0
  have h_eq_hyp_456 : b 1 / b 3 = a p * (a q)⁻¹ := by rw [e1, matrix_linear_eq_lem_9940, mul_div_mul_left _ _ h_ne_zero_hyp_1988, div_eq_mul_inv]
  obtain ⟨u, hu, hu0⟩ := ArtinGaloisNs774.artin_galois_lt_lem_72 hD (artin_galois_le_lem_2234.ne 3) (artin_galois_le_lem_2234.core_arithmetic_exists_lem_1016 0 3 (by decide))
  have witt_subspace_ne_zero_lem_48 : ∀ (v : Valuation F Γ) j, v (a j) ≠ 0 := fun v j => (Valuation.ne_zero_iff v).2 (matrix_linear_eq_lem_6810 j)
  have h_eq_hyp_318 : u (algebraMap K F ε) = 1 := ArtinGaloisNs774.artin_galois_ne_zero_lem_628 hu ε0
  have h_step_hyp_46134 : u (a 0) < u (a q) := by
    have h := matrix_linear_lt_lem_204 hu0 ((Valuation.ne_zero_iff u).2 (artin_galois_le_lem_2234.ne 3))
    rw [← map_mul, div_mul_cancel₀ _ (artin_galois_le_lem_2234.ne 3), one_mul, e0, matrix_linear_eq_lem_9940, map_mul, h_eq_hyp_318, one_mul] at h
    exact h
  have hq : u (a q) = norm_le_lem u a := (max_eq_right h_step_hyp_46134.le).symm.trans (hM u hu 0 q q0.symm)
  have hp : u (a p) = norm_le_lem u a := by
    have h := hM u hu 0 p p0.symm
    rcases le_total (u (a 0)) (u (a p)) with z | z
    · rwa [max_eq_right z] at h
    · rw [max_eq_left z] at h; exact absurd (h.trans hq.symm) h_step_hyp_46134.ne
  have h_step_hyp_59122 : u (a p * (a q)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hp, ← hq, mul_inv_cancel₀ (witt_subspace_ne_zero_lem_48 u q)]
  have h_step_hyp_34534 : u (a 0) < u (a p) := hp ▸ hq ▸ h_step_hyp_46134
  have h_step_hyp_16650 : ∀ j, u (a 0) < u (a j) → 1 < u (a j * (a 0)⁻¹) := fun j h => by
    have := matrix_linear_lt_lem_204 h (inv_ne_zero (witt_subspace_ne_zero_lem_48 u 0))
    rwa [mul_inv_cancel₀ (witt_subspace_ne_zero_lem_48 u 0), ← map_inv₀, ← map_mul] at this
  obtain ⟨c, huc⟩ := ArtinGaloisNs774.InjValStruct2 hC hu (div_ne_zero (artin_galois_le_lem_2234.ne 0) (artin_galois_le_lem_2234.ne 3)) hu0 h_step_hyp_59122.le
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h_step_hyp_59122] at huc
    exact lt_irrefl _ huc
  have h_step_hyp_6864 : ∀ j, a j ∈ B := fun j => hB ⟨j, j, Or.inl rfl⟩
  obtain ⟨x, d, artin_galois_eq_lem_782⟩ := h_step_hyp_54766.marks u hu (by
    rcases lt_or_ge (u (a 0)) 1 with z | z
    · exact ⟨a 0, h_step_hyp_6864 0, (ArtinGaloisNs774.artin_galois_ne_zero_lem_256 hu (matrix_linear_eq_lem_6810 0) z).ne'⟩
    · exact ⟨a q, h_step_hyp_6864 q, (ArtinGaloisNs774.artin_galois_ne_zero_lem_214 hu (matrix_linear_eq_lem_6810 q) (z.trans_lt h_step_hyp_46134)).ne⟩)
  set w := (C.S x).w d with hw
  have ha : ∀ j, a j ∈ ArtinGaloisNs1284.complex_analytic_eq_lem_98 D ((C.S x).δ d) a (algebraMap K F ζ) := fun j => by
    first
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)))
    | simp [ArtinGaloisNs1284.complex_analytic_eq_lem_98]
  have mem : ∀ j k, a j * (a k)⁻¹ ∈ ArtinGaloisNs1284.sum_eq_lem_2612 D ((C.S x).δ d) a (algebraMap K F ζ) := fun j k =>
    ArtinGaloisNs774.artin_galois_mem_lem_188 (by norm_num) (ha j) (ha k)
  have cont_eq_lem_72 : w (a p * (a q)⁻¹) = w (algebraMap K F c) := (artin_galois_eq_lem_782.1 _ (mem p q)).2 c c0 huc
  have tensorLiouvilleDef_24 : ∀ j, u (a 0) < u (a j) → w (a 0) < w (a j) := fun j h => by
    have h1 : 1 < w (a j * (a 0)⁻¹) := lt_of_not_ge fun z => (not_le.2 (h_step_hyp_16650 j h)) ((artin_galois_eq_lem_782.1 _ (mem j 0)).1 z)
    have := matrix_linear_lt_lem_204 h1 (witt_subspace_ne_zero_lem_48 w 0)
    rwa [one_mul, map_mul, map_inv₀, inv_mul_cancel_right₀ (witt_subspace_ne_zero_lem_48 w 0)] at this
  have h_step_hyp_2534 : w (algebraMap K F ε) = 1 := by
    rw [hw, core_arithmetic_eq_lem_6794 (C.S x) d ((C.S x).const d ε)]
    refine le_antisymm ?_ ?_
    · simpa using ((hN x) ε 1).2 (by rw [h_le_hyp_6248, norm_one])
    · simpa using ((hN x) 1 ε).2 (by rw [h_le_hyp_6248, norm_one])
  have matrix_linear_le_lem_662 : w (b 0) < w (b 1) := by rw [e0, e1, map_mul, h_step_hyp_2534, one_mul]; exact tensorLiouvilleDef_24 p h_step_hyp_34534
  have h_ne_zero_hyp_410 : w (b 0) < w (b 3) := by rw [e0, matrix_linear_eq_lem_9940, map_mul, h_step_hyp_2534, one_mul]; exact tensorLiouvilleDef_24 q h_step_hyp_46134
  have complexAnalyticDef_38 : w 2 = (C.S x).polynomial_rings_lt_lem_158 2 := by
    rw [hw]; exact core_arithmetic_eq_lem_6794 (C.S x) d (by have h := (C.S x).const d 2; rwa [map_ofNat] at h)
  have h_le_hyp_3960 : w 2 < 1 := by rw [complexAnalyticDef_38]; simpa using (C.S x).small
  have IsConvexMeasureExistsPred82 : ArtinGaloisNs1284.IsCoreArithmeticExistsPred4 D w ((C.S x).δ d) b X := ((h_mem_hyp_3848 x).1.2.2.2 d).1
  have hL : w 2 * ArtinGaloisNs1284.sumDef_20 D w b ^ 2 ≤ X := by rw [complexAnalyticDef_38, hw, (h_mem_hyp_3848 x).2.2.1 d]; exact hcyc x
  obtain ⟨f1, f2⟩ := core_arithmetic_le_lem_4298 h_le_hyp_3960 artin_galois_le_lem_2234 matrix_linear_le_lem_662 h_ne_zero_hyp_410 IsConvexMeasureExistsPred82 hL
  have h_step_hyp_11118 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (artin_galois_le_lem_2234.ne 3)
  have h_step_hyp_19820 : w (b 1) = w (algebraMap K F c) * w (b 3) := by
    rw [← cont_eq_lem_72, e1, matrix_linear_eq_lem_9940, map_mul, map_mul, map_mul, h_step_hyp_2534, one_mul, one_mul, map_inv₀, inv_mul_cancel_right₀ (witt_subspace_ne_zero_lem_48 w q)]
  have polynomial_rings_exists_lem_302 : w (algebraMap K F c) < 1 := matrix_linear_lt_lem_60 (by rw [one_mul, ← h_step_hyp_19820]; exact f1)
  have polynomial_rings_eq_lem_4662 : w 2 ≤ w (algebraMap K F c) ^ 4 := by
    refine matrix_linear_le_lem_2446 (c := w (b 3) ^ 4) ?_ (pow_ne_zero 4 h_step_hyp_11118)
    calc w (b 3) ^ 4 * w 2 = w 2 * w (b 3) ^ 4 := mul_comm _ _
      _ ≤ w (b 1) ^ 4 := f2
      _ = w (b 3) ^ 4 * w (algebraMap K F c) ^ 4 := by rw [h_step_hyp_19820, mul_pow, mul_comm]
  have wι : w (algebraMap K F c) = (C.S x).polynomial_rings_lt_lem_158 (algebraMap K F c) := by
    rw [hw]; exact core_arithmetic_eq_lem_6794 (C.S x) d ((C.S x).const d c)
  have h_norm_lt_hyp_34 : ‖c‖ < 1 := by
    by_contra z
    push_neg at z
    have := ((hN x) 1 c).2 (by rwa [norm_one])
    simp only [map_one] at this
    rw [← wι] at this
    exact (lt_irrefl _ (polynomial_rings_exists_lem_302.trans_le this))
  have h_norm_hyp_98 : ‖(2 : K)‖ ≤ ‖c ^ 4‖ := ((hN x) 2 (c ^ 4)).1 (by
    rw [map_ofNat, ← complexAnalyticDef_38, map_pow, map_pow, ← wι]; exact polynomial_rings_eq_lem_4662)
  rw [h2, norm_pow] at h_norm_hyp_98
  have artin_galois_eq_lem_664 : convex_measure_le_lem_54 (1 / 4) ^ 4 = 1 / 2 := by rw [core_arithmetic_eq_lem_4940 (1 / 4) 4 1 (by norm_num), pow_one]
  refine ⟨u, c, hu, hu0, by show u (b 1 / b 3 - algebraMap K F c) < 1; rw [h_eq_hyp_456]; exact huc, le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg c) (artin_galois_eq_lem_664 ▸ h_norm_hyp_98),
    h_norm_lt_hyp_34.le⟩

end Arithmetic2.ArtinGaloisNs780
