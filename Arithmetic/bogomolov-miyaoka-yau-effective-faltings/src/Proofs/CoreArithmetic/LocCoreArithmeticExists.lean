import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_exists_lem_640 : IsMatrixLinearEqPred1348 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS k n hn s hs t ht s0 μ μ1 polynomial_rings_eq_of_mvpoly_poly_lem_560 f hf
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have matrixLinearDef_486 := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have id := hI L Ω F t₀ hB X b S M hM
  obtain ⟨⟨CoreArithmeticNs3954, MatrixLinearNs1222, G2⟩, -⟩ := T.val_fld_6154 L Ω F t₀ hB X b S M hM
  have matrixLinearDef_936 : ∀ γ, M.gen X γ ≠ 0 := fun γ h => CoreArithmeticNs3954.ne γ (by simp [h])
  obtain ⟨ArtinGaloisNs2546, -, ArtinGaloisNs678⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ CoreArithmeticNs3954).1 j
  let p : S.CoreArithmeticNs3758 → F × F → Prop := fun γ w =>
    w.1 * M.gen X γ ^ (k + j) ∈ M.CoreArithmeticNs16 γ ∧ w.2 * M.gen X γ ^ (k + j) ∈ M.CoreArithmeticNs16 γ ∧ f = s * w.1 + t * w.2
  have p1 : ∀ γ, p γ (Classical.epsilon (p γ)) := fun γ => Classical.epsilon_spec <| by
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, e⟩ := hf γ
    have := pow_ne_zero (k + j) (matrixLinearDef_936 γ)
    refine ⟨(u / M.gen X γ ^ (k + j), v / M.gen X γ ^ (k + j)), by rwa [div_mul_cancel₀ _ this],
      by rwa [div_mul_cancel₀ _ this], mul_right_cancel₀ (pow_ne_zero (k + (k + j)) (matrixLinearDef_936 γ)) ?_⟩
    rw [e, pow_add _ k (k + j)]
    field_simp
  have p2 : ∀ γ, p (S.matrix_linear_eq_lem_3368 γ) = p γ := fun γ => by
    by_cases h : γ ∈ S.convexMeasureDef_14
    · have : ∀ w, w * M.gen X (S.matrix_linear_eq_lem_3368 γ) ^ (k + j) ∈ M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 γ) ↔ w * M.gen X γ ^ (k + j) ∈ M.CoreArithmeticNs16 γ := fun w => by
        rw [(T.loc.val_fld_974 L Ω F t₀ hB X b S M hM γ h).1, M.artin_galois_iff_lem_772, neg_pow, ← M.schemes_curves_iff_lem_180 hC, ← M.schemes_curves_iff_lem_180 hC]
        rcases neg_one_pow_eq_or F (k + j) with h | h <;> simp [h]
      simp only [p, this]
    · rw [S.core_arithmetic_iff_lem_156.mp h]
  have sz : ∀ i P P', M.v i (M.gen X ⟨i, P⟩) = M.v i (M.gen X ⟨i, P'⟩) := fun i P P' => by
    simpa using CoreArithmeticNs3954.size i P P'
  obtain ⟨φ, hφ⟩ := T.artin_galois_exists_of_abs_lem_6 L Ω F t₀ hB X b S M hM _ {i | S.d i = 0} ArtinGaloisNs2546
    ⟨fun β hβ h1 h2 => ((hS.2 β hβ).mp h1).ne' h2, fun i hi => by
      rw [(ArtinGaloisNs678 i).2.1, (G2 i).1, (hS.1 i).2 hi, show S.d i = 0 from hi]
      norm_num, fun i hi => by
      rw [(ArtinGaloisNs678 i).2.1, (G2 i).1]
      have := (hS.1 i).1.lt_of_ne' hi
      nlinarith [show (2 : ℤ) ≤ j by omega]⟩
    (fun γ => μ • (Classical.epsilon (p γ)).2 / s) (fun γ => by
      rw [p2, sub_self, zero_div]
      exact (M.ring hC γ).zero_mem) (fun i P P' => by
      obtain ⟨Q, hQ⟩ := (S.abs_prop_lem_68 hC.val_fld_5518 i).nonempty
      obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, e⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 ⟨i, Q⟩ hQ
      obtain ⟨a1, a2, a3⟩ := p1 ⟨i, P⟩
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := p1 ⟨i, P'⟩
      have mv : ∀ P w, w * M.gen X ⟨i, P⟩ ^ (k + j) ∈ M.CoreArithmeticNs16 ⟨i, P⟩ → M.v i (w * M.gen X ⟨i, Q⟩ ^ (k + j)) ≤ 1 :=
        fun P w h => by
        have := h.2.1
        rw [map_mul, map_pow] at this ⊢
        rwa [sz i Q P]
      rw [((T.one L Ω F t₀ hB X b S M hM _ ArtinGaloisNs2546).2.1 ⟨i, Q⟩).2.2.1]
      generalize Classical.epsilon (p ⟨i, P⟩) = w at *
      generalize Classical.epsilon (p ⟨i, P'⟩) = w' at *
      have : μ • w.2 / s - μ • w'.2 / s = (u * (w.2 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.2 * M.gen X ⟨i, Q⟩ ^ (k + j)) -
          v * (w.1 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.1 * M.gen X ⟨i, Q⟩ ^ (k + j))) * ((M.gen X)⁻¹ ^ (j : ℤ)) ⟨i, Q⟩ := by
        have := matrixLinearDef_936 ⟨i, Q⟩
        simp only [Algebra.smul_def, e, Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, pow_add]
        field_simp
        linear_combination v * (polynomial_rings_eq_lem_3516 - a3)
      rw [this, map_mul]
      exact mul_le_of_le_one_left' (hM.core_arithmetic_le_lem_5036 (hM.core_arithmetic_le_lem_4136 hu.2.1 (hM.core_arithmetic_le_lem_5036 (mv _ _ a2) (mv _ _ polynomial_rings_eq_lem_4406)))
        (hM.core_arithmetic_le_lem_4136 core_arithmetic_eq_lem_15176.2.1 (hM.core_arithmetic_le_lem_5036 (mv _ _ a1) (mv _ _ mvpoly_poly_eq_lem_1986)))))
    (((hC.val_fld_6160 Ω F s s0).union CoreArithmeticNs3954.fin).subset fun x hx => by
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      refine hx ?_
      have a1 := ((id _).2.2.2.2.2.1 μ μ1 _ (p1 (M.sp x)).2.1).1 x (M.core_arithmetic_iff_lem_880 x)
      have a2 := x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.matrix_linear_le_lem_176 hC.val_eq_lem_308 a1 (x.artin_galois_prop_lem_1450 hC (.inr h.2.ge) (k + j)))
        (x.core_arithmetic_ne_zero_lem_790 hC s0 h.1)
      have := matrixLinearDef_936 (M.sp x)
      rw [add_zero, add_zero] at a2
      convert a2 using 1
      simp only [Algebra.smul_def, Pi.inv_apply, inv_pow]
      field_simp)
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at hφ
  refine ⟨(μ • f - t * (s * φ)) / s, (matrixLinearDef_486 _ _).mpr fun γ => ?_, s * φ, (matrixLinearDef_486 _ _).mpr fun γ => ?_, by field_simp; ring⟩
  · obtain ⟨a1, -, a3⟩ := p1 γ
    rw [← M.schemes_curves_iff_lem_180 hC]
    convert (M.ring hC γ).sub_mem ((id γ).2.2.2.2.2.1 μ μ1 _ a1) ((M.ring hC γ).mul_mem ((matrixLinearDef_486 _ _).mp ht γ) (hφ γ))
      using 1
    generalize Classical.epsilon (p γ) = w at *
    simp only [Algebra.smul_def, a3, pow_add]
    field_simp
    ring
  · rw [← M.schemes_curves_iff_lem_180 hC]
    convert (M.ring hC γ).add_mem ((id γ).2.2.2.2.2.1 μ μ1 _ (p1 γ).2.1)
      ((M.ring hC γ).mul_mem ((matrixLinearDef_486 _ _).mp hs γ) (hφ γ)) using 1
    simp only [Algebra.smul_def, pow_add]
    field_simp
    ring

end Arithmetic2.Parshin.Loc
