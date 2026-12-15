import Proofs.ArtinGalois.Data2ConvexMeasureNs74

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K]

def submoduleIrredDef (cl : LinearRecurrenceNs64) (y : Place k K) (β : Valuation k ℝ≥0) : ValuationSubring K where
  carrier := {a | ∃ c, ConvexMeasureNs74 y a c ∧ β c ≤ 1}
  mul_mem' := fun ⟨_, h, hc⟩ ⟨_, h', hc'⟩ => ⟨_, h.mul cl h', by rw [map_mul]; exact mul_le_one' hc hc'⟩
  one_mem' := ⟨1, by simpa using ConvexMeasureNs74.const cl (y := y) 1, by simp⟩
  add_mem' := fun ⟨_, h, hc⟩ ⟨_, h', hc'⟩ => ⟨_, h.add cl h', β.map_add_le hc hc'⟩
  zero_mem' := ⟨0, by simpa using ConvexMeasureNs74.const cl (y := y) 0, by simp⟩
  neg_mem' := fun ⟨_, h, hc⟩ => ⟨_, h.mvpoly_poly_eq_lem_14 cl, by simpa using hc⟩
  mem_or_inv_mem' a := by
    by_cases h : y.suppSumProdDef 0 a
    · rcases le_or_gt (β (y.val a)) 1 with h1 | h1
      · exact .inl ⟨_, ⟨h, rfl⟩, h1⟩
      · refine .inr ⟨_, ConvexMeasureNs74.core_arithmetic_eq_lem_90 cl ⟨h, rfl⟩ fun e => by simp [e] at h1, ?_⟩
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h1.le
    · exact .inr ⟨0, .artin_galois_exists_lem_16 cl h, by simp⟩

theorem artin_galois_exists_lem_834 (va : Val.CoreArithmeticNs134) {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : MatrixLinearNs118 X b) (β : Valuation k ℝ≥0)
    (w : ℕ) (φ : K) : ∃ e, mkPlacedTensor (matrix_linear_le_lem_4 β) X b w φ = β e := by
  have := MatrixLinearNs232.val_fld_182 (k := k) K
  have : Nonempty (Fin s) := ⟨⟨0, by have := hb.two; omega⟩⟩
  have : Nonempty (Fin (deg_ne_lem X)) := ⟨⟨0, (va.coreArithmeticDef_992 k K X s b hb).2.2.1⟩⟩
  have h1 (p c e) : ∃ a, matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c (β e) = β a := by
    by_cases he : e = 0
    · have h (j) : matrix_linear_le_lem_4 β ((Polynomial.taylor c p).coeff j) * (β e : ℝ) ^ j ≤ β ((Polynomial.taylor c p).coeff 0) := by
        cases j <;> simp [he]
      exact ⟨_, le_antisymm (ciSup_le h) (le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr h⟩ 0 (by simp))⟩
    · obtain ⟨j, hj⟩ := (va.poly k β c _ (by exact_mod_cast (Valuation.pos_iff β).mpr he)).core_arithmetic_le_of_exp_norm_lem p
      exact ⟨(Polynomial.taylor c p).coeff j * e ^ j, by simpa using hj⟩
  obtain ⟨π, hπ⟩ := exists_eq_ciSup_of_finite
    (f := fun π : Fin s × Fin s => subsetLogPrice (matrix_linear_le_lem_4 β) X b w φ (b π.1) (matrix_linear_le_lem_4 β (b π.1 - b π.2)))
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin (deg_ne_lem X) =>
    matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (i.1 + 1))) (b π.1) (matrix_linear_le_lem_4 β (b π.1 - b π.2)) ^ (1 / (i.1 + 1 : ℝ)))
  obtain ⟨a, ha⟩ := h1 (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (i.1 + 1))) (b π.1) (b π.1 - b π.2)
  obtain ⟨a', rfl⟩ := IsAlgClosed.exists_pow_nat_eq a i.1.succ_pos
  have h2 (j) : ∃ c, max (matrix_linear_le_lem_4 β (b π.1 - b π.2)) (matrix_linear_le_lem_4 β (b π.1 - b j)) = β c :=
    (max_choice _ _).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  choose c hc using h2
  refine ⟨a' * ((b π.1 - b π.2) / ∏ j, c j) ^ w, ?_⟩
  rw [mkPlacedTensor, ← hπ, subsetLogPrice, ← hi, ha, map_pow, NNReal.coe_pow, one_div, ← Nat.cast_succ,
    Real.pow_rpow_inv_natCast (NNReal.coe_nonneg _) i.1.succ_ne_zero]
  simp [hc]

theorem artin_galois_eq_lem_1516 : IsArtinGaloisEqPred1082 := by
  intro cl va re k K _ _ _ _ X s b hb β N w hN h1 φ hφ
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, -⟩ := va.coreArithmeticDef_992 k K X s b hb
  have hom := va.IsMvpolyPolySuppLePred16 k K X s b hb (matrix_linear_le_lem_4 β) (fun _ => NNReal.coe_nonneg _) (by simp [matrix_linear_le_lem_4]) (by simp [matrix_linear_le_lem_4]) w φ hφ
  have pos (h : φ ≠ 0) : 0 < mkPlacedTensor (matrix_linear_le_lem_4 β) X b w φ := by
    have := hb.two
    have hρ : 0 < matrix_linear_le_lem_4 β (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) := by
      exact_mod_cast (Valuation.pos_iff β).mpr (sub_ne_zero.mpr (hb.inj.ne (by simp)))
    obtain ⟨ν, hν⟩ := (va.matrix_linear_eq_lem_10600 k K β X.x (b ⟨0, by omega⟩)).1 _ hρ matrix_linear_le_lem_2040 inferInstance
    have h2 : (0 : ℝ) < ν φ := by exact_mod_cast (Valuation.pos_iff ν).mpr h
    exact ((mul_pos h2 (pow_pos hρ w)).trans_le (va.below k K X s b hb β N w hN h1 φ hφ _ _ hρ ν hν)).trans_le
      (le_ciSup (f := fun π : Fin s × Fin s => subsetLogPrice (matrix_linear_le_lem_4 β) X b w φ (b π.1) (matrix_linear_le_lem_4 β (b π.1 - b π.2)))
        (Finite.bddAbove_range _) (_, _))
  refine ⟨pos, fun y hy hc => ?_⟩
  by_cases h0 : φ = 0
  · have : y.val φ = 0 := by simpa [h0] using (ConvexMeasureNs74.const cl (y := y) 0).2
    simpa [this, matrix_linear_le_lem_4] using (hom 0).2.1
  obtain ⟨e, he⟩ := artin_galois_exists_lem_834 va hb β w φ
  have h2 := he ▸ pos h0
  obtain ⟨i, c, h3, h4⟩ := va.val_fld_5906 k K X s b hb β N w (submoduleIrredDef cl y β) hN h1
    (fun a => ⟨fun ⟨_, h, hc⟩ => by rwa [← h.2, (ConvexMeasureNs74.const cl a).2] at hc, fun h => ⟨a, .const cl a, h⟩⟩)
    (e⁻¹ • φ) (Submodule.smul_mem _ _ hφ) (by rw [(hom _).2.2, he]; simp [matrix_linear_le_lem_4, h2.ne'])
  have h5 := ((ConvexMeasureNs74.smul cl ⟨((re k K X s b hb w φ hφ).2.2.2 y hy hc).1, rfl⟩ e⁻¹).mul cl
    ((ConvexMeasureNs74.core_arithmetic_prop_lem_12 cl ⟨hy, rfl⟩ (.const cl (b i))).pow cl w)).2
  rw [← h3.2, h5, mul_assoc, map_mul, map_inv₀, inv_mul_le_iff₀ (by exact_mod_cast h2), mul_one, map_mul,
    map_pow] at h4
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.iInf_nonneg fun _ => NNReal.coe_nonneg _)
    (ciInf_le (Finite.bddBelow_range _) i) w) (NNReal.coe_nonneg _)) (by exact_mod_cast h4)

end Arithmetic2.Parshin.Data2
