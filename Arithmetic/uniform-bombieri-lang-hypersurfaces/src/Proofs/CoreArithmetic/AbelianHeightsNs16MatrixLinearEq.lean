import Proofs.WittSubspace.AbelianHeightsNs16ArtinGaloisNs46

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem matrix_linear_eq_lem_8308 : CoeffNatDegStruct → CardStruct110 → ArtinGaloisNs896 := by
  intro val_fld_4142 val_fld_3802 L _ m O₁ O₂ ConvexMeasureGenNs c₁ c₂ IsPolyCoeffNatDegLePred6 h
  have matrix_linear_eq_lem_2540 := fun G : L[X][X] => val_fld_4142 L m m 0 0 G 0
  have c₁' := (matrix_linear_eq_lem_2540 O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have flip : ∀ O : L[X][X], MatrixLinearNs232 m O → ∀ x y, x ∈ matrix_linear_nonempty_lem_12 (swap O) y ↔ y ∈ matrix_linear_nonempty_lem_12 O x := fun O c x y => by
    rw [(val_fld_3802 L m _ y ((matrix_linear_eq_lem_2540 O).2.2.2.2.2.2.2.2.2.1 _ c)).2.2, (val_fld_3802 L m _ x c).2.2, ← (matrix_linear_eq_lem_2540 O).2.2.2.2.2.2.1 (x, y)]
    rfl
  set n := natDegDef_22 O₁ * polyNatDegDef O₂ with hn
  let c : L → ℕ := fun x' => ∑ v ∈ ConvexMeasureGenNs, ∑ y ∈ matrix_linear_nonempty_lem_12 O₁ v, if x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y then 1 else 0
  have sub : ∀ v ∈ ConvexMeasureGenNs, ∀ y ∈ matrix_linear_nonempty_lem_12 O₁ v, (ConvexMeasureGenNs.filter fun x' => x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y) = matrix_linear_nonempty_lem_12 (swap O₂) y := by
    intro v core_arithmetic_eq_lem_15176 y hy
    ext x'
    exact ⟨fun h' => (mem_filter.1 h').2, fun h' => mem_filter.2 ⟨(h v core_arithmetic_eq_lem_15176).2 x' ⟨y, hy, h'⟩, h'⟩⟩
  have total : ∑ x' ∈ ConvexMeasureGenNs, c x' = ∑ h_step_hyp_62114 ∈ ConvexMeasureGenNs, n := by
    rw [sum_comm]
    refine sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
    rw [sum_comm, hn, ← (h v core_arithmetic_eq_lem_15176).1.1, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    rw [← card_filter, sub v core_arithmetic_eq_lem_15176 y hy, (h v core_arithmetic_eq_lem_15176).1.2 y hy]
  have le : ∀ x' ∈ ConvexMeasureGenNs, c x' ≤ n := by
    intro x' _
    have e : c x' = ∑ v ∈ ConvexMeasureGenNs, ∑ y ∈ matrix_linear_nonempty_lem_12 O₂ x', if v ∈ matrix_linear_nonempty_lem_12 (swap O₁) y then 1 else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter, ← card_filter]
      congr 1
      ext y
      simp only [mem_filter, flip O₁ c₁, flip O₂ c₂, and_comm]
    rw [e, sum_comm]
    calc _ ≤ ∑ _y ∈ matrix_linear_nonempty_lem_12 O₂ x', polyNatDegDef O₁ := sum_le_sum fun y _ => by
          rw [← card_filter, ← (matrix_linear_eq_lem_2540 O₁).2.2.2.2.2.2.2.2.1]
          exact (card_le_card fun v core_arithmetic_eq_lem_15176 => (mem_filter.1 core_arithmetic_eq_lem_15176).2).trans (val_fld_3802 L m _ y c₁').2.1
      _ ≤ polyNatDegDef O₁ * natDegDef_22 O₂ := by
          rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (val_fld_3802 L m _ x' c₂).2.1
      _ ≤ n := IsPolyCoeffNatDegLePred6
  have eq := (sum_eq_sum_iff_of_le le).1 total
  unfold absDef_232
  rw [sum_sub_distrib, sub_eq_zero, ← hn]
  calc ∑ v ∈ ConvexMeasureGenNs, (n : L) * v = ∑ x' ∈ ConvexMeasureGenNs, ∑ v ∈ ConvexMeasureGenNs, ∑ y ∈ matrix_linear_nonempty_lem_12 O₁ v, if x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y then x' else 0 := by
        refine sum_congr rfl fun x' hx' => ?_
        rw [← eq x' hx']
        simp only [c, Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y hy => ?_
        rw [← sum_filter, sub v core_arithmetic_eq_lem_15176 y hy]

theorem core_arithmetic_eq_lem_18972 : PolynomialRingsNs78 := by
  intro L _ _ O₁ O₂ ConvexMeasureGenNs coeff_ne_zero_of_val_lem h
  obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
  obtain ⟨v, core_arithmetic_eq_lem_15176, hmax⟩ := exists_max_image ConvexMeasureGenNs (fun v => Complex.normSq (φ v)) coeff_ne_zero_of_val_lem
  refine ⟨v, core_arithmetic_eq_lem_15176, fun h0 => ?_⟩
  obtain ⟨full, ⟨v', ⟨y', hy', hv'⟩, hne'⟩, closed⟩ := h v core_arithmetic_eq_lem_15176
  have e : ∑ y ∈ matrix_linear_nonempty_lem_12 O₁ v, ∑ x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y, (v - x') = 0 := by
    refine Eq.trans ?_ h0
    have : ∀ y ∈ matrix_linear_nonempty_lem_12 O₁ v, ∑ x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y, (v - x') = (polyNatDegDef O₂ : L) * v - ∑ x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y, x' :=
      fun y hy => by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, full.2 y hy]
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, full.1, absDef_232, Nat.cast_mul, mul_assoc]
  let t : L →+ ℝ := Complex.reAddGroupHom.comp ((AddMonoidHom.mulLeft (starRingEnd ℂ (φ v))).comp φ.toAddMonoidHom)
  have ht : ∀ x' ∈ ConvexMeasureGenNs, Complex.normSq (φ v - φ x') ≤ 2 * t (v - x') := by
    intro x' hx'
    have := hmax x' hx'
    simp only [Complex.normSq_apply] at this
    simp [t, Complex.normSq_apply]
    nlinarith
  have t0 : ∀ y ∈ matrix_linear_nonempty_lem_12 O₁ v, ∀ x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y, 0 ≤ t (v - x') := fun y hy x' hx' => by
    linarith [ht x' (closed x' ⟨y, hy, hx'⟩), Complex.normSq_nonneg (φ v - φ x')]
  have e' := congrArg t e
  simp only [map_sum, map_zero] at e'
  have z := (sum_eq_zero_iff_of_nonneg (t0 y' hy')).1
    ((sum_eq_zero_iff_of_nonneg fun y hy => sum_nonneg (t0 y hy)).1 e' y' hy') v' hv'
  have := ht v' (closed v' ⟨y', hy', hv'⟩)
  rw [z, mul_zero] at this
  exact hne' (φ.injective (sub_eq_zero.1 (Complex.normSq_eq_zero.1 (le_antisymm this (Complex.normSq_nonneg _))))).symm

end MatrixLinearNs184.AbelianHeightsNs16
