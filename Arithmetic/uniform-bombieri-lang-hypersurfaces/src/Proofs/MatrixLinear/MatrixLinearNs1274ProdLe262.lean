import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308
import Proofs.ArtinGalois.MatrixLinearNs1274ArtinGaloisEq
import Proofs.PolynomialRings.MatrixLinearNs1274Le134
import Proofs.MatrixLinear.MatrixLinearNs1274MatrixDetProd
import Proofs.PolynomialRings.MatrixLinearNs1274PolynomialRingsEq

namespace Arithmetic2.WittSubspaceNs904.MatrixLinearNs1274

variable {K : Type} [Field K]

theorem prod_le_lem_262 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n : ℕ} (g : Fin n → Γ)
    (hg : ∀ j, g j ≤ 1) (j : Fin n) : ∏ j', g j' ≤ g j := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j)]
  exact mul_le_of_le_one_right' (Finset.prod_le_one fun j' _ => hg j')

theorem witt_subspace_exists_lem_6 (O : ValuationSubring K) {ι₁ : Type} [Fintype ι₁] {n m : ℕ} {t : ι₁ → ℕ} {level : ℕ}
    (h_step_hyp_33556 : 0 < level) (c : ∀ i, Fin (t i) → K) (z : ∀ i, Fin (t i) → Fin m → Fin n → K)
    (wt : ∀ i, Fin (t i) → Fin m → Fin n → ℕ) (q : ∀ i, Fin (t i) → Fin m → K)
    (hc : ∀ i a, O.valuation (c i a) ^ level ≤ ∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j)
    (CoreArithmeticNs3170 : K → Prop) (x₀ : K) (hx₀ : x₀ ≠ 0) (h_step_hyp_20616 : CoreArithmeticNs3170 x₀)
    (artin_galois_le_lem_3434 : ∀ i a e, ∃ y, CoreArithmeticNs3170 y ∧
      (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤ O.valuation y) :
    ∃ y, CoreArithmeticNs3170 y ∧ y ≠ 0 ∧ ∀ i, (∑ a, c i a * ∏ e, q i a e) ^ level / y ^ m ∈ O := by
  classical
  choose y hy h_step_hyp_37882 using artin_galois_le_lem_3434
  let g : Option (Σ i, Fin (t i) × Fin m) → K := fun r => match r with
    | none => x₀
    | some ⟨i, a, e⟩ => if y i a e = 0 then x₀ else y i a e
  have hg0 : ∀ r, g r ≠ 0 := by
    rintro (_ | ⟨i, a, e⟩)
    · exact hx₀
    · simp only [g]
      split_ifs with h
      exacts [hx₀, h]
  have h_le_hyp_13138 : ∀ r, CoreArithmeticNs3170 (g r) := by
    rintro (_ | ⟨i, a, e⟩)
    · exact h_step_hyp_20616
    · simp only [g]
      split_ifs
      exacts [h_step_hyp_20616, hy i a e]
  have h_step_hyp_3412 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤
      O.valuation (g (some ⟨i, a, e⟩)) := by
    intro i a e
    simp only [g]
    split_ifs with h
    · have := h_step_hyp_37882 i a e
      rw [h, map_zero] at this
      exact this.trans zero_le
    · exact h_step_hyp_37882 i a e
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => O.valuation (g r)
  refine ⟨g r, h_le_hyp_13138 r, hg0 r, fun i => ?_⟩
  have h_abs_hyp_36 : ∀ a, O.valuation (c i a * ∏ e, q i a e) ^ level ≤ O.valuation (g r) ^ m := by
    intro a
    calc O.valuation (c i a * ∏ e, q i a e) ^ level
        = O.valuation (c i a) ^ level * ∏ e, O.valuation (q i a e) ^ level := by
          rw [map_mul, map_prod, mul_pow, Finset.prod_pow]
      _ ≤ (∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j) * ∏ e, O.valuation (q i a e) ^ level :=
          mul_le_mul_left (hc i a) _
      _ = ∏ e, ((∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ _e : Fin m, O.valuation (g r) :=
          Finset.prod_le_prod fun e _ => (h_step_hyp_3412 i a e).trans (hr (some ⟨i, a, e⟩))
      _ = O.valuation (g r) ^ m := by simp
  have hpos : 0 < O.valuation (g r) ^ m := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (hg0 r))) m
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_pow, div_le_one₀ hpos]
  rcases isEmpty_or_nonempty (Fin (t i)) with h | h
  · simp [Finset.univ_eq_empty, zero_pow h_step_hyp_33556.ne']
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => O.valuation (c i a * ∏ e, q i a e)
    exact (pow_le_pow_left' (Valuation.map_sum_le _ fun a _ => ha₀ a) level).trans (h_abs_hyp_36 a₀)

end Arithmetic2.WittSubspaceNs904.MatrixLinearNs1274

namespace Arithmetic2.WittSubspaceNs904

open Arithmetic2.V Arithmetic2.V.SchemeSetting MatrixLinearNs1274

theorem matrix_linear_eq_lem_10336 : IsCoreArithmeticEqPred2666 := by
  intro h_step_hyp_57816 h_step_hyp_61088 k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ h_step_hyp_26934 hbase O h_step_hyp_16402
  classical
  subst h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, hτ, -, h_step_hyp_15398, diff_deriv_eq_lem_12⟩ := hbase
  have hτ' : ∀ i, ι (τ₀ i) = τ i := fun i => by simpa using hτ i
  choose t c z convexMeasureDef_462 val_fld_5684 hc heq using fun i => h_step_hyp_26934.2.2 i O h_step_hyp_16402
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin P.n => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  have h_log_le_hyp_818 : ∀ a : ℚ, algebraMap ℚ K a ∈ O := fun a => by simpa using h_step_hyp_16402 (a : k)
  obtain ⟨u', D, h_mem_hyp_3760, h_step_hyp_32778, h_lt_hyp_1466, matrix_eq_zero_lem_168⟩ := h_step_hyp_57816 ℚ K O ι.toRatAlgHom.fieldRange P.n
    (fun i => ⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩) T h_log_le_hyp_818 (polynomial_rings_eq_lem_6322 ι τ₀ h_step_hyp_15398)
  choose u hu using fun i => AlgHom.mem_fieldRange.1 (h_mem_hyp_3760 i)
  have hu' : ∀ i, ι (u i) = u' i := hu
  have hcomp : ∀ a y, D a (ι y) = ι (P.deriv_sum_eq_of_coeff_lem a y) := fun a =>
    artin_galois_eq_lem_5572 ι (D a) (P.deriv_sum_eq_of_coeff_lem a) τ₀ h_step_hyp_15398 fun i => by
      rw [show ι (τ₀ i) = ((⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩ : ι.toRatAlgHom.fieldRange) : K) from rfl, h_step_hyp_32778 a i, diff_deriv_eq_lem_12 a i]
      split_ifs <;> simp
  set J := matrixDetDerivDef D u' with h_log_height_sum_hyp_2
  have h_step_hyp_13016 : ι (P.matrixDetDef_90 u) = J := by
    rw [h_log_height_sum_hyp_2, matrixDetDerivDef, ← Matrix.det_transpose, AbcStatement.Pair.matrixDetDef_90, RingHom.map_det]
    congr 1
    ext i a
    simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀,
      ← hu', hcomp]
  let D' : Fin P.n → Derivation k K K := fun a => artinGaloisDef_1030 (D a)
  obtain ⟨-, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_step_hyp_61088 k K P.n
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 m D'
  have h_step_hyp_25004 : ∀ a i, D' a (τ i) = if a = i then 1 else 0 := fun a i => by
    rw [artin_galois_prop_lem_1598, ← hτ' i]
    exact h_step_hyp_32778 a i
  have h_step_hyp_5298 : ∀ w : Fin P.n → K, matrixDetDerivDef D' w = matrixDetDerivDef D w := fun w => by
    simp [matrixDetDerivDef, D', artin_galois_prop_lem_1598]
  have hf : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (matrixDetDerivDef D (z i a e) / J) := fun i => by
    rw [matrix_linear_prop_of_matrix_det_lem_58 D' ev matrix_linear_eq_of_mvpoly_poly_lem_12 τ h_step_hyp_25004 (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
    simp [h_step_hyp_5298]
  have h_lt_hyp_794 : O.valuation J ≠ 0 := (map_ne_zero _).2 h_lt_hyp_1466
  have matrix_linear_eq_lem_13028 : ∀ i a e j, O.valuation (z i a e j) ^ (convexMeasureDef_462 i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := val_fld_5684 i a e j
    cases hl : convexMeasureDef_462 i a e j with
    | none => simp
    | some combinatoricsGraphDef_306 =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (val_le_lem_134 Δ O h_step_hyp_16402 h) _
      · simp [hw]
  have polynomial_rings_eq_lem_774 : ∀ i a e, O.valuation (matrixDetDerivDef D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_lt_hyp_794)]
    exact (matrix_eq_zero_lem_168 _ fun j => hT i a e j).1
  have h_step_hyp_26982 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (convexMeasureDef_462 i a e j).elim 0 Δ.weight) *
      O.valuation (matrixDetDerivDef D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => matrix_linear_eq_lem_13028 i a e j) (pow_le_one' (polynomial_rings_eq_lem_774 i a e) _)
  refine ⟨u, ?_⟩
  have h_le_hyp_4022 : P.matrixDetDef_90 u ≠ 0 := fun h0 => h_lt_hyp_1466 (by rw [← h_step_hyp_13016, h0, map_zero])
  by_cases hunit : ∀ i, O.valuation (u' i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := witt_subspace_exists_lem_6 O Δ.witt_subspace_le_lem_176 c z (fun i a e j => (convexMeasureDef_462 i a e j).elim 0 Δ.weight)
      (fun i a e => matrixDetDerivDef D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using h_step_hyp_26982 i a e⟩
    refine ⟨1, h_le_hyp_4022, one_ne_zero, fun i => ?_, Or.inl ⟨fun i => by rw [hu']; exact hunit i, rfl⟩⟩
    rw [h_step_hyp_13016, hf]
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u' i₀ ≠ 0 := fun h0 => h_lt_hyp_1466 (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, h_ne_zero_hyp_1840, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u' i₀, hu0, hlt⟩
      · refine ⟨(u' i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let CoreArithmeticNs3170 : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.MvpolyPolyStruct58 O j x ∧ y = x ^ Δ.weight j)
    have artin_galois_le_lem_3434 : ∀ i a e, ∃ y, CoreArithmeticNs3170 y ∧ (∏ j, O.valuation (z i a e j) ^ (convexMeasureDef_462 i a e j).elim 0 Δ.weight) *
        O.valuation (matrixDetDerivDef D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := val_fld_5684 i a e j
        cases hl : convexMeasureDef_462 i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some combinatoricsGraphDef_306 =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight combinatoricsGraphDef_306, ⟨x, hx1, Or.inr ⟨combinatoricsGraphDef_306, hx, rfl⟩⟩, by simpa [hw] using h_step_hyp_26982 i a e⟩
          replace hj := lt_of_le_of_ne (val_le_lem_134 Δ O h_step_hyp_16402 hlj) hj
          refine ⟨z i a e j ^ Δ.weight combinatoricsGraphDef_306, ⟨z i a e j, hj, Or.inr ⟨combinatoricsGraphDef_306, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (convexMeasureDef_462 i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (polynomial_rings_eq_lem_774 i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (convexMeasureDef_462 i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact prod_le_lem_262 _ (fun j' => matrix_linear_eq_lem_13028 i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight combinatoricsGraphDef_306) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (matrixDetDerivDef D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_lt_hyp_794)]
          exact (matrix_eq_zero_lem_168 _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(matrixDetDerivDef D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, h_mem_hyp_4320, hy0, hy⟩ := witt_subspace_exists_lem_6 O Δ.witt_subspace_le_lem_176 c z (fun i a e j => (convexMeasureDef_462 i a e j).elim 0 Δ.weight)
      (fun i a e => matrixDetDerivDef D (z i a e) / J) hc CoreArithmeticNs3170 (x₀ ^ Δ.level) (pow_ne_zero _ h_ne_zero_hyp_1840)
      ⟨x₀, hx₀, Or.inl rfl⟩ artin_galois_le_lem_3434
    refine ⟨y, h_le_hyp_4022, hy0, fun i => ?_, Or.inr h_mem_hyp_4320⟩
    rw [h_step_hyp_13016, hf]
    exact hy i

end Arithmetic2.WittSubspaceNs904
