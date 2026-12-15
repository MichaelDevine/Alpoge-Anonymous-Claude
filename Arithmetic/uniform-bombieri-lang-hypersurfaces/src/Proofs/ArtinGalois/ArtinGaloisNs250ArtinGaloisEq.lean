import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.MatrixLinear.MatrixLinearNs1274ProdLe262
import Proofs.PolynomialRings.PolynomialRingsNs1900AuxArtinGaloisEq
import Proofs.ArtinGalois.PolynomialRingsNs1900ArtinGalois2320

namespace Arithmetic2.WittSubspaceNs904.ArtinGaloisNs250

open Arithmetic2.V Arithmetic2.V.SchemeSetting PolynomialRingsNs1900

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_eq_lem_2368 {p : ℕ} (τ : Fin p → K) (D D' : Derivation k K K)
    (h : ∀ i, D (τ i) = D' (τ i)) {y : K} (hy : y ∈ IntermediateField.adjoin k (Set.range τ)) : D y = D' y := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]

theorem artin_galois_eq_lem_3148 {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent k τ) :
    IsTranscendenceBasis k fun i =>
      (⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range τ)) := by
  set E := IntermediateField.adjoin k (Set.range τ)
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have ind : AlgebraicIndependent k τ' := AlgebraicIndependent.of_comp E.val hτ
  refine ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun y => ?_⟩
  obtain ⟨y, hy⟩ := y
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact isAlgebraic_algebraMap (⟨τ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range τ'))
  | algebraMap x => exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (Set.range τ')) x)
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ h => exact h.inv
  | mul x y _ _ hx hy => exact hx.mul hy

theorem artin_galois_prop_lem_2108 (h_step_hyp_57816 : IdealValProdStruct) (h_step_hyp_61088 : IsPrimeEqPred) [CharZero k] {Y : ArtinGaloisNs80 k K}
    (Δ : PolynomialRingsNs1372 Y) {p m : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (hF : Δ.IsFinPlaceEqZeroPred m τ f) :
    AlgebraicIndependent k τ ∧ ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := by
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : power_2 k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, power_2 k m τ (f i.succ) = g i • power_2 k m τ (f 0) := hgf
  set W : PluriForm k K p m := PiTensorProduct.tprod K fun _ => wedgeD k p τ with hW
  have deriv_coeff_nat_deg_le_lem_6 : ∀ y, power_2 k m τ y = y • W := fun _ => rfl
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := fun h => h0 (by rw [deriv_coeff_nat_deg_le_lem_6, h, smul_zero])
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := fun h => h0 (by rw [deriv_coeff_nat_deg_le_lem_6, h, zero_smul])
  have matrix_eq_lem_1888 : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right h_prod_ne_zero_hyp_6)
  have h_step_hyp_50456 : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [matrix_eq_lem_1888 i, mul_div_cancel_right₀ _ core_arithmetic_eq_zero_lem_46]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have matrix_linear_ne_zero_lem_686 : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := artin_galois_prop_lem_2320 (⊥ : IntermediateField k K) (f i) fun O hO =>
        polynomial_rings_mem_lem_126 Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [h_step_hyp_50456]
      exact div_mem (matrix_linear_ne_zero_lem_686 _) (matrix_linear_ne_zero_lem_686 _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (h_step_hyp_61088 k K p).1 τ fun h => h_prod_ne_zero_hyp_6 ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  exact ⟨hτ, fun i => artin_galois_prop_lem_2320 _ (f i) fun O hO =>
    polynomial_rings_mem_lem_362 h_step_hyp_57816 h_step_hyp_61088 Δ τ hτ (f i) O
      (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
      (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))⟩

end Arithmetic2.WittSubspaceNs904.ArtinGaloisNs250

namespace Arithmetic2.WittSubspaceNs904

open Arithmetic2.V Arithmetic2.V.SchemeSetting MatrixLinearNs1274 ArtinGaloisNs250

theorem artin_galois_eq_lem_3532 : IsPolynomialRingsEqPred1698 := by
  intro h_step_hyp_57816 h_step_hyp_61088 k K _ _ _ _ Y Δ p m τ f h_step_hyp_26934
  classical
  obtain ⟨hτ, hf⟩ := artin_galois_prop_lem_2108 h_step_hyp_57816 h_step_hyp_61088 Δ τ f h_step_hyp_26934
  set E := IntermediateField.adjoin k (Set.range τ) with h_step_hyp_46612
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hτ' : IsTranscendenceBasis k τ' := artin_galois_eq_lem_3148 τ hτ
  obtain ⟨-, D₀, -, h_eq_hyp_3386, -, -⟩ := h_step_hyp_57816 k K ⊤ E p τ' ∅ (fun _ => ValuationSubring.mem_top _) hτ'
  have h_step_hyp_10302 : ∀ a i, D₀ a (τ i) = if a = i then 1 else 0 := h_eq_hyp_3386
  refine ⟨hτ, hf, D₀, h_step_hyp_10302, fun O h_step_hyp_16402 => ?_⟩
  choose t c z convexMeasureDef_462 val_fld_5684 hc heq using fun i => h_step_hyp_26934.2.2 i O h_step_hyp_16402
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin p => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  obtain ⟨u, D, h_mem_hyp_1296, h_step_hyp_32778, h_lt_hyp_1466, matrix_eq_zero_lem_168⟩ := h_step_hyp_57816 k K O E p τ' T h_step_hyp_16402 hτ'
  have h_step_hyp_19188 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := h_step_hyp_32778
  have h_step_hyp_38426 : matrixDetDerivDef D₀ u = matrixDetDerivDef D u := by
    unfold matrixDetDerivDef
    congr 1
    ext a i
    simp only [Matrix.of_apply]
    rw [artin_galois_eq_lem_2368 τ (D₀ a) (D a) (fun i => by rw [h_step_hyp_10302, h_step_hyp_19188]) (h_mem_hyp_1296 i)]
  set J := matrixDetDerivDef D u with h_log_height_sum_hyp_2
  have h_mem_hyp_3470 : ∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) := fun i =>
    IntermediateField.adjoin.mono k _ _ Set.subset_union_left (h_mem_hyp_1296 i)
  obtain ⟨-, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_step_hyp_61088 k K p
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 m D
  have hf' : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (matrixDetDerivDef D (z i a e) / J) := fun i => by
    rw [matrix_linear_prop_of_matrix_det_lem_58 D ev matrix_linear_eq_of_mvpoly_poly_lem_12 τ h_step_hyp_19188 (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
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
  rw [h_step_hyp_38426]
  by_cases hunit : ∀ i, O.valuation (u i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := witt_subspace_exists_lem_6 O Δ.witt_subspace_le_lem_176 c z (fun i a e j => (convexMeasureDef_462 i a e j).elim 0 Δ.weight)
      (fun i a e => matrixDetDerivDef D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using h_step_hyp_26982 i a e⟩
    refine ⟨1, h_mem_hyp_3470, h_lt_hyp_1466, one_ne_zero, fun i => ?_, Or.inl ⟨hunit, rfl⟩⟩
    rw [hf']
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u i₀ ≠ 0 := fun h0 => h_lt_hyp_1466 (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, h_ne_zero_hyp_1840, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u i₀, hu0, hlt⟩
      · refine ⟨(u i₀)⁻¹, inv_ne_zero hu0, ?_⟩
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
    refine ⟨y, h_mem_hyp_3470, h_lt_hyp_1466, hy0, fun i => ?_, Or.inr h_mem_hyp_4320⟩
    rw [hf']
    exact hy i

end Arithmetic2.WittSubspaceNs904
