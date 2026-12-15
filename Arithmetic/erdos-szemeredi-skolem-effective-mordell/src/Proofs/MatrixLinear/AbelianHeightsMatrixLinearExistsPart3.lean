module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly688
public import Proofs.MatrixLinear.PolynomialRingsNs28IdealPrimeStruct18
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

variable {g M : ℕ}

private theorem matrix_linear_exists_of_submodule_lem_22 {E : Type*} [AddCommGroup E] [Module ℚ E]
    (V : Submodule ℚ E) (F : Finset (Submodule ℚ E)) (hV : V ≠ ⊥) (hF : ∀ U ∈ F, ¬ V ≤ U) :
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U := by
  classical
  let p : {U // U ∈ insert ⊥ F} → Submodule ℚ V := fun U => U.1.comap V.subtype
  have hp : ∀ U, p U ≠ ⊤ := by
    rintro ⟨U, hU⟩ h
    have hle : V ≤ U := Submodule.comap_subtype_eq_top.mp h
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact hV (le_bot_iff.mp hle)
    · exact hF U hU hle
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x, x.2, fun h0 => hx ⟨⊥, Finset.mem_insert_self _ _⟩ ?_,
    fun U hU hxU => hx ⟨U, Finset.mem_insert_of_mem hU⟩ hxU⟩
  change (x : E) ∈ (⊥ : Submodule ℚ E)
  rw [h0]
  exact Submodule.zero_mem _

private theorem matrix_linear_ne_zero_lem_34 (h_integral_hyp_2 : IsIdealMatrixExistsPred g M) :
    ∃ σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M, IsCombinatoricsGraphEqPred32 σ₀ ∧ (IsProdIffPred4 M σ₀).1 ≠ 0 := by
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  obtain ⟨σ₀, h_step_hyp_41162, coeff_ne_zero_of_val_lem⟩ := h_integral_hyp_2.2 _ ht
  obtain ⟨x, h_step_hyp_61810, hx1⟩ := combinatorics_graph_eq_of_matrix_lem_146 ht 1
  refine ⟨σ₀, h_step_hyp_41162, fun h => coeff_ne_zero_of_val_lem ?_⟩
  have core_arithmetic_eq_lem_15176 : Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x (IsProdIffPred4 M σ₀).1 = 0 := by rw [h, map_zero]
  have mvpoly_poly_tot_deg_le_lem_206 : (IsProdIffPred4 M σ₀).1 = ∏ s, matrixSumMatrixDef_10 M (σ₀ s) := by
    simp [IsProdIffPred4]
  rw [mvpoly_poly_tot_deg_le_lem_206, map_prod] at core_arithmetic_eq_lem_15176
  rw [← core_arithmetic_eq_lem_15176, prodMatrixDef_2, ← h_step_hyp_61810]
  refine Finset.prod_congr rfl fun s _ => ?_
  change _ = (matrixSumMatrixDef_10 M (σ₀ s)).1 x
  rw [combinatorics_graph_eq_lem_210, hx1, one_mul]

theorem PolynomialRingsNs1208.matrix_linear_prop_of_ideal_prime_lem_10 (hN2 : PolynomialRingsNs28.IdealSubmodulePrimeStruct) (h_integral_hyp_2 : IsIdealMatrixExistsPred g M)
    (P : PolynomialRingsNs1208 g M)
    (hQ : ∀ Q : Ideal P.ring, Q.IsPrime →
      (∀ σ, IsCombinatoricsGraphEqPred32 σ → ∀ x : P.ring,
        (x : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ).1 → x ∈ Q) →
      2 ≤ Q.height) :
    ∃ (σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) (n₂ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ),
      IsCombinatoricsGraphEqPred32 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧ (IsProdIffPred4 M σ₀).1 ≠ 0 ∧
      sumDef_478 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
        (x₁ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ₀).1 →
        (x₂ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂) →
        IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂) := by
  classical
  have hmem : ∀ σ, algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ).1 ∈ P.ring := fun σ => by
    rw [← P.witt_subspace_prop_lem_438 σ]
    exact P.mvpoly_poly_abs_mem_lem _
  have : IsNoetherianRing P.ring := isNoetherianRing_of_fg ⟨Finset.univ.image P.wittSubspaceDef_824, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have : IsIntegrallyClosed P.ring := P.normal
  let χ : {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M // IsCombinatoricsGraphEqPred32 σ} → P.ring :=
    fun σ => ⟨_, hmem σ.1⟩
  obtain ⟨σ₀, h_step_hyp_41162, h₀⟩ := matrix_linear_ne_zero_lem_34 (M := M) h_integral_hyp_2
  have h_submodule_mem_hyp_38 : ∀ i, χ i ∈ Submodule.span ℚ (Set.range χ) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have h_le_hyp_8654 : χ ⟨σ₀, h_step_hyp_41162⟩ ≠ 0 := by
    intro h
    apply h₀
    apply IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
    rw [map_zero]
    exact congrArg Subtype.val h
  have hprime : ∀ Q : Ideal P.ring, Q.IsPrime → Ideal.span (Set.range χ) ≤ Q → 2 ≤ Q.height := by
    intro Q hQp hle
    refine hQ Q hQp fun σ hσ x hx => ?_
    rw [show x = χ ⟨σ, hσ⟩ from Subtype.ext hx]
    exact hle (Ideal.subset_span ⟨_, rfl⟩)
  obtain ⟨F, h_step_hyp_47076, hreg, -⟩ := hN2 ℚ P.ring χ hprime (χ ⟨σ₀, h_step_hyp_41162⟩) (h_submodule_mem_hyp_38 _) h_le_hyp_8654
  obtain ⟨x, hxV, hx0, hxF⟩ := matrix_linear_exists_of_submodule_lem_22 (Submodule.span ℚ (Set.range χ)) F
    (fun h => h_le_hyp_8654 ((Submodule.mem_bot ℚ).mp (h ▸ h_submodule_mem_hyp_38 _))) h_step_hyp_47076
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxV
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
  choose m hm using fun i => hb i (Finset.mem_univ i)
  have polynomial_rings_eq_lem_496 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)
  let n₂ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ := fun σ =>
    if h : IsCombinatoricsGraphEqPred32 σ then m ⟨σ, h⟩ else 0
  let c : P.ring := ((b : ℤ) : ℚ) • x
  have h_mem_hyp_452 : c ∈ Submodule.span ℚ (Set.range χ) := Submodule.smul_mem _ _ hxV
  have hcF : ∀ U ∈ F, c ∉ U := fun U hU hc => hxF U hU ((U.smul_mem_iff polynomial_rings_eq_lem_496).mp hc)
  have hc0 : c ≠ 0 := smul_ne_zero polynomial_rings_eq_lem_496 hx0
  have hmi : ∀ i, ((b : ℤ) : ℚ) * q i = (m i : ℚ) := fun i => by
    rw [← zsmul_eq_mul, ← hm i, eq_intCast]
  have e1 : (c : WittSubspaceStruct322 g) = ∑ i, ((m i : ℤ) : WittSubspaceStruct322 g) *
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M i.1).1 := by
    have hc : (c : WittSubspaceStruct322 g) = P.ring.val (∑ i, ((b : ℤ) : ℚ) • q i • χ i) := by
      rw [← Finset.smul_sum, hq]
      rfl
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_smul, hmi, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rfl
  have e2 : algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂) = ∑ i, ((m i : ℤ) : WittSubspaceStruct322 g) *
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M i.1).1 := by
    rw [sumDef_478, map_sum, ← Fintype.sum_subtype_add_sum_subtype IsCombinatoricsGraphEqPred32]
    have hz : ∀ i : {σ // ¬ IsCombinatoricsGraphEqPred32 σ},
        algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) ((n₂ i.1 : combinatoricsGraphDef_64 g) * (IsProdIffPred4 M i.1).1) = 0 :=
      fun i => by rw [show n₂ i.1 = 0 from dite_eq_right_iff.mpr fun h => absurd h i.2, Int.cast_zero, zero_mul, map_zero]
    rw [Finset.sum_eq_zero fun i _ => hz i, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₂ i.1 = m i from dite_eq_left_of_eq_true (eq_true i.2), map_mul, map_intCast]
  have h_eq_hyp_6084 : (c : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂) := e1.trans e2.symm
  refine ⟨σ₀, n₂, h_step_hyp_41162, fun σ hσ => ?_, h₀, fun h => hc0 ?_, fun x₁ x₂ h₁ h₂ => ?_⟩
  · by_contra hp
    exact hσ (by simp [n₂, hp])
  · apply Subtype.ext
    rw [h_eq_hyp_6084, h, map_zero]
    rfl
  · have e₁ : x₁ = χ ⟨σ₀, h_step_hyp_41162⟩ := Subtype.ext h₁
    have e₂ : x₂ = c := Subtype.ext (h₂.trans h_eq_hyp_6084.symm)
    subst e₁ e₂
    rw [← Ideal.Quotient.algebraMap_eq]
    exact (isSMulRegular_algebraMap_iff _).mpr (hreg c h_mem_hyp_452 hcF)

end Arithmetic2.AbelianHeights
