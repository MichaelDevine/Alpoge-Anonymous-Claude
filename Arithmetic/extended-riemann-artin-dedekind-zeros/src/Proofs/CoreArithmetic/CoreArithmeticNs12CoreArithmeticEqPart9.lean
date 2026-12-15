module

public import Proofs.CoreArithmetic.CoreArithmeticNs12WittSubspaceNs710Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem core_arithmetic_eq_zero_lem_256 {v : WittSubspaceAbstractNs p} {l : ℕ} (c : WittSubspaceNs46 p) (h : v l = 0) : (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem witt_subspace_eq_lem_1050 {v v' : WittSubspaceAbstractNs p} {n : ℕ} (c : WittSubspaceNs46 p) (h : v.IsAbsEqPred2 n v') : (c • v).IsAbsEqPred2 n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem supp_eq_zero_lem (v : WittSubspaceAbstractNs p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem core_arithmetic_prop_lem_1632 (digits : IsWittTeichmullerPrimeExistsPred2) (zero : WittSubspaceStruct130) (cancel : MatrixLinearNs2446) (h_step_hyp_27088 : IsPrimeEqPred78)
    (IsCombinatoricsGraphIffPred16 : WittSubspaceNs710) (polynomial_rings_eq_lem_5784 : CoreArithmeticNs1758) (base : ArtinGaloisNs2108) (move : MatrixLinearNs542) (convexMeasureDef_208 : IsWittTeichmullerPrimeExistsPred4)
    (prod_exists_lem_32 : MatrixLinearNs2422) (h_step_hyp_26170 : IsPrimeEqPred4) (expSumIntegralDef : MatrixLinearNs276) (coreArithmeticDef_120 : WittSubspaceNs1132) : IsMatrixEqPred2 := by
  intro lim primeSpectrumIdealPrimeSpectrumDef_10 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', IsAbsEqPred40 O v j y → IsAbsEqPred40 O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl))
  let line : WittSubspaceAbstractNs p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (IsAbsEqPred40 O v j)
  have zmod_ne_lem_42 : ∀ {v j y}, IsAbsEqPred40 O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (IsAbsEqPred40 O v j) ⟨y, hy⟩) hy
  have h_step_hyp_3254 : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.IsAbsEqPred2 (m + 1) v' →
      O.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) = O.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v') := fun v v' j h0 h_deriv_hyp_28 hc =>
    polynomial_rings_eq_lem_5784 lim (IsCombinatoricsGraphIffPred16 digits) p m Ω κ X O _ _ (core_arithmetic_eq_zero_lem_256 _ h0) (core_arithmetic_eq_zero_lem_256 _ h_deriv_hyp_28) (witt_subspace_eq_lem_1050 _ hc)
  let C : ℕ → Set (WittSubspaceAbstractNs p) := fun i => {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, IsAbsEqPred40 O v j y ∧
    ∀ s : MatrixLinearNs806 p m, IsCoreArithmeticEqPred504 s i → X.a s • y = y}
  have h_step_hyp_26798 : ∀ i (v : WittSubspaceAbstractNs p), v.IsWittSubspaceExistsPred4 → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have artinGaloisDef_144 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have IsNcardAbsEqZeroPred : i ∈ ({0, i} : Finset ℕ) := by simp
    refine coreArithmeticDef_120 primeSpectrumIdealPrimeSpectrumDef_10 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (mvpolyPolyDef_42 a j), base lim p m Ω κ X O a j (hF 0 artinGaloisDef_144) ha hj,
        fun s hs => prod_exists_lem_32 p m Ω κ X s i a j (hF 0 artinGaloisDef_144) (hF i IsNcardAbsEqZeroPred) hs⟩
    · intro v v' core_arithmetic_eq_lem_15176 h_step_hyp_31844 h_step_hyp_5088 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := core_arithmetic_eq_lem_15176 (h_step_hyp_31844 0 artinGaloisDef_144) (h_step_hyp_31844 i IsNcardAbsEqZeroPred) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, h_step_hyp_3254 v v' j (h_step_hyp_31844 0 artinGaloisDef_144) (h_step_hyp_5088 0 artinGaloisDef_144) hc]⟩, hs⟩
    · intro g v core_arithmetic_eq_lem_15176 h_step_hyp_31844 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := core_arithmetic_eq_lem_15176 (h_step_hyp_31844 0 artinGaloisDef_144) (h_step_hyp_31844 i IsNcardAbsEqZeroPred) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (h_step_hyp_31844 0 artinGaloisDef_144) (hg 0 artinGaloisDef_144).1 (hg 0 artinGaloisDef_144).2 hy, fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, h_step_hyp_26170 p m g s i hs' (hg 0 artinGaloisDef_144).1 (hg i IsNcardAbsEqZeroPred).1 (hg 0 artinGaloisDef_144).2 (hg i IsNcardAbsEqZeroPred).2, map_mul,
        mul_smul, hs s hs']
    · intro a t v core_arithmetic_eq_lem_15176 h_step_hyp_31844 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := core_arithmetic_eq_lem_15176 (h_step_hyp_31844 0 artinGaloisDef_144) (h_step_hyp_31844 i IsNcardAbsEqZeroPred) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ artinGaloisDef_144)
      have hai : a ≠ i := fun e => ha (e ▸ IsNcardAbsEqZeroPred)
      obtain ⟨y', hy', ht⟩ := convexMeasureDef_208 lim cancel h_step_hyp_27088 p m Ω κ X O a t v j y ha0 (h_step_hyp_31844 0 artinGaloisDef_144) hj hy
      exact ⟨y', hy', fun s hs' => expSumIntegralDef lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 → IsAbsEqPred40 O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := h_step_hyp_26798 _ v hu h0 (supp_eq_zero_lem v) h0 (supp_eq_zero_lem v) j hj
    rw [zmod_ne_lem_42 hy]
    exact hy
  refine ⟨{
    toWittSubspaceStruct198 := O
    line := line
    congr := ?_
    int := ?_
    prop_fld_1620 := ?_
    prop_fld_534 := ?_
    swap := ?_
    abs_eq_zero_fld := ?_
    matrix_linear_exists_of_matrix_lem_30 := ?_ }⟩
  · intro v v' j h0 h_deriv_hyp_28 hu hj hc
    have hg := good v j h0 hu hj
    exact (zmod_ne_lem_42 (y := line v j) ⟨hg.1, by rw [hg.2, h_step_hyp_3254 v v' j h0 h_deriv_hyp_28 hc]⟩).symm
  · intro a j h0 ha hj
    exact zmod_ne_lem_42 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (zmod_ne_lem_42 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := convexMeasureDef_208 lim cancel h_step_hyp_27088 p m Ω κ X O a t v j _ ha h0 hj (good v j h0 hu hj)
    rw [zmod_ne_lem_42 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := h_step_hyp_26798 i v hu h0 hi h0 hi j hj
    rw [zmod_ne_lem_42 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
