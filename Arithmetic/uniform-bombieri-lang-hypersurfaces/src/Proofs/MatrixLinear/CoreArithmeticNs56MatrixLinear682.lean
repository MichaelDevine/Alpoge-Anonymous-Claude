import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open Filter

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma matrix_linear_prop_lem_682 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {B : X → ℝ}
    (hB : U.MatrixLinearNs220 B) (m : ℕ) : U.MatrixLinearNs220 ((m : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, h0, -, matrix_linear_le_lem_250, -⟩ := hM n X U hU
  induction m with
  | zero => simpa using h0
  | succ m ih => simpa [add_smul] using matrix_linear_le_lem_250 _ _ ih hB

private lemma matrix_linear_prop_lem_2458 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    {φ χ : X → ℝ} (hφ : U.MatrixLinearNs48 φ) (hχ : U.MatrixLinearNs48 χ) (m : ℕ) : U.MatrixLinearNs48 (φ + (m : ℝ) • χ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hχ
  have matrix_linear_le_lem_250 := (hM n X U hU).2.2.2.2.2.2.2.1
  refine ⟨B + (m : ℝ) • C, B' + (m : ℝ) • C', matrix_linear_le_lem_250 _ _ hB (matrix_linear_prop_lem_682 hM hU hC m),
    matrix_linear_le_lem_250 _ _ hB' (matrix_linear_prop_lem_682 hM hU hC' m), ?_⟩
  rw [smul_sub]
  abel

private lemma matrix_linear_prop_lem_1774 {U : MatrixLinearNs626 X n} {φ : X → ℝ} (h : U.MatrixLinearNs48 φ) : U.ConvexMeasureAlgebraNs φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma matrix_linear_prop_lem_88 (hC : IdealCoeffStruct) {U V : MatrixLinearNs626 X n} {J : X → ℂ} (hU : U.IsMatrixLinearEqPred1430)
    (hV : U.IsCoeffEqZeroPred6 V J) {φ : X → ℝ} (h : U.MatrixLinearNs48 φ) : V.MatrixLinearNs48 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  obtain ⟨-, h_supp_mem_hyp_54, -⟩ := hC n X U V J hU hV
  exact ⟨B, B', h_supp_mem_hyp_54 B hB, h_supp_mem_hyp_54 B' hB', rfl⟩

private lemma matrix_linear_le_lem_1022 (hH : FinrankSubmoduleStruct22) {W : MatrixLinearNs626 X (n + 1)} (hW : W.IsMvpolyPolyAbsNeZeroPred2) {φ ψ : X → ℝ}
    (hφ : W.ConvexMeasureAlgebraNs φ) (hψ : W.ConvexMeasureAlgebraNs ψ)
    (h_frequently_hyp : ∃ᶠ l in polynomial_rings_exists_of_prime_lem n, (W.poly_eq_lem_2 l).degree_2 ψ ≤ 2 * (W.poly_eq_lem_2 l).degree_2 φ) :
    0 ≤ W.IsAbsEventuallyPred14 (φ - (1 / 2 : ℝ) • ψ) := by
  obtain ⟨h_eq_hyp_9320, -⟩ := hH n X W hW
  have hφ' := h_eq_hyp_9320 φ hφ
  have hψ' := h_eq_hyp_9320 ψ hψ
  obtain ⟨l, hl, hlφ, h_step_hyp_10774⟩ := (h_frequently_hyp.and_eventually (hφ'.1.and hψ'.1)).exists
  have hneg : W.ConvexMeasureAlgebraNs ((-(1 / 2 : ℝ)) • ψ) := Submodule.smul_mem _ _ hψ
  rw [sub_eq_add_neg, ← neg_smul, hφ'.2.2 _ hneg, hψ'.2.1]
  rw [hlφ, h_step_hyp_10774] at hl
  linarith

theorem matrix_linear_exists_lem_450 : IsMatrixLinearEqPred1520 := by
  intro h_eq_hyp_746 h_eq_hyp_8052 h_step_hyp_15350 h_step_hyp_46754 h_step_hyp_1296 h_step_hyp_29510 n d μ E X _ U y L hE hU hy hL hμ η hη
  obtain ⟨Λ, h_step_hyp_40176⟩ : ∃ Λ : X → ℝ, Λ = L - (1 / 2 : ℝ) • IsSuppAbsLePred y + U.α := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_29700, -, -, h_step_hyp_49264, hcover, -⟩ := h_step_hyp_29510 (n + 1) d X U y hU.1 hy
  have h_step_hyp_15734 : U.MatrixLinearNs220 U.α := (h_eq_hyp_746.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU.1).2.2.2.2.2.2.1
  have h_le_hyp_12380 : U.ConvexMeasureAlgebraNs L := matrix_linear_prop_lem_1774 hL
  have hΛ : U.ConvexMeasureAlgebraNs Λ := by
    rw [h_step_hyp_40176]
    exact Submodule.add_mem _ (Submodule.sub_mem _ h_le_hyp_12380 (Submodule.smul_mem _ _ (Submodule.subset_span h_step_hyp_29700)))
      (Submodule.subset_span h_step_hyp_15734)
  obtain ⟨r, ξ, h_step_hyp_17246, h_step_hyp_18166, h_step_hyp_41466, hσ⟩ := h_step_hyp_46754 n μ X U Λ hU hΛ hμ
  obtain ⟨V, χ, hUV, h_step_hyp_34172, hχ, schemes_curves_eq_lem_3492, hdim⟩ := h_step_hyp_1296 n r X U ξ hU h_step_hyp_17246 h_step_hyp_18166
  have hV : V.IsMatrixLinearEqPred1430 := (h_eq_hyp_746.change (n + 1) X U V 1 hU hUV).1
  have h_step_hyp_62642 : V.MatrixLinearNs48 (L + (μ : ℝ) • χ) :=
    matrix_linear_prop_lem_2458 h_eq_hyp_746.matrix_linear_prop_of_norm_lem_16 hV.1 (matrix_linear_prop_lem_88 h_eq_hyp_746.change hU hUV hL) hχ μ
  by_cases hfr : ∃ᶠ j in atTop,
      η * (E j).deg ≤ (dim ((V.pull ((E j).proj y)).core_arithmetic_eq_lem_244 ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) : ℝ)
  · exfalso
    have hyV : V.IsContInjEqZeroPred y := h_step_hyp_49264 V 1 hUV
    obtain ⟨h_mem_hyp_1128, -, -, -, h_step_hyp_6130, -⟩ := h_step_hyp_29510 (n + 1) d X V y hV.1 hyV
    have hβ : V.ConvexMeasureAlgebraNs (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • IsSuppAbsLePred y) :=
      Submodule.sub_mem _ (matrix_linear_prop_lem_1774 h_step_hyp_62642) (Submodule.smul_mem _ _ (Submodule.subset_span h_mem_hyp_1128))
    have h_nat_deg_le_hyp_24 : ∀ V' J, V.IsCoeffEqZeroPred6 V' J → 0 ≤ V'.IsAbsEventuallyPred14 (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • IsSuppAbsLePred y) := by
      intro V' J h_step_hyp_16600
      obtain ⟨hV', -, -, h_step_hyp_35316⟩ := h_eq_hyp_746.change (n + 1) X V V' J hV h_step_hyp_16600
      have h_mem_hyp_3384 : V'.IsContInjEqZeroPred y := (h_step_hyp_29510 (n + 1) d X V y hV.1 hyV).2.2.2.1 V' J h_step_hyp_16600
      have h_sum_mem_hyp_42 : V'.MatrixLinearNs220 (IsSuppAbsLePred y) := (h_step_hyp_29510 (n + 1) d X V' y hV'.1 h_mem_hyp_3384).1
      have h_step_hyp_25418 : V'.MatrixLinearNs48 (L + (μ : ℝ) • χ) := matrix_linear_prop_lem_88 h_eq_hyp_746.change hV h_step_hyp_16600 h_step_hyp_62642
      refine matrix_linear_le_lem_1022 h_eq_hyp_8052 hV'.1 (matrix_linear_prop_lem_1774 h_step_hyp_25418) (Submodule.subset_span h_sum_mem_hyp_42) ?_
      refine hE n X V' y (L + (μ : ℝ) • χ) η hV' h_mem_hyp_3384 h_step_hyp_25418 hη ?_
      refine hfr.mono fun j hj => ?_
      obtain ⟨h_step_hyp_12722, h_step_hyp_46548⟩ := h_step_hyp_6130 (E j)
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ (E j).proj y) ((E j).proj y ⁻¹' V.Ω) :=
        ((h_eq_hyp_746.matrix_linear_prop_of_norm_lem_16 (n + 1) X V hV.1).2.2.2.2.2.2.2.2 _ (matrix_linear_prop_lem_1774 h_step_hyp_62642)).1.comp
          h_step_hyp_12722.continuousOn fun _ hz => hz
      rw [((h_step_hyp_35316 _ ((E j).proj y) (E j).deg h_step_hyp_46548).2.2.2.2 _ hcont).2.2.2]
      exact hj
    obtain ⟨k, hk, h, hh, infPlaceFinPlaceDiscrDef⟩ := h_step_hyp_15350 n X V _ hV hβ (Or.inr h_nat_deg_le_hyp_24) 1 one_pos
    have h_step_hyp_34350 : V.α = U.α := by
      funext x
      simp only [MatrixLinearNs626.α, h_step_hyp_34172]
    have h_eq_hyp_9734 : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • IsSuppAbsLePred y + (1 : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [h_step_hyp_34350, h_step_hyp_40176]
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [h_eq_hyp_9734] at hh
    obtain ⟨g, hg, hgf, h_step_hyp_15664⟩ := schemes_curves_eq_lem_3492 ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) h hh
    have hg0 : g = 0 := hσ k hk g hg h_step_hyp_15664
    apply infPlaceFinPlaceDiscrDef
    funext x
    by_cases hx : x ∈ V.Ω
    · rw [← hgf hx, hg0]
    · exact hh.2.1 x hx
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj
    rw [not_le] at hj
    have hd := hdim ((E j).Over y) ((E j).proj y) (E j).deg μ L (hcover (E j)).2 h_le_hyp_12380
    have hd' : (dim ((U.pull ((E j).proj y)).core_arithmetic_eq_lem_244 (L ∘ (E j).proj y)) : ℝ) ≤
        dim ((V.pull ((E j).proj y)).core_arithmetic_eq_lem_244 ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) +
          r * ((E j).deg * U.deg_ne_lem * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : U.convex_measure_eq_lem_7024 (Λ + (μ : ℝ) • U.α) = U.convex_measure_eq_lem_7024 (L - (1 / 2 : ℝ) • IsSuppAbsLePred y + (μ + 1 : ℝ) • U.α) := by
      rw [h_step_hyp_40176, add_smul, one_smul]
      congr 1
      abel
    rw [hvol] at h_step_hyp_41466
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((E j).deg * U.deg_ne_lem * (μ + n).choose (n + 1)) ≤
        (E j).deg * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          U.convex_measure_eq_lem_7024 (L - (1 / 2 : ℝ) • IsSuppAbsLePred y + (μ + 1 : ℝ) • U.α)) := by
      calc (r : ℝ) * ((E j).deg * U.deg_ne_lem * (μ + n).choose (n + 1))
          = ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) * (r * U.deg_ne_lem * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            U.convex_measure_eq_lem_7024 (L - (1 / 2 : ℝ) • IsSuppAbsLePred y + (μ + 1 : ℝ) • U.α) := mul_le_mul_of_nonneg_left h_step_hyp_41466 h1
        _ = _ := by ring
    nlinarith [hd', hj, key]

end Arithmetic2.MilnorWood.CoreArithmeticNs56
