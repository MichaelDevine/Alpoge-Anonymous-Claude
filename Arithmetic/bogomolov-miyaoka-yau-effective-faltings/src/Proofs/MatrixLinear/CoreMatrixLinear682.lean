import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open Filter

namespace Arithmetic2.MilnorWood.Core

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

private lemma matrix_linear_prop_lem_1122 (hC : IdealCoeffStruct) {U V : MatrixLinearNs626 X n} {J : X → ℂ} (hU : U.IsMatrixLinearEqPred1430)
    (hV : U.IsCoeffEqZeroPred6 V J) {φ : X → ℝ} (h : U.ConvexMeasureAlgebraNs φ) : V.ConvexMeasureAlgebraNs φ :=
  (hC n X U V J hU hV).2.2.1 φ h

private lemma convex_measure_subset_lem_22 {U V : MatrixLinearNs626 X n} {J : X → ℂ} (hV : U.IsCoeffEqZeroPred6 V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨-, -, ⟨h, -, h_step_hyp_61992, -⟩, -⟩ := hV
  rw [h_step_hyp_61992]
  exact fun x hx => hx.1

private lemma matrix_linear_eq_lem_5178 (hM : IsMvpolyPolyProdExistsPred2) {U V : MatrixLinearNs626 X n} {J : X → ℂ} (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    (hV : U.IsCoeffEqZeroPred6 V J) (l : Fin n) : V.MatrixLinearNs1264 fun x => U.p x l := by
  have h := (hM n X U hU).1 (MvPolynomial.X l)
  simp only [MvPolynomial.eval_X] at h
  exact hV.2.2.2.1 _ h

private lemma matrix_linear_le_lem_1022 (hH : CoreArithmeticNs56.FinrankSubmoduleStruct22) {W : MatrixLinearNs626 X (n + 1)} (hW : W.IsMvpolyPolyAbsNeZeroPred2) {φ ψ : X → ℝ}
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
  intro h_eq_hyp_746 hE primeDef_116 h_step_hyp_46754 h_step_hyp_1296 n c μ t i X _ A U ψ W L hB hW hWU hWp hψ hL hμ ht h_eq_hyp_6892 η hη
  obtain ⟨Λ, h_step_hyp_40176⟩ : ∃ Λ : A.CoreArithmeticNs172 i → ℝ, Λ = L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • W.α := ⟨_, rfl⟩
  have h_step_hyp_15734 : W.MatrixLinearNs220 W.α := (h_eq_hyp_746.matrix_linear_prop_of_norm_lem_16 (n + 1) _ W hW.1).2.2.2.2.2.2.1
  have h_le_hyp_12380 : W.ConvexMeasureAlgebraNs L := matrix_linear_prop_lem_1774 hL
  have hΛ : W.ConvexMeasureAlgebraNs Λ := by
    rw [h_step_hyp_40176]
    exact Submodule.add_mem _ (Submodule.sub_mem _ h_le_hyp_12380 (Submodule.smul_mem _ _ hψ))
      (Submodule.smul_mem _ _ (Submodule.subset_span h_step_hyp_15734))
  obtain ⟨r, x, h_inj_hyp_270, hxW, h_step_hyp_41466, hσ⟩ := h_step_hyp_46754 n c μ t _ W Λ hW hΛ hμ ht h_eq_hyp_6892
  obtain ⟨V, χ, hWV, h_step_hyp_34172, hχ, schemes_curves_eq_lem_3492, hdim⟩ := h_step_hyp_1296 n r _ W x hW h_inj_hyp_270 hxW
  have hV : V.IsMatrixLinearEqPred1430 := (h_eq_hyp_746.change (n + 1) _ W V 1 hW hWV).1
  have h_step_hyp_62642 : V.MatrixLinearNs48 (L + (μ : ℝ) • χ) :=
    matrix_linear_prop_lem_2458 h_eq_hyp_746.matrix_linear_prop_of_norm_lem_16 hV.1 (matrix_linear_prop_lem_88 h_eq_hyp_746.change hW hWV hL) hχ μ
  have h_step_hyp_5734 : ∀ j (h : i ≤ j), W.AbelianHeightsNs8 (A.matrix_linear_eq_lem_192 h) ((A.N j).relIndex (A.N i)) :=
    fun j h => ((primeDef_116 X A j).2.2.2.2.2 i h).2.2 (n + 1) W
  by_cases hfr : ∃ᶠ j in atTop, ∃ h : i ≤ j,
      η * (A.N j).relIndex (A.N i) ≤ (dim ((V.pull (A.matrix_linear_eq_lem_192 h)).core_arithmetic_eq_lem_244 ((L + (μ : ℝ) • χ) ∘ A.matrix_linear_eq_lem_192 h)) : ℝ)
  · exfalso
    have h_mem_hyp_1128 : V.ConvexMeasureAlgebraNs (ψ ∘ A.proj i) := matrix_linear_prop_lem_1122 h_eq_hyp_746.change hW hWV hψ
    have hβ : V.ConvexMeasureAlgebraNs (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) :=
      Submodule.sub_mem _ (matrix_linear_prop_lem_1774 h_step_hyp_62642) (Submodule.smul_mem _ _ h_mem_hyp_1128)
    have h_inj_hyp_66 : 0 < (A.N i).index := (primeDef_116 X A i).1
    have h_nat_deg_le_hyp_24 : ∀ V' J, V.IsCoeffEqZeroPred6 V' J → 0 ≤ V'.IsAbsEventuallyPred14 (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) := by
      intro V' J h_step_hyp_16600
      obtain ⟨hV', -, -, h_step_hyp_35316⟩ := h_eq_hyp_746.change (n + 1) _ V V' J hV h_step_hyp_16600
      have h_step_hyp_25418 : V'.MatrixLinearNs48 (L + (μ : ℝ) • χ) := matrix_linear_prop_lem_88 h_eq_hyp_746.change hV h_step_hyp_16600 h_step_hyp_62642
      have h_sum_mem_hyp_42 : V'.ConvexMeasureAlgebraNs (ψ ∘ A.proj i) := matrix_linear_prop_lem_1122 h_eq_hyp_746.change hV h_step_hyp_16600 h_mem_hyp_1128
      refine matrix_linear_le_lem_1022 hE.val_fld_5310 hV'.1 (matrix_linear_prop_lem_1774 h_step_hyp_25418) h_sum_mem_hyp_42 ?_
      have hmaps : Set.MapsTo (A.proj i) V'.Ω U.Ω :=
        fun y hy => hWU (convex_measure_subset_lem_22 hWV (convex_measure_subset_lem_22 h_step_hyp_16600 hy))
      have absDef_164 : ∀ l, V'.MatrixLinearNs1264 fun y => U.p (A.proj i y) l := by
        intro l
        have h := matrix_linear_eq_lem_5178 h_eq_hyp_746.matrix_linear_prop_of_norm_lem_16 hV.1 h_step_hyp_16600 l
        simpa [h_step_hyp_34172, hWp] using h
      refine hB i n V' (L + (μ : ℝ) • χ) (η / (A.N i).index) hV' hmaps absDef_164 h_step_hyp_25418 (by positivity) ?_
      refine hfr.mono fun j ⟨h, hj⟩ => ⟨h, ?_⟩
      have h_step_hyp_59928 : V.AbelianHeightsNs8 (A.matrix_linear_eq_lem_192 h) ((A.N j).relIndex (A.N i)) :=
        ((h_eq_hyp_746.change (n + 1) _ W V 1 hW hWV).2.2.2 _ (A.matrix_linear_eq_lem_192 h) _ (h_step_hyp_5734 j h)).1
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ A.matrix_linear_eq_lem_192 h) (A.matrix_linear_eq_lem_192 h ⁻¹' V.Ω) :=
        ((h_eq_hyp_746.matrix_linear_prop_of_norm_lem_16 (n + 1) _ V hV.1).2.2.2.2.2.2.2.2 _ (matrix_linear_prop_lem_1774 h_step_hyp_62642)).1.comp
          ((primeDef_116 X A j).2.2.2.2.2 i h).2.1.continuous.continuousOn fun _ hz => hz
      rw [((h_step_hyp_35316 _ (A.matrix_linear_eq_lem_192 h) _ h_step_hyp_59928).2.2.2.2 _ hcont).2.2.2]
      have hidx : ((A.N j).index : ℝ) = (A.N j).relIndex (A.N i) * (A.N i).index := by
        exact_mod_cast (Subgroup.relIndex_mul_index (A.anti h)).symm
      have hI : ((A.N i).index : ℝ) ≠ 0 := by positivity
      rw [hidx, show η / (A.N i).index * ((A.N j).relIndex (A.N i) * (A.N i).index : ℝ) =
        η * (A.N j).relIndex (A.N i) by field_simp]
      exact hj
    obtain ⟨k, hk, g, hg, hg0⟩ := hE.dual n _ V _ hV hβ (Or.inr h_nat_deg_le_hyp_24) (1 / t) (by positivity)
    have h_step_hyp_34350 : V.α = W.α := by
      funext y
      simp only [MatrixLinearNs626.α, h_step_hyp_34172]
    have h_eq_hyp_9734 : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [h_step_hyp_34350, h_step_hyp_40176]
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [h_eq_hyp_9734] at hg
    obtain ⟨g', hg', hgg', h_mem_hyp_1406⟩ := schemes_curves_eq_lem_3492 ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) g hg
    have h_eq_hyp_5572 : g' = 0 := hσ k hk g' hg' h_mem_hyp_1406
    apply hg0
    funext y
    by_cases hy : y ∈ V.Ω
    · rw [← hgg' hy, h_eq_hyp_5572]
    · exact hg.2.1 y hy
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj h
    have hj' : (dim ((V.pull (A.matrix_linear_eq_lem_192 h)).core_arithmetic_eq_lem_244 ((L + (μ : ℝ) • χ) ∘ A.matrix_linear_eq_lem_192 h)) : ℝ) <
        η * (A.N j).relIndex (A.N i) := by
      by_contra hc
      exact hj ⟨h, not_lt.mp hc⟩
    have hd := hdim (A.CoreArithmeticNs172 j) (A.matrix_linear_eq_lem_192 h) ((A.N j).relIndex (A.N i)) μ L (h_step_hyp_5734 j h) h_le_hyp_12380
    have hd' : (dim ((W.pull (A.matrix_linear_eq_lem_192 h)).core_arithmetic_eq_lem_244 (L ∘ A.matrix_linear_eq_lem_192 h)) : ℝ) ≤
        dim ((V.pull (A.matrix_linear_eq_lem_192 h)).core_arithmetic_eq_lem_244 ((L + (μ : ℝ) • χ) ∘ A.matrix_linear_eq_lem_192 h)) +
          r * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : W.convex_measure_eq_lem_7024 (Λ + (c / t : ℝ) • W.α) =
        W.convex_measure_eq_lem_7024 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
      rw [h_step_hyp_40176]
      congr 1
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvol] at h_step_hyp_41466
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) ≤
        (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          W.convex_measure_eq_lem_7024 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α)) := by
      calc (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1))
          = ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
              (r * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            W.convex_measure_eq_lem_7024 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
            gcongr
        _ = _ := by ring
    nlinarith [hd', hj', key]

end Arithmetic2.MilnorWood.Core
