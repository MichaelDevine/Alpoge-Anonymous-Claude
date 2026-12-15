import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2)

private lemma matrix_linear_prop_lem_1774 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {φ : X → ℝ}
    (h : U.MatrixLinearNs48 φ) : U.ConvexMeasureAlgebraNs φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma matrix_linear_le_lem_924 (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have h_step_hyp_34514 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert h_step_hyp_34514 using 2
    field_simp

private lemma tendsto_eq_lem_124 (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have mvpoly_poly_ideal_exists_lem_42 : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds mvpoly_poly_ideal_exists_lem_42 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (matrix_linear_le_lem_924 n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (matrix_linear_le_lem_924 n μ hμ).2

private lemma tendsto_eq_lem_82 (h_step_hyp_16566 : IsSumLePred68) (h_step_hyp_41566 : IsContEqPred10) {X : Type} [TopologicalSpace X]
    {n d : ℕ} (U : MatrixLinearNs626 X (n + 1)) (y : X → Space2 (d + 2)) (L : X → ℝ) (hU : U.IsMatrixLinearEqPred1430) (hy : U.IsContInjEqZeroPred y)
    (hL : U.MatrixLinearNs48 L) :
    Tendsto (fun t : ℝ => U.convex_measure_eq_lem_7024 (L - (1 / 2 - t) • IsSuppAbsLePred y)) (𝓝 0) (𝓝 (U.convex_measure_eq_lem_7024 (L - (1 / 2 : ℝ) • IsSuppAbsLePred y))) := by
  have hψ : U.ConvexMeasureAlgebraNs (IsSuppAbsLePred y) := Submodule.subset_span (h_step_hyp_41566 (n + 1) d X U y hU.1 hy).1
  have h_le_hyp_12380 : U.ConvexMeasureAlgebraNs L := matrix_linear_prop_lem_1774 hL
  have hB : ∀ k, U.ConvexMeasureAlgebraNs ((![L, IsSuppAbsLePred y] : Fin 2 → X → ℝ) k) := by
    intro k
    fin_cases k
    exacts [h_le_hyp_12380, hψ]
  have hlip := (h_step_hyp_16566 n X (Fin 2) U ![L, IsSuppAbsLePred y] hU hB).1
  have h_step_hyp_40776 : Continuous fun t : ℝ => (![1, t - 1 / 2] : Fin 2 → ℝ) := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  have key : (fun t : ℝ => U.convex_measure_eq_lem_7024 (L - (1 / 2 - t) • IsSuppAbsLePred y)) =
      (fun x : Fin 2 → ℝ => U.convex_measure_eq_lem_7024 (∑ k, x k • (![L, IsSuppAbsLePred y] : Fin 2 → X → ℝ) k)) ∘ fun t => ![1, t - 1 / 2] := by
    funext t
    simp only [Function.comp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    congr 1
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := (hlip.continuous.comp h_step_hyp_40776).tendsto 0
  rw [← key] at h
  simpa using h

private lemma MatrixLinearNs626.Indep.pull {X X' ι : Type} [TopologicalSpace X] [TopologicalSpace X'] {n e : ℕ}
    {U : MatrixLinearNs626 X n} {π : X' → X} (hπ : U.AbelianHeightsNs8 π e) (he : 0 < e) {f : ι → X → ℂ} {h : X → ℂ}
    (hf : U.Indep f h) : (U.pull π).Indep (fun i z => f i (π z)) (fun z => h (π z)) := by
  intro Q hQ
  obtain ⟨x, hx, hhx, hQx⟩ := hf Q hQ
  have coeff_ne_zero_of_val_lem : (π ⁻¹' {x}).Nonempty := by
    by_contra hcon
    have hcard := hπ.2 x hx
    rw [Set.not_nonempty_iff_eq_empty.1 hcon, Set.encard_empty] at hcard
    exact he.ne' (by exact_mod_cast hcard.symm)
  obtain ⟨z, hz⟩ := coeff_ne_zero_of_val_lem
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  refine ⟨z, ?_, ?_, ?_⟩
  · show π z ∈ U.Ω
    rw [hz]
    exact hx
  · show h (π z) ≠ 0
    rw [hz]
    exact hhx
  · simpa only [hz] using hQx

private lemma MatrixLinearNs586.pull (hcover : CoreArithmeticNs3562) {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {n d e m : ℕ} {U : MatrixLinearNs626 X n} {π : X' → X} (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hπ : U.AbelianHeightsNs8 π e) {y : X → Space2 d}
    (hy : MatrixLinearNs586 U y m) : MatrixLinearNs586 (U.pull π) (y ∘ π) m := by
  intro i j hij
  obtain ⟨r, hr, hrx⟩ := hy i j hij
  exact ⟨r ∘ π, (hcover n X X' U π e hU hπ).2.2.2.1 r hr, fun z hz => hrx (π z) hz⟩

theorem matrix_linear_eq_lem_4490 : IsMatrixLinearEqPred1814 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 tower _ val_fld_5936 val_fld_2430 val_fld_768 artin_galois_eq_lem_3614 val_fld_1280 n d m₀ X ι _ _ U y b L h_step_hyp_20834 hopen h_step_hyp_41566 hind hint η hη
  obtain ⟨E, hE⟩ := tower d
  have h_eventually_hyp_110 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ∀ i, ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.convex_measure_eq_lem_7024 (L i - (1 / 2 : ℝ) • IsSuppAbsLePred y) <
        U.convex_measure_eq_lem_7024 (L i - (1 / 2 : ℝ) • IsSuppAbsLePred y) + η / 3 := by
    refine (eventually_gt_atTop 0).and (eventually_all.2 fun i => ?_)
    have h := (tendsto_eq_lem_124 n).mul_const (U.convex_measure_eq_lem_7024 (L i - (1 / 2 : ℝ) • IsSuppAbsLePred y))
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, h_step_hyp_54352⟩ := h_eventually_hyp_110.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)
  have hK1 : 1 ≤ ((n + 1).factorial : ℝ) * K := (matrix_linear_le_lem_924 n μ hμ).1
  have hK0 : K ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hK1
    linarith
  obtain ⟨δ, hδ, h_le_hyp_11792⟩ : ∃ δ > (0 : ℝ), ((n + 1).factorial : ℝ) * K * δ = η / 3 :=
    ⟨η / (3 * (((n + 1).factorial : ℝ) * K)), div_pos hη (by linarith), by field_simp⟩
  have h_eventually_hyp_214 : ∀ᶠ m : ℕ in atTop, m₀ < m ∧ ∀ i, U.convex_measure_eq_lem_7024 (L i - (1 / 2 - ((μ : ℝ) + 1) / m) • IsSuppAbsLePred y) <
      U.convex_measure_eq_lem_7024 (L i - (1 / 2 : ℝ) • IsSuppAbsLePred y) + δ := by
    refine (eventually_gt_atTop m₀).and (eventually_all.2 fun i => ?_)
    have h := (tendsto_eq_lem_82 val_fld_2430 val_fld_768 U y (L i) h_step_hyp_20834 h_step_hyp_41566 (hint i)).comp
      (tendsto_const_div_atTop_nhds_zero_nat ((μ : ℝ) + 1))
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, hm₀, h_supp_subset_hyp_12⟩ := h_eventually_hyp_214.exists
  have hm : 0 < m := by omega
  obtain ⟨X₁, inst₁, π₁, e₁, he₁, h_step_hyp_21980, h_step_hyp_62974, h_step_hyp_37870, h_step_hyp_18544, h_step_hyp_3980⟩ := artin_galois_eq_lem_3614 (n + 1) d m X U y h_step_hyp_20834 hopen h_step_hyp_41566 hm
  obtain ⟨hψ, -, -, -, -, analyticMatrixDef⟩ := val_fld_768 (n + 1) d X U y h_step_hyp_20834.1 h_step_hyp_41566
  obtain ⟨h_step_hyp_50106, h_step_hyp_16122⟩ := analyticMatrixDef X₁ π₁ e₁ h_step_hyp_21980 h_step_hyp_62974
  obtain ⟨-, -, -, -, h_step_hyp_14406, -, -, -, -, hcomp⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.cover (n + 1) X X₁ U π₁ e₁ h_step_hyp_20834.1 h_step_hyp_21980
  have h_eq_hyp_5842 : (U.pull π₁).Indep (fun k x => (y ∘ π₁) x (b k)) 1 := MatrixLinearNs626.Indep.pull h_step_hyp_21980 he₁ hind
  have h_step_hyp_20442 : ∀ i, (U.pull π₁).MatrixLinearNs48 (L i ∘ π₁) := by
    intro i
    obtain ⟨B, B', hB, hB', h⟩ := hint i
    exact ⟨B ∘ π₁, B' ∘ π₁, h_step_hyp_14406 B hB, h_step_hyp_14406 B' hB', by rw [h]; rfl⟩
  set η' : ℝ := η / (3 * (n + 1).factorial) with h_step_hyp_34510
  have val_fld_128 : 0 < η' := by positivity
  obtain ⟨j, hj⟩ := (eventually_all.2 fun i => val_fld_1280 n d μ m E X₁ (U.pull π₁) (y ∘ π₁) b (L i ∘ π₁) hE h_step_hyp_37870
    h_step_hyp_50106 h_eq_hyp_5842 (h_step_hyp_20442 i) hμ hm h_step_hyp_3980 η' val_fld_128).exists
  obtain ⟨-, -, -, -, h_step_hyp_54654, -⟩ := val_fld_768 (n + 1) d X₁ (U.pull π₁) (y ∘ π₁) h_step_hyp_37870.1 h_step_hyp_50106
  have h_eq_hyp_6452 := (h_step_hyp_54654 (E j)).2
  refine ⟨(E j).Over (y ∘ π₁), inferInstance, π₁ ∘ (E j).proj (y ∘ π₁), (E j).deg * e₁, m,
    Nat.mul_pos (E j).deg_pos he₁, hm₀, hcomp _ _ _ h_eq_hyp_6452, h_step_hyp_16122 (E j) h_step_hyp_18544,
    MatrixLinearNs586.pull witt_subspace_eq_of_mvpoly_poly_lem_350.cover h_step_hyp_37870.1 h_eq_hyp_6452 h_step_hyp_3980, fun i => ?_⟩
  set c : ℝ := 1 / 2 - ((μ : ℝ) + 1) / m
  have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs (L i - c • IsSuppAbsLePred y) :=
    Submodule.sub_mem _ (matrix_linear_prop_lem_1774 (hint i)) (Submodule.smul_mem _ c (Submodule.subset_span hψ))
  have hcover : (U.pull π₁).convex_measure_eq_lem_7024 (L i ∘ π₁ - c • IsSuppAbsLePred (y ∘ π₁)) ≤ e₁ * U.convex_measure_eq_lem_7024 (L i - c • IsSuppAbsLePred y) :=
    val_fld_5936 n X X₁ U π₁ e₁ (L i - c • IsSuppAbsLePred y) h_step_hyp_20834 h_step_hyp_21980 h_eq_hyp_1204
  have h1 : (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).core_arithmetic_eq_lem_244 (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ) ≤
      (E j).deg * (K * (U.pull π₁).convex_measure_eq_lem_7024 (L i ∘ π₁ - c • IsSuppAbsLePred (y ∘ π₁)) + η') := hj i
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have hD : (0 : ℝ) ≤ (E j).deg := by positivity
  have he : (1 : ℝ) ≤ e₁ := by exact_mod_cast he₁
  have h_eq_hyp_2494 : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [h_step_hyp_34510]
    field_simp
  have hW : ((n + 1).factorial : ℝ) * K * (U.pull π₁).convex_measure_eq_lem_7024 (L i ∘ π₁ - c • IsSuppAbsLePred (y ∘ π₁)) ≤
      e₁ * (U.convex_measure_eq_lem_7024 (L i - (1 / 2 : ℝ) • IsSuppAbsLePred y) + 2 * η / 3) :=
    calc ((n + 1).factorial : ℝ) * K * (U.pull π₁).convex_measure_eq_lem_7024 (L i ∘ π₁ - c • IsSuppAbsLePred (y ∘ π₁))
        ≤ ((n + 1).factorial : ℝ) * K * (e₁ * U.convex_measure_eq_lem_7024 (L i - c • IsSuppAbsLePred y)) :=
          mul_le_mul_of_nonneg_left hcover (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.convex_measure_eq_lem_7024 (L i - c • IsSuppAbsLePred y)) := by ring
      _ ≤ e₁ * (((n + 1).factorial : ℝ) * K * (U.convex_measure_eq_lem_7024 (L i - (1 / 2 : ℝ) • IsSuppAbsLePred y) + δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_supp_subset_hyp_12 i).le (by linarith)) (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.convex_measure_eq_lem_7024 (L i - (1 / 2 : ℝ) • IsSuppAbsLePred y) + η / 3) := by
          rw [mul_add, h_le_hyp_11792]
      _ ≤ e₁ * (U.convex_measure_eq_lem_7024 (L i - (1 / 2 : ℝ) • IsSuppAbsLePred y) + 2 * η / 3) :=
          mul_le_mul_of_nonneg_left (by linarith [h_step_hyp_54352 i]) (by linarith)
  calc ((n + 1).factorial : ℝ) * (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).core_arithmetic_eq_lem_244 (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ)
      ≤ ((n + 1).factorial : ℝ) * ((E j).deg * (K * (U.pull π₁).convex_measure_eq_lem_7024 (L i ∘ π₁ - c • IsSuppAbsLePred (y ∘ π₁)) + η')) :=
        mul_le_mul_of_nonneg_left h1 hF.le
    _ = (E j).deg * (((n + 1).factorial : ℝ) * K * (U.pull π₁).convex_measure_eq_lem_7024 (L i ∘ π₁ - c • IsSuppAbsLePred (y ∘ π₁)) +
        ((n + 1).factorial : ℝ) * η') := by ring
    _ ≤ (E j).deg * (e₁ * (U.convex_measure_eq_lem_7024 (L i - (1 / 2 : ℝ) • IsSuppAbsLePred y) + 2 * η / 3) + e₁ * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hW ?_) hD
        rw [h_eq_hyp_2494]
        exact le_mul_of_one_le_left (by linarith) he
    _ = (((E j).deg * e₁ : ℕ) : ℝ) * (U.convex_measure_eq_lem_7024 (L i - (1 / 2 : ℝ) • IsSuppAbsLePred y) + η) := by
        push_cast
        ring

end Arithmetic2.MilnorWood.CoreArithmeticNs56
