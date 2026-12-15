import Proofs.CoreArithmetic.CoreArithmeticNs216CoreArithmeticEqPart3
import Proofs.CoreArithmetic.ECoreArithmeticLePart4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CombinatoricsGraphNs486
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs216

theorem sum_eq_lem_1076 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52}
    {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.convex_measure_eq_lem_2552 (F.g v)⁻¹ (F.E.fin v)
    rw [F.convexMeasureDef_462 v] at e ⊢
    have back : A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]

theorem combinatorics_graph_eq_lem_4562 {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') :
    (F.E.PolynomialRingsNs1248 : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]

theorem combinatorics_graph_eq_lem_848 : IsCoreArithmeticEqPred256 := by
  intro _hV hW h_step_hyp_23996 h_step_hyp_47214 h_finite_hyp_132
  obtain ⟨-, -, -, -, -, -, -, -, -, prime_card_exists_lem, -, -, combinatorics_graph_lt_lem_60, prime_card_le_lem_8, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T h_step_hyp_7150 hH hT
  obtain ⟨-, det_eq_lem_132, coreArithmeticDef_2740⟩ := h_step_hyp_7150
  obtain ⟨IsSumPrimeExistsPred2, h_step_hyp_62928, h_step_hyp_7038, abelian_heights_eq_lem_3072⟩ := S.hA.goodReduction F.E
  have h_eq_hyp_1778 : (F.E.PolynomialRingsNs1248 : ℝ) = k * ρ := combinatorics_graph_eq_lem_4562 F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, IsSumPrimeExistsPred2 P * Real.log (P : ℕ) ≤
      2 * ((k : ℝ) * ρ) * F.witt_subspace_eq_lem_40 S := by
    intro t
    refine (h_step_hyp_7038 t).trans (le_of_eq ?_)
    rw [h_eq_hyp_1778, sum_eq_lem_1076 d F, F.convex_measure_eq_lem_4866]
    unfold SchemesCurvesNs262.witt_subspace_eq_lem_40
    ring
  have m1 := combinatorics_graph_lt_lem_60 S IsSumPrimeExistsPred2 (2 * ((k : ℝ) * ρ) * F.witt_subspace_eq_lem_40 S) S.η h_step_hyp_62928 S.val_fld_6058 hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 det_eq_lem_132) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ((H : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have h_step_hyp_38658 : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul h_step_hyp_38658 e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have polynomial_rings_le_lem_1128 := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have log_sum_prod_exists_lem := prime_card_le_lem_8 S s.2 T det_eq_lem_132 (by push_cast; exact hb2)
  have abelian_heights_eq_lem_2914 := prime_card_exists_lem S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧
        IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => prime_card_le_lem_8 S (s.1 - N v * s.2) T (sub_ne_zero.2 (coreArithmeticDef_2740 v))
        (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨WittSubspaceNs1172, c1, h1⟩ := m1
  obtain ⟨SchemesCurvesNs650, c2, h2⟩ := log_sum_prod_exists_lem
  obtain ⟨CoreArithmeticNs626, matrix_linear_eq_lem_12938, h3⟩ := abelian_heights_eq_lem_2914
  refine ⟨WittSubspaceNs1172 ∪ SchemesCurvesNs650 ∪ CoreArithmeticNs626, ?_, ?_⟩
  · have u1 := Finset.card_union_le (WittSubspaceNs1172 ∪ SchemesCurvesNs650) CoreArithmeticNs626
    have core_arithmetic_eq_lem_20322 := Finset.card_union_le WittSubspaceNs1172 SchemesCurvesNs650
    have hc : ((WittSubspaceNs1172 ∪ SchemesCurvesNs650 ∪ CoreArithmeticNs626).card : ℝ) ≤ WittSubspaceNs1172.card + SchemesCurvesNs650.card + CoreArithmeticNs626.card := by
      have : (WittSubspaceNs1172 ∪ SchemesCurvesNs650 ∪ CoreArithmeticNs626).card ≤ WittSubspaceNs1172.card + SchemesCurvesNs650.card + CoreArithmeticNs626.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at matrix_linear_eq_lem_12938
    calc ((WittSubspaceNs1172 ∪ SchemesCurvesNs650 ∪ CoreArithmeticNs626).card : ℝ) ≤ WittSubspaceNs1172.card + SchemesCurvesNs650.card + CoreArithmeticNs626.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.witt_subspace_eq_lem_40 S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, val_fld_2436⟩, val_fld_5392⟩ := hB
    have witt_subspace_eq_lem_336 : IsSumPrimeExistsPred2 P ≤ S.η := h1 P hP hB1
    obtain ⟨core_arithmetic_exists_lem_182, -⟩ := h2 P hP val_fld_2436
    have matrix_linear_ne_zero_lem_334 := h3 P hP val_fld_5392
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 :=
        fun e => core_arithmetic_exists_lem_182 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (matrix_linear_ne_zero_lem_334 v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have sum_ne_zero_of_abs_lem := CoreArithmeticNs1622.core_arithmetic_prop_of_prime_inj_lem F.E F.submoduleZmodDef_2 P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((abelian_heights_eq_lem_3072 P E' red).2 s off).trans (by
        rw [h_eq_hyp_1778]
        exact mul_le_mul_of_nonneg_left witt_subspace_eq_lem_336 (by positivity))) hinj hP2 hP1
    exact ⟨core_arithmetic_exists_lem_182, hinj, hP1, Real.le_sqrt_of_sq_le sum_ne_zero_of_abs_lem⟩

end Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CombinatoricsGraphNs486
