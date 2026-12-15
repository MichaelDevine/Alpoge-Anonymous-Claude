import Proofs.MatrixLinear.SchemeSettingSumEqMatrix
import Proofs.AbelianHeights.SchemeSettingPrimeSpectrumIdeal

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
namespace MatrixLinearNs1972
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem submodule_mem_lem_284 (k : ℕ) : ∀ {n : ℕ} (s : Fin n → K) (M0 M : Submodule (𝓞 E) K), M0 ≤ M →
    M0.toAddSubgroup.relIndex M.toAddSubgroup = k → k ≠ 0 →
    ∀ h_ne_zero_hyp_1158 : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, CoreArithmeticNs3170 v M0 s (h_ne_zero_hyp_1158 v)) →
    {v : FinitePlace E | v (h_ne_zero_hyp_1158 v).det ≠ 1}.Finite →
    ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, CoreArithmeticNs3170 v M s (β v)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) =
        ∑ᶠ v : FinitePlace E, Real.log (v (h_ne_zero_hyp_1158 v).det) + Real.log k := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n s M0 M hle hk core_arithmetic_exists_lem_758 h_ne_zero_hyp_1158 h_ne_zero_hyp_1696 h_step_hyp_31564
  by_cases h_le_hyp_6800 : M ≤ M0
  · have h_zmod_eq_hyp_14 : M0 = M := le_antisymm hle h_le_hyp_6800
    subst h_zmod_eq_hyp_14
    refine ⟨h_ne_zero_hyp_1158, h_ne_zero_hyp_1696, h_step_hyp_31564, ?_⟩
    have h1 : k = 1 := by rw [← hk]; exact AddSubgroup.relIndex_self _
    rw [h1, Nat.cast_one, Real.log_one, add_zero]
  · obtain ⟨m, hmM, hm, P, hP⟩ := prime_spectrum_ideal_mem_of_submodule_lem M0 M (by rw [hk]; exact core_arithmetic_exists_lem_758) h_le_hyp_6800
    set MatrixLinearNs328 := M0 ⊔ Submodule.span (𝓞 E) {m} with hM1
    have h_val_hyp_138 : M0 ≤ MatrixLinearNs328 := le_sup_left
    have h_sum_hyp_116 : MatrixLinearNs328 ≤ M := sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hmM)
    have hidx1 := ideal_norm_ideal_eq_of_prime_spectrum_lem_10 P M0 m hm hP
    have hmul := AddSubgroup.relIndex_mul_relIndex M0.toAddSubgroup MatrixLinearNs328.toAddSubgroup M.toAddSubgroup
      h_val_hyp_138 h_sum_hyp_116
    set k' := MatrixLinearNs328.toAddSubgroup.relIndex M.toAddSubgroup with hk'
    rw [hidx1, hk] at hmul
    have hN1 : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
    have h_lt_hyp_1866 : k' ≠ 0 := by
      intro h; rw [h, mul_zero] at hmul; exact core_arithmetic_exists_lem_758 hmul.symm
    have h_lt_hyp_578 : k' < k := by
      rw [← hmul]; exact lt_mul_left (Nat.pos_of_ne_zero h_lt_hyp_1866) hN1
    have loc : ∀ v : FinitePlace E, ∃ B, CoreArithmeticNs3170 v MatrixLinearNs328 s B ∧ v B.det = v (h_ne_zero_hyp_1158 v).det *
        (if v.maximalIdeal = P then (Ideal.absNorm P.asIdeal : ℝ) else 1) := by
      intro v
      by_cases core_arithmetic_eq_lem_15176 : v.maximalIdeal = P
      · have mvpolyPolyMatrixDef_154 : v = FinitePlace.mk P := by rw [← core_arithmetic_eq_lem_15176, FinitePlace.mk_maximalIdeal]
        subst mvpolyPolyMatrixDef_154
        obtain ⟨B, hB, h_step_hyp_31994⟩ := fin_place_ideal_norm_exists_of_prime_spectrum_lem P s M0 m hm hP (h_ne_zero_hyp_1158 _) (h_ne_zero_hyp_1696 _)
        refine ⟨B, hB, ?_⟩
        rw [if_pos core_arithmetic_eq_lem_15176]; exact h_step_hyp_31994
      · refine ⟨h_ne_zero_hyp_1158 v, ⟨(h_ne_zero_hyp_1696 v).1, ?_⟩, by rw [if_neg core_arithmetic_eq_lem_15176, mul_one]⟩
        rw [(h_ne_zero_hyp_1696 v).2, submodule_eq_of_prime_spectrum_fin_place_lem v P core_arithmetic_eq_lem_15176 M0 m hP]
    choose h_le_hyp_11092 h_le_hyp_2972 h_step_hyp_40800 using loc
    have h_matrix_det_eq_zero_hyp : ∀ v : FinitePlace E, v (h_ne_zero_hyp_1158 v).det ≠ 0 := fun v =>
      (FinitePlace.pos_iff.mpr (h_ne_zero_hyp_1696 v).1).ne'
    have h_step_hyp_25710 : ∀ v : FinitePlace E, v.maximalIdeal = P → v = FinitePlace.mk P := fun v h => by
      rw [← h, FinitePlace.mk_maximalIdeal]
    have h_step_hyp_11482 : {v : FinitePlace E | v (h_le_hyp_11092 v).det ≠ 1}.Finite := by
      apply (h_step_hyp_31564.union (Set.finite_singleton (FinitePlace.mk P))).subset
      intro v core_arithmetic_eq_lem_15176
      by_contra hno
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, not_or, not_not] at hno
      apply core_arithmetic_eq_lem_15176
      rw [h_step_hyp_40800, hno.1, one_mul, if_neg]
      intro h; exact hno.2 (h_step_hyp_25710 v h)
    obtain ⟨β, hβ, hfin, hsum⟩ := ih k' h_lt_hyp_578 s MatrixLinearNs328 M h_sum_hyp_116 rfl h_lt_hyp_1866 h_le_hyp_11092 h_le_hyp_2972 h_step_hyp_11482
    refine ⟨β, hβ, hfin, ?_⟩
    rw [hsum]
    have h_le_hyp_1950 : (0 : ℝ) < Ideal.absNorm P.asIdeal := by exact_mod_cast (zero_lt_one.trans hN1)
    have hsplit : ∀ v : FinitePlace E, Real.log (v (h_le_hyp_11092 v).det) = Real.log (v (h_ne_zero_hyp_1158 v).det) +
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0) := by
      intro v
      rw [h_step_hyp_40800]
      split_ifs
      · rw [Real.log_mul (h_matrix_det_eq_zero_hyp v) h_le_hyp_1950.ne']
      · rw [mul_one, add_zero]
    have h_fin_place_det_eq_hyp : (Function.support fun v : FinitePlace E => Real.log (v (h_ne_zero_hyp_1158 v).det)).Finite := by
      apply h_step_hyp_31564.subset
      intro v core_arithmetic_eq_lem_15176
      simp only [Function.mem_support] at core_arithmetic_eq_lem_15176
      show v (h_ne_zero_hyp_1158 v).det ≠ 1
      intro h1
      exact core_arithmetic_eq_lem_15176 (by rw [h1, Real.log_one])
    have h_fin_place_supp_eq_hyp_2 : (Function.support fun v : FinitePlace E =>
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0)).Finite := by
      apply (Set.finite_singleton (FinitePlace.mk P)).subset
      intro v core_arithmetic_eq_lem_15176
      simp only [Function.mem_support] at core_arithmetic_eq_lem_15176
      rw [Set.mem_singleton_iff]
      by_contra hno
      exact core_arithmetic_eq_lem_15176 (if_neg (fun h => hno (h_step_hyp_25710 v h)))
    rw [finsum_congr hsplit, finsum_add_distrib h_fin_place_det_eq_hyp h_fin_place_supp_eq_hyp_2,
      finsum_eq_single _ (FinitePlace.mk P) (fun v core_arithmetic_eq_lem_15176 => if_neg (fun h => core_arithmetic_eq_lem_15176 (h_step_hyp_25710 v h))),
      if_pos (FinitePlace.maximalIdeal_mk P), ← hmul, Nat.cast_mul,
      Real.log_mul h_le_hyp_1950.ne' (by exact_mod_cast h_lt_hyp_1866), add_assoc]

end MatrixLinearNs1972

open NumberField in
theorem MatrixLinearNs1972 : MatrixLinearNs550 := by
  intro _ E K _ _ _ _ M n s hfg hli h_step_hyp_40234 hMs
  set N := Submodule.span (𝓞 E) (Set.range s) with hN
  have hle : N ≤ M := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h_step_hyp_40234 j)
  have hfin := MatrixLinearNs1972.matrix_linear_ne_zero_lem_20 s M hfg hMs
  have h_step_hyp_58940 : ∀ v : FinitePlace E, MatrixLinearNs1972.CoreArithmeticNs3170 v N s 1 := by
    intro v
    refine ⟨by simp, ?_⟩
    have hrows : MatrixLinearNs1972.polynomial_rings_eq_lem_4394 (1 : Matrix (Fin n) (Fin n) E) s = s := by
      funext i; simp [MatrixLinearNs1972.polynomial_rings_eq_lem_4394, Matrix.one_apply]
    rw [hrows]
    apply le_antisymm
    · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
    · rw [Submodule.span_le]
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [MatrixLinearNs1972.fin_place_eq_lem_10]; exact MatrixLinearNs1972.matrix_linear_mem_lem_2108 (MatrixLinearNs1972.fin_place_ideal_mem_lem v r) hx
  have h_step_hyp_31564 : {v : FinitePlace E | v (1 : Matrix (Fin n) (Fin n) E).det ≠ 1}.Finite := by
    simp
  obtain ⟨β, hβ, h_mem_hyp_1424, hsum⟩ := MatrixLinearNs1972.submodule_mem_lem_284 _ s N M hle rfl hfin (fun _ => 1) h_step_hyp_58940 h_step_hyp_31564
  refine ⟨hfin, β, fun v => hβ v, h_mem_hyp_1424, ?_⟩
  rw [hsum]
  simp only [Matrix.det_one, map_one, Real.log_one, finsum_zero, zero_add]
  rfl

end Arithmetic2.Parshin.SchemeSetting
