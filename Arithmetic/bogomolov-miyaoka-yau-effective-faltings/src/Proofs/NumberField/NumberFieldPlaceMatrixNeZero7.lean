import Proofs.NumberField.NumberFieldPlaceMatrixEq6
import Proofs.NumberField.NumberFieldSubmoduleLinearMapMem

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
namespace AuxNs4876
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem aux_sym_6938 (k : ℕ) : ∀ {n : ℕ} (s : Fin n → K) (M0 M : Submodule (𝓞 E) K), M0 ≤ M →
    M0.toAddSubgroup.relIndex M.toAddSubgroup = k → k ≠ 0 →
    ∀ h_step_31829 : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, aux_sym_8606 v M0 s (h_step_31829 v)) →
    {v : FinitePlace E | v (h_step_31829 v).det ≠ 1}.Finite →
    ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, aux_sym_8606 v M s (β v)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) =
        ∑ᶠ v : FinitePlace E, Real.log (v (h_step_31829 v).det) + Real.log k := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n s M0 M hle hk aux_sym_6142 h_step_31829 h_step_45916 h_step_27840
  by_cases h_step_24407 : M ≤ M0
  · have h_step_12015 : M0 = M := le_antisymm hle h_step_24407
    subst h_step_12015
    refine ⟨h_step_31829, h_step_45916, h_step_27840, ?_⟩
    have h1 : k = 1 := by rw [← hk]; exact AddSubgroup.relIndex_self _
    rw [h1, Nat.cast_one, Real.log_one, add_zero]
  · obtain ⟨m, hmM, hm, P, hP⟩ := mem_of_submodule_lem_22 M0 M (by rw [hk]; exact aux_sym_6142) h_step_24407
    set aux_sym_1090 := M0 ⊔ Submodule.span (𝓞 E) {m} with hM1
    have h_step_22516 : M0 ≤ aux_sym_1090 := le_sup_left
    have h_step_22545 : aux_sym_1090 ≤ M := sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hmM)
    have hidx1 := submodule_ideal_lem_2 P M0 m hm hP
    have hmul := AddSubgroup.relIndex_mul_relIndex M0.toAddSubgroup aux_sym_1090.toAddSubgroup M.toAddSubgroup
      h_step_22516 h_step_22545
    set k' := aux_sym_1090.toAddSubgroup.relIndex M.toAddSubgroup with hk'
    rw [hidx1, hk] at hmul
    have hN1 : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
    have h_step_45077 : k' ≠ 0 := by
      intro h; rw [h, mul_zero] at hmul; exact aux_sym_6142 hmul.symm
    have h_step_15151 : k' < k := by
      rw [← hmul]; exact lt_mul_left (Nat.pos_of_ne_zero h_step_45077) hN1
    have loc : ∀ v : FinitePlace E, ∃ B, aux_sym_8606 v aux_sym_1090 s B ∧ v B.det = v (h_step_31829 v).det *
        (if v.maximalIdeal = P then (Ideal.absNorm P.asIdeal : ℝ) else 1) := by
      intro v
      by_cases aux_sym_6589 : v.maximalIdeal = P
      · have aux_sym_10432 : v = FinitePlace.mk P := by rw [← aux_sym_6589, FinitePlace.mk_maximalIdeal]
        subst aux_sym_10432
        obtain ⟨B, hB, h_step_28211⟩ := place_det_eq_of_matrix_lem_2 P s M0 m hm hP (h_step_31829 _) (h_step_45916 _)
        refine ⟨B, hB, ?_⟩
        rw [if_pos aux_sym_6589]; exact h_step_28211
      · refine ⟨h_step_31829 v, ⟨(h_step_45916 v).1, ?_⟩, by rw [if_neg aux_sym_6589, mul_one]⟩
        rw [(h_step_45916 v).2, submodule_of_place_lem v P aux_sym_6589 M0 m hP]
    choose h_step_39726 h_step_10953 h_step_36045 using loc
    have h_step_5008 : ∀ v : FinitePlace E, v (h_step_31829 v).det ≠ 0 := fun v =>
      (FinitePlace.pos_iff.mpr (h_step_45916 v).1).ne'
    have h_step_22719 : ∀ v : FinitePlace E, v.maximalIdeal = P → v = FinitePlace.mk P := fun v h => by
      rw [← h, FinitePlace.mk_maximalIdeal]
    have h_step_10082 : {v : FinitePlace E | v (h_step_39726 v).det ≠ 1}.Finite := by
      apply (h_step_27840.union (Set.finite_singleton (FinitePlace.mk P))).subset
      intro v aux_sym_6589
      by_contra hno
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, not_or, not_not] at hno
      apply aux_sym_6589
      rw [h_step_36045, hno.1, one_mul, if_neg]
      intro h; exact hno.2 (h_step_22719 v h)
    obtain ⟨β, hβ, hfin, hsum⟩ := ih k' h_step_15151 s aux_sym_1090 M h_step_22545 rfl h_step_45077 h_step_39726 h_step_10953 h_step_10082
    refine ⟨β, hβ, hfin, ?_⟩
    rw [hsum]
    have h_step_7190 : (0 : ℝ) < Ideal.absNorm P.asIdeal := by exact_mod_cast (zero_lt_one.trans hN1)
    have hsplit : ∀ v : FinitePlace E, Real.log (v (h_step_39726 v).det) = Real.log (v (h_step_31829 v).det) +
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0) := by
      intro v
      rw [h_step_36045]
      split_ifs
      · rw [Real.log_mul (h_step_5008 v) h_step_7190.ne']
      · rw [mul_one, add_zero]
    have h_step_21705 : (Function.support fun v : FinitePlace E => Real.log (v (h_step_31829 v).det)).Finite := by
      apply h_step_27840.subset
      intro v aux_sym_6589
      simp only [Function.mem_support] at aux_sym_6589
      show v (h_step_31829 v).det ≠ 1
      intro h1
      exact aux_sym_6589 (by rw [h1, Real.log_one])
    have h_step_25377 : (Function.support fun v : FinitePlace E =>
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0)).Finite := by
      apply (Set.finite_singleton (FinitePlace.mk P)).subset
      intro v aux_sym_6589
      simp only [Function.mem_support] at aux_sym_6589
      rw [Set.mem_singleton_iff]
      by_contra hno
      exact aux_sym_6589 (if_neg (fun h => hno (h_step_22719 v h)))
    rw [finsum_congr hsplit, finsum_add_distrib h_step_21705 h_step_25377,
      finsum_eq_single _ (FinitePlace.mk P) (fun v aux_sym_6589 => if_neg (fun h => aux_sym_6589 (h_step_22719 v h))),
      if_pos (FinitePlace.maximalIdeal_mk P), ← hmul, Nat.cast_mul,
      Real.log_mul h_step_7190.ne' (by exact_mod_cast h_step_45077), add_assoc]

end AuxNs4876

open NumberField in
theorem AuxNs4876 : AuxNs1440 := by
  intro _ E K _ _ _ _ M n s hfg hli h_step_35520 hMs
  set N := Submodule.span (𝓞 E) (Set.range s) with hN
  have hle : N ≤ M := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h_step_35520 j)
  have hfin := AuxNs4876.aux_ne_zero_lem_27 s M hfg hMs
  have h_step_52168 : ∀ v : FinitePlace E, AuxNs4876.aux_sym_8606 v N s 1 := by
    intro v
    refine ⟨by simp, ?_⟩
    have hrows : AuxNs4876.aux_sym_6674 (1 : Matrix (Fin n) (Fin n) E) s = s := by
      funext i; simp [AuxNs4876.aux_sym_6674, Matrix.one_apply]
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
        rw [AuxNs4876.alg_hom_eq_lem_126]; exact AuxNs4876.aux_lem_24988 (AuxNs4876.alg_hom_mem_of_place_lem v r) hx
  have h_step_27840 : {v : FinitePlace E | v (1 : Matrix (Fin n) (Fin n) E).det ≠ 1}.Finite := by
    simp
  obtain ⟨β, hβ, h_step_17388, hsum⟩ := AuxNs4876.aux_sym_6938 _ s N M hle rfl hfin (fun _ => 1) h_step_52168 h_step_27840
  refine ⟨hfin, β, fun v => hβ v, h_step_17388, ?_⟩
  rw [hsum]
  simp only [Matrix.det_one, map_one, Real.log_one, finsum_zero, zero_add]
  rfl

end aux_sym_5167.AuxNs6225.aux_sym_956
