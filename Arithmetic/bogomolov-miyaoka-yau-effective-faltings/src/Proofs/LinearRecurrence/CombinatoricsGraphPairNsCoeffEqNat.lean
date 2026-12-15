import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

noncomputable section

open Set Polynomial

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs

variable {k d n : ℕ}

private lemma coeff_eq_of_nat_deg_lem_8 {D : ℕ} {P : ℂ[X]} (hP : P.Monic) (hD : P.natDegree = D) :
    coeff_le_lem_2 (fun i : Fin D => P.coeff i) = P := by
  conv_rhs => rw [hP.as_sum, hD]
  rw [coeff_le_lem_2, ← Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) D]

private lemma nat_deg_eq_lem_94 (b : Fin d → ℂ) : (coeff_le_lem_2 b).Monic ∧ (coeff_le_lem_2 b).natDegree = d := by
  have h := degree_sum_fin_lt b
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [coeff_le_lem_2, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa using h

private lemma prod_eq_lem_316 (u : LinearRecurrenceNs90 k d n) :
    coeff_le_lem_2 (coreArithmeticDef_2378 (d + n) u) = coeff_le_lem_2 u.1.2 * ∏ i, (X - C (u.2 i).1) := by
  obtain ⟨hm, hd⟩ := nat_deg_eq_lem_94 u.1.2
  have hp : (∏ i, (X - C (u.2 i).1)).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  refine coeff_eq_of_nat_deg_lem_8 (hm.mul hp) ?_
  rw [hm.natDegree_mul hp, hd, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp

private def LinearRecurrenceNs30 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ[X]) : Prop :=
  ∀ j, AnalyticOnNhd ℂ (fun u => (f u).coeff j) univ

private lemma LinearRecurrenceNs30.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℂ[X]) :
    LinearRecurrenceNs30 (fun _ : E => p) := fun _ => analyticOnNhd_const

private lemma LinearRecurrenceNs30.C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g univ) : LinearRecurrenceNs30 (fun u => C (g u)) := by
  intro j
  simp only [coeff_C]
  split_ifs
  · exact hg
  · exact analyticOnNhd_const

private lemma LinearRecurrenceNs30.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : LinearRecurrenceNs30 f) (hg : LinearRecurrenceNs30 g) : LinearRecurrenceNs30 (fun u => f u + g u) := by
  intro j
  simp only [coeff_add]
  exact (hf j).add (hg j)

private lemma LinearRecurrenceNs30.core_arithmetic_prop_lem_12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : LinearRecurrenceNs30 f) (hg : LinearRecurrenceNs30 g) : LinearRecurrenceNs30 (fun u => f u - g u) := by
  intro j
  simp only [coeff_sub]
  exact (hf j).sub (hg j)

private lemma LinearRecurrenceNs30.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : LinearRecurrenceNs30 f) (hg : LinearRecurrenceNs30 g) : LinearRecurrenceNs30 (fun u => f u * g u) := by
  intro j
  simp only [coeff_mul]
  exact Finset.analyticOnNhd_fun_sum _ fun x _ => (hf x.1).mul (hg x.2)

private lemma LinearRecurrenceNs30.core_arithmetic_prop_lem_8 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, LinearRecurrenceNs30 (f i)) : LinearRecurrenceNs30 (fun u => ∑ i ∈ s, f i u) := by
  intro j
  simp only [finsetSum_coeff]
  exact Finset.analyticOnNhd_fun_sum s fun i hi => hf i hi j

private lemma LinearRecurrenceNs30.sum_prod_mem_of_mvpoly_poly_lem {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, LinearRecurrenceNs30 (f i)) : LinearRecurrenceNs30 (fun u => ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LinearRecurrenceNs30.const (E := E) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma analytic_eq_lem_6 (D : ℕ) : AnalyticOnNhd ℂ (coreArithmeticDef_2378 D : LinearRecurrenceNs90 k d n → Fin D → ℂ) univ := by
  have hm : LinearRecurrenceNs30 (fun u : LinearRecurrenceNs90 k d n => coeff_le_lem_2 u.1.2) := by
    unfold coeff_le_lem_2
    refine (LinearRecurrenceNs30.const _).add (LinearRecurrenceNs30.core_arithmetic_prop_lem_8 _ fun i _ => ?_)
    refine (LinearRecurrenceNs30.C ?_).mul (LinearRecurrenceNs30.const _)
    intro u _
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hp : LinearRecurrenceNs30 (fun u : LinearRecurrenceNs90 k d n => ∏ i, (X - C (u.2 i).1)) := by
    refine LinearRecurrenceNs30.sum_prod_mem_of_mvpoly_poly_lem _ fun i _ => (LinearRecurrenceNs30.const _).core_arithmetic_prop_lem_12 (LinearRecurrenceNs30.C ?_)
    intro u _
    exact analyticAt_fst.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ × ℂ) i).analyticAt _ |>.comp analyticAt_snd)
  exact AnalyticOnNhd.pi fun i => (hm.mul hp) i

private lemma separable_prod_prop_lem (val_fld_6602 : LinearRecurrenceNs140.CoreArithmeticStruct388) (hk : 0 < k) (u : LinearRecurrenceNs90 k d n)
    (hu : u.CoreArithmeticNs3170) : (coeff_le_lem_2 u.1.2 * ∏ i, (X - C (u.2 i).1)).Separable := by
  obtain ⟨⟨hnorm, hsep⟩, hon, hinj⟩ := hu
  refine hsep.mul ((separable_prod_X_sub_C_iff).2 hinj) (IsCoprime.prod_right fun i _ => ?_)
  have hF : (u.1.F (u.2 i).1).Separable := (hon i).2.1
  have h_step_hyp_47926 := (val_fld_6602 k d hk).2.2 u.1 |>.2.2.2.1 _ hF
  obtain ⟨m, hm, artin_galois_eq_lem_782⟩ := hnorm (u.2 i).1
  obtain ⟨r, h1, h2⟩ := (hm.and h_step_hyp_47926).exists
  have h_step_hyp_6248 : (coeff_le_lem_2 u.1.2).rootMultiplicity (u.2 i).1 = 0 := by omega
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ¬(coeff_le_lem_2 u.1.2).IsRoot (u.2 i).1 := fun h =>
    (nat_deg_eq_lem_94 u.1.2).1.ne_zero (rootMultiplicity_eq_zero_iff.1 h_step_hyp_6248 h)
  exact ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).symm

private lemma prod_eq_lem_88 {D : ℕ} (hD : D = d + n) (l : ℂ) (b : Fin d → ℂ) (a : Fin n → ℂ)
    (y : Fin D → ℂ) (h : coeff_le_lem_2 b * ∏ i, (X - C (a i)) = ∏ i, (X - C (y i))) :
    coeff_le_lem_2 (fun i : Fin d => l ^ (d - i : ℕ) * b i) * ∏ i, (X - C (l * a i)) = ∏ i, (X - C (l * y i)) := by
  subst hD
  rcases eq_or_ne l 0 with rfl | hl
  · have hb : (fun i : Fin d => (0 : ℂ) ^ (d - i : ℕ) * b i) = 0 := by
      ext i
      simp [Nat.sub_ne_zero_of_lt i.2]
    rw [hb]
    simp [coeff_le_lem_2, pow_add]
  · set q : ℂ[X] := C l⁻¹ * X
    have matrixLinearDef_1242 : ∀ c : ℂ, X - C (l * c) = C l * (X - C c).comp q := fun c => by
      simp only [q, sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1,
        one_mul]
    have h_step_hyp_18768 : coeff_le_lem_2 (fun i : Fin d => l ^ (d - i : ℕ) * b i) = C l ^ d * (coeff_le_lem_2 b).comp q := by
      rw [coeff_le_lem_2, coeff_le_lem_2, add_comp, X_pow_comp, sum_comp, mul_add, Finset.mul_sum]
      congr 1
      · simp only [q, ← mul_assoc, ← mul_pow, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comp, C_comp, X_pow_comp, pow_sub₀ l hl i.2.le]
        have e : C l ^ d * (C (b i) * q ^ (i : ℕ)) = C (l ^ d * b i * l⁻¹ ^ (i : ℕ)) * X ^ (i : ℕ) := by
          simp only [q, map_mul, map_pow, mul_pow]
          ring
        rw [e, inv_pow]
        congr 2
        ring
    have hcomp : (coeff_le_lem_2 b).comp q * ∏ i, (X - C (a i)).comp q = ∏ i, (X - C (y i)).comp q := by
      rw [← prod_comp, ← prod_comp, ← mul_comp, h]
    simp_rw [h_step_hyp_18768, matrixLinearDef_1242, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hcomp]
    ring

theorem linear_recurrence_eq_lem_722 : IsCoreArithmeticEqPred2230 := by
  intro core_arithmetic_eq_lem_7248 k d n D hk hD
  subst hD
  refine ⟨analytic_eq_lem_6 _, fun u => ⟨prod_eq_lem_316 u, fun hu => ?_, fun κ y hy => ?_⟩⟩
  · rw [prod_eq_lem_316]
    exact separable_prod_prop_lem core_arithmetic_eq_lem_7248.val_fld_6602 hk u hu
  · rw [prod_eq_lem_316] at hy ⊢
    have := prod_eq_lem_88 rfl (κ ^ k) u.1.2 (fun i => (u.2 i).1) y hy
    simpa [LinearRecurrenceNs90.tensorLiouvilleDef_6, Plane.tensorLiouvilleDef_6, pow_mul] using this

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
