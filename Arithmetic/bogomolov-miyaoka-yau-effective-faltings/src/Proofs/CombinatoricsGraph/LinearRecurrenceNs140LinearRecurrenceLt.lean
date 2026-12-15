import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140

private lemma linear_recurrence_lt_of_coeff_lem_2 {d : ℕ} (b : Fin d → ℂ) (j : Fin d) : (coeff_le_lem_2 b).coeff j = b j := by
  simp [coeff_le_lem_2, coeff_X_pow, Fin.val_inj, j.isLt.ne]

private lemma nat_deg_eq_lem_174 {d : ℕ} (b : Fin d → ℂ) : (coeff_le_lem_2 b).Monic ∧ (coeff_le_lem_2 b).natDegree = d := by
  have h := degree_sum_fin_lt b
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [coeff_le_lem_2, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow])]
  simp

private lemma inj_eq_lem_164 {d : ℕ} : Function.Injective (coeff_le_lem_2 (d := d)) := by
  intro b b' h
  funext j
  have := congrArg (fun p : ℂ[X] => p.coeff j) h
  simpa [linear_recurrence_lt_of_coeff_lem_2] using this

private def artin_galois_eq_lem_3038 {d : ℕ} (y : Fin d → ℂ) : Fin d → ℂ := fun i => (∏ j, (X - C (y j))).coeff i

private lemma prod_eq_lem_526 {d : ℕ} (y : Fin d → ℂ) : coeff_le_lem_2 (artin_galois_eq_lem_3038 y) = ∏ i, (X - C (y i)) := by
  have hm : (∏ i, (X - C (y i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hd : (∏ i, (X - C (y i))).natDegree = d := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]
    simp
  have hs := hm.as_sum
  rw [hd] at hs
  rw [hs, coeff_le_lem_2]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => C ((∏ i, (X - C (y i))).coeff i) * X ^ i) d

private lemma analytic_coeff_prod_eq_lem {d : ℕ} (n : ℕ) :
    AnalyticOnNhd ℂ (fun y : Fin d → ℂ => (∏ i, (X - C (y i))).coeff n) univ := by
  have key := Finset.prod_induction (s := Finset.univ) (fun i : Fin d => fun y : Fin d → ℂ => X - C (y i))
    (fun P : (Fin d → ℂ) → ℂ[X] => ∀ n, AnalyticOnNhd ℂ (fun y => (P y).coeff n) univ) ?_ ?_ ?_
  · simpa only [Finset.prod_apply] using key n
  · intro P Q hP hQ m
    simp only [Pi.mul_apply, coeff_mul]
    exact Finset.analyticOnNhd_fun_sum _ fun (k : ℕ × ℕ) _ => (hP k.1).mul (hQ k.2)
  · intro m
    simp only [Pi.one_apply]
    exact analyticOnNhd_const
  · intro i _ m
    by_cases hm : m = 0
    · subst hm
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero]
      exact analyticOnNhd_const.sub ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticOnNhd _)
    · simp only [coeff_sub, coeff_C, hm, ite_false, sub_zero]
      exact analyticOnNhd_const

private lemma analytic_eq_lem_2 {d : ℕ} : AnalyticOnNhd ℂ (artin_galois_eq_lem_3038 (d := d)) univ :=
  AnalyticOnNhd.pi (f := fun (i : Fin d) (y : Fin d → ℂ) => (∏ j, (X - C (y j))).coeff i)
    fun i => analytic_coeff_prod_eq_lem (i : ℕ)

private lemma prod_eq_of_nat_deg_lem_8 {d : ℕ} (b : Fin d → ℂ) : ∃ y : Fin d → ℂ, coeff_le_lem_2 b = ∏ i, (X - C (y i)) := by
  obtain ⟨hm, hd⟩ := nat_deg_eq_lem_174 b
  have hc : (coeff_le_lem_2 b).roots.card = d := IsAlgClosed.card_roots_eq_natDegree.trans hd
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (hc.trans hd.symm)
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = (coeff_le_lem_2 b).roots := ⟨_, Multiset.coe_toList _⟩
  rw [← hl] at hc hp
  rw [Multiset.coe_card] at hc
  refine ⟨fun i => l.get (Fin.cast hc.symm i), ?_⟩
  rw [← hp, Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l (fun a => X - C a)).symm.trans
    (Equiv.prod_comp (finCongr hc.symm) (fun j => X - C (l.get j))).symm

private lemma coeff_nat_deg_le_of_poly_lem_20 {d : ℕ} (b : Fin d → ℂ) {z : ℂ} (hz : (coeff_le_lem_2 b).IsRoot z) :
    ‖z‖ ≤ 1 + ∑ i, ‖b i‖ := by
  cases d with
  | zero => simp [coeff_le_lem_2, IsRoot] at hz
  | succ n =>
    rcases le_or_gt ‖z‖ 1 with h | h
    · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (b i)]
    · have hz' : z ^ (n + 1) = -∑ i, b i * z ^ (i : ℕ) := by
        simp [IsRoot, coeff_le_lem_2, eval_finsetSum] at hz
        linear_combination hz
      have h1 : ‖z‖ ^ n * ‖z‖ ≤ ‖z‖ ^ n * ∑ i, ‖b i‖ := by
        rw [← pow_succ, ← norm_pow, hz', norm_neg, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.le (by omega)) (norm_nonneg _)
      have := le_of_mul_le_mul_left h1 (by positivity)
      linarith

private lemma combinatorics_graph_eq_of_prod_lem_10 {d : ℕ} (a c : Fin d → ℂ)
    (h : ∏ i, (X - C (a i)) = ∏ i, (X - C (c i))) : ∃ σ : Equiv.Perm (Fin d), a ∘ σ = c := by
  classical
  have hroots : ∀ e : Fin d → ℂ, (∏ i, (X - C (e i))).roots = Multiset.map e Finset.univ.val := by
    intro e
    have hf : (fun i => X - C (e i)) = (fun z => X - C z) ∘ e := rfl
    rw [Finset.prod_eq_multiset_prod, hf, ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hm := congrArg Polynomial.roots h
  rw [hroots, hroots] at hm
  have hcard : ∀ z, Fintype.card {i // c i = z} = Fintype.card {i // a i = z} := by
    intro z
    have := congrArg (Multiset.count z) hm
    simp only [Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [eq_comm, Finset.card, Finset.filter_val] using this.symm
  let e : ∀ z, {i // c i = z} ≃ {i // a i = z} := fun z => Fintype.equivOfCardEq (hcard z)
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a)), ?_⟩
  funext i
  simp [Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
  exact (e (c i) ⟨i, rfl⟩).2

private lemma norm_prod_lt_lem_4 {d : ℕ} (b y : Fin d → ℂ) (hy : coeff_le_lem_2 b = ∏ i, (X - C (y i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b' in 𝓝 b, ∃ y' : Fin d → ℂ, coeff_le_lem_2 b' = ∏ i, (X - C (y' i)) ∧ ‖y' - y‖ < δ := by
  by_contra coeff_ne_zero_of_val_lem
  rw [Filter.not_eventually] at coeff_ne_zero_of_val_lem
  obtain ⟨bs, hbs, h_step_hyp_23802⟩ := exists_seq_forall_of_frequently coeff_ne_zero_of_val_lem
  choose artinGaloisDef_1116 core_arithmetic_eq_lem_9086 using fun n => prod_eq_of_nat_deg_lem_8 (bs n)
  obtain ⟨C0, val_fld_5594⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto bs hbs)
  have h_step_hyp_40238 : 0 ≤ C0 := (norm_nonneg _).trans (val_fld_5594 _ (mem_range_self 0))
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ n i, (coeff_le_lem_2 (bs n)).IsRoot (artinGaloisDef_1116 n i) := by
    intro n i
    rw [core_arithmetic_eq_lem_9086 n, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hbound : ∀ n, artinGaloisDef_1116 n ∈ closedBall (0 : Fin d → ℂ) (1 + d * C0) := by
    intro n
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (coeff_nat_deg_le_of_poly_lem_20 _ (witt_subspace_prop_of_mvpoly_poly_lem_138 n i)).trans ?_
    gcongr
    calc ∑ j, ‖bs n j‖ ≤ ∑ _j : Fin d, C0 :=
          Finset.sum_le_sum fun j _ => (norm_le_pi_norm (bs n) j).trans (val_fld_5594 _ (mem_range_self n))
      _ = d * C0 := by simp
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hbound
  have core_arithmetic_eq_lem_15176 : ∀ n, artin_galois_eq_lem_3038 (artinGaloisDef_1116 n) = bs n := fun n => inj_eq_lem_164 ((prod_eq_lem_526 _).trans (core_arithmetic_eq_lem_9086 n).symm)
  have hva : artin_galois_eq_lem_3038 a = b := by
    have h1 : Tendsto (fun n => artin_galois_eq_lem_3038 (artinGaloisDef_1116 (φ n))) atTop (𝓝 (artin_galois_eq_lem_3038 a)) :=
      (analytic_eq_lem_2.continuous.tendsto a).comp hlim
    have h2 : Tendsto (fun n => artin_galois_eq_lem_3038 (artinGaloisDef_1116 (φ n))) atTop (𝓝 b) :=
      (hbs.comp hφ.tendsto_atTop).congr fun n => (core_arithmetic_eq_lem_15176 (φ n)).symm
    exact tendsto_nhds_unique h1 h2
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, (X - C (a i)) = ∏ i, (X - C (y i)) := by rw [← prod_eq_lem_526, hva, hy]
  obtain ⟨σ, hσ⟩ := combinatorics_graph_eq_of_prod_lem_10 a y mvpoly_poly_tot_deg_le_lem_206
  have h_tendsto_hyp_76 : Tendsto (fun n => artinGaloisDef_1116 (φ n) ∘ σ) atTop (𝓝 y) := by
    rw [← hσ]
    exact ((continuous_pi fun i => continuous_apply (σ i)).tendsto a).comp hlim
  obtain ⟨n, hn⟩ := (h_tendsto_hyp_76.eventually (ball_mem_nhds y hδ)).exists
  refine h_step_hyp_23802 (φ n) ⟨artinGaloisDef_1116 (φ n) ∘ σ, ?_, by simpa [dist_eq_norm] using hn⟩
  rw [core_arithmetic_eq_lem_9086 (φ n)]
  exact (Equiv.prod_comp σ (fun i => X - C (artinGaloisDef_1116 (φ n) i))).symm

theorem combinatorics_graph_eq_lem_706 : IsAnalyticNatDegNormEventuallyPred := by
  intro d b
  exact ⟨(nat_deg_eq_lem_174 b).1, (nat_deg_eq_lem_174 b).2, ⟨artin_galois_eq_lem_3038, analytic_eq_lem_2, prod_eq_lem_526⟩,
    fun b' h => inj_eq_lem_164 h, fun y hy δ hδ => norm_prod_lt_lem_4 b y hy hδ⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
