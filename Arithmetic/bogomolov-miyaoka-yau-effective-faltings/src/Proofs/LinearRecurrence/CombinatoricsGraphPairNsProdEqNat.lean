import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

noncomputable section

open Set Polynomial Complex

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
open LinearRecurrenceNs140

private lemma prod_eq_of_nat_deg_lem_8 {d : ℕ} (b : Fin d → ℂ) (hm : (coeff_le_lem_2 b).Monic)
    (hd : (coeff_le_lem_2 b).natDegree = d) : ∃ y : Fin d → ℂ, coeff_le_lem_2 b = ∏ i, (X - C (y i)) := by
  have mvpoly_poly_tot_deg_le_lem_206 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    (IsAlgClosed.card_roots_eq_natDegree (p := coeff_le_lem_2 b))
  rw [← Multiset.coe_toList (coeff_le_lem_2 b).roots, Multiset.map_coe, Multiset.prod_coe] at mvpoly_poly_tot_deg_le_lem_206
  have hlen : (coeff_le_lem_2 b).roots.toList.length = d := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hd]
  have key : ∀ l : List ℂ, (h : l.length = d) →
      ∏ i : Fin d, (X - C (l.get (i.cast h.symm))) = (l.map fun a => X - C a).prod := by
    rintro l rfl
    rw [← List.prod_ofFn]
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  exact ⟨fun i => (coeff_le_lem_2 b).roots.toList.get (i.cast hlen.symm), by rw [key _ hlen, mvpoly_poly_tot_deg_le_lem_206]⟩

private lemma linear_recurrence_eq_lem_828 {k : ℕ} (hk : 0 < k) {F : Set ℂ} (hF : F.Finite) :
    ∃ η : ℝ, InjOn (fun z => (exp (η * I) ^ k * z).re) F := by
  have hc : ∀ c : ℂ, c ≠ 0 → {η : ℝ | (exp (η * I) ^ k * c).re = 0}.Countable := by
    intro c hc
    refine (Set.countable_range fun n : ℤ => ((2 * n + 1) * Real.pi / 2 - arg c) / k).mono ?_
    intro η hη
    simp only [Set.mem_ofPred_eq] at hη
    have e : exp (η * I) ^ k * c = ((‖c‖ : ℝ) : ℂ) * exp (((k * η + arg c : ℝ)) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I c]
      rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e, Complex.re_ofReal_mul, exp_ofReal_mul_I_re] at hη
    have hcos : Real.cos (k * η + arg c) = 0 :=
      (mul_eq_zero.mp hη).resolve_left (norm_ne_zero_iff.mpr hc)
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hcos
    refine ⟨n, ?_⟩
    have hk' : (k : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  have h_step_hyp_23802 : (⋃ z ∈ F, ⋃ w ∈ F,
      {η : ℝ | z ≠ w ∧ (exp (η * I) ^ k * (z - w)).re = 0}).Countable := by
    refine hF.countable.biUnion fun z _ => hF.countable.biUnion fun w _ => ?_
    by_cases hzw : z = w
    · simp [hzw]
    · exact (hc (z - w) (sub_ne_zero.mpr hzw)).mono fun η hη => hη.2
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η ∉ ⋃ z ∈ F, ⋃ w ∈ F,
      {η : ℝ | z ≠ w ∧ (exp (η * I) ^ k * (z - w)).re = 0} := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    exact Cardinal.not_countable_real (h_step_hyp_23802.mono fun η _ => core_arithmetic_eq_lem_7230 η)
  refine ⟨η, fun z hz w hw hzw => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  apply hη
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨z, hz, w, hw, coeff_ne_zero_of_val_lem, ?_⟩
  simp only at hzw
  rw [mul_sub, sub_re, hzw, sub_self]

private lemma linear_recurrence_exists_lem_48 {S : Set ℂ} (hS : S.Finite) (h : InjOn re S) :
    ∃ (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ), StrictMono a ∧
      (∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) ∧ ∀ z ∈ S, ∃ t < L, z = β t := by
  classical
  set R : Finset ℝ := hS.toFinset.image re with hR
  set L := R.card
  set f := R.orderEmbOfFin rfl
  set M : ℝ := ∑ x ∈ R, |x|
  let g : ℕ → ℝ := fun t => if h : t < L then f ⟨t, h⟩ else M + t
  have hfM : ∀ i, f i ≤ M := fun i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun x => |x|) (fun x _ => abs_nonneg x) (R.orderEmbOfFin_mem rfl i))
  have hg : ∀ t, g t < g (t + 1) := by
    intro t
    by_cases h1 : t + 1 < L
    · have h0 : t < L := by omega
      simp only [g, dite_eq_left h0, dite_eq_left h1]
      exact f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t))
    · have e1 : g (t + 1) = M + ((t + 1 : ℕ) : ℝ) := dite_eq_right h1
      rw [e1]
      by_cases h0 : t < L
      · have e0 : g t = f ⟨t, h0⟩ := dite_eq_left h0
        rw [e0]
        have := hfM ⟨t, h0⟩
        push_cast
        have : (0 : ℝ) ≤ t := t.cast_nonneg
        linarith
      · have e0 : g t = M + t := dite_eq_right h0
        rw [e0]
        push_cast
        linarith
  let p : ℕ → ℝ := fun t => if t = 0 then g 0 - 1 else g (t - 1)
  have hp : ∀ t, p t < g t := by
    intro t
    rcases t with _ | t
    · simp [p]
    · simpa [p] using hg t
  have hp' : ∀ t, p (t + 1) = g t := fun t => by simp [p]
  let a : ℕ → ℝ := fun t => (p t + g t) / 2
  have polynomial_rings_lt_lem_106 : ∀ t, a t < g t := fun t => by
    simp only [a]
    linarith [hp t]
  have matrix_linear_eq_lem_2406 : ∀ t, g t < a (t + 1) := fun t => by
    simp only [a, hp']
    linarith [hg t]
  have hfR : ∀ i, ∃ z ∈ S, z.re = f i := fun i => by
    have hi : f i ∈ hS.toFinset.image re := R.orderEmbOfFin_mem rfl i
    rw [Finset.mem_image] at hi
    obtain ⟨z, hz, e⟩ := hi
    exact ⟨z, hS.mem_toFinset.mp hz, e⟩
  choose β₀ h_step_hyp_50620 h_step_hyp_10176 using hfR
  let β : ℕ → ℂ := fun t => if h : t < L then β₀ ⟨t, h⟩ else 0
  refine ⟨L, a, β, strictMono_nat_of_lt_succ fun t => (polynomial_rings_lt_lem_106 t).trans (matrix_linear_eq_lem_2406 t), fun t ht => ?_,
    fun z hz => ?_⟩
  · have e : (β t).re = g t := by simp only [β, g, dite_eq_left ht, h_step_hyp_10176]
    rw [e]
    exact ⟨polynomial_rings_lt_lem_106 t, matrix_linear_eq_lem_2406 t⟩
  · have hz' : z.re ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin, hR, Finset.coe_image]
      exact mem_image_of_mem _ (hS.mem_toFinset.mpr hz)
    obtain ⟨i, hi⟩ := hz'
    refine ⟨i, i.2, ?_⟩
    have e : β i = β₀ i := dite_eq_left i.2
    rw [e]
    exact h hz (h_step_hyp_50620 i) (by rw [h_step_hyp_10176 i, hi])

theorem linear_recurrence_eq_lem_938 : IsCoreArithmeticEqPred2070 := by
  intro hc k d n u hk
  obtain ⟨hm, hd, -⟩ := hc.val_fld_896 d u.1.2
  obtain ⟨y, hy⟩ := prod_eq_of_nat_deg_lem_8 u.1.2 hm hd
  have hF : ({T | ¬(u.1.F T).Separable} ∪ range y ∪ range fun i => (u.2 i).1).Finite :=
    (((hc.val_fld_6602 k d hk).2.2 u.1).2.1.union (finite_range y)).union (finite_range _)
  obtain ⟨η, hη⟩ := linear_recurrence_eq_lem_828 hk hF
  set κ : ℂ := exp (η * I)
  have h_le_hyp_5262 : κ ^ k ≠ 0 := pow_ne_zero k (Complex.exp_ne_zero _)
  have hinj : InjOn re ((κ ^ k * ·) '' ({T | ¬(u.1.F T).Separable} ∪ range y ∪
      range fun i => (u.2 i).1)) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [hη hz hw e]
  obtain ⟨L, a, β, ha, hβ, hcov⟩ := linear_recurrence_exists_lem_48 (hF.image _) hinj
  refine ⟨η, L, a, β, ⟨ha, hβ, fun T hT => hcov T ?_⟩, fun i => ?_⟩
  · obtain ⟨-, -, hroots, hsep, -⟩ := (hc.val_fld_3660 k d).2 u.1 κ
    rcases hT with hT | hT
    · have h_step_hyp_26376 : κ ^ k * (T / κ ^ k) = T := by field_simp
      refine ⟨T / κ ^ k, Or.inl (Or.inl fun h_le_hyp_9210 => hT ?_), h_step_hyp_26376⟩
      have := ((hsep (Complex.exp_ne_zero _)).1     (T / κ ^ k)).2 h_le_hyp_9210
      rwa [h_step_hyp_26376] at this
    · change (coeff_le_lem_2 (Plane.tensorLiouvilleDef_6 κ u.1).2).IsRoot T at hT
      rw [hroots y hy, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hT
      obtain ⟨i, -, hi⟩ := hT
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      exact ⟨y i, Or.inl (Or.inr (mem_range_self i)), hi.symm⟩
  · obtain ⟨t, ht, e⟩ := hcov (κ ^ k * (u.2 i).1) ⟨(u.2 i).1, Or.inr (mem_range_self i), rfl⟩
    exact ⟨t, ht, e⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
