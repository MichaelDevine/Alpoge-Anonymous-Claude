module
public import Proofs.PolynomialRings.AbelianHeightsNs378CoreArithmeticExists

@[expose] public section

namespace Corollaries.AbelianHeightsNs378

open Polynomial

private theorem linear_recurrence_eq_lem_278 {S : Set ℂ} (hS : Corollaries.IsNormExistsPred32 S)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) {z : ℂ} (hz : z ∈ S) :
    ∃ p : ℚ × ℚ, (p.1 : ℝ) = z.re ∧ (p.2 : ℝ) = z.im ^ 2 := by
  obtain ⟨q₀, hq₀⟩ := hS z hz 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z hz 1 h1
  have e₀ := Complex.sq_norm (z - 0)
  have e₁ := Complex.sq_norm (z - 1)
  rw [hq₀, Complex.normSq_apply] at e₀
  rw [hq₁, Complex.normSq_apply] at e₁
  simp only [sub_zero, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at e₀ e₁
  have core_arithmetic_eq_of_has_deriv_lem_2 : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = z.re := by linear_combination (e₀ - e₁) / 2
  refine ⟨((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2), ?_, ?_⟩
  · push_cast
    exact core_arithmetic_eq_of_has_deriv_lem_2
  · push_cast
    linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + z.re) * core_arithmetic_eq_of_has_deriv_lem_2

private noncomputable def linearRecurrenceDef_174 (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem nat_deg_eq_lem_120 (p : ℚ × ℚ) : (linearRecurrenceDef_174 p).Monic := by
  unfold linearRecurrenceDef_174
  monicity!

private theorem irred_deg_nat_deg_lt_lem (p : ℚ × ℚ) : (linearRecurrenceDef_174 p).natDegree = 2 := by
  unfold linearRecurrenceDef_174
  compute_degree!

private theorem irred_prop_lem_20 {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (linearRecurrenceDef_174 p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [irred_deg_nat_deg_lt_lem]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [linearRecurrenceDef_174] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem inj_eq_lem_334 : Function.Injective linearRecurrenceDef_174 := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [linearRecurrenceDef_174, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem linear_recurrence_mem_lem_86 {z z₀ : ℂ} (core_arithmetic_eq_of_has_deriv_lem_2 : z.re = z₀.re)
    (core_arithmetic_eq_of_has_deriv_lem : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 core_arithmetic_eq_of_has_deriv_lem with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext core_arithmetic_eq_of_has_deriv_lem_2 h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using core_arithmetic_eq_of_has_deriv_lem_2)
      (by simpa using h)))

theorem linear_recurrence_eq_lem_482 : IsPolynomialRingsEqPred1310 := by
  intro B hH S hS h0 h1 hB
  by_contra hlt
  obtain ⟨T', h_step_hyp_51074, h_card_hyp_156⟩ :=
    Set.exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hlt))
  obtain ⟨T, rfl⟩ := (Set.finite_of_encard_eq_coe h_card_hyp_156).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at h_card_hyp_156
  have hTcard : T.card = 5 := by exact_mod_cast h_card_hyp_156
  have hTS : ∀ z ∈ T, z ∈ S ∧ z.im ≠ 0 := fun z hz ↦ h_step_hyp_51074 hz
  have key : ∀ z, ∃ p : ℚ × ℚ, z ∈ S → (p.1 : ℝ) = z.re ∧ (p.2 : ℝ) = z.im ^ 2 := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨p, hp⟩ := linear_recurrence_eq_lem_278 hS h0 h1 hz
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose g hg using key
  have h_step_hyp_26934 : ∀ p ∈ T.image g, (T.filter (g · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card (t := {z₀, (starRingEnd ℂ) z₀}) fun z hz ↦ ?_).trans
      Finset.card_le_two
    obtain ⟨h_eq_hyp_6356, h_ne_zero_hyp_186⟩ := Finset.mem_filter.1 hz
    obtain ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩ := hg z (hTS z h_eq_hyp_6356).1
    obtain ⟨h_le_hyp_948, h_step_hyp_45460⟩ := hg z₀ (hTS z₀ hz₀).1
    exact linear_recurrence_mem_lem_86 (by rw [← core_arithmetic_eq_of_has_deriv_lem_2, ← h_le_hyp_948, h_ne_zero_hyp_186]) (by rw [← core_arithmetic_eq_of_has_deriv_lem, ← h_step_hyp_45460, h_ne_zero_hyp_186])
  have h3 : 3 ≤ (T.image g).card := by
    have := Finset.card_le_mul_card_image T 2 h_step_hyp_26934
    omega
  obtain ⟨V, h_scheme_hyp_2, h_eq_hyp_5874⟩ := Finset.exists_subset_card_eq h3
  have hpos : ∀ p ∈ V, 0 < p.2 := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (h_scheme_hyp_2 hp)
    have h := (hg w (hTS w hw).1).2
    have : (0 : ℝ) < ((g w).2 : ℝ) := by
      rw [h]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hTS w hw).2).symm
    exact_mod_cast this
  set f := ∏ p ∈ V, linearRecurrenceDef_174 p with hf
  have hirr : ∀ p ∈ V, Irreducible (linearRecurrenceDef_174 p) :=
    fun p hp ↦ irred_prop_lem_20 (hpos p hp)
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ coeff_ne_zero_of_val_lem ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ coeff_ne_zero_of_val_lem (inj_eq_lem_334 ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (nat_deg_eq_lem_120 p)
      (nat_deg_eq_lem_120 q) hd ?_).symm
    rw [irred_deg_nat_deg_lt_lem, irred_deg_nat_deg_lt_lem]
  have IsPolyCoeffNatDegLePred6 : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ nat_deg_eq_lem_120 p]
    simp [irred_deg_nat_deg_lt_lem, h_eq_hyp_5874]
  have hinj : Set.InjOn (fun z ↦ (g z).1) {z ∈ S | z.im = 0} := by
    intro z hz w hw h
    apply Complex.ext
    · rw [← (hg z hz.1).1, ← (hg w hw.1).1]
      exact_mod_cast h
    · rw [hz.2, hw.2]
  have hsub : (fun z ↦ (g z).1) '' {z ∈ S | z.im = 0} ⊆ Prod.fst '' absPolyDef 2 f := by
    rintro _ ⟨z, ⟨h_step_hyp_3496, h_step_hyp_61528⟩, rfl⟩
    have hsq : IsSquare (f.eval (g z).1) := by
      rw [hf, eval_prod]
      refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (h_scheme_hyp_2 hp)
      obtain ⟨t, ht⟩ := hS z h_step_hyp_3496 w (hTS w hw).1
      refine ⟨t, ?_⟩
      have e := Complex.sq_norm (z - w)
      rw [ht, Complex.normSq_apply] at e
      simp only [Complex.sub_re, Complex.sub_im, h_step_hyp_61528] at e
      apply Rat.cast_injective (α := ℝ)
      simp only [linearRecurrenceDef_174, eval_add, eval_pow, eval_sub, eval_X, eval_C]
      push_cast
      rw [(hg z h_step_hyp_3496).1, (hg w (hTS w hw).1).1, (hg w (hTS w hw).1).2]
      linear_combination -e
    obtain ⟨y, hy⟩ := hsq
    exact ⟨((g z).1, y), show y ^ 2 = _ by rw [hy, sq], rfl⟩
  have hle := hinj.encard_image.symm.le.trans
    ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _))
  exact (hB.trans_le (hle.trans (hH f IsPolyCoeffNatDegLePred6 hsep.squarefree))).false

end Corollaries.AbelianHeightsNs378
