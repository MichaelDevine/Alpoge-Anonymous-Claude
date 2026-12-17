module
public import Proofs.NumberField.NumberFieldMvpolyPoly69

@[expose] public section

namespace AuxNs3019.AuxNs4487

open Polynomial

private theorem eq_of_complex_lem_285 {S : Set ℂ} (hS : AuxNs3019.complexNormDef_10 S)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) {z : ℂ} (hz : z ∈ S) :
    ∃ p : ℚ × ℚ, (p.1 : ℝ) = z.re ∧ (p.2 : ℝ) = z.im ^ 2 := by
  obtain ⟨q₀, hq₀⟩ := hS z hz 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z hz 1 h1
  have e₀ := Complex.sq_norm (z - 0)
  have e₁ := Complex.sq_norm (z - 1)
  rw [hq₀, Complex.normSq_apply] at e₀
  rw [hq₁, Complex.normSq_apply] at e₁
  simp only [sub_zero, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at e₀ e₁
  have aux_sym_8919 : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = z.re := by linear_combination (e₀ - e₁) / 2
  refine ⟨((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2), ?_, ?_⟩
  · push_cast
    exact aux_sym_8919
  · push_cast
    linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + z.re) * aux_sym_8919

private noncomputable def polyDef_159 (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem aux_sym_6665 (p : ℚ × ℚ) : (polyDef_159 p).Monic := by
  unfold polyDef_159
  monicity!

private theorem poly_eq_lem_169 (p : ℚ × ℚ) : (polyDef_159 p).natDegree = 2 := by
  unfold polyDef_159
  compute_degree!

private theorem aux_sym_5916 {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (polyDef_159 p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [poly_eq_lem_169]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [polyDef_159] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem aux_sym_6962 : Function.Injective polyDef_159 := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [polyDef_159, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem complex_finset_mem_lem_4 {z z₀ : ℂ} (aux_sym_8919 : z.re = z₀.re)
    (aux_sym_6739 : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 aux_sym_6739 with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext aux_sym_8919 h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using aux_sym_8919)
      (by simpa using h)))

theorem aux_lem_15658 : auxDef_11144 := by
  intro B hH S hS h0 h1 hB
  by_contra hlt
  obtain ⟨T', h_step_45226, h_step_48151⟩ :=
    Set.exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hlt))
  obtain ⟨T, rfl⟩ := (Set.finite_of_encard_eq_coe h_step_48151).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at h_step_48151
  have hTcard : T.card = 5 := by exact_mod_cast h_step_48151
  have hTS : ∀ z ∈ T, z ∈ S ∧ z.im ≠ 0 := fun z hz ↦ h_step_45226 hz
  have key : ∀ z, ∃ p : ℚ × ℚ, z ∈ S → (p.1 : ℝ) = z.re ∧ (p.2 : ℝ) = z.im ^ 2 := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨p, hp⟩ := eq_of_complex_lem_285 hS h0 h1 hz
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose g hg using key
  have h_step_23817 : ∀ p ∈ T.image g, (T.filter (g · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card (t := {z₀, (starRingEnd ℂ) z₀}) fun z hz ↦ ?_).trans
      Finset.card_le_two
    obtain ⟨h_step_36618, h_step_5611⟩ := Finset.mem_filter.1 hz
    obtain ⟨aux_sym_8919, aux_sym_6739⟩ := hg z (hTS z h_step_36618).1
    obtain ⟨h_step_3382, h_step_40127⟩ := hg z₀ (hTS z₀ hz₀).1
    exact complex_finset_mem_lem_4 (by rw [← aux_sym_8919, ← h_step_3382, h_step_5611]) (by rw [← aux_sym_6739, ← h_step_40127, h_step_5611])
  have h3 : 3 ≤ (T.image g).card := by
    have := Finset.card_le_mul_card_image T 2 h_step_23817
    omega
  obtain ⟨V, h_step_3844, h_step_33802⟩ := Finset.exists_subset_card_eq h3
  have hpos : ∀ p ∈ V, 0 < p.2 := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (h_step_3844 hp)
    have h := (hg w (hTS w hw).1).2
    have : (0 : ℝ) < ((g w).2 : ℝ) := by
      rw [h]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hTS w hw).2).symm
    exact_mod_cast this
  set f := ∏ p ∈ V, polyDef_159 p with hf
  have hirr : ∀ p ∈ V, Irreducible (polyDef_159 p) :=
    fun p hp ↦ aux_sym_5916 (hpos p hp)
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ aux_sym_8036 ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ aux_sym_8036 (aux_sym_6962 ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (aux_sym_6665 p)
      (aux_sym_6665 q) hd ?_).symm
    rw [poly_eq_lem_169, poly_eq_lem_169]
  have aux_sym_8921 : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ aux_sym_6665 p]
    simp [poly_eq_lem_169, h_step_33802]
  have hinj : Set.InjOn (fun z ↦ (g z).1) {z ∈ S | z.im = 0} := by
    intro z hz w hw h
    apply Complex.ext
    · rw [← (hg z hz.1).1, ← (hg w hw.1).1]
      exact_mod_cast h
    · rw [hz.2, hw.2]
  have hsub : (fun z ↦ (g z).1) '' {z ∈ S | z.im = 0} ⊆ Prod.fst '' polyEvalDef_22 2 f := by
    rintro _ ⟨z, ⟨h_step_3067, h_step_54447⟩, rfl⟩
    have hsq : IsSquare (f.eval (g z).1) := by
      rw [hf, eval_prod]
      refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (h_step_3844 hp)
      obtain ⟨t, ht⟩ := hS z h_step_3067 w (hTS w hw).1
      refine ⟨t, ?_⟩
      have e := Complex.sq_norm (z - w)
      rw [ht, Complex.normSq_apply] at e
      simp only [Complex.sub_re, Complex.sub_im, h_step_54447] at e
      apply Rat.cast_injective (α := ℝ)
      simp only [polyDef_159, eval_add, eval_pow, eval_sub, eval_X, eval_C]
      push_cast
      rw [(hg z h_step_3067).1, (hg w (hTS w hw).1).1, (hg w (hTS w hw).1).2]
      linear_combination -e
    obtain ⟨y, hy⟩ := hsq
    exact ⟨((g z).1, y), show y ^ 2 = _ by rw [hy, sq], rfl⟩
  have hle := hinj.encard_image.symm.le.trans
    ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _))
  exact (hB.trans_le (hle.trans (hH f aux_sym_8921 hsep.squarefree))).false

end AuxNs3019.AuxNs4487
