import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

noncomputable section

open Set Polynomial

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
open LinearRecurrenceNs140

private lemma inj_prod_iff_lem {D : ℕ} (R : ArtinGaloisNs14 D) (b : ConvexMeasureNs18 D) : Function.Injective (R.y b) := by
  intro p q h
  apply (R.sorted b).injective
  simp [h]

private lemma prod_iff_lem_6 {D : ℕ} (y : Fin D → ℂ) (z : ℂ) :
    (∏ p, (X - C (y p))).eval z = 0 ↔ ∃ p, y p = z := by
  rw [eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

private lemma linear_recurrence_iff_of_prod_lem {D e n : ℕ} {y : Fin D → ℂ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ∏ p, (X - C (y p)) = (∏ i, (X - C (a i))) * ∏ l, (X - C (x l))) (z : ℂ) :
    (∃ p, y p = z) ↔ (∃ i, a i = z) ∨ ∃ l, x l = z := by
  rw [← prod_iff_lem_6, h, eval_mul, mul_eq_zero, prod_iff_lem_6, prod_iff_lem_6]

private lemma linear_recurrence_ne_of_separable_prod_lem {e n : ℕ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ((∏ i, (X - C (a i))) * ∏ l, (X - C (x l))).Separable) (i : Fin e) (l : Fin n) :
    a i ≠ x l := by
  intro artin_galois_eq_lem_4524
  obtain ⟨f, g, hfg⟩ := h.isCoprime
  have h1 := congrArg (eval (a i)) hfg
  have ha : (∏ i, (X - C (a i))).eval (a i) = 0 := (prod_iff_lem_6 a _).2 ⟨i, rfl⟩
  have hx : (∏ l, (X - C (x l))).eval (a i) = 0 := (prod_iff_lem_6 x _).2 ⟨l, artin_galois_eq_lem_4524.symm⟩
  simp [eval_add, eval_mul, ha, hx] at h1

theorem linear_recurrence_eq_lem_734 : IsCoreArithmeticEqPred2260 := by
  intro hc hj core_arithmetic_eq_lem_15176 k d n hk abs_exists_lem_270
  classical
  obtain ⟨R⟩ := hc.val_fld_3782 (d + 2)
  obtain ⟨R'⟩ := hc.val_fld_3782 (d + n + 2)
  obtain ⟨S⟩ := hc.val_fld_2444 k (d + 2) hk
  choose ε hε using fun u : LinearRecurrenceNs140.CoreArithmeticNs3170 k (d + 2) => hc.val_fld_3490 k d R S u hk
  have hjl := hj k (d + 2) n (d + n + 2) hk (by omega)
  let joined : ConvexMeasureNs1206 k (d + 2) n → ConvexMeasureNs18 (d + n + 2) := fun u => ⟨coreArithmeticDef_2378 _ u.1, (hjl.2 u.1).2.1 u.2⟩
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ u : ConvexMeasureNs1206 k (d + 2) n, ∏ p, (X - C (R'.y (joined u) p)) =
      (∏ i, (X - C (R.y u.polynomial_rings_mem_of_has_deriv_deriv_lem.poly_deriv_ne_zero_lem i))) * ∏ l, (X - C ((u.1.2 l).1)) := by
    intro u
    have h1 : coeff_le_lem_2 (joined u).1 = _ := R'.prod (joined u)
    have h2 : coeff_le_lem_2 u.1.1.2 = _ := R.prod u.polynomial_rings_mem_of_has_deriv_deriv_lem.poly_deriv_ne_zero_lem
    rw [← h1, ← h2]
    exact (hjl.2 u.1).1
  have hsep : ∀ u : ConvexMeasureNs1206 k (d + 2) n,
      ((∏ i, (X - C (R.y u.polynomial_rings_mem_of_has_deriv_deriv_lem.poly_deriv_ne_zero_lem i))) * ∏ l, (X - C ((u.1.2 l).1))).Separable := by
    intro u
    rw [← mvpoly_poly_tot_deg_le_lem_206 u, ← R'.prod (joined u)]
    exact (joined u).2
  have h_step_hyp_1706 : ∀ (u : ConvexMeasureNs1206 k (d + 2) n) i, ∃ p, R'.y (joined u) p = R.y u.polynomial_rings_mem_of_has_deriv_deriv_lem.poly_deriv_ne_zero_lem i :=
    fun u i => (linear_recurrence_iff_of_prod_lem (mvpoly_poly_tot_deg_le_lem_206 u) _).2 (Or.inl ⟨i, rfl⟩)
  have h_step_hyp_25716 : ∀ (u : ConvexMeasureNs1206 k (d + 2) n) l, ∃ p, R'.y (joined u) p = (u.1.2 l).1 :=
    fun u l => (linear_recurrence_iff_of_prod_lem (mvpoly_poly_tot_deg_le_lem_206 u) _).2 (Or.inr ⟨l, rfl⟩)
  choose j₀ prop_fld_236 using h_step_hyp_1706
  choose m hm using h_step_hyp_25716
  have hmono : ∀ u, StrictMono (j₀ u) := by
    intro u i i' hii'
    have := R.sorted u.polynomial_rings_mem_of_has_deriv_deriv_lem.poly_deriv_ne_zero_lem hii'
    simp only at this
    rw [← prop_fld_236 u i, ← prop_fld_236 u i'] at this
    exact (R'.sorted (joined u)).lt_iff_lt.1 this
  choose valDef_38 hvx using fun (u : ConvexMeasureNs1206 k (d + 2) n) l =>
    (core_arithmetic_eq_lem_15176 k (d + 2) S u.1.1 hk (u.1.2 l) (u.2.2.1 l)).1.exists
  let ε' : ConvexMeasureNs1206 k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k) := fun u p =>
    if h : ∃ i, j₀ u i = p then ε u.polynomial_rings_mem_of_has_deriv_deriv_lem h.choose
    else if h' : ∃ l, m u l = p then s(valDef_38 u h'.choose, valDef_38 u h'.choose) else s(⟨0, hk⟩, ⟨0, hk⟩)
  have hjm : ∀ u i l, j₀ u i ≠ m u l := by
    intro u i l h
    apply linear_recurrence_ne_of_separable_prod_lem (hsep u) i l
    rw [← prop_fld_236, ← hm, h]
  have h_inj_hyp_328 : ∀ u, Function.Injective (m u) := by
    intro u l l' h
    apply u.2.2.2
    simp only [← hm, h]
  have h_step_hyp_33950 : ∀ u i, ε' u (j₀ u i) = ε u.polynomial_rings_mem_of_has_deriv_deriv_lem i := by
    intro u i
    have h : ∃ i', j₀ u i' = j₀ u i := ⟨i, rfl⟩
    simp only [ε', h, ↓reduceDIte]
    rw [(hmono u).injective h.choose_spec]
  have h_step_hyp_26366 : ∀ u l, ε' u (m u l) = s(valDef_38 u l, valDef_38 u l) := by
    intro u l
    have h : ¬∃ i, j₀ u i = m u l := fun ⟨i, hi⟩ => hjm u i l hi
    have h' : ∃ l', m u l' = m u l := ⟨l, rfl⟩
    simp only [ε', h, h', ↓reduceDIte]
    rw [h_inj_hyp_328 u h'.choose_spec]
  refine ⟨{
    R := R, S := S, ε := ε, edges := hε, pos := hk, genus := abs_exists_lem_270, R' := R', «all» := joined,
    all_eq := fun u => rfl, j := fun u => OrderEmbedding.ofStrictMono (j₀ u) (hmono u), m := m,
    ε' := ε', branch := fun u i => prop_fld_236 u i, point := ?_, cover := ?_, extend := ?_ }⟩
  · intro u l
    exact ⟨hm u l, valDef_38 u l, hvx u l, h_step_hyp_26366 u l⟩
  · intro u p
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range]
    constructor
    · intro hp
      rcases (linear_recurrence_iff_of_prod_lem (mvpoly_poly_tot_deg_le_lem_206 u) (R'.y (joined u) p)).1 ⟨p, rfl⟩ with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact absurd ⟨i, inj_prod_iff_lem R' _ ((prop_fld_236 u i).trans hi)⟩ hp
      · exact ⟨l, inj_prod_iff_lem R' _ ((hm u l).trans hl)⟩
    · rintro ⟨l, rfl⟩ ⟨i, hi⟩
      exact hjm u i l hi
  · intro u
    refine ⟨fun i => ⟨h_step_hyp_33950 u i, (hε u.polynomial_rings_mem_of_has_deriv_deriv_lem).1.1 i⟩, ?_⟩
    intro p hp
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range] at hp
    by_cases h' : ∃ l, m u l = p
    · obtain ⟨l, rfl⟩ := h'
      rw [h_step_hyp_26366]
      exact Sym2.mk_isDiag_iff.2 rfl
    · simp only [ε', hp, h', ↓reduceDIte]
      exact Sym2.mk_isDiag_iff.2 rfl

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
