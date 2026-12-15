module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

open Classical in
theorem card_le_lem_786 {α β L : Type} [Fintype α] [Fintype β] (hc : Fintype.card α = Fintype.card β)
    (a : α → L) (b : β → L) : ∃ g : α ≃ β, ∀ l : L,
      min (Finset.univ.filter fun x => a x = l).card (Finset.univ.filter fun y => b y = l).card ≤
        (Finset.univ.filter fun x => a x = l ∧ b (g x) = l).card := by
  obtain ⟨g, -, hg⟩ := (Finset.univ : Finset (α ≃ β)).exists_max_image
    (fun g => (Finset.univ.filter fun x => b (g x) = a x).card) ⟨Fintype.equivOfCardEq hc, Finset.mem_univ _⟩
  refine ⟨g, fun l => ?_⟩
  by_contra hlt
  push_neg at hlt
  have h1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 := lt_of_lt_of_le hlt (min_le_right _ _)
  obtain ⟨x, hxl, hxb⟩ : ∃ x, a x = l ∧ b (g x) ≠ l := by
    by_contra h
    push_neg at h
    refine absurd (Finset.card_le_card fun z hz => ?_) (not_le.mpr h1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hz, h z hz⟩
  obtain ⟨y, artin_galois_eq_lem_3756, hya⟩ : ∃ y, b y = l ∧ a (g.symm y) ≠ l := by
    by_contra h
    push_neg at h
    refine absurd (Finset.card_le_card_of_injOn g.symm (fun z hz => ?_) (fun z _ z' _ h_eq_hyp_7932 => g.symm.injective h_eq_hyp_7932))
      (not_le.mpr h2)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    exact ⟨h z hz, by simpa using hz⟩
  have hxx : x ≠ g.symm y := fun h => hya (h ▸ hxl)
  have key : (Finset.univ.filter fun z => b (g z) = a z) ⊂
      (Finset.univ.filter fun z => b (((Equiv.swap x (g.symm y)).trans g) z) = a z) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply, artin_galois_eq_lem_3756, hxl]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxl]
        exact hxb
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hzx : z ≠ x := by
        rintro rfl
        exact hxb (hz.trans hxl)
      have hzy : z ≠ g.symm y := by
        rintro rfl
        rw [Equiv.apply_symm_apply, artin_galois_eq_lem_3756] at hz
        exact hya hz.symm
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy]
      exact hz
  exact absurd (Finset.card_lt_card key) (not_lt.mpr (hg _ (Finset.mem_univ _)))

open Classical in
theorem card_sum_le_lem_178 {α β L : Type} [Fintype α] [Fintype β] [Fintype L] (a : α → L) (b : β → L)
    (g : α ≃ β) (hg : ∀ l : L, min (Finset.univ.filter fun x => a x = l).card
      (Finset.univ.filter fun y => b y = l).card ≤ (Finset.univ.filter fun x => a x = l ∧ b (g x) = l).card) :
    ∑ l, min (Finset.univ.filter fun x => a x = l).card (Finset.univ.filter fun y => b y = l).card ≤
      (Finset.univ.filter fun x => b (g x) = a x).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := a) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun l _ => (hg l).trans (le_of_eq ?_)
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2.trans h1.symm, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1.trans h2⟩

private theorem prime_zmod_le_lem_10 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  MeasureTheory.measureReal_mono fun ω hω => h ω hω

theorem measurable_abs_eq_lem_4 {A : towerBound → Prop} (hA : Loc A) : card_abs_prod_le_lem (fun ω => ¬ A ω) = 1 - card_abs_prod_le_lem A := by
  unfold card_abs_prod_le_lem
  have hs : MeasurableSet {ω | A ω} := CombinatoricsGraphNs104.measurable_abs_eq_lem_6 hA
  rw [show {ω | ¬ A ω} = {ω | A ω}ᶜ from rfl, MeasureTheory.measureReal_compl hs, MeasureTheory.probReal_univ]

theorem convex_measure_exists_lem_302 {Γ₁ Γ : Type} [Fintype Γ₁] [Fintype Γ] [AddCommGroup Γ] {T : towerBound → Γ₁} {R : towerBound → Γ}
    (hT : MatrixLinearNs1134 T) (hR : MatrixLinearNs1134 R) (hi : Indep T R) (κ : Γ₁ → Γ) {E' : towerBound → Γ} (hE : MatrixLinearNs1134 E') {τ : ℝ}
    (hτ : card_abs_prod_le_lem (fun ω => E' ω ≠ κ (T ω)) ≤ τ) :
    ∃ (E'' : towerBound → Γ) (Z : towerBound → Γ₁), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E'' Z) ∧ IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E'' Z) (mvpoly_poly_eq_lem_28 T R) ∧
      IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 T R) (mvpoly_poly_eq_lem_28 E'' Z) ∧ card_abs_prod_le_lem (fun ω => E'' ω ≠ κ (T ω)) ≤ τ := by
  classical
  haveI : Nonempty towerBound := MeasureTheory.nonempty_of_isProbabilityMeasure CoreArithmeticInjNs2
  obtain ⟨h_step_hyp_41136⟩ := (inferInstance : Nonempty towerBound)
  haveI : Nonempty Γ₁ := ⟨T h_step_hyp_41136⟩
  haveI : Nonempty Γ := ⟨R h_step_hyp_41136⟩
  have hc : Fintype.card (Γ₁ × Γ) = Fintype.card (Γ × Γ₁) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  obtain ⟨g, hg⟩ := card_le_lem_786 hc (fun p : Γ₁ × Γ => κ p.1) (fun q : Γ × Γ₁ => q.1)
  have hsum := card_sum_le_lem_178 _ _ g hg
  have hTR : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T R) := convex_measure_iff_lem_102.mpr ⟨hT, hR, hi⟩
  refine ⟨fun ω => (g (T ω, R ω)).1, fun ω => (g (T ω, R ω)).2, CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hTR g, ?_, ?_, ?_⟩
  · intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
    exact ⟨rfl, rfl⟩
  · intro ω ω' h
    exact g.injective (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hA : Loc (fun ω => E' ω = κ (T ω)) := (hE.1.mvpoly_poly_eq_lem_28 hT.1).comp (fun p : Γ × Γ₁ => p.1 = κ p.2)
  have hle : card_abs_prod_le_lem (fun ω => E' ω = κ (T ω)) ≤ ∑ e : Γ, min (1 / (Fintype.card Γ : ℝ))
      ((Finset.univ.filter fun t => κ t = e).card / (Fintype.card Γ₁ : ℝ)) := by
    rw [← CombinatoricsGraphNs104.sum_mem_lem_576 hE.1 hA (s := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun e _ => le_min ?_ ?_
    · rw [← hE.2 e]
      exact prime_zmod_le_lem_10 fun ω h => h.1
    · calc card_abs_prod_le_lem (fun ω => E' ω = e ∧ E' ω = κ (T ω)) ≤ card_abs_prod_le_lem (fun ω => κ (T ω) = e) :=
            prime_zmod_le_lem_10 fun ω h => h.2.symm.trans h.1
        _ = _ := by rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hT (fun t => κ t = e)]; simp only [ComplexAnalyticNs196.card_abs_prod_le_lem]
  have h_step_hyp_49852 : ∀ e, (Finset.univ.filter fun p : Γ₁ × Γ => κ p.1 = e).card =
      (Finset.univ.filter fun t => κ t = e).card * Fintype.card Γ := by
    intro e
    rw [show (Finset.univ.filter fun p : Γ₁ × Γ => κ p.1 = e) =
        (Finset.univ.filter fun t => κ t = e) ×ˢ (Finset.univ : Finset Γ) by ext p; simp,
      Finset.card_product, Finset.card_univ]
  have h_step_hyp_31344 : ∀ e, (Finset.univ.filter fun q : Γ × Γ₁ => q.1 = e).card = Fintype.card Γ₁ := by
    intro e
    rw [← Finset.card_univ (α := Γ₁)]
    refine Finset.card_bij (fun q _ => q.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro q hq q' hq' h
      rw [Finset.mem_filter] at hq hq'
      exact Prod.ext (hq.2.trans hq'.2.symm) h
    · intro z _
      exact ⟨(e, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  simp_rw [h_step_hyp_49852, h_step_hyp_31344] at hsum
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun x : Γ₁ × Γ => (g x).1 = κ x.1)
  rw [Finset.card_univ, Fintype.card_prod] at hsplit
  have hN₁ : (0 : ℝ) < Fintype.card Γ₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hN₂ : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  have h_sum_mem_hyp_98 : (∑ e : Γ, min ((Finset.univ.filter fun t => κ t = e).card * (Fintype.card Γ : ℝ))
      (Fintype.card Γ₁ : ℝ)) ≤ (Finset.univ.filter fun x : Γ₁ × Γ => (g x).1 = κ x.1).card := by
    exact_mod_cast hsum
  have artin_galois_exists_of_submodule_matrix_lem : ∀ e : Γ, min (1 / (Fintype.card Γ : ℝ)) ((Finset.univ.filter fun t => κ t = e).card /
      (Fintype.card Γ₁ : ℝ)) = min ((Finset.univ.filter fun t => κ t = e).card * (Fintype.card Γ : ℝ))
      (Fintype.card Γ₁ : ℝ) / ((Fintype.card Γ₁ : ℝ) * Fintype.card Γ) := by
    intro e
    rw [min_comm _ (Fintype.card Γ₁ : ℝ), ← min_div_div_right (by positivity)]
    congr 1 <;> field_simp
  simp_rw [artin_galois_exists_of_submodule_matrix_lem, ← Finset.sum_div] at hle
  have hP := CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hTR (fun p : Γ₁ × Γ => (g p).1 ≠ κ p.1)
  refine (le_of_eq hP).trans ?_
  simp only [ComplexAnalyticNs196.card_abs_prod_le_lem, Fintype.card_prod, Nat.cast_mul]
  have hcard : ((Finset.univ.filter fun p : Γ₁ × Γ => (g p).1 ≠ κ p.1).card : ℝ) =
      (Fintype.card Γ₁ : ℝ) * Fintype.card Γ - (Finset.univ.filter fun x : Γ₁ × Γ => (g x).1 = κ x.1).card := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hsplit
    push_cast at this
    simp only [ne_eq]
    linarith
  have hfin : ((Finset.univ.filter fun p : Γ₁ × Γ => (g p).1 ≠ κ p.1).card : ℝ) /
      ((Fintype.card Γ₁ : ℝ) * Fintype.card Γ) ≤ τ := by
    rw [hcard, sub_div, div_self (by positivity)]
    have hnot := measurable_abs_eq_lem_4 hA
    have h3 : card_abs_prod_le_lem (fun ω => E' ω = κ (T ω)) ≤
        ((Finset.univ.filter fun x : Γ₁ × Γ => (g x).1 = κ x.1).card : ℝ) /
          ((Fintype.card Γ₁ : ℝ) * Fintype.card Γ) :=
      hle.trans (div_le_div_of_nonneg_right h_sum_mem_hyp_98 (by positivity))
    have h4 : card_abs_prod_le_lem (fun ω => E' ω ≠ κ (T ω)) = 1 - card_abs_prod_le_lem (fun ω => E' ω = κ (T ω)) := hnot
    linarith
  convert hfin

end AnalyticZeroFree
