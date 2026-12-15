module
public import Proofs.ArtinGalois.ExplicitConstantsFormArtinGaloisLe
public import Proofs.CoreArithmetic.SumProductSum614

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace CoreArithmeticNs1810
variable {Ω Ω' α β β' γ : Type}

private lemma log_sum_mem_lem_42 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) :
    μ.artinGaloisDef_934 X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.normDef_24 fun ω' => X ω' = X ω)) := by
  unfold artinGaloisDef_934
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  calc negMulLog (μ.normDef_24 fun ω => X ω = x)
      = ∑ ω ∈ μ.supp with X ω = x, -(μ.w ω * Real.log (μ.normDef_24 fun ω' => X ω' = x)) := by
        simp only [negMulLog, neg_mul, sum_neg_distrib, ← sum_mul]; rfl
    _ = _ := sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]

private lemma abelian_heights_eq_lem_2800 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) (Y : Ω → β) (h₁ : μ.IsPrimeSpectrumMemPred2 X Y)
    (h₂ : μ.IsPrimeSpectrumMemPred2 Y X) : μ.artinGaloisDef_934 X = μ.artinGaloisDef_934 Y := by
  rw [log_sum_mem_lem_42, log_sum_mem_lem_42]
  refine sum_congr rfl fun ω hω => ?_
  have : (μ.normDef_24 fun ω' => X ω' = X ω) = μ.normDef_24 fun ω' => Y ω' = Y ω := by
    unfold normDef_24
    rw [filter_congr fun ω' h_step_hyp_25444 => ⟨h₁ ω' h_step_hyp_25444 ω hω, h₂ ω' h_step_hyp_25444 ω hω⟩]
  rw [this]

private lemma abelian_heights_eq_lem_112 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) (W : Ω → β) (W' : Ω → β') (Z : Ω → γ)
    (h₁ : μ.IsPrimeSpectrumMemPred2 (fun ω => (X ω, W ω)) Z) (h₂ : μ.IsPrimeSpectrumMemPred2 W' fun ω => (W ω, Z ω))
    (h₃ : μ.IsPrimeSpectrumMemPred2 (fun ω => (W ω, Z ω)) W') : μ.abelianHeightsDef_846 X W - μ.abelianHeightsDef_846 X W' = μ.abelianHeightsDef_846 Z W := by
  unfold abelianHeightsDef_846
  have e₁ : μ.artinGaloisDef_934 (fun ω => (X ω, W ω)) = μ.artinGaloisDef_934 fun ω => (X ω, W ω, Z ω) :=
    abelian_heights_eq_lem_2800 _ _ _ (fun ω hω ω' h_step_hyp_25444 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2, h₁ ω hω ω' h_step_hyp_25444 (by simp only [Prod.mk.injEq]; exact ⟨h.1, h.2⟩)⟩)
      fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have e₂ : μ.artinGaloisDef_934 (fun ω => (X ω, W' ω)) = μ.artinGaloisDef_934 fun ω => (X ω, W ω, Z ω) :=
    abelian_heights_eq_lem_2800 _ _ _ (fun ω hω ω' h_step_hyp_25444 h => by
        simp only [Prod.mk.injEq] at h ⊢
        have h' := h₂ ω hω ω' h_step_hyp_25444 h.2
        simp only [Prod.mk.injEq] at h'
        exact ⟨h.1, h'⟩)
      fun ω hω ω' h_step_hyp_25444 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h₃ ω hω ω' h_step_hyp_25444 (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)⟩
  have e₃ : μ.artinGaloisDef_934 W' = μ.artinGaloisDef_934 fun ω => (Z ω, W ω) :=
    abelian_heights_eq_lem_2800 _ _ _ (fun ω hω ω' h_step_hyp_25444 h => by
        have h' := h₂ ω hω ω' h_step_hyp_25444 h
        simp only [Prod.mk.injEq] at h' ⊢
        exact ⟨h'.2, h'.1⟩)
      fun ω hω ω' h_step_hyp_25444 h => by
        simp only [Prod.mk.injEq] at h
        exact h₃ ω hω ω' h_step_hyp_25444 (by simp only [Prod.mk.injEq]; exact ⟨h.2, h.1⟩)
  rw [e₁, e₂, e₃]
  ring

private lemma abelian_heights_eq_lem_2412 (μ : CoreArithmeticNs1810 Ω) {E F : Ω → Prop} (h : ∀ ω ∈ μ.supp, E ω ↔ F ω) :
    μ.normDef_24 E = μ.normDef_24 F := by
  unfold normDef_24
  rw [filter_congr h]

private lemma sum_mem_lem_1002 {s : Finset Ω} {v : Ω → ℝ} (core_arithmetic_eq_lem_15176 : ∑ x ∈ s, v x = 1) (g : Ω → ℝ) (c : ℝ)
    (h : ∀ x, g x = v x * c) : ∑ x ∈ s, g x = c := by
  simp only [h, ← sum_mul, core_arithmetic_eq_lem_15176, one_mul]

private lemma abelian_heights_eq_of_sum_lem_14 (μ : CoreArithmeticNs1810 Ω) (ν : CoreArithmeticNs1810 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (E : Ω' → Prop) :
    (μ.sum_prod_mem_of_mvpoly_poly_lem ν).normDef_24 (fun ω => E ω.2) = ν.normDef_24 E := by
  simp only [normDef_24, CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem, sum_filter, sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : E y
  · simp only [hy, ite_true]
    exact sum_mem_lem_1002 hμ _ _ fun x => by ring
  · simp [hy]

private lemma abelian_heights_eq_of_sum_lem_10 (μ : CoreArithmeticNs1810 Ω) (ν : CoreArithmeticNs1810 Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) :
    (μ.sum_prod_mem_of_mvpoly_poly_lem ν).artinGaloisDef_934 (fun ω => X ω.1) = μ.artinGaloisDef_934 X := by
  rw [log_sum_mem_lem_42, log_sum_mem_lem_42]
  have hp : ∀ ω : Ω × Ω', ((μ.sum_prod_mem_of_mvpoly_poly_lem ν).normDef_24 fun ω' => X ω'.1 = X ω.1) = μ.normDef_24 fun ω' => X ω' = X ω.1 := by
    intro ω
    simp only [normDef_24, CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem, sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : X x = X ω.1
    · simp only [hx, ite_true]
      exact sum_mem_lem_1002 hν _ _ fun y => by ring
    · simp [hx]
  simp only [hp]
  simp only [CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem, sum_product]
  exact sum_congr rfl fun x _ => sum_mem_lem_1002 hν _ _ fun y => by ring

private lemma abelian_heights_eq_of_sum_lem_6 (μ : CoreArithmeticNs1810 Ω) (ν : CoreArithmeticNs1810 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (Y : Ω' → α) :
    (μ.sum_prod_mem_of_mvpoly_poly_lem ν).artinGaloisDef_934 (fun ω => Y ω.2) = ν.artinGaloisDef_934 Y := by
  rw [log_sum_mem_lem_42, log_sum_mem_lem_42]
  have hp : ∀ ω : Ω × Ω', ((μ.sum_prod_mem_of_mvpoly_poly_lem ν).normDef_24 fun ω' => Y ω'.2 = Y ω.2) = ν.normDef_24 fun ω' => Y ω' = Y ω.2 :=
    fun ω => abelian_heights_eq_of_sum_lem_14 μ ν hμ fun ω' => Y ω' = Y ω.2
  simp only [hp]
  simp only [CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem, sum_product_right]
  exact sum_congr rfl fun y _ => sum_mem_lem_1002 hμ _ _ fun x => by ring

private lemma abelian_heights_eq_of_sum_lem_8 (μ : CoreArithmeticNs1810 Ω) (ν : CoreArithmeticNs1810 Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) (Y : Ω → β) :
    (μ.sum_prod_mem_of_mvpoly_poly_lem ν).abelianHeightsDef_846 (fun ω => X ω.1) (fun ω => Y ω.1) = μ.abelianHeightsDef_846 X Y :=
  congrArg₂ (· - ·) (abelian_heights_eq_of_sum_lem_10 μ ν hν fun ω => (X ω, Y ω)) (abelian_heights_eq_of_sum_lem_10 μ ν hν Y)

private lemma abelian_heights_eq_of_sum_lem_16 (μ : CoreArithmeticNs1810 Ω) (ν : CoreArithmeticNs1810 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (X : Ω' → α) (Y : Ω' → β) :
    (μ.sum_prod_mem_of_mvpoly_poly_lem ν).abelianHeightsDef_846 (fun ω => X ω.2) (fun ω => Y ω.2) = ν.abelianHeightsDef_846 X Y :=
  congrArg₂ (· - ·) (abelian_heights_eq_of_sum_lem_6 μ ν hμ fun ω => (X ω, Y ω)) (abelian_heights_eq_of_sum_lem_6 μ ν hμ Y)

private lemma abelian_heights_eq_of_sum_lem (μ : CoreArithmeticNs1810 Ω) (ν : CoreArithmeticNs1810 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (g : Ω' → ℝ) :
    (μ.sum_prod_mem_of_mvpoly_poly_lem ν).sumDef_6 (fun ω => g ω.2) = ν.sumDef_6 g := by
  simp only [sumDef_6, CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem, sum_product_right]
  exact sum_congr rfl fun y _ => sum_mem_lem_1002 hμ _ _ fun x => by ring

private lemma abelian_heights_le_lem_10 {μ : CoreArithmeticNs1810 Ω} (hμ : μ.IsSumLePred20) {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ μ.sumDef_6 g :=
  sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hg ω)

private lemma abelian_heights_ne_zero_lem_274 {s : Finset Ω} (hs : s.Nonempty) : (ncard_eq_lem s).IsSumLePred20 := by
  refine ⟨fun _ => by simp only [ncard_eq_lem]; positivity, ?_⟩
  simp only [ncard_eq_lem, sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast hs.card_pos.ne')

private lemma core_arithmetic_eq_lem_16108 {μ : CoreArithmeticNs1810 Ω} {ν : CoreArithmeticNs1810 Ω'} (hμ : μ.IsSumLePred20) (hν : ν.IsSumLePred20) : (μ.sum_prod_mem_of_mvpoly_poly_lem ν).IsSumLePred20 := by
  refine ⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩
  simp only [CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem, sum_product, ← mul_sum, hν.2, mul_one, hμ.2]

private lemma combinatorics_graph_eq_lem_4428 (s : Finset Ω) (E : Ω → Prop) : (ncard_eq_lem s).normDef_24 E = #(s.filter E) / #s := by
  simp only [normDef_24, ncard_eq_lem, sum_const, nsmul_eq_mul, mul_one_div]

private lemma abelian_heights_mem_lem_20 {μ : CoreArithmeticNs1810 Ω} (hμ : μ.IsSumLePred20) (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω)
    {E : Ω → Prop} (h : μ.normDef_24 E = 1) : ∀ ω ∈ μ.supp, E ω := by
  intro ω hω
  by_contra hE
  have hsplit := sum_filter_add_sum_filter_not μ.supp E μ.w
  have hnot : 0 < ∑ x ∈ μ.supp with ¬ E x, μ.w x :=
    sum_pos' (fun x hx => (hpos x (mem_filter.1 hx).1).le) ⟨ω, mem_filter.2 ⟨hω, hE⟩, hpos ω hω⟩
  unfold normDef_24 at h
  linarith [hμ.2]

end CoreArithmeticNs1810

private lemma abelian_heights_le_lem_962 {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∃ m : ℤ, 2 * #(s.filter (m < f ·)) ≤ #s ∧ 2 * #(s.filter (f · < m)) ≤ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp, by simp⟩
  let T := (s.image f).filter fun t => #s ≤ 2 * #(s.filter (f · ≤ t))
  have hT : T.Nonempty := by
    refine ⟨(s.image f).max' (hs.image f), mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
    rw [filter_true_of_mem fun x hx => le_max' _ _ (mem_image_of_mem f hx)]
    omega
  have h_le_hyp_7224 := mem_filter.1 (T.min'_mem hT)
  refine ⟨T.min' hT, ?_, ?_⟩
  · have h := card_filter_add_card_filter_not (s := s) fun x => f x ≤ T.min' hT
    simp only [not_le] at h
    omega
  · by_cases hex : ∃ x ∈ s, f x < T.min' hT
    · let U := (s.filter (f · < T.min' hT)).image f
      have hU : U.Nonempty := by
        obtain ⟨x, hx, hlt⟩ := hex
        exact ⟨f x, mem_image_of_mem f (mem_filter.2 ⟨hx, hlt⟩)⟩
      obtain ⟨x, hx, hxt⟩ := mem_image.1 (U.max'_mem hU)
      have htm : U.max' hU < T.min' hT := hxt ▸ (mem_filter.1 hx).2
      have heq : s.filter (f · < T.min' hT) = s.filter (f · ≤ U.max' hU) :=
        filter_congr fun y hy => ⟨fun h => le_max' _ _ (mem_image_of_mem f (mem_filter.2 ⟨hy, h⟩)),
          fun h => lt_of_le_of_lt h htm⟩
      have hnot : ¬ #s ≤ 2 * #(s.filter (f · ≤ U.max' hU)) := fun h =>
        (not_le.2 htm) (T.min'_le _ (mem_filter.2 ⟨hxt ▸ mem_image_of_mem f (mem_filter.1 hx).1, h⟩))
      rw [heq]
      omega
    · push Not at hex
      rw [filter_false_of_mem fun x hx => not_lt.2 (hex x hx)]
      simp

private def abelianHeightsDef_776 {ι : Type} (s : Finset ι) (f : ι → ℤ) : ℤ := (abelian_heights_le_lem_962 s f).choose

private lemma abelian_heights_eq_lem_1674 {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) {x y : ι}
    (h : r.r x y) : abelianHeightsDef_776 (s.filter (r.r x ·)) f = abelianHeightsDef_776 (s.filter (r.r y ·)) f := by
  congr 1
  exact filter_congr fun z _ => ⟨fun hz => r.iseqv.trans (r.iseqv.symm h) hz, fun hz => r.iseqv.trans h hz⟩

private lemma abelian_heights_le_lem_994 {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) (l : Quotient r) (t : ℤ)
    (ht : t = 1 ∨ t = -1) :
    2 * (CoreArithmeticNs1810.ncard_eq_lem s).normDef_24 (fun x => Quotient.mk r x = l ∧ 0 < t * (f x - abelianHeightsDef_776 (s.filter (r.r x ·)) f)) ≤
      (CoreArithmeticNs1810.ncard_eq_lem s).normDef_24 fun x => Quotient.mk r x = l := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective l
  have h_mem_hyp_1784 : s.filter (fun x => Quotient.mk r x = Quotient.mk r a) = s.filter (r.r a ·) :=
    filter_congr fun x _ => Quotient.eq.trans ⟨r.iseqv.symm, r.iseqv.symm⟩
  have h_eq_hyp_1016 : s.filter (fun x => Quotient.mk r x = Quotient.mk r a ∧
      0 < t * (f x - abelianHeightsDef_776 (s.filter (r.r x ·)) f)) =
      (s.filter (r.r a ·)).filter fun x => 0 < t * (f x - abelianHeightsDef_776 (s.filter (r.r a ·)) f) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, he, hp⟩
      have hr : r.r x a := Quotient.eq.1 he
      exact ⟨⟨hx, r.iseqv.symm hr⟩, by rwa [abelian_heights_eq_lem_1674 s r f hr] at hp⟩
    · rintro ⟨⟨hx, hr⟩, hp⟩
      exact ⟨hx, Quotient.sound (r.iseqv.symm hr), by rwa [abelian_heights_eq_lem_1674 s r f (r.iseqv.symm hr)]⟩
  have hm : 2 * #((s.filter (r.r a ·)).filter (abelianHeightsDef_776 (s.filter (r.r a ·)) f < f ·)) ≤ #(s.filter (r.r a ·)) ∧
      2 * #((s.filter (r.r a ·)).filter (f · < abelianHeightsDef_776 (s.filter (r.r a ·)) f)) ≤ #(s.filter (r.r a ·)) :=
    (abelian_heights_le_lem_962 _ f).choose_spec
  have : 2 * #((s.filter (r.r a ·)).filter fun x => 0 < t * (f x - abelianHeightsDef_776 (s.filter (r.r a ·)) f)) ≤
      #(s.filter (r.r a ·)) := by
    rcases ht with rfl | rfl
    · simpa only [one_mul, sub_pos] using hm.1
    · simpa only [neg_one_mul, neg_pos, sub_neg] using hm.2
  rw [← h_eq_hyp_1016, ← h_mem_hyp_1784] at this
  have key := (Nat.cast_le (α := ℝ)).2 this
  push_cast at key
  rw [CoreArithmeticNs1810.combinatorics_graph_eq_lem_4428, CoreArithmeticNs1810.combinatorics_graph_eq_lem_4428, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  convert key

private lemma artin_galois_ne_zero_lem_4 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {a c : K} (ha : a ≠ 0)
    (hc : c ≠ 0) : nat_deg_exists_lem q (a * c) = nat_deg_exists_lem q a + nat_deg_exists_lem q c := by
  unfold nat_deg_exists_lem
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hc)]
  ring

private lemma abelian_heights_iff_lem_76 {ι δ : Type} (r : Setoid ι) (f : ι → δ) (x y : ι) :
    Quotient.mk (r ⊓ Setoid.ker f) x = Quotient.mk (r ⊓ Setoid.ker f) y ↔
      Quotient.mk r x = Quotient.mk r y ∧ f x = f y :=
  Quotient.eq.trans (Setoid.inf_iff_and.trans (and_congr Quotient.eq.symm Setoid.ker_def))

namespace MatrixLinearStateNs
variable {K : Type} [Field K] [NumberField K] {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K}
  {σ : MatrixLinearStateNs K}

private lemma abelian_heights_mem_lem_80 {ω : K × K × K} (h : ω ∈ (σ.schemes_curves_eq_lem_2 B C).supp) : ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
  simpa [MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, mem_product] using h

private lemma abelian_heights_eq_lem_2294 : σ.schemes_curves_eq_lem_2 B C = (CoreArithmeticNs1810.ncard_eq_lem σ.A').sum_prod_mem_of_mvpoly_poly_lem ((CoreArithmeticNs1810.ncard_eq_lem B).sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs1810.ncard_eq_lem C)) := by
  simp only [MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem, card_product, Nat.cast_mul, one_div, mul_inv]

private lemma abelian_heights_eq_lem_52 (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : (σ.schemes_curves_eq_lem_2 B C).IsSumLePred20 :=
  CoreArithmeticNs1810.abelian_heights_ne_zero_lem_274 (hA.product (hB.product hC))

private lemma integral_eq_lem_234 (τ : MatrixLinearStateNs K) (f : MatrixLinearStateNs K → ℝ) (h : τ.A' = σ.A') (coeff_ne_zero_of_val_lem : σ.A'.Nonempty) :
    MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ τ {σ with A' := ∅} f = f τ := by
  simp only [MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem, h, card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero]
  rw [div_self (by exact_mod_cast coeff_ne_zero_of_val_lem.card_pos.ne'), one_mul]

private lemma abelian_heights_eq_zero_lem_106 (hL : IsLogEqZeroPred) {ε κ : ℝ} {R₀ : ℕ} (hst : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀)
    (h_log_eq_hyp_24 : (0 : K) ∉ C) (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) = 0 ∨
      ε * (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) <
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => bit ω.1) σ.core_arithmetic_eq_lem_9530 := by
  obtain ⟨core_arithmetic_eq_lem_15176, -, -, hnc⟩ := hst
  have h_eq_hyp_2926 := abelian_heights_eq_lem_52 core_arithmetic_eq_lem_15176.2.1 hB hC
  have hG := (hL (σ.schemes_curves_eq_lem_2 B C) (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) (fun ω => bit ω.1) h_eq_hyp_2926).1
  by_contra hcon
  push Not at hcon
  obtain ⟨h_ne_zero_hyp_1506, hle⟩ := hcon
  have h_step_hyp_22378 : σ.IsLogPrimeEqPred P B C - MatrixLinearStateNs.IsLogPrimeEqPred P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => bit ω.1) σ.core_arithmetic_eq_lem_9530 := by
    have h := CoreArithmeticNs1810.abelian_heights_eq_lem_112 (σ.schemes_curves_eq_lem_2 B C) (fun ω => ω.2.2) σ.core_arithmetic_eq_lem_9530
      (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => bit ω.1)
      (fun ω hω ω' _ h => by
        simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq] at h
        obtain ⟨hc, hz, -, -⟩ := h
        have hc0 : ω.2.2 ≠ 0 := fun h0 => h_log_eq_hyp_24 (by rw [← h0]; exact (abelian_heights_mem_lem_80 hω).2.2)
        rw [← hc] at hz
        exact congrArg bit (mul_right_cancel₀ hc0 hz))
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, abelian_heights_iff_lem_76] at h
        obtain ⟨hz, ⟨hl, hb⟩, hm⟩ := h
        simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, abelian_heights_iff_lem_76]
        exact ⟨hz, ⟨hl, hb⟩, hm⟩)
    rw [← h]
    show (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2) σ.core_arithmetic_eq_lem_9530 -
      ((σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))) = _
    ring
  have h_eq_hyp_8346 : σ.tensorLiouvilleDef_76 P B C - MatrixLinearStateNs.tensorLiouvilleDef_76 P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) := by
    have h := CoreArithmeticNs1810.abelian_heights_eq_lem_112 (σ.schemes_curves_eq_lem_2 B C) (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
      (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) (fun ω => bit ω.1)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [abelian_heights_iff_lem_76] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [abelian_heights_iff_lem_76]; exact h)
    rw [← h]
    show (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))) = _
    ring
  apply hnc {σ with lam := σ.lam ⊓ Setoid.ker bit} {σ with A' := ∅}
  refine ⟨⟨core_arithmetic_eq_lem_15176, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, inf_le_left, le_rfl, le_rfl⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [integral_eq_lem_234 (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl core_arithmetic_eq_lem_15176.2.1,
      integral_eq_lem_234 (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl core_arithmetic_eq_lem_15176.2.1, h_step_hyp_22378, h_eq_hyp_8346]
    exact hle
  · rw [integral_eq_lem_234 (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl core_arithmetic_eq_lem_15176.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm h_ne_zero_hyp_1506)]

private lemma abelian_heights_eq_zero_lem_118 (hL : IsLogEqZeroPred) {ε κ : ℝ} {R₀ : ℕ} (hε : 0 < ε) (hst : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀)
    (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) = 0 ∨
      ε * (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) <
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => bit ω.2.2) σ.core_arithmetic_eq_lem_9530 := by
  obtain ⟨core_arithmetic_eq_lem_15176, -, -, hnc⟩ := hst
  have h_eq_hyp_2926 := abelian_heights_eq_lem_52 core_arithmetic_eq_lem_15176.2.1 hB hC
  have hG := (hL (σ.schemes_curves_eq_lem_2 B C) (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => bit ω.2.2)
    h_eq_hyp_2926).1
  by_contra hcon
  push Not at hcon
  obtain ⟨h_ne_zero_hyp_1506, hle⟩ := hcon
  have h_val_ne_zero_hyp_4 : MatrixLinearStateNs.CoreArithmeticModelNs P A C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    refine ⟨core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2.1, fun a ha a' ha' c hc c' hc' h => ?_, fun a ha a' ha' c hc c' hc' hz hm => ?_,
      fun a ha a' ha' c hc hres => ?_⟩
    · have h' := Setoid.inf_iff_and.1 h
      exact Setoid.inf_iff_and.2 ⟨core_arithmetic_eq_lem_15176.2.2.1 a ha a' ha' c hc c' hc' h'.1, h'.2⟩
    · have hm' := Setoid.inf_iff_and.1 hm
      exact Setoid.inf_iff_and.2 ⟨core_arithmetic_eq_lem_15176.2.2.2.1 a ha a' ha' c hc c' hc' hz hm'.1, hm'.2⟩
    · exact Setoid.inf_iff_and.2 ⟨core_arithmetic_eq_lem_15176.2.2.2.2 a ha a' ha' c hc hres, (Setoid.ker_def.2 rfl : (Setoid.ker bit).r c c)⟩
  have h_step_hyp_22378 : σ.IsLogPrimeEqPred P B C - MatrixLinearStateNs.IsLogPrimeEqPred P B C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} =
      (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => bit ω.2.2) σ.core_arithmetic_eq_lem_9530 := by
    have h := CoreArithmeticNs1810.abelian_heights_eq_lem_112 (σ.schemes_curves_eq_lem_2 B C) (fun ω => ω.2.2) σ.core_arithmetic_eq_lem_9530
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))
      (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, abelian_heights_iff_lem_76] at h
        obtain ⟨hz, hl, hm, hb⟩ := h
        simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, abelian_heights_iff_lem_76]
        exact ⟨hz, hl, hm, hb⟩)
    rw [← h]
    show (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2) σ.core_arithmetic_eq_lem_9530 -
      ((σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))) = _
    ring
  have h_eq_hyp_8346 : (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
      σ.tensorLiouvilleDef_76 P B C - MatrixLinearStateNs.tensorLiouvilleDef_76 P B C
        {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    have h := CoreArithmeticNs1810.abelian_heights_eq_lem_112 (σ.schemes_curves_eq_lem_2 B C) (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [abelian_heights_iff_lem_76] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [abelian_heights_iff_lem_76]; exact h)
    have hF := (hL (σ.schemes_curves_eq_lem_2 B C) (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)) h_eq_hyp_2926).2.2.2.1
      (fun ω _ ω' _ h => Quotient.sound (Setoid.inf_iff_and.1 (Quotient.exact h)).1)
    show _ ≤ (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) +
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2)
          (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)))
    linarith
  set τ : MatrixLinearStateNs K :=
    {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} with hτ
  apply hnc τ {σ with A' := ∅}
  refine ⟨⟨h_val_ne_zero_hyp_4, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, le_rfl, inf_le_left, inf_le_left⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [integral_eq_lem_234 (σ := σ) τ _ rfl core_arithmetic_eq_lem_15176.2.1, integral_eq_lem_234 (σ := σ) τ _ rfl core_arithmetic_eq_lem_15176.2.1, h_step_hyp_22378]
    exact hle.trans (mul_le_mul_of_nonneg_left h_eq_hyp_8346 hε.le)
  · rw [integral_eq_lem_234 (σ := σ) τ _ rfl core_arithmetic_eq_lem_15176.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm h_ne_zero_hyp_1506)]

end MatrixLinearStateNs

end Corollaries.SumProduct

namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain
open scoped Classical

theorem abelian_heights_eq_lem_2262 : IsPrimeSpectrumExistsPred4 := by
  intro ε κ κ₁ K₁ hε prop_fld_734 hκ₁ hK₁ hB R₀ K _ _ P A B C σ h_exists_hyp_30 h_ne_hyp_66 h_step_hyp_23740 h_log_eq_hyp_24 hst q hq
  have hL : IsLogEqZeroPred := core_arithmetic_le_lem_932
  have hA := hst.1.2.1
  have hsA : ∑ a ∈ σ.A', (CoreArithmeticNs1810.ncard_eq_lem σ.A').w a = 1 := (CoreArithmeticNs1810.abelian_heights_ne_zero_lem_274 hA).2
  have hsB : ∑ b ∈ B, (CoreArithmeticNs1810.ncard_eq_lem B).w b = 1 := (CoreArithmeticNs1810.abelian_heights_ne_zero_lem_274 h_exists_hyp_30).2
  have h_step_hyp_28838 := MatrixLinearStateNs.abelian_heights_eq_lem_2294 (σ := σ) (B := B) (C := C)
  set μ₂ := (CoreArithmeticNs1810.ncard_eq_lem B).sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs1810.ncard_eq_lem C) with hμ₂
  have h_step_hyp_58550 : μ₂.IsSumLePred20 := CoreArithmeticNs1810.core_arithmetic_eq_lem_16108 (CoreArithmeticNs1810.abelian_heights_ne_zero_lem_274 h_exists_hyp_30) (CoreArithmeticNs1810.abelian_heights_ne_zero_lem_274 h_ne_hyp_66)
  set h_step_hyp_50154 : K → ℤ := fun a => abelianHeightsDef_776 (σ.A'.filter (σ.lam.r a ·)) (nat_deg_exists_lem q) with h_step_hyp_8542
  set h_step_hyp_15190 : K → ℤ := fun c => abelianHeightsDef_776 (C.filter (σ.mu.r c ·)) (nat_deg_exists_lem q) with h_step_hyp_14548
  have h_step_hyp_6324 : ∀ (l : Quotient σ.lam) (s : ℤ), s = 1 ∨ s = -1 →
      2 * (CoreArithmeticNs1810.ncard_eq_lem σ.A').normDef_24 (fun a => Quotient.mk σ.lam a = l ∧ 0 < s * (nat_deg_exists_lem q a - h_step_hyp_50154 a)) ≤
        (CoreArithmeticNs1810.ncard_eq_lem σ.A').normDef_24 fun a => Quotient.mk σ.lam a = l :=
    fun l s hs => abelian_heights_le_lem_994 σ.A' σ.lam (nat_deg_exists_lem q) l s hs
  have h_step_hyp_29898 : ∀ (l : Quotient σ.mu) (s : ℤ), s = 1 ∨ s = -1 →
      2 * μ₂.normDef_24 (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (nat_deg_exists_lem q p.2 - h_step_hyp_15190 p.2)) ≤
        μ₂.normDef_24 fun p => Quotient.mk σ.mu p.2 = l := by
    intro l s hs
    have e₁ : μ₂.normDef_24 (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (nat_deg_exists_lem q p.2 - h_step_hyp_15190 p.2)) =
        (CoreArithmeticNs1810.ncard_eq_lem C).normDef_24 fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (nat_deg_exists_lem q c - h_step_hyp_15190 c) :=
      CoreArithmeticNs1810.abelian_heights_eq_of_sum_lem_14 _ _ hsB fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (nat_deg_exists_lem q c - h_step_hyp_15190 c)
    have e₂ : μ₂.normDef_24 (fun p => Quotient.mk σ.mu p.2 = l) = (CoreArithmeticNs1810.ncard_eq_lem C).normDef_24 fun c => Quotient.mk σ.mu c = l :=
      CoreArithmeticNs1810.abelian_heights_eq_of_sum_lem_14 _ _ hsB fun c => Quotient.mk σ.mu c = l
    rw [e₁, e₂]
    exact abelian_heights_le_lem_994 C σ.mu (nat_deg_exists_lem q) l s hs
  have coeff_ne_zero_of_val_lem : ∀ x ∈ σ.A', x ≠ 0 := fun x hx h0 => h_step_hyp_23740 (by rw [← h0]; exact hst.1.1 hx)
  have h_exists_hyp_186 : ∀ x ∈ C, x ≠ 0 := fun x hx h0 => h_log_eq_hyp_24 (by rw [← h0]; exact hx)
  have diff_det_eq_of_matrix_lem_6 : ((CoreArithmeticNs1810.ncard_eq_lem σ.A').sum_prod_mem_of_mvpoly_poly_lem μ₂).IsPrimeSpectrumMemPred2 σ.core_arithmetic_eq_lem_9530
      (fun ω => (Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2, nat_deg_exists_lem q ω.1 - h_step_hyp_50154 ω.1 +
          (nat_deg_exists_lem q ω.2.2 - h_step_hyp_15190 ω.2.2))) := by
    rw [← h_step_hyp_28838]
    intro ω hω ω' h_step_hyp_25444 h
    obtain ⟨ha, -, hc⟩ := MatrixLinearStateNs.abelian_heights_mem_lem_80 hω
    obtain ⟨ha', -, hc'⟩ := MatrixLinearStateNs.abelian_heights_mem_lem_80 h_step_hyp_25444
    simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq] at h
    obtain ⟨hz, hl, hm⟩ := h
    have h_step_hyp_30152 : nat_deg_exists_lem q ω.1 + nat_deg_exists_lem q ω.2.2 = nat_deg_exists_lem q ω'.1 + nat_deg_exists_lem q ω'.2.2 := by
      rw [← artin_galois_ne_zero_lem_4 q (coeff_ne_zero_of_val_lem _ ha) (h_exists_hyp_186 _ hc), ← artin_galois_ne_zero_lem_4 q (coeff_ne_zero_of_val_lem _ ha') (h_exists_hyp_186 _ hc'), hz]
    have matrix_linear_mem_lem_2736 : h_step_hyp_50154 ω.1 = h_step_hyp_50154 ω'.1 := abelian_heights_eq_lem_1674 σ.A' σ.lam (nat_deg_exists_lem q) (Quotient.exact hl)
    have matrix_eq_lem_588 : h_step_hyp_15190 ω.2.2 = h_step_hyp_15190 ω'.2.2 := abelian_heights_eq_lem_1674 C σ.mu (nat_deg_exists_lem q) (Quotient.exact hm)
    simp only [Prod.mk.injEq]
    refine ⟨hl, hm, ?_⟩
    rw [matrix_linear_mem_lem_2736, matrix_eq_lem_588]
    linarith
  have h_step_hyp_22490 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      (CoreArithmeticNs1810.ncard_eq_lem σ.A').abelianHeightsDef_846 (fun a => ρ < ((s * (nat_deg_exists_lem q a - h_step_hyp_50154 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) = 0 ∨
        ε * (CoreArithmeticNs1810.ncard_eq_lem σ.A').abelianHeightsDef_846 (fun a => ρ < ((s * (nat_deg_exists_lem q a - h_step_hyp_50154 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) <
          ((CoreArithmeticNs1810.ncard_eq_lem σ.A').sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * (nat_deg_exists_lem q ω.1 - h_step_hyp_50154 ω.1) : ℤ) : ℝ)) σ.core_arithmetic_eq_lem_9530 := by
    intro s ρ _ _
    have h := MatrixLinearStateNs.abelian_heights_eq_zero_lem_106 hL hst h_log_eq_hyp_24 h_exists_hyp_30 h_ne_hyp_66 fun a => ρ < ((s * (nat_deg_exists_lem q a - h_step_hyp_50154 a) : ℤ) : ℝ)
    have e₁ : (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ρ < ((s * (nat_deg_exists_lem q ω.1 - h_step_hyp_50154 ω.1) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.lam ω.1) = (CoreArithmeticNs1810.ncard_eq_lem σ.A').abelianHeightsDef_846
          (fun a => ρ < ((s * (nat_deg_exists_lem q a - h_step_hyp_50154 a) : ℤ) : ℝ)) (fun a => Quotient.mk σ.lam a) := by
      rw [h_step_hyp_28838]
      exact CoreArithmeticNs1810.abelian_heights_eq_of_sum_lem_8 (CoreArithmeticNs1810.ncard_eq_lem σ.A') μ₂ h_step_hyp_58550.2 (fun a => ρ < ((s * (nat_deg_exists_lem q a - h_step_hyp_50154 a) : ℤ) : ℝ))
        (fun a => Quotient.mk σ.lam a)
    rw [e₁, h_step_hyp_28838] at h
    exact h
  have h_step_hyp_47446 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      μ₂.abelianHeightsDef_846 (fun p => ρ < ((s * (nat_deg_exists_lem q p.2 - h_step_hyp_15190 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) = 0 ∨
        ε * μ₂.abelianHeightsDef_846 (fun p => ρ < ((s * (nat_deg_exists_lem q p.2 - h_step_hyp_15190 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) <
          ((CoreArithmeticNs1810.ncard_eq_lem σ.A').sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846
            (fun ω => ρ < ((s * (nat_deg_exists_lem q ω.2.2 - h_step_hyp_15190 ω.2.2) : ℤ) : ℝ)) σ.core_arithmetic_eq_lem_9530 := by
    intro s ρ _ _
    have h := MatrixLinearStateNs.abelian_heights_eq_zero_lem_118 hL hε hst h_exists_hyp_30 h_ne_hyp_66 fun c => ρ < ((s * (nat_deg_exists_lem q c - h_step_hyp_15190 c) : ℤ) : ℝ)
    have e₁ : (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ρ < ((s * (nat_deg_exists_lem q ω.2.2 - h_step_hyp_15190 ω.2.2) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.mu ω.2.2) = μ₂.abelianHeightsDef_846
          (fun p => ρ < ((s * (nat_deg_exists_lem q p.2 - h_step_hyp_15190 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) := by
      rw [h_step_hyp_28838]
      exact CoreArithmeticNs1810.abelian_heights_eq_of_sum_lem_16 (CoreArithmeticNs1810.ncard_eq_lem σ.A') μ₂ hsA (fun p => ρ < ((s * (nat_deg_exists_lem q p.2 - h_step_hyp_15190 p.2) : ℤ) : ℝ))
        (fun p => Quotient.mk σ.mu p.2)
    rw [e₁, h_step_hyp_28838] at h
    exact h
  rcases hB (CoreArithmeticNs1810.ncard_eq_lem σ.A') μ₂ (fun a => nat_deg_exists_lem q a - h_step_hyp_50154 a) (fun a => Quotient.mk σ.lam a)
      (fun p => nat_deg_exists_lem q p.2 - h_step_hyp_15190 p.2) (fun p => Quotient.mk σ.mu p.2) σ.core_arithmetic_eq_lem_9530 (CoreArithmeticNs1810.abelian_heights_ne_zero_lem_274 hA) h_step_hyp_58550
      h_step_hyp_6324 h_step_hyp_29898 diff_det_eq_of_matrix_lem_6 h_step_hyp_22490 h_step_hyp_47446 with witt_subspace_eq_zero_lem_174 | ⟨Δ, hΔ, h_step_hyp_19802, matrix_linear_eq_lem_5150⟩
  · exfalso
    have hpos : ∀ ω ∈ ((CoreArithmeticNs1810.ncard_eq_lem σ.A').sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, 0 < ((CoreArithmeticNs1810.ncard_eq_lem σ.A').sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω := fun ω _ =>
      mul_pos (one_div_pos.2 (by exact_mod_cast hA.card_pos))
        (mul_pos (one_div_pos.2 (by exact_mod_cast h_exists_hyp_30.card_pos)) (one_div_pos.2 (by exact_mod_cast h_ne_hyp_66.card_pos)))
    have core_arithmetic_eq_lem_7230 := CoreArithmeticNs1810.abelian_heights_mem_lem_20 (CoreArithmeticNs1810.core_arithmetic_eq_lem_16108 (CoreArithmeticNs1810.abelian_heights_ne_zero_lem_274 hA) h_step_hyp_58550) hpos witt_subspace_eq_zero_lem_174
    obtain ⟨b, hb⟩ := h_exists_hyp_30
    obtain ⟨c₀, hc₀⟩ := h_ne_hyp_66
    obtain ⟨a₀, ha₀⟩ := hA
    have h_step_hyp_5936 : ∀ a ∈ σ.A', nat_deg_exists_lem q a = h_step_hyp_50154 a := fun a ha => by
      have h : nat_deg_exists_lem q a - h_step_hyp_50154 a = 0 :=
        (core_arithmetic_eq_lem_7230 (a, b, c₀) (show (a, b, c₀) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc₀⟩⟩)).1
      omega
    have h_exists_hyp_348 : ∀ c ∈ C, nat_deg_exists_lem q c = h_step_hyp_15190 c := fun c hc => by
      have h : nat_deg_exists_lem q c - h_step_hyp_15190 c = 0 :=
        (core_arithmetic_eq_lem_7230 (a₀, b, c) (show (a₀, b, c) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha₀, mem_product.2 ⟨hb, hc⟩⟩)).2
      omega
    simp only [MatrixLinearStateNs.IsPrimeSpectrumMemPred, mem_filter] at hq
    rcases hq.2 with h | h
    · exact h fun a ha a' ha' hr => by
        rw [h_step_hyp_5936 a ha, h_step_hyp_5936 a' ha']
        exact abelian_heights_eq_lem_1674 σ.A' σ.lam (nat_deg_exists_lem q) hr
    · exact h fun c hc c' hc' hr => by
        rw [h_exists_hyp_348 c hc, h_exists_hyp_348 c' hc']
        exact abelian_heights_eq_lem_1674 C σ.mu (nat_deg_exists_lem q) hr
  · refine ⟨Δ, h_step_hyp_15190, hΔ, fun c _ c' _ h => abelian_heights_eq_lem_1674 C σ.mu (nat_deg_exists_lem q) h, ?_, ?_⟩
    · have e : (σ.schemes_curves_eq_lem_2 B C).sumDef_6 (fun ω => |(nat_deg_exists_lem q ω.2.2 : ℝ) - (h_step_hyp_15190 ω.2.2 : ℝ)|) =
          μ₂.sumDef_6 fun p => |((nat_deg_exists_lem q p.2 - h_step_hyp_15190 p.2 : ℤ) : ℝ)| := by
        rw [h_step_hyp_28838]
        refine (CoreArithmeticNs1810.abelian_heights_eq_of_sum_lem (CoreArithmeticNs1810.ncard_eq_lem σ.A') μ₂ hsA fun p => |(nat_deg_exists_lem q p.2 : ℝ) - (h_step_hyp_15190 p.2 : ℝ)|).trans ?_
        push_cast
        rfl
      have h_step_hyp_61424 : 0 ≤ (CoreArithmeticNs1810.ncard_eq_lem σ.A').sumDef_6 fun a => |((nat_deg_exists_lem q a - h_step_hyp_50154 a : ℤ) : ℝ)| :=
        CoreArithmeticNs1810.abelian_heights_le_lem_10 (CoreArithmeticNs1810.abelian_heights_ne_zero_lem_274 hA) fun _ => abs_nonneg _
      have h_le_hyp_1510 : (CoreArithmeticNs1810.ncard_eq_lem σ.A').sumDef_6 (fun a => |((nat_deg_exists_lem q a - h_step_hyp_50154 a : ℤ) : ℝ)|) +
          μ₂.sumDef_6 (fun p => |((nat_deg_exists_lem q p.2 - h_step_hyp_15190 p.2 : ℤ) : ℝ)|) ≤ K₁ * Δ := matrix_linear_eq_lem_5150
      rw [e]
      linarith
    · rw [h_step_hyp_28838]
      refine h_step_hyp_19802.trans (le_of_eq (CoreArithmeticNs1810.abelian_heights_eq_lem_2412 _ fun p hp => ?_))
      have hw : σ.core_arithmetic_eq_lem_9530 p.1 = σ.core_arithmetic_eq_lem_9530 p.2 := by simp only [CoreArithmeticNs1810.IsSumEqPred, mem_filter] at hp; exact hp.2
      have hm : h_step_hyp_15190 p.1.2.2 = h_step_hyp_15190 p.2.2.2 :=
        abelian_heights_eq_lem_1674 C σ.mu (nat_deg_exists_lem q) (Quotient.exact (congrArg (fun w => w.2.2) hw))
      show (Δ : ℤ) ≤ |nat_deg_exists_lem q p.1.2.2 - h_step_hyp_15190 p.1.2.2 - (nat_deg_exists_lem q p.2.2.2 - h_step_hyp_15190 p.2.2.2)| ↔ _
      rw [hm, sub_sub_sub_cancel_right]

end Corollaries.SumProduct.ExplicitConstantsForm
