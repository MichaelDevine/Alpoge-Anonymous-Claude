module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank19
public import Proofs.Finset.LogFinsetSum4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace aux_sym_4778
variable {Ω Ω' α β β' γ : Type}

private lemma log_sum_eq_lem_40 (μ : aux_sym_4778 Ω) (X : Ω → α) :
    μ.aux_sym_6188 X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.aux_sym_10912 fun ω' => X ω' = X ω)) := by
  unfold aux_sym_6188
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  calc negMulLog (μ.aux_sym_10912 fun ω => X ω = x)
      = ∑ ω ∈ μ.supp with X ω = x, -(μ.w ω * Real.log (μ.aux_sym_10912 fun ω' => X ω' = x)) := by
        simp only [negMulLog, neg_mul, sum_neg_distrib, ← sum_mul]; rfl
    _ = _ := sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]

private lemma aux_eq_lem_14404 (μ : aux_sym_4778 Ω) (X : Ω → α) (Y : Ω → β) (h₁ : μ.auxDef_4843 X Y)
    (h₂ : μ.auxDef_4843 Y X) : μ.aux_sym_6188 X = μ.aux_sym_6188 Y := by
  rw [log_sum_eq_lem_40, log_sum_eq_lem_40]
  refine sum_congr rfl fun ω hω => ?_
  have : (μ.aux_sym_10912 fun ω' => X ω' = X ω) = μ.aux_sym_10912 fun ω' => Y ω' = Y ω := by
    unfold aux_sym_10912
    rw [filter_congr fun ω' h_step_22505 => ⟨h₁ ω' h_step_22505 ω hω, h₂ ω' h_step_22505 ω hω⟩]
  rw [this]

private lemma aux_eq_lem_696 (μ : aux_sym_4778 Ω) (X : Ω → α) (W : Ω → β) (W' : Ω → β') (Z : Ω → γ)
    (h₁ : μ.auxDef_4843 (fun ω => (X ω, W ω)) Z) (h₂ : μ.auxDef_4843 W' fun ω => (W ω, Z ω))
    (h₃ : μ.auxDef_4843 (fun ω => (W ω, Z ω)) W') : μ.auxDef_13926 X W - μ.auxDef_13926 X W' = μ.auxDef_13926 Z W := by
  unfold auxDef_13926
  have e₁ : μ.aux_sym_6188 (fun ω => (X ω, W ω)) = μ.aux_sym_6188 fun ω => (X ω, W ω, Z ω) :=
    aux_eq_lem_14404 _ _ _ (fun ω hω ω' h_step_22505 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2, h₁ ω hω ω' h_step_22505 (by simp only [Prod.mk.injEq]; exact ⟨h.1, h.2⟩)⟩)
      fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have e₂ : μ.aux_sym_6188 (fun ω => (X ω, W' ω)) = μ.aux_sym_6188 fun ω => (X ω, W ω, Z ω) :=
    aux_eq_lem_14404 _ _ _ (fun ω hω ω' h_step_22505 h => by
        simp only [Prod.mk.injEq] at h ⊢
        have h' := h₂ ω hω ω' h_step_22505 h.2
        simp only [Prod.mk.injEq] at h'
        exact ⟨h.1, h'⟩)
      fun ω hω ω' h_step_22505 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h₃ ω hω ω' h_step_22505 (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)⟩
  have e₃ : μ.aux_sym_6188 W' = μ.aux_sym_6188 fun ω => (Z ω, W ω) :=
    aux_eq_lem_14404 _ _ _ (fun ω hω ω' h_step_22505 h => by
        have h' := h₂ ω hω ω' h_step_22505 h
        simp only [Prod.mk.injEq] at h' ⊢
        exact ⟨h'.2, h'.1⟩)
      fun ω hω ω' h_step_22505 h => by
        simp only [Prod.mk.injEq] at h
        exact h₃ ω hω ω' h_step_22505 (by simp only [Prod.mk.injEq]; exact ⟨h.2, h.1⟩)
  rw [e₁, e₂, e₃]
  ring

private lemma aux_eq_lem_12409 (μ : aux_sym_4778 Ω) {E F : Ω → Prop} (h : ∀ ω ∈ μ.supp, E ω ↔ F ω) :
    μ.aux_sym_10912 E = μ.aux_sym_10912 F := by
  unfold aux_sym_10912
  rw [filter_congr h]

private lemma sum_eq_of_finset_lem_83 {s : Finset Ω} {v : Ω → ℝ} (aux_sym_6589 : ∑ x ∈ s, v x = 1) (g : Ω → ℝ) (c : ℝ)
    (h : ∀ x, g x = v x * c) : ∑ x ∈ s, g x = c := by
  simp only [h, ← sum_mul, aux_sym_6589, one_mul]

private lemma eq_of_sum_lem_29 (μ : aux_sym_4778 Ω) (ν : aux_sym_4778 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (E : Ω' → Prop) :
    (μ.aux_decl_100 ν).aux_sym_10912 (fun ω => E ω.2) = ν.aux_sym_10912 E := by
  simp only [aux_sym_10912, aux_sym_4778.aux_decl_100, sum_filter, sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : E y
  · simp only [hy, ite_true]
    exact sum_eq_of_finset_lem_83 hμ _ _ fun x => by ring
  · simp [hy]

private lemma eq_of_sum_lem_15 (μ : aux_sym_4778 Ω) (ν : aux_sym_4778 Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) :
    (μ.aux_decl_100 ν).aux_sym_6188 (fun ω => X ω.1) = μ.aux_sym_6188 X := by
  rw [log_sum_eq_lem_40, log_sum_eq_lem_40]
  have hp : ∀ ω : Ω × Ω', ((μ.aux_decl_100 ν).aux_sym_10912 fun ω' => X ω'.1 = X ω.1) = μ.aux_sym_10912 fun ω' => X ω' = X ω.1 := by
    intro ω
    simp only [aux_sym_10912, aux_sym_4778.aux_decl_100, sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : X x = X ω.1
    · simp only [hx, ite_true]
      exact sum_eq_of_finset_lem_83 hν _ _ fun y => by ring
    · simp [hx]
  simp only [hp]
  simp only [aux_sym_4778.aux_decl_100, sum_product]
  exact sum_congr rfl fun x _ => sum_eq_of_finset_lem_83 hν _ _ fun y => by ring

private lemma eq_of_sum_lem_10 (μ : aux_sym_4778 Ω) (ν : aux_sym_4778 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (Y : Ω' → α) :
    (μ.aux_decl_100 ν).aux_sym_6188 (fun ω => Y ω.2) = ν.aux_sym_6188 Y := by
  rw [log_sum_eq_lem_40, log_sum_eq_lem_40]
  have hp : ∀ ω : Ω × Ω', ((μ.aux_decl_100 ν).aux_sym_10912 fun ω' => Y ω'.2 = Y ω.2) = ν.aux_sym_10912 fun ω' => Y ω' = Y ω.2 :=
    fun ω => eq_of_sum_lem_29 μ ν hμ fun ω' => Y ω' = Y ω.2
  simp only [hp]
  simp only [aux_sym_4778.aux_decl_100, sum_product_right]
  exact sum_congr rfl fun y _ => sum_eq_of_finset_lem_83 hμ _ _ fun x => by ring

private lemma eq_of_sum_lem_11 (μ : aux_sym_4778 Ω) (ν : aux_sym_4778 Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) (Y : Ω → β) :
    (μ.aux_decl_100 ν).auxDef_13926 (fun ω => X ω.1) (fun ω => Y ω.1) = μ.auxDef_13926 X Y :=
  congrArg₂ (· - ·) (eq_of_sum_lem_15 μ ν hν fun ω => (X ω, Y ω)) (eq_of_sum_lem_15 μ ν hν Y)

private lemma aux_lem_26523 (μ : aux_sym_4778 Ω) (ν : aux_sym_4778 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (X : Ω' → α) (Y : Ω' → β) :
    (μ.aux_decl_100 ν).auxDef_13926 (fun ω => X ω.2) (fun ω => Y ω.2) = ν.auxDef_13926 X Y :=
  congrArg₂ (· - ·) (eq_of_sum_lem_10 μ ν hμ fun ω => (X ω, Y ω)) (eq_of_sum_lem_10 μ ν hμ Y)

private lemma eq_of_sum_lem (μ : aux_sym_4778 Ω) (ν : aux_sym_4778 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (g : Ω' → ℝ) :
    (μ.aux_decl_100 ν).sumDef_7 (fun ω => g ω.2) = ν.sumDef_7 g := by
  simp only [sumDef_7, aux_sym_4778.aux_decl_100, sum_product_right]
  exact sum_congr rfl fun y _ => sum_eq_of_finset_lem_83 hμ _ _ fun x => by ring

private lemma aux_le_lem_71 {μ : aux_sym_4778 Ω} (hμ : μ.sumDef_69) {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ μ.sumDef_7 g :=
  sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hg ω)

private lemma of_finset_lem_257 {s : Finset Ω} (hs : s.Nonempty) : (aux_sym_250 s).sumDef_69 := by
  refine ⟨fun _ => by simp only [aux_sym_250]; positivity, ?_⟩
  simp only [aux_sym_250, sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast hs.card_pos.ne')

private lemma aux_lem_20878 {μ : aux_sym_4778 Ω} {ν : aux_sym_4778 Ω'} (hμ : μ.sumDef_69) (hν : ν.sumDef_69) : (μ.aux_decl_100 ν).sumDef_69 := by
  refine ⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩
  simp only [aux_sym_4778.aux_decl_100, sum_product, ← mul_sum, hν.2, mul_one, hμ.2]

private lemma eq_of_finset_lem_306 (s : Finset Ω) (E : Ω → Prop) : (aux_sym_250 s).aux_sym_10912 E = #(s.filter E) / #s := by
  simp only [aux_sym_10912, aux_sym_250, sum_const, nsmul_eq_mul, mul_one_div]

private lemma aux_mem_lem_325 {μ : aux_sym_4778 Ω} (hμ : μ.sumDef_69) (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω)
    {E : Ω → Prop} (h : μ.aux_sym_10912 E = 1) : ∀ ω ∈ μ.supp, E ω := by
  intro ω hω
  by_contra hE
  have hsplit := sum_filter_add_sum_filter_not μ.supp E μ.w
  have hnot : 0 < ∑ x ∈ μ.supp with ¬ E x, μ.w x :=
    sum_pos' (fun x hx => (hpos x (mem_filter.1 hx).1).le) ⟨ω, mem_filter.2 ⟨hω, hE⟩, hpos ω hω⟩
  unfold aux_sym_10912 at h
  linarith [hμ.2]

end aux_sym_4778

private lemma le_of_finset_lem_117 {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∃ m : ℤ, 2 * #(s.filter (m < f ·)) ≤ #s ∧ 2 * #(s.filter (f · < m)) ≤ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp, by simp⟩
  let T := (s.image f).filter fun t => #s ≤ 2 * #(s.filter (f · ≤ t))
  have hT : T.Nonempty := by
    refine ⟨(s.image f).max' (hs.image f), mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
    rw [filter_true_of_mem fun x hx => le_max' _ _ (mem_image_of_mem f hx)]
    omega
  have h_step_25893 := mem_filter.1 (T.min'_mem hT)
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

private def finsetDef_413 {ι : Type} (s : Finset ι) (f : ι → ℤ) : ℤ := (le_of_finset_lem_117 s f).choose

private lemma eq_of_finset_lem_216 {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) {x y : ι}
    (h : r.r x y) : finsetDef_413 (s.filter (r.r x ·)) f = finsetDef_413 (s.filter (r.r y ·)) f := by
  congr 1
  exact filter_congr fun z _ => ⟨fun hz => r.iseqv.trans (r.iseqv.symm h) hz, fun hz => r.iseqv.trans h hz⟩

private lemma le_of_finset_lem_120 {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) (l : Quotient r) (t : ℤ)
    (ht : t = 1 ∨ t = -1) :
    2 * (aux_sym_4778.aux_sym_250 s).aux_sym_10912 (fun x => Quotient.mk r x = l ∧ 0 < t * (f x - finsetDef_413 (s.filter (r.r x ·)) f)) ≤
      (aux_sym_4778.aux_sym_250 s).aux_sym_10912 fun x => Quotient.mk r x = l := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective l
  have h_step_22216 : s.filter (fun x => Quotient.mk r x = Quotient.mk r a) = s.filter (r.r a ·) :=
    filter_congr fun x _ => Quotient.eq.trans ⟨r.iseqv.symm, r.iseqv.symm⟩
  have h_step_5932 : s.filter (fun x => Quotient.mk r x = Quotient.mk r a ∧
      0 < t * (f x - finsetDef_413 (s.filter (r.r x ·)) f)) =
      (s.filter (r.r a ·)).filter fun x => 0 < t * (f x - finsetDef_413 (s.filter (r.r a ·)) f) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, he, hp⟩
      have hr : r.r x a := Quotient.eq.1 he
      exact ⟨⟨hx, r.iseqv.symm hr⟩, by rwa [eq_of_finset_lem_216 s r f hr] at hp⟩
    · rintro ⟨⟨hx, hr⟩, hp⟩
      exact ⟨hx, Quotient.sound (r.iseqv.symm hr), by rwa [eq_of_finset_lem_216 s r f (r.iseqv.symm hr)]⟩
  have hm : 2 * #((s.filter (r.r a ·)).filter (finsetDef_413 (s.filter (r.r a ·)) f < f ·)) ≤ #(s.filter (r.r a ·)) ∧
      2 * #((s.filter (r.r a ·)).filter (f · < finsetDef_413 (s.filter (r.r a ·)) f)) ≤ #(s.filter (r.r a ·)) :=
    (le_of_finset_lem_117 _ f).choose_spec
  have : 2 * #((s.filter (r.r a ·)).filter fun x => 0 < t * (f x - finsetDef_413 (s.filter (r.r a ·)) f)) ≤
      #(s.filter (r.r a ·)) := by
    rcases ht with rfl | rfl
    · simpa only [one_mul, sub_pos] using hm.1
    · simpa only [neg_one_mul, neg_pos, sub_neg] using hm.2
  rw [← h_step_5932, ← h_step_22216] at this
  have key := (Nat.cast_le (α := ℝ)).2 this
  push_cast at key
  rw [aux_sym_4778.eq_of_finset_lem_306, aux_sym_4778.eq_of_finset_lem_306, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  convert key

private lemma aux_lem_136 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {a c : K} (ha : a ≠ 0)
    (hc : c ≠ 0) : aux_sym_61 q (a * c) = aux_sym_61 q a + aux_sym_61 q c := by
  unfold aux_sym_61
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hc)]
  ring

private lemma aux_iff_lem_905 {ι δ : Type} (r : Setoid ι) (f : ι → δ) (x y : ι) :
    Quotient.mk (r ⊓ Setoid.ker f) x = Quotient.mk (r ⊓ Setoid.ker f) y ↔
      Quotient.mk r x = Quotient.mk r y ∧ f x = f y :=
  Quotient.eq.trans (Setoid.inf_iff_and.trans (and_congr Quotient.eq.symm Setoid.ker_def))

namespace AuxNs343
variable {K : Type} [Field K] [NumberField K] {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K}
  {σ : AuxNs343 K}

private lemma aux_mem_lem_1710 {ω : K × K × K} (h : ω ∈ (σ.aux_decl_3 B C).supp) : ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
  simpa [AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, mem_product] using h

private lemma aux_eq_lem_11854 : σ.aux_decl_3 B C = (aux_sym_4778.aux_sym_250 σ.A').aux_decl_100 ((aux_sym_4778.aux_sym_250 B).aux_decl_100 (aux_sym_4778.aux_sym_250 C)) := by
  simp only [AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, aux_sym_4778.aux_decl_100, card_product, Nat.cast_mul, one_div, mul_inv]

private lemma aux_lem_858 (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : (σ.aux_decl_3 B C).sumDef_69 :=
  aux_sym_4778.of_finset_lem_257 (hA.product (hB.product hC))

private lemma aux_sym_5814 (τ : AuxNs343 K) (f : AuxNs343 K → ℝ) (h : τ.A' = σ.A') (aux_sym_8036 : σ.A'.Nonempty) :
    AuxNs343.aux_sym_181 σ τ {σ with A' := ∅} f = f τ := by
  simp only [AuxNs343.aux_sym_181, h, card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero]
  rw [div_self (by exact_mod_cast aux_sym_8036.card_pos.ne'), one_mul]

private lemma aux_eq_zero_lem_908 (hL : logDef_2) {ε κ : ℝ} {R₀ : ℕ} (hst : σ.auxDef_8551 P A B C ε κ R₀)
    (h_step_30890 : (0 : K) ∉ C) (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.aux_decl_3 B C).auxDef_13926 (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) = 0 ∨
      ε * (σ.aux_decl_3 B C).auxDef_13926 (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) <
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => bit ω.1) σ.aux_sym_4220 := by
  obtain ⟨aux_sym_6589, -, -, hnc⟩ := hst
  have h_step_16837 := aux_lem_858 aux_sym_6589.2.1 hB hC
  have hG := (hL (σ.aux_decl_3 B C) (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) (fun ω => bit ω.1) h_step_16837).1
  by_contra hcon
  push Not at hcon
  obtain ⟨h_step_41509, hle⟩ := hcon
  have h_step_19785 : σ.aux_sym_7170 P B C - AuxNs343.aux_sym_7170 P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.aux_decl_3 B C).auxDef_13926 (fun ω => bit ω.1) σ.aux_sym_4220 := by
    have h := aux_sym_4778.aux_eq_lem_696 (σ.aux_decl_3 B C) (fun ω => ω.2.2) σ.aux_sym_4220
      (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => bit ω.1)
      (fun ω hω ω' _ h => by
        simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq] at h
        obtain ⟨hc, hz, -, -⟩ := h
        have hc0 : ω.2.2 ≠ 0 := fun h0 => h_step_30890 (by rw [← h0]; exact (aux_mem_lem_1710 hω).2.2)
        rw [← hc] at hz
        exact congrArg bit (mul_right_cancel₀ hc0 hz))
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, aux_iff_lem_905] at h
        obtain ⟨hz, ⟨hl, hb⟩, hm⟩ := h
        simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, aux_iff_lem_905]
        exact ⟨hz, ⟨hl, hb⟩, hm⟩)
    rw [← h]
    show (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2) σ.aux_sym_4220 -
      ((σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))) = _
    ring
  have h_step_47910 : σ.aux_sym_3103 P B C - AuxNs343.aux_sym_3103 P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.aux_decl_3 B C).auxDef_13926 (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) := by
    have h := aux_sym_4778.aux_eq_lem_696 (σ.aux_decl_3 B C) (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
      (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) (fun ω => bit ω.1)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [aux_iff_lem_905] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [aux_iff_lem_905]; exact h)
    rw [← h]
    show (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))) = _
    ring
  apply hnc {σ with lam := σ.lam ⊓ Setoid.ker bit} {σ with A' := ∅}
  refine ⟨⟨aux_sym_6589, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, inf_le_left, le_rfl, le_rfl⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [aux_sym_5814 (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl aux_sym_6589.2.1,
      aux_sym_5814 (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl aux_sym_6589.2.1, h_step_19785, h_step_47910]
    exact hle
  · rw [aux_sym_5814 (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl aux_sym_6589.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm h_step_41509)]

private lemma aux_eq_zero_lem_1070 (hL : logDef_2) {ε κ : ℝ} {R₀ : ℕ} (hε : 0 < ε) (hst : σ.auxDef_8551 P A B C ε κ R₀)
    (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.aux_decl_3 B C).auxDef_13926 (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) = 0 ∨
      ε * (σ.aux_decl_3 B C).auxDef_13926 (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) <
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => bit ω.2.2) σ.aux_sym_4220 := by
  obtain ⟨aux_sym_6589, -, -, hnc⟩ := hst
  have h_step_16837 := aux_lem_858 aux_sym_6589.2.1 hB hC
  have hG := (hL (σ.aux_decl_3 B C) (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => bit ω.2.2)
    h_step_16837).1
  by_contra hcon
  push Not at hcon
  obtain ⟨h_step_41509, hle⟩ := hcon
  have h_step_4463 : AuxNs343.AuxNs91 P A C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    refine ⟨aux_sym_6589.1, aux_sym_6589.2.1, fun a ha a' ha' c hc c' hc' h => ?_, fun a ha a' ha' c hc c' hc' hz hm => ?_,
      fun a ha a' ha' c hc hres => ?_⟩
    · have h' := Setoid.inf_iff_and.1 h
      exact Setoid.inf_iff_and.2 ⟨aux_sym_6589.2.2.1 a ha a' ha' c hc c' hc' h'.1, h'.2⟩
    · have hm' := Setoid.inf_iff_and.1 hm
      exact Setoid.inf_iff_and.2 ⟨aux_sym_6589.2.2.2.1 a ha a' ha' c hc c' hc' hz hm'.1, hm'.2⟩
    · exact Setoid.inf_iff_and.2 ⟨aux_sym_6589.2.2.2.2 a ha a' ha' c hc hres, (Setoid.ker_def.2 rfl : (Setoid.ker bit).r c c)⟩
  have h_step_19785 : σ.aux_sym_7170 P B C - AuxNs343.aux_sym_7170 P B C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} =
      (σ.aux_decl_3 B C).auxDef_13926 (fun ω => bit ω.2.2) σ.aux_sym_4220 := by
    have h := aux_sym_4778.aux_eq_lem_696 (σ.aux_decl_3 B C) (fun ω => ω.2.2) σ.aux_sym_4220
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))
      (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, aux_iff_lem_905] at h
        obtain ⟨hz, hl, hm, hb⟩ := h
        simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, aux_iff_lem_905]
        exact ⟨hz, hl, hm, hb⟩)
    rw [← h]
    show (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2) σ.aux_sym_4220 -
      ((σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))) = _
    ring
  have h_step_47910 : (σ.aux_decl_3 B C).auxDef_13926 (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
      σ.aux_sym_3103 P B C - AuxNs343.aux_sym_3103 P B C
        {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    have h := aux_sym_4778.aux_eq_lem_696 (σ.aux_decl_3 B C) (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [aux_iff_lem_905] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [aux_iff_lem_905]; exact h)
    have hF := (hL (σ.aux_decl_3 B C) (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)) h_step_16837).2.2.2.1
      (fun ω _ ω' _ h => Quotient.sound (Setoid.inf_iff_and.1 (Quotient.exact h)).1)
    show _ ≤ (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) +
        (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1 * ω.2.2)
          (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)))
    linarith
  set τ : AuxNs343 K :=
    {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} with hτ
  apply hnc τ {σ with A' := ∅}
  refine ⟨⟨h_step_4463, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, le_rfl, inf_le_left, inf_le_left⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [aux_sym_5814 (σ := σ) τ _ rfl aux_sym_6589.2.1, aux_sym_5814 (σ := σ) τ _ rfl aux_sym_6589.2.1, h_step_19785]
    exact hle.trans (mul_le_mul_of_nonneg_left h_step_47910 hε.le)
  · rw [aux_sym_5814 (σ := σ) τ _ rfl aux_sym_6589.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm h_step_41509)]

end AuxNs343

end AuxNs3019.AuxNs6261

namespace AuxNs3019.AuxNs6261.AuxNs2861
open Finset Real NumberField IsDedekindDomain
open scoped Classical

theorem aux_lem_23547 : numberFieldFinsetDef_7 := by
  intro ε κ κ₁ K₁ hε aux_sym_3785 hκ₁ hK₁ hB R₀ K _ _ P A B C σ h_step_3820 h_step_9271 h_step_21031 h_step_30890 hst q hq
  have hL : logDef_2 := aux_sym_1560
  have hA := hst.1.2.1
  have hsA : ∑ a ∈ σ.A', (aux_sym_4778.aux_sym_250 σ.A').w a = 1 := (aux_sym_4778.of_finset_lem_257 hA).2
  have hsB : ∑ b ∈ B, (aux_sym_4778.aux_sym_250 B).w b = 1 := (aux_sym_4778.of_finset_lem_257 h_step_3820).2
  have h_step_25479 := AuxNs343.aux_eq_lem_11854 (σ := σ) (B := B) (C := C)
  set μ₂ := (aux_sym_4778.aux_sym_250 B).aux_decl_100 (aux_sym_4778.aux_sym_250 C) with hμ₂
  have h_step_51828 : μ₂.sumDef_69 := aux_sym_4778.aux_lem_20878 (aux_sym_4778.of_finset_lem_257 h_step_3820) (aux_sym_4778.of_finset_lem_257 h_step_9271)
  set h_step_44390 : K → ℤ := fun a => finsetDef_413 (σ.A'.filter (σ.lam.r a ·)) (aux_sym_61 q) with h_step_7524
  set h_step_13416 : K → ℤ := fun c => finsetDef_413 (C.filter (σ.mu.r c ·)) (aux_sym_61 q) with h_step_12826
  have h_step_5526 : ∀ (l : Quotient σ.lam) (s : ℤ), s = 1 ∨ s = -1 →
      2 * (aux_sym_4778.aux_sym_250 σ.A').aux_sym_10912 (fun a => Quotient.mk σ.lam a = l ∧ 0 < s * (aux_sym_61 q a - h_step_44390 a)) ≤
        (aux_sym_4778.aux_sym_250 σ.A').aux_sym_10912 fun a => Quotient.mk σ.lam a = l :=
    fun l s hs => le_of_finset_lem_120 σ.A' σ.lam (aux_sym_61 q) l s hs
  have h_step_26400 : ∀ (l : Quotient σ.mu) (s : ℤ), s = 1 ∨ s = -1 →
      2 * μ₂.aux_sym_10912 (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (aux_sym_61 q p.2 - h_step_13416 p.2)) ≤
        μ₂.aux_sym_10912 fun p => Quotient.mk σ.mu p.2 = l := by
    intro l s hs
    have e₁ : μ₂.aux_sym_10912 (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (aux_sym_61 q p.2 - h_step_13416 p.2)) =
        (aux_sym_4778.aux_sym_250 C).aux_sym_10912 fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (aux_sym_61 q c - h_step_13416 c) :=
      aux_sym_4778.eq_of_sum_lem_29 _ _ hsB fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (aux_sym_61 q c - h_step_13416 c)
    have e₂ : μ₂.aux_sym_10912 (fun p => Quotient.mk σ.mu p.2 = l) = (aux_sym_4778.aux_sym_250 C).aux_sym_10912 fun c => Quotient.mk σ.mu c = l :=
      aux_sym_4778.eq_of_sum_lem_29 _ _ hsB fun c => Quotient.mk σ.mu c = l
    rw [e₁, e₂]
    exact le_of_finset_lem_120 C σ.mu (aux_sym_61 q) l s hs
  have aux_sym_8036 : ∀ x ∈ σ.A', x ≠ 0 := fun x hx h0 => h_step_21031 (by rw [← h0]; exact hst.1.1 hx)
  have h_step_20476 : ∀ x ∈ C, x ≠ 0 := fun x hx h0 => h_step_30890 (by rw [← h0]; exact hx)
  have aux_sym_6395 : ((aux_sym_4778.aux_sym_250 σ.A').aux_decl_100 μ₂).auxDef_4843 σ.aux_sym_4220
      (fun ω => (Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2, aux_sym_61 q ω.1 - h_step_44390 ω.1 +
          (aux_sym_61 q ω.2.2 - h_step_13416 ω.2.2))) := by
    rw [← h_step_25479]
    intro ω hω ω' h_step_22505 h
    obtain ⟨ha, -, hc⟩ := AuxNs343.aux_mem_lem_1710 hω
    obtain ⟨ha', -, hc'⟩ := AuxNs343.aux_mem_lem_1710 h_step_22505
    simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq] at h
    obtain ⟨hz, hl, hm⟩ := h
    have h_step_26621 : aux_sym_61 q ω.1 + aux_sym_61 q ω.2.2 = aux_sym_61 q ω'.1 + aux_sym_61 q ω'.2.2 := by
      rw [← aux_lem_136 q (aux_sym_8036 _ ha) (h_step_20476 _ hc), ← aux_lem_136 q (aux_sym_8036 _ ha') (h_step_20476 _ hc'), hz]
    have aux_sym_10627 : h_step_44390 ω.1 = h_step_44390 ω'.1 := eq_of_finset_lem_216 σ.A' σ.lam (aux_sym_61 q) (Quotient.exact hl)
    have aux_sym_2239 : h_step_13416 ω.2.2 = h_step_13416 ω'.2.2 := eq_of_finset_lem_216 C σ.mu (aux_sym_61 q) (Quotient.exact hm)
    simp only [Prod.mk.injEq]
    refine ⟨hl, hm, ?_⟩
    rw [aux_sym_10627, aux_sym_2239]
    linarith
  have h_step_19876 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      (aux_sym_4778.aux_sym_250 σ.A').auxDef_13926 (fun a => ρ < ((s * (aux_sym_61 q a - h_step_44390 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) = 0 ∨
        ε * (aux_sym_4778.aux_sym_250 σ.A').auxDef_13926 (fun a => ρ < ((s * (aux_sym_61 q a - h_step_44390 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) <
          ((aux_sym_4778.aux_sym_250 σ.A').aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * (aux_sym_61 q ω.1 - h_step_44390 ω.1) : ℤ) : ℝ)) σ.aux_sym_4220 := by
    intro s ρ _ _
    have h := AuxNs343.aux_eq_zero_lem_908 hL hst h_step_30890 h_step_3820 h_step_9271 fun a => ρ < ((s * (aux_sym_61 q a - h_step_44390 a) : ℤ) : ℝ)
    have e₁ : (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ρ < ((s * (aux_sym_61 q ω.1 - h_step_44390 ω.1) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.lam ω.1) = (aux_sym_4778.aux_sym_250 σ.A').auxDef_13926
          (fun a => ρ < ((s * (aux_sym_61 q a - h_step_44390 a) : ℤ) : ℝ)) (fun a => Quotient.mk σ.lam a) := by
      rw [h_step_25479]
      exact aux_sym_4778.eq_of_sum_lem_11 (aux_sym_4778.aux_sym_250 σ.A') μ₂ h_step_51828.2 (fun a => ρ < ((s * (aux_sym_61 q a - h_step_44390 a) : ℤ) : ℝ))
        (fun a => Quotient.mk σ.lam a)
    rw [e₁, h_step_25479] at h
    exact h
  have h_step_41944 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      μ₂.auxDef_13926 (fun p => ρ < ((s * (aux_sym_61 q p.2 - h_step_13416 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) = 0 ∨
        ε * μ₂.auxDef_13926 (fun p => ρ < ((s * (aux_sym_61 q p.2 - h_step_13416 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) <
          ((aux_sym_4778.aux_sym_250 σ.A').aux_decl_100 μ₂).auxDef_13926
            (fun ω => ρ < ((s * (aux_sym_61 q ω.2.2 - h_step_13416 ω.2.2) : ℤ) : ℝ)) σ.aux_sym_4220 := by
    intro s ρ _ _
    have h := AuxNs343.aux_eq_zero_lem_1070 hL hε hst h_step_3820 h_step_9271 fun c => ρ < ((s * (aux_sym_61 q c - h_step_13416 c) : ℤ) : ℝ)
    have e₁ : (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ρ < ((s * (aux_sym_61 q ω.2.2 - h_step_13416 ω.2.2) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.mu ω.2.2) = μ₂.auxDef_13926
          (fun p => ρ < ((s * (aux_sym_61 q p.2 - h_step_13416 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) := by
      rw [h_step_25479]
      exact aux_sym_4778.aux_lem_26523 (aux_sym_4778.aux_sym_250 σ.A') μ₂ hsA (fun p => ρ < ((s * (aux_sym_61 q p.2 - h_step_13416 p.2) : ℤ) : ℝ))
        (fun p => Quotient.mk σ.mu p.2)
    rw [e₁, h_step_25479] at h
    exact h
  rcases hB (aux_sym_4778.aux_sym_250 σ.A') μ₂ (fun a => aux_sym_61 q a - h_step_44390 a) (fun a => Quotient.mk σ.lam a)
      (fun p => aux_sym_61 q p.2 - h_step_13416 p.2) (fun p => Quotient.mk σ.mu p.2) σ.aux_sym_4220 (aux_sym_4778.of_finset_lem_257 hA) h_step_51828
      h_step_5526 h_step_26400 aux_sym_6395 h_step_19876 h_step_41944 with aux_sym_6647 | ⟨Δ, hΔ, h_step_17527, aux_sym_4200⟩
  · exfalso
    have hpos : ∀ ω ∈ ((aux_sym_4778.aux_sym_250 σ.A').aux_decl_100 μ₂).supp, 0 < ((aux_sym_4778.aux_sym_250 σ.A').aux_decl_100 μ₂).w ω := fun ω _ =>
      mul_pos (one_div_pos.2 (by exact_mod_cast hA.card_pos))
        (mul_pos (one_div_pos.2 (by exact_mod_cast h_step_3820.card_pos)) (one_div_pos.2 (by exact_mod_cast h_step_9271.card_pos)))
    have aux_sym_3246 := aux_sym_4778.aux_mem_lem_325 (aux_sym_4778.aux_lem_20878 (aux_sym_4778.of_finset_lem_257 hA) h_step_51828) hpos aux_sym_6647
    obtain ⟨b, hb⟩ := h_step_3820
    obtain ⟨c₀, hc₀⟩ := h_step_9271
    obtain ⟨a₀, ha₀⟩ := hA
    have h_step_5195 : ∀ a ∈ σ.A', aux_sym_61 q a = h_step_44390 a := fun a ha => by
      have h : aux_sym_61 q a - h_step_44390 a = 0 :=
        (aux_sym_3246 (a, b, c₀) (show (a, b, c₀) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc₀⟩⟩)).1
      omega
    have h_step_43800 : ∀ c ∈ C, aux_sym_61 q c = h_step_13416 c := fun c hc => by
      have h : aux_sym_61 q c - h_step_13416 c = 0 :=
        (aux_sym_3246 (a₀, b, c) (show (a₀, b, c) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha₀, mem_product.2 ⟨hb, hc⟩⟩)).2
      omega
    simp only [AuxNs343.finsetDef_9, mem_filter] at hq
    rcases hq.2 with h | h
    · exact h fun a ha a' ha' hr => by
        rw [h_step_5195 a ha, h_step_5195 a' ha']
        exact eq_of_finset_lem_216 σ.A' σ.lam (aux_sym_61 q) hr
    · exact h fun c hc c' hc' hr => by
        rw [h_step_43800 c hc, h_step_43800 c' hc']
        exact eq_of_finset_lem_216 C σ.mu (aux_sym_61 q) hr
  · refine ⟨Δ, h_step_13416, hΔ, fun c _ c' _ h => eq_of_finset_lem_216 C σ.mu (aux_sym_61 q) h, ?_, ?_⟩
    · have e : (σ.aux_decl_3 B C).sumDef_7 (fun ω => |(aux_sym_61 q ω.2.2 : ℝ) - (h_step_13416 ω.2.2 : ℝ)|) =
          μ₂.sumDef_7 fun p => |((aux_sym_61 q p.2 - h_step_13416 p.2 : ℤ) : ℝ)| := by
        rw [h_step_25479]
        refine (aux_sym_4778.eq_of_sum_lem (aux_sym_4778.aux_sym_250 σ.A') μ₂ hsA fun p => |(aux_sym_61 q p.2 : ℝ) - (h_step_13416 p.2 : ℝ)|).trans ?_
        push_cast
        rfl
      have h_step_54353 : 0 ≤ (aux_sym_4778.aux_sym_250 σ.A').sumDef_7 fun a => |((aux_sym_61 q a - h_step_44390 a : ℤ) : ℝ)| :=
        aux_sym_4778.aux_le_lem_71 (aux_sym_4778.of_finset_lem_257 hA) fun _ => abs_nonneg _
      have h_step_5570 : (aux_sym_4778.aux_sym_250 σ.A').sumDef_7 (fun a => |((aux_sym_61 q a - h_step_44390 a : ℤ) : ℝ)|) +
          μ₂.sumDef_7 (fun p => |((aux_sym_61 q p.2 - h_step_13416 p.2 : ℤ) : ℝ)|) ≤ K₁ * Δ := aux_sym_4200
      rw [e]
      linarith
    · rw [h_step_25479]
      refine h_step_17527.trans (le_of_eq (aux_sym_4778.aux_eq_lem_12409 _ fun p hp => ?_))
      have hw : σ.aux_sym_4220 p.1 = σ.aux_sym_4220 p.2 := by simp only [aux_sym_4778.aux_decl_2, mem_filter] at hp; exact hp.2
      have hm : h_step_13416 p.1.2.2 = h_step_13416 p.2.2.2 :=
        eq_of_finset_lem_216 C σ.mu (aux_sym_61 q) (Quotient.exact (congrArg (fun w => w.2.2) hw))
      show (Δ : ℤ) ≤ |aux_sym_61 q p.1.2.2 - h_step_13416 p.1.2.2 - (aux_sym_61 q p.2.2.2 - h_step_13416 p.2.2.2)| ↔ _
      rw [hm, sub_sub_sub_cancel_right]

end AuxNs3019.AuxNs6261.AuxNs2861
