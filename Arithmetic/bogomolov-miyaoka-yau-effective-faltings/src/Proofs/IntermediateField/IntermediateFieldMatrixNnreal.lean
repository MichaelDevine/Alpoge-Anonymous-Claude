import Proofs.IntermediateField.IntermediateFieldValuationMatrix11

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem aux_sym_9107 : auxDef_8582 := by
  intro k l hF L Ω F _ _ _ _ _ _ t ht X b S M hM ι _ s Φ hs hΦ
  have hC := k.aux_sym_5632
  obtain ⟨r1, r2⟩ := l.rings L Ω F t ht X b S M hM
  obtain ⟨f1, -⟩ := hF L Ω F t ht ι s hs.1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs.1
  have hg : ∀ β, auxDef_1682 M s β ≠ 0 ∧ auxDef_1682 M s β ∈ Set.range s ∧ ∀ j, s j / auxDef_1682 M s β ∈ M.AuxStruct4 β := fun β => by
    refine Classical.epsilon_spec (p := fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.AuxStruct4 β) ?_
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => (auxDef_2326 M β).valuation (s i))
      ⟨i₀, Finset.mem_univ _⟩
    have hp : 0 < (auxDef_2326 M β).valuation (s i) :=
      lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))
    refine ⟨s i, (map_ne_zero _).1 hp.ne', ⟨i, rfl⟩, fun j => (hΦ _ (hs.2 j i) β).elim id fun h => ?_⟩
    have := ((r2 β).2.2.2 _ h).2.2.1
    rw [inv_inv] at this
    refine this (((auxDef_2326 M β).valuation_le_one_iff _).1 ?_)
    rw [map_div₀]
    exact div_le_one_of_le₀ (hi j (Finset.mem_univ _)) zero_le'
  have aux_sym_6589 : ∀ β : S.aux_sym_10325, M.v β.1 (auxDef_1682 M s β) = Finset.univ.sup fun e => M.v β.1 (s e) := fun β => by
    obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg β
    refine le_antisymm (hi ▸ Finset.le_sup (f := fun e => M.v β.1 (s e)) (Finset.mem_univ i))
      (Finset.sup_le fun e _ => ?_)
    have := (h2 e).2.1
    rwa [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero _).2 h0))] at this
  have ho : ∀ x : aux_sym_9762 Ω F, x.aux_sym_61 (auxDef_1682 M s (M.sp x)) = low s x := fun x => by
    obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg (M.sp x)
    obtain ⟨-, a1, ⟨j, hj, a2⟩, -⟩ := f1 x
    have a3 := (h2 j).1 x (M.aux_sym_9276 x)
    have aux_sym_6438 := a1 i
    rw [hi, x.aux_iff_lem_967 h0] at aux_sym_6438
    rw [x.aux_iff_lem_967 (div_ne_zero hj h0), x.aux_eq_lem_10546 hC.aux_sym_7194 hj h0] at a3
    omega
  have hG : AuxStruct59 M (auxDef_1682 M s) := by
    refine ⟨fun β => (hg β).1, fun β => ?_, fun i P P' => (aux_sym_6589 ⟨i, P⟩).trans (aux_sym_6589 ⟨i, P'⟩).symm,
      (aux_sym_6598 Ω s).finite_support.subset fun x hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hg (S.aux_sym_2786 β)).2.1
      exact hj ▸ (hg β).2.2 j
    · rw [Set.mem_setOf_eq, ho] at hx
      simpa [(f1 x).1] using hx
  obtain ⟨aux_sym_9003, aux_sym_6212, -⟩ := l.one L Ω F t ht X b S M hM _ hG
  refine ⟨hG, ?_, fun β => (hg β).2, fun i => ?_, fun x => ?_⟩
  · ext x
    rw [aux_sym_9003 x _ (M.aux_sym_9276 x), ho, (f1 x).1]
  · obtain ⟨P⟩ := (hC.fld_2430 L (S.K i)).nonempty
    obtain ⟨e, he⟩ := (hg ⟨i, P⟩).2.1
    exact ⟨(l.deg L Ω F t ht X b S M hM _ hG).2.2 (s e) (fun β => (hg β).2.2 e) i
      (he ▸ (aux_sym_6212 ⟨i, P⟩).2.2.1.symm), (aux_sym_6212 ⟨i, P⟩).2.2.1.trans (aux_sym_6589 ⟨i, P⟩)⟩
  · obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg (M.sp x)
    refine le_antisymm (Finset.sup_le fun e _ => ?_)
      (hi ▸ Finset.le_sup (f := fun e => b.1 (x.val (s e / x.aux_sym_350 ^ low s x))) (Finset.mem_univ i))
    obtain ⟨a1, a2⟩ := ((r1 x).1 _).1 ((r1 x).2.2.2 _ (M.aux_sym_9276 x) _ (h2 e)).1
    have a3 := (aux_ne_zero_lem_462 hC x h0).2.1
    rw [ho] at a3
    rw [← div_mul_div_cancel₀ h0, x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 a1 (Or.inr a3.ge), map_mul]
    exact mul_le_of_le_one_left' a2

end aux_sym_5167.AuxNs6225.Inter
