import Proofs.ArtinGalois.InterArtinGaloisNs2252

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem artin_galois_eq_lem_8682 : IsArtinGaloisEqPred1318 := by
  intro k l hF L Ω F _ _ _ _ _ _ t ht X b S M hM ι _ s Φ hs hΦ
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨r1, r2⟩ := l.rings L Ω F t ht X b S M hM
  obtain ⟨f1, -⟩ := hF L Ω F t ht ι s hs.1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs.1
  have hg : ∀ β, IsArtinGaloisNeZeroPred2 M s β ≠ 0 ∧ IsArtinGaloisNeZeroPred2 M s β ∈ Set.range s ∧ ∀ j, s j / IsArtinGaloisNeZeroPred2 M s β ∈ M.CoreArithmeticNs16 β := fun β => by
    refine Classical.epsilon_spec (p := fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.CoreArithmeticNs16 β) ?_
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => (IsArtinGaloisIffPred16 M β).valuation (s i))
      ⟨i₀, Finset.mem_univ _⟩
    have hp : 0 < (IsArtinGaloisIffPred16 M β).valuation (s i) :=
      lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))
    refine ⟨s i, (map_ne_zero _).1 hp.ne', ⟨i, rfl⟩, fun j => (hΦ _ (hs.2 j i) β).elim id fun h => ?_⟩
    have := ((r2 β).2.2.2 _ h).2.2.1
    rw [inv_inv] at this
    refine this (((IsArtinGaloisIffPred16 M β).valuation_le_one_iff _).1 ?_)
    rw [map_div₀]
    exact div_le_one_of_le₀ (hi j (Finset.mem_univ _)) zero_le'
  have core_arithmetic_eq_lem_15176 : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (IsArtinGaloisNeZeroPred2 M s β) = Finset.univ.sup fun e => M.v β.1 (s e) := fun β => by
    obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg β
    refine le_antisymm (hi ▸ Finset.le_sup (f := fun e => M.v β.1 (s e)) (Finset.mem_univ i))
      (Finset.sup_le fun e _ => ?_)
    have := (h2 e).2.1
    rwa [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero _).2 h0))] at this
  have ho : ∀ x : Place Ω F, x.nat_deg_exists_lem (IsArtinGaloisNeZeroPred2 M s (M.sp x)) = low s x := fun x => by
    obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg (M.sp x)
    obtain ⟨-, a1, ⟨j, hj, a2⟩, -⟩ := f1 x
    have a3 := (h2 j).1 x (M.core_arithmetic_iff_lem_880 x)
    have polynomial_rings_le_lem_1128 := a1 i
    rw [hi, x.matrix_linear_iff_lem_570 h0] at polynomial_rings_le_lem_1128
    rw [x.matrix_linear_iff_lem_570 (div_ne_zero hj h0), x.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 hj h0] at a3
    omega
  have hG : AbsStruct16 M (IsArtinGaloisNeZeroPred2 M s) := by
    refine ⟨fun β => (hg β).1, fun β => ?_, fun i P P' => (core_arithmetic_eq_lem_15176 ⟨i, P⟩).trans (core_arithmetic_eq_lem_15176 ⟨i, P'⟩).symm,
      (matrix_eq_of_mvpoly_poly_lem_14 Ω s).finite_support.subset fun x hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hg (S.matrix_linear_eq_lem_3368 β)).2.1
      exact hj ▸ (hg β).2.2 j
    · rw [Set.mem_setOf_eq, ho] at hx
      simpa [(f1 x).1] using hx
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, -⟩ := l.one L Ω F t ht X b S M hM _ hG
  refine ⟨hG, ?_, fun β => (hg β).2, fun i => ?_, fun x => ?_⟩
  · ext x
    rw [matrix_linear_le_lem_2040 x _ (M.core_arithmetic_iff_lem_880 x), ho, (f1 x).1]
  · obtain ⟨P⟩ := (hC.val_fld_5518 L (S.K i)).nonempty
    obtain ⟨e, he⟩ := (hg ⟨i, P⟩).2.1
    exact ⟨(l.deg L Ω F t ht X b S M hM _ hG).2.2 (s e) (fun β => (hg β).2.2 e) i
      (he ▸ (polynomial_rings_le_lem_1078 ⟨i, P⟩).2.2.1.symm), (polynomial_rings_le_lem_1078 ⟨i, P⟩).2.2.1.trans (core_arithmetic_eq_lem_15176 ⟨i, P⟩)⟩
  · obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg (M.sp x)
    refine le_antisymm (Finset.sup_le fun e _ => ?_)
      (hi ▸ Finset.le_sup (f := fun e => b.1 (x.val (s e / x.polynomial_rings_exists_lem_18 ^ low s x))) (Finset.mem_univ i))
    obtain ⟨a1, a2⟩ := ((r1 x).1 _).1 ((r1 x).2.2.2 _ (M.core_arithmetic_iff_lem_880 x) _ (h2 e)).1
    have a3 := (artin_galois_ne_zero_lem_326 hC x h0).2.1
    rw [ho] at a3
    rw [← div_mul_div_cancel₀ h0, x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 a1 (Or.inr a3.ge), map_mul]
    exact mul_le_of_le_one_left' a2

end Arithmetic2.Parshin.Inter
