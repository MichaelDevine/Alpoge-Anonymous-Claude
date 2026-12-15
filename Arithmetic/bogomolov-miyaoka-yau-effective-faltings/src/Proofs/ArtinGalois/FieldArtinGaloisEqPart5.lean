import Proofs.ArtinGalois.FieldFinrankNcardExists
import Proofs.ArtinGalois.FieldNcardAbsEq
import Proofs.ArtinGalois.FieldArtinGaloisIffPart2

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field

theorem artin_galois_eq_lem_6204 : IsArtinGaloisEqPred26 := by
  intro _ hc hp hs k K _ _ _ _ g j hg ⟨t, ht⟩
  obtain ⟨hr, hP⟩ := hp k K g j hg ⟨t, ht⟩
  obtain ⟨y, hy, h⟩ := hs k K g j hg ⟨t, ht⟩
  obtain ⟨matrix_linear_mem_lem_1702, hfd, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hg.2 y fun ⟨a, e⟩ => h.ne (e ▸ artin_galois_ne_zero_lem_178 j a)
  obtain ⟨-, hD, hF, hm, -⟩ := hc k K y matrix_linear_mem_lem_1702 hfd
  have off := artin_galois_iff_lem_352 hy h
  have mvpoly_poly_exists_lem_126 : ∀ f, ∃ c ≠ 0, IsArtinGaloisExistsPred56 j c ∧ IsArtinGaloisExistsPred56 j (c * f) := fun f => (hF f).imp fun c ⟨hc, h0, hi⟩ =>
    ⟨h0, (off _).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {y}))), (off _).2 hi⟩
  have neg : ∀ f, IsArtinGaloisExistsPred56 j f → ∃ i : ℕ, (j f).order = -i := fun f hf =>
    ⟨(-(j f).order).toNat, by have := matrix_linear_le_lem_548 hg hP hf; omega⟩
  refine ⟨⟨fun z hz => ?_, ?_⟩, artin_galois_prop_lem_1572 hr hy h inferInstance, mvpoly_poly_exists_lem_126⟩
  · obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    exact matrix_linear_le_lem_548 hg hP hf
  let S : AddSubmonoid ℕ :=
    { carrier := {i | ∃ f, IsArtinGaloisExistsPred56 j f ∧ f ≠ 0 ∧ (j f).order = -i}
      zero_mem' := ⟨1, (off _).2 isIntegral_one, one_ne_zero, by simp⟩
      add_mem' := fun ⟨f, hf, linear_recurrence_eq_lem_96, e⟩ ⟨f', hf', h_ne_zero_hyp_328, e'⟩ => ⟨_, (off _).2 (((off _).1 hf).mul ((off _).1 hf')),
        mul_ne_zero linear_recurrence_eq_lem_96 h_ne_zero_hyp_328, by rw [artin_galois_eq_lem_10218 j linear_recurrence_eq_lem_96 h_ne_zero_hyp_328, e, e']; omega⟩ }
  obtain ⟨c, c0, hc, hct⟩ := mvpoly_poly_exists_lem_126 t
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨a, ha⟩ := neg _ hct
  obtain ⟨d, hd⟩ := neg _ hy
  have ha' := artin_galois_eq_lem_10218 j c0 t0
  refine .trans (congrArg _ (Set.ext fun i => ?_)) (ncard_abs_eq_lem_8 S (a := a) (d := d) ⟨_, hct, mul_ne_zero c0 t0, ha⟩
    ⟨c, hc, c0, by omega⟩ (by omega) (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun m e => .trans (congrArg (· + g) ?_) e))
  · refine ⟨fun hi ⟨f, hf, _, e⟩ => hi _ ((hr _).2 ⟨f, hf, rfl⟩) e, fun hi z hz e => hi ?_⟩
    obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    rcases eq_or_ne f 0 with rfl | linear_recurrence_eq_lem_96
    · exact (show i = 0 by simpa using e) ▸ S.zero_mem
    · exact ⟨f, hf, linear_recurrence_eq_lem_96, e⟩
  have hO : {n : ℤ | ∃ v ∈ IsSubmoduleCoeffWittLtPred k y m, v ≠ 0 ∧ ((j : K →+ k⸨X⸩) v).order = n} =
      (fun i : ℕ => -(i : ℤ)) '' {i | i ∈ S ∧ i ≤ m * d} := by
    have : ∀ v (i : ℕ), (j v).order = -i → (v ∈ IsSubmoduleCoeffWittLtPred k y m ↔ IsArtinGaloisExistsPred56 j v ∧ i ≤ m * d) := fun v i e => by
      rw [hm, ← off]
      refine and_congr_right fun core_arithmetic_eq_lem_15176 => ?_
      rw [artin_galois_iff_lem_632 hP h core_arithmetic_eq_lem_15176, hd, e, mul_neg, neg_le_neg_iff]
      norm_cast
    ext n
    constructor
    · rintro ⟨v, core_arithmetic_eq_lem_15176, v0, rfl⟩
      obtain ⟨i, e⟩ := neg v ((off _).2 ((hm _ _).1 core_arithmetic_eq_lem_15176).1)
      exact ⟨i, ⟨⟨v, ((this v i e).1 core_arithmetic_eq_lem_15176).1, v0, e⟩, ((this v i e).1 core_arithmetic_eq_lem_15176).2⟩, e.symm⟩
    · rintro ⟨i, ⟨⟨v, core_arithmetic_eq_lem_15176, v0, e⟩, hi⟩, rfl⟩
      exact ⟨v, (this v i e).2 ⟨core_arithmetic_eq_lem_15176, hi⟩, v0, e⟩
  rw [(finrank_ncard_exists_of_submodule_inj_lem_2 (j : K →+ k⸨X⸩) j.injective (inj_coeff_eq_lem_2 j) _
    (hO ▸ ((Set.finite_Iic _).subset fun _ h => h.2).image _)).2, hO,
    Set.ncard_image_of_injective _ fun _ _ h => by simpa using h]

end Arithmetic2.MilnorWood.Field
