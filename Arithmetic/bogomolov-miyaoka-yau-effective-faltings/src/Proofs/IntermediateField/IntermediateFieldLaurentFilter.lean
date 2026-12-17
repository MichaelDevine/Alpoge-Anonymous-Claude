import Proofs.IntermediateField.IntermediateFieldLaurentFinrankNeZero
import Proofs.IntermediateField.IntermediateFieldLaurentEventuallyEq
import Proofs.IntermediateField.IntermediateFieldLaurentRingHomIff

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field

theorem aux_lem_19860 : auxDef_422 := by
  intro _ hc hp hs k K _ _ _ _ g j hg ⟨t, ht⟩
  obtain ⟨hr, hP⟩ := hp k K g j hg ⟨t, ht⟩
  obtain ⟨y, hy, h⟩ := hs k K g j hg ⟨t, ht⟩
  obtain ⟨aux_sym_6778, hfd, aux_sym_398⟩ := hg.2 y fun ⟨a, e⟩ => h.ne (e ▸ alg_hom_lem_58 j a)
  obtain ⟨-, hD, hF, hm, -⟩ := hc k K y aux_sym_6778 hfd
  have off := aux_iff_lem_900 hy h
  have aux_sym_4111 : ∀ f, ∃ c ≠ 0, laurentAlgHomDef_5 j c ∧ laurentAlgHomDef_5 j (c * f) := fun f => (hF f).imp fun c ⟨hc, h0, hi⟩ =>
    ⟨h0, (off _).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {y}))), (off _).2 hi⟩
  have neg : ∀ f, laurentAlgHomDef_5 j f → ∃ i : ℕ, (j f).order = -i := fun f hf =>
    ⟨(-(j f).order).toNat, by have := aux_le_lem_2253 hg hP hf; omega⟩
  refine ⟨⟨fun z hz => ?_, ?_⟩, aux_lem_16097 hr hy h inferInstance, aux_sym_4111⟩
  · obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    exact aux_le_lem_2253 hg hP hf
  let S : AddSubmonoid ℕ :=
    { carrier := {i | ∃ f, laurentAlgHomDef_5 j f ∧ f ≠ 0 ∧ (j f).order = -i}
      zero_mem' := ⟨1, (off _).2 isIntegral_one, one_ne_zero, by simp⟩
      add_mem' := fun ⟨f, hf, aux_sym_1305, e⟩ ⟨f', hf', h_step_9921, e'⟩ => ⟨_, (off _).2 (((off _).1 hf).mul ((off _).1 hf')),
        mul_ne_zero aux_sym_1305 h_step_9921, by rw [aux_eq_lem_16077 j aux_sym_1305 h_step_9921, e, e']; omega⟩ }
  obtain ⟨c, c0, hc, hct⟩ := aux_sym_4111 t
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨a, ha⟩ := neg _ hct
  obtain ⟨d, hd⟩ := neg _ hy
  have ha' := aux_eq_lem_16077 j c0 t0
  refine .trans (congrArg _ (Set.ext fun i => ?_)) (eq_of_eventually_filter_lem_19 S (a := a) (d := d) ⟨_, hct, mul_ne_zero c0 t0, ha⟩
    ⟨c, hc, c0, by omega⟩ (by omega) (aux_sym_398.mono fun m e => .trans (congrArg (· + g) ?_) e))
  · refine ⟨fun hi ⟨f, hf, _, e⟩ => hi _ ((hr _).2 ⟨f, hf, rfl⟩) e, fun hi z hz e => hi ?_⟩
    obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    rcases eq_or_ne f 0 with rfl | aux_sym_1305
    · exact (show i = 0 by simpa using e) ▸ S.zero_mem
    · exact ⟨f, hf, aux_sym_1305, e⟩
  have hO : {n : ℤ | ∃ v ∈ aux_sym_1962 k y m, v ≠ 0 ∧ ((j : K →+ k⸨X⸩) v).order = n} =
      (fun i : ℕ => -(i : ℤ)) '' {i | i ∈ S ∧ i ≤ m * d} := by
    have : ∀ v (i : ℕ), (j v).order = -i → (v ∈ aux_sym_1962 k y m ↔ laurentAlgHomDef_5 j v ∧ i ≤ m * d) := fun v i e => by
      rw [hm, ← off]
      refine and_congr_right fun aux_sym_6589 => ?_
      rw [iff_of_alg_hom_lem_32 hP h aux_sym_6589, hd, e, mul_neg, neg_le_neg_iff]
      norm_cast
    ext n
    constructor
    · rintro ⟨v, aux_sym_6589, v0, rfl⟩
      obtain ⟨i, e⟩ := neg v ((off _).2 ((hm _ _).1 aux_sym_6589).1)
      exact ⟨i, ⟨⟨v, ((this v i e).1 aux_sym_6589).1, v0, e⟩, ((this v i e).1 aux_sym_6589).2⟩, e.symm⟩
    · rintro ⟨i, ⟨⟨v, aux_sym_6589, v0, e⟩, hi⟩, rfl⟩
      exact ⟨v, (this v i e).2 ⟨aux_sym_6589, hi⟩, v0, e⟩
  rw [(finrank_ne_zero_of_laurent_submodule_lem_2 (j : K →+ k⸨X⸩) j.injective (aux_eq_lem_1433 j) _
    (hO ▸ ((Set.finite_Iic _).subset fun _ h => h.2).image _)).2, hO,
    Set.ncard_image_of_injective _ fun _ _ h => by simpa using h]

end aux_sym_5167.aux_sym_7962.Field
