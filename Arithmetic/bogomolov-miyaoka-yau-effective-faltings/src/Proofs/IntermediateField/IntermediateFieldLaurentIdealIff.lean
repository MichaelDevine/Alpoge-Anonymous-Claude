import Proofs.IntermediateField.IntermediateFieldLaurentFinrankEq2
import Proofs.IntermediateField.IntermediateFieldLaurentSubmodule

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field.AuxNs1082
open AuxNs3968 AuxNs3968.AuxNs204
open AuxNs5246 (AuxNs923)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem aux_iff_lem_455 (c : AuxNs66) (h : AuxNs923 g A) (hn : IsIntegrallyClosed A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) (f : K) : laurentAlgHomDef_5 j f ↔ f ∈ ι.range := by
  have inj : Function.Injective ι := fun a b e => Subtype.ext (by rw [← hι, ← hι, e])
  have := aux_lem_15 c h hn
  refine ⟨fun hf => ?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := aux_lem_30628 c h (e := 2 * g + 1) (by omega)
    obtain ⟨z, -, hz⟩ := eq_of_ideal_lem_104 (ι := ι) (I := ⊤) (y := f) fun p hp => by
      obtain ⟨P, hP⟩ := iff_of_ideal_lem_21 hK inj p
      have hA : ∀ a, ι a ∈ P := fun a => (hP _).2 ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, a, by simp⟩
      obtain ⟨x, hx, z, hz⟩ := (hP f).1 (hf P (fun a => ι.commutes a ▸ hA _) ⟨ι y, hA y, by rw [hι, hy]; omega⟩)
      exact ⟨x, hx, z, trivial, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨a, rfl⟩ P hk ⟨y, hy, ho⟩
    by_contra ha
    exact ho.not_ge ((iff_of_alg_hom_lem_41 c h hι hK P hk ha y).1 hy)

theorem AuxNs4207 : auxDef_4586 := by
  intro c _ _ s i k K _ _ _ _ g j A h hn ⟨hA, hj⟩
  let ι : A →ₐ[k] K := ((AlgEquiv.ofInjectiveField j).symm : j.range →ₐ[k] K).comp (Subalgebra.inclusion hA)
  have hι : ∀ a, j (ι a) = a := fun a =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply (Subalgebra.inclusion hA a))
  have h0 : ∀ a ≠ 0, ι a ≠ 0 := fun a a0 e => a0 (Subtype.ext (by rw [← hι, e, map_zero]; rfl))
  have hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a := fun f => by
    obtain ⟨b, hb, aux_sym_3389, ha⟩ := hj f
    exact ⟨⟨_, ha⟩, ⟨b, hb⟩, fun e => aux_sym_3389 (congrArg Subtype.val e), j.injective (by simp [hι, mul_comm])⟩
  obtain ⟨x, x0, hx⟩ := aux_lem_30628 c h (e := 2 * g) le_rfl
  obtain ⟨y, aux_sym_3129, hy⟩ := aux_lem_30628 c h (e := 2 * g + 1) (by omega)
  refine ⟨⟨⟨ι y, ?_⟩, fun φ hφ => ?_⟩, ⟨ι x * (ι y)⁻¹, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    have := alg_hom_lem_58 j a
    rw [ha, hι, hy] at this
    omega
  · have ht := aux_lem_18688 j hφ
    have := aux_lem_3407 c h hι hK ht
    exact ⟨ht, this, finrank_eventually_eq_lem c s i h hn hι hK ht⟩
  · rw [aux_eq_lem_16077 j (h0 x x0) (inv_ne_zero (h0 y aux_sym_3129)), aux_eq_lem_3735, hι, hι, hx, hy]
    omega
  · refine (congrArg (Algebra.adjoin k) (Set.ext fun z => ⟨?_, fun hz => ?_⟩)).trans (Algebra.adjoin_eq A)
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨a, rfl⟩ := (aux_iff_lem_455 c h hn hι hK f).1 hf
      exact (hι a).symm ▸ a.2
    · exact ⟨ι ⟨z, hz⟩, (aux_iff_lem_455 c h hn hι hK _).2 ⟨_, rfl⟩, hι _⟩

end aux_sym_5167.aux_sym_7962.Field.AuxNs1082
