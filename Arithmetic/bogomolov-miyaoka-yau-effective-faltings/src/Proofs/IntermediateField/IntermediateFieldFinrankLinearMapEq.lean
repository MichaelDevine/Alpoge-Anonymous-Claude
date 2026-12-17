import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField Module
open scoped NNReal

namespace IntermediateFieldFinrankNs4

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_eq_lem_13777 {N : AuxNs345 L t} {b b' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b') :
    b.aux_sym_303 N = b'.aux_sym_303 N := by
  unfold aux_sym_3292.aux_sym_303
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def linearMapAlgHomDef_3 (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : AuxNs345 L t) : AuxNs345 L t :=
  ⟨N.1.map (γ : Ω →ₐ[L⟮t⟯] Ω), by
    have := N.2
    exact LinearEquiv.finiteDimensional (N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv⟩

theorem iff_of_alg_hom_lem_6 {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : AuxNs345 L t} {a : Ω} :
    a ∈ (linearMapAlgHomDef_3 γ N).1 ↔ ∃ x ∈ N.1, γ x = a := by
  simp [linearMapAlgHomDef_3, IntermediateField.mem_map]

theorem finrank_eq_of_alg_hom_lem (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : AuxNs345 L t) :
    finrank L⟮t⟯ (linearMapAlgHomDef_3 γ N).1 = finrank L⟮t⟯ N.1 :=
  ((N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv.finrank_eq).symm

theorem iff_of_alg_hom_lem_26 {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : AuxNs345 L t} {c c' b b' : aux_sym_3292 L t}
    (hc : c.AuxNs3684 γ b) (hc' : c'.AuxNs3684 γ b') :
    aux_sym_3292.aux_sym_7859 (linearMapAlgHomDef_3 γ N) c c' ↔ aux_sym_3292.aux_sym_7859 N b b' := by
  constructor
  · intro h x hx
    rw [hc x, hc' x]
    exact h _ (iff_of_alg_hom_lem_6.mpr ⟨x, hx, rfl⟩)
  · intro h a ha
    obtain ⟨x, hx, rfl⟩ := iff_of_alg_hom_lem_6.mp ha
    rw [← hc x, ← hc' x]
    exact h x hx

theorem eq_of_alg_hom_lem_164 {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : AuxNs345 L t} {c b : aux_sym_3292 L t} (hc : c.AuxNs3684 γ b) :
    c.aux_sym_303 (linearMapAlgHomDef_3 γ N) = b.aux_sym_303 N := by
  unfold aux_sym_3292.aux_sym_303
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    obtain ⟨x, hx, rfl⟩ := iff_of_alg_hom_lem_6.mp hw
    exact ⟨hs, x, hx, by rw [hc x]; exact hl⟩
  · rintro ⟨hs, x, hx, hl⟩
    exact ⟨hs, γ x, iff_of_alg_hom_lem_6.mpr ⟨x, hx, rfl⟩, by rw [← hc x]; exact hl⟩

theorem aux_lem_93 {N : AuxNs345 L t} {π : aux_sym_3292 L t → aux_sym_9762 L N.1} (hπ : auxDef_4526 N π)
    (hpos : ∀ b : aux_sym_3292 L t, 0 < b.aux_sym_303 N)
    (hfin : ∀ p : aux_sym_3292 L t → Prop, AuxNs1717 p →
      ∃ s : Finset (aux_sym_3292 L t), ∀ b, p b ∨ ∃ b' ∈ s, aux_sym_3292.aux_sym_7859 N b b')
    {φ : aux_sym_3292 L t → ℝ} (hN : ∀ b b', aux_sym_3292.aux_sym_7859 N b b' → φ b = φ b')
    (h0 : AuxNs1717 fun b => φ b = 0) :
    ∃ Φ : aux_sym_9762 L N.1 →₀ ℝ, ∀ b, φ b = Φ (π b) * b.aux_sym_303 N := by
  classical
  obtain ⟨hsurj, h_step_44515, -⟩ := hπ
  have hσ : ∀ P, π (Function.surjInv hsurj P) = P := Function.surjInv_eq hsurj
  obtain ⟨s, hs⟩ := hfin _ h0
  let f : aux_sym_9762 L N.1 → ℝ := fun P =>
    φ (Function.surjInv hsurj P) / (Function.surjInv hsurj P).aux_sym_303 N
  have hf : (Function.support f).Finite := by
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    rcases hs (Function.surjInv hsurj P) with h | ⟨b', hb', hS⟩
    · exact (Function.mem_support.mp hP (by simp [f, h])).elim
    · rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨b', hb', ((hσ P).symm.trans ((h_step_44515 _ _).mpr hS)).symm⟩
  refine ⟨Finsupp.ofSupportFinite f hf, fun b => ?_⟩
  have hS : aux_sym_3292.aux_sym_7859 N (Function.surjInv hsurj (π b)) b := (h_step_44515 _ _).mp (hσ _)
  rw [Finsupp.ofSupportFinite_coe]
  simp only [f]
  rw [hN _ _ hS, aux_eq_lem_13777 hS, div_mul_cancel₀ _ (hpos b).ne']

end IntermediateFieldFinrankNs4

theorem aux_lem_109 : auxDef_3166 := by
  intro _ _ hR hU h_step_21929 _ aux_sym_7634 _ h_step_5812 L Ω _ _ _ t hb γ φ ψ hφ hψ
  classical
  obtain ⟨⟨N, hN⟩, h0⟩ := hφ
  obtain ⟨-, π, hπ⟩ := hR L Ω t hb N
  obtain ⟨-, π', hπ'⟩ := hR L Ω t hb (IntermediateFieldFinrankNs4.linearMapAlgHomDef_3 γ N)
  obtain ⟨Φ, hΦ⟩ := IntermediateFieldFinrankNs4.aux_lem_93 hπ (fun b => (hU L Ω t hb N b).1) (aux_sym_7634 L Ω t hb N) hN h0
  have hsurj := hπ.1
  have h_step_44515 := hπ.2.1
  have h_step_14939 : ∀ b : aux_sym_3292 L t, ∃ c : aux_sym_3292 L t, c.AuxNs3684 γ b := by
    intro b
    obtain ⟨c, hc⟩ := h_step_21929 L Ω t hb γ.symm b
    exact ⟨c, fun a => by rw [hc (γ a), AlgEquiv.symm_apply_apply]⟩
  choose back h_step_2843 using h_step_14939
  let τ : aux_sym_9762 L N.1 → aux_sym_9762 L (IntermediateFieldFinrankNs4.linearMapAlgHomDef_3 γ N).1 := fun P =>
    π' (back (Function.surjInv hsurj P))
  have hτ : ∀ c b, c.AuxNs3684 γ b → π' c = τ (π b) := by
    intro c b hc
    apply (hπ'.2.1 _ _).mpr
    rw [IntermediateFieldFinrankNs4.iff_of_alg_hom_lem_26 hc (h_step_2843 _)]
    exact (h_step_44515 _ _).mp (Function.surjInv_eq hsurj _).symm
  have hτi : Function.Injective τ := by
    intro P Q h
    have h' := (IntermediateFieldFinrankNs4.iff_of_alg_hom_lem_26 (N := N) (h_step_2843 _) (h_step_2843 _)).mp ((hπ'.2.1 _ _).mp h)
    calc P = π (Function.surjInv hsurj P) := (Function.surjInv_eq hsurj P).symm
      _ = π (Function.surjInv hsurj Q) := (h_step_44515 _ _).mpr h'
      _ = Q := Function.surjInv_eq hsurj Q
  have h_step_26932 : ψ = fun c => (Φ.mapDomain τ) (π' c) * c.aux_sym_303 (IntermediateFieldFinrankNs4.linearMapAlgHomDef_3 γ N) := by
    funext c
    obtain ⟨b, hc⟩ := h_step_21929 L Ω t hb γ c
    rw [hψ c b hc, hΦ b, hτ c b hc, Finsupp.mapDomain_apply_of_injective hτi, IntermediateFieldFinrankNs4.eq_of_alg_hom_lem_164 hc]
  have h_step_29626 : φ = fun b => Φ (π b) * b.aux_sym_303 N := funext hΦ
  obtain ⟨hs1, hm1⟩ := h_step_5812 L Ω t hb _ π' hπ' (Φ.mapDomain τ)
  obtain ⟨-, aux_sym_3668⟩ := h_step_5812 L Ω t hb N π hπ Φ
  refine ⟨by rw [h_step_26932]; exact hs1, ?_⟩
  rw [h_step_26932, hm1, h_step_29626, aux_sym_3668, IntermediateFieldFinrankNs4.finrank_eq_of_alg_hom_lem,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

end aux_sym_5167.AuxNs6291
