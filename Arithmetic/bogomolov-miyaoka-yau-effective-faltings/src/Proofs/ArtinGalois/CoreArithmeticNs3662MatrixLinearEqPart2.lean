import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField Module
open scoped NNReal

namespace ArtinGaloisNs1594

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem matrix_linear_eq_lem_11656 {N : CoreArithmeticNs172 L t} {b b' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') :
    b.tensor_liouville_prop_lem_2 N = b'.tensor_liouville_prop_lem_2 N := by
  unfold ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def artinGaloisDef_270 (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : CoreArithmeticNs172 L t) : CoreArithmeticNs172 L t :=
  ⟨N.1.map (γ : Ω →ₐ[L⟮t⟯] Ω), by
    have := N.2
    exact LinearEquiv.finiteDimensional (N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv⟩

theorem artin_galois_iff_lem_96 {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : CoreArithmeticNs172 L t} {a : Ω} :
    a ∈ (artinGaloisDef_270 γ N).1 ↔ ∃ x ∈ N.1, γ x = a := by
  simp [artinGaloisDef_270, IntermediateField.mem_map]

theorem finrank_eq_lem_14 (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : CoreArithmeticNs172 L t) :
    finrank L⟮t⟯ (artinGaloisDef_270 γ N).1 = finrank L⟮t⟯ N.1 :=
  ((N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv.finrank_eq).symm

theorem artin_galois_iff_lem_506 {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : CoreArithmeticNs172 L t} {c c' b b' : ArtinGaloisDefsNs6 L t}
    (hc : c.ConvexMeasureNs1152 γ b) (hc' : c'.ConvexMeasureNs1152 γ b') :
    ArtinGaloisDefsNs6.CombinatoricsGraphNs772 (artinGaloisDef_270 γ N) c c' ↔ ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' := by
  constructor
  · intro h x hx
    rw [hc x, hc' x]
    exact h _ (artin_galois_iff_lem_96.mpr ⟨x, hx, rfl⟩)
  · intro h a ha
    obtain ⟨x, hx, rfl⟩ := artin_galois_iff_lem_96.mp ha
    rw [← hc x, ← hc' x]
    exact h x hx

theorem artin_galois_eq_lem_5436 {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : CoreArithmeticNs172 L t} {c b : ArtinGaloisDefsNs6 L t} (hc : c.ConvexMeasureNs1152 γ b) :
    c.tensor_liouville_prop_lem_2 (artinGaloisDef_270 γ N) = b.tensor_liouville_prop_lem_2 N := by
  unfold ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    obtain ⟨x, hx, rfl⟩ := artin_galois_iff_lem_96.mp hw
    exact ⟨hs, x, hx, by rw [hc x]; exact hl⟩
  · rintro ⟨hs, x, hx, hl⟩
    exact ⟨hs, γ x, artin_galois_iff_lem_96.mpr ⟨x, hx, rfl⟩, by rw [← hc x]; exact hl⟩

theorem core_arithmetic_exists_of_abs_lem {N : CoreArithmeticNs172 L t} {π : ArtinGaloisDefsNs6 L t → Place L N.1} (hπ : IsArtinGaloisPropPred56 N π)
    (hpos : ∀ b : ArtinGaloisDefsNs6 L t, 0 < b.tensor_liouville_prop_lem_2 N)
    (hfin : ∀ p : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p →
      ∃ s : Finset (ArtinGaloisDefsNs6 L t), ∀ b, p b ∨ ∃ b' ∈ s, ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b')
    {φ : ArtinGaloisDefsNs6 L t → ℝ} (hN : ∀ b b', ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' → φ b = φ b')
    (h0 : WittSubspaceNs266 fun b => φ b = 0) :
    ∃ Φ : Place L N.1 →₀ ℝ, ∀ b, φ b = Φ (π b) * b.tensor_liouville_prop_lem_2 N := by
  classical
  obtain ⟨hsurj, h_step_hyp_50286, -⟩ := hπ
  have hσ : ∀ P, π (Function.surjInv hsurj P) = P := Function.surjInv_eq hsurj
  obtain ⟨s, hs⟩ := hfin _ h0
  let f : Place L N.1 → ℝ := fun P =>
    φ (Function.surjInv hsurj P) / (Function.surjInv hsurj P).tensor_liouville_prop_lem_2 N
  have hf : (Function.support f).Finite := by
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    rcases hs (Function.surjInv hsurj P) with h | ⟨b', hb', hS⟩
    · exact (Function.mem_support.mp hP (by simp [f, h])).elim
    · rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨b', hb', ((hσ P).symm.trans ((h_step_hyp_50286 _ _).mpr hS)).symm⟩
  refine ⟨Finsupp.ofSupportFinite f hf, fun b => ?_⟩
  have hS : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N (Function.surjInv hsurj (π b)) b := (h_step_hyp_50286 _ _).mp (hσ _)
  rw [Finsupp.ofSupportFinite_coe]
  simp only [f]
  rw [hN _ _ hS, matrix_linear_eq_lem_11656 hS, div_mul_cancel₀ _ (hpos b).ne']

end ArtinGaloisNs1594

theorem artin_galois_eq_lem_20 : IsArtinGaloisEqPred498 := by
  intro _ _ hR hU h_step_hyp_24776 _ cardDef_78 _ h_step_hyp_6654 L Ω _ _ _ t hb γ φ ψ hφ hψ
  classical
  obtain ⟨⟨N, hN⟩, h0⟩ := hφ
  obtain ⟨-, π, hπ⟩ := hR L Ω t hb N
  obtain ⟨-, π', hπ'⟩ := hR L Ω t hb (ArtinGaloisNs1594.artinGaloisDef_270 γ N)
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisNs1594.core_arithmetic_exists_of_abs_lem hπ (fun b => (hU L Ω t hb N b).1) (cardDef_78 L Ω t hb N) hN h0
  have hsurj := hπ.1
  have h_step_hyp_50286 := hπ.2.1
  have h_step_hyp_16948 : ∀ b : ArtinGaloisDefsNs6 L t, ∃ c : ArtinGaloisDefsNs6 L t, c.ConvexMeasureNs1152 γ b := by
    intro b
    obtain ⟨c, hc⟩ := h_step_hyp_24776 L Ω t hb γ.symm b
    exact ⟨c, fun a => by rw [hc (γ a), AlgEquiv.symm_apply_apply]⟩
  choose back h_le_hyp_774 using h_step_hyp_16948
  let τ : Place L N.1 → Place L (ArtinGaloisNs1594.artinGaloisDef_270 γ N).1 := fun P =>
    π' (back (Function.surjInv hsurj P))
  have hτ : ∀ c b, c.ConvexMeasureNs1152 γ b → π' c = τ (π b) := by
    intro c b hc
    apply (hπ'.2.1 _ _).mpr
    rw [ArtinGaloisNs1594.artin_galois_iff_lem_506 hc (h_le_hyp_774 _)]
    exact (h_step_hyp_50286 _ _).mp (Function.surjInv_eq hsurj _).symm
  have hτi : Function.Injective τ := by
    intro P Q h
    have h' := (ArtinGaloisNs1594.artin_galois_iff_lem_506 (N := N) (h_le_hyp_774 _) (h_le_hyp_774 _)).mp ((hπ'.2.1 _ _).mp h)
    calc P = π (Function.surjInv hsurj P) := (Function.surjInv_eq hsurj P).symm
      _ = π (Function.surjInv hsurj Q) := (h_step_hyp_50286 _ _).mpr h'
      _ = Q := Function.surjInv_eq hsurj Q
  have h_step_hyp_30514 : ψ = fun c => (Φ.mapDomain τ) (π' c) * c.tensor_liouville_prop_lem_2 (ArtinGaloisNs1594.artinGaloisDef_270 γ N) := by
    funext c
    obtain ⟨b, hc⟩ := h_step_hyp_24776 L Ω t hb γ c
    rw [hψ c b hc, hΦ b, hτ c b hc, Finsupp.mapDomain_apply_of_injective hτi, ArtinGaloisNs1594.artin_galois_eq_lem_5436 hc]
  have h_step_hyp_33638 : φ = fun b => Φ (π b) * b.tensor_liouville_prop_lem_2 N := funext hΦ
  obtain ⟨hs1, hm1⟩ := h_step_hyp_6654 L Ω t hb _ π' hπ' (Φ.mapDomain τ)
  obtain ⟨-, matrix_linear_eq_zero_lem_508⟩ := h_step_hyp_6654 L Ω t hb N π hπ Φ
  refine ⟨by rw [h_step_hyp_30514]; exact hs1, ?_⟩
  rw [h_step_hyp_30514, hm1, h_step_hyp_33638, matrix_linear_eq_zero_lem_508, ArtinGaloisNs1594.finrank_eq_lem_14,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

end Arithmetic2.CoreArithmeticNs3662
