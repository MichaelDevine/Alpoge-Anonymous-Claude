import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Valuation.ValuationFinrankSubmodule2

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.AuxNs5801

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem mem_of_galois_alg_hom_lem {N N' : AuxNs345 L t} (hN : N.1 ≤ N'.1) (hG : IsGalois L⟮t⟯ N'.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {c : Ω} (hc : c ∈ N.1) : σ c ∈ N'.1 := by
  have := hG
  have h := AlgEquiv.restrictNormal_commutes σ N'.1 ⟨c, hN hc⟩
  simp only [IntermediateField.algebraMap_apply] at h
  rw [← h]
  exact SetLike.coe_mem _

theorem eq_of_alg_hom_lem_264 {N' : AuxNs345 L t} (γ : Ω ≃ₐ[N'.1] Ω) {c : Ω} (hc : c ∈ N'.1) : γ c = c := by
  have h := γ.commutes ⟨c, hc⟩
  simpa using h

theorem eq_of_alg_hom_lem_297 {N N' : AuxNs345 L t} (σ : Ω ≃ₐ[L⟮t⟯] Ω) (hN : N.1 ≤ N'.1)
    (hσ : ∀ c ∈ N.1, σ c ∈ N'.1) {b b' : aux_sym_3292 L t} (h : ∀ c ∈ N'.1, b'.1 c = b.1 c) :
    auxDef_11864 N σ b' = auxDef_11864 N σ b := by
  have hu : b'.aux_sym_303 N = b.aux_sym_303 N := by
    unfold aux_sym_3292.aux_sym_303
    congr 1
    ext s
    constructor <;> rintro ⟨hs, w, hw, hl⟩ <;> refine ⟨hs, w, hw, ?_⟩
    · rwa [h w (hN hw)] at hl
    · rwa [h w (hN hw)]
  have hc : (∀ c ∈ N.1, b'.1 (σ c) = b'.1 c) ↔ ∀ c ∈ N.1, b.1 (σ c) = b.1 c := by
    constructor <;> intro H c hc
    · rw [← h _ (hσ c hc), ← h _ (hN hc)]
      exact H c hc
    · rw [h _ (hσ c hc), h _ (hN hc)]
      exact H c hc
  unfold auxDef_11864
  split_ifs with h₁ h₂ h₂
  · exact hu
  · exact absurd (hc.mp h₁) h₂
  · exact absurd (hc.mpr h₂) h₁
  · rfl

theorem sum_mem_of_lin_indep_alg_hom_lem {N N' : AuxNs345 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : aux_sym_3292 L t → V → ℝ≥0}
    {ν' : aux_sym_3292 L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (h_step_33848 : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (h_step_48618 : LinearIndependent Ω (j ∘ e)) (hν : aux_sym_309 N' ν e) (hν' : aux_sym_309 N' ν' (j ∘ e))
    (γ : Ω ≃ₐ[N'.1] Ω) {b b' : aux_sym_3292 L t} (hm : b.AuxNs3684 γ b') (x y : Fin r → Ω)
    (hp : (∑ i, x i • e i, ∑ i, y i • (j ∘ e) i) ∈ aux_decl_353 N σ j ν ν' e b') :
    (∑ i, γ (x i) • e i, ∑ i, γ (y i) • (j ∘ e) i) ∈ aux_decl_353 N σ j ν ν' e b := by
  have h_step_43093 : ∀ c ∈ N'.1, b'.1 c = b.1 c := fun c hc => by rw [hm c, eq_of_alg_hom_lem_264 γ hc]
  have aux_sym_10702 := eq_of_alg_hom_lem_297 σ hN hσ h_step_43093
  have h1 : ν b (∑ i, γ (x i) • e i) = ν b' (∑ i, x i • e i) := (hν γ b b' hm x).symm
  have h2 : ν' b (∑ i, γ (y i) • (j ∘ e) i) = ν' b' (∑ i, y i • (j ∘ e) i) := (hν' γ b b' hm y).symm
  simp only [aux_decl_353, aux_sym_138, Set.mem_union, Set.mem_ofPred_eq] at hp ⊢
  rw [h1, h2, ← aux_sym_10702]
  rcases hp with ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩ | ⟨-, -, hle⟩
  · left
    have hxg : x = g := eq_of_sum_lem_24 he hx
    have hjs : j (∑ i, x i • e i) = ∑ i, σ (x i) • (j ∘ e) i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => h_step_33848 _ _
    have hyx : y = fun i => σ (x i) := eq_of_sum_lem_24 h_step_48618 (hy.trans hjs)
    have h_step_14239 : ∀ i, x i ∈ N.1 := fun i => by rw [hxg]; exact hg i
    have hγx : ∀ i, γ (x i) = x i := fun i => eq_of_alg_hom_lem_264 γ (hN (h_step_14239 i))
    have h_step_32959 : ∀ i, γ (y i) = y i := fun i => by
      rw [hyx]
      exact eq_of_alg_hom_lem_264 γ (hσ _ (h_step_14239 i))
    simp only [hγx, h_step_32959]
    exact ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩
  · right
    exact ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), hle⟩

theorem of_submodule_lin_indep_lem_3 {N N' : AuxNs345 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : aux_sym_3292 L t → V → ℝ≥0}
    {ν' : aux_sym_3292 L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (h_step_33848 : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (h_step_48618 : LinearIndependent Ω (j ∘ e)) (hν : aux_sym_309 N' ν e) (hν' : aux_sym_309 N' ν' (j ∘ e))
    (h_step_26873 : ∀ b, Submodule.span Ω (aux_decl_353 N σ j ν ν' e b) = both Ω j e) :
    aux_sym_309 N' (aux_sym_1470 N σ j ν ν' e) (auxDef_7006 j e) := by
  have hsub : ∀ b, aux_decl_353 N σ j ν ν' e b ⊆ Submodule.span Ω (Set.range (auxDef_7006 j e)) :=
    fun b p hp => by
      rw [submodule_eq_lem_37, ← h_step_26873 b]
      exact Submodule.subset_span hp
  have hmem : ∀ b (a : Fin (r + r) → Ω),
      ∑ i, a i • auxDef_7006 j e i ∈ Submodule.span Ω (aux_decl_353 N σ j ν ν' e b) := fun b a => by
    rw [h_step_26873 b, ← submodule_eq_lem_37]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have aux_sym_4717 : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : aux_sym_3292 L t), b.AuxNs3684 γ b' → ∀ a : Fin (r + r) → Ω,
      ∑ i, a i • auxDef_7006 j e i ∈ aux_decl_353 N σ j ν ν' e b' →
        ∑ i, γ (a i) • auxDef_7006 j e i ∈ aux_decl_353 N σ j ν ν' e b := by
    intro γ b b' hm a ha
    rw [sum_lem_242] at ha ⊢
    exact sum_mem_of_lin_indep_alg_hom_lem hN hσ h_step_33848 he h_step_48618 hν hν' γ hm _ _ ha
  have hle : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : aux_sym_3292 L t), b.AuxNs3684 γ b' → ∀ a : Fin (r + r) → Ω,
      aux_sym_1470 N σ j ν ν' e b (∑ i, γ (a i) • auxDef_7006 j e i) ≤
        aux_sym_1470 N σ j ν ν' e b' (∑ i, a i • auxDef_7006 j e i) :=
    fun γ b b' hm a => by
      have hb : ∀ x, b'.1 x = b.1 (γ x) := hm
      have hl := lin_indep_lem_12 he h_step_48618
      have h3 := aux_sym_4717 γ b b' hm
      have h4 := hmem b' a
      have h5 := hsub b'
      have key := sum_le_of_valuation_submodule_lem (G := Ω ≃ₐ[N'.1] Ω) γ hb hl h5 h3 a h4
      exact key
  intro γ b b' hm a
  apply le_antisymm
  · have hm' : b'.AuxNs3684 γ.symm b := fun x => by rw [hm, AlgEquiv.apply_symm_apply]
    have h := hle γ.symm b' b hm' fun i => γ (a i)
    have hs : ∑ i, γ.symm ((fun i => γ (a i)) i) • auxDef_7006 j e i = ∑ i, a i • auxDef_7006 j e i :=
      Finset.sum_congr rfl fun i _ => by simp only [AlgEquiv.symm_apply_apply]
    exact (congrArg (aux_sym_1470 N σ j ν ν' e b') hs.symm).trans_le h
  · exact hle γ b b' hm a

end aux_sym_5167.AuxNs6291.Pair.AuxNs5801
