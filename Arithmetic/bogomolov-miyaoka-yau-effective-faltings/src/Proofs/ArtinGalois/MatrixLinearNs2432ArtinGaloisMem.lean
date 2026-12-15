import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.MatrixLinearNs2432Sum328

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs2432

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem artin_galois_mem_of_galois_lem_8 {N N' : CoreArithmeticNs172 L t} (hN : N.1 ≤ N'.1) (hG : IsGalois L⟮t⟯ N'.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {c : Ω} (hc : c ∈ N.1) : σ c ∈ N'.1 := by
  have := hG
  have h := AlgEquiv.restrictNormal_commutes σ N'.1 ⟨c, hN hc⟩
  simp only [IntermediateField.algebraMap_apply] at h
  rw [← h]
  exact SetLike.coe_mem _

theorem artin_galois_eq_lem_9194 {N' : CoreArithmeticNs172 L t} (γ : Ω ≃ₐ[N'.1] Ω) {c : Ω} (hc : c ∈ N'.1) : γ c = c := by
  have h := γ.commutes ⟨c, hc⟩
  simpa using h

theorem artin_galois_eq_lem_10546 {N N' : CoreArithmeticNs172 L t} (σ : Ω ≃ₐ[L⟮t⟯] Ω) (hN : N.1 ≤ N'.1)
    (hσ : ∀ c ∈ N.1, σ c ∈ N'.1) {b b' : ArtinGaloisDefsNs6 L t} (h : ∀ c ∈ N'.1, b'.1 c = b.1 c) :
    IsMatrixLinearMemPred78 N σ b' = IsMatrixLinearMemPred78 N σ b := by
  have hu : b'.tensor_liouville_prop_lem_2 N = b.tensor_liouville_prop_lem_2 N := by
    unfold ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2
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
  unfold IsMatrixLinearMemPred78
  split_ifs with h₁ h₂ h₂
  · exact hu
  · exact absurd (hc.mp h₁) h₂
  · exact absurd (hc.mpr h₂) h₁
  · rfl

theorem artin_galois_prop_of_lin_indep_sum_lem {N N' : CoreArithmeticNs172 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0}
    {ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (h_step_hyp_38330 : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (h_le_hyp_13486 : LinearIndependent Ω (j ∘ e)) (hν : WittSubspaceNs60 N' ν e) (hν' : WittSubspaceNs60 N' ν' (j ∘ e))
    (γ : Ω ≃ₐ[N'.1] Ω) {b b' : ArtinGaloisDefsNs6 L t} (hm : b.ConvexMeasureNs1152 γ b') (x y : Fin r → Ω)
    (hp : (∑ i, x i • e i, ∑ i, y i • (j ∘ e) i) ∈ core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b') :
    (∑ i, γ (x i) • e i, ∑ i, γ (y i) • (j ∘ e) i) ∈ core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b := by
  have h_step_hyp_48690 : ∀ c ∈ N'.1, b'.1 c = b.1 c := fun c hc => by rw [hm c, artin_galois_eq_lem_9194 γ hc]
  have prop_fld_2334 := artin_galois_eq_lem_10546 σ hN hσ h_step_hyp_48690
  have h1 : ν b (∑ i, γ (x i) • e i) = ν b' (∑ i, x i • e i) := (hν γ b b' hm x).symm
  have h2 : ν' b (∑ i, γ (y i) • (j ∘ e) i) = ν' b' (∑ i, y i • (j ∘ e) i) := (hν' γ b b' hm y).symm
  simp only [core_arithmetic_eq_of_disjoint_lem, linear_recurrence_le_lem, Set.mem_union, Set.mem_ofPred_eq] at hp ⊢
  rw [h1, h2, ← prop_fld_2334]
  rcases hp with ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩ | ⟨-, -, hle⟩
  · left
    have hxg : x = g := matrix_linear_eq_of_lin_indep_sum_lem_8 he hx
    have hjs : j (∑ i, x i • e i) = ∑ i, σ (x i) • (j ∘ e) i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => h_step_hyp_38330 _ _
    have hyx : y = fun i => σ (x i) := matrix_linear_eq_of_lin_indep_sum_lem_8 h_le_hyp_13486 (hy.trans hjs)
    have h_step_hyp_16150 : ∀ i, x i ∈ N.1 := fun i => by rw [hxg]; exact hg i
    have hγx : ∀ i, γ (x i) = x i := fun i => artin_galois_eq_lem_9194 γ (hN (h_step_hyp_16150 i))
    have h_step_hyp_37332 : ∀ i, γ (y i) = y i := fun i => by
      rw [hyx]
      exact artin_galois_eq_lem_9194 γ (hσ _ (h_step_hyp_16150 i))
    simp only [hγx, h_step_hyp_37332]
    exact ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩
  · right
    exact ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), hle⟩

theorem artin_galois_prop_of_lin_indep_submodule_lem_2 {N N' : CoreArithmeticNs172 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0}
    {ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (h_step_hyp_38330 : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (h_le_hyp_13486 : LinearIndependent Ω (j ∘ e)) (hν : WittSubspaceNs60 N' ν e) (hν' : WittSubspaceNs60 N' ν' (j ∘ e))
    (h_mem_hyp_2074 : ∀ b, Submodule.span Ω (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b) = both Ω j e) :
    WittSubspaceNs60 N' (matrixLinearDef_206 N σ j ν ν' e) (sumDef_328 j e) := by
  have hsub : ∀ b, core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b ⊆ Submodule.span Ω (Set.range (sumDef_328 j e)) :=
    fun b p hp => by
      rw [submodule_eq_lem_268, ← h_mem_hyp_2074 b]
      exact Submodule.subset_span hp
  have hmem : ∀ b (a : Fin (r + r) → Ω),
      ∑ i, a i • sumDef_328 j e i ∈ Submodule.span Ω (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b) := fun b a => by
    rw [h_mem_hyp_2074 b, ← submodule_eq_lem_268]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have matrix_linear_mem_of_ideal_lem_42 : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : ArtinGaloisDefsNs6 L t), b.ConvexMeasureNs1152 γ b' → ∀ a : Fin (r + r) → Ω,
      ∑ i, a i • sumDef_328 j e i ∈ core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b' →
        ∑ i, γ (a i) • sumDef_328 j e i ∈ core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b := by
    intro γ b b' hm a ha
    rw [sum_eq_lem_2346] at ha ⊢
    exact artin_galois_prop_of_lin_indep_sum_lem hN hσ h_step_hyp_38330 he h_le_hyp_13486 hν hν' γ hm _ _ ha
  have hle : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : ArtinGaloisDefsNs6 L t), b.ConvexMeasureNs1152 γ b' → ∀ a : Fin (r + r) → Ω,
      matrixLinearDef_206 N σ j ν ν' e b (∑ i, γ (a i) • sumDef_328 j e i) ≤
        matrixLinearDef_206 N σ j ν ν' e b' (∑ i, a i • sumDef_328 j e i) :=
    fun γ b b' hm a => by
      have hb : ∀ x, b'.1 x = b.1 (γ x) := hm
      have hl := lin_indep_prop_lem_22 he h_le_hyp_13486
      have h3 := matrix_linear_mem_of_ideal_lem_42 γ b b' hm
      have h4 := hmem b' a
      have h5 := hsub b'
      have key := sum_le_of_lin_indep_submodule_lem (G := Ω ≃ₐ[N'.1] Ω) γ hb hl h5 h3 a h4
      exact key
  intro γ b b' hm a
  apply le_antisymm
  · have hm' : b'.ConvexMeasureNs1152 γ.symm b := fun x => by rw [hm, AlgEquiv.apply_symm_apply]
    have h := hle γ.symm b' b hm' fun i => γ (a i)
    have hs : ∑ i, γ.symm ((fun i => γ (a i)) i) • sumDef_328 j e i = ∑ i, a i • sumDef_328 j e i :=
      Finset.sum_congr rfl fun i _ => by simp only [AlgEquiv.symm_apply_apply]
    exact (congrArg (matrixLinearDef_206 N σ j ν ν' e b') hs.symm).trans_le h
  · exact hle γ b b' hm a

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs2432
