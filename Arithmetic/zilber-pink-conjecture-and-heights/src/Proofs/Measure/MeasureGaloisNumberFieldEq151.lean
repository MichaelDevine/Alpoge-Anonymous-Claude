module
public import Proofs.Measure.MeasureGaloisNumberField336
public import Proofs.Measure.MeasureGaloisNumberField324

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_of_alg_hom_nnreal_lem_15 {w : AuxNs1686 L} {aux_sym_7801 : AuxStruct286} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ]
    {aux_sym_744 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.AuxNs4423 aux_sym_7801 σ κ aux_sym_744 β c) {N₁ N₂ : κ → ℕ} (h₁ : U.aux_sym_7570 N₁)
    (h₂ : U.aux_sym_7570 N₂) {X₁ : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N₁ α)} {X₂ : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N₂ α)} (hN : N₁ = N₂)
    (hX : HEq X₁ X₂) : U.aux_sym_10815 N₁ h₁ X₁ = U.aux_sym_10815 N₂ h₂ X₂ := by
  subst hN
  cases hX
  rfl

theorem aux_eq_lem_12876 (w : AuxNs1686 L) {n n' : ℕ} (e : n = n') (X : aux_sym_1797 → aux_sym_8728 w.D n)
    (h : (aux_sym_1797 → aux_sym_8728 w.D n) = (aux_sym_1797 → aux_sym_8728 w.D n')) : w.algHomDef_175 1 (cast h X) = w.algHomDef_175 1 X := by
  subst e
  rfl

theorem eq_of_finset_lem_399 {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∈ S) :
    finsetDef_419 S N N' α = N' α := by
  simp [finsetDef_419, h]

theorem eq_of_finset_lem_176 {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∉ S) :
    finsetDef_419 S N N' α = N α := by
  simp [finsetDef_419, h]

theorem of_finset_lem_167 (w : AuxNs1686 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (Y' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N' α)) {α : κ} (h : α ∈ S) :
    HEq (finsetDef_300 w S Y Y' α) (Y' α) := by
  unfold finsetDef_300
  split
  · exact cast_heq _ _
  · contradiction

theorem of_finset_lem_338 (w : AuxNs1686 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (Y' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N' α)) {α : κ} (h : α ∉ S) :
    HEq (finsetDef_300 w S Y Y' α) (Y α) := by
  unfold finsetDef_300
  split
  · contradiction
  · exact cast_heq _ _

theorem eq_of_finset_lem_285 (w : AuxNs1686 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (Y' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N' α)) {α : κ} (h : α ∈ S) :
    w.algHomDef_175 1 (finsetDef_300 w S Y Y' α) = w.algHomDef_175 1 (Y' α) := by
  unfold finsetDef_300
  split
  · exact aux_eq_lem_12876 w (eq_of_finset_lem_399 h).symm _ _
  · contradiction

theorem eq_of_finset_lem_407 (w : AuxNs1686 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (Y' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N' α)) {α : κ} (h : α ∉ S) :
    w.algHomDef_175 1 (finsetDef_300 w S Y Y' α) = w.algHomDef_175 1 (Y α) := by
  unfold finsetDef_300
  split
  · contradiction
  · exact aux_eq_lem_12876 w (eq_of_finset_lem_176 h).symm _ _

theorem number_field_alg_hom_eq_zero_lem (hH : expNnrealDef_4 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : ∀ α, K.logCardDef_6 (N α)) (hN' : ∀ α, K.logCardDef_6 (N' α))
      (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (Y' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N' α)) (aux_sym_6166 : κ → ℕ) [∀ α, NeZero (aux_sym_6166 α)]
      (Z : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_6166 α)), (∀ α, K.logCardDef_6 (aux_sym_6166 α)) → (∀ α, aux_sym_6166 α * K.Γ ≤ 2 * N α) →
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S → AuxNs2909 (fun o => ((fun α => finsetDef_300 w S Y Y' α o), Z α₀ o))) →
      (∀ S : Finset κ, AuxNs2909 (fun o α => finsetDef_300 w S Y Y' α o)) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      (∀ α, aux_sym_297 (fun o => w.algHomDef_175 1 (Y' α) o ≠ w.algHomDef_175 1 (Y α) o + m * w.algHomDef_175 1 (Z α) o) ≤ sc.τ / 4) →
      dist (w.auxDef_6224 p (K.U.aux_sym_10815 N' (K.aux_lem_28808 hN') Y')) (w.auxDef_6224 p (K.U.aux_sym_10815 N (K.aux_lem_28808 hN) Y)) ≤
        Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
  obtain ⟨c₂, hc₂⟩ := number_field_alg_hom_eq_zero_lem_2 hH
  refine ⟨c₂, fun c hc cF w sc g aux_sym_5427 σ p κ _ _ K N N' _ _ hN hN' Y Y' aux_sym_6166 _ Z h_step_44884 h_step_45072 aux_sym_8118 aux_sym_3777 m hm h_step_20972 hY => ?_⟩
  have hS : ∀ (S : Finset κ) (α : κ), K.logCardDef_6 (finsetDef_419 S N N' α) := fun S α => by
    unfold finsetDef_419
    split_ifs
    exacts [hN' α, hN α]
  have key : ∀ S : Finset κ,
      dist (w.auxDef_6224 p (K.U.aux_sym_10815 (finsetDef_419 S N N') (K.aux_lem_28808 (hS S)) (finsetDef_300 w S Y Y')))
        (w.auxDef_6224 p (K.U.aux_sym_10815 N (K.aux_lem_28808 hN) Y)) ≤ S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · rw [eq_of_alg_hom_nnreal_lem_15 K.U (K.aux_lem_28808 (hS ∅)) (K.aux_lem_28808 hN)
        (funext fun α => eq_of_finset_lem_176 (Finset.notMem_empty α))
        (Function.hfunext rfl fun α α' h => by
          cases h
          exact of_finset_lem_338 w Y Y' (Finset.notMem_empty α))]
      simp
    · intro a S ha ih
      have aux_sym_5024 := hc₂ c hc cF w sc g aux_sym_5427 σ p κ K a (finsetDef_419 S N N') (finsetDef_419 (insert a S) N N')
        (K.aux_lem_28808 (hS S)) (K.aux_lem_28808 (hS _)) (hS S) (hS _)
        (fun α hα => by simp [finsetDef_419, hα]) (finsetDef_300 w S Y Y') (finsetDef_300 w (insert a S) Y Y')
        (fun α hα => by
          by_cases h_step_2338 : α ∈ S
          · exact (of_finset_lem_167 w Y Y' (Finset.mem_insert_of_mem h_step_2338)).trans
              (of_finset_lem_167 w Y Y' h_step_2338).symm
          · exact (of_finset_lem_338 w Y Y' (by simp [hα, h_step_2338])).trans
              (of_finset_lem_338 w Y Y' h_step_2338).symm)
        (aux_sym_6166 a) (Z a) (h_step_44884 a) (by rw [eq_of_finset_lem_176 ha]; exact h_step_45072 a) (aux_sym_8118 S a ha) (aux_sym_3777 _) m hm h_step_20972
        (by
          rw [eq_of_finset_lem_285 w Y Y' (Finset.mem_insert_self a S), eq_of_finset_lem_407 w Y Y' ha]
          exact hY a)
      calc _ ≤ _ := dist_triangle _ (w.auxDef_6224 p (K.U.aux_sym_10815 (finsetDef_419 S N N') (K.aux_lem_28808 (hS S))
              (finsetDef_300 w S Y Y'))) _
        _ ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) + S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := add_le_add aux_sym_5024 ih
        _ = (insert a S).card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring
  have h := key Finset.univ
  rw [eq_of_alg_hom_nnreal_lem_15 K.U (K.aux_lem_28808 (hS _)) (K.aux_lem_28808 hN')
    (funext fun α => eq_of_finset_lem_399 (Finset.mem_univ α))
    (Function.hfunext rfl fun α α' h => by
      cases h
      exact of_finset_lem_167 w Y Y' (Finset.mem_univ α))] at h
  simpa [Finset.card_univ] using h

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982
