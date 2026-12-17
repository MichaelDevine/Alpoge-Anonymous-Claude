import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs2336

variable {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]

theorem aux_lem_13146 (hD : AuxNs134) (p m : ℕ) (τ : Fin p → K)
    (hτ : AlgebraicIndependent L τ) :
    ∃ ev : PluriFormInternal L K p m →ₗ[K] K, ∀ f, ev (aux_decl_196 L m τ f) = f := by
  obtain ⟨D, hD1⟩ := (hD L K p).1 τ hτ
  obtain ⟨ev, aux_sym_398⟩ := (hD L K p).2.2 m D
  refine ⟨ev, fun f => ?_⟩
  have h1 : aux_sym_14 D τ = 1 := by
    have : (Matrix.of fun a i => D a (τ i)) = 1 := by
      ext a i
      simp [hD1, Matrix.one_apply]
    simp [aux_sym_14, this]
  simp [aux_decl_196, map_smul, aux_sym_398, h1]

theorem aux_iff_lem_1197 (hD : AuxNs134) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f g : K} : aux_decl_196 L m τ f = aux_decl_196 L m τ g ↔ f = g := by
  obtain ⟨ev, aux_sym_398⟩ := aux_lem_13146 hD p m τ hτ
  exact ⟨fun h => by simpa [aux_sym_398] using congrArg ev h, fun h => h ▸ rfl⟩

theorem aux_iff_lem_2025 (hD : AuxNs134) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f : K} : aux_decl_196 L m τ f ≠ 0 ↔ f ≠ 0 := by
  have h0 : (0 : PluriFormInternal L K p m) = aux_decl_196 L m τ 0 := by simp [aux_decl_196]
  rw [h0, Ne, Ne, aux_iff_lem_1197 hD hτ]

omit [CharZero L] in
theorem aux_eq_lem_9869 {p m : ℕ} (τ : Fin p → K) (g f : K) :
    g • aux_decl_196 L m τ f = aux_decl_196 L m τ (g * f) := by
  simp [aux_decl_196, smul_smul]

end AuxNs2336

open AuxNs2336 in
theorem AuxNs2336 : auxDef_7570 := by
  intro hD L K _ _ _ _ E p m τ f hτ
  have h_step_48269 : AlgebraicIndependent L fun a => (τ a : K) :=
    hτ.map' (f := E.val) Subtype.val_injective
  constructor
  · rintro ⟨h0, g, hg, hgi⟩
    have aux_sym_706 : f 0 ≠ 0 := (aux_iff_lem_2025 hD hτ).1 h0
    have hrel : ∀ i, f i.succ = g i * f 0 := fun i => by
      rw [← aux_iff_lem_1197 hD hτ (m := m), ← aux_eq_lem_9869]; exact hgi i
    refine ⟨(aux_iff_lem_2025 hD h_step_48269).2 (by simpa using aux_sym_706), fun i => (g i : K),
      hg.map' (f := E.val) Subtype.val_injective, fun i => ?_⟩
    rw [aux_eq_lem_9869, aux_iff_lem_1197 hD h_step_48269, hrel i]
    simp
  · rintro ⟨h0, g, hg, hgi⟩
    have aux_sym_706 : (f 0 : K) ≠ 0 := (aux_iff_lem_2025 hD h_step_48269).1 h0
    have h_step_14599 : f 0 ≠ 0 := fun h => aux_sym_706 (by simp [h])
    have hrel : ∀ i, (f i.succ : K) = g i * f 0 := fun i => by
      rw [← aux_iff_lem_1197 hD h_step_48269 (m := m), ← aux_eq_lem_9869]; exact hgi i
    have hg' : (fun i => ((f i.succ / f 0 : E) : K)) = g := by
      funext i
      simp [hrel i, aux_sym_706]
    refine ⟨(aux_iff_lem_2025 hD hτ).2 h_step_14599, fun i => f i.succ / f 0, ?_, fun i => ?_⟩
    · apply AlgebraicIndependent.of_comp E.val
      have hc : (E.val ∘ fun i => f i.succ / f 0) = g := hg'
      rw [hc]; exact hg
    · rw [aux_eq_lem_9869, aux_iff_lem_1197 hD hτ, div_mul_cancel₀ _ h_step_14599]

end aux_sym_5167.AuxNs4562
