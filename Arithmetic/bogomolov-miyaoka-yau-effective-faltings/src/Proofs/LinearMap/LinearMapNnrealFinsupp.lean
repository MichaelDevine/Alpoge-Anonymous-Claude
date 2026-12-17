import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_30465 : auxDef_13674 := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' e he x
  have hC := G.aux_sym_5632
  let φ : (S.ι → L) →ₗ[L] ∀ i, S.K i := .pi fun i => Algebra.linearMap L (S.K i) ∘ₗ .proj i
  let D : AuxNs84 Ω F := Finsupp.single x (S.n + aux_sym_2928 Ω F : ℤ)
  have hD : D.aux_sym_377 = S.n + aux_sym_2928 Ω F := Finsupp.sum_single_index rfl
  have h1 := hC.aux_sym_3234 Ω F X D
  have h2 := φ.finrank_range_le
  rw [finrank_fintype_fun_eq_card] at h2
  obtain ⟨q, hq, aux_sym_1323, aux_sym_1492⟩ : ∃ q ∈ aux_sym_2217 Ω D, (∀ i, M.v i q ≤ 1) ∧ (fun i => M.red i q) ∉ LinearMap.range φ := by
    by_contra h
    have := (W.reduce L Ω F t hB X b S M hM 1 (aux_sym_2217 Ω D) (LinearMap.range φ)
      (fun h => one_ne_zero (congrFun h S.pos.some)) (hC.fld_1753 _ _ _) inferInstance fun q hq h1 => by
        simp only [Pi.one_apply, mul_one] at h1 ⊢
        exact not_not.mp fun h2 => h ⟨q, hq, h1, h2⟩).1
    change _ ≤ S.n at h2
    omega
  obtain ⟨γ, hγ⟩ : ∃ γ : S.aux_sym_10325, ¬γ.2.aux_decl_218 0 (M.red γ.1 q) := by
    by_contra h
    choose c hc using fun i => hC.fld_1799 L (S.K i) (M.red i q) fun P => not_not.mp fun h' => h ⟨⟨i, P⟩, h'⟩
    exact aux_sym_1492 ⟨c, funext fun i => (hc i).symm⟩
  have reg : ∀ y, y ≠ x → y.aux_decl_218 0 q := fun y hy => by
    simpa [D, Finsupp.single_eq_of_ne hy] using (hC.aux_sym_3971 _ _ _ q).mp hq y
  refine ⟨γ, not_not.mp fun h => hγ ((K.fill L Ω F t hB X b S M hM).value γ q
    ⟨fun y hy => reg y fun e => h (e ▸ hy), aux_sym_1323 _, aux_sym_1323 _⟩).1, not_not.mp fun h => hγ (.inr ?_)⟩
  obtain ⟨δ, hδ⟩ := e.surjective (S'.aux_sym_2786 (e γ))
  rw [← ((he γ).2 q (aux_sym_1323 _)).1]
  rcases ((K.fill L Ω F t hB X b S' M' hM').value (e γ) q ⟨fun y hy => reg y fun e => h (e ▸ hy), (he γ).1 ▸ aux_sym_1323 _, by
    rw [← hδ, (he δ).1]
    exact aux_sym_1323 _⟩).1 with h | h
  · rw [h, aux_sym_9762.aux_sym_210]
  · exact h

end aux_sym_5167.AuxNs6291.AuxNs2339
