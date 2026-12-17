import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.MvPolynomial.MvpolyRingHomOptionEq
import Proofs.IntermediateField.IntermediateFieldPolyRingHomNonempty
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem5
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNonempty

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs5290
open MvPolynomial IntermediateField Set
open aux_sym_4033.aux_sym_7037 (auxDef_11332 aux_sym_9507)
open aux_sym_10583 (aux_sym_407)

theorem of_ring_hom_option_lem_2 {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K}
    (h : aux_sym_10496 m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f)) : aux_sym_10496 m κ ξ η f := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, (map_ne_zero φ).1 c, fun o => ⟨(aux_sym_4033.aux_sym_7037.aux_sym_6164.aux_sym_299 φ _).1 ?_, (aux_sym_4033.aux_sym_7037.aux_sym_6164.aux_sym_10745 φ).1 ?_⟩, fun o => (aux_sym_4033.aux_sym_7037.aux_sym_6164.aux_sym_10745 φ).1 ?_⟩
  · rw [Sum.comp_elim]
    exact (d o).1
  · rw [Sum.comp_elim]
    exact (d o).2
  · rw [Sum.comp_elim]
    exact e o
theorem aux_eq_lem_5997 {K L : Type} [Field K] [Field L] (φ : K →+* L) {C : ℕ} (N : ℕ) (κ : Fin C → K) (e : ℕ → K) (i : ℕ) : aux_sym_283 N (φ ∘ κ) (φ ∘ e) i = φ ∘ aux_sym_283 N κ e i :=
  funext fun j => by simp [aux_sym_283]

theorem aux_sym_5995 (up : AuxNs2186.AuxStruct134) : AuxNs2186.ringHomComplexDef_38 := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f _ l aux_sym_572 Ω _ _ ρ e aux_sym_8060 id => ?_⟩
  obtain ⟨top, tb, ind, hy, aux_sym_10535⟩ := aux_sym_572
  obtain ⟨F, _, _, cl, aux_sym_7755, aux_sym_1771, hS⟩ := small ((countable_range κ).union (countable_range (ρ ∘ e)))
  obtain ⟨_, _⟩ := tow F k K
  obtain ⟨_, _⟩ := tow F k L
  choose aux_sym_6518 h_step_54949 using fun i => hS (Or.inl (mem_range_self i))
  obtain ⟨Ω₀, _, h_step_34747, ρ₀, e₀, aux_sym_2758⟩ := aux_sym_23 ρ (algebraMap F k) e fun n => hS (Or.inr (mem_range_self n))
  clear hS
  obtain rfl : κ = algebraMap F k ∘ aux_sym_6518 := funext fun i => (h_step_54949 i).symm
  obtain ⟨K₀, _, _, iK, h_step_565, rfl, aux_sym_9875, -⟩ := gen F η
  obtain ⟨L₀, _, _, iL, h_step_30717, rfl, -, h_step_39976⟩ := gen F ξ
  have e1 : ∀ (W : IntermediateField F L) i, (algebraMap k L ∘ algebraMap F k ∘ aux_sym_6518) i ∈ W := fun W i => by
    have := W.algebraMap_mem (aux_sym_6518 i)
    rwa [IsScalarTower.algebraMap_apply F k L] at this
  obtain ⟨j₀, hj⟩ := aux_sym_111 ((j.restrictScalars F).comp iK) iL aux_sym_9875 fun o => aux_lem_13804 (hy.2.2.2.1 o).2 _ (Sum.rec (e1 _) fun i => ⟨h_step_30717 i, rfl⟩)
  choose f₀ aux_sym_2110 using fun o => aux_lem_13804 (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (e1 _) fun i => ⟨h_step_565 i, rfl⟩)
  obtain rfl : f = iK ∘ f₀ := funext fun o => (j.injective (aux_sym_2110 o)).symm
  have hy₀ : aux_sym_10496 m (algebraMap F L₀ ∘ aux_sym_6518) h_step_30717 (j₀ ∘ h_step_565) (j₀ ∘ f₀) := of_ring_hom_option_lem_2 (iL : L₀ →+* L) (by
    rw [show (iL : L₀ →+* L) ∘ algebraMap F L₀ ∘ aux_sym_6518 = algebraMap k L ∘ algebraMap F k ∘ aux_sym_6518 from funext fun i => (iL.commutes _).trans (IsScalarTower.algebraMap_apply F k L _),
      show (iL : L₀ →+* L) ∘ j₀ ∘ h_step_565 = j ∘ iK ∘ h_step_565 from funext fun i => hj _, show (iL : L₀ →+* L) ∘ j₀ ∘ f₀ = j ∘ iK ∘ f₀ from funext fun i => hj _]
    exact hy)
  have h_step_15051 : IsTranscendenceBasis F (h_step_565 ∘ .inr) := aux_lem_12169 (aux_lem_28958 (K := k) iK tb.1) aux_sym_9875 fun o =>
    of_intermediate_field_lem_29 (y := Sum.elim (algebraMap F K₀ ∘ aux_sym_6518) (h_step_565 ∘ .inr)) ((aux_sym_4033.aux_sym_7037.aux_sym_6164.aux_sym_299 (j₀ : K₀ →+* L₀) _).1 (by
      rw [Sum.comp_elim, show (j₀ : K₀ →+* L₀) ∘ algebraMap F K₀ ∘ aux_sym_6518 = algebraMap F L₀ ∘ aux_sym_6518 from funext fun i => j₀.commutes _]
      exact (hy₀.2.2.2.1 o).1)) _ (Sum.rec (fun i => IntermediateField.algebraMap_mem _ (aux_sym_6518 i)) fun i => subset_adjoin F _ (mem_range_self i))
  have fr : aux_sym_9017.aux_sym_311 k iK := ⟨top_le_iff.1 (top ▸ adjoin.mono _ _ _ (range_comp_subset_range _ _)), tb.cardinalMk_eq_trdeg.symm.trans h_step_15051.cardinalMk_eq_trdeg⟩
  have h_step_19804 : AlgebraicIndependent F fun i => f₀ (some i) / f₀ none := aux_lem_28958 (K := k) iK (by
    rw [show (iK ∘ fun i => f₀ (some i) / f₀ none) = fun i => (iK ∘ f₀) (some i) / (iK ∘ f₀) none from funext fun i => map_div₀ iK _ _]
    exact ind)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  have : CharZero Ω₀ := h_step_34747.charZero
  have e2 : ∀ i P, aeval (aux_sym_283 N (algebraMap F k ∘ aux_sym_6518) (ρ ∘ e) i) (map (algebraMap F k) P) = algebraMap F k (aeval (aux_sym_283 N aux_sym_6518 (ρ₀ ∘ e₀) i) P) := fun i P => by
    rw [aux_sym_2758, aux_eq_lem_5997]
    exact alg_hom_aeval_eq_of_mvpoly_lem_15 k (Algebra.ofId F k) _ P
  obtain ⟨n, hn, P, aux_sym_8061, aux_sym_2935, hP⟩ := H σ F K₀ L₀ j₀ m C N s r aux_sym_6518 h_step_30717 h_step_565 f₀ (aux_sym_240 L₀) l ⟨aux_sym_9875, h_step_15051, h_step_19804, hy₀, fun o p => aux_sym_10535 o (up F k K K₀ iK cl fr _ _ m _ p)⟩ Ω₀ ρ₀ e₀
    (aux_sym_9017.AuxNs2027.of_alg_hom_lem_140 h_step_34747.toRatAlgHom aux_sym_8060) fun i P p => (map_eq_zero (algebraMap F k)).1 ((e2 i P).symm.trans (id i (show aeval (iL ∘ h_step_30717) (map (algebraMap F k) P) = 0 by
      rw [alg_hom_aeval_eq_of_mvpoly_lem_15, show aeval h_step_30717 P = 0 from p, map_zero])))
  refine ⟨n, hn, map (algebraMap F k) P, fun p => aux_sym_8061 ((map_eq_zero iL).1 ((alg_hom_aeval_eq_of_mvpoly_lem_15 k iL h_step_30717 P).symm.trans p)), ?_, fun i p => (e2 i P).trans ?_⟩
  · exact (Finset.sup_mono (support_map_subset _ P)).trans aux_sym_2935
  · exact (map_eq_zero _).2 (hP i p)
end AuxNs2186.AuxNs5290
