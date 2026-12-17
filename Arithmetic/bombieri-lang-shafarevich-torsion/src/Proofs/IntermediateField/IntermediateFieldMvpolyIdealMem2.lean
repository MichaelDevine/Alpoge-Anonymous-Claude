import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom3
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom13

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs4008
open MvPolynomial IntermediateField Set AuxNs2186.AuxNs5290
open aux_sym_4033.aux_sym_7037 (auxDef_11332 aux_sym_9507)
open aux_sym_10583 (aux_sym_407)
variable {F k K L L₀ : Type} [Field F] [Field k] [Field K] [Field L] [Field L₀] [CharZero F] [IsAlgClosed F] [Algebra F k] [Algebra k K] [Algebra k L] [Algebra F L] [IsScalarTower F k L]
  [Algebra F L₀] (iL : L₀ →ₐ[F] L) {j : K →ₐ[k] L} {m C N s r : ℕ} {aux_sym_6518 : Fin C → F} {h_step_30717 : Fin N → L₀} {f : Option (Fin r) → K}
omit [CharZero F] [IsAlgClosed F] in
theorem aux_decl_411 (W : IntermediateField F L) (i : Fin C) : (algebraMap k L ∘ algebraMap F k ∘ aux_sym_6518) i ∈ W := by
  have := W.algebraMap_mem (aux_sym_6518 i)
  rwa [IsScalarTower.algebraMap_apply F k L] at this
theorem aux_sym_216 (up : AuxNs2186.AuxStruct134) [Algebra F K] [IsScalarTower F k K] {K₀ : Type} [Field K₀] [Algebra F K₀] (iK : K₀ →ₐ[F] K) (j₀ : K₀ →ₐ[F] L₀) (hj : ∀ a, iL (j₀ a) = j (iK a))
    {h_step_565 : Fin s ⊕ Fin r → K₀} (aux_sym_9875 : adjoin F (range h_step_565) = ⊤) (aux_sym_572 : aux_sym_9090 m (algebraMap F k ∘ aux_sym_6518) (iL ∘ h_step_30717) j (iK ∘ h_step_565) f) : ∃ f₀, aux_sym_9090 m aux_sym_6518 h_step_30717 j₀ h_step_565 f₀ := by
  obtain ⟨top, tb, ind, hy, aux_sym_10535⟩ := aux_sym_572
  choose f₀ aux_sym_2110 using fun o => aux_lem_13804 (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (aux_decl_411 _) fun i => ⟨h_step_565 i, rfl⟩)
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
  exact ⟨f₀, aux_sym_9875, h_step_15051, h_step_19804, hy₀, fun o p => aux_sym_10535 o (up F k K K₀ iK inferInstance fr _ _ m _ p)⟩
theorem aux_sym_9054 (up : AuxNs2186.AuxStruct134) {η : Fin s ⊕ Fin r → K} (aux_sym_572 : aux_sym_9090 m (algebraMap F k ∘ aux_sym_6518) (iL ∘ h_step_30717) j η f) : ∃ (W : IntermediateField F L₀) (h_step_565 : Fin s ⊕ Fin r → W) (f₀ : Option (Fin r) → W),
    aux_sym_9090 m aux_sym_6518 h_step_30717 W.val h_step_565 f₀ ∧ (∀ o, iL (h_step_565 o) = j (η o)) ∧ (∀ a ∈ W, ∃ b, j b = iL a) ∧ ∀ P, P ∈ aux_sym_407 F h_step_565 ↔ map (algebraMap F k) P ∈ aux_sym_407 k η := by
  obtain ⟨_, _⟩ := tow F k K
  choose η₁ e using fun o => aux_lem_13804 (aux_sym_572.2.2.2.1.2.2.2.1 o).2 iL.fieldRange (Sum.rec (aux_decl_411 _) fun i => ⟨h_step_30717 i, rfl⟩)
  obtain ⟨W, h_step_565, rfl, aux_sym_9875⟩ : ∃ (W : IntermediateField F L₀) (h_step_565 : Fin s ⊕ Fin r → W), η₁ = W.val ∘ h_step_565 ∧ adjoin F (range h_step_565) = ⊤ := by
    refine ⟨adjoin F (range η₁), fun t => ⟨η₁ t, subset_adjoin F _ (mem_range_self t)⟩, rfl, ?_⟩
    apply IntermediateField.map_injective (adjoin F (range η₁)).val
    rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  obtain ⟨iK, hj⟩ := aux_sym_111 (iL.comp W.val) (j.restrictScalars F) aux_sym_9875 fun o => ⟨η o, (e o).symm⟩
  obtain rfl : η = iK ∘ h_step_565 := funext fun o => j.injective ((e o).symm.trans (hj (h_step_565 o)).symm)
  obtain ⟨f₀, d⟩ := aux_sym_216 (j := j) iL up iK W.val (fun a => (hj a).symm) aux_sym_9875 aux_sym_572
  refine ⟨W, h_step_565, f₀, d, e, fun a l => ⟨iK ⟨a, l⟩, hj ⟨a, l⟩⟩, fun P => ?_⟩
  change aeval h_step_565 P = 0 ↔ aeval (iK ∘ h_step_565) (map (algebraMap F k) P) = 0
  rw [alg_hom_aeval_eq_of_mvpoly_lem_15, _root_.map_eq_zero iK]

theorem aux_lem_8442 (up : AuxNs2186.AuxStruct134) : AuxNs2186.ringHomComplexDef_49 := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ L _ _ m C N s r ξ W κ η f _ l aux_sym_572 => ?_⟩
  obtain ⟨F, _, _, cl, aux_sym_7755, aux_sym_1771, hS⟩ := small (countable_range fun p : Fin (c σ + 1) × Fin C => κ p.1 p.2)
  obtain ⟨_, _⟩ := tow F k L
  choose aux_sym_6518 h_step_54949 using fun i t => hS (mem_range_self (i, t))
  clear hS
  obtain rfl : κ = fun i => algebraMap F k ∘ aux_sym_6518 i := funext fun i => funext fun t => (h_step_54949 i t).symm
  obtain ⟨L₀, _, _, iL, h_step_30717, rfl, -, h_step_39976⟩ := gen F ξ
  choose W₀ h_step_565 f₀ d₀ e₁ e₂ e₃ using fun i => aux_sym_9054 iL up (aux_sym_572 i)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  obtain ⟨i, j, n, e, q⟩ := H σ F L₀ m C N s r h_step_30717 W₀ aux_sym_6518 h_step_565 f₀ (aux_sym_240 L₀) l d₀
  have le : ∀ {i j}, W₀ i = W₀ j → W i ≤ W j := fun {i j} e x h => by
    have u : adjoin k (range (η i)) ≤ (W j).comap (W i).val := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
      obtain ⟨b, p⟩ := e₂ j _ (e.le (h_step_565 i o).2)
      exact (show (W i).val (η i o) ∈ W j from p.trans (e₁ i o) ▸ b.2))
    exact u (x := ⟨x, h⟩) ((aux_sym_572 i).1.ge mem_top)
  refine ⟨i, j, n, le_antisymm (le e) (le e.symm), q.imp (fun h o => (e₁ i o).symm.trans ((congrArg iL (h o)).trans (e₁ j o))) fun h p => h (Ideal.ext fun P => ?_)⟩
  rw [e₃, e₃, p]
end AuxNs2186.AuxNs4008
