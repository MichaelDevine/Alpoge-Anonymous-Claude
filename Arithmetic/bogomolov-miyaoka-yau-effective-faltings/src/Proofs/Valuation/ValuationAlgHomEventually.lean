import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleEq

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V Module Filter WithZero
open AuxNs2369 AuxNs2369.AuxNs409 aux_sym_5586
open scoped Classical
open IntermediateFieldValuationNs17

theorem aux_lem_20160 (h : AuxStruct133) : AuxNs4949.AuxNs2209 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc _ _ _ _ g hg M hM
  have := hM.fn
  choose π val using aux_lem_24376 h.aux_sym_5969 he hl hc hg hM
  have reg : ∀ P (z : M) w, z = ℓ w → ((π P).1 z ≤ 1 ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ 1) := fun P z w => val P z w 0
  have surj : Function.Surjective π := fun Q => by
    obtain ⟨R, r1, r2⟩ := h.fld_2432 𝒰 E L K Ω e ℓ he hl hc inferInstance inferInstance M hM.fn
      Q.1.valuationSubring fun a => alg_hom_le_lem_19 Q a
    have ex : ∀ k, ∃ P : aux_sym_360 (E k) (L k), R k ≠ ⊤ → ∀ f, f ∈ R k ↔ P.1 f ≤ 1 := fun k => by
      by_cases c : R k = ⊤
      · exact ⟨Classical.arbitrary _, fun a => (a c).elim⟩
      · exact (aux_lem_11728 (R k) c (r1 k)).imp fun _ a _ => a
    choose P hP using ex
    obtain ⟨u, hu⟩ := hl.1 (Q.u⁻¹ : M)
    have ne : ∀ᶠ k in 𝒰, u k ∉ R k := Ultrafilter.eventually_not.2 fun a => by
      have := r2 _ _ hu.symm a
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, exp_eq_lem_65, ← exp_neg, ← exp_zero, exp_le_exp] at this
      omega
    refine ⟨P, aux_eq_lem_9699 fun z a => ?_⟩
    obtain ⟨w, hw⟩ := hl.1 z
    exact r2 z w hw.symm ((ne.and ((reg P z w hw.symm).1 a)).mono fun k c =>
      (hP k (fun t => c.1 (t ▸ trivial)) _).2 c.2)
  have inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k := fun P P' => by
    refine ⟨fun a => by_contra fun c => ?_, fun a => aux_eq_lem_9699 fun z b => ?_⟩
    · choose b aux_sym_8407 aux_sym_6691 using fun k => aux_lem_24872 h.aux_sym_5969 (P k) (n := 2 * g + 1) (by rw [hg]; omega)
      have := (reg P' ⟨_, aux_mem_lem_2788 hM aux_sym_8407⟩ b rfl).2 ((Ultrafilter.eventually_not.2 c).mono fun k d => by
        simpa [Finsupp.single_eq_of_ne' d] using exp_iff_lem_10.1 (aux_sym_8407 k) (P' k))
      obtain ⟨k, d⟩ := ((reg P _ b rfl).1 (a ▸ this)).exists
      rw [aux_sym_6691, ← exp_zero, exp_le_exp] at d
      omega
    · obtain ⟨w, hw⟩ := hl.1 z
      exact (reg P' z w hw.symm).2 ((a.and ((reg P z w hw.symm).1 b)).mono fun k c => c.1 ▸ c.2)
  refine ⟨π, surj, inj, val, fun P z w hz => ?_, fun P z w n hz => ?_⟩
  · by_cases c : (π P).1 z ≤ 1
    · refine aux_sym_360.aux_sym_4299 _ (IntermediateFieldValuationNs10.aux_lem_166.2 ((val P _ (w - fun k => algebraMap _ _ ((P k).ev (w k))) _ ?_).2
        (((reg P z w hz).1 c).mono fun k a => IntermediateFieldValuationNs10.aux_lem_166.1 ((P k).aux_lem_12156 a))))
      rw [map_sub, ← hc, ← hz]
      rfl
    · rw [aux_sym_360.aux_eq_zero_lem_1553 _ (not_le.1 c), eq_comm, he.2]
      exact (Ultrafilter.eventually_not.2 fun a => c ((reg P z w hz).2 a)).mono fun k a => aux_sym_360.aux_eq_zero_lem_1553 _ (not_le.1 a)
  · have key : ∀ P', (π P').1 z ≤ exp ((n • aux_sym_283 (π P)) (π P')) ↔
        ∀ᶠ k in 𝒰, (P' k).1 (w k) ≤ exp ((n • aux_sym_283 (P k)) (P' k)) := fun P' => by
      refine (val P' z w _ hz).trans (eventually_congr ?_)
      by_cases c : π P = π P'
      · exact ((inj _ _).1 c).mono fun k a => by simp [c, a]
      · exact (Ultrafilter.eventually_not.2 fun a => c ((inj _ _).2 a)).mono fun k a => by
          simp [Finsupp.single_eq_of_ne' c, Finsupp.single_eq_of_ne' a]
    refine ⟨fun a => ?_, fun a => exp_iff_lem_10.2 fun Q => ?_⟩
    · have ex : ∀ k, ∃ P' : aux_sym_360 (E k) (L k), P'.1 (w k) ≤ exp ((n • aux_sym_283 (P k)) P') → w k ∈ aux_sym_2217 (n • aux_sym_283 (P k)) :=
        fun k => by
          by_cases c : w k ∈ aux_sym_2217 (n • aux_sym_283 (P k))
          · exact ⟨P k, fun _ => c⟩
          · exact (not_forall.1 (mt exp_iff_lem_10.2 c)).imp fun _ b d => (b d).elim
      choose P' hP' using ex
      exact ((key P').1 (exp_iff_lem_10.1 a _)).mono hP'
    · obtain ⟨P', rfl⟩ := surj Q
      exact (key P').2 (a.mono fun k b => exp_iff_lem_10.1 b _)

end aux_sym_5167.AuxNs99.AuxNs4949
