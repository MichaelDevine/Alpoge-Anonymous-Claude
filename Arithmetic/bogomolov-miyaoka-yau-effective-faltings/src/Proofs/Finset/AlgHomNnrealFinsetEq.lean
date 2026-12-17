import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

private theorem aux_eq_lem_5996 (cl : AuxNs2638) (hD : AuxNs2012) {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (Y : Frame k F) (R : aux_sym_9762 k F) {t : F} (ht : Y.D t = 1) (h : R.aux_sym_61 t ≠ 0) : Y.K R = R.aux_sym_61 t - 1 := by
  have hz := R.aux_eq_lem_12895 cl.fld_1474
  obtain ⟨h0, hK⟩ := Y.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 R hz
  have := (((hD k F Y R _ hz).1 0 _ (derivation_lem_2 ((Y.D R.aux_sym_350)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.aux_lem_603 cl.aux_sym_7194]) t h).2
  rw [hK, ← R.aux_eq_lem_15486 cl.aux_sym_7194 h0, ← this]
  simp [ht]

private theorem aux_decl_105 (cl : AuxNs2638) {k F E : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] [Field E]
    [Algebra k E] [AuxNs699 k E] {x : F} (hx : ∀ c, x ≠ algebraMap k F c) (i : F →ₐ[k] E) (w : aux_sym_9762 k E) :
    ∃ y : aux_sym_9762 k F, (∀ f, w.aux_decl_218 0 (i f) ↔ y.aux_decl_218 0 f) ∧ ∀ f, y.aux_decl_218 1 f → w.aux_decl_218 1 (i f) := by
  have aux_sym_8036 : w.R.comap i.toRingHom ≠ ⊤ := fun h => by
    have all : ∀ f, w.aux_decl_218 0 (i f) := fun f =>
      (cl.aux_sym_1768 k E w _).1 (ValuationSubring.mem_comap.1 (h ▸ ValuationSubring.mem_top f))
    have h0 : i (x - algebraMap k F (w.val (i x))) ≠ 0 := (map_ne_zero i).2 (sub_ne_zero.2 (hx _))
    have h1 := w.alg_hom_lem_99 cl (all x)
    have h2 := all (x - algebraMap k F (w.val (i x)))⁻¹
    rw [← i.commutes, ← map_sub, w.aux_iff_lem_967 h0] at h1
    rw [map_inv₀, w.aux_iff_lem_967 (inv_ne_zero h0), w.aux_eq_lem_15486 cl.aux_sym_7194 h0] at h2
    omega
  let y : aux_sym_9762 k F := ⟨_, fun c => ValuationSubring.mem_comap.2 (by simpa using w.alg_hom_fld_13 c), aux_sym_8036⟩
  have up : ∀ f, w.aux_decl_218 0 (i f) ↔ y.aux_decl_218 0 f := fun f => by
    rw [← cl.aux_sym_1768, ← cl.aux_sym_1768]
    rfl
  refine ⟨y, up, fun f hf => ?_⟩
  by_cases h0 : f = 0
  · exact Or.inl (by simp [h0])
  have h1 : i f ≠ 0 := by simpa using h0
  have := (up f⁻¹).not
  rw [map_inv₀, w.aux_iff_lem_967 (inv_ne_zero h1), y.aux_iff_lem_967 (inv_ne_zero h0), w.aux_eq_lem_15486 cl.aux_sym_7194 h1,
    y.aux_eq_lem_15486 cl.aux_sym_7194 h0] at this
  rw [y.aux_iff_lem_967 h0] at hf
  exact Or.inr (by omega)

theorem aux_lem_30811 : auxDef_1104 := by
  intro cl hD k F _ _ _ _ X E _ _ _ i θ aux_sym_8036
  have hx : ∀ c, X.x ≠ algebraMap k F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have hx' : ∀ c, θ X.x ≠ algebraMap k E c := fun c h => hx c (θ.injective (h.trans (θ.commutes c).symm))
  obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 aux_sym_8036
  have aux_sym_706 : i f ≠ 0 := by
    rw [map_ne_zero]
    rintro rfl
    simp at hf
  obtain ⟨D, hD1⟩ := cl.aux_sym_4124 k E _ hx'
  let Y : Frame k E := ⟨θ X.x, D, hD1⟩
  have := cl.fld_2430 k E
  obtain ⟨w, hw⟩ := ((Y.K.support.finite_toSet.union (cl.fld_2726 k E _ (by simpa using hx' 0 : θ X.x ≠ 0))).union
    ((cl.fld_2726 k E _ aux_sym_706).union (cl.fld_2726 k E _ (sub_ne_zero.2 hf)))).exists_notMem
  simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_setOf_eq, not_or, not_not] at hw
  obtain ⟨⟨aux_sym_3055, aux_sym_2416⟩, aux_sym_9490, aux_sym_4648⟩ := hw
  obtain ⟨y, aux_sym_3129, aux_sym_2778⟩ := aux_decl_105 cl hx i w
  obtain ⟨y', aux_sym_4094, h_step_27106⟩ := aux_decl_105 cl hx θ w
  refine ⟨y, fun d a a' ⟨hl, hp, hreg⟩ hi hθ => ?_⟩
  have h_step_17688 : y' ≠ y := by
    rintro rfl
    have h := y'.alg_hom_lem_99 cl ((aux_sym_3129 f).1 (Or.inr aux_sym_9490.ge))
    have := w.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 (aux_sym_2778 _ h) (h_step_27106 _ h)
    simp only [map_sub, AlgHom.commutes, sub_sub_sub_cancel_right, w.aux_iff_lem_967 (sub_ne_zero.2 hf)] at this
    omega
  have hl' : AuxNs1031 d a' := fun c => by rw [← i.commutes, hi, hl c, i.commutes]
  have h1 := (w.aux_iff_lem_967 (sub_ne_zero.2 (hx' _))).1 (w.alg_hom_lem_99 cl (Or.inr aux_sym_2416.ge))
  have h2 := aux_eq_lem_5996 cl hD Y w (t := θ X.x - algebraMap k E (w.val (θ X.x))) (by simp [Y, hD1]) (by omega)
  have h3 : y'.aux_decl_218 0 (a X.x) := ((hD k F X y' _ (y'.aux_eq_lem_12895 cl.fld_1474)).1 d a hl).2.1 (hreg y' h_step_17688) _
    ((aux_sym_4094 _).1 (Or.inr aux_sym_2416.ge))
  have h4 := ((hD k E Y w (θ X.x - algebraMap k E (w.val (θ X.x))) (by omega)).1 d a' hl').2.1 (by
    rw [map_sub, hθ, hl']
    exact w.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 ((aux_sym_4094 _).2 h3) (w.aux_sym_1816 cl.fld_124 _)) (i y.aux_sym_350)
    ((aux_sym_3129 _).2 (Or.inr (by rw [y.aux_eq_lem_12895 cl.fld_1474]; norm_num)))
  rw [hi, aux_sym_3129] at h4
  rcases h4 with h | h
  · rw [h, y.aux_sym_210] at hp
    omega
  · omega

end aux_sym_5167.AuxNs6291.AuxNs417
