module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyLt2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem AuxNs456.aux_eq_lem_6774 {x z : L} (hx : R.AuxNs456 x) (hz : z ∈ R.W)
    (hs : auxDef_12956 aux_sym_1352 (R.aux_sym_269 z)) : R.valuationDef (aux_sym_1376 k x z) = 1 := by
  refine aux_iff_lem_649.1 ?_
  rw [hx.fld_2805 z hz]
  exact (aux_iff_lem_1412 hx.fld_1760).1 hs

theorem AuxNs456.aux_lem_617 {x z : L} (hx : R.AuxNs456 x) (hz : z ∈ R.W)
    (hs : auxDef_12956 aux_sym_1352 (R.aux_sym_269 z)) : R.AuxNs456 z := by
  have hw := hx.aux_eq_lem_6774 hz hs
  have hw0 : aux_sym_1376 k x z ≠ 0 := fun h => by simp [h] at hw
  have hzs : auxDef_12956 k z := (aux_iff_lem_1412 hx.isSeparating).2 hw0
  have hquot : ∀ f, aux_sym_1376 k z f = aux_sym_1376 k x f / aux_sym_1376 k x z := fun f => by
    rw [aux_eq_lem_9095 hx.isSeparating hzs f, mul_div_cancel_left₀ _ hw0]
  refine ⟨hz, hzs, hs, fun f hf => ?_, fun f hf => ?_⟩
  · rw [hquot]
    exact (aux_eq_lem_11679 (hx.fld_69 f hf) hw).1
  · rw [hquot, (aux_eq_lem_11679 (hx.fld_69 f hf) hw).2, hx.fld_2805 f hf, hx.fld_2805 z hz,
      aux_eq_lem_9095 hx.fld_1760 hs (R.aux_sym_269 f),
      mul_div_cancel_left₀ _ ((aux_iff_lem_1412 hx.fld_1760).1 hs)]

theorem AuxNs168.aux_lem_18100 [CharZero k] (h : R.AuxNs168) {z : L}
    (hs : auxDef_12956 aux_sym_1352 (R.aux_sym_269 z)) : R.AuxNs456 z := by
  obtain ⟨x, hx⟩ := h.aux_exists_lem_234
  have hz : z ∈ R.W := by
    by_contra hz
    rw [aux_eq_zero_lem_384 hz] at hs
    exact hs.1 isAlgebraic_zero
  exact hx.aux_lem_617 hz hs

theorem AuxNs6404.aux_exists_lem_234 [CharZero k] {K : Type} [Field K] [Algebra K L] (h : R.AuxNs6404 K) :
    ∃ z : K, R.AuxNs456 (algebraMap K L z) := by
  obtain ⟨x0, hx0⟩ := h.fld_1539
  have hg : R.AuxNs168 := ⟨⟨_, hx0⟩, h.aux_sym_9579⟩
  obtain ⟨x, hx⟩ := hg.aux_exists_lem_234
  obtain ⟨f, hf⟩ : ∃ f : K, aux_sym_1376 aux_sym_1352 (R.aux_sym_269 x) (R.aux_sym_269 (algebraMap K L f)) ≠ 0 := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    have aux_sym_5181 : ∀ b ∈ adjoin aux_sym_1352 (Set.range fun f : K => R.aux_sym_269 (algebraMap K L f)),
        aux_sym_1376 aux_sym_1352 (R.aux_sym_269 x) b = 0 := by
      intro b hb
      induction hb using IntermediateField.adjoin_induction with
      | mem b hb =>
        obtain ⟨f, rfl⟩ := hb
        exact aux_sym_3246 f
      | algebraMap a => exact (aux_sym_1376 aux_sym_1352 (R.aux_sym_269 x)).map_algebraMap a
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | inv a _ ha => rw [Derivation.leibniz_inv, ha, smul_zero]
      | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    have h1 := aux_sym_5181 (R.aux_sym_269 x) (by rw [h.aux_sym_5582]; exact IntermediateField.mem_top)
    rw [aux_eq_lem_14274 hx.fld_1760] at h1
    exact one_ne_zero h1
  exact ⟨f, hg.aux_lem_18100 ((aux_iff_lem_1412 hx.fld_1760).2 hf)⟩

end AuxNs353

end aux_sym_5167.aux_sym_3096
