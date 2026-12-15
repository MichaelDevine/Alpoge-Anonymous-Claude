module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLtPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem ArtinGaloisNs92.artin_galois_eq_lem_4206 {x z : L} (hx : R.ArtinGaloisNs92 x) (hz : z ∈ R.W)
    (hs : IsDerivCoeffExistsPred2 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 z)) : R.artinGaloisDef_2 (matrixLinearDef_196 k x z) = 1 := by
  refine polynomial_rings_iff_of_val_lem_4.1 ?_
  rw [hx.prop_fld_2248 z hz]
  exact (artin_galois_iff_lem_552 hx.val_fld_4008).1 hs

theorem ArtinGaloisNs92.artin_galois_prop_lem_42 {x z : L} (hx : R.ArtinGaloisNs92 x) (hz : z ∈ R.W)
    (hs : IsDerivCoeffExistsPred2 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 z)) : R.ArtinGaloisNs92 z := by
  have hw := hx.artin_galois_eq_lem_4206 hz hs
  have hw0 : matrixLinearDef_196 k x z ≠ 0 := fun h => by simp [h] at hw
  have hzs : IsDerivCoeffExistsPred2 k z := (artin_galois_iff_lem_552 hx.isSeparating).2 hw0
  have hquot : ∀ f, matrixLinearDef_196 k z f = matrixLinearDef_196 k x f / matrixLinearDef_196 k x z := fun f => by
    rw [artin_galois_eq_lem_5720 hx.isSeparating hzs f, mul_div_cancel_left₀ _ hw0]
  refine ⟨hz, hzs, hs, fun f hf => ?_, fun f hf => ?_⟩
  · rw [hquot]
    exact (artin_galois_mem_lem_960 (hx.prop_fld_50 f hf) hw).1
  · rw [hquot, (artin_galois_mem_lem_960 (hx.prop_fld_50 f hf) hw).2, hx.prop_fld_2248 f hf, hx.prop_fld_2248 z hz,
      artin_galois_eq_lem_5720 hx.val_fld_4008 hs (R.combinatoricsGraphDef_30 f),
      mul_div_cancel_left₀ _ ((artin_galois_iff_lem_552 hx.val_fld_4008).1 hs)]

theorem ArtinGaloisNs20.artin_galois_prop_lem_1744 [CharZero k] (h : R.ArtinGaloisNs20) {z : L}
    (hs : IsDerivCoeffExistsPred2 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 z)) : R.ArtinGaloisNs92 z := by
  obtain ⟨x, hx⟩ := h.artin_galois_exists_lem_418
  have hz : z ∈ R.W := by
    by_contra hz
    rw [artin_galois_eq_zero_lem_152 hz] at hs
    exact hs.1 isAlgebraic_zero
  exact hx.artin_galois_prop_lem_42 hz hs

theorem ArtinGaloisNs2934.artin_galois_exists_lem_418 [CharZero k] {K : Type} [Field K] [Algebra K L] (h : R.ArtinGaloisNs2934 K) :
    ∃ z : K, R.ArtinGaloisNs92 (algebraMap K L z) := by
  obtain ⟨x0, hx0⟩ := h.prop_fld_1206
  have hg : R.ArtinGaloisNs20 := ⟨⟨_, hx0⟩, h.finrank_mem_lem_8⟩
  obtain ⟨x, hx⟩ := hg.artin_galois_exists_lem_418
  obtain ⟨f, hf⟩ : ∃ f : K, matrixLinearDef_196 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x) (R.combinatoricsGraphDef_30 (algebraMap K L f)) ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have det_exists_lem_30 : ∀ b ∈ adjoin coreArithmeticDef_352 (Set.range fun f : K => R.combinatoricsGraphDef_30 (algebraMap K L f)),
        matrixLinearDef_196 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x) b = 0 := by
      intro b hb
      induction hb using IntermediateField.adjoin_induction with
      | mem b hb =>
        obtain ⟨f, rfl⟩ := hb
        exact core_arithmetic_eq_lem_7230 f
      | algebraMap a => exact (matrixLinearDef_196 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)).map_algebraMap a
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | inv a _ ha => rw [Derivation.leibniz_inv, ha, smul_zero]
      | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    have h1 := det_exists_lem_30 (R.combinatoricsGraphDef_30 x) (by rw [h.artin_galois_eq_lem_5068]; exact IntermediateField.mem_top)
    rw [artin_galois_eq_lem_9070 hx.val_fld_4008] at h1
    exact one_ne_zero h1
  exact ⟨f, hg.artin_galois_prop_lem_1744 ((artin_galois_iff_lem_552 hx.val_fld_4008).2 hf)⟩

end MatrixLinearNs112

end Arithmetic2.CurveReduction
