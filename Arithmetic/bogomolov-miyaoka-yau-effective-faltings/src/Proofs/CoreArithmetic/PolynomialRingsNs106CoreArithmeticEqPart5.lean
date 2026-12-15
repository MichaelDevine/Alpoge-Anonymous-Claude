import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

private theorem core_arithmetic_eq_lem_9328 (cl : LinearRecurrenceNs64) (hD : CoreArithmeticNs1114) {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (Y : Frame k F) (R : Place k F) {t : F} (ht : Y.D t = 1) (h : R.nat_deg_exists_lem t ≠ 0) : Y.K R = R.nat_deg_exists_lem t - 1 := by
  have hz := R.matrix_linear_exists_lem_1188 cl.val_fld_3306
  obtain ⟨h0, hK⟩ := Y.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 R hz
  have := (((hD k F Y R _ hz).1 0 _ (matrix_linear_eq_lem_294 ((Y.D R.polynomial_rings_exists_lem_18)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.artin_galois_eq_zero_lem_10 cl.val_eq_lem_308]) t h).2
  rw [hK, ← R.artin_galois_eq_lem_9850 cl.val_eq_lem_308 h0, ← this]
  simp [ht]

private theorem core_arithmetic_prop_of_inj_lem (cl : LinearRecurrenceNs64) {k F E : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] [Field E]
    [Algebra k E] [MatrixLinearNs232 k E] {x : F} (hx : ∀ c, x ≠ algebraMap k F c) (i : F →ₐ[k] E) (w : Place k E) :
    ∃ y : Place k F, (∀ f, w.suppSumProdDef 0 (i f) ↔ y.suppSumProdDef 0 f) ∧ ∀ f, y.suppSumProdDef 1 f → w.suppSumProdDef 1 (i f) := by
  have coeff_ne_zero_of_val_lem : w.R.comap i.toRingHom ≠ ⊤ := fun h => by
    have all : ∀ f, w.suppSumProdDef 0 (i f) := fun f =>
      (cl.val_fld_892 k E w _).1 (ValuationSubring.mem_comap.1 (h ▸ ValuationSubring.mem_top f))
    have h0 : i (x - algebraMap k F (w.val (i x))) ≠ 0 := (map_ne_zero i).2 (sub_ne_zero.2 (hx _))
    have h1 := w.core_arithmetic_eq_lem_11278 cl (all x)
    have h2 := all (x - algebraMap k F (w.val (i x)))⁻¹
    rw [← i.commutes, ← map_sub, w.matrix_linear_iff_lem_570 h0] at h1
    rw [map_inv₀, w.matrix_linear_iff_lem_570 (inv_ne_zero h0), w.artin_galois_eq_lem_9850 cl.val_eq_lem_308 h0] at h2
    omega
  let y : Place k F := ⟨_, fun c => ValuationSubring.mem_comap.2 (by simpa using w.prop_fld_770 c), coeff_ne_zero_of_val_lem⟩
  have up : ∀ f, w.suppSumProdDef 0 (i f) ↔ y.suppSumProdDef 0 f := fun f => by
    rw [← cl.val_fld_892, ← cl.val_fld_892]
    rfl
  refine ⟨y, up, fun f hf => ?_⟩
  by_cases h0 : f = 0
  · exact Or.inl (by simp [h0])
  have h1 : i f ≠ 0 := by simpa using h0
  have := (up f⁻¹).not
  rw [map_inv₀, w.matrix_linear_iff_lem_570 (inv_ne_zero h1), y.matrix_linear_iff_lem_570 (inv_ne_zero h0), w.artin_galois_eq_lem_9850 cl.val_eq_lem_308 h1,
    y.artin_galois_eq_lem_9850 cl.val_eq_lem_308 h0] at this
  rw [y.matrix_linear_iff_lem_570 h0] at hf
  exact Or.inr (by omega)

theorem core_arithmetic_ne_lem_220 : IsMatrixLinearEqPred128 := by
  intro cl hD k F _ _ _ _ X E _ _ _ i θ coeff_ne_zero_of_val_lem
  have hx : ∀ c, X.x ≠ algebraMap k F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have hx' : ∀ c, θ X.x ≠ algebraMap k E c := fun c h => hx c (θ.injective (h.trans (θ.commutes c).symm))
  obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 coeff_ne_zero_of_val_lem
  have core_arithmetic_eq_zero_lem_46 : i f ≠ 0 := by
    rw [map_ne_zero]
    rintro rfl
    simp at hf
  obtain ⟨D, hD1⟩ := cl.val_fld_2444 k E _ hx'
  let Y : Frame k E := ⟨θ X.x, D, hD1⟩
  have := cl.val_fld_5518 k E
  obtain ⟨w, hw⟩ := ((Y.K.support.finite_toSet.union (cl.val_fld_6160 k E _ (by simpa using hx' 0 : θ X.x ≠ 0))).union
    ((cl.val_fld_6160 k E _ core_arithmetic_eq_zero_lem_46).union (cl.val_fld_6160 k E _ (sub_ne_zero.2 hf)))).exists_notMem
  simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_setOf_eq, not_or, not_not] at hw
  obtain ⟨⟨abelianHeightsDef_260, complexAnalyticDef_38⟩, complexAnalyticDef_128, complexAnalyticDef_66⟩ := hw
  obtain ⟨y, sumDef_200, core_arithmetic_le_lem_1694⟩ := core_arithmetic_prop_of_inj_lem cl hx i w
  obtain ⟨y', core_arithmetic_exists_lem_504, h_step_hyp_30708⟩ := core_arithmetic_prop_of_inj_lem cl hx θ w
  refine ⟨y, fun d a a' ⟨hl, hp, hreg⟩ hi hθ => ?_⟩
  have h_step_hyp_19990 : y' ≠ y := by
    rintro rfl
    have h := y'.core_arithmetic_eq_lem_11278 cl ((sumDef_200 f).1 (Or.inr complexAnalyticDef_128.ge))
    have := w.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 (core_arithmetic_le_lem_1694 _ h) (h_step_hyp_30708 _ h)
    simp only [map_sub, AlgHom.commutes, sub_sub_sub_cancel_right, w.matrix_linear_iff_lem_570 (sub_ne_zero.2 hf)] at this
    omega
  have hl' : ConvexMeasureNs256 d a' := fun c => by rw [← i.commutes, hi, hl c, i.commutes]
  have h1 := (w.matrix_linear_iff_lem_570 (sub_ne_zero.2 (hx' _))).1 (w.core_arithmetic_eq_lem_11278 cl (Or.inr complexAnalyticDef_38.ge))
  have h2 := core_arithmetic_eq_lem_9328 cl hD Y w (t := θ X.x - algebraMap k E (w.val (θ X.x))) (by simp [Y, hD1]) (by omega)
  have h3 : y'.suppSumProdDef 0 (a X.x) := ((hD k F X y' _ (y'.matrix_linear_exists_lem_1188 cl.val_fld_3306)).1 d a hl).2.1 (hreg y' h_step_hyp_19990) _
    ((core_arithmetic_exists_lem_504 _).1 (Or.inr complexAnalyticDef_38.ge))
  have h4 := ((hD k E Y w (θ X.x - algebraMap k E (w.val (θ X.x))) (by omega)).1 d a' hl').2.1 (by
    rw [map_sub, hθ, hl']
    exact w.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 ((core_arithmetic_exists_lem_504 _).2 h3) (w.artin_galois_eq_lem_1500 cl.val_fld_270 _)) (i y.polynomial_rings_exists_lem_18)
    ((sumDef_200 _).2 (Or.inr (by rw [y.matrix_linear_exists_lem_1188 cl.val_fld_3306]; norm_num)))
  rw [hi, sumDef_200] at h4
  rcases h4 with h | h
  · rw [h, y.artin_galois_eq_zero_lem_4] at hp
    omega
  · omega

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
