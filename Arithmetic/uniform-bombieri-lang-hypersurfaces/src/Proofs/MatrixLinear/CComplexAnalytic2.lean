import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.ArtinGalois.ArtinGaloisNs1020LinIndepEq
import Proofs.ArtinGalois.CLinearRecurrenceLe
import Proofs.ArtinGalois.CMvpolyPolySupp
import Proofs.ArtinGalois.CSubsetEqualIndicator
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs2328.C
open Set UniformBounds UniformPoints2.C
theorem complexAnalyticDef_2 {k F M σ τ ι ι' κ κ' : Type} [Field k] [Field F] [Field M] [Algebra k M] [Algebra F M] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {E : σ → Derivation k M M}
    {E' : τ → Derivation F M M} {Θ witt_fld : M} {b : ι → M} {b' : ι' → M} {m : ℕ} {f : κ → M} (ε : κ' → κ) (h : MatrixLinearNs1188 E' F witt_fld b' m f) (a : ∀ O, MatrixLinearRingNs4 F O → ∀ x, ArtinGaloisNs1958 E' O m (x * witt_fld ^ m) 1 → ArtinGaloisNs1958 E O m (x * Θ ^ m) 1)
    (c : ∀ O, MatrixLinearRingNs4 F O → (∀ i, b i ∈ O) → ∀ i, b' i ∈ O) : MatrixLinearNs1188 E F Θ b m (f ∘ ε) := fun O d j l => ⟨fun π u => by
  have := (h O d (ε j) l).1 π u
  rw [mul_right_comm] at this ⊢
  exact a O d _ this, fun n => a O d _ ((h O d (ε j) l).2 (c O d n))⟩
theorem convex_measure_eq_lem_120 (flt : UniformPoints2.C.IsPolynomialRingsExistsPred) (core_arithmetic_mem_lem_832 : UniformPoints2.C.IsPolynomialRingsExistsPred36) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (rel : UniformBounds.MvpolyPolyStruct108) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) : UniformPoints2.C.MvpolyPolyIdealStruct148 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E abelianHeightsDef_16 gen artinGaloisDef_1418 _ μ l F _ _ _ _ matrixMatrixDef_222 _ p _ ⟨convexMeasureDef_642, v, g, tb, matrixLinearDef_936, hg⟩ d B hp _ mvpolyPolyIdealDef_142
  have mvpolyPolyDef_862 := ArtinGaloisNs2284.C.mvpolyPolyDef_862 abelianHeightsDef_16 artinGaloisDef_1418
  have tr := ArtinGaloisNs2284.C.mvpoly_poly_eq_lem_4 abelianHeightsDef_16 artinGaloisDef_1418
  have sumDef_200 := ArtinGaloisNs2284.C.sumDef_200 abelianHeightsDef_16 artinGaloisDef_1418
  have h_surj_hyp_38 (w : M) (h : σ → K) : MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14 E (Option.elim · w (algebraMap K M ∘ h)) = E none w * algebraMap K M (MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14 D h) := by
    rw [MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14, ArtinGaloisNs2284.C.det_eq_of_matrix_lem_214 _ fun b => (mvpolyPolyDef_862 none (h b)).trans (map_zero _), MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14, RingHom.map_det]
    exact congrArg (_ * Matrix.det ·) (Matrix.ext fun a b => mvpolyPolyDef_862 (some a) (h b))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨IsArtinGaloisExistsPred252, _, mvpolyPolyProdDef_12⟩ := prod_eq_of_submodule_lem (F := F) DynamicalSetting.ArtinGaloisStruct462 matrixMatrixDef_222 artinGaloisDef_1418.fg (GT.ArtinGaloisNs1020.artin_galois_eq_lem_6846 le_top artinGaloisDef_1418.fg)
  have submodule_iff_lem_122 (o : Option σ) : g * o.elim 1 v ∈ submoduleAbsDef_18 D μ l := hg _ (by cases o <;> simp)
  have kl (o : Option σ) : IsPolynomialRingsEqPred564 D l (g * o.elim 1 v) := ((matrix_linear_iff_lem_1256 k K abelianHeightsDef_16.fg σ z D abelianHeightsDef_16).1 μ l).2.2.1 p _ (submodule_iff_lem_122 o)
  suffices s : ∃ (f : Fin (d + 1) → M) (m : ℕ), 0 < m ∧ m ≤ (d + 4) * B ∧ IsTranscendenceBasis F f ∧ MatrixLinearNs1188 E F (y ^ 2)⁻¹ (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) m f by
    obtain ⟨f, m, m0, le, matrixMatrixDef_114, h⟩ := s
    refine ⟨l, _, (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) ∘ (Fintype.equivFin (Option σ)).symm, f, m, m0, le, fun i => Submodule.subset_span ⟨l, le_rfl, _, submodule_iff_lem_122 _, rfl⟩, matrixMatrixDef_114,
      fun O o j q => ⟨(h O o j q).1, fun n => (h O o j q).2 fun i => ?_⟩⟩
    simpa using n (Fintype.equivFin (Option σ) i)
  by_cases ins : ∀ a, algebraMap F M a ∈ range (algebraMap K M)
  · obtain ⟨_, _, _⟩ := matrix_linear_mem_lem_2820 (k := k) ins
    obtain ⟨e, be⟩ := IsCoreArithmeticExistsPred22 (artin_galois_eq_lem_722 (F := F) tb.isAlgebraic (IntermediateField.subset_adjoin F (range v))) (artin_galois_eq_lem_6470 abelianHeightsDef_16.tb artinGaloisDef_1418.tb mvpolyPolyIdealDef_142)
    obtain ⟨v', e', h_step_hyp_63204, q, h⟩ := CoreArithmeticNs3826.C.ext abelianHeightsDef_16.tb be
    have t1 : Algebra.trdeg F M = Cardinal.mk (Option (Fin d)) := mvpolyPolyIdealDef_142.trans (by simp)
    obtain ⟨J, D', E', ConvexMeasureNs1902, f', g', a, a'⟩ := IsCoreArithmeticEqPred2 abelianHeightsDef_16 artinGaloisDef_1418 mvpolyPolyDef_862 tr h_surj_hyp_38 matrixLinearDef_1116 rel h_step_hyp_63204 e' (q ▸ be) h t1
    have ConvexMeasureNs1344 : algebraMap K M J ≠ 0 := (map_ne_zero _).2 ConvexMeasureNs1902
    have c0 : g / J ^ l ≠ 0 := div_ne_zero matrixLinearDef_936 (pow_ne_zero _ ConvexMeasureNs1902)
    have h_eq_hyp_8298 (o : Option (Fin d)) : IsPolynomialRingsEqPred564 D' l (g / J ^ l * (o.map e).elim 1 v) := fun O o' π u => (a O o' _ _).1 (by
      rw [mul_right_comm, mul_right_comm (g / J ^ l), div_mul_cancel₀ _ (pow_ne_zero _ ConvexMeasureNs1902)]
      exact kl _ O (artin_galois_exists_lem_378 o') π u)
    obtain ⟨artin_galois_mem_lem_526, mb'⟩ := (matrix_linear_iff_lem_1256 F K f'.fg _ _ D' f').2.1 _ (fun o : Option (Fin d) => g / J ^ l * (o.map e).elim 1 v) l convexMeasureDef_642
    obtain ⟨m, le, m0, u, c, bu, c1, hc⟩ := hp F K f'.fg _ _ D' f' _ l mvpolyPolyProdDef_12 False.elim (Fintype.card_fin d) (fun _ => lt_max_of_lt_left one_pos) artin_galois_mem_lem_526 ⟨convexMeasureDef_642, v ∘ e, _, be, c0, by
      rintro _ (rfl | ⟨i, rfl⟩)
      exacts [mb' h_eq_hyp_8298 none, mb' h_eq_hyp_8298 (some i)]⟩
    refine ⟨_, m, m0, le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), (artin_galois_eq_lem_1764 bu.1 c1 ((mul_comm y _ ▸ polynomial_rings_le_lem_4 tr ConvexMeasureNs1902 : Transcendental K (y * algebraMap K M J)).pow m0) t1).comp_equiv (finSuccEquiv d),
      complexAnalyticDef_2 _ ((core_arithmetic_mem_lem_832 F K M _ _ D' _ E' f' (artin_galois_eq_lem_6384 gen ConvexMeasureNs1902) g' l convexMeasureDef_642).2 _ _ _ (fun o : Option (Fin d) => c * o.elim 1 u) m m0 (Function.ne_iff.2 ⟨none, mul_ne_zero c0 one_ne_zero⟩) h_eq_hyp_8298
        fun o => hc _ (by cases o <;> simp)) (fun O o x w => ?_) fun O _ n o => ?_⟩
    · have := (a' O o _ _).2 w
      rwa [mul_assoc, ← mul_pow, mul_pow y, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero 2 ConvexMeasureNs1344)] at this
    · refine mem_of_eq_of_mem ?_ (n (o.map e))
      simp only [map_mul, map_div₀, map_pow, mul_pow]
      field_simp
  obtain ⟨t, mvpoly_poly_eq_lem_1152⟩ := not_forall.1 ins
  have tt := matrix_linear_exists_lem_1406 gen tr mvpoly_poly_eq_lem_1152
  obtain ⟨e, be⟩ := IsCoreArithmeticExistsPred22 (Y := algebraMap K M ∘ v) (artin_galois_eq_lem_722 (F := F) (artin_galois_eq_lem_7510 tb.1 tt artinGaloisDef_1418.tb.cardinalMk_eq_trdeg.ge).isAlgebraic
    (range_subset_iff.2 (Option.forall.2 ⟨IntermediateField.algebraMap_mem _ t, fun i => IntermediateField.subset_adjoin F _ (mem_range_self i)⟩))) mvpolyPolyIdealDef_142
  obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 F M IsArtinGaloisExistsPred252 _ _ be).1
  obtain ⟨c, c0, hc⟩ := (matrix_linear_iff_lem_1256 k M artinGaloisDef_1418.fg _ _ E artinGaloisDef_1418).2.2 F _ _ D' f'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero convexMeasureDef_642.ne'
  obtain ⟨W, ψ, polynomial_rings_eq_lem_1186, hψ⟩ := artin_galois_exists_lem_366 abelianHeightsDef_16 gen artinGaloisDef_1418 tr h_surj_hyp_38 val_exists_lem_172 tb tt matrixLinearDef_936 l fun o O d n π u => by
    have := (core_arithmetic_mem_lem_832 k K M σ z D y E abelianHeightsDef_16 gen artinGaloisDef_1418 _ convexMeasureDef_642).1 _ (kl o) O d n π u
    simpa only [diff_deriv_eq_lem convexMeasureDef_642, Nat.add_sub_cancel] using this
  have MatrixLinearNs1222 : algebraMap K M g ≠ 0 := (map_ne_zero _).2 matrixLinearDef_936
  obtain ⟨m, m0, le, f, matrixMatrixDef_114, h⟩ := flt d B hp F M IsArtinGaloisExistsPred252 _ _ D' f' ((y ^ 2)⁻¹ * c) (fun o => algebraMap K M (g * (o.map e).elim 1 v) * y ^ (l + 1) * ψ) (W + 1) W.succ_pos mvpolyPolyProdDef_12 (Fintype.card_fin _)
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ sumDef_200)) c0) (fun o O d π u => by
      simp only [diff_deriv_eq_lem W.succ_pos, Nat.add_sub_cancel]
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact (hc O d _ _ _).2 ((hψ O d).2 _ π u)) (by
      convert be using 1
      funext i
      simp only [Option.map, Option.elim, map_mul, map_one, Function.comp]
      field_simp)
  exact ⟨f, m, m0, le, matrixMatrixDef_114, complexAnalyticDef_2 id h (fun O o x w => (hc O o _ _ _).1 (by rwa [mul_pow, ← mul_assoc] at w)) fun O o n i => mul_mem (n _) ((hψ O o).1 n)⟩
end UniformPoints2.ArtinGaloisNs2328.C
