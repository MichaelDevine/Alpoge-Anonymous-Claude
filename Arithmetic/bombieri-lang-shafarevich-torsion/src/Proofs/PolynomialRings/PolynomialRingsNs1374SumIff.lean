import Proofs.ArtinGalois.UniformPoints2SuppSum
import Proofs.PolynomialRings.PolynomialRingsNs1772PolynomialRings2004

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs1374
open MvPolynomial IntermediateField Set UniformPoints2.PolynomialRingsNs1772
open SmoothHypersurfaces.EffectiveForm (IsArtinGaloisExistsPred460 WittSubspaceNs1056)
open ArtinGaloisNs3042 (polyIdealPrimeDef)
variable {F k K L L₀ : Type} [Field F] [Field k] [Field K] [Field L] [Field L₀] [CharZero F] [IsAlgClosed F] [Algebra F k] [Algebra k K] [Algebra k L] [Algebra F L] [IsScalarTower F k L]
  [Algebra F L₀] (iL : L₀ →ₐ[F] L) {j : K →ₐ[k] L} {m C N s r : ℕ} {inf_place_fld_8 : Fin C → F} {h_poly_hyp_58 : Fin N → L₀} {f : Option (Fin r) → K}
omit [CharZero F] [IsAlgClosed F] in
theorem sum_iff_lem (W : IntermediateField F L) (i : Fin C) : (algebraMap k L ∘ algebraMap F k ∘ inf_place_fld_8) i ∈ W := by
  have := W.algebraMap_mem (inf_place_fld_8 i)
  rwa [IsScalarTower.algebraMap_apply F k L] at this
theorem matrix_linear_prop_of_matrix_lem (up : UniformPoints2.TensorLiouvilleNs96) [Algebra F K] [IsScalarTower F k K] {K₀ : Type} [Field K₀] [Algebra F K₀] (iK : K₀ →ₐ[F] K) (j₀ : K₀ →ₐ[F] L₀) (hj : ∀ a, iL (j₀ a) = j (iK a))
    {h_eq_hyp_66 : Fin s ⊕ Fin r → K₀} (linear_recurrence_mem_lem_136 : adjoin F (range h_eq_hyp_66) = ⊤) (artin_galois_eq_lem_276 : CombinatoricsGraphNs884 m (algebraMap F k ∘ inf_place_fld_8) (iL ∘ h_poly_hyp_58) j (iK ∘ h_eq_hyp_66) f) : ∃ f₀, CombinatoricsGraphNs884 m inf_place_fld_8 h_poly_hyp_58 j₀ h_eq_hyp_66 f₀ := by
  obtain ⟨top, tb, ind, hy, polynomial_rings_exists_of_coeff_lem_6⟩ := artin_galois_eq_lem_276
  choose f₀ coreArithmeticDef_570 using fun o => polynomial_rings_mem_lem_276 (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (sum_iff_lem _) fun i => ⟨h_eq_hyp_66 i, rfl⟩)
  obtain rfl : f = iK ∘ f₀ := funext fun o => (j.injective (coreArithmeticDef_570 o)).symm
  have hy₀ : PolynomialRingsNs2228 m (algebraMap F L₀ ∘ inf_place_fld_8) h_poly_hyp_58 (j₀ ∘ h_eq_hyp_66) (j₀ ∘ f₀) := polynomial_rings_prop_lem_2004 (iL : L₀ →+* L) (by
    rw [show (iL : L₀ →+* L) ∘ algebraMap F L₀ ∘ inf_place_fld_8 = algebraMap k L ∘ algebraMap F k ∘ inf_place_fld_8 from funext fun i => (iL.commutes _).trans (IsScalarTower.algebraMap_apply F k L _),
      show (iL : L₀ →+* L) ∘ j₀ ∘ h_eq_hyp_66 = j ∘ iK ∘ h_eq_hyp_66 from funext fun i => hj _, show (iL : L₀ →+* L) ∘ j₀ ∘ f₀ = j ∘ iK ∘ f₀ from funext fun i => hj _]
    exact hy)
  have h_step_hyp_17056 : IsTranscendenceBasis F (h_eq_hyp_66 ∘ .inr) := polynomial_rings_prop_lem_764 (mvpoly_poly_eq_lem_2302 (K := k) iK tb.1) linear_recurrence_mem_lem_136 fun o =>
    polynomial_rings_eq_lem_3748 (y := Sum.elim (algebraMap F K₀ ∘ inf_place_fld_8) (h_eq_hyp_66 ∘ .inr)) ((SmoothHypersurfaces.EffectiveForm.MatrixLinearNs1582.mvpoly_poly_exists_of_ideal_prime_lem (j₀ : K₀ →+* L₀) _).1 (by
      rw [Sum.comp_elim, show (j₀ : K₀ →+* L₀) ∘ algebraMap F K₀ ∘ inf_place_fld_8 = algebraMap F L₀ ∘ inf_place_fld_8 from funext fun i => j₀.commutes _]
      exact (hy₀.2.2.2.1 o).1)) _ (Sum.rec (fun i => IntermediateField.algebraMap_mem _ (inf_place_fld_8 i)) fun i => subset_adjoin F _ (mem_range_self i))
  have fr : UniformBounds.WittSubspaceNs64 k iK := ⟨top_le_iff.1 (top ▸ adjoin.mono _ _ _ (range_comp_subset_range _ _)), tb.cardinalMk_eq_trdeg.symm.trans h_step_hyp_17056.cardinalMk_eq_trdeg⟩
  have h_step_hyp_22402 : AlgebraicIndependent F fun i => f₀ (some i) / f₀ none := mvpoly_poly_eq_lem_2302 (K := k) iK (by
    rw [show (iK ∘ fun i => f₀ (some i) / f₀ none) = fun i => (iK ∘ f₀) (some i) / (iK ∘ f₀) none from funext fun i => map_div₀ iK _ _]
    exact ind)
  exact ⟨f₀, linear_recurrence_mem_lem_136, h_step_hyp_17056, h_step_hyp_22402, hy₀, fun o p => polynomial_rings_exists_of_coeff_lem_6 o (up F k K K₀ iK inferInstance fr _ _ m _ p)⟩
theorem deriv_norm_integral_le_lem_2 (up : UniformPoints2.TensorLiouvilleNs96) {η : Fin s ⊕ Fin r → K} (artin_galois_eq_lem_276 : CombinatoricsGraphNs884 m (algebraMap F k ∘ inf_place_fld_8) (iL ∘ h_poly_hyp_58) j η f) : ∃ (W : IntermediateField F L₀) (h_eq_hyp_66 : Fin s ⊕ Fin r → W) (f₀ : Option (Fin r) → W),
    CombinatoricsGraphNs884 m inf_place_fld_8 h_poly_hyp_58 W.val h_eq_hyp_66 f₀ ∧ (∀ o, iL (h_eq_hyp_66 o) = j (η o)) ∧ (∀ a ∈ W, ∃ b, j b = iL a) ∧ ∀ P, P ∈ polyIdealPrimeDef F h_eq_hyp_66 ↔ map (algebraMap F k) P ∈ polyIdealPrimeDef k η := by
  obtain ⟨_, _⟩ := tow F k K
  choose η₁ e using fun o => polynomial_rings_mem_lem_276 (artin_galois_eq_lem_276.2.2.2.1.2.2.2.1 o).2 iL.fieldRange (Sum.rec (sum_iff_lem _) fun i => ⟨h_poly_hyp_58 i, rfl⟩)
  obtain ⟨W, h_eq_hyp_66, rfl, linear_recurrence_mem_lem_136⟩ : ∃ (W : IntermediateField F L₀) (h_eq_hyp_66 : Fin s ⊕ Fin r → W), η₁ = W.val ∘ h_eq_hyp_66 ∧ adjoin F (range h_eq_hyp_66) = ⊤ := by
    refine ⟨adjoin F (range η₁), fun t => ⟨η₁ t, subset_adjoin F _ (mem_range_self t)⟩, rfl, ?_⟩
    apply IntermediateField.map_injective (adjoin F (range η₁)).val
    rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  obtain ⟨iK, hj⟩ := computable_abs_exists_lem (iL.comp W.val) (j.restrictScalars F) linear_recurrence_mem_lem_136 fun o => ⟨η o, (e o).symm⟩
  obtain rfl : η = iK ∘ h_eq_hyp_66 := funext fun o => j.injective ((e o).symm.trans (hj (h_eq_hyp_66 o)).symm)
  obtain ⟨f₀, d⟩ := matrix_linear_prop_of_matrix_lem (j := j) iL up iK W.val (fun a => (hj a).symm) linear_recurrence_mem_lem_136 artin_galois_eq_lem_276
  refine ⟨W, h_eq_hyp_66, f₀, d, e, fun a l => ⟨iK ⟨a, l⟩, hj ⟨a, l⟩⟩, fun P => ?_⟩
  change aeval h_eq_hyp_66 P = 0 ↔ aeval (iK ∘ h_eq_hyp_66) (map (algebraMap F k) P) = 0
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_668, _root_.map_eq_zero iK]

theorem polynomial_rings_eq_lem_1820 (up : UniformPoints2.TensorLiouvilleNs96) : UniformPoints2.IsArtinGaloisEqPred1764 := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ L _ _ m C N s r ξ W κ η f _ l artin_galois_eq_lem_276 => ?_⟩
  obtain ⟨F, _, _, cl, submoduleDef_248, matrix_linear_le_lem_368, hS⟩ := small (countable_range fun p : Fin (c σ + 1) × Fin C => κ p.1 p.2)
  obtain ⟨_, _⟩ := tow F k L
  choose inf_place_fld_8 h_step_hyp_62068 using fun i t => hS (mem_range_self (i, t))
  clear hS
  obtain rfl : κ = fun i => algebraMap F k ∘ inf_place_fld_8 i := funext fun i => funext fun t => (h_step_hyp_62068 i t).symm
  obtain ⟨L₀, _, _, iL, h_poly_hyp_58, rfl, -, h_step_hyp_45276⟩ := gen F ξ
  choose W₀ h_eq_hyp_66 f₀ d₀ e₁ e₂ e₃ using fun i => deriv_norm_integral_le_lem_2 iL up (artin_galois_eq_lem_276 i)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  obtain ⟨i, j, n, e, q⟩ := H σ F L₀ m C N s r h_poly_hyp_58 W₀ inf_place_fld_8 h_eq_hyp_66 f₀ (IsCoreArithmeticEqPred10 L₀) l d₀
  have le : ∀ {i j}, W₀ i = W₀ j → W i ≤ W j := fun {i j} e x h => by
    have u : adjoin k (range (η i)) ≤ (W j).comap (W i).val := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
      obtain ⟨b, p⟩ := e₂ j _ (e.le (h_eq_hyp_66 i o).2)
      exact (show (W i).val (η i o) ∈ W j from p.trans (e₁ i o) ▸ b.2))
    exact u (x := ⟨x, h⟩) ((artin_galois_eq_lem_276 i).1.ge mem_top)
  refine ⟨i, j, n, le_antisymm (le e) (le e.symm), q.imp (fun h o => (e₁ i o).symm.trans ((congrArg iL (h o)).trans (e₁ j o))) fun h p => h (Ideal.ext fun P => ?_)⟩
  rw [e₃, e₃, p]
end UniformPoints2.PolynomialRingsNs1374
