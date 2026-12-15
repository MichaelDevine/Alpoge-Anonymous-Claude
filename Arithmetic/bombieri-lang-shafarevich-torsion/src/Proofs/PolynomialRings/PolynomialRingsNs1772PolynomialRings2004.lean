import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.PolynomialRings.EffectiveFormDerivExistsPred14
import Proofs.ArtinGalois.CoreArithmeticNs1124ArtinGaloisEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs1772PolynomialRingsMem
import Proofs.PolynomialRings.PolynomialRingsNs1772CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs1772
open MvPolynomial IntermediateField Set
open SmoothHypersurfaces.EffectiveForm (IsArtinGaloisExistsPred460 WittSubspaceNs1056)
open ArtinGaloisNs3042 (polyIdealPrimeDef)

theorem polynomial_rings_prop_lem_2004 {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K}
    (h : PolynomialRingsNs2228 m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f)) : PolynomialRingsNs2228 m κ ξ η f := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, (map_ne_zero φ).1 c, fun o => ⟨(SmoothHypersurfaces.EffectiveForm.MatrixLinearNs1582.mvpoly_poly_exists_of_ideal_prime_lem φ _).1 ?_, (SmoothHypersurfaces.EffectiveForm.MatrixLinearNs1582.mvpoly_poly_ne_zero_lem_320 φ).1 ?_⟩, fun o => (SmoothHypersurfaces.EffectiveForm.MatrixLinearNs1582.mvpoly_poly_ne_zero_lem_320 φ).1 ?_⟩
  · rw [Sum.comp_elim]
    exact (d o).1
  · rw [Sum.comp_elim]
    exact (d o).2
  · rw [Sum.comp_elim]
    exact e o
theorem polynomial_rings_eq_lem_2670 {K L : Type} [Field K] [Field L] (φ : K →+* L) {C : ℕ} (N : ℕ) (κ : Fin C → K) (e : ℕ → K) (i : ℕ) : IsConvexMeasureExistsPred2 N (φ ∘ κ) (φ ∘ e) i = φ ∘ IsConvexMeasureExistsPred2 N κ e i :=
  funext fun j => by simp [IsConvexMeasureExistsPred2]

theorem polynomial_rings_eq_lem_3938 (up : UniformPoints2.TensorLiouvilleNs96) : UniformPoints2.IsPolynomialRingsEqPred946 := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f _ l artin_galois_eq_lem_276 Ω _ _ ρ e matrix_linear_nonempty_lem_12 id => ?_⟩
  obtain ⟨top, tb, ind, hy, polynomial_rings_exists_of_coeff_lem_6⟩ := artin_galois_eq_lem_276
  obtain ⟨F, _, _, cl, submoduleDef_248, matrix_linear_le_lem_368, hS⟩ := small ((countable_range κ).union (countable_range (ρ ∘ e)))
  obtain ⟨_, _⟩ := tow F k K
  obtain ⟨_, _⟩ := tow F k L
  choose inf_place_fld_8 h_step_hyp_62068 using fun i => hS (Or.inl (mem_range_self i))
  obtain ⟨Ω₀, _, h_step_hyp_39318, ρ₀, e₀, complexAnalyticDef_42⟩ := core_arithmetic_prop_lem_2 ρ (algebraMap F k) e fun n => hS (Or.inr (mem_range_self n))
  clear hS
  obtain rfl : κ = algebraMap F k ∘ inf_place_fld_8 := funext fun i => (h_step_hyp_62068 i).symm
  obtain ⟨K₀, _, _, iK, h_eq_hyp_66, rfl, linear_recurrence_mem_lem_136, -⟩ := gen F η
  obtain ⟨L₀, _, _, iL, h_poly_hyp_58, rfl, -, h_step_hyp_45276⟩ := gen F ξ
  have e1 : ∀ (W : IntermediateField F L) i, (algebraMap k L ∘ algebraMap F k ∘ inf_place_fld_8) i ∈ W := fun W i => by
    have := W.algebraMap_mem (inf_place_fld_8 i)
    rwa [IsScalarTower.algebraMap_apply F k L] at this
  obtain ⟨j₀, hj⟩ := computable_abs_exists_lem ((j.restrictScalars F).comp iK) iL linear_recurrence_mem_lem_136 fun o => polynomial_rings_mem_lem_276 (hy.2.2.2.1 o).2 _ (Sum.rec (e1 _) fun i => ⟨h_poly_hyp_58 i, rfl⟩)
  choose f₀ coreArithmeticDef_570 using fun o => polynomial_rings_mem_lem_276 (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (e1 _) fun i => ⟨h_eq_hyp_66 i, rfl⟩)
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
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  have : CharZero Ω₀ := h_step_hyp_39318.charZero
  have e2 : ∀ i P, aeval (IsConvexMeasureExistsPred2 N (algebraMap F k ∘ inf_place_fld_8) (ρ ∘ e) i) (map (algebraMap F k) P) = algebraMap F k (aeval (IsConvexMeasureExistsPred2 N inf_place_fld_8 (ρ₀ ∘ e₀) i) P) := fun i P => by
    rw [complexAnalyticDef_42, polynomial_rings_eq_lem_2670]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_668 k (Algebra.ofId F k) _ P
  obtain ⟨n, hn, P, IsPrimeCardLePred, coeffDef_30, hP⟩ := H σ F K₀ L₀ j₀ m C N s r inf_place_fld_8 h_poly_hyp_58 h_eq_hyp_66 f₀ (IsCoreArithmeticEqPred10 L₀) l ⟨linear_recurrence_mem_lem_136, h_step_hyp_17056, h_step_hyp_22402, hy₀, fun o p => polynomial_rings_exists_of_coeff_lem_6 o (up F k K K₀ iK cl fr _ _ m _ p)⟩ Ω₀ ρ₀ e₀
    (UniformBounds.CoreArithmeticNs1124.artin_galois_eq_lem_6186 h_step_hyp_39318.toRatAlgHom matrix_linear_nonempty_lem_12) fun i P p => (map_eq_zero (algebraMap F k)).1 ((e2 i P).symm.trans (id i (show aeval (iL ∘ h_poly_hyp_58) (map (algebraMap F k) P) = 0 by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_668, show aeval h_poly_hyp_58 P = 0 from p, map_zero])))
  refine ⟨n, hn, map (algebraMap F k) P, fun p => IsPrimeCardLePred ((map_eq_zero iL).1 ((polynomial_rings_eq_of_mvpoly_poly_lem_668 k iL h_poly_hyp_58 P).symm.trans p)), ?_, fun i p => (e2 i P).trans ?_⟩
  · exact (Finset.sup_mono (support_map_subset _ P)).trans coeffDef_30
  · exact (map_eq_zero _).2 (hP i p)
end UniformPoints2.PolynomialRingsNs1772
