import Proofs.ArtinGalois.PolynomialRingsNs1746SumExists8
set_option autoImplicit false

open UniformBounds Set IntermediateField
namespace ProjectiveVarieties.K

namespace PolynomialRingsNs148
variable {k K σ : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_exists_lem_16 (F : IntermediateField k K) {x : K} (h : Transcendental F x) : ∃ O : ValuationSubring K, (F : Set K) ⊆ O ∧ x ∉ O := by
  by_contra! c
  have m : x ∈ (integralClosure (Subring.closure (F.toSubfield.toSubring : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => c V.1 V.2
  rw [Subring.closure_eq] at m
  exact h (IsIntegral.isAlgebraic (R := F) m)

theorem artin_galois_exists_lem_586 [Fintype σ] [DecidableEq σ] {u : σ → K} (h : IsTranscendenceBasis k u) (i : σ) : ∃ O, IsMvpolyPolyValNeZeroPred k O u i := by
  have t : Transcendental (adjoin k (u '' {i}ᶜ)) (u i) := IntermediateField.transcendental_adjoin_iff.2 (h.1.transcendental_adjoin fun m => m rfl)
  obtain ⟨O, s, n⟩ := artin_galois_exists_lem_16 _ (x := (u i)⁻¹) fun a => t (IsAlgebraic.inv_iff.1 a)
  refine ⟨O, h, not_le.1 fun l => n ((O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l)), fun P p v => ?_⟩
  have m : MvPolynomial.aeval u P ∈ adjoin k (u '' {i}ᶜ) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d finrankDef_12 => mul_mem (IntermediateField.algebraMap_mem _ _) (prod_mem fun j matrix_linear_mem_of_norm_lem_8 => pow_mem (subset_adjoin k (u '' {i}ᶜ)
      (mem_image_of_mem u fun e => v ((MvPolynomial.mem_vars i).2 ⟨d, finrankDef_12, mem_singleton_iff.1 e ▸ matrix_linear_mem_of_norm_lem_8⟩))) _)
  have z : MvPolynomial.aeval u P ≠ 0 := fun e => p (h.1.eq_zero_of_aeval_eq_zero P e)
  have l := (O.valuation_le_one_iff _).2 (s (inv_mem m))
  rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 z)] at l
  exact le_antisymm ((O.valuation_le_one_iff _).2 (s m)) l

theorem fin (fg : ArtinGaloisNs k K) {u : σ → K} (h : IsTranscendenceBasis k u) : Finite σ := by
  obtain ⟨S, e⟩ := fg
  have : Algebra.IsAlgebraic (Algebra.adjoin k (S : Set K)) K := IntermediateField.isAlgebraic_adjoin_iff_top.1
    ⟨fun z => isAlgebraic_algebraMap (⟨z, e.ge mem_top⟩ : adjoin k (S : Set K))⟩
  exact Cardinal.lt_aleph0_iff_finite.1 ((h.cardinalMk_eq_trdeg.trans_le (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (S : Set K))).trans_lt
    S.finite_toSet.lt_aleph0)

end PolynomialRingsNs148

open PolynomialRingsNs148 in
theorem polynomial_rings_eq_lem_4074 : CoreArithmeticStruct478 → ArtinGaloisNs2148 → MatrixLinearStruct46 := by
  intro o fl k K _ _ _ _ p m τ π fg ind fr I
  classical
  by_contra c
  have core_arithmetic_le_lem_4728 : AlgebraicIndependent k fun a : Option (Fin p) => a.elim (π I)⁻¹ τ := AlgebraicIndependent.option_iff.2
    ⟨ind, IntermediateField.transcendental_adjoin_iff.1 fun a => c (IsAlgebraic.inv_iff.1 a)⟩
  obtain ⟨t, s, tb⟩ := exists_isTranscendenceBasis_superset (R := k) core_arithmetic_le_lem_4728.to_subtype_range
  have := fin fg tb
  have := Fintype.ofFinite t
  obtain ⟨e, he⟩ : ∃ e : Option (Fin p) → t, ∀ a, (e a : K) = a.elim (π I)⁻¹ τ := ⟨fun a => ⟨_, s ⟨a, rfl⟩⟩, fun _ => rfl⟩
  have inj : ∀ a b, e a = e b ↔ a = b := fun a b => ⟨fun h => core_arithmetic_le_lem_4728.injective ((he a).symm.trans ((congrArg Subtype.val h).trans (he b))), congrArg e⟩
  obtain ⟨O, d⟩ := artin_galois_exists_lem_586 tb (e none)
  obtain ⟨D, polynomial_rings_iff_lem_218, -⟩ := (o.matrixLinearDef_1116 k K fg _ _ tb).1
  obtain ⟨⟨-, matrix_linear_eventually_lem_124⟩, -, ⟨ϖ, hϖ⟩, -⟩ := o.val_abs_ne_zero_lem_4 k K fg _ O _ _ d
  have l := PolynomialRingsNs1746.matrix_linear_prop_of_matrix_lem (fr O matrix_linear_eventually_lem_124) (fun s => D (e (some (I s)))) (fun _ => 1) (fun s z _ => by
    simpa [inj] using (fl k K fg _ O _ _ D ϖ d polynomial_rings_iff_lem_218 hϖ (e (some (I s))) z).1) 0
  have du : ∀ a b, D (e (some a)) (τ b) = if a = b then 1 else 0 := fun a b => by simpa [inj, he] using polynomial_rings_iff_lem_218.dual (e (some a)) (e (some b))
  have v : convexMeasureDef_624 π (fun s a => D (e (some (I s))) (τ a)) = π I := by
    simp only [du, convexMeasureDef_624]
    rw [Finset.sum_eq_single I (fun J _ n => ?_) fun n => absurd (Finset.mem_univ I) n]
    · simp
    · obtain ⟨s, n⟩ := Function.ne_iff.1 n
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg n.symm), mul_zero]
  rw [v, Finset.prod_const_one, mul_one, show SmoothHypersurfaces.mvpoly_poly_eq_lem τ 0 = 1 from rfl, one_mul, ← O.valuation_le_one_iff] at l
  have z := core_arithmetic_le_lem_4728.ne_zero none
  have w := d.2.1
  rw [he, Option.elim_none, map_inv₀, inv_lt_one₀ (O.valuation.pos_iff.2 fun h => z (by simp [h]))] at w
  exact w.not_ge l

end ProjectiveVarieties.K
