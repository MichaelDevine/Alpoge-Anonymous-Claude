import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.PolynomialRingsNs1524Fin

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace ProjectiveVarieties.B
open PolynomialRingsNs1524

theorem PolynomialRingsNs1868.absMeasurableDef {N : ℕ} {A E J : Type} [CommRing A] [CommRing E] (f : A →+* E) (G : J → CombinatoricsGraphNs8 N A) (q : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ) : mvpolyPolyCoeffDef_14 (complexAnalyticDef_134 f G) q = f (mvpolyPolyCoeffDef_14 G q) :=
  RingHom.congr_fun (show mvpolyPolyCoeffDef_14 (complexAnalyticDef_134 f G) = f.comp (mvpolyPolyCoeffDef_14 G) from MvPolynomial.ringHom_ext (fun c => by simp) fun u => by simp [mvpolyPolyCoeffDef_14, complexAnalyticDef_134, coeff_map]) q

theorem polynomial_rings_eq_lem_2788 : PolynomialRingsStruct298 → IsPolynomialRingsExistsPred182 → IsCoeffExistsPred4 → IsPolynomialRingsExistsPred470 → IsPolynomialRingsEqPred1230 → IsPolynomialRingsEqPred1232 → IsPolynomialRingsEqPred1292 → IsPolynomialRingsEqPred274 → IsPolynomialRingsEqPred734 → IsPolynomialRingsExistsPred272 → IsPolynomialRingsExistsPred458 := by
  intro o core_arithmetic_eq_lem_15176 mvpolyPolySuppDef_90 pa mvpolyPolyIdealDef_138 suppCoeffSumDef_2 pm pu el absDef_184 N n d p E R J H _ _ _ _ _ _ τ δ G x₀ base dim polynomial_rings_eq_lem_2166 gt va mvpolyPolyDef_182 _
  obtain ⟨u, u', core_arithmetic_eq_lem_15176⟩ := core_arithmetic_eq_lem_15176 N n d
  obtain ⟨el⟩ := el N (N - (n + 1)) d J
  obtain ⟨u₁, absDef_184⟩ := absDef_184 N n d u u' J el
  choose T₀ f₀ sp using fun h => o.val_fld_5356 N n d 0 0 E _ _ (mvpolyPolyDef_182 h).1
  obtain ⟨t, ht⟩ := ((el.good E ⊤ _ (mvpolyPolyDef_182 none).1.1).1 (by
    have s : Function.Surjective (⊤ : ValuationSubring E).subtype := fun a => ⟨⟨a, ValuationSubring.mem_top a⟩, rfl⟩
    choose G₀ e using fun j => map_surjective _ s (G none j)
    refine ⟨G₀, funext e, fun K _ φ x h => ?_⟩
    obtain ⟨ι, κ, g, -, w⟩ := (sp none _ _ G₀ Subtype.val_injective (fun a _ => s a) (funext e)).2.1 K φ x h
    exact ⟨ι, κ, right_ne_zero_of_mul (eval₂_mul φ x ▸ w)⟩)).2
  have polynomial_rings_eq_lem_1186 : mvpolyPolyCoeffDef_14 (G none) (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := o.rings AlgebraicNumbers E p τ δ (insert (mvpolyPolyCoeffDef_14 (G none) (el.φ t))⁻¹ ((⋃ h, T₀ h) ∪ ((⋃ h, ⋃ j, range (G h j).coeff) ∪ ⋃ i, ⋃ j, δ i '' range (G none j).coeff))) base
    (((finite_iUnion f₀).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union (finite_iUnion fun i => finite_iUnion fun _ => (fin _).image _))).insert _)
  simp only [insert_subset_iff, union_subset_iff, iUnion_subset_iff] at hy
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := hy
  have mvpolyPolyDef_1426 : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have lin_indep_exists_lem : ∀ A : Subalgebra AlgebraicNumbers E, A₀ ≤ A → ∀ h, ∃ F₁ : J → CombinatoricsGraphNs8 N A, complexAnalyticDef_134 (A.val : A →+* E) F₁ = G h ∧ IsMatrixLinearExistsPred82 n d 0 0 F₁ := fun A l h => by
    choose F₁ e using fun j => lift A (G h j) fun x m => l (mvpolyPolyDef_1426 (h_val_hyp_172 h j m))
    exact ⟨F₁, funext e, sp h A _ _ Subtype.val_injective (fun x m => ⟨⟨x, l (mvpolyPolyDef_1426 (y2 h m))⟩, rfl⟩) (funext e)⟩
  choose δ₀ hδ₀ using fun i => tensor_liouville_le_lem_2 A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, mvpolyPolyDef_1426 (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, mvpolyPolyDef_1426 ⟨i, rfl⟩⟩
  obtain ⟨κ, IsMvpolyPolyCardExistsPred10⟩ := o.bounded AlgebraicNumbers E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, η, D, ω, x, polynomial_rings_eq_lem_4466, matrix_linear_eventually_lem_124, int⟩ := mvpolyPolySuppDef_90 N n d p E R J H τ δ G x₀ base dim polynomial_rings_eq_lem_2166 gt va mvpolyPolyDef_182 m κ y A₀ r₀ fun j α => mvpolyPolyDef_1426 (h_val_hyp_172 none j ⟨α, rfl⟩)
  obtain ⟨N', d', q, e, q', l, S, G', P, z, core_arithmetic_eq_lem_4396⟩ := pa AlgebraicNumbers E L J n r m p κ τ δ y A₀ η D ω base r₀ polynomial_rings_eq_lem_4466 N d (Option H) G x matrix_linear_eventually_lem_124
  choose T₁ f₁ mvpolyPolyIdealDef_138 using fun h h' => mvpolyPolyIdealDef_138 AlgebraicNumbers E L J n r m p κ τ δ y A₀ η D ω base r₀ polynomial_rings_eq_lem_4466 N d N' d' q e q' l S (G h) (x h) (x h') G' (P h) (P h') z (matrix_linear_eventually_lem_124 h) (core_arithmetic_eq_lem_4396 h) (core_arithmetic_eq_lem_4396 h')
  choose T₂ f₂ suppCoeffSumDef_2 using fun h => suppCoeffSumDef_2 AlgebraicNumbers E L J n r m p κ τ δ y A₀ η D ω base r₀ polynomial_rings_eq_lem_4466 N d N' d' q e q' l S (G h) (x h) (x h) G' (P h) (P h) z (matrix_linear_eventually_lem_124 h) (core_arithmetic_eq_lem_4396 h) (core_arithmetic_eq_lem_4396 h)
  obtain ⟨T₃, f₃, pu⟩ := pu AlgebraicNumbers E L J n r m p κ τ δ y A₀ η D ω base r₀ polynomial_rings_eq_lem_4466 N d N' d' q e q' l S _ _ _ G' _ _ z (matrix_linear_eventually_lem_124 none) (core_arithmetic_eq_lem_4396 none) (core_arithmetic_eq_lem_4396 none)
  obtain ⟨h_le_hyp_8124, f₄, pm⟩ := pm AlgebraicNumbers E L J n r m p κ τ δ y A₀ η D ω base r₀ polynomial_rings_eq_lem_4466 N d N' d' q e q' l S _ _ _ G' _ _ z (matrix_linear_eventually_lem_124 none) (core_arithmetic_eq_lem_4396 none) (core_arithmetic_eq_lem_4396 none)
  obtain ⟨c, θ, ϑ, ν, schemes_curves_exists_lem_122, iter, statement_type_bridge⟩ := core_arithmetic_eq_lem_15176 ⟨N, n, d, N', d', r, q, e, l, S⟩ J (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', schemes_curves_exists_lem_122, (core_arithmetic_eq_lem_4396 none).lin_indep_exists_lem, statement_type_bridge, fun T artinGaloisDef_540 => ?_⟩
  obtain ⟨Δ, A, h_ne_zero_hyp_52, r₁, hT⟩ := (o.rings AlgebraicNumbers E p τ δ ((T ∪ (((⋃ h, ⋃ h', T₁ h h') ∪ ⋃ h, T₂ h) ∪ (T₃ ∪ h_le_hyp_8124))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ h, ⋃ β, range ((P h).h β).coeff) ∪
    ((⋃ h, ⋃ β, range ((P h).u β).coeff) ∪ ⋃ h, ⋃ β, ⋃ i, ⋃ j, range ((P h).ψ β i j).coeff))) base ((artinGaloisDef_540.union (((finite_iUnion fun h => finite_iUnion (f₁ h)).union (finite_iUnion f₂)).union
      (f₃.union f₄))).union (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩, ⟨c1, c2⟩, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := hT
  have eA : A = Algebra.adjoin AlgebraicNumbers (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  choose F₁ g₁ h_step_hyp_55110 using lin_indep_exists_lem A h
  choose δ₁ hδ₁ using fun i => tensor_liouville_le_lem_2 A (δ i) (r₁.keep i)
  choose G₁ h_le_hyp_10430 using fun j => lift A _ (c1 j)
  choose ConvexMeasureNs736 artin_galois_eq_lem_8148 using fun g β => lift A _ (c2 g β)
  choose MatrixLinearNs746 norm_sum_le_lem_4 using fun g β => lift A _ (matrix_linear_eq_lem_12938 g β)
  choose h_step_hyp_19082 h_step_hyp_13224 using fun g β i j => lift A _ (combinatoricsGraphDef_634 g β i j)
  let P₁ : Option H → ConvexMeasureNs1584 ⟨N, n, d, N', d', r, q, e, l, S⟩ A := fun g => ⟨ConvexMeasureNs736 g, MatrixLinearNs746 g, h_step_hyp_19082 g⟩
  have coreArithmeticDef_660 : ∀ g, (P₁ g).complexAnalyticDef_134 (A.val : A →+* E) = P g := fun g => by simp only [ConvexMeasureNs1584.complexAnalyticDef_134, P₁, artin_galois_eq_lem_8148, norm_sum_le_lem_4, h_step_hyp_13224]
  have h_step_hyp_49790 : complexAnalyticDef_134 (A.val : A →+* E) G₁ = G' := funext h_le_hyp_10430
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have mvpolyPolyIdealDef_138 := fun g g' => mvpolyPolyIdealDef_138 g g' A τ₁ y₁ _ G₁ _ _ fg (t1 g g') (fun _ => rfl) (fun _ => rfl) (g₁ g) h_step_hyp_49790 (coreArithmeticDef_660 g) (coreArithmeticDef_660 g')
  have mvpoly_poly_ideal_mem_lem_34 : ∀ g, MatrixLinearStruct154 AlgebraicNumbers u u' θ ϑ ν (F₁ g) G₁ (P₁ g) := fun g =>
    ⟨iter, h_step_hyp_55110 g, (mvpolyPolyIdealDef_138 g g).1, (mvpolyPolyIdealDef_138 g g).2.1, suppCoeffSumDef_2 g A τ₁ y₁ _ G₁ _ _ fg (t2 g) (fun _ => rfl) (fun _ => rfl) (g₁ g) h_step_hyp_49790 (coreArithmeticDef_660 g) (coreArithmeticDef_660 g)⟩
  obtain ⟨B₁, absDef_184⟩ := absDef_184 AlgebraicNumbers E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν _ G₁ _ (mvpoly_poly_ideal_mem_lem_34 none)
  obtain ⟨B, hB⟩ := IsMvpolyPolyCardExistsPred10 Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ _ (B₁ * p) h_ne_zero_hyp_52 eA (fun U Φ sh => (o.val_fld_2658 AlgebraicNumbers E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) (mvpoly_poly_ideal_mem_lem_34 none)
    (pu A τ₁ y₁ _ G₁ _ _ fg matrix_linear_le_lem_2088 (fun _ => rfl) (fun _ => rfl) (g₁ none) h_step_hyp_49790 (coreArithmeticDef_660 none) (coreArithmeticDef_660 none) ⟨lin_indep_exists_lem A₀ le_rfl none, int⟩)
    (pm A τ₁ y₁ _ G₁ _ _ fg matrix_linear_lt_lem_352 (fun _ => rfl) (fun _ => rfl) (g₁ none) h_step_hyp_49790 (coreArithmeticDef_660 none) (coreArithmeticDef_660 none)) fun φ R v ArtinGaloisNs1956 hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ j α, ((F₁ none j).coeff α : E) = (G none j).coeff α := fun j α => g₁ none ▸ (coeff_map (A.val : A →+* E) (F₁ none j) α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [polynomial_rings_eq_lem_5570, MultilinearMap.map_coord_zero _ 0 (by simp [derivDef_6])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : mvpolyPolyCoeffDef_14 (F₁ none) (el.φ t) * ⟨(mvpolyPolyCoeffDef_14 (G none) (el.φ t))⁻¹, h (mvpolyPolyDef_1426 core_arithmetic_le_lem_1694)⟩ = 1 := Subtype.ext (by
        have := PolynomialRingsNs1868.absMeasurableDef (A.val : A →+* E) (F₁ none) (el.φ t)
        rw [g₁] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ polynomial_rings_eq_lem_1186))
      refine abelian_heights_le_lem_14 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ core_arithmetic_le_lem_1694)
        (absDef_184 φ t 1 ![v] R (p * ‖v‖ * R) ArtinGaloisNs1956 (by have := norm_pos_iff.2 v0; positivity) fun g α => ⟨le _ (h_val_hyp_172 none g ⟨α, (cf g α).symm⟩), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (IsWittSubspaceLtPred50 j g ⟨_, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, h_step_hyp_49790, fun g => ⟨g₁ g, mvpoly_poly_ideal_mem_lem_34 g, (mvpolyPolyIdealDef_138 none g).2.2⟩, hB⟩

end ProjectiveVarieties.B
