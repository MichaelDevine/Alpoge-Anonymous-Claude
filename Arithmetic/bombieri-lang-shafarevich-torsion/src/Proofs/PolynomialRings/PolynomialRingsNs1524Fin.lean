import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace ProjectiveVarieties.PolynomialRingsNs1524
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem fin {σ : Type} (f : MvPolynomial σ E) : (range f.coeff).Finite :=
  ((f.support.finite_toSet.image f.coeff).insert 0).subset (range_subset_iff.2 fun m =>
    (eq_or_ne (f.coeff m) 0).imp id fun h => ⟨m, mem_support_iff.2 h, rfl⟩)

theorem lift {σ : Type} (A : Subalgebra k E) (f : MvPolynomial σ E) (h : range f.coeff ⊆ A) : ∃ g : MvPolynomial σ A, map (A.val : A →+* E) g = f :=
  ⟨∑ m ∈ f.support, monomial m ⟨f.coeff m, h ⟨m, rfl⟩⟩, by
    rw [map_sum]
    exact (Finset.sum_congr rfl fun m _ => map_monomial _ _ _).trans f.as_sum.symm⟩

theorem tensor_liouville_le_lem_2 (A : Subalgebra k E) (δ : Derivation k E E) (h : ∀ x ∈ A, δ x ∈ A) : ∃ δ' : Derivation k A A, ∀ x : A, (δ' x : E) = δ x :=
  ⟨Derivation.mk' { toFun := fun x => ⟨δ x, h x x.2⟩, map_add' := fun a b => Subtype.ext (map_add δ (a : E) b), map_smul' := fun c a => Subtype.ext (δ.map_smul c (a : E)) }
    fun a b => Subtype.ext (δ.leibniz (a : E) b), fun _ => rfl⟩

theorem polynomial_rings_eq_lem_1544 {N n d a b : ℕ} {A J : Type} [CommRing A] {G : J → CombinatoricsGraphNs8 N A} (h : IsMatrixLinearExistsPred82 n d a b G) : IsMatrixLinearExistsPred82 n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one (Fin N) A, fun K _ φ x x0 hx => ?_⟩
  obtain ⟨w, -, li, sp, -⟩ := h3 K φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun _ _ => by simp⟩

theorem polynomial_rings_eq_lem_6786 (tb : IsSubmoduleCoeffExistsPred) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : PolynomialRingsNs1434 s N A) : complexAnalyticDef_134 φ (mvpoly_poly_log_height_le_lem_8 d F) = mvpoly_poly_log_height_le_lem_8 d (map φ F) := by
  obtain ⟨⟨ε, -, hε⟩, -⟩ := tb s N d
  funext β
  ext α
  rw [complexAnalyticDef_134, hε, coeff_map, coeff_map, hε]

theorem abelian_heights_le_lem_14 {x z ψ w B R v : ℝ} {u u₁ p : ℕ} (hx : 0 ≤ x) (hψ : 0 ≤ ψ) (hw : 0 ≤ w) (h1 : ψ * w = 1) (h2 : w ≤ R)
    (h : x * ψ ^ (u * 1) ≤ (B * R ^ u₁ * (p * v * R)) ^ 1 * z) : x ≤ B * p * R ^ (u₁ + u + 1) * v * z := by
  rw [mul_one, pow_one] at h
  calc x = x * ψ ^ u * w ^ u := by rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
    _ ≤ B * R ^ u₁ * (p * v * R) * z * R ^ u :=
      mul_le_mul h (pow_le_pow_left₀ hw h2 u) (pow_nonneg hw u) ((mul_nonneg hx (pow_nonneg hψ u)).trans h)
    _ = _ := by ring
end ProjectiveVarieties.PolynomialRingsNs1524

namespace ProjectiveVarieties
open PolynomialRingsNs1524
attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518 mvpoly_poly_log_height_le_lem_8

theorem polynomial_rings_eq_lem_1920 : CoreArithmeticNs14 → ArtinGaloisNs3144 → MatrixLinearAlgebraNs2 → SchemesCurvesNs112 → IsPolynomialRingsExistsPred354 → IsPolynomialRingsEqPred1438 → IsPolynomialRingsEqPred1092 → IsPolynomialRingsEqPred698 → IsPolynomialRingsEqPred1470 → IsMvpolyPolyDerivNeZeroPred → IsMatrixLinearExistsPred120 → Bounded2 → IsMatrixLinearExistsPred400 := by
  intro o core_arithmetic_eq_lem_15176 mvpolyPolySuppDef_90 polynomial_rings_eq_lem_3886 pa mvpolyPolyIdealDef_138 suppCoeffSumDef_2 pu pm sl absDef_184 IsMvpolyPolyCardExistsPred10 s N n d a b p E _ _ τ δ F ha hb base polynomial_rings_eq_lem_2166 inj _
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers E).injective
  obtain ⟨u, u', core_arithmetic_eq_lem_15176⟩ := core_arithmetic_eq_lem_15176 N n d
  obtain ⟨el⟩ := o.val_fld_3862 s N (N - (n + 1)) d
  obtain ⟨u₁, absDef_184⟩ := absDef_184 s N n d u u' el
  obtain ⟨t, ht⟩ := ((el.good E ⊤ F polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420).1 ((o.val_fld_1050 s N n d a b E F).1 polynomial_rings_eq_lem_2166).2.2).2
  have polynomial_rings_eq_lem_1186 : mvpolyPolyMatrixDef_16 F (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨T₀, f₀, sp⟩ := o.val_fld_5356 N n d a b E _ _ polynomial_rings_eq_lem_2166.nice.1
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := polynomial_rings_eq_lem_3886 AlgebraicNumbers E p τ δ (insert (mvpolyPolyMatrixDef_16 F (el.φ t))⁻¹ (T₀ ∪ (range F.coeff ∪ ⋃ i, δ i '' range F.coeff))) base
    ((f₀.union ((fin F).union (finite_iUnion fun i => (fin F).image _))).insert _)
  have mvpolyPolyDef_1426 : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have lin_indep_exists_lem : ∀ A : Subalgebra AlgebraicNumbers E, A₀ ≤ A → ∃ F₁ : PolynomialRingsNs1434 s N A, map (A.val : A →+* E) F₁ = F ∧ complexAnalyticDef_134 (A.val : A →+* E) (mvpoly_poly_log_height_le_lem_8 d F₁) = mvpoly_poly_log_height_le_lem_8 d F ∧ IsMatrixLinearExistsPred82 n d a b (mvpoly_poly_log_height_le_lem_8 d F₁) := fun A h => by
    obtain ⟨F₁, e⟩ := lift A F fun x m => h (mvpolyPolyDef_1426 (hy (.inr (.inr (.inl m)))))
    have e' := (polynomial_rings_eq_lem_6786 o.mvpoly_poly_log_height_le_lem_8 (d := d) _ F₁).trans (congrArg _ e)
    exact ⟨F₁, e, e', sp A _ _ Subtype.val_injective (fun x m => ⟨⟨x, h (mvpolyPolyDef_1426 (hy (.inr (.inl m))))⟩, rfl⟩) e'⟩
  obtain ⟨F₀, -, g₀, -, -, e₀, γ₀, can⟩ := lin_indep_exists_lem A₀ le_rfl
  choose δ₀ hδ₀ using fun i => tensor_liouville_le_lem_2 A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, mvpolyPolyDef_1426 (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, mvpolyPolyDef_1426 ⟨i, rfl⟩⟩
  obtain ⟨κ, IsMvpolyPolyCardExistsPred10⟩ := IsMvpolyPolyCardExistsPred10 AlgebraicNumbers E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, l₀, S₀, x, D, ω, wittSubspaceDef_534⟩ := mvpolyPolySuppDef_90 s N n d a b p E τ δ F ha hb base polynomial_rings_eq_lem_2166 inj m e₀ κ y A₀ _ γ₀ r₀ g₀ can
  obtain ⟨N', d', q, e, q', l, S, G', P, z, core_arithmetic_eq_lem_4396⟩ := pa AlgebraicNumbers E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) polynomial_rings_eq_lem_2166.nice.1.1 can wittSubspaceDef_534
  obtain ⟨T₁, f₁, mvpolyPolyIdealDef_138⟩ := mvpolyPolyIdealDef_138 AlgebraicNumbers E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) polynomial_rings_eq_lem_2166.nice.1.1 can wittSubspaceDef_534 N' d' q e q' l S G' P z core_arithmetic_eq_lem_4396
  obtain ⟨T₂, f₂, suppCoeffSumDef_2⟩ := suppCoeffSumDef_2 AlgebraicNumbers E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) polynomial_rings_eq_lem_2166.nice.1.1 can wittSubspaceDef_534 N' d' q e q' l S G' P z core_arithmetic_eq_lem_4396
  obtain ⟨T₃, f₃, pu⟩ := pu AlgebraicNumbers E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) polynomial_rings_eq_lem_2166.nice.1.1 can wittSubspaceDef_534 N' d' q e q' l S G' P z core_arithmetic_eq_lem_4396
  obtain ⟨h_le_hyp_8124, f₄, pm⟩ := pm AlgebraicNumbers E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) polynomial_rings_eq_lem_2166.nice.1.1 can wittSubspaceDef_534 N' d' q e q' l S G' P z core_arithmetic_eq_lem_4396
  obtain ⟨c, θ, ϑ, ν, schemes_curves_exists_lem_122, iter⟩ := core_arithmetic_eq_lem_15176 ⟨N, n, d, N', d', r, q, e, l, S⟩ (CoreArithmeticNs30 s N d) (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', schemes_curves_exists_lem_122, core_arithmetic_eq_lem_4396.lin_indep_exists_lem, fun T artinGaloisDef_540 => ?_⟩
  obtain ⟨Δ, A, h_ne_zero_hyp_52, r₁, hT⟩ := (polynomial_rings_eq_lem_3886 AlgebraicNumbers E p τ δ ((T ∪ (T₁ ∪ T₂ ∪ (T₃ ∪ h_le_hyp_8124))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ β, range (P.h β).coeff) ∪
    ((⋃ β, range (P.u β).coeff) ∪ ⋃ β, ⋃ i, ⋃ j, range (P.ψ β i j).coeff))) base ((artinGaloisDef_540.union ((f₁.union f₂).union (f₃.union f₄))).union
      (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩, ⟨c1, c2⟩, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := hT
  have eA : A = Algebra.adjoin AlgebraicNumbers (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  obtain ⟨F₁, IsArtinGaloisLtPred82, g₁, h_step_hyp_55110⟩ := lin_indep_exists_lem A h
  choose δ₁ hδ₁ using fun i => tensor_liouville_le_lem_2 A (δ i) (r₁.keep i)
  choose G₁ h_le_hyp_10430 using fun j => lift A _ (c1 j)
  choose ConvexMeasureNs736 artin_galois_eq_lem_8148 using fun β => lift A _ (c2 β)
  choose MatrixLinearNs746 norm_sum_le_lem_4 using fun β => lift A _ (matrix_linear_eq_lem_12938 β)
  choose h_step_hyp_19082 h_step_hyp_13224 using fun β i j => lift A _ (combinatoricsGraphDef_634 β i j)
  let P₁ : ConvexMeasureNs1584 ⟨N, n, d, N', d', r, q, e, l, S⟩ A := ⟨ConvexMeasureNs736, MatrixLinearNs746, h_step_hyp_19082⟩
  have coreArithmeticDef_660 : P₁.complexAnalyticDef_134 (A.val : A →+* E) = P := by simp only [ConvexMeasureNs1584.complexAnalyticDef_134, P₁, artin_galois_eq_lem_8148, norm_sum_le_lem_4, h_step_hyp_13224]
  have h_step_hyp_49790 : complexAnalyticDef_134 (A.val : A →+* E) G₁ = G' := funext h_le_hyp_10430
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have mvpolyPolyIdealDef_138 := mvpolyPolyIdealDef_138 A τ₁ y₁ _ G₁ P₁ fg t1 (fun _ => rfl) (fun _ => rfl) g₁ h_step_hyp_49790 coreArithmeticDef_660
  have mvpoly_poly_ideal_mem_lem_34 : MatrixLinearStruct154 AlgebraicNumbers u u' θ ϑ ν (mvpoly_poly_log_height_le_lem_8 d F₁) G₁ P₁ := ⟨iter, polynomial_rings_eq_lem_1544 h_step_hyp_55110, mvpolyPolyIdealDef_138.1, mvpolyPolyIdealDef_138.2, suppCoeffSumDef_2 A τ₁ y₁ _ G₁ P₁ fg t2 (fun _ => rfl) (fun _ => rfl) g₁ h_step_hyp_49790 coreArithmeticDef_660⟩
  have m1 : matrixSumMatrixDef_20 (1 : GL (Fin N) A).val F₁ = F₁ := (o.matrixSumMatrixDef_20 s N A F₁).1
  obtain ⟨B₁, absDef_184⟩ := absDef_184 AlgebraicNumbers E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν F₁ G₁ P₁ 1 mvpoly_poly_ideal_mem_lem_34
    ((support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective).ge.trans (IsArtinGaloisLtPred82.symm ▸ polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420)) (m1.symm ▸ polynomial_rings_eq_lem_1544 h_step_hyp_55110)
  rw [m1] at absDef_184
  obtain ⟨B, hB⟩ := IsMvpolyPolyCardExistsPred10 Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ P₁ (B₁ * p) h_ne_zero_hyp_52 eA (fun U Φ sh => (sl AlgebraicNumbers E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) mvpoly_poly_ideal_mem_lem_34
    (pu A τ₁ y₁ _ G₁ P₁ fg matrix_linear_le_lem_2088 (fun _ => rfl) (fun _ => rfl) g₁ h_step_hyp_49790 coreArithmeticDef_660) (pm A τ₁ y₁ _ G₁ P₁ fg matrix_linear_lt_lem_352 (fun _ => rfl) (fun _ => rfl) g₁ h_step_hyp_49790 coreArithmeticDef_660) fun φ R v ArtinGaloisNs1956 hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ α, (F₁.coeff α : E) = F.coeff α := fun α => IsArtinGaloisLtPred82 ▸ (coeff_map (A.val : A →+* E) F₁ α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [polynomial_rings_eq_lem_5570, MultilinearMap.map_coord_zero _ 0 (by simp [derivDef_6])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : mvpolyPolyMatrixDef_16 F₁ (el.φ t) * ⟨(mvpolyPolyMatrixDef_16 F (el.φ t))⁻¹, h (mvpolyPolyDef_1426 (hy (.inl rfl)))⟩ = 1 := Subtype.ext (by
        have := ((o.matrixSumMatrixDef_20 s N A F₁).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 (el.φ t)
        rw [IsArtinGaloisLtPred82] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ polynomial_rings_eq_lem_1186))
      refine abelian_heights_le_lem_14 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ (hy (.inl rfl)))
        (absDef_184 φ t 1 ![v] R (p * ‖v‖ * R) ArtinGaloisNs1956 (by have := norm_pos_iff.2 v0; positivity) fun α => ⟨le _ (hy (.inr (.inr (.inl ⟨α, (cf α).symm⟩)))), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (hy (.inr (.inr (.inr (mem_iUnion.2 ⟨j, _, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)))))) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, IsArtinGaloisLtPred82, h_step_hyp_49790, mvpoly_poly_ideal_mem_lem_34, hB⟩

end ProjectiveVarieties
