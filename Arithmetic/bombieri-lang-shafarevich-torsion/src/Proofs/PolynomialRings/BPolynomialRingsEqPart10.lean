import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.BAbsMeasurablePart2
import Proofs.MatrixLinear.PolynomialRingsNs168CoreArithmeticEq
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces Matrix

namespace ProjectiveVarieties.B
open PolynomialRingsNs168

theorem polynomial_rings_eq_lem_3620 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred734 → IsMatrixCoeffSumExistsPred4 → IsPolynomialRingsExistsPred458 → IsMatrixCoeffExistsPred := by
  intro o el convexMeasureDef_320 polynomial_rings_eq_lem_2330 N n d p E R J H _ _ _ _ _ _ τ δ G x bs tr ge gt va mvpolyPolyDef_182 hp inj
  classical
  have mvpoly_poly_le_of_submodule_lem := o.val_fld_5226
  have cl := o.val_fld_4512
  have matrixLinearDef_900 := o.val_fld_5634
  have idealDef_134 := o.val_fld_3276
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers E).injective
  obtain ⟨_⟩ : Nonempty (Algebra AlgebraicNumbers ℂ) := IsCoreArithmeticEqPred10
  obtain ⟨e⟩ := el N (N - (n + 1)) d J
  obtain ⟨W, all⟩ : ∃ W : Finset (Fin N →₀ ℕ), ∀ h (Q : E → Prop), Q 0 → (∀ u : J × W, Q ((G h u.1).coeff u.2.1)) →
      ∀ j α, Q ((G h j).coeff α) := by
    refine ⟨Finset.univ.biUnion fun u : Option H × J => (G u.1 u.2).support, fun h Q q0 k j α => ?_⟩
    by_cases m : α ∈ (G h j).support
    · exact k (j, ⟨α, Finset.mem_biUnion.2 ⟨(h, j), Finset.mem_univ _, m⟩⟩)
    · rw [notMem_support_iff.1 m]
      exact q0
  have ind : ∀ h (v : Fin p → E), (∀ j α, ∑ a, v a * δ a ((G h j).coeff α) = 0) → v = 0 := fun h v core_arithmetic_eq_lem_15176 => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation AlgebraicNumbers E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation AlgebraicNumbers E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    funext b
    have := ap (τ b)
    rw [inj h _ fun j α => (ap _).trans (core_arithmetic_eq_lem_15176 j α)] at this
    simpa [bs.dual] using this.symm
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', artinGaloisDef_1108, prop_fld_1548, matrix_linear_le_lem_2338, rings⟩ :=
    polynomial_rings_eq_lem_2330 N n d p E R J H τ δ G x bs tr ge gt va mvpolyPolyDef_182
  obtain ⟨h_step_hyp_52166, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ AlgebraicNumbers E G' artinGaloisDef_1108 prop_fld_1548
  obtain ⟨q₀, A', ε, D, z, lc, polynomial_rings_iff_lem_290⟩ := mvpoly_poly_le_of_submodule_lem AlgebraicNumbers E p τ h_step_hyp_52166 bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation AlgebraicNumbers E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.val_fld_4424 AlgebraicNumbers E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : Option H → (Fin p → J × W) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((G j (α b).1).coeff (α b).2.1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, G₀, G₁, P, B, h_step_hyp_22512, ring, hT, hδ, h_le_hyp_10430, hh, IsMvpolyPolyCardExistsPred10⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (Option H × (Fin p → J × W)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪ h_step_hyp_52166)
    (((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union f₇)
  subst h_step_hyp_22512
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨t1, t2⟩, matrix_linear_le_lem_2088⟩, matrix_linear_lt_lem_352⟩, t8⟩ := hT
  have mvpoly_poly_ideal_mem_lem_34 := (hh none).2.1
  have h_step_hyp_7124 := matrixLinearDef_900 AlgebraicNumbers E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J (Fin q')
  obtain ⟨M, M0, MatrixLinearNs328, M2⟩ : ∃ M : Option (Fin q₀ ⊕ Option H × Fin e.t × (Fin p → J × W)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, matrix_linear_le_lem_2088 (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, matrix_linear_lt_lem_352 ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), IsWittSubspacePropPred8 ϑ ν δ₁ G₁ (P none) (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (mvpolyPolyCoeffDef_14 (G x.1) (e.φ x.2.1)) = 1 ∧ ∀ j α, (G x.1 j).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((G x.1 j).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) h_le_hyp_10430
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, h_step_hyp_7124 (Fin w) u u' θ ϑ ν (G₀ none) G₁ (P none) _ a B' mvpoly_poly_ideal_mem_lem_34 hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) h_le_hyp_10430 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, MatrixLinearNs328])
      exact ⟨w, a, 1, h_step_hyp_7124 (Fin w) u u' θ ϑ ν (G₀ none) G₁ (P none) _ a B' mvpoly_poly_ideal_mem_lem_34 hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := convexMeasureDef_320 AlgebraicNumbers E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J (Fin q') u u' θ ϑ ν e
        (G₀ none) (G₀ j) G₁ (P none) (P j) t (M (some (.inr (j, t, α)))) mvpoly_poly_ideal_mem_lem_34 (hh j).2.1 matrix_linear_le_lem_2338 (hh j).2.2
      have hc : ∀ i β, (((G₀ j i).coeff β : A) : E) = (G j i).coeff β := fun i β => by
        rw [← (hh j).1]
        exact (coeff_map (A.val : A →+* E) _ _).symm
      have core_arithmetic_eq_lem_15176 : ((mvpolyPolyCoeffDef_14 (G₀ j) (e.φ t) : A) : E) = mvpolyPolyCoeffDef_14 (G j) (e.φ t) := by
        rw [← (hh j).1]
        exact (ArtinGaloisNs674.absMeasurableDef (A.val : A →+* E) _ _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun i' β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc i' β)).mpr (hO.2 i' β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 i' β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc i' β))) :)
      · rw [Subalgebra.coe_pow, core_arithmetic_eq_lem_15176, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, h_eq_hyp_8246, hs⟩ := idealDef_134 AlgebraicNumbers E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ J
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (G₀ none) G₁ (P none) M a b B hp mvpoly_poly_ideal_mem_lem_34 IsMvpolyPolyCardExistsPred10 fb ⟨none, M0, hQ none⟩
  have sumZmodDef_10 : ∀ i, ((mvpoly_poly_eq_lem τ₁ i : A) : E) = mvpoly_poly_eq_lem (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, h_eq_hyp_8246, fun O hO => ⟨?_, fun j tac_step_4 => ?_⟩⟩
  · obtain ⟨μ, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := polynomial_rings_iff_lem_290 O hO
    obtain ⟨R₁, hR, iR⟩ := core_arithmetic_eq_lem_90 O (of fun b i => D μ b (z μ i) / z μ i) core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R₁ * of fun a b => D μ a (τ₁ b), ?_, fun i => polynomial_rings_le_lem_4 O π _ R₁ _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 i I
      simp only [MatrixLinearNs328, sumZmodDef_10] at this
      exact this
  · obtain ⟨u1, t, core_arithmetic_eq_lem_20322⟩ := (e.good E O _ (mvpolyPolyDef_182 j).1.1).1 tac_step_4
    obtain ⟨α, v1, v2⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 O (fun a (β : J × W) => δ a ((G j β.1).coeff β.2.1)) fun v core_arithmetic_eq_lem_15176 =>
      ind j v (all j (fun x => ∑ a, v a * δ a x = 0) (by simp) core_arithmetic_eq_lem_15176)
    rw [hL] at v1 v2
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := hQ (some (.inr (j, t, α))) O ⟨core_arithmetic_eq_lem_20322, fun i' β => ⟨u1 i' β,
      all j (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 i' β⟩⟩
    refine ⟨fun b => ((α b).1, (α b).2.1), L j α, v1, fun i I => ?_⟩
    have := hs O hO _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 i I
    simp only [M2, sumZmodDef_10] at this
    exact this

end ProjectiveVarieties.B
