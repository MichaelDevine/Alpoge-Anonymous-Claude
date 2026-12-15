import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.ProjectiveVarietiesTensorLiouville120
import Proofs.MatrixLinear.PolynomialRingsNs168CoreArithmeticEq
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces Matrix
open SmoothHypersurfaces.MatrixLinearNs2856 (tensor_liouville_eq_lem_86)

namespace ProjectiveVarieties
namespace PolynomialRingsNs168
variable {k E : Type} [Field k] [Field E] [Algebra k E] {s N n d p a b : ℕ}

theorem polynomial_rings_eq_lem_1544 {J : Type} {G : J → CombinatoricsGraphNs8 N E} (h : IsMatrixLinearExistsPred82 n d a b G) : IsMatrixLinearExistsPred82 n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by rw [zero_mul]; exact isHomogeneous_one _ _, fun k _ φ x x0 hx => ?_⟩
  obtain ⟨w, c, li, sp, -⟩ := h3 k φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun l S => by simp⟩

theorem coeff_eq_zero_of_matrix_lem (g : Matrix (Fin N) (Fin N) E) : matrixSumMatrixDef_20 g (0 : PolynomialRingsNs1434 s N E) = 0 := map_zero (aeval _)

attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518

theorem all {G : PolynomialRingsNs1434 s N E} (hG : IsSuppSubsetPred d G) (Q : E → Prop) (q0 : Q 0) (h : ∀ α : IsMatrixSumEqPred s N d, Q (G.coeff α.1)) (α) :
    Q (G.coeff α) := by
  by_cases m : α ∈ IsMatrixSumEqPred s N d
  · exact h ⟨α, m⟩
  · rw [notMem_support_iff.1 fun h' => m (hG h')]
    exact q0

theorem propIndicator (artin_galois_le_lem_2234 : IsCoeffEqPred10) {τ : Fin p → E} {δ : Fin p → Derivation k E E} (bs : CoreArithmeticValuesNs τ δ) {F : PolynomialRingsNs1434 s N E}
    (inj : ∀ (D : Derivation k E E) Y, mvpolyPolySuppDef_76 D F = derivSumMatrixDef Y F → D = 0) (g : GL (Fin N) E) (v : Fin p → E)
    (core_arithmetic_eq_lem_15176 : ∀ α, ∑ a, v a * δ a ((matrixSumMatrixDef_20 g.val F).coeff α) = 0) : v = 0 := by
  have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
    have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
    exact (congrFun this x).trans (Finset.sum_apply _ _ _)
  generalize (∑ a, v a • δ a : Derivation k E E) = D at ap
  obtain ⟨c1, -, -, c2⟩ := (artin_galois_le_lem_2234 s N E (matrixSumMatrixDef_20 g.val F)).2.2.2.2.2.2.2.2.2 k D
  have z : mvpolyPolySuppDef_76 D (matrixSumMatrixDef_20 g.val F) = 0 := MvPolynomial.ext _ _ fun α => (c1 α).trans ((ap _).trans (core_arithmetic_eq_lem_15176 α))
  have e := c2 g⁻¹
  rw [z, coeff_eq_zero_of_matrix_lem, zero_add, (artin_galois_le_lem_2234 s N E F).2.1, Units.mul_inv, (artin_galois_le_lem_2234 s N E F).1] at e
  funext b
  have := ap (τ b)
  rw [inj _ _ e] at this
  simpa [bs.dual] using this.symm

end PolynomialRingsNs168
open PolynomialRingsNs168
attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518

theorem polynomial_rings_eq_lem_5194 : CoreArithmeticNs14 → PolynomialRingsNs858 → IsMatrixLinearExistsPred400 → IsMatrixSumExistsPred20 → IsMatrixNormSumLePred → IsExpSumIntegralExistsPred2 → IsMatrixLinearEqPred1236 → IsMatrixExistsPred146 := by
  intro o mvpoly_poly_le_of_submodule_lem polynomial_rings_eq_lem_2330 cl matrixLinearDef_900 convexMeasureDef_320 idealDef_134 s N n d a₀ b₀ p E _ _ τ δ F a0 matrix_linear_eq_lem_4104 bs polynomial_rings_eq_lem_2166 inj J _ h hp
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers E).injective
  obtain ⟨_⟩ : Nonempty (Algebra AlgebraicNumbers ℂ) := IsCoreArithmeticEqPred10
  have := Fintype.ofFinite J
  have artin_galois_le_lem_2234 := o.matrixSumMatrixDef_20
  obtain ⟨e⟩ := o.val_fld_3862 s N (N - (n + 1)) d
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', artinGaloisDef_1108, prop_fld_1548, rings⟩ := polynomial_rings_eq_lem_2330 s N n d a₀ b₀ p E τ δ F a0 matrix_linear_eq_lem_4104 bs polynomial_rings_eq_lem_2166 inj
  obtain ⟨h_step_hyp_52166, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ AlgebraicNumbers E G' artinGaloisDef_1108 prop_fld_1548
  have gj := fun j => (((o.val_fld_1050 s N n d a₀ b₀ E F).1 polynomial_rings_eq_lem_2166).1 (h j)).1
  choose T f hT' using fun j => o.val_fld_5356 N n d 0 0 E _ _ (polynomial_rings_eq_lem_1544 (gj j).nice.1)
  obtain ⟨q₀, A', ε, D, z, lc, polynomial_rings_iff_lem_290⟩ := mvpoly_poly_le_of_submodule_lem AlgebraicNumbers E p τ h_step_hyp_52166 bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation AlgebraicNumbers E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.val_fld_4424 AlgebraicNumbers E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : J → (Fin p → IsMatrixSumEqPred s N d) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((matrixSumMatrixDef_20 (h j).val F).coeff (α b).1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, F₁, G₁, P, B, h_step_hyp_22512, ring, hT, hδ, IsArtinGaloisLtPred82, h_le_hyp_10430, mvpoly_poly_ideal_mem_lem_34, IsMvpolyPolyCardExistsPred10⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (J × (Fin p → IsMatrixSumEqPred s N d)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ h_step_hyp_52166 ∪ ⋃ j, T j)
    ((((((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union f₇).union (Set.finite_iUnion f))
  subst h_step_hyp_22512
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, matrix_linear_le_lem_2088⟩, matrix_linear_lt_lem_352⟩, matrix_linear_prop_lem_1706⟩, matrix_linear_eq_lem_1684⟩, t8⟩, t10⟩ := hT
  have hF' : IsSuppSubsetPred d F₁ := fun α hα => polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420 (by
    rwa [← IsArtinGaloisLtPred82, support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective])
  choose h' artin_galois_eq_lem_8148 using fun j => tensor_liouville_eq_lem_86 A (h j) (fun a b => matrix_linear_prop_lem_1706 (j, a, b)) fun a b => matrix_linear_eq_lem_1684 (j, a, b)
  have em : ∀ j, MvPolynomial.map (A.val : A →+* E) (matrixSumMatrixDef_20 (h' j).val F₁) = matrixSumMatrixDef_20 (h j).val F := fun j => by
    rw [((artin_galois_le_lem_2234 s N A F₁).2.2.2.2.2.1 E _).1, artin_galois_eq_lem_8148, IsArtinGaloisLtPred82]
  have h_step_hyp_7124 := matrixLinearDef_900 AlgebraicNumbers E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ (CoreArithmeticNs30 s N d) (Fin q')
  obtain ⟨M, M0, MatrixLinearNs328, M2⟩ : ∃ M : Option (Fin q₀ ⊕ J × Fin e.t × (Fin p → IsMatrixSumEqPred s N d)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, matrix_linear_le_lem_2088 (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, matrix_linear_lt_lem_352 ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), IsWittSubspacePropPred8 ϑ ν δ₁ G₁ P (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (mvpolyPolyMatrixDef_16 (matrixSumMatrixDef_20 (h x.1).val F) (e.φ x.2.1)) = 1 ∧ ∀ α, (matrixSumMatrixDef_20 (h x.1).val F).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((matrixSumMatrixDef_20 (h x.1).val F).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) h_le_hyp_10430
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, h_step_hyp_7124 (Fin w) u u' θ ϑ ν (mvpoly_poly_log_height_le_lem_8 d F₁) G₁ P _ a B' mvpoly_poly_ideal_mem_lem_34 hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) h_le_hyp_10430 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, MatrixLinearNs328])
      exact ⟨w, a, 1, h_step_hyp_7124 (Fin w) u u' θ ϑ ν (mvpoly_poly_log_height_le_lem_8 d F₁) G₁ P _ a B' mvpoly_poly_ideal_mem_lem_34 hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := convexMeasureDef_320 AlgebraicNumbers E p m A τ₁ δ δ₁ y bs ring hδ s N n d N' d' r q e' l S (Fin q') u u' θ ϑ ν e F₁ G₁ P
        (h' j) t (M (some (.inr (j, t, α)))) mvpoly_poly_ideal_mem_lem_34 hF' (hT' j A (A.val : A →+* E) _ Subtype.val_injective
          (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((MatrixLinearNs2856.tensorLiouvilleDef_120 o.mvpoly_poly_log_height_le_lem_8 _ _).trans (congrArg _ (em j))))
      have hc : ∀ β, (((matrixSumMatrixDef_20 (h' j).val F₁).coeff β : A) : E) = (matrixSumMatrixDef_20 (h j).val F).coeff β := fun β =>
        em j ▸ (coeff_map (A.val : A →+* E) _ _).symm
      have core_arithmetic_eq_lem_15176 : ((mvpolyPolyMatrixDef_16 (matrixSumMatrixDef_20 (h' j).val F₁) (e.φ t) : A) : E) = mvpolyPolyMatrixDef_16 (matrixSumMatrixDef_20 (h j).val F) (e.φ t) :=
        em j ▸ (((artin_galois_le_lem_2234 s N A _).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc β)).mpr (hO.2 β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc β))) :)
      · rw [Subalgebra.coe_pow, core_arithmetic_eq_lem_15176, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, h_eq_hyp_8246, hs⟩ := idealDef_134 AlgebraicNumbers E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ (CoreArithmeticNs30 s N d)
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (mvpoly_poly_log_height_le_lem_8 d F₁) G₁ P M a b B hp mvpoly_poly_ideal_mem_lem_34 IsMvpolyPolyCardExistsPred10 fb ⟨none, M0, hQ none⟩
  have sumZmodDef_10 : ∀ i, ((mvpoly_poly_eq_lem τ₁ i : A) : E) = mvpoly_poly_eq_lem (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, h_eq_hyp_8246, fun O hO => ⟨?_, fun j tac_step_4 => ?_⟩⟩
  · obtain ⟨μ, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := polynomial_rings_iff_lem_290 O hO
    obtain ⟨R, hR, iR⟩ := core_arithmetic_eq_lem_90 O (of fun b i => D μ b (z μ i) / z μ i) core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R * of fun a b => D μ a (τ₁ b), ?_, fun i => polynomial_rings_le_lem_4 O π _ R _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 i I
      simp only [MatrixLinearNs328, sumZmodDef_10] at this
      exact this
  · obtain ⟨u1, t, core_arithmetic_eq_lem_20322⟩ := (e.good E O _ (gj j).matrix_linear_eq_zero_lem_420).1 tac_step_4
    obtain ⟨α, v1, v2⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 O (fun a (β : IsMatrixSumEqPred s N d) => δ a ((matrixSumMatrixDef_20 (h j).val F).coeff β.1)) fun v core_arithmetic_eq_lem_15176 =>
      propIndicator artin_galois_le_lem_2234 bs inj (h j) v (all (gj j).matrix_linear_eq_zero_lem_420 (fun x => ∑ a, v a * δ a x = 0) (by simp) core_arithmetic_eq_lem_15176)
    rw [hL] at v1 v2
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := hQ (some (.inr (j, t, α))) O ⟨core_arithmetic_eq_lem_20322, fun β => ⟨u1 β,
      all (gj j).matrix_linear_eq_zero_lem_420 (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 β⟩⟩
    refine ⟨fun b => (α b).1, L j α, v1, fun i I => ?_⟩
    have := hs O hO _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 i I
    simp only [M2, sumZmodDef_10] at this
    exact this

end ProjectiveVarieties
