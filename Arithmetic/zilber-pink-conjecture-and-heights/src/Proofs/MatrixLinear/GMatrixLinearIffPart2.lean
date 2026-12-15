import Proofs.MatrixLinear.MixedShimuraNormIntegralEq
import Proofs.MatrixLinear.MixedShimuraAbsExists138
import Proofs.TensorLiouville.GHom

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open PureShimura PureShimura.L MixedShimura.L CoreArithmeticNs3622 MvPolynomial Matrix
open MatrixLinearNs2372.F (linear_recurrence_le_lem Closed2 IsMvpolyPolyCoeffExistsPred32)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {l : B.L r}

theorem matrix_linear_iff_lem_1142 (a : CoreArithmeticStruct268) {𝔩 : MatrixLinearNs2372.Lie (g + r)} (p : ∀ A ∈ 𝔩, OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A) : ∃ 𝔮 : MatrixLinearNs2372.Lie (g + r), (∀ A ∈ 𝔮, OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A) ∧ 𝔩 ≤ 𝔮 ∧
    𝔮 ≤ 𝔩.normalizer ∧ ∀ T, OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T ↔ OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.val_fld_3830 g r).2.1
  exact ⟨𝔭 ⊓ 𝔩.normalizer, fun A h => (p1 A).1 h.1, le_inf (fun A h => (p1 A).2 (p A h)) 𝔩.le_normalizer, inf_le_right, fun T =>
    ⟨fun h => (p2 T h.1).1.tensor_liouville_le_lem_206 a.l h, fun h => (((a.l.val_fld_3830 g r).2.2 T h.1).2.2.2.1 _ p).2 ((h.matrix_linear_le_lem_1848 a.l).trans inf_le_right)⟩⟩
theorem artin_galois_eq_lem_2904 (a : CoreArithmeticStruct268) (convex_measure_eq_lem_2560 : IsAbsIffPred12) {x x₁ : B.P r} (n : ArtinGaloisNs1668 l x) (n₁ : ArtinGaloisNs1668 l x₁) : finrankDef_12 l x = finrankDef_12 l x₁ := by
  obtain ⟨𝔮, -, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, artin_galois_le_lem_2152⟩ := matrix_linear_iff_lem_1142 a n.1.2.1
  obtain ⟨val_fld_1926, val_fld_1400, -, s, -⟩ := a.l.val_fld_5846 g r _ l.1 ⊥ _ ((artin_galois_le_lem_2152 _).1 n₁.1) witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 (submodule_le_lem_46 a _)
  obtain ⟨T, abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := s.ex _ ((artin_galois_le_lem_2152 _).1 n.1)
  obtain ⟨T', complexAnalyticDef_128, complexAnalyticDef_66, -⟩ := s.ex _ ((artin_galois_le_lem_2152 _).1 n₁.1)
  have e2 := (a.l.val_fld_3704 g r _ _ _ ⊥ _ _ _ s (submodule_le_lem_46 a _) ((artin_galois_le_lem_2152 _).1 n.1) abelianHeightsDef_260 complexAnalyticDef_38).2.1
  have matrix_linear_eq_lem_662 := (a.l.val_fld_3704 g r _ _ _ ⊥ _ _ _ s (submodule_le_lem_46 a _) ((artin_galois_le_lem_2152 _).1 n₁.1) complexAnalyticDef_128 complexAnalyticDef_66).2.1
  have matrix_linear_eq_lem_8308 := ((artin_galois_le_lem_2152 _).1 n.1).submodule_mem_lem_382 a.l ((artin_galois_le_lem_2152 _).1 n₁.1)
  have core_arithmetic_eq_lem_18972 := complexAnalyticDef_38.submodule_mem_lem_382 a.l complexAnalyticDef_66
  obtain ⟨c1, c2, -⟩ := matrix_linear_mem_lem_70 (B := B) a convex_measure_eq_lem_2560 n.1
  obtain ⟨d1, d2, -⟩ := matrix_linear_mem_lem_70 (B := B) a convex_measure_eq_lem_2560 n₁.1
  have matrix_linear_eq_lem_12938 := finrank_le_lem_46 c1 d1.1
  have combinatoricsGraphDef_634 := finrank_le_lem_46 d1 c1.1
  have combinatoricsGraphDef_290 := finrank_le_lem_46 (matrix_linear_exists_lem_1524 a convex_measure_eq_lem_2560 n).1 n₁.2.1
  have polynomial_rings_prop_lem_1164 := finrank_le_lem_46 (matrix_linear_exists_lem_1524 a convex_measure_eq_lem_2560 n₁).1 n.2.1
  rw [L.submodule_mem_lem_382 a n.1.2.1, L.submodule_mem_lem_382 a n.1.2.1]; omega
theorem matrix_linear_iff_lem_168 {E E₂ : PolynomialRingsNs280} {f f' : Fin E.n → Fin E₂.n} (i : L.MatrixLinearNs1568 E₂ E f) (i' : L.MatrixLinearNs1568 E₂ E f') {U : MatrixLinearNs1520 E.n} (s : E.Sub U) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ matrixLinearDef_666 G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U) ∧ z ∘ f' - z ∘ f ∈ matrixLinearDef_666 U := by
  refine ⟨matrixLinearDef_962 f (norm_integral_eq_of_measurable_lem E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f),
    fun a u b v => ⟨i.core_arithmetic_prop_lem_12 (matrix_linear_iff_lem_824 le_rfl) a u.1 b v.1, ?_⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1 _ v1) (v.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [matrix_eq_lem_1910 (b ∘ f)]
    simp only [matrix_linear_eq_lem_7996, sub_mulVec, mulVec_sub]; abel
  · rw [submodule_eq_lem_226, Submodule.mem_inf, matrix_linear_iff_lem_1224, matrix_linear_iff_lem_514]
    simp only [matrix_linear_iff_lem_1258]
    refine and_congr_right fun _ => forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]

theorem witt_subspace_eq_lem_578 (a : CoreArithmeticStruct268) (y₀ : CoreArithmeticStruct132) (rel : IsWittSubspaceDvdPred6) : IsWittSubspaceDvdPred fun g r M _ _ B κ _ θ => ∀ c₀ (l : B.L r),
    ∃ 𝓡 : Finset (MvPolynomial ((OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ) ⊕ OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ) ℂ), ∀ p ∈ B.X r, ∀ q ∈ B.X r, artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ p c₀ ≠ 0 →
      artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ p) (linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ q)) f = 0) ↔
        ∃ y, ArtinGaloisNs1668 l y ∧ p ∈ abelian_heights_le_lem_94 M {y} ∧ q ∈ abelian_heights_le_lem_94 M (submoduleAbsDef l y)) := fun g =>
  OptimalSubvarieties.ConvexMeasureNs412.mono (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (rel g) (a.b.val_fld_5882 g)) fun M _ ⟨rel, mu⟩ r _ _ h3 B κ _ θ 𝒯 b c₀ l => by
  by_cases ex : ∃ y, ArtinGaloisNs1668 l y
  swap
  · exact ⟨{1}, fun p _ q _ _ _ => ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim,
      fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨x₁, n₁⟩ := ex
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨𝔮, q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, artin_galois_le_lem_2152⟩ := matrix_linear_iff_lem_1142 a n₁.1.2.1
  obtain ⟨𝔥, h_iff_hyp_74⟩ := (a.l.val_fld_366 g r g r).2.2.2 _ l.1 𝔮 q0 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 le_rfl
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd B.E B.E
  obtain ⟨G, g1, g2⟩ := matrix_linear_iff_lem_168 (matrix_linear_eq_lem_8366 h₂) (matrix_linear_eq_lem_1284 h₂) n₁.2.2.1
  obtain ⟨T, t1, t2⟩ := rel h3 r _ _ 𝒟 𝒟 B B E₂ e₂ 𝔥 G _ _ _ _ _ _ ⊤ h₂ b b le_top (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    fun Y hY => by
      obtain ⟨T, T', e, a1, a2, a3⟩ := (h_iff_hyp_74 Y).1 hY
      refine ⟨T, T', e, fun Z z Z' z' => (h_iff_hyp_74 _).2 ⟨Z, Z', rfl, a1.artin_galois_iff_lem_678.1 (OptimalSubvarieties.submodule_exists_lem_20 (submodule_le_lem_46 a _) _ z),
        a2.artin_galois_iff_lem_678.1 (OptimalSubvarieties.submodule_exists_lem_20 (submodule_le_lem_46 a _) _ z'), z'.1, ?_⟩⟩
      simpa using sub_mem (add_mem (OptimalSubvarieties.linear_recurrence_iff_lem_90 (submodule_le_lem_46 a _) z'.2) a3.2) (OptimalSubvarieties.linear_recurrence_iff_lem_90 (submodule_le_lem_46 a _) z.2)
  have absDef_436 : ∀ z z', CoreArithmeticNs6 B B e₂ 𝔥 G z z' ↔ ArtinGaloisNs1668 l z ∧ z' ∈ submoduleAbsDef l z := fun z z' => by
    have matrix_linear_ne_zero_lem_334 := g2 (MatrixLinearNs806.card_abs_prod_le_lem e₂ (B.IsMatrixLinearLePred z) (B.IsMatrixLinearLePred z'))
    rw [tensorLiouvilleDef_136, tensorLiouvilleDef_94] at matrix_linear_ne_zero_lem_334
    refine ⟨fun ⟨c1, c2, _, matrix_linear_eq_lem_12938⟩ => ?_, fun w => ⟨(h_iff_hyp_74 _).2 ⟨_, _, rfl, (artin_galois_le_lem_2152 _).1 w.1.1,
      ((artin_galois_le_lem_2152 _).1 w.1.1).artin_galois_iff_lem_678.1 (OptimalSubvarieties.submodule_exists_lem_20 witt_subspace_eq_lem_336 _ w.2.1), w.2.1⟩, (h₂.2.1 _ _).2 ⟨w.1.2.1, w.2.2.1⟩, g1, matrix_linear_ne_zero_lem_334.2 ⟨w.1.2.2.2, w.2.2.2⟩⟩⟩
    obtain ⟨T, T', e, a1, -, a3⟩ := (h_iff_hyp_74 _).1 c1
    obtain ⟨rfl, rfl⟩ := matrix_linear_eq_lem_12146 e
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := (h₂.2.1 _ _).1 c2
    exact ⟨⟨(artin_galois_le_lem_2152 _).2 a1, m1, n₁.2.2.1, (matrix_linear_ne_zero_lem_334.1 matrix_linear_eq_lem_12938).1⟩, a3, log_sum_prod_exists_lem, (matrix_linear_ne_zero_lem_334.1 matrix_linear_eq_lem_12938).2⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ i, (𝒟.α i).degree = d := (isEmpty_or_nonempty _).elim (fun h => ⟨0, h.elim⟩) fun ⟨i⟩ => ⟨_, fun k => (𝒟.hom k i).1⟩
  let core_arithmetic_eq_zero_lem_70 := fun i : Fin 𝒟.n × κ => rename (·, c₀.2) (monomial (𝒟.α i.1) (1 : ℂ)) * .X (c₀.1, i.2)
  have complexAnalyticDef_58 : ∀ p, artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ p c₀ ≠ 0 → ∃ s, s ≠ 0 ∧ ∀ i, eval (linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ p) (core_arithmetic_eq_zero_lem_70 i) = s * artin_galois_exists_lem_240 𝒟.θ θ p i := fun p n =>
    have n := mul_ne_zero_iff.1 n
    ⟨_, mul_ne_zero (pow_ne_zero d (inv_ne_zero n.1)) (inv_ne_zero n.2), fun i => by
      rw [map_mul, eval_rename, eval_X, show linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ p ∘ (·, c₀.2) = (OptimalSubvarieties.co M p.1 c₀.1)⁻¹ • OptimalSubvarieties.co M p.1 from
        funext fun k => (mul_div_mul_right _ _ n.2).trans (div_eq_inv_mul _ _), PureShimura.G.hom (isHomogeneous_monomial _ (hd _)), eval_monomial,
        one_mul, show linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ p (c₀.1, i.2) = _ from (mul_div_mul_left _ _ n.1).trans (div_eq_inv_mul _ _),
        mul_mul_mul_comm]
      rfl⟩
  choose! k P hP using t1
  obtain ⟨𝓡, h_step_hyp_19396⟩ := PureShimura.G.core_arithmetic_exists_lem_676 ((fun F => bind₁ (fun i => rename Sum.inl (core_arithmetic_eq_zero_lem_70 i.1) * rename Sum.inr (core_arithmetic_eq_zero_lem_70 i.2)) (@P F)) '' T)
  refine ⟨𝓡, fun p hp q hq p0 q0 => (h_step_hyp_19396 _).trans (Iff.trans ?_ ((Set.ext_iff.1 t2 (p, q)).symm.trans ?_))⟩
  · obtain ⟨s, s0, e⟩ := complexAnalyticDef_58 p p0
    obtain ⟨s', s1, e'⟩ := complexAnalyticDef_58 q q0
    refine Set.forall_mem_image.trans ((forall₂_congr fun F u => ?_).trans (and_iff_right ⟨hp, hq⟩).symm)
    simp only [OptimalSubvarieties.matrix_linear_eq_lem_13820, map_mul, PureShimura.G.poly_eq_of_mvpoly_lem_20, PureShimura.G.cont_eventually_lem_4, e, e', mul_mul_mul_comm s]
    rw [congrFun (hP u).2.2 (p, q)]
    exact (iff_of_eq (congrArg (· = 0) (PureShimura.G.hom (hP u).1 (s * s') _))).trans (mul_eq_zero.trans
      (or_iff_right (pow_ne_zero _ (mul_ne_zero s0 s1))))
  · simp only [Set.mem_setOf_eq, absDef_436]
    refine ⟨fun ⟨_, z, c1, z', c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ => ?_, fun ⟨y, c1, c2, matrix_linear_eq_lem_12938⟩ => ?_⟩
    · obtain ⟨_, rfl, d1, -⟩ := artin_galois_exists_lem_600 a (Set.singleton_subset_iff.2 hp) c1
      obtain ⟨_, rfl, d2, -⟩ := artin_galois_exists_lem_600 a (Set.singleton_subset_iff.2 hq) c2
      exact ⟨z, matrix_linear_eq_lem_12938, d1, matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 combinatoricsGraphDef_634) d2⟩
    · obtain ⟨_, rfl, d1, -⟩ := artin_galois_exists_lem_600 a (Set.singleton_subset_iff.2 (matrix_linear_mem_lem_1662 c1.1.1 c1.2.1)) c2
      obtain ⟨z', d2, d3, -⟩ := artin_galois_exists_lem_600 a (fun z u => matrix_linear_mem_lem_1662 u.1.1 u.2.1) matrix_linear_eq_lem_12938
      exact ⟨⟨hp, hq⟩, _, d1, z', d3, c1, d2⟩
end MixedShimura.G
