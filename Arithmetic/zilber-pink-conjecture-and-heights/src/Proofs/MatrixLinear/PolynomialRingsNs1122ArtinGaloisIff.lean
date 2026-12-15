import Proofs.PolynomialRings.MatrixLinearNs1232CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1232ArtinGaloisEq
import Proofs.MatrixLinear.LMatrixLinear1410
import Proofs.ComplexAnalytic.GCoreArithmeticNs1836

set_option autoImplicit false
noncomputable section
namespace PureShimura.G.PolynomialRingsNs1122
open Matrix PureShimura.L PureShimura.MatrixLinearNs1232 MvPolynomial
variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n}

variable (D U) in
def nz : MatrixLinearNs1520 D.n := ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin
theorem artin_galois_iff_lem_468 {x : IsPolynomialRingsEqPred490 D.n ℚ} : x ∈ nz D U ↔ ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U := by
  simp only [nz, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun u _ => by rw [matrix_eq_lem_1910, neg_mem_iff]
theorem matrix_linear_iff_lem_236 {y : IsPolynomialRingsEqPred490 D.n ℝ} : y ∈ matrixLinearDef_666 (nz D U) ↔ ∀ u ∈ U, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 u ∈ matrixLinearDef_666 U := by
  simp only [L.matrix_linear_iff_lem_1258, artin_galois_iff_lem_468, submodule_mem_lem_92]
  exact ⟨fun h u a φ => h φ u a, fun h φ u a => h u a φ⟩
variable (D U) in
def matrixLinearDef_1292 : MatrixLinearNs1520 (D.n + D.n) := ((nz D U).comap (LinearMap.fst ℚ _ _) ⊓ U.comap (LinearMap.snd ℚ _ _ - LinearMap.fst ℚ _ _)).map (coreArithmeticDef_2656 ℚ)
theorem matrix_linear_iff_lem_474 {a b : IsPolynomialRingsEqPred490 D.n ℚ} : tendstoDef_18 a b ∈ matrixLinearDef_1292 D U ↔ a ∈ nz D U ∧ b - a ∈ U :=
  ⟨fun ⟨p, h, e⟩ => by
    obtain ⟨rfl, rfl⟩ := (core_arithmetic_iff_lem_662 p.1 a p.2 b).1 e
    exact h, fun h => ⟨(a, b), h, rfl⟩⟩
theorem matrix_linear_iff_lem_1222 {a b : IsPolynomialRingsEqPred490 D.n ℝ} : tendstoDef_18 a b ∈ matrixLinearDef_666 (matrixLinearDef_1292 D U) ↔ a ∈ matrixLinearDef_666 (nz D U) ∧ b - a ∈ matrixLinearDef_666 U := by
  have e : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ tendstoDef_18 a b = tendstoDef_18 (φ ∘ a) (φ ∘ b) := fun φ => core_arithmetic_eq_lem_16482 a b φ
  have e' : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (b - a) = φ ∘ b - φ ∘ a := fun φ => funext fun i => φ.map_sub _ _
  simp only [L.matrix_linear_iff_lem_1258, e, e', matrix_linear_iff_lem_474, forall_and]
theorem matrix_linear_eq_lem_6558 (h : D.Sub U) : (coeffDef_22 D D).Sub (matrixLinearDef_1292 D U) := fun x hx z hz => by
  obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 (n := D.n) (n' := D.n) x
  obtain ⟨a', b', rfl⟩ := core_arithmetic_iff_lem_196 (n := D.n) (n' := D.n) z
  obtain ⟨c, d⟩ := matrix_linear_iff_lem_474.1 hx
  obtain ⟨c', d'⟩ := matrix_linear_iff_lem_474.1 hz
  have e : ad (contDef_4 D.L D.L) ℚ (tendstoDef_18 a b) *ᵥ tendstoDef_18 a' b' = tendstoDef_18 (ad D.L ℚ a *ᵥ a') (ad D.L ℚ b *ᵥ b') := by rw [core_arithmetic_eq_lem_2720, inj_lt_lem_12]
  refine e.symm ▸ matrix_linear_iff_lem_474.2 ⟨artin_galois_iff_lem_468.2 fun u hu => ?_, ?_⟩
  · rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (artin_galois_iff_lem_468.1 c _ (artin_galois_iff_lem_468.1 c' u hu)) (artin_galois_iff_lem_468.1 c' _ (artin_galois_iff_lem_468.1 c u hu))
  · have : ad D.L ℚ b *ᵥ b' - ad D.L ℚ a *ᵥ a' =
        ad D.L ℚ (b - a) *ᵥ (b' - a') + ad D.L ℚ a *ᵥ (b' - a') - ad D.L ℚ a' *ᵥ (b - a) := by
      rw [matrix_eq_lem_1910 a', matrix_linear_eq_lem_7996]
      simp only [sub_mulVec, mulVec_sub]
      abel
    rw [this]
    exact sub_mem (add_mem (h _ d _ d') (artin_galois_iff_lem_468.1 c _ d')) (artin_galois_iff_lem_468.1 c' _ d)
theorem matrix_linear_iff_lem_1128 {y a b : IsPolynomialRingsEqPred490 D.n ℝ} (h : D.ArtinGaloisNs1668 U y) : tendstoDef_18 a b ∈ (coeffDef_22 D D).submoduleAbsDef (matrixLinearDef_1292 D U) (tendstoDef_18 y y) ↔ D.ArtinGaloisNs1668 U a ∧ b ∈ D.submoduleAbsDef U a := by
  have m := matrix_linear_iff_lem_236.2 h.2.2
  have e : (tendstoDef_18 a b - tendstoDef_18 y y ∈ matrixLinearDef_666 (matrixLinearDef_1292 D U)) ↔ a ∈ matrixLinearDef_666 (nz D U) ∧ b - a ∈ matrixLinearDef_666 U := by
    rw [core_arithmetic_eq_lem_4378, matrix_linear_iff_lem_1222, sub_sub_sub_cancel_right, Submodule.sub_mem_iff_left _ m]
  exact ⟨fun k => ⟨⟨((core_arithmetic_iff_lem_788 a b).1 k.1).1, h.2.1, matrix_linear_iff_lem_236.1 (e.1 k.2).1⟩, ((core_arithmetic_iff_lem_788 a b).1 k.1).2, (e.1 k.2).2⟩,
    fun k => ⟨(core_arithmetic_iff_lem_788 a b).2 ⟨k.1.1, k.2.1⟩, e.2 ⟨matrix_linear_iff_lem_236.2 k.1.2.2, k.2.2⟩⟩⟩
theorem matrix_linear_iff_lem_1068 (lv : F.CanonicalHeights) {M : ℕ} (h3 : 3 ∣ M) {y p q : IsPolynomialRingsEqPred490 D.n ℝ} (h : D.ArtinGaloisNs1668 U y) :
    tendstoDef_18 p q ∈ abelian_heights_le_lem_94 ((coeffDef_22 D D).core_arithmetic_eq_of_matrix_lem_476 M) ((coeffDef_22 D D).submoduleAbsDef (matrixLinearDef_1292 D U) (tendstoDef_18 y y)) ↔
      ∃ a, D.ArtinGaloisNs1668 U a ∧ p ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {a} ∧ q ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U a) := by
  constructor
  · rintro ⟨γ, g, u, hu, e⟩
    obtain ⟨α, c, β, d, rfl⟩ := (core_arithmetic_iff_lem_34 lv h3 γ).1 g
    obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 (n := D.n) (n' := D.n) u
    obtain ⟨e1, e2⟩ := (core_arithmetic_iff_lem_662 _ _ _ _).1 (e.trans (core_arithmetic_iff_lem_100 α β a b))
    exact ⟨a, ((matrix_linear_iff_lem_1128 h).1 hu).1, ⟨α, c, a, rfl, e1⟩, β, d, b, ((matrix_linear_iff_lem_1128 h).1 hu).2, e2⟩
  · rintro ⟨a, k, ⟨α, c, _, rfl, rfl⟩, β, d, b, hb, rfl⟩
    exact ⟨mvpoly_poly_eq_lem_28 α β, (core_arithmetic_iff_lem_34 lv h3 _).2 ⟨α, c, β, d, rfl⟩, tendstoDef_18 _ b, (matrix_linear_iff_lem_1128 h).2 ⟨k, hb⟩, (core_arithmetic_iff_lem_100 α β _ b).symm⟩

theorem rel (ch : N.PolynomialRingsMapsNs) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lv : F.CanonicalHeights) (base : IsConvexMeasureEqPred2) (alg : ArtinGaloisStruct436) : MvpolyPolyStruct108 := by
  intro D M κ _ θ 𝒯 m0 abelian_heights_eq_lem_2914 B U
  by_cases ex : ∃ y, D.ArtinGaloisNs1668 U y
  swap
  · exact ⟨{1}, 0, fun y h => (ex ⟨y, h⟩).elim, fun p _ q _ a b _ _ =>
      ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim, fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨y, h⟩ := ex
  obtain ⟨r, Θ, 𝒮, E⟩ := base (coeffDef_22 D D) M m0 abelian_heights_eq_lem_2914
  have norm_sum_eq_lem_28 : (coeffDef_22 D D).ArtinGaloisNs1668 (matrixLinearDef_1292 D U) (tendstoDef_18 y y) := L.abelian_heights_eq_lem_404 ⟨(core_arithmetic_iff_lem_788 y y).2 ⟨h.1, h.1⟩, matrix_linear_eq_lem_6558 h.2.1,
    matrix_linear_iff_lem_1222.2 ⟨matrix_linear_iff_lem_236.2 h.2.2, by rw [sub_self]; exact zero_mem _⟩⟩
  obtain ⟨T, hT, eT⟩ := (alg _ M _ Θ 𝒮 m0 abelian_heights_eq_lem_2914 E _ _ norm_sum_eq_lem_28).1.1
  obtain ⟨k, linear_recurrence_eq_lem_476, matrixLinearDef_580⟩ := B.full
  obtain ⟨l, -, artinGaloisDef_1418⟩ := E.full
  have key : ∀ F ∈ T, ∃ f : MvPolynomial (κ ⊕ κ) ℂ, ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      (eval (Sum.elim (a • θ p) (b • θ q)) f = 0 ↔ F (tendstoDef_18 p q) = 0) := fun F hF => by
    obtain ⟨j, P, hP, -, rfl⟩ := hT hF
    have polynomial_rings_iff_lem_218 : (coeffDef_22 D D).ArtinGaloisNs1316 M (k * (l * j)) fun u => eval (Θ u) (P ^ k) := by
      rw [show k * (l * j) = l * (j * k) by ring]
      exact (artinGaloisDef_1418 _ _).2 ⟨_, hP.pow k, fun _ _ => rfl⟩
    obtain ⟨N, Q, R, ho, e⟩ := artin_galois_eq_lem_6386 D.X D.X θ θ (fun p q => eval (Θ (tendstoDef_18 p q)) (P ^ k)) (l * j) (l * j)
      (fun q hq => (matrixLinearDef_580 _ _).1 (polynomial_rings_eq_lem_5438 ch cn lv abelian_heights_eq_lem_2914 polynomial_rings_iff_lem_218 hq)) fun p hp => (matrixLinearDef_580 _ _).1 (polynomial_rings_eq_lem_162 ch cn lv abelian_heights_eq_lem_2914 polynomial_rings_iff_lem_218 hp)
    refine ⟨∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i), fun p hp q hq a b a0 matrix_linear_eq_lem_4104 => ?_⟩
    have : eval (Sum.elim (a • θ p) (b • θ q)) (∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i)) =
        (a * b) ^ (l * j) * eval (Θ (tendstoDef_18 p q)) P ^ k := by
      rw [← map_pow, show eval (Θ (tendstoDef_18 p q)) (P ^ k) = _ from e p hp q hq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, eval_rename, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, artin_galois_eq_zero_of_mvpoly_poly_lem_26 (ho i).1, artin_galois_eq_zero_of_mvpoly_poly_lem_26 (ho i).2, mul_pow]
      ring
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ (mul_ne_zero a0 matrix_linear_eq_lem_4104)), pow_eq_zero_iff linear_recurrence_eq_lem_476.ne']
  choose! f hf using key
  obtain ⟨𝓡, e⟩ := IsNoetherian.noetherian (Ideal.span (f '' T))
  refine ⟨𝓡, D.finrankDef_12 U y, fun x k => (finrank_le_lem_46 h k.1).antisymm (finrank_le_lem_46 k h.1), fun p hp q hq a b a0 matrix_linear_eq_lem_4104 => ?_⟩
  have s : ∀ S : Set (MvPolynomial (κ ⊕ κ) ℂ), (∀ g ∈ S, eval (Sum.elim (a • θ p) (b • θ q)) g = 0) ↔
      Ideal.span S ≤ RingHom.ker (eval (Sum.elim (a • θ p) (b • θ q))) := fun S =>
    ⟨fun h => Ideal.span_le.2 fun g m => RingHom.mem_ker.2 (h g m), fun h g m => RingHom.mem_ker.1 (h (Ideal.subset_span m))⟩
  refine ((s 𝓡).trans ?_).trans (matrix_linear_iff_lem_1068 lv abelian_heights_eq_lem_2914 h)
  rw [show Ideal.span (𝓡 : Set _) = Ideal.span (f '' T) from e, ← s, eT, Set.forall_mem_image]
  exact ⟨fun k => ⟨(core_arithmetic_iff_lem_788 p q).2 ⟨hp, hq⟩, fun F hF => (hf F hF p hp q hq a b a0 matrix_linear_eq_lem_4104).1 (k hF)⟩,
    fun k F hF => (hf F hF p hp q hq a b a0 matrix_linear_eq_lem_4104).2 (k.2 F hF)⟩

end PureShimura.G.PolynomialRingsNs1122
