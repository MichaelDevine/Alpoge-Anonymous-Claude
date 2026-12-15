import Proofs.PolynomialRings.TSchemesCurvesNs30
import Proofs.PolynomialRings.TConvexMeasureLe
import Proofs.MatrixLinear.MatrixLinearNs192MatrixLinearMatrix
import Proofs.MatrixLinear.AMatrixLinearEqPart4

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.T
open MvPolynomial Filter Topology Set Function PureShimura PureShimura.MatrixLinearNs806.MatrixLinearNs1610 MixedShimura MixedShimura.CoreArithmeticNs3622 MixedShimura.T MixedShimura.M PureShimuraBounds.U
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (Closed2 polynomial_rings_iff_lem_218 CoreArithmeticNs262 linear_recurrence_le_lem)
open OptimalSubvarieties (co absDef_574 MatrixLinearNs1276 DetStruct)
open MixedShimura.MatrixLinearNs1010 (matrix_linear_eq_lem_3008 matrix_linear_eq_lem_12252 mvpoly_poly_iff_lem_150 core_arithmetic_ne_zero_lem_678)

variable {g r j M M' : ℕ} {B : CoreArithmeticNs3622 g} {B' : CoreArithmeticNs3622 (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n} {κ κ' : Type} [Fintype κ] [Fintype κ']
  {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {θ' : IsPolynomialRingsEqPred490 B'.D.n ℝ → κ' → ℂ}
abbrev mvpolyPolyIdealDef_20 (B : CoreArithmeticNs3622 g) (r j : ℕ) : Set (Fin j → B.P r) := univ.pi fun _ => B.X r
variable (M θ) in
abbrev mvpolyPolyIdealDef_116 (p : Fin j → B.P r) (c : Fin j → OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ) : ℂ := ∏ i, artin_galois_exists_lem_240 (co M) θ (p i) (c i)
theorem polynomial_rings_prop_of_prod_lem_12 {A ι : Type} {φ : A → ι → ℂ} {p q : Fin j → A} {c : Fin j → ι} (n : ∏ i, φ (q i) (c i) ≠ 0)
    (h : ConvexMeasureNs1122 (fun c : Fin j → ι => ∏ i, φ (p i) (c i)) fun c => ∏ i, φ (q i) (c i)) (i) : ConvexMeasureNs1122 (φ (p i)) (φ (q i)) :=
  have n' := core_arithmetic_ne_zero_lem_678 h n
  mvpoly_poly_iff_lem_150 (Finset.prod_ne_zero_iff.1 n' i (Finset.mem_univ i)) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i)) (funext fun t =>
    (prod_eq_lem_164 n' i t).symm.trans ((OptimalSubvarieties.C.mvpoly_poly_iff_lem_160 h c _).symm.trans (prod_eq_lem_164 n i t)))
theorem cont_eq_lem_18 : Continuous (matrixLinearDef_486 (r := r) e) := by
  have u : Continuous fun (p : Fin j → B.P r) i => (p i).1 := continuous_pi fun i => (continuous_apply i).fst
  have v : Continuous fun p : Fin j → B.P r => PureShimuraBounds.U.matrixLinearDef_486 e fun i => (p i).2 :=
    continuous_pi fun t => (continuous_apply (e.symm t).2).comp (continuous_apply (e.symm t).1).snd
  exact ((polynomial_rings_mem_of_cont_abs_lem j).comp u).prodMk v
variable (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (tensorPower : PureShimuraBounds.U.PolynomialRingsNs922 e) (L : MatrixLinearNs2280 B r M θ) (L' : MatrixLinearNs2280 B' (r * j) M' θ') {p q : Fin j → B.P r}
include L in
theorem mvpolyPolyProdDef_8 : ∃ 𝒯, MatrixLinearNs2372.F.ArtinGaloisNs80 (mvpolyPolyIdealDef_20 B r j) (mvpolyPolyIdealDef_116 M θ) 𝒯 :=
  PolynomialRingsNs1360.convexMeasureDef_26 L.mod.choose_spec (Y := mvpolyPolyIdealDef_20 B r j) (π := id) (fun _ u i => u i trivial) fun p u => ⟨p, fun i _ => u i, rfl⟩
include L in
theorem polynomial_rings_iff_lem_224 (u : p ∈ mvpolyPolyIdealDef_20 B r j) (v : q ∈ mvpolyPolyIdealDef_20 B r j) : ConvexMeasureNs1122 (mvpolyPolyIdealDef_116 M θ p) (mvpolyPolyIdealDef_116 M θ q) ↔ ∀ i, q i ∈ abelian_heights_le_lem_94 M {p i} := by
  refine ⟨fun h i => ?_, fun h => PolynomialRingsNs1360.matrix_linear_eq_of_matrix_lem_4 (u := fun i => artin_galois_exists_lem_240 (co M) θ (p i)) (v := fun i => artin_galois_exists_lem_240 (co M) θ (q i)) fun i =>
    (L.sep _ (u i trivial) _ (v i trivial)).2 (h i)⟩
  obtain ⟨c, n⟩ := ne_iff.1 ((mvpolyPolyProdDef_8 L).choose_spec.ne q v)
  exact (L.sep _ (u i trivial) _ (v i trivial)).1 (polynomial_rings_prop_of_prod_lem_12 n h i)
include a
include tensorPower in
theorem convex_measure_mem_lem_12 : MapsTo (matrixLinearDef_486 e) (mvpolyPolyIdealDef_20 B r j) (B'.X (r * j)) :=
  fun _ u => ⟨OptimalSubvarieties.MatrixLinearNs192.matrix_linear_prop_of_matrix_abs_lem_6 j _ fun i => (u i trivial).1, (tensorPower.2.1 _).2 fun i => (u i trivial).2⟩
include x
theorem artinGaloisDef_26 {p q : B.P r} (u : p ∈ B.X r) : q ∈ abelian_heights_le_lem_94 M {p} → q ∈ B.X r := by
  rintro ⟨γ, v, δ, w, _, rfl, rfl⟩
  exact core_arithmetic_mem_lem_602 a x (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l v) w u
include L in
theorem e2 (W) : deriv_norm_integral_le_lem_2 e M W = abs_lt_lem_58 (mvpolyPolyIdealDef_20 B r j) (mvpolyPolyIdealDef_116 M θ) (matrixLinearDef_486 e) W :=
  Set.ext fun q => ⟨fun ⟨p, u, v⟩ => have o : q ∈ mvpolyPolyIdealDef_20 B r j := fun i _ => artinGaloisDef_26 a x (u i).1 (u i).2
      ⟨o, p, fun i _ => (u i).1, (polynomial_rings_iff_lem_224 L (fun i _ => (u i).1) o).2 fun i => (u i).2, v⟩,
    fun ⟨o, p, u, v, w⟩ => ⟨p, fun i => ⟨u i trivial, (polynomial_rings_iff_lem_224 L u o).1 v i⟩, w⟩⟩
include L in
theorem matrix_linear_prop_lem_1924 (u : p ∈ mvpolyPolyIdealDef_20 B r j) {c} (n : mvpolyPolyIdealDef_116 M θ p c ≠ 0) : ∃ K ⊆ mvpolyPolyIdealDef_20 B r j, IsCompact K ∧ ∀ᶠ u in 𝓝 (linear_recurrence_le_lem (mvpolyPolyIdealDef_116 M θ) c p),
    ∀ z ∈ mvpolyPolyIdealDef_20 B r j, mvpolyPolyIdealDef_116 M θ z c ≠ 0 → linear_recurrence_le_lem (mvpolyPolyIdealDef_116 M θ) c z = u → ∃ q ∈ K, ConvexMeasureNs1122 (mvpolyPolyIdealDef_116 M θ q) (mvpolyPolyIdealDef_116 M θ z) := by
  obtain ⟨m0, abelian_heights_eq_lem_2914, ⟨_, _, tac_step_4⟩, _, b⟩ := L.core_arithmetic_eq_of_matrix_lem_476
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M _ _ tac_step_4
  choose K linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 using fun i => MixedShimura.MatrixLinearNs1010.matrix_linear_prop_lem_1924 x coreArithmeticDef_2492 b m0 abelian_heights_eq_lem_2914 (u i trivial) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i))
  refine ⟨univ.pi K, pi_mono fun i _ => linear_recurrence_eq_lem_486 i, isCompact_univ_pi linear_recurrence_eq_lem_500, (eventually_all.2 fun i =>
    ((continuous_pi fun t => continuous_apply (update c i t)).tendsto' _ _ (funext (prod_eq_lem_164 n i))).eventually (linear_recurrence_eq_lem_320 i)).mono ?_⟩
  rintro _ y z v w rfl
  choose q witt_subspace_eq_lem_336 _ core_arithmetic_exists_lem_182 using fun i => artin_galois_exists_lem_600 a (linear_recurrence_eq_lem_486 i) (y i _ (v i trivial) (Finset.prod_ne_zero_iff.1 w i (Finset.mem_univ i))
    (funext (prod_eq_lem_164 w i)).symm)
  exact ⟨q, fun i _ => witt_subspace_eq_lem_336 i, (polynomial_rings_iff_lem_224 L (fun i _ => linear_recurrence_eq_lem_486 i (witt_subspace_eq_lem_336 i)) v).2 core_arithmetic_exists_lem_182⟩
include tensorPower L'
theorem abelian_heights_eq_lem_14 {Z} (s : Z ⊆ mvpolyPolyIdealDef_20 B r j) : abelian_heights_le_lem_94 M' (matrixLinearDef_486 e '' Z) = up (B'.X _) (artin_galois_exists_lem_240 (co M') θ') (matrixLinearDef_486 e) Z :=
  Set.ext fun w => ⟨fun ⟨γ, u, δ, v, _, ⟨p, m, y⟩, z⟩ => have o : w ∈ abelian_heights_le_lem_94 M' {matrixLinearDef_486 e p} := ⟨γ, u, δ, v, _, y.symm, z⟩
      have t := convex_measure_mem_lem_12 a tensorPower (s m)
      ⟨artinGaloisDef_26 a x t o, p, m, (L'.sep _ t _ (artinGaloisDef_26 a x t o)).2 o⟩,
    fun ⟨u, p, m, v⟩ => matrix_linear_subset_lem_24 (singleton_subset_iff.2 (mem_image_of_mem _ m)) ((L'.sep _ (convex_measure_mem_lem_12 a tensorPower (s m)) _ u).1 v)⟩
theorem core_arithmetic_eq_lem_154 (l1 : IsFinrankIffPred4) (matrixLinearDef_962 : MatrixLinearNs1632) : Closed2 (B'.X _) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (co M') θ')) (up (B'.X _) (artin_galois_exists_lem_240 (co M') θ') (matrixLinearDef_486 e) (mvpolyPolyIdealDef_20 B r j)) := by
  obtain ⟨-, mvpoly_poly_le_lem_86, ⟨k, hk⟩, -⟩ := matrixLinearDef_962 g r j B B' e tensorPower
  refine linear_recurrence_iff_lem_94.2 ⟨fun _ u => u.1, fun w u n => by_contra fun z => ?_⟩
  obtain ⟨_, -, p, m, -⟩ : (up (B'.X _) (artin_galois_exists_lem_240 (co M') θ') (matrixLinearDef_486 e) (mvpolyPolyIdealDef_20 B r j)).Nonempty := by_contra fun y =>
    z ⟨0, 1, isHomogeneous_one _ _, fun q v => (y ⟨q, v⟩).elim, (map_one _).trans_ne one_ne_zero⟩
  obtain ⟨o, v⟩ := ((l1 _ _ B').2 k _).1 ((hk _).2 ⟨convex_measure_mem_lem_12 a tensorPower m, p, rfl⟩)
  have := (L'.alg k _ o).1.1
  rw [show submoduleAbsDef k (matrixLinearDef_486 e p) = matrixLinearDef_486 e '' mvpolyPolyIdealDef_20 B r j from Set.ext fun t => ((v t).trans (hk t)).trans
    ⟨fun ⟨s, q, y⟩ => ⟨q, fun i _ => (mvpoly_poly_le_lem_86 q).1 (y ▸ s) i, y⟩, fun ⟨q, s, y⟩ => ⟨y ▸ convex_measure_mem_lem_12 a tensorPower s, q, y⟩⟩, abelian_heights_eq_lem_14 a x tensorPower L' subset_rfl] at this
  exact z ((linear_recurrence_iff_lem_94.1 this).2 w u n)
include L
theorem matrixDef_8 (val_iff_lem_160 : M ∣ M') (u : p ∈ mvpolyPolyIdealDef_20 B r j) : ∃ (m : ℕ) (μ : (Fin j → B.P r) → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ mvpolyPolyIdealDef_20 B r j, eval (artin_galois_exists_lem_240 (co M') θ' (matrixLinearDef_486 e q)) Q = μ q * mvpolyPolyIdealDef_116 M θ q i := by
  have matrix_det_ne_zero_of_lin_indep_lem_4 := OptimalSubvarieties.MatrixLinearNs192.abs_eq_zero_lem_336 a.b.hB1
  obtain ⟨-, abelian_heights_eq_lem_2914, -, _, b⟩ := L.core_arithmetic_eq_of_matrix_lem_476
  obtain ⟨m0', -, ⟨_, _, matrix_linear_prop_of_submodule_val_lem⟩, _, b'⟩ := L'.core_arithmetic_eq_of_matrix_lem_476
  obtain ⟨ι, hι⟩ := (matrix_det_ne_zero_of_lin_indep_lem_4 g r j M).2 M' m0' val_iff_lem_160
  choose μ n q hq using abs_exists_lem_474 a matrix_det_ne_zero_of_lin_indep_lem_4 m0' (dvd_trans (by norm_num) matrix_linear_prop_of_submodule_val_lem.polynomial_rings_prop_lem_952.2.1) j (fun i => (p i).1) fun i => (u i trivial).1
  choose c₀ n₀ using fun i => ne_iff.1 (b.model.ne _ (u i trivial).2)
  obtain ⟨⟨i₁, i₂⟩, n₁⟩ := ne_iff.1 (L'.mod.choose_spec.ne _ (convex_measure_mem_lem_12 a tensorPower u))
  obtain ⟨l, -, matrixLinearDef_580⟩ := b.full
  obtain ⟨_ | l', convexMeasureDef_642, h_eq_hyp_2014⟩ := b'.full
  · exact absurd convexMeasureDef_642 (lt_irrefl _)
  refine ⟨j + l, fun t => θ' (matrixLinearDef_486 e t).2 i₂ ^ j * co M' (matrixLinearDef_486 e t).1 i₁ ^ l * ∏ i, μ i (fun i => (t i).1) * θ (t i).2 (c₀ i) ^ l',
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (right_ne_zero_of_mul n₁)) (pow_ne_zero _ (left_ne_zero_of_mul n₁)))
      (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (n i) (pow_ne_zero _ (n₀ i))), fun c => ?_⟩
  obtain ⟨F, f1, f2⟩ := (convex_measure_le_lem_18 x abelian_heights_eq_lem_2914 j _ e tensorPower).1 _ (fun i y => θ y (c₀ i) ^ l' * θ y (c i).2) fun i => (matrixLinearDef_580 (l' + 1) _).2
    ⟨_, (isHomogeneous_X_pow (c₀ i) l').mul (isHomogeneous_X ℂ (c i).2), fun _ _ => by simp⟩
  obtain ⟨R, r1, r2⟩ := (h_eq_hyp_2014 l F).1 ⟨f1.1, fun γ v => mul_comm l _ ▸ f1.2 γ (core_arithmetic_le_lem_6248 x.lv _ val_iff_lem_160 v)⟩
  obtain ⟨G, g1, g2⟩ := IsWittSubspaceLtPred2 {()} (fun _ => ∏ i, .X (q i (ι (c i).1))) (fun _ => R) (m := j) (fun _ _ => ⟨by
    simpa using IsHomogeneous.prod Finset.univ (fun i => .X (q i (ι (c i).1))) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, r1⟩) i₁ i₂
  refine ⟨G, g1, fun t v => (g2 _ _).trans ((congrArg _ ?_).trans (mul_assoc _ _ _).symm)⟩
  rw [Finset.sum_singleton, map_prod, ← r2 _ (convex_measure_mem_lem_12 a tensorPower v).2, show F (matrixLinearDef_486 e t).2 = _ from f2 fun i => (t i).2, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [eval_X, show co M' (matrixLinearDef_486 e t).1 _ = _ from hq i _ (fun i => (t i).1) fun i => (v i trivial).1, ← hι, CoreArithmeticNs3622.artin_galois_exists_lem_240]; ring
theorem fin {W} (c : Closed2 (B'.X _) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (co M') θ')) W) : ∃ 𝒞 : Set (Set (B'.P (r * j))), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, Closed2 (B'.X _) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (co M') θ')) Y ∧ MatrixLinearNs2372.F.dim (B'.X _) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (co M') θ')) Y = MatrixLinearNs2372.F.dim (B'.X _) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (co M') θ')) W) ∧
      ∀ q ∈ mvpolyPolyIdealDef_20 B r j, q ∈ abs_lt_lem_58 (mvpolyPolyIdealDef_20 B r j) (mvpolyPolyIdealDef_116 M θ) (matrixLinearDef_486 e) W ↔ matrixLinearDef_486 e q ∈ ⋃₀ 𝒞 := by
  have matrix_det_ne_zero_of_lin_indep_lem_4 := OptimalSubvarieties.MatrixLinearNs192.abs_eq_zero_lem_336 a.b.hB1
  have abelian_heights_eq_lem_2914 := L.core_arithmetic_eq_of_matrix_lem_476.2.1
  obtain ⟨m0', -, ⟨_, _, matrix_linear_prop_of_submodule_val_lem⟩, _, b'⟩ := L'.core_arithmetic_eq_of_matrix_lem_476
  have mb' := a.b.val_fld_5832 _ (r * j) M' _ _ matrix_linear_prop_of_submodule_val_lem
  have s := (linear_recurrence_iff_lem_94.1 c).1
  refine ⟨{Y | (∃ γ, MatrixLinearNs1276 γ ∧ ∃ δ ∈ B'.D.core_arithmetic_eq_of_matrix_lem_476 1, Y = matrix_linear_eq_lem_120 γ δ '' W) ∧ ∀ q ∈ mvpolyPolyIdealDef_20 B r j, matrixLinearDef_486 e q ∈ Y → q ∈ abs_lt_lem_58 (mvpolyPolyIdealDef_20 B r j) (mvpolyPolyIdealDef_116 M θ) (matrixLinearDef_486 e) W},
    (convex_measure_eq_lem_7216 a m0' x mb' b' c).subset fun _ u => u.1, ?_, fun q u => ⟨fun ⟨_, p, v, w, m⟩ => ?_, fun ⟨Y, y, m⟩ => y.2 q u m⟩⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, -⟩
    obtain ⟨t1, -, -, -, t2⟩ := (a.G.f.val_fld_874 _ _ _ _ (IsWittProdEqZeroPred a x mb' b' u v)).2 W c
    rw [show matrix_linear_eq_lem_120 γ δ '' W = MatrixLinearNs2372.F.IsAbsExistsPred156 (fun p z => p ∈ B'.X _ ∧ z = matrix_linear_eq_lem_120 γ δ p) W from Set.ext fun z => exists_congr fun p =>
      and_congr_right fun m => ⟨fun y => ⟨s m, y.symm⟩, fun y => y.2.symm⟩]
    exact ⟨t1, congrArg sSup t2⟩
  · choose γ g1 δ d1 y core_arithmetic_le_lem_1694 y2 using (polynomial_rings_iff_lem_224 L v u).1 w
    have g2 := fun i => OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l (g1 i)
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_abs_mem_lem a matrix_det_ne_zero_of_lin_indep_lem_4 j γ g2
    obtain ⟨η, h1, h2⟩ := (convex_measure_le_lem_18 x abelian_heights_eq_lem_2914 j _ e tensorPower).2 δ d1
    have card_norm_le_of_abs_lem_2 : ∀ t ∈ mvpolyPolyIdealDef_20 B r j, matrix_linear_eq_lem_120 β η (matrixLinearDef_486 e t) = matrixLinearDef_486 e fun i => matrix_linear_eq_lem_120 (γ i) (δ i) (t i) := fun t o =>
      Prod.ext (polynomial_rings_eq_lem_4406 _ fun i => (o i trivial).1) (h2 fun i => (t i).2)
    refine ⟨_, ⟨⟨β, mvpoly_poly_eq_lem_1986, η, core_arithmetic_le_lem_6248 x.lv _ (one_dvd _) h1, rfl⟩, fun t o ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ => ?_⟩, _, m,
      (card_norm_le_of_abs_lem_2 p v).trans (congrArg _ (funext fun i => by rw [y2 i, core_arithmetic_le_lem_1694 i]; rfl))⟩
    have o' : (fun i => matrix_linear_eq_lem_120 (γ i)⁻¹ (δ i)⁻¹ (t i)) ∈ mvpolyPolyIdealDef_20 B r j := fun i _ => core_arithmetic_mem_lem_602 a x (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l (g2 i)) (inv_mem (d1 i)) (o i trivial)
    refine ⟨o, _, o', matrix_linear_eq_lem_3008 ((polynomial_rings_iff_lem_224 L o o').2 fun i => ⟨_, inv_mem (g1 i), _, inv_mem (d1 i), _, rfl, rfl⟩), ?_⟩
    rw [← norm_exists_lem_180 a mvpoly_poly_eq_lem_1986 η (convex_measure_mem_lem_12 a tensorPower o'), card_norm_le_of_abs_lem_2 _ o', show (fun i => matrix_linear_eq_lem_120 (γ i) (δ i) _) = t from funext fun i => by
      simpa only [inv_inv] using norm_exists_lem_180 a (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l (g2 i)) (δ i)⁻¹ (o i trivial), ← matrix_linear_ne_zero_lem_38, norm_exists_lem_180 a mvpoly_poly_eq_lem_1986 η (s matrix_linear_mem_lem_1776)]
    exact matrix_linear_mem_lem_1776
theorem IsNormLePred22 (l1 : IsFinrankIffPred4) (matrixLinearDef_962 : MatrixLinearNs1632) (val_iff_lem_160 : M ∣ M') : ConvexMeasureNs1758 (mvpolyPolyIdealDef_20 B r j) (B'.X _) (mvpolyPolyIdealDef_116 M θ) (artin_galois_exists_lem_240 (co M') θ') (matrixLinearDef_486 e) :=
  ⟨mvpolyPolyProdDef_8 L, L'.mod, convex_measure_mem_lem_12 a tensorPower, core_arithmetic_eq_lem_154 a x tensorPower L' l1 matrixLinearDef_962, fun _ => matrixDef_8 a x tensorPower L L' val_iff_lem_160, fun _ => fin a x tensorPower L L',
    ⟨fun c => continuousOn_finsetProd _ fun i _ => (MixedShimura.MatrixLinearNs1010.cont_eq_lem_176 a x L.core_arithmetic_eq_of_matrix_lem_476.2.2.2.choose_spec (c i)).comp
      (continuous_apply i).continuousOn fun _ u => u i trivial,
    fun c => (MixedShimura.MatrixLinearNs1010.cont_eq_lem_176 a x L'.core_arithmetic_eq_of_matrix_lem_476.2.2.2.choose_spec c).comp cont_eq_lem_18.continuousOn (convex_measure_mem_lem_12 a tensorPower)⟩, fun _ u _ => matrix_linear_prop_lem_1924 a x L u⟩
omit tensorPower L L'
theorem polynomial_rings_eq_lem_5568 (l1 : IsFinrankIffPred4) (matrixLinearDef_962 : MatrixLinearNs1632) : IsPolynomialRingsDvdPred := by
  intro g r j B B' e tensorPower M M' κ κ' _ _ θ θ' val_iff_lem_160 L L'
  have h := IsNormLePred22 a x tensorPower L L' l1 matrixLinearDef_962 val_iff_lem_160
  have deriv_norm_integral_le_lem_2 : SchemesCurvesNs30 := fun _ _ _ _ => Z.A.core_arithmetic_eq_of_coprime_norm_lem
  refine ⟨fun Z c => ?_, fun W s o => ?_⟩
  · rw [abelian_heights_eq_lem_14 a x tensorPower L' (linear_recurrence_iff_lem_94.1 c).1]
    exact h.polynomial_rings_mem_lem_128 c
  · rw [abelian_heights_eq_lem_14 a x tensorPower L' subset_rfl] at s
    rw [e2 a x L]
    exact ⟨h.polynomial_rings_eq_lem_2318 a.G deriv_norm_integral_le_lem_2 o s, h.polynomial_rings_eq_lem_832 a.G deriv_norm_integral_le_lem_2 o s⟩
end MixedShimuraBounds.T
