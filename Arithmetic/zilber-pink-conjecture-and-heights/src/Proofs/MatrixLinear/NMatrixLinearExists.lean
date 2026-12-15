import Proofs.MatrixLinear.NCoreArithmetic830
import Proofs.CoreArithmetic.NMatrixSumMem
import Proofs.ComplexAnalytic.NNormSumLe

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix PureShimura CoreArithmeticNs3622
variable {g r : ℕ} {B : CoreArithmeticNs3622 g}

theorem matrix_linear_exists_lem_1354 (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) (P : matrixLinearDef_768 B.E.n) {c : ℝ} (hc : 0 < c) : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N →
    OptimalSubvarieties.IsSubmoduleMatrixAbsLePred c p.1 → B.E.PolynomialRingsNs6 P c (B.IsMatrixLinearLePred p) → ConvexMeasureNs1540 l p → MatrixLinearNs466 l N → ∃ v, ArtinGaloisNs2300 l (C * N ^ (e + 2)) v := by
  obtain ⟨e, ms⟩ := a.l.val_fld_3962 g r c hc
  obtain ⟨C, artin_galois_le_lem_820⟩ := b.abs_exists_lem_68 B.E P c hc
  have c1 : (1 : ℝ) ≤ 3 ^ e := one_le_pow₀ (by norm_num)
  refine ⟨3 ^ e + |C|, e, le_add_of_le_of_nonneg c1 (abs_nonneg C), fun N l p n1 h1 h2 h3 ⟨h4, N', h5, core_arithmetic_eq_lem_23628⟩ => ?_⟩
  obtain ⟨H, L, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨v, v1, v2⟩ := artin_galois_le_lem_820 _ _ N' h2 (ArtinGaloisNs2422.matrix_linear_exists_lem_634 h3.2) core_arithmetic_eq_lem_23628
  have polynomial_rings_not_lem_24 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n1
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ (3 ^ e + |C|) * N ^ (e + 2) := fun z h =>
    le_trans (by exact_mod_cast h) (((pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans_eq
      (mul_pow _ _ _)).trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg C)) (pow_le_pow_right₀ polynomial_rings_not_lem_24 le_self_add)
        (by positivity) (by positivity)))
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => v x.1 x.2, Sum.rec (fun x => y _ (mvpoly_poly_eq_lem_1986 _ _ _).1) fun x => (v1 _ _).trans
    (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_left (by positivity))) ((pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.2 h5) 2).trans (pow_le_pow_right₀ polynomial_rings_not_lem_24 le_add_self)) (by positivity) (by positivity)),
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans polynomial_rings_eq_lem_4406.symm,
    ⟨L, fun k i j => y _ (mvpoly_poly_eq_lem_1986 k i j).2, polynomial_rings_eq_lem_3516⟩, N', core_arithmetic_eq_lem_23628.1, v2⟩

theorem matrix_linear_eq_lem_2930 (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) : IsMvpolyPolyCardExistsPred24 := fun g r B M δ κ β _ _ θ 𝒯 P 𝔠 c ε hM h3 hθ hc hε => by
  obtain ⟨C₁, e, c1, hd⟩ := matrix_linear_exists_lem_1354 (r := r) a b P hc
  obtain ⟨n, _, 𝔊, g1, g2⟩ := matrixLinearDef_8 (g := g) (r := r) a.G.artin_galois_eq_lem_7100 a.G.sum_eq_of_diff_lem hM hc
  obtain ⟨n', _, h_step_hyp_57518, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := ComplexAnalyticStruct18 b.aut b.abelian_heights_le_lem_94 hM b.slice b.IsMvpolyPolyCardExistsPred10 b.artin_galois_eq_lem_4962 h3 hθ 𝔠
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : MatrixLinearNs2372.ArtinGaloisNs1088 (g + r)), OptimalSubvarieties.finrankSubmoduleDef_2 U T < m ∧ OptimalSubvarieties.finrankSubmoduleDef_8 U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := MatrixLinearNs2450.SchemesCurvesNs32 (fun i : (n × n') × Fin m × Fin m => card_le_of_mvpoly_poly_lem_20 (β := β) (δ := δ) a b (core_arithmetic_eq_lem_224 b.aut b.abelian_heights_le_lem_94 (g1 i.1.1) (coreArithmeticDef_2204 i.1.2) hc)
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.2.1, i.2.2)) (h_step_hyp_57518 := {q | PolynomialRingsNs6 P 𝔠 c q.1}) fun q h =>
      let ⟨i, u⟩ := g2 _ h.1
      let ⟨j, w⟩ := artin_galois_eq_lem_10278 _ h.2.1
      ⟨((i, j), ⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), ⟨u, w, h.1⟩, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, matrix_linear_le_lem_238, rfl, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136, prop_fld_1418⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := hF p m
      ⟨u1, u4, u1.1, core_arithmetic_eq_lem_20322, hd N _ p n1 u1.1 u1.2.2 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := matrix_linear_mem_lem_2132 a b l1 sqrtNormIntegralDef r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 val_fld_864 prop_fld_2136 fun t m => (prop_fld_1418 t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, matrix_linear_le_lem_238, rfl,
    fun t m => (prop_fld_1418 t m).1, t2⟩

end MixedShimura.N
