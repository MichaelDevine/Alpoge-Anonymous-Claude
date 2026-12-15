import Proofs.CoreArithmetic.KCoreArithmeticEqPart12
import Proofs.MatrixLinear.FinitelyGeneratedOfDegreMatrixLinearNs1992
import Proofs.CombinatoricsGraph.PSumEq18
import Proofs.PolynomialRings.MatrixLinearNs826Iff160

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.K
open Matrix Complex Filter Topology Polynomial Lagrange
open PureShimura.L (artinGaloisDef_1108 matrix_eq_lem_940)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 IsDiffAbsExistsPred IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 core_arithmetic_mem_lem_1202 matrix_linear_le_lem_14 schemesCurvesDef_654 core_arithmetic_eq_lem_24950 polynomial_rings_mem_lem_578)
open ComplexAnalyticNs6 (ComplexAnalyticNs30)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
variable {D : PolynomialRingsNs280} {f : IsMatrixDetPrimeExistsPred2 D} {y : IsPolynomialRingsEqPred490 D.n ℝ} {k M : ℕ} {γ : matrixLinearDef_768 D.n}

theorem matrix_linear_eq_of_mvpoly_poly_lem_4 {ι : Type} (s : Finset ι) (x : ι → ℂ) (t : ℂ) {n} (h : n ≤ s.card) :
    (∏ i ∈ s, (X - C (t * x i))).coeff n = t ^ (s.card - n) * (∏ i ∈ s, (X - C (x i))).coeff n := by
  have : ∀ x : ι → ℂ, (∏ i ∈ s, (X - C (x i))).coeff n = (-1) ^ (s.card - n) * (s.1.map x).esymm (s.card - n) := fun x => by
    have := Multiset.prod_X_sub_C_coeff (s.1.map x) (k := n) (h.trans_eq (Multiset.card_map _ _).symm)
    rwa [Multiset.map_map, Multiset.card_map] at this
  rw [this, this, mul_left_comm, ← smul_eq_mul (t ^ _), Multiset.pow_smul_esymm, Multiset.map_map]
  rfl

theorem norm_sum_le_lem_58 {d : ℕ} {a : Fin d → ℂ} {z : ℂ} (h : z ^ d + ∑ i, a i * z ^ (i : ℕ) = 0) (o : 1 ≤ ‖z‖) :
    ‖z‖ ≤ ∑ i, ‖a i‖ := by
  obtain _ | d := d
  · simp at h
  refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le o) d)
  rw [← pow_succ', ← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_right₀ o i.is_le)) (norm_nonneg _))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_42 {κ : Type} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (h : ∀ i, D.ArtinGaloisNs1316 M k (θ · i)) {P : MvPolynomial κ ℂ} {m}
    (p : P.IsHomogeneous m) : D.ArtinGaloisNs1316 M (k * m) fun y => MvPolynomial.eval (θ y) P :=
  ⟨core_arithmetic_mem_lem_1202 (MvPolynomial.eval₂_mem (f := algebraMap ℂ _) (s := CoreArithmeticNs3660 D) (p := P) (fun _ _ => algebraMap_mem _ _)
    fun i => (h i).1) fun y _ => (CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.mvpoly_poly_submodule_exists_lem_14 (fun i y => θ y i) P y).symm, fun γ a y hy =>
    (congrArg (MvPolynomial.eval · P) (funext fun i => ((h i).2 γ a y hy).trans (mul_comm _ _))).trans
      ((CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.artin_galois_eq_of_mvpoly_poly_lem _ _ p).trans (by rw [mul_comm, pow_mul]; rfl))⟩

theorem sc' {ι : Type} (s : Finset ι) (x : ι → ℂ) (t : ℂ) (n) :
    (nodal s fun i => t * x i).coeff n = t ^ (s.card - n) * (nodal s x).coeff n := (le_or_gt n s.card).elim (matrix_linear_eq_of_mvpoly_poly_lem_4 s x t)
  fun h => by rw [coeff_eq_zero_of_natDegree_lt (natDegree_nodal.trans_lt h),
    coeff_eq_zero_of_natDegree_lt (natDegree_nodal.trans_lt h), mul_zero]

theorem norm_le_lem_1096 {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℂ) (i : ι) {a b} (p : u i = a) (q : v i = b) :
    a * (nodal Finset.univ v).derivative.eval b = (∑ β, C (u β) * nodal (Finset.univ.erase β) v).eval b := by
  rw [← p, ← q, eval_finsetSum, Finset.sum_eq_single i (fun β _ n => by
    rw [eval_mul, eval_nodal_at_node (Finset.mem_erase.2 ⟨n.symm, Finset.mem_univ _⟩), mul_zero]) (by simp),
    eval_mul, eval_C, eval_nodal_derivative_eval_node_eq (Finset.mem_univ _)]

theorem zmodZmodDef_10 {G T : Type} [Group G] (Λ : Subgroup G) (φ : G → T) (artin_galois_mem_lem_526 : (φ '' Λ).Finite)
    (h : ∀ a b, ∀ c ∈ Λ, φ a = φ b → φ (a * c) = φ (b * c)) : ∃ Γ ≤ Λ, ∃ 𝒪 : Finset G, 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ Λ) ∧
      (∀ γ ∈ Λ, ∃ β ∈ 𝒪, γ * β⁻¹ ∈ Γ) ∧ (∀ a ∈ 𝒪, ∀ b ∈ 𝒪, a * b⁻¹ ∈ Γ → a = b) ∧ ∀ γ ∈ Γ, φ γ = φ 1 := by
  choose! g g1 g2 coreArithmeticDef_2204 using show ∀ t ∈ φ '' Λ, ∃ β ∈ Λ, φ β = t ∧ (t = φ 1 → β = 1) from fun t ⟨a, b, c⟩ =>
    (em (t = φ 1)).elim (fun e => ⟨1, one_mem _, e.symm, fun _ => rfl⟩) fun n => ⟨a, b, c, (n · |>.elim)⟩
  obtain ⟨𝒪, o⟩ := (artin_galois_mem_lem_526.image g).exists_finset_coe
  refine ⟨⟨⟨⟨{γ | γ ∈ Λ ∧ φ γ = φ 1}, fun a b => ⟨mul_mem a.1 b.1, (h _ _ _ b.1 a.2).trans (by rw [one_mul, b.2])⟩⟩,
    one_mem _, rfl⟩, fun a => ⟨inv_mem a.1, by simpa using (h _ _ _ (inv_mem a.1) a.2).symm⟩⟩, fun _ a => a.1, 𝒪,
    o.ge ⟨_, ⟨1, one_mem _, rfl⟩, coreArithmeticDef_2204 _ ⟨1, one_mem _, rfl⟩ rfl⟩, fun β b => (o.le b).elim fun t a => a.2 ▸ g1 t a.1,
    fun γ a => ⟨_, o.ge ⟨_, ⟨γ, a, rfl⟩, rfl⟩, mul_mem a (inv_mem (g1 _ ⟨γ, a, rfl⟩)), (h _ _ _ (inv_mem (g1 _ ⟨γ, a, rfl⟩))
      (g2 _ ⟨γ, a, rfl⟩).symm).trans (by rw [mul_inv_cancel])⟩, fun a p b q e => ?_, fun _ a => a.2⟩
  obtain ⟨t, p', rfl⟩ := o.le p
  obtain ⟨t', q', rfl⟩ := o.le q
  have := h _ _ _ (g1 _ q') e.2
  rw [inv_mul_cancel_right, one_mul, g2 _ p', g2 _ q'] at this
  rw [this]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_856 {κ : Type} {P : MvPolynomial κ ℂ} {m} (p : P.IsHomogeneous m) (s : ℂ) (v) :
    MvPolynomial.eval (s • v) P = s ^ m * MvPolynomial.eval v P := ((congrArg (MvPolynomial.eval · P)
  (funext fun _ => mul_comm _ _)).trans (CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.artin_galois_eq_of_mvpoly_poly_lem v s p)).trans (mul_comm _ _)

def ev (x : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs3660 D →+* ℂ := (Pi.evalRingHom _ x).comp (CoreArithmeticNs3660 D).val.toRingHom

theorem lift {r} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (b : ComplexAnalyticNs18 3 k θ) (p : (CoreArithmeticNs3660 D)[X]) (e : ℕ → ℕ) (h : ∀ n, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X,
    (p.map (ev (arithmeticAction γ y))).coeff n = (D.detDef_26 (IsAbsPropPred2 D γ) y ^ k) ^ e n * (p.map (ev y)).coeff n) :
    ∃ P : (MvPolynomial (Fin r) ℂ)[X], ∀ s, ∀ x ∈ D.X, ∀ n,
      (P.map (MvPolynomial.eval (s • θ x))).coeff n = s ^ e n * (p.map (ev x)).coeff n := by
  simp only [coeff_map, ← pow_mul] at h ⊢
  choose P p1 p2 using fun n => b.2.2.2.2 (e n) (p.coeff n).1 ⟨(p.coeff n).2, h n⟩
  refine ⟨∑ n ∈ p.support, monomial n (P n), fun s x hx n => ?_⟩
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with a
  · exact (polynomial_rings_eq_of_mvpoly_poly_lem_856 (p1 n) s _).trans (congrArg _ (p2 n x hx).symm)
  · rw [notMem_support_iff.1 a, map_zero, map_zero, mul_zero]

variable (D) in
def tensor_liouville_le_lem_2 : CoreArithmeticNs3660 D →+* (D.X → ℂ) := (RingHom.pi fun y => Pi.evalRingHom _ y.1).comp (CoreArithmeticNs3660 D).val.toRingHom

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) : IsDomain (tensor_liouville_le_lem_2 D).range := by
  have : Nonempty D.X := ⟨⟨_, CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62⟩⟩
  have : NoZeroDivisors (tensor_liouville_le_lem_2 D).range := ⟨by
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ z
    exact ((core_arithmetic_le_lem_6338 D _ _ CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.matrix_linear_prop_lem_2132).2.2.2.2.2.2.2.1 u.1 v.1 u.2.1 v.2.1 fun y m => congrFun (Subtype.ext_iff.1 z) ⟨y, m.1⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 ⟨x.2, L.matrix_linear_mem_lem_2534⟩)) fun z =>
        Subtype.ext (funext fun x => z x.1 ⟨x.2, L.matrix_linear_mem_lem_2534⟩)⟩
  exact NoZeroDivisors.to_isDomain _

variable (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : IsDiffAbsExistsPred) (c : ComplexAnalyticNs30 D)
include hc ce cn c
theorem combinatorics_graph_eq_lem_1170 (lv : F.CanonicalHeights) (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (h : PolynomialRingsNs2058 D k f) {g} (a : D.MatrixLinearNs62 D g) : PolynomialRingsNs2058 D k (idealIdealDef D (submoduleMatrixMatrixDef_2 g) k f) := by
  obtain ⟨d, d0, H⟩ := conj cn lv a
  obtain ⟨Δ, a1, a2, a3⟩ := abelian_heights_eq_lem_8 (Γ := D.core_arithmetic_eq_of_matrix_lem_476 (3 * d)) (Λ := D.core_arithmetic_eq_of_matrix_lem_476 3) fun z => ((primeDef_258 D).1 _ (mul_pos three_pos d0)
    ).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right ((primeDef_258 D).1 3 three_pos).1 z)
  refine ⟨core_arithmetic_mem_lem_978 cn hc ce c (matrix_linear_mem_lem_54 a) h.1, (h.2.image2 (fun φ δ (y : D.X) =>
    idealIdealDef D (submoduleMatrixMatrixDef_2 g * artinGaloisDef_1108 ℝ δ) k (Function.extend Subtype.val φ 0) y) a1).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := a3 γ b
  obtain ⟨β, polynomial_rings_eq_lem_3516, e⟩ := H 3 _ polynomial_rings_eq_lem_4406
  have q := CombinatoricsGraphNs1064.G.CoreArithmeticNs1730.mul (matrix_linear_mem_lem_54 a) (det_eq_lem_310 cn (a2 mvpoly_poly_eq_lem_1986))
  refine ⟨_, ⟨β, polynomial_rings_eq_lem_3516, rfl⟩, δ, mvpoly_poly_eq_lem_1986, funext fun y => ?_⟩
  beta_reduce
  rw [matrix_eq_lem_332 γ, matrix_eq_lem_2272 cn _ (det_eq_lem_310 cn b) y.2, ← inv_mul_cancel_right γ δ, matrix_eq_lem_940, ← mul_assoc, ← e, mul_assoc,
    ← matrix_eq_lem_2272 cn _ q y.2, ← matrix_eq_lem_332]
  exact congrArg (· / _) (Subtype.val_injective.extend_apply _ _ ⟨_, q.2 _ y.2⟩)

theorem sum_exists_lem_268 (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (m : f ∈ D.IsNormAbsExistsPred8) : CombinatoricsGraphNs1064.idealIdealDef D γ k f ∈ D.IsNormAbsExistsPred8 :=
  matrix_eq_lem_332 γ ▸ core_arithmetic_mem_lem_978 cn hc ce c (det_eq_lem_310 cn a) m

theorem sum_exists_lem_324 (h : PolynomialRingsNs2058 D k f) : ∃ (d : ℕ) (a : Fin d → IsMatrixDetPrimeExistsPred2 D), (∀ i : Fin d, D.ArtinGaloisNs1316 3 (k * (d - i)) (a i)) ∧
    ∀ y ∈ D.X, f y ^ d + ∑ i, a i y * f y ^ (i : ℕ) = 0 := by
  obtain ⟨s, hs⟩ := h.2.exists_finset_coe
  choose a ha using (lifts_iff_coeff_lifts (f := tensor_liouville_le_lem_2 D) (∏ φ ∈ s, (X - C φ))).1 (prod_mem fun φ a => by
    obtain ⟨β, b, rfl⟩ := hs.le a
    exact (mem_lifts _).2 ⟨X - C ⟨_, sum_exists_lem_268 hc ce cn c b h.1⟩, by rw [Polynomial.map_sub, map_X, map_C]; rfl⟩)
  have ev : ∀ n y (hy : y ∈ D.X), (a n).1 y = (∏ φ ∈ s, (X - C (φ ⟨y, hy⟩))).coeff n := fun n y hy =>
    (congrFun (ha n) ⟨y, hy⟩).trans ((coeff_map (Pi.evalRingHom (fun _ : D.X => ℂ) ⟨y, hy⟩) n).symm.trans
      (by simp [Polynomial.map_prod]))
  refine ⟨s.card, fun i => (a i).1, fun i => ⟨(a i).2, fun γ b y hy => ?_⟩, fun y hy => ?_⟩
  · let u := fun (φ : D.X → ℂ) (x : D.X) => φ ⟨_, polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 b) x.2⟩ / D.detDef_26 (IsAbsPropPred2 D γ) x ^ k
    have e : ∀ β, u (fun x => CombinatoricsGraphNs1064.idealIdealDef D β k f x) = fun x => CombinatoricsGraphNs1064.idealIdealDef D (β * γ) k f x.1 := fun β =>
      funext fun x => core_arithmetic_eq_lem_1752 cn β b x.2
    have bi := (h.2.surjOn_iff_bijOn_of_mapsTo (f := u) fun _ ⟨β, a, p⟩ => p ▸ ⟨_, mul_mem a b, (e β).symm⟩).1
      fun _ ⟨β, a, p⟩ => ⟨_, ⟨_, mul_mem a (inv_mem b), rfl⟩, (e _).trans (by rw [inv_mul_cancel_right]; exact p)⟩
    rw [← hs] at bi
    beta_reduce
    rw [ev _ _ hy, ev _ _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 b) hy), pow_mul, ← matrix_linear_eq_of_mvpoly_poly_lem_4 _ _ _ i.2.le]
    exact congrArg (coeff · _) (Finset.prod_nbij u bi.1 bi.2.1 bi.2.2 fun φ _ => congrArg (X - C ·)
      (mul_div_cancel₀ _ (pow_ne_zero k (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 b) hy).1)).symm)
  · have := congrArg (eval (f y)) (monic_prod_X_sub_C (fun φ => φ ⟨y, hy⟩) s).as_sum
    rw [eval_prod, Finset.prod_eq_zero (hs.ge ⟨1, one_mem _, rfl⟩) (by
      beta_reduce
      rw [eval_sub, eval_X, eval_C, matrix_eq_lem_332, L.matrix_eq_lem_1670, ideal_iff_lem_122 cn hy, sub_self]), natDegree_finsetProd_X_sub_C_eq_card,
      Finset.sum_range] at this
    simpa only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, ← ev] using this.symm

theorem finrank_prop_lem_6 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (h : D.ComplexAnalyticNs154 f) {p : (CoreArithmeticNs3660 D)[X]} (mvpolyPolyDef_182 : p.Monic)
    (e : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X, (p.map (ev y)).eval (CombinatoricsGraphNs1064.idealIdealDef D γ k f y) = 0) : PolynomialRingsNs2058 D k f := by
  choose B n b using fun i : Fin p.natDegree => (p.coeff i).2.2
  have m : f ∈ D.IsNormAbsExistsPred8 := ⟨h, 1 + ∑ i, |B i|, ∑ i, n i, fun y hy => by
    have o := one_le_pow₀ (n := ∑ i, n i) (matrix_linear_le_lem_14 y)
    have e := e 1 (one_mem _) y hy
    rw [matrix_eq_lem_332, L.matrix_eq_lem_1670, ideal_iff_lem_122 cn hy, eval_map, eval₂_eq_sum_range, Finset.sum_range_succ_comm, mvpolyPolyDef_182.coeff_natDegree,
      map_one, one_mul, Finset.sum_range] at e
    rw [add_mul, one_mul, Finset.sum_mul]
    exact (le_total _ 1).elim (fun l => (l.trans o).trans (le_add_of_nonneg_right (by positivity))) fun l =>
      le_add_of_nonneg_of_le (by positivity) ((norm_sum_le_lem_58 e l).trans (Finset.sum_le_sum fun i _ => (b i y hy).trans
        (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (matrix_linear_le_lem_14 y) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))) (by positivity) (abs_nonneg _))))⟩
  have := matrix_linear_prop_of_mvpoly_poly_lem_2 (D := D) core_arithmetic_le_lem_6338
  refine ⟨m, (((p.map (tensor_liouville_le_lem_2 D).rangeRestrict).roots.finite_toSet).image Subtype.val).subset ?_⟩
  rintro _ ⟨γ, g, rfl⟩
  refine ⟨(tensor_liouville_le_lem_2 D).rangeRestrict ⟨_, sum_exists_lem_268 hc ce cn c g m⟩, (mem_roots (mvpolyPolyDef_182.map _).ne_zero).2
    ((eval_map_apply _ _).trans (Subtype.ext (funext fun y => ?_))), rfl⟩
  exact (eval_map_apply (ev y.1) _).symm.trans (e γ g y y.2)

omit hc ce c in
theorem core_arithmetic_eq_lem_22528 {Γ : Subgroup (matrixLinearDef_768 D.n)} (l : ∀ γ ∈ Γ, ∀ x ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ k f x = f x) {β} (b : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3)
    (h : γ * β⁻¹ ∈ Γ) (hy : y ∈ D.X) : CombinatoricsGraphNs1064.idealIdealDef D γ k f y = CombinatoricsGraphNs1064.idealIdealDef D β k f y := by
  rw [← inv_mul_cancel_right γ β, ← core_arithmetic_eq_lem_1752 cn _ b hy]
  exact congrArg (· / _) (l _ h _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 b) hy))

omit hc ce c in
theorem sum_exists_lem_6 (lv : F.CanonicalHeights) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) {r} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (b : ComplexAnalyticNs18 3 k θ) {Γ} (le : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3)
    {𝒪 : Finset (matrixLinearDef_768 D.n)} (o : ∀ β ∈ 𝒪, β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (u : ∀ a ∈ 𝒪, ∀ b ∈ 𝒪, a * b⁻¹ ∈ Γ → a = b) (hy : y ∈ D.X) :
    ∃ j f, f ∈ D.IsNormAbsExistsPred8 ∧ (∀ γ ∈ Γ, ∀ x ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ (k * j) f x = f x) ∧ Set.InjOn (CombinatoricsGraphNs1064.idealIdealDef D · (k * j) f y) 𝒪 := by
  obtain ⟨⟨_, poly_prop_of_coeff_lem_4, -⟩, linear_recurrence_eq_lem_476, polynomial_rings_iff_lem_218, -⟩ := b
  obtain ⟨p1, -, p2⟩ := mvpolyPolyIdealDef_138 D Γ fun γ a => ((lv D 1).1 γ).2 ⟨combinatorics_graph_le_lem_676 (le a), fun _ _ => one_dvd _⟩
  have m := fun β : 𝒪 => polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 (o β β.2)) hy
  choose g g1 g2 coreArithmeticDef_2204 using fun β : 𝒪 => p2 _ (m β) ((fun δ : 𝒪 => arithmeticAction δ.1 y) '' {β}ᶜ) (Set.image_subset_iff.2 fun δ _ => m δ)
    (Set.toFinite _) (by
      rintro ⟨a, b, _, ⟨δ, d, rfl⟩, e⟩
      have := Subtype.ext_iff.1 (CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem lv dvd_rfl hy ⟨_, mul_mem (inv_mem (o β β.2)) (mul_mem (le b) (o δ δ.2))⟩ (by
        rw [core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, ← e, ← core_arithmetic_eq_lem_24950, inv_mul_cancel, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248]))
      exact d (Subtype.ext (u _ β.2 _ δ.2 (by rwa [inv_mul_eq_one.1 this, mul_inv_cancel_right])).symm))
  have matrixLinearDef_936 := fun β => p1 (g1 β)
  choose w _ l _ using g1
  choose i hi using fun β => Function.ne_iff.1 (poly_prop_of_coeff_lem_4.model.ne _ (m β))
  obtain ⟨n, hn⟩ := exists_injective_nat 𝒪
  obtain ⟨W, hW⟩ := (Set.finite_range w).bddAbove
  choose G a1 a2 a3 polynomial_rings_le_lem_1128 using show ∀ β : 𝒪, ∃ G ∈ CoreArithmeticNs3660 D, AbelianHeightsNs16.CoreArithmeticNs1810 D Γ (k * W) G ∧ G (arithmeticAction β.1 y) ≠ 0 ∧
      ∀ δ : 𝒪, δ ≠ β → G (arithmeticAction δ.1 y) = 0 from fun β => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hW ⟨β, rfl⟩)
    refine ⟨g β ^ k * (θ · (i β)) ^ d, mul_mem (pow_mem (S := CoreArithmeticNs3660 D) (matrixLinearDef_936 β) k) (pow_mem (S := CoreArithmeticNs3660 D) (polynomial_rings_iff_lem_218 _).1 d),
      fun γ a x hx => ?_, mul_ne_zero (pow_ne_zero k (g2 β)) (pow_ne_zero d (hi β)), fun δ e =>
        mul_eq_zero_of_left (pow_eq_zero_iff linear_recurrence_eq_lem_476.ne' |>.2 (coreArithmeticDef_2204 β _ ⟨δ, e, rfl⟩)) _⟩
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [l β γ a x hx, show θ (arithmeticAction γ x) (i β) = D.detDef_26 (IsAbsPropPred2 D γ) x ^ k * θ x (i β) from (polynomial_rings_iff_lem_218 _).2 γ (le a) x hx]
    ring
  have J := fun {γ x} (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hx : x ∈ D.X) => pow_ne_zero (k * W) (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 a) hx).1
  let f := ∑ β : 𝒪, (n β * D.detDef_26 (IsAbsPropPred2 D β.1) y ^ (k * W) / G β (arithmeticAction β.1 y)) • G β
  have v : ∀ δ : 𝒪, CombinatoricsGraphNs1064.idealIdealDef D δ (k * W) f y = n δ := fun δ => by
    unfold f
    rw [CombinatoricsGraphNs1064.idealIdealDef, div_eq_iff (J (o δ δ.2) hy), Finset.sum_apply, Finset.sum_eq_single δ (fun β _ d => by
      rw [Pi.smul_apply, polynomial_rings_le_lem_1128 β δ d.symm, smul_zero]) (by simp)]
    exact div_mul_cancel₀ _ (a3 δ)
  refine ⟨W, f, sum_mem (S := CoreArithmeticNs3660 D) fun β _ => (CoreArithmeticNs3660 D).smul_mem (a1 β) _, fun γ a x hx => ?_, fun a p b q e =>
    Subtype.ext_iff.1 (hn (Nat.cast_injective (R := ℂ) ((v ⟨a, p⟩).symm.trans (e.trans (v ⟨b, q⟩)))))⟩
  unfold f
  rw [CombinatoricsGraphNs1064.idealIdealDef, div_eq_iff (J (le a) hx), Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ => by rw [Pi.smul_apply, Pi.smul_apply, a2 β γ a x hx, smul_mul_assoc, mul_comm (G β x)]

omit c in
theorem matrix_linear_mem_lem_1292 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) : IsMvpolyPolyExistsPred36 := by
  classical
  intro D _ k r θ b
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have polynomial_rings_iff_lem_218 := b.2.2.1
  refine ⟨fun j f => ⟨fun h g a => combinatorics_graph_eq_lem_1170 hc ce cn c lv primeDef_258 h a.1, fun P mvpolyPolyDef_182 h e => finrank_prop_lem_6 hc ce cn c core_arithmetic_le_lem_6338 h
    (mvpolyPolyDef_182.map (MvPolynomial.aeval fun i => (⟨_, (polynomial_rings_iff_lem_218 i).1⟩ : CoreArithmeticNs3660 D)).toRingHom) fun γ a y hy => ?_⟩, fun ι _ j f h y hy => ?_⟩
  · have := e (D.detDef_26 (IsAbsPropPred2 D γ) y ^ k)⁻¹ _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 a) hy)
    rw [show _ • θ (arithmeticAction γ y) = θ y from funext fun i => (congrArg _ ((polynomial_rings_iff_lem_218 i).2 γ a y hy)).trans
      (inv_mul_cancel_left₀ (pow_ne_zero k (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 a) hy).1) _), inv_pow, ← pow_mul, ← div_eq_inv_mul] at this
    rw [Polynomial.map_map, ← this]
    exact congrArg (fun φ => eval _ (P.map φ)) (MvPolynomial.ringHom_ext (fun _ => by simp [ev]) fun _ => by simp [ev])
  obtain ⟨Γ, le, 𝒪, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704⟩ := zmodZmodDef_10 (D.core_arithmetic_eq_of_matrix_lem_476 3) (fun γ i (x : D.X) => CombinatoricsGraphNs1064.idealIdealDef D γ (k * j i) (f i) x)
    ((Set.Finite.pi' fun i => (h i).2).subset (Set.image_subset_iff.2 fun γ a i => ⟨γ, a, rfl⟩)) fun a b g p e =>
      funext₂ fun i x => (core_arithmetic_eq_lem_1752 cn a p x.2).symm.trans ((congrArg (· / _) (congrFun₂ e i ⟨_, polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 p) x.2⟩)).trans
        (core_arithmetic_eq_lem_1752 cn b p x.2))
  have s1 : ∀ {w f x}, x ∈ D.X → CombinatoricsGraphNs1064.idealIdealDef D 1 w f x = f x := fun hx => by rw [matrix_eq_lem_332, L.matrix_eq_lem_1670, ideal_iff_lem_122 cn hx]
  replace core_arithmetic_le_lem_1704 := fun i γ a x hx => (congrFun₂ (core_arithmetic_le_lem_1704 γ a) i ⟨x, hx⟩).trans (s1 hx)
  obtain ⟨j₁, f₁, m, l, inj⟩ := sum_exists_lem_6 cn lv mvpolyPolyIdealDef_138 b le polynomial_rings_le_lem_1078 core_arithmetic_le_lem_2942 hy
  have mv : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ τ : Equiv.Perm 𝒪, ∀ {j f}, (∀ γ ∈ Γ, ∀ x ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ (k * j) f x = f x) → ∀ y ∈ D.X, ∀ β : 𝒪,
      CombinatoricsGraphNs1064.idealIdealDef D β (k * j) f (arithmeticAction γ y) = (D.detDef_26 (IsAbsPropPred2 D γ) y ^ k) ^ j * CombinatoricsGraphNs1064.idealIdealDef D (τ β) (k * j) f y := fun γ a => by
    choose τ t1 t2 using fun β : 𝒪 => core_arithmetic_le_lem_1400 _ (mul_mem (polynomial_rings_le_lem_1078 β β.2) a)
    refine ⟨.ofBijective (fun β => ⟨τ β, t1 β⟩) (Finite.injective_iff_bijective.1 fun β δ e => Subtype.ext (core_arithmetic_le_lem_2942 _ β.2 _ δ.2 (by
      simpa [show τ β = τ δ from Subtype.ext_iff.1 e, mul_assoc] using mul_mem (t2 β) (inv_mem (t2 δ))))),
      fun l y hy β => ?_⟩
    rw [← pow_mul, mul_comm (_ ^ _)]
    exact (div_eq_iff (pow_ne_zero _ (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 a) hy).1)).1 ((core_arithmetic_eq_lem_1752 cn _ a hy).trans (core_arithmetic_eq_lem_22528 cn l (polynomial_rings_le_lem_1078 _ (t1 β)) (t2 β) hy))
  let F := fun β : 𝒪 => (⟨_, sum_exists_lem_268 (k := k * j₁) hc ce cn c (polynomial_rings_le_lem_1078 β β.2) m⟩ : CoreArithmeticNs3660 D)
  have mp : ∀ s x, (nodal s F).map (ev x) = nodal s fun β : 𝒪 => CombinatoricsGraphNs1064.idealIdealDef D β (k * j₁) f₁ x := fun s x => by
    simp only [nodal, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]; rfl
  obtain ⟨P, hP⟩ := lift b (nodal Finset.univ F) (fun n => j₁ * ((Finset.univ : Finset 𝒪).card - n)) fun n γ a y hy => by
    obtain ⟨τ, t⟩ := mv γ a
    rw [mp, mp, funext (t l y hy), sc', ← pow_mul _ j₁]
    exact congrArg (_ * coeff · n) (Equiv.prod_comp τ fun β : 𝒪 => X - C (CombinatoricsGraphNs1064.idealIdealDef D β (k * j₁) f₁ y))
  choose Q hQ using fun i => lift b (∑ β : 𝒪, C ⟨_, sum_exists_lem_268 (k := k * j i) hc ce cn c (polynomial_rings_le_lem_1078 β β.2) (h i).1⟩ *
    nodal (Finset.univ.erase β) F) (fun n => j i + j₁ * ((Finset.univ : Finset 𝒪).card - 1 - n)) fun n γ a y hy => by
    obtain ⟨τ, t⟩ := mv γ a
    simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, mp, finsetSum_coeff, coeff_C_mul, Finset.mul_sum]
    refine Fintype.sum_equiv τ _ _ fun β => ?_
    rw [funext (t l y hy), sc', show ev (arithmeticAction γ y) _ = _ from t (core_arithmetic_le_lem_1704 i) y hy β, Finset.card_erase_of_mem (Finset.mem_univ β),
      pow_add, pow_mul _ j₁, mul_mul_mul_comm]
    exact congrArg (fun p => _ * (_ * coeff p n)) (Finset.prod_equiv τ (by simp) fun _ _ => rfl)
  choose d a a1 a2 using fun i => sum_exists_lem_324 hc ce cn c (h i)
  choose R r1 r2 using fun i n => b.2.2.2.2 _ _ (mul_assoc k (j i) _ ▸ a1 i n)
  refine ⟨j₁, f₁, 𝒪, P, Q, fun i => X ^ d i + ∑ n, C (R i n) * X ^ (n : ℕ), ⟨m, (𝒪.finite_toSet.image _).subset
    (Set.image_subset_iff.2 fun γ a => (core_arithmetic_le_lem_1400 γ a).imp fun β p => ⟨p.1, funext fun x => (core_arithmetic_eq_lem_22528 cn l (polynomial_rings_le_lem_1078 β p.1) p.2 x.2).symm⟩)⟩,
    matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, inj, fun γ a => (core_arithmetic_le_lem_1400 γ a).imp fun β p => ⟨p.1, fun x hx => ⟨core_arithmetic_eq_lem_22528 cn l (polynomial_rings_le_lem_1078 β p.1) p.2 hx, fun i =>
      core_arithmetic_eq_lem_22528 cn (core_arithmetic_le_lem_1704 i) (polynomial_rings_le_lem_1078 β p.1) p.2 hx⟩⟩, fun i => monic_X_pow_add (degree_sum_fin_lt _), fun s x hx => ?_⟩
  have e : P.map (MvPolynomial.eval (s • θ x)) = nodal Finset.univ fun β : 𝒪 => s ^ j₁ * CombinatoricsGraphNs1064.idealIdealDef D β (k * j₁) f₁ x :=
    Polynomial.ext fun n => by rw [hP s x hx, mp, sc', pow_mul]
  refine ⟨e.trans (Finset.prod_coe_sort 𝒪 fun β => X - C (s ^ j₁ * CombinatoricsGraphNs1064.idealIdealDef D β (k * j₁) f₁ x)), fun i => ⟨?_, ?_⟩⟩
  · simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, eval_add,
      eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, polynomial_rings_eq_of_mvpoly_poly_lem_856 (r1 i _), ← r2 i _ x hx]
    refine .trans ?_ (mul_eq_zero_of_right ((s ^ j i) ^ d i) (a2 i x hx))
    rw [mul_add, Finset.mul_sum, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [mul_pow, mul_mul_mul_comm, pow_mul, pow_sub_mul_pow _ n.2.le]
  · rw [← derivative_map, e, show (Q i).map _ = ∑ β : 𝒪, C (s ^ j i * CombinatoricsGraphNs1064.idealIdealDef D β (k * j i) (f i) x) * nodal
      (Finset.univ.erase β) fun β : 𝒪 => s ^ j₁ * CombinatoricsGraphNs1064.idealIdealDef D β (k * j₁) f₁ x from Polynomial.ext fun n => by
        simp only [hQ i s x hx, Polynomial.map_sum, Polynomial.map_mul, map_C, mp, finsetSum_coeff, coeff_C_mul,
          Finset.mul_sum, sc', Finset.card_erase_of_mem (Finset.mem_univ _), pow_add, pow_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _]
    exact norm_le_lem_1096 (fun β : 𝒪 => s ^ j i * CombinatoricsGraphNs1064.idealIdealDef D β (k * j i) (f i) x) _ ⟨1, matrix_linear_le_lem_2040⟩ (congrArg _ (s1 hx)) (congrArg _ (s1 hx))

end PureShimura.MatrixLinearNs826.K
