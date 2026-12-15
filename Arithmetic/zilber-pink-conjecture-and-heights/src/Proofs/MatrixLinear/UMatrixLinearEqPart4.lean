import Proofs.CombinatoricsGraph.UMatrixEq926

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix PureShimura.L
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint IsPolynomialRingsNeZeroPred)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 CoreArithmeticNs2402 Dual CoreArithmeticNs632 MatrixLinearNs466 matrixLinearDef_1292 submodule_iff_lem_102 tensor_liouville_eventually_of_submodule_lem submodule_le_lem_34 tensor_liouville_mem_lem_48 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836 CombinatoricsGraphNs324 ideal_eq_lem_78 artin_galois_exists_of_prod_lem)
open scoped N.CoreArithmeticNs3758
variable {n : ℕ} {D : PolynomialRingsNs280} {x u : IsPolynomialRingsEqPred490 D.n ℝ} {P : matrixLinearDef_768 D.n} {T : ℝ}

theorem matrix_linear_eq_lem_10782 (a b : IsPolynomialRingsEqPred490 n ℤ) : ((a ⬝ᵥ b : ℤ) : ℝ) = card_iff_lem_18 a ⬝ᵥ card_iff_lem_18 b := by simp [dotProduct]
theorem row {F : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] ℝ} {r : IsPolynomialRingsEqPred490 D.n ℤ} (h : ∀ j, F (combinatoricsGraphDef_40 P j) = r j) (c : IsPolynomialRingsEqPred490 D.n ℝ) : card_iff_lem_18 r ⬝ᵥ c = F (artinGaloisDef_1108 ℝ P *ᵥ c) := by
  simp only [mvpoly_poly_card_le_lem_12, map_sum, map_smul, h, dotProduct, matrix_eq_lem_2058, smul_eq_mul, mul_comm]
theorem det_exists_lem_6 (m : x ∈ D.X) {ι : Type} [Fintype ι] {v : ι → IsPolynomialRingsEqPred490 D.n ℝ} {A : ℝ} (h : ∀ j, 𝐐[D, x] (v j) (v j) ≤ A)
    (k : u ∈ Submodule.span ℝ (Set.range v)) : ∃ c : ι → ℤ,
      𝐐[D, x] (∑ j, (c j : ℝ) • v j - u) (∑ j, (c j : ℝ) • v j - u) ≤ Fintype.card ι ^ 2 * A := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 k
  refine ⟨fun j => ⌊t j⌋, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (matrix_linear_le_lem_368 m).card_sum_le_lem_124 fun j _ => ?_
  rw [← sub_smul, matrix_linear_le_lem_2160]
  exact (mul_le_of_le_one_left ((matrix_linear_le_lem_368 m).complex_analytic_le_lem_20 _) (by nlinarith [Int.floor_le (t j), Int.lt_floor_add_one (t j)])).trans (h j)
theorem MatrixLinearNs1958.coreArithmeticDef_352 (s : MatrixLinearNs1958 D x P T) (h : 𝐐[D, x] u u ≤ T) (i : Fin D.n) {m : ℤ} (e : abs_ne_zero_lem_140 D (combinatoricsGraphDef_40 P i) u = m) : |m| ≤ ⌈T⌉₊ := by
  have k := abs_le.2 (abs_le_of_sq_le_sq' (((matrix_linear_le_lem_368 s.1).matrix_linear_eq_lem_6312 _ _).trans (artin_galois_le_lem_212 s.2.1 (s.mvpoly_poly_eq_lem i) (h.trans_eq (pow_one T).symm)
    ((matrix_linear_le_lem_368 s.1).complex_analytic_le_lem_20 _))) (by linarith [s.2.1]))
  rw [e] at k
  exact_mod_cast k.trans (Nat.le_ceil T)

variable (D) in
def IsMvpolyPolyTotDegEqZeroPred2 (x : IsPolynomialRingsEqPred490 D.n ℝ) (B : ℝ) {ι : Type} (A : ι → IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ) (v : Fin D.n → IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  (∀ j, v j ∈ abelianHeightsDef_72 D.n ∧ 𝐐[D, x] (v j) (v j) ≤ B ∧ ∀ a, A a (v j) = 0) ∧
  (∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range v)) ∧ ((∀ u, (∀ a, A a u = 0) → abs_ne_zero_lem_140 D u u = 0 → u = 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ B ∧ ∀ a : IsPolynomialRingsEqPred490 D.n ℤ, ∃ b : IsPolynomialRingsEqPred490 D.n ℤ, (∀ i, A i (card_iff_lem_18 b) = 0) ∧
      ∀ u, (∀ i, A i u = 0) → abs_ne_zero_lem_140 D ((N : ℝ) • card_iff_lem_18 a - card_iff_lem_18 b) u = 0)

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_112 (z : CardStruct10) (n : ℕ) : ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) x P (T : ℝ) (ι : Type) (A : ι → IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ), D.n ≤ n → MatrixLinearNs1958 D x P T →
    (∀ a i, A a (combinatoricsGraphDef_40 P i) ∈ abelianHeightsDef_72 D.n ∧ 𝐐[D, x] (A a (combinatoricsGraphDef_40 P i)) (A a (combinatoricsGraphDef_40 P i)) ≤ T) → ∃ v, IsMvpolyPolyTotDegEqZeroPred2 D x (T ^ c) A v := by
  choose c z using z
  obtain ⟨c', hc⟩ := ((Set.finite_Iic n).image c).bddAbove
  refine ⟨n + n + (3 * c' + 3 * c' + 1), fun D x P T ι A l s h => ?_⟩
  have t := s.2.1
  have C := matrix_linear_le_lem_368 s.1
  have b : (⌈T⌉₊ + 2 : ℝ) ^ c D.n ≤ T ^ (3 * c') := (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ 3 by
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ T by linarith), pow_le_pow_left₀ zero_le_two t 2]) _).trans
      ((pow_mul T 3 _).ge.trans (computable_le_lem_16 t (Nat.mul_le_mul_left _ (hc ⟨_, l, rfl⟩))))
  choose r hr using fun a i j => matrix_linear_mem_lem_2428 (matrix_linear_exists_lem_610 (P := P) i) (h a j).1
  choose K hK using fun i j => matrix_linear_mem_lem_2428 (matrix_linear_exists_lem_610 (P := P) i) (matrix_linear_exists_lem_610 (P := P) j)
  have linear_recurrence_eq_lem_476 : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), card_iff_lem_18 q ⬝ᵥ c = 0) ↔ ∀ a, A a (artinGaloisDef_1108 ℝ P *ᵥ c) = 0 := fun c => by
    rw [Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun a => ?_
    simp only [Function.uncurry_apply_pair, fun i => row (F := abs_ne_zero_lem_140 D (combinatoricsGraphDef_40 P i) ∘ₗ A a) (hr a i) c, LinearMap.comp_apply]
    exact ⟨fun k => C.polynomial_rings_dvd_of_mvpoly_poly_lem (LinearMap.congr_fun ((combinatoricsGraphDef_40 P).ext (f₁ := (abs_ne_zero_lem_140 D).flip _) (f₂ := 0) k)), fun k i => by rw [k, map_zero]⟩
  have linear_recurrence_eq_lem_486 : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), q ⬝ᵥ c = 0) ↔ ∀ a, A a (artinGaloisDef_1108 ℝ P *ᵥ card_iff_lem_18 c) = 0 := fun c => by
    simp only [← linear_recurrence_eq_lem_476, ← matrix_linear_eq_lem_10782, Int.cast_eq_zero]
  have linear_recurrence_eq_lem_500 : ∀ a b, a ⬝ᵥ of K *ᵥ b = 0 ↔ abs_ne_zero_lem_140 D (artinGaloisDef_1108 ℝ P *ᵥ card_iff_lem_18 a) (artinGaloisDef_1108 ℝ P *ᵥ card_iff_lem_18 b) = 0 := fun a b => by
    rw [← Int.cast_eq_zero (α := ℝ), dotProduct_comm, matrix_linear_eq_lem_10782, row (P := P) (r := of K *ᵥ b) (F := (abs_ne_zero_lem_140 D).flip (artinGaloisDef_1108 ℝ P *ᵥ card_iff_lem_18 b)) fun i =>
      (row (hK i) _).symm.trans (matrix_linear_eq_lem_10782 _ _).symm, LinearMap.flip_apply]
  have e : ∀ u, artinGaloisDef_1108 ℝ P *ᵥ artinGaloisDef_1108 ℝ P⁻¹ *ᵥ u = u := fun u => by rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 P).1, one_mulVec]
  have e' : ∀ u, artinGaloisDef_1108 ℝ P⁻¹ *ᵥ artinGaloisDef_1108 ℝ P *ᵥ u = u := fun u => by rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 P).2, one_mulVec]
  obtain ⟨v, v1, v2, v3⟩ := z D.n ⌈T⌉₊ (Set.range (Function.uncurry r)) (Set.forall_mem_range.2 fun p j =>
    s.coreArithmeticDef_352 (h p.1 j).2 p.2 (hr p.1 p.2 j))
  have sp : ∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => artinGaloisDef_1108 ℝ P *ᵥ card_iff_lem_18 (v j)) := fun u k => by
    obtain ⟨t, q⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (v2 (artinGaloisDef_1108 ℝ P⁻¹ *ᵥ u) ((linear_recurrence_eq_lem_476 _).2 (by rwa [e])))
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨t, by simpa only [e, mulVec_sum, mulVec_smul] using congrArg (artinGaloisDef_1108 ℝ P *ᵥ ·) q⟩
  have or : ∀ w, (∀ j, w ⬝ᵥ of K *ᵥ v j = 0) → ∀ u, (∀ a, A a u = 0) → abs_ne_zero_lem_140 D (artinGaloisDef_1108 ℝ P *ᵥ card_iff_lem_18 w) u = 0 := fun w q u k =>
    (Submodule.span_le (p := LinearMap.ker (abs_ne_zero_lem_140 D _))).2 (Set.range_subset_iff.2 fun j => (linear_recurrence_eq_lem_500 _ _).1 (q j)) (sp u k)
  refine ⟨_, fun j => ⟨matrix_linear_exists_lem_392 _ (matrix_linear_mem_lem_484 _), (core_arithmetic_eq_lem_5852 s.1 (P := P) fun i => artin_galois_le_lem_212 t ?_ (s.mvpoly_poly_eq_lem i) (C.complex_analytic_le_lem_20 _)).trans
    (artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t (Nat.cast_nonneg _) (matrix_linear_le_lem_1394 l t)) le_rfl (by positivity)), (linear_recurrence_eq_lem_486 _).1 (v1 j).2⟩, sp, fun nd => ?_⟩
  · rw [matrix_linear_eq_lem_410, e', matrix_eq_lem_2058, ← sq_abs]
    exact combinatorics_graph_le_lem_3122 t (abs_nonneg _) (le_trans (by exact_mod_cast (v1 j).1 i) b)
  obtain ⟨N, n0, n1, q⟩ := v3 (of K) (fun i j => s.coreArithmeticDef_352 (s.2.2 j) i (hK i j)) (Matrix.ext fun i j => Int.cast_injective (α := ℝ)
    ((hK j i).symm.trans ((C.symm _ _).trans (hK i j)))) fun w a o => inj_eq_lem_130 (by
      rw [← e' (card_iff_lem_18 w), nd _ ((linear_recurrence_eq_lem_486 w).1 a) (or w o _ ((linear_recurrence_eq_lem_486 w).1 a)), mulVec_zero]
      exact (map_zero (matrixLinearDef_154 _)).symm)
  refine ⟨N, n0, le_trans (by exact_mod_cast n1) (b.trans (computable_le_lem_16 t (by omega))), fun a => ?_⟩
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := q (P⁻¹.1 *ᵥ a)
  refine ⟨P.1 *ᵥ b, by simpa only [submodule_abs_exists_lem_46] using (linear_recurrence_eq_lem_486 b).1 mvpoly_poly_eq_lem_1986, fun u k => ?_⟩
  have := or _ polynomial_rings_eq_lem_4406 u k
  rwa [show card_iff_lem_18 (N • P⁻¹.1 *ᵥ a - b) = (N : ℝ) • card_iff_lem_18 (P⁻¹.1 *ᵥ a) - card_iff_lem_18 b from funext fun i => by simp, mulVec_sub, mulVec_smul,
    submodule_abs_exists_lem_46, e, ← submodule_abs_exists_lem_46] at this

theorem card_eq_lem_12 (z : CardStruct10) (n j : ℕ) : ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) x P (T : ℝ) (ι : Type) (A : ι → IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ), D.n ≤ n → MatrixLinearNs1958 D x P T →
    (∀ a i, A a (combinatoricsGraphDef_40 P i) ∈ abelianHeightsDef_72 D.n ∧ 𝐐[D, x] (A a (combinatoricsGraphDef_40 P i)) (A a (combinatoricsGraphDef_40 P i)) ≤ T ^ (j + 1)) → ∃ v, IsMvpolyPolyTotDegEqZeroPred2 D x (T ^ c) A v :=
  let ⟨c, h⟩ := artin_galois_eq_zero_of_mvpoly_poly_lem_112 z n
  ⟨(j + 1) * c, fun D x P T ι A l s k => pow_mul T _ c ▸ h D x P _ ι A l
    (s.mono (le_self_pow₀ (by linarith [s.2.1]) j.succ_ne_zero)) k⟩

theorem polynomial_rings_eq_lem_4332 {B B' : ℝ} {w x' : IsPolynomialRingsEqPred490 D.n ℝ} {c v : Fin D.n → IsPolynomialRingsEqPred490 D.n ℝ} (m : x' ∈ D.X) (linear_recurrence_eq_lem_486 : IsMvpolyPolyTotDegEqZeroPred2 D x B (fun _ : Unit => N.A.ad w) c)
    (linear_recurrence_eq_lem_500 : IsMvpolyPolyTotDegEqZeroPred2 D x B' (fun j => N.A.ad (c j)) v) (e : ⁅w, x'⁆ = 0) (h : ∀ u : IsPolynomialRingsEqPred490 D.n ℝ, ⁅w, u⁆ = 0 → ⁅x', u⁆ = 0) :
    D.sd x' = 0 ∧ ∃ N : ℕ, N ≤ B' ∧ D.CoreArithmeticNs2664 x' N := by
  have C := matrix_linear_le_lem_368 m
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), ∀ u, u ∈ S ↔ ∀ j, N.A.ad (c j) u = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (c j)), fun u => by simp only [Submodule.mem_iInf, LinearMap.mem_ker]⟩
  have sk : ∀ {a b : IsPolynomialRingsEqPred490 D.n ℝ}, ⁅a, b⁆ = 0 → ⁅b, a⁆ = 0 := fun q => by rw [← lie_skew, q, neg_zero]
  have a1 : ∀ u ∈ S, ∀ u' : IsPolynomialRingsEqPred490 D.n ℝ, ⁅w, u'⁆ = 0 → ⁅u, u'⁆ = 0 := fun u a u' b =>
    (Submodule.span_le (p := LinearMap.ker (N.A.ad u))).2 (Set.range_subset_iff.2 fun j => sk ((hS u).1 a j)) (linear_recurrence_eq_lem_486.2.1 u' fun _ => b)
  have a2 : ∀ a ∈ N.CoreArithmeticNs3758.artin_galois_le_lem_2234 S, ∀ b ∈ N.CoreArithmeticNs3758.artin_galois_le_lem_2234 S, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((matrix_linear_eq_lem_6016 a b).symm.trans (a1 _ p _ (sk (a1 _ q w (lie_self w))))) i)
  have a3 : D.ConvexMeasureNs1540 (N.CoreArithmeticNs3758.artin_galois_le_lem_2234 S) x' := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, Submodule.span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := linear_recurrence_eq_lem_500.1 j
    rw [← r] at q ⊢
    exact submodule_iff_lem_144 ((hS _).2 q)) (linear_recurrence_eq_lem_500.2.1 x' fun j => sk (h _ ((linear_recurrence_eq_lem_486.1 j).2.2 ())))⟩
  obtain ⟨N, n0, n1, q⟩ := linear_recurrence_eq_lem_500.2.2 fun u a b => C.core_arithmetic_eq_zero_lem_608 (by
    rw [SchemesCurvesNs156.ideal_eq_lem_78, (card_prod_eq_lem_8 D).mvpolyPolyDef_720, sk (a1 u ((hS u).2 a) _ e), lie_zero, smul_zero, add_zero, b, neg_zero])
  refine ⟨?_, N, n1, _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0, fun a => (q a).imp fun b r => ⟨(hS _).2 r.1, fun u p => ?_⟩⟩
  · rw [PolynomialRingsNs280.sd, PolynomialRingsNs280.finrankDef_12, Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := matrix_linear_eq_lem_10982 m a.2
    rw [show ad D.L ℝ x' *ᵥ u = 0 from sk (a1 u (submodule_iff_lem_198.2 (fun _ p => (sInf_le a3.2 : D.submoduleDef_14 x' ≤ _) p) a.1) _ e), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  · have := r.2 _ ((hS _).1 p)
    rw [show (N : ℝ) • card_iff_lem_18 a - card_iff_lem_18 b = matrix_linear_prop_of_prime_lem_26 ((N : ℚ) • submoduleDef_248 a - submoduleDef_248 b) from funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248]] at this
    exact Rat.cast_eq_zero.1 ((WittSubspaceNs26.matrix_linear_mem_lem_958 _ _).symm.trans this)

theorem core_arithmetic_eq_lem_11764 (w : IsConvexMeasureExistsPred44) (z : CardStruct10) (Z : MvpolyPolyCoeffStruct26) : IsMatrixLinearExistsPred504 := fun n => by
  obtain ⟨c, w⟩ := combinatorics_graph_exists_lem_424 w n
  obtain ⟨ζ, -, Z⟩ := Z n
  obtain ⟨c1, matrix_linear_mem_lem_1776⟩ := card_eq_lem_12 z n 4
  obtain ⟨c2, matrix_linear_ne_zero_lem_38⟩ := card_eq_lem_12 z n (2 + (ζ + (n + n + c1)) + (2 + (ζ + (n + n + c1))) + n + 1 + 1)
  obtain ⟨matrix_linear_eq_lem_12938, matrix_linear_mem_lem_616⟩ := card_eq_lem_12 z n c2
  refine ⟨c * (n + 4 + matrix_linear_eq_lem_12938), fun D X l s d B α x constantZero h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have mvpoly_poly_eq_lem_1986 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 constantZero
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  have fin : ((X + B + 2 : ℝ) ^ c) ^ (n + 4 + matrix_linear_eq_lem_12938) = ((X + B + 2) ^ (c * (n + 4 + matrix_linear_eq_lem_12938)) : ℕ) := by rw [← pow_mul]; norm_cast
  generalize (X + B + 2 : ℝ) ^ c = T at S tb fin
  have t := S.2.1
  have C := matrix_linear_le_lem_368 S.1
  choose q q0 witt_subspace_eq_lem_336 deriv_norm_integral_le_lem_2 using fun i => (h i).2.1
  have r := fun i => det_mem_lem_34 (h i).1
  have e : ∀ i, artin_galois_iff_lem_86 (α i) *ᵥ x = x := fun i => (h i).2.2
  have fx : ∀ i u, ((q i : ℝ) • ((artin_galois_iff_lem_86 (α i)).mulVecLin - LinearMap.id) : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ) u = 0 ↔ artin_galois_iff_lem_86 (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (artin_galois_iff_lem_86 (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  obtain ⟨v, v1, v2, -⟩ := matrix_linear_mem_lem_1776 D x P T _ (fun i => (q i : ℝ) • ((artin_galois_iff_lem_86 (α i)).mulVecLin - LinearMap.id)) l S fun i j => by
    show (q i : ℝ) • (artin_galois_iff_lem_86 (α i) *ᵥ combinatoricsGraphDef_40 P j - combinatoricsGraphDef_40 P j) ∈ _ ∧ 𝐐[D, x] ((q i : ℝ) • (artin_galois_iff_lem_86 (α i) *ᵥ combinatoricsGraphDef_40 P j - combinatoricsGraphDef_40 P j)) ((q i : ℝ) • _) ≤ _
    have := matrix_linear_exists_lem_320 (r i).1 x (combinatoricsGraphDef_40 P j) (combinatoricsGraphDef_40 P j)
    have a := core_arithmetic_eq_lem_14088 t (S.mvpoly_poly_eq_lem j) (S.mvpoly_poly_eq_lem j)
    rw [e] at this
    exact ⟨smul_sub (q i : ℝ) _ (combinatoricsGraphDef_40 P j) ▸ sub_mem (matrix_linear_mem_lem_1806 (deriv_norm_integral_le_lem_2 i) (matrix_linear_exists_lem_610 j)) (matrix_linear_mem_lem_1932 ⟨q i, rfl⟩ (matrix_linear_exists_lem_610 j)), (matrix_linear_le_lem_2160 _ _).trans_le
      ((artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t (q i).cast_nonneg ((Nat.cast_le.2 (witt_subspace_eq_lem_336 i)).trans tb)) ((C.tensor_liouville_eq_lem_36 _ _).trans
        (by linarith [core_arithmetic_eq_lem_14088 t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.complex_analytic_le_lem_20 _)).trans (computable_le_lem_16 t (by omega)))⟩
  simp only [fx] at v1 v2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 + (ζ + (n + n + c1)) := ⟨_, rfl⟩
  rw [← hρ] at matrix_linear_ne_zero_lem_38
  obtain ⟨μ, a1⟩ := det_exists_lem_6 S.1 (fun j => (v1 j).2.1) (Submodule.smul_mem _ (T ^ ρ) (v2 x e))
  have abelianHeightsDef_260 : ∑ j, (μ j : ℝ) • v j ∈ abelianHeightsDef_72 D.n := sum_mem fun j _ => matrix_linear_mem_lem_1932 ⟨_, rfl⟩ (v1 j).1
  have complexAnalyticDef_38 : ∀ i, artin_galois_iff_lem_86 (α i) *ᵥ ∑ j, (μ j : ℝ) • v j = ∑ j, (μ j : ℝ) • v j := fun i => by
    simp only [mulVec_sum, mulVec_smul, fun j => (v1 j).2.2 i]
  generalize ∑ j, (μ j : ℝ) • v j = u at a1 abelianHeightsDef_260 complexAnalyticDef_38
  have p : 0 < T ^ ρ := pow_pos (by linarith) _
  have matrixDef_400 := (matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 S.1)).trans (matrix_linear_le_lem_1394 l t)
  rw [Fintype.card_fin] at a1
  replace a1 := a1.trans (artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t (Nat.cast_nonneg _) (matrix_linear_le_lem_1394 l t)) le_rfl (by positivity))
  have a2 : ζ * derivDef_10 D x ((T ^ ρ)⁻¹ • u) ≤ (1 / B) ^ 2 := by
    rw [derivDef_10, matrix_linear_eq_zero_lem_976, show (T ^ ρ)⁻¹ • u - x = (T ^ ρ)⁻¹ • (u - T ^ ρ • x) by rw [smul_sub, inv_smul_smul₀ p.ne'], matrix_linear_le_lem_2160, one_div,
      inv_pow, inv_pow, mul_left_comm, inv_mul_le_iff₀ (pow_pos p 2), le_mul_inv_iff₀ (by positivity), mul_comm, ← pow_mul]
    exact (artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t B.cast_nonneg tb) (artin_galois_le_lem_212 t (matrix_linear_le_lem_1394 le_rfl t) a1 (C.complex_analytic_le_lem_20 _)) (mul_nonneg ζ.cast_nonneg (C.complex_analytic_le_lem_20 _))).trans
      (computable_le_lem_16 t (by omega))
  have a3 : (1 / B : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 mvpoly_poly_eq_lem_1986)
  obtain ⟨x', m, d1, d2, d3⟩ := Z D l x S.1 _ (a2.trans a3)
  simp only [matrix_linear_eq_zero_lem_1314, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero p.ne')] at d2 d3
  replace d1 := d1.trans a2
  have e0 : ⁅u, x'⁆ = 0 := (d2 x' m).2 rfl
  have polynomial_rings_le_lem_1128 : 𝐐[D, x] u u ≤ T ^ (ρ + ρ + n + 1 + 1) := by
    have := C.core_arithmetic_eq_lem_16788 (u - T ^ ρ • x) (T ^ ρ • x)
    have a := core_arithmetic_eq_lem_14088 t (a1.trans (computable_le_lem_16 t (by omega))) (artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t p.le le_rfl) matrixDef_400 (C.complex_analytic_le_lem_20 _))
    rw [sub_add_cancel, matrix_linear_le_lem_2160] at this
    linarith [core_arithmetic_eq_lem_14088 t a a]
  have matrix_linear_le_of_matrix_lem_2 : ∀ u ∈ abelianHeightsDef_72 D.n, ∀ j, 𝐐[D, x] u u ≤ T ^ j → ∀ i, N.A.ad u (combinatoricsGraphDef_40 P i) ∈ abelianHeightsDef_72 D.n ∧
      𝐐[D, x] (N.A.ad u (combinatoricsGraphDef_40 P i)) (N.A.ad u (combinatoricsGraphDef_40 P i)) ≤ T ^ (j + 1) := fun u a j b i =>
    ⟨matrix_linear_exists_lem_448 a (matrix_linear_exists_lem_610 i), (C.mvpoly_poly_lin_indep_le_lem _ _).trans (artin_galois_le_lem_212 t b (S.mvpoly_poly_eq_lem i) (C.complex_analytic_le_lem_20 _))⟩
  obtain ⟨γ, g1⟩ := matrix_linear_ne_zero_lem_38 D x P T Unit (fun _ => N.A.ad u) l S fun _ => matrix_linear_le_of_matrix_lem_2 u abelianHeightsDef_260 _ polynomial_rings_le_lem_1128
  obtain ⟨γ', g2⟩ := matrix_linear_mem_lem_616 D x P T _ (fun j => N.A.ad (γ j)) l S fun j => matrix_linear_le_of_matrix_lem_2 _ (g1.1 j).1 _ (g1.1 j).2.1
  obtain ⟨s0, M, s1, s2⟩ := polynomial_rings_eq_lem_4332 m g1 g2 e0 d3
  refine ⟨x', ⟨MatrixLinearNs1958.IsConvexMeasureLePred100 (P := P) ⟨m, t.trans (le_self_pow₀ (by linarith) (by omega)), fun i => (val_mem_lem C x' _).trans
    ((artin_galois_le_lem_212 t (i := n + 3) ?_ (S.mvpoly_poly_eq_lem i) (C.complex_analytic_le_lem_20 _)).trans (computable_le_lem_16 t (by omega)))⟩ fin.le, s0, M,
      Nat.cast_le.1 (s1.trans ((computable_le_lem_16 t (by omega)).trans fin.le)), s2⟩, ⟨m, d1⟩, fun i => (d2 _ ((r i).2 _ m)).1 ?_⟩
  · have := C.core_arithmetic_eq_lem_16788 (x' - x) x
    rw [sub_add_cancel, ← matrix_linear_eq_zero_lem_976 x (x' - x)] at this
    rw [derivDef_10] at d1
    rw [pow_add]
    nlinarith [matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 S.1), norm_le_lem_1184 l t, pow_le_pow_left₀ zero_le_two t 3, D.n.cast_nonneg (α := ℝ)]
  · have := matrix_linear_eq_lem_9224 (r i).1 u x'
    rw [e0, complexAnalyticDef_38, mulVec_zero] at this
    exact this.symm

theorem matrix_linear_eq_lem_4594 : IsMatrixLinearEqPred1740 := fun _ => core_arithmetic_eq_lem_11764

end PureShimura.CoreArithmeticNs3740.U
