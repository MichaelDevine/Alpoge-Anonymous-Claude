import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearEq
import Proofs.MatrixLinear.AMatrixLinearEventually
import Proofs.MatrixLinear.UMatrixLinearEqPart4
import Proofs.MatrixLinear.MatrixLinearNs2288MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.CoreArithmeticNs3740.U PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 Submodule
open MatrixLinearNs826.MatrixLinearNs1796 (LinearRecurrenceNs142 matrix_linear_mem_lem_1022 core_arithmetic_prop_of_tendsto_lem_2 derivDef_58)
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 CoreArithmeticNs4008 ConvexMeasureGenNs)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 ideal_eq_lem_78)
open NormedSpace (exp)
open scoped N.CoreArithmeticNs3758
variable {n W : ℕ} {D : PolynomialRingsNs280} {x : IsPolynomialRingsEqPred490 D.n ℝ} {T T' : ℝ}
theorem polyDef_2 {R M N P : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N →ₗ[R] P) {s : Set M} {t : Set N} {V : Submodule R P} (h : ∀ a ∈ s, ∀ b ∈ t, f a b ∈ V) :
    ∀ a ∈ span R s, ∀ b ∈ span R t, f a b ∈ V := fun _ p b q =>
  (span_le (p := V.comap (f.flip b))).2 (fun a p => (span_le (p := V.comap (f a))).2 (h a p) q) p
def matrix_linear_le_of_matrix_lem_2 (D : PolynomialRingsNs280) (R : Type) [CommRing R] : IsPolynomialRingsEqPred490 D.n R →ₗ[R] IsPolynomialRingsEqPred490 D.n R →ₗ[R] IsPolynomialRingsEqPred490 D.n R := toLin'.toLinearMap ∘ₗ matrixDef_478 D.L R
def PolynomialRingsNs1906 (D : PolynomialRingsNs280) (x : IsPolynomialRingsEqPred490 D.n ℝ) (T : ℝ) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {v | v ∈ abelianHeightsDef_72 D.n ∧ 𝐐[D, x] v v ≤ T}
def ConvexMeasureSitesNs2 (n W : ℕ) (D : PolynomialRingsNs280) : Prop := D.n ≤ n ∧ IsPolynomialRingsNeZeroPred D ∧ |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ W ∧ 2 ≤ W
theorem matrix_linear_le_lem_254 (l : T ≤ T') : PolynomialRingsNs1906 D x T ⊆ PolynomialRingsNs1906 D x T' := fun _ a => ⟨a.1, a.2.trans l⟩
theorem ConvexMeasureSitesNs2.mono (o : ConvexMeasureSitesNs2 n W D) {W' : ℕ} (l : W ≤ W') : ConvexMeasureSitesNs2 n W' D := ⟨o.1, o.2.1, o.2.2.1.trans (Nat.cast_le.2 l), o.2.2.2.trans l⟩
theorem ConvexMeasureSitesNs2.IsCoreArithmeticEqPred2 (o : ConvexMeasureSitesNs2 n W D) : (2 : ℝ) ≤ W := by exact_mod_cast o.2.2.2
theorem sum_eq_lem_62 {a b : IsPolynomialRingsEqPred490 D.n ℝ} (q : ⁅a, b⁆ = 0) : ⁅b, a⁆ = 0 := by rw [← lie_skew, q, neg_zero]
theorem matrix_linear_le_lem_390 {u v : IsPolynomialRingsEqPred490 D.n ℝ} (e : ⁅x, v⁆ = 0) : 𝐐[D, x] u v = -abs_ne_zero_lem_140 D u v := by
  rw [SchemesCurvesNs156.ideal_eq_lem_78, (card_prod_eq_lem_8 D).mvpolyPolyDef_720, e, lie_zero, smul_zero, add_zero]
theorem IsConvexMeasureLePred100 (l : D.n ≤ n) (t : 2 ≤ T) (m : x ∈ D.X) (h : x ∈ span ℝ (PolynomialRingsNs1906 D x T)) {Z : ℕ} (z : T ^ n ≤ Z) : MatrixLinearReductionNs D Z x :=
  ⟨m, fun a a0 => not_lt.1 fun s => by
  have C := matrix_linear_le_lem_368 m
  have a1 : card_iff_lem_18 a ≠ 0 := fun e => a0 (inj_eq_lem_130 (e.trans (map_zero (matrixLinearDef_154 _)).symm))
  have e0 := C.combinatorics_graph_lt_lem a1
  replace s : T ^ n * 𝐐[D, x] (card_iff_lem_18 a) (card_iff_lem_18 a) < 1 := (mul_le_mul_of_nonneg_right z e0.le).trans_lt (ideal_eq_lem_78 x _ _ ▸ s)
  let V := fun k : ℕ => span ℝ (PolynomialRingsNs1906 D x (T ^ k * 𝐐[D, x] (card_iff_lem_18 a) (card_iff_lem_18 a)))
  have mvpolyPolyDef_182 : Monotone V := fun i j l => span_mono (matrix_linear_le_lem_254 (mul_le_mul_of_nonneg_right (computable_le_lem_16 t l) e0.le))
  have a2 : card_iff_lem_18 a ∈ V 0 := subset_span ⟨matrix_linear_mem_lem_484 a, by simp⟩
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ : ∃ k < n, V (k + 1) ≤ V k := by
    by_contra! c
    have : ∀ k ≤ n, k < Module.finrank ℝ (V k) := fun k l => by
      induction k with
      | zero => exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, a2⟩, fun e => a1 (congrArg Subtype.val e)⟩
      | succ k i => exact Nat.lt_of_le_of_lt (i (by omega)) (finrank_lt_finrank_of_lt (lt_of_le_not_ge (mvpolyPolyDef_182 k.le_succ) (c k l)))
    have := (this n le_rfl).trans_le (finrank_le _)
    rw [Module.finrank_fin_fun] at this
    omega
  have st : ∀ u ∈ V k, ⁅x, u⁆ ∈ V k := polyDef_2 (matrix_linear_le_of_matrix_lem_2 D ℝ) (fun b p u q => linear_recurrence_eq_lem_500 (subset_span ⟨matrix_linear_exists_lem_448 p.1 q.1, (C.mvpoly_poly_lin_indep_le_lem b u).trans (by
    rw [pow_succ', mul_assoc]; exact mul_le_mul p.2 q.2 (C.complex_analytic_le_lem_20 _) (by linarith))⟩)) x h
  have linear_recurrence_eq_lem_476 := polyDef_2 (abs_ne_zero_lem_140 D) (V := ⊥) (s := PolynomialRingsNs1906 D x (T ^ k * 𝐐[D, x] (card_iff_lem_18 a) (card_iff_lem_18 a))) (t := PolynomialRingsNs1906 D x (T ^ k * 𝐐[D, x] (card_iff_lem_18 a) (card_iff_lem_18 a))) fun u p v q => by_contra fun z => by
    have := (mul_le_mul_of_nonneg_right (computable_le_lem_16 t linear_recurrence_eq_lem_486.le) e0.le).trans_lt s
    exact ((card_abs_le_lem_130 (matrix_linear_mem_lem_2428 p.1 q.1) z).trans (C.matrix_linear_eq_lem_6312 u v)).not_gt (mul_lt_one_of_nonneg_of_lt_one_left (C.complex_analytic_le_lem_20 _) (p.2.trans_lt this)
      (q.2.trans this.le))
  have a3 := mvpolyPolyDef_182 k.zero_le a2
  exact e0.ne' (neg_eq_zero.2 (linear_recurrence_eq_lem_476 _ a3 _ ((card_prod_eq_lem_8 D).mvpolyPolyDef_720 x _ ▸ add_mem a3 (smul_mem _ _ (st _ (st _ a3))))))⟩
theorem matrix_linear_eq_lem_10600 (l : D.n ≤ n) (t : 2 ≤ W) (m : x ∈ D.X) (h : ⊤ ≤ span ℝ (PolynomialRingsNs1906 D x W)) : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ (W ^ (n * n + n) : ℕ) := by
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := exists_linearIndependent ℝ (PolynomialRingsNs1906 D x W)
  let e := (Module.Basis.mk witt_subspace_eq_lem_2272 (by rw [Subtype.range_coe, s2]; exact h)).indexEquiv (Pi.basisFun ℝ (Fin D.n))
  choose a p using fun i => (s1 (e.symm i).2).1
  have q : (of a).map (Int.cast : ℤ → ℝ) = of fun i => (e.symm i).1 := Matrix.ext fun i j => (Rat.cast_intCast _).symm.trans (congrFun (p i) j)
  have u := card_abs_le_lem_130 ⟨_, (Int.cast_det (of a)).symm⟩ ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1
    (q ▸ witt_subspace_eq_lem_2272.comp _ e.symm.injective))).ne_zero
  have b := det_abs_le_lem_12 l (T := W) (by exact_mod_cast t) (A := (of a).map (Int.cast : ℤ → ℝ) * (matrix_linear_mem_lem_2370 D.L ℝ * ((of a).map (Int.cast : ℤ → ℝ))ᵀ))
    fun i j => abs_le_of_sq_le_sq' (by
      rw [q, sq (W : ℝ)]
      exact ((matrix_linear_le_lem_368 m).matrix_linear_eq_lem_6312 _ _).trans (mul_le_mul (s1 (e.symm i).2).2 (s1 (e.symm j).2).2 ((matrix_linear_le_lem_368 m).complex_analytic_le_lem_20 _) W.cast_nonneg)) W.cast_nonneg |> abs_le.2
  rw [det_mul, det_mul, det_transpose, mul_left_comm, ← sq, abs_mul, ← matrix_eq_lem_1230, abs_sq] at b
  exact_mod_cast (show ((|(matrix_linear_mem_lem_2370 D.L ℤ).det| : ℤ) : ℝ) ≤ _ from (Int.cast_abs.le.trans (le_mul_of_one_le_right (abs_nonneg _) u)).trans b)
theorem artin_galois_le_lem_2234 (w : IsConvexMeasureExistsPred44) (n : ℕ) : ∃ c, ∀ D W x, ConvexMeasureSitesNs2 n W D → MatrixLinearReductionNs D W x → ∃ P, MatrixLinearNs1958 D x P (W ^ (c + 1)) := by
  obtain ⟨c, w⟩ := combinatorics_graph_exists_lem_424 w n
  refine ⟨3 * c, fun D W x o h => ((w D W o.1 o.2.1 o.2.2.1).2 W x h).imp fun P s => s.mono ?_⟩
  have := o.IsCoreArithmeticEqPred2
  exact (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_self_nonneg (W : ℝ)] : _ ≤ (W : ℝ) ^ 3) c).trans
    ((pow_mul _ _ _).ge.trans (computable_le_lem_16 this (Nat.le_succ _)))
theorem matrix_linear_le_lem_1572 {P : matrixLinearDef_768 D.n} (s : MatrixLinearNs1958 D x P T) : ⊤ ≤ span ℝ (PolynomialRingsNs1906 D x T) :=
  (combinatoricsGraphDef_40 P).span_eq.ge.trans (span_mono (Set.range_subset_iff.2 fun i => ⟨matrix_linear_exists_lem_610 i, s.2.2 i⟩))
theorem witt_subspace_le_of_fin_place_ideal_lem_2 (t : (2 : ℝ) ≤ W) (c : ℕ) : (W : ℝ) ≤ (W ^ (c + 1)) ^ 1 := by rw [pow_one]; exact le_self_pow₀ (by linarith) c.succ_ne_zero
theorem matrix_linear_exists_lem_1294 (w : IsConvexMeasureExistsPred44) (z : CardStruct10) (n : ℕ) : ∃ c, ∀ D W x (S : Set _), ConvexMeasureSitesNs2 n W D → x ∈ D.X → S ⊆ PolynomialRingsNs1906 D x W →
    (∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → x ∈ span ℝ S → IsMultiplicativeSpectrumPoint D (W ^ c) x := by
  obtain ⟨c, w⟩ := artin_galois_le_lem_2234 w n
  obtain ⟨c1, matrix_linear_mem_lem_1776⟩ := card_eq_lem_12 z n 1
  obtain ⟨c2, matrix_linear_ne_zero_lem_38⟩ := card_eq_lem_12 z n c1
  refine ⟨(n + 1) * ((c + 1) * c2 + 1), fun D W x S o m s k h => ?_⟩
  have C := matrix_linear_le_lem_368 m
  have abelianHeightsDef_260 := Nat.le_self_pow n.succ_ne_zero W
  have mvpolyPolyDef_720 : MatrixLinearReductionNs D (W ^ (n + 1)) x := IsConvexMeasureLePred100 o.1 o.IsCoreArithmeticEqPred2 m (span_mono s h) (by exact_mod_cast computable_le_lem_16 o.IsCoreArithmeticEqPred2 n.le_succ)
  replace o := o.mono abelianHeightsDef_260
  replace s := s.trans (matrix_linear_le_lem_254 (Nat.cast_le.2 abelianHeightsDef_260))
  rw [pow_mul]
  generalize W ^ (n + 1) = W at o s mvpolyPolyDef_720
  obtain ⟨P, B⟩ := w D W x o mvpolyPolyDef_720
  have t := B.2.1
  obtain ⟨u, linear_recurrence_eq_lem_486⟩ := matrix_linear_mem_lem_1776 D x P _ S (fun a => N.A.ad a.1) o.1 B fun a i => ⟨matrix_linear_exists_lem_448 (s a.2).1 (matrix_linear_exists_lem_610 i), (C.mvpoly_poly_lin_indep_le_lem _ _).trans
    (artin_galois_le_lem_212 t ((s a.2).2.trans (witt_subspace_le_of_fin_place_ideal_lem_2 o.IsCoreArithmeticEqPred2 c)) (B.mvpoly_poly_eq_lem i) (C.complex_analytic_le_lem_20 _))⟩
  obtain ⟨v, linear_recurrence_eq_lem_500⟩ := matrix_linear_ne_zero_lem_38 D x P _ _ (fun j => N.A.ad (u j)) o.1 B fun j i => ⟨matrix_linear_exists_lem_448 (linear_recurrence_eq_lem_486.1 j).1 (matrix_linear_exists_lem_610 i), (C.mvpoly_poly_lin_indep_le_lem _ _).trans
    (artin_galois_le_lem_212 t (linear_recurrence_eq_lem_486.1 j).2.1 (B.mvpoly_poly_eq_lem i) (C.complex_analytic_le_lem_20 _))⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), ∀ a, a ∈ V ↔ ∀ j, N.A.ad (u j) a = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (u j)), fun u => by simp only [mem_iInf, LinearMap.mem_ker]⟩
  have a0 : ∀ {a : IsPolynomialRingsEqPred490 D.n ℝ} {s : Set (IsPolynomialRingsEqPred490 D.n ℝ)}, (∀ b ∈ s, ⁅b, a⁆ = 0) → ∀ b ∈ span ℝ s, ⁅a, b⁆ = 0 := fun {a _} q =>
    (span_le (p := LinearMap.ker (N.A.ad a))).2 fun b r => sum_eq_lem_62 (q b r)
  have a1 : ∀ a ∈ V, ∀ b : IsPolynomialRingsEqPred490 D.n ℝ, (∀ s ∈ S, ⁅s, b⁆ = 0) → ⁅a, b⁆ = 0 := fun a p b q =>
    a0 (Set.forall_mem_range.2 ((hV a).1 p)) b (linear_recurrence_eq_lem_486.2.1 b fun s => q s s.2)
  have matrixDef_332 : ∀ a ∈ V, ⁅x, a⁆ = 0 := fun a p => sum_eq_lem_62 (a1 a p x fun s q => a0 (fun b r => k b r s q) x h)
  have a2 : ∀ a ∈ N.CoreArithmeticNs3758.artin_galois_le_lem_2234 V, ∀ b ∈ N.CoreArithmeticNs3758.artin_galois_le_lem_2234 V, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((matrix_linear_eq_lem_6016 a b).symm.trans (a1 _ p _ fun s r => sum_eq_lem_62 (a1 _ q s fun s' r' => k s' r' s r))) i)
  have a3 : D.ConvexMeasureNs1540 (N.CoreArithmeticNs3758.artin_galois_le_lem_2234 V) x := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := linear_recurrence_eq_lem_500.1 j
    rw [← r] at q ⊢
    exact submodule_iff_lem_144 ((hV _).2 q)) (linear_recurrence_eq_lem_500.2.1 x fun j => a0 (fun b r => (linear_recurrence_eq_lem_486.1 j).2.2 ⟨b, r⟩) x h)⟩
  obtain ⟨N, n0, n1, q⟩ := linear_recurrence_eq_lem_500.2.2 fun a p b => C.core_arithmetic_eq_zero_lem_608 (by rw [matrix_linear_le_lem_390 (matrixDef_332 a ((hV a).2 p)), b, neg_zero])
  refine ⟨matrix_linear_le_lem_1340 mvpolyPolyDef_720 (Nat.le_self_pow (Nat.succ_ne_zero _) _), ?_, N, by
    exact_mod_cast n1.trans ((pow_mul _ _ _).ge.trans (computable_le_lem_16 o.IsCoreArithmeticEqPred2 (Nat.le_succ _))), _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0,
    fun a => (q a).imp fun b r => ⟨(hV _).2 r.1, fun u p => ?_⟩⟩
  · rw [PolynomialRingsNs280.sd, PolynomialRingsNs280.finrankDef_12, finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := matrix_linear_eq_lem_10982 m a.2
    rw [show ad D.L ℝ x *ᵥ u = 0 from matrixDef_332 u (submodule_iff_lem_198.2 (fun _ p => (sInf_le a3.2 : D.submoduleDef_14 x ≤ _) p) a.1), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  have := r.2 _ ((hV _).1 p)
  rw [show (N : ℝ) • card_iff_lem_18 a - card_iff_lem_18 b = matrix_linear_prop_of_prime_lem_26 ((N : ℚ) • submoduleDef_248 a - submoduleDef_248 b) from funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248]] at this
  exact Rat.cast_eq_zero.1 ((WittSubspaceNs26.matrix_linear_mem_lem_958 _ _).symm.trans this)
theorem matrix_linear_le_lem_142 (m : x ∈ D.X) {u v : IsPolynomialRingsEqPred490 D.n ℝ} (h : 𝐐[D, x] (u - v) v = 0) : 𝐐[D, x] v v ≤ 𝐐[D, x] u u := by
  have := (matrix_linear_le_lem_368 m).complex_analytic_le_lem_20 (u - v)
  simp only [map_sub, LinearMap.sub_apply, (matrix_linear_le_lem_368 m).matrix_linear_eq_lem_10102 v u] at h this
  linarith
theorem matrix_linear_exists_lem_768 (w : IsConvexMeasureExistsPred44) (z : CardStruct10) (n : ℕ) : ∃ c, ∀ D W x l, ConvexMeasureSitesNs2 n W D → IsMultiplicativeSpectrumPoint D W x → D.MatrixLinearNs62 D l → IsMatrixMatrixExistsPred24 W l → coreArithmeticDef_224 l x = x →
    ∃ S ⊆ PolynomialRingsNs1906 D x (W ^ c), (∀ a ∈ S, coreArithmeticDef_224 l a = a ∧ ∀ b ∈ S, ⁅a, b⁆ = 0) ∧ x ∈ span ℝ S := by
  obtain ⟨c, w⟩ := artin_galois_le_lem_2234 w n
  obtain ⟨c1, matrix_linear_mem_lem_1776⟩ := card_eq_lem_12 z n 3
  obtain ⟨c2, matrix_linear_ne_zero_lem_38⟩ := card_eq_lem_12 z n (c1 + 4)
  refine ⟨(c + 1) * c2, fun D W x l o ⟨mvpolyPolyDef_720, s0, N, n1, U, u1, core_arithmetic_eq_lem_20322, n0, wittMvpolyPolyDef_84⟩ i ⟨q, q0, witt_subspace_eq_lem_336, deriv_norm_integral_le_lem_2⟩ e => ?_⟩
  obtain ⟨P, B⟩ := w D W x o mvpolyPolyDef_720
  have t := B.2.1
  have C := matrix_linear_le_lem_368 mvpolyPolyDef_720.1
  have matrixDef_332 : ∀ a ∈ matrixLinearDef_666 U, ⁅x, a⁆ = 0 := fun a p => (finrank_eq_zero.1 ((finrank_eq_lem_152 (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 mvpolyPolyDef_720.1))).trans (congrArg (2 * ·) s0))).le
    ⟨matrix_linear_mem_of_submodule_lem_100 (fun a p b q => submodule_iff_lem_144 (core_arithmetic_eq_lem_20322 a p b q)) x u1.2.2 a p, a, rfl⟩
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun i => wittMvpolyPolyDef_84 (P.1ᵀ i)
  replace polynomial_rings_eq_lem_4406 : ∀ i, ∀ a ∈ matrixLinearDef_666 U, abs_ne_zero_lem_140 D ((N : ℝ) • combinatoricsGraphDef_40 P i - card_iff_lem_18 (b i)) a = 0 := fun i a p => by
    rw [matrix_linear_mem_lem_56, show (N : ℝ) • card_iff_lem_18 _ - card_iff_lem_18 (b i) = matrix_linear_prop_of_prime_lem_26 ((N : ℚ) • submoduleDef_248 (P.1ᵀ i) - submoduleDef_248 (b i)) from funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248]]
    exact complex_analytic_eq_zero_lem_58 (polynomial_rings_eq_lem_4406 i) a p
  have polynomial_rings_eq_lem_3516 : ∀ i j, ⁅card_iff_lem_18 (b i), combinatoricsGraphDef_40 P j⁆ ∈ abelianHeightsDef_72 D.n ∧ 𝐐[D, x] ⁅card_iff_lem_18 (b i), combinatoricsGraphDef_40 P j⁆ ⁅card_iff_lem_18 (b i), combinatoricsGraphDef_40 P j⁆ ≤ (W ^ (c + 1)) ^ (3 + 1) := fun i j =>
    ⟨matrix_linear_exists_lem_448 (matrix_linear_mem_lem_484 _) (matrix_linear_exists_lem_610 j), (C.mvpoly_poly_lin_indep_le_lem _ _).trans (artin_galois_le_lem_212 t ((matrix_linear_le_lem_142 mvpolyPolyDef_720.1 ((matrix_linear_le_lem_390 (matrixDef_332 _ (submodule_iff_lem_144 (mvpoly_poly_eq_lem_1986 i)))).trans (neg_eq_zero.2
      (polynomial_rings_eq_lem_4406 i _ (submodule_iff_lem_144 (mvpoly_poly_eq_lem_1986 i)))))).trans ((matrix_linear_le_lem_2160 _ _).trans_le (artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t N.cast_nonneg ((Nat.cast_le.2 n1).trans (witt_subspace_le_of_fin_place_ideal_lem_2 o.IsCoreArithmeticEqPred2 c)))
      (B.mvpoly_poly_eq_lem i) (C.complex_analytic_le_lem_20 _)))) (B.mvpoly_poly_eq_lem j) (C.complex_analytic_le_lem_20 _))⟩
  have hx : (N : ℝ) • x = ∑ i, (combinatoricsGraphDef_40 P).repr x i • card_iff_lem_18 (b i) := sub_eq_zero.1 (complex_analytic_eq_zero_lem_56 (abelian_heights_eq_lem_404 u1) _ (sub_mem (smul_mem _ _ u1.2.2)
    (sum_mem fun i _ => smul_mem _ _ (submodule_iff_lem_144 (mvpoly_poly_eq_lem_1986 i)))) fun a p => by
      nth_rw 1 [← (combinatoricsGraphDef_40 P).sum_repr x]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (polynomial_rings_eq_lem_4406 i a p))
  obtain ⟨u, linear_recurrence_eq_lem_486⟩ := matrix_linear_mem_lem_1776 D x P _ _ (fun i => PureShimura.N.A.ad (card_iff_lem_18 (b i))) o.1 B polynomial_rings_eq_lem_3516
  obtain ⟨v, v1, v2, -⟩ := matrix_linear_ne_zero_lem_38 D x P _ _ (fun j : Option (Fin D.n ⊕ Fin D.n) => j.elim ((q : ℝ) • ((artin_galois_iff_lem_86 l).mulVecLin - LinearMap.id))
    fun j => PureShimura.N.A.ad (j.elim u fun i => card_iff_lem_18 (b i))) o.1 B (by
    rintro (_ | j | j) k
    · show (q : ℝ) • (artin_galois_iff_lem_86 l *ᵥ combinatoricsGraphDef_40 P k - combinatoricsGraphDef_40 P k) ∈ _ ∧ 𝐐[D, x] ((q : ℝ) • (artin_galois_iff_lem_86 l *ᵥ combinatoricsGraphDef_40 P k - combinatoricsGraphDef_40 P k)) ((q : ℝ) • _) ≤ _
      have := matrix_linear_exists_lem_320 (det_mem_lem_34 i).1 x (combinatoricsGraphDef_40 P k) (combinatoricsGraphDef_40 P k)
      have a := core_arithmetic_eq_lem_14088 t (B.mvpoly_poly_eq_lem k) (B.mvpoly_poly_eq_lem k)
      rw [show artin_galois_iff_lem_86 l *ᵥ x = x from e] at this
      exact ⟨smul_sub (q : ℝ) _ (combinatoricsGraphDef_40 P k) ▸ sub_mem (matrix_linear_mem_lem_1806 deriv_norm_integral_le_lem_2 (matrix_linear_exists_lem_610 k)) (matrix_linear_mem_lem_1932 ⟨q, rfl⟩ (matrix_linear_exists_lem_610 k)), (matrix_linear_le_lem_2160 _ _).trans_le
        ((artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t q.cast_nonneg ((Nat.cast_le.2 witt_subspace_eq_lem_336).trans (witt_subspace_le_of_fin_place_ideal_lem_2 o.IsCoreArithmeticEqPred2 c))) ((C.tensor_liouville_eq_lem_36 _ _).trans
          (by linarith [core_arithmetic_eq_lem_14088 t a a] : _ ≤ ((W : ℝ) ^ (c + 1)) ^ (1 + 1 + 1))) (C.complex_analytic_le_lem_20 _)).trans (computable_le_lem_16 t (by omega)))⟩
    exacts [⟨matrix_linear_exists_lem_448 (linear_recurrence_eq_lem_486.1 j).1 (matrix_linear_exists_lem_610 k), ((C.mvpoly_poly_lin_indep_le_lem _ _).trans (artin_galois_le_lem_212 t (linear_recurrence_eq_lem_486.1 j).2.1 (B.mvpoly_poly_eq_lem k) (C.complex_analytic_le_lem_20 _))).trans (computable_le_lem_16 t (by omega))⟩,
      ⟨(polynomial_rings_eq_lem_3516 j k).1, (polynomial_rings_eq_lem_3516 j k).2.trans (computable_le_lem_16 t (by omega))⟩])
  refine ⟨_, Set.range_subset_iff.2 fun j => ⟨(v1 j).1, pow_mul (W : ℝ) _ _ ▸ (v1 j).2.1⟩, Set.forall_mem_range.2 fun j => ⟨sub_eq_zero.1
    ((smul_eq_zero_iff_right (Nat.cast_ne_zero.2 q0.ne' : (q : ℝ) ≠ 0)).1 ((v1 j).2.2 none)), Set.forall_mem_range.2 fun k =>
    (span_le (p := LinearMap.ker (PureShimura.N.A.ad (v j)))).2 (Set.range_subset_iff.2 fun i => sum_eq_lem_62 ((v1 j).2.2 (some (.inl i))))
      (linear_recurrence_eq_lem_486.2.1 _ fun i => (v1 k).2.2 (some (.inr i)))⟩, v2 x ?_⟩
  rintro (_ | j | j)
  · exact smul_eq_zero_of_right (q : ℝ) (sub_eq_zero.2 e)
  · refine (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 n0.ne' : (N : ℝ) ≠ 0)).1 ((lie_smul _ (u j) x).symm.trans ?_)
    rw [hx, lie_sum]
    exact Finset.sum_eq_zero fun i _ => (lie_smul _ _ _).trans (smul_eq_zero_of_right _ (sum_eq_lem_62 ((linear_recurrence_eq_lem_486.1 j).2.2 i)))
  exact sum_eq_lem_62 (matrixDef_332 _ (submodule_iff_lem_144 (mvpoly_poly_eq_lem_1986 j)))

end PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
