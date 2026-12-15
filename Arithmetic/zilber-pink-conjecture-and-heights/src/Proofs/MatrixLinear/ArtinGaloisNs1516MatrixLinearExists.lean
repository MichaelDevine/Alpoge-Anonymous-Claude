import Proofs.MatrixLinear.ArtinGaloisNs1516Poly2
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.UMatrixLinearExistsPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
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
theorem matrix_linear_exists_lem_1356 (w : MatrixLinearNs1074) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 10) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun c => ∀ D W x, ConvexMeasureSitesNs2 n W D → MatrixLinearReductionNs D W x → ∃ P, MatrixLinearNs1958 D x P (W ^ (c + 1)) := by
  obtain ⟨c, w⟩ := combinatorics_graph_exists_lem_282 w n
  refine ⟨3 * c, fun D W x o h => ((w D W o.1 o.2.1 o.2.2.1).2 W x h).imp fun P s => s.mono ?_⟩
  have := o.IsCoreArithmeticEqPred2
  exact (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_self_nonneg (W : ℝ)] : _ ≤ (W : ℝ) ^ 3) c).trans
    ((pow_mul _ _ _).ge.trans (computable_le_lem_16 this (Nat.le_succ _)))
theorem matrix_linear_eq_zero_lem_1444 (w : MatrixLinearNs1074) (z : MatrixLinearNs180) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 11) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun c => ∀ D W x (S : Set _), ConvexMeasureSitesNs2 n W D → x ∈ D.X → S ⊆ PolynomialRingsNs1906 D x W →
    (∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → x ∈ span ℝ S → IsMultiplicativeSpectrumPoint D (W ^ c) x := by
  obtain ⟨c, w⟩ := matrix_linear_exists_lem_1356 w n
  obtain ⟨c1, matrix_linear_mem_lem_1776⟩ := matrix_linear_exists_lem_438 z n 1
  obtain ⟨c2, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_exists_lem_438 z n c1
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
theorem matrix_linear_exists_lem_1390 (w : MatrixLinearNs1074) (z : MatrixLinearNs180) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 11) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun c => ∀ D W x l, ConvexMeasureSitesNs2 n W D → IsMultiplicativeSpectrumPoint D W x → D.MatrixLinearNs62 D l → IsMatrixMatrixExistsPred24 W l → coreArithmeticDef_224 l x = x →
    ∃ S ⊆ PolynomialRingsNs1906 D x (W ^ c), (∀ a ∈ S, coreArithmeticDef_224 l a = a ∧ ∀ b ∈ S, ⁅a, b⁆ = 0) ∧ x ∈ span ℝ S := by
  obtain ⟨c, w⟩ := matrix_linear_exists_lem_1356 w n
  obtain ⟨c1, matrix_linear_mem_lem_1776⟩ := matrix_linear_exists_lem_438 z n 3
  obtain ⟨c2, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_exists_lem_438 z n (c1 + 4)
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
