import Proofs.MatrixLinear.UMatrixLinearDvd
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
local instance (priority := 500) PureShimuraBounds.CoreArithmeticNs3752.val_fld_3958 {Sₜ h_step_hyp_20562} {h_step_hyp_7032 : Type} {h_step_hyp_61862 : h_step_hyp_7032 → ℝ} {n : h_step_hyp_7032 → ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => delta% PureShimura.CoreArithmeticNs3740.U.e2 (n h_step_hyp_11930)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => PureShimura.CoreArithmeticNs3740.U.e2 (n h_step_hyp_11930)) h_step_hyp_20562 := h_step_hyp_44006
local instance (priority := 500) PureShimuraBounds.CoreArithmeticNs3752.val_fld_710 {Sₜ h_step_hyp_20562} {h_step_hyp_7032 : Type} {h_step_hyp_61862 : h_step_hyp_7032 → ℝ} {n : h_step_hyp_7032 → ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => delta% PureShimura.CoreArithmeticNs3740.U.matrix_linear_eq_lem_9940 (n h_step_hyp_11930)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => PureShimura.CoreArithmeticNs3740.U.matrix_linear_eq_lem_9940 (n h_step_hyp_11930)) h_step_hyp_20562 := h_step_hyp_44006
local instance (priority := 500) PureShimuraBounds.CoreArithmeticNs3752.val_fld_6050 {Sₜ h_step_hyp_20562} {h_step_hyp_7032 : Type} {h_step_hyp_61862 : h_step_hyp_7032 → ℝ} {n : h_step_hyp_7032 → ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => delta% PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 (n h_step_hyp_11930)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 (n h_step_hyp_11930)) h_step_hyp_20562 := h_step_hyp_44006
local instance PureShimuraBounds.CoreArithmeticNs3752.val_fld_1624 {Sₜ h_step_hyp_20562} {n : ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (delta% PureShimura.CoreArithmeticNs3740.U.e2 n)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (PureShimura.CoreArithmeticNs3740.U.e2 n)) h_step_hyp_20562 := h_step_hyp_44006
local instance PureShimuraBounds.CoreArithmeticNs3752.val_fld_76 {Sₜ h_step_hyp_20562} {n : ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (delta% PureShimura.CoreArithmeticNs3740.U.matrix_linear_eq_lem_9940 n)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (PureShimura.CoreArithmeticNs3740.U.matrix_linear_eq_lem_9940 n)) h_step_hyp_20562 := h_step_hyp_44006
local instance PureShimuraBounds.CoreArithmeticNs3752.val_fld_4438 {Sₜ h_step_hyp_20562} {n : ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (delta% PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 n)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 n)) h_step_hyp_20562 := h_step_hyp_44006
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix PureShimura.L
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint IsPolynomialRingsNeZeroPred)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 CoreArithmeticNs2402 Dual CoreArithmeticNs632 MatrixLinearNs466 matrixLinearDef_1292 submodule_iff_lem_102 tensor_liouville_eventually_of_submodule_lem submodule_le_lem_34 tensor_liouville_mem_lem_48 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836 CombinatoricsGraphNs324 ideal_eq_lem_78 artin_galois_exists_of_prod_lem)
open scoped N.CoreArithmeticNs3758
open N.A (IsSubmoduleLePred18 MatrixLinearNs442 ev submodule_matrix_mem_lem_30 CoreArithmeticNs100 CoreArithmeticNs1322 MatrixLinearNs1204 PolynomialRingsNs748)
open Module (finrank)
variable {n : ℕ} {D : PolynomialRingsNs280} {x u E w h : IsPolynomialRingsEqPred490 D.n ℝ} {P : matrixLinearDef_768 D.n} {T : ℝ} {S : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)}
theorem matrix_linear_exists_lem_30 : MatrixLinearNs1898 := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + matrix_linear_eq_lem_9940 n) + 1 + 1 := ⟨_, rfl⟩
  try have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq hδ
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g polynomial_rings_iff_lem_218 => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := log_exists_lem_38 g
  have M := (card_prod_eq_lem_8 D).convexMeasureDef_606 x B.1
  have C := Z.C
  have t := B.2.1
  have matrixLinearDef_936 := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.CoreArithmeticNs3758.IsMvpolyPolyCoeffNeZeroPred (D := D)
  obtain ⟨_, e, b, -, O, F, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (card_prod_eq_lem_8 D).matrixDef_10 r Z.F Z.D
    (fun b => submodule_eq_lem_358 (P := P) a b ▸ fun φ _ m => submodule_iff_lem_144 (matrix_linear_iff_lem_1258.1 m φ)) B.1
  obtain ⟨st, combinatoricsGraphDef_88⟩ := polynomial_rings_eq_lem_3516 Finset.univ (by simp)
  have R := O.det_eq_lem_342 M F Finset.univ
  have IsSumEqZeroPred24 := F.IsSumEqZeroPred24 Finset.univ
  have e1 : ∑ i, e i ∈ CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a 1 := sum_mem fun i _ => submodule_le_lem_34 (mvpoly_poly_eq_lem_1986 i).1 (mvpoly_poly_eq_lem_1986 i).2.2.1
  replace polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_4406.1
  rw [Finset.sum_add_distrib, ← map_sum] at polynomial_rings_eq_lem_4406
  generalize ∑ i, e i = E, N.A.MatrixLinearNs718.submoduleAbsDef e (polynomial_rings_eq_lem_48 D x ∘ e) Finset.univ = w at R IsSumEqZeroPred24 st combinatoricsGraphDef_88 e1 polynomial_rings_eq_lem_4406
  have linear_recurrence_eq_lem_476 : ∀ j, polynomial_rings_eq_lem_48 D x (κ j) = -κ j := fun j => matrix_linear_iff_lem_396.1 (polynomial_rings_iff_lem_218.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.matrixLinearDef_1116 M (τ := τ) linear_recurrence_eq_lem_476 (fun j => by
    have := (polynomial_rings_iff_lem_218.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) polynomial_rings_iff_lem_218.matrix_linear_eq_lem_5210
  rw [← polynomial_rings_iff_lem_218.sum] at f1 f2
  have key : ∀ g, N.MatrixLinearNs34 D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.matrix_linear_eq_of_mvpoly_poly_lem_8 C Z.F Z.D ?_ e1 (Z.polynomial_rings_eq_lem_776 matrixLinearDef_936 ?_) polynomial_rings_eq_lem_4406
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.nat_deg_exists_lem_2 (by rw [← mulVec_smul, ← (f1 j).1, matrix_linear_eq_lem_9224 u, q]) (polynomial_rings_iff_lem_218.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [matrix_linear_eq_lem_9224 u, q, mulVec_zero, mulVec_sub, mulVec_add, ← matrix_linear_eq_lem_11328 u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, polynomial_rings_eq_lem_48 D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact matrix_linear_iff_lem_1210.1 p
  have abs_ne_zero_lem_140 : polynomial_rings_eq_lem_48 D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, linear_recurrence_eq_lem_476, Finset.sum_neg_distrib]
  have e2 : E - polynomial_rings_eq_lem_48 D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have convexMeasureDef_642 := (R.convexMeasureDef_642 M (submodule_matrix_mem_lem_30.2 R.top)).2
    have l1 := congrArg (polynomial_rings_eq_lem_48 D x) convexMeasureDef_642
    have sqrtNormIntegralDef := sq _ abs_ne_zero_lem_140
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, convexMeasureDef_642, l1] at sqrtNormIntegralDef
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • sqrtNormIntegralDef
  have G := gen Z B l R IsSumEqZeroPred24 st combinatoricsGraphDef_88
  have submoduleDef_184 : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [submodule_matrix_mem_lem_30, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, norm_sum_eq_lem_28⟩ := lin_indep_submodule_exists_lem_2 B.1 l t ((N.A.matrix_linear_ne_zero_lem_104 M R IsSumEqZeroPred24).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (submodule_matrix_mem_lem_30.2 R.top))
  rw [← hδ] at norm_sum_eq_lem_28
  have matrixDef_400 := (matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 B.1)).trans (matrix_linear_le_lem_1394 l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, card_iff_lem_18 (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (artin_galois_le_lem_212 t t2 (artin_galois_le_lem_212 t (norm_sum_eq_lem_28 j) matrixDef_400 (C.complex_analytic_le_lem_20 _)) (mul_nonneg (C.complex_analytic_le_lem_20 _) (C.complex_analytic_le_lem_20 _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have artinGaloisDef_94 : ∀ j, 𝐐[D, x] (card_iff_lem_18 (ν j)) (card_iff_lem_18 (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := core_arithmetic_eq_lem_14088 t (i := 2 * δ + 3 * n + 8) ((norm_sum_eq_lem_28 j).trans (computable_le_lem_16 t (by omega))) ((artin_galois_le_lem_212 t (artin_galois_le_lem_212 t t2 (combinatorics_graph_le_lem_3122 t p.le le_rfl) (sq_nonneg _))
      ((R.polynomial_rings_eq_lem_5644 M).trans matrixDef_400) (C.complex_analytic_le_lem_20 _)).trans (computable_le_lem_16 t (by omega)))
    have := C.core_arithmetic_eq_lem_16788 (card_iff_lem_18 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, matrix_linear_le_lem_2160, mul_pow, neg_sq] at this
    linarith [core_arithmetic_eq_lem_14088 t d d]
  refine ⟨fun j => (Z.nat_deg_exists_lem_2 (f1 j).1 (polynomial_rings_iff_lem_218.pos j).1).2 fun z => (polynomial_rings_iff_lem_218.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨matrix_linear_le_of_mvpoly_poly_lem_2 B.1 R Z.F Z.D st li fun j => (N.A.matrix_linear_ne_zero_lem_42 M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 B.1)).2 abs_ne_zero_lem_140⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using polynomial_rings_iff_lem_218.IsConvexMeasureLtPred44 1, fun v => (submoduleDef_184 v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (matrix_linear_eq_zero_lem_976 _ _).trans_le ((artinGaloisDef_94 j).trans (computable_le_lem_16 t (by omega)))⟩, fun α s0 u core_arithmetic_eq_lem_20322 ⟨q, q0, witt_subspace_eq_lem_336, d⟩ wittMvpolyPolyDef_84 u4 => ?_⟩
  · rw [← sq _ (linear_recurrence_eq_lem_476 j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨card_iff_lem_18 ⁻¹' S, fun v m => (matrix_linear_eq_zero_lem_976 _ _).trans_le ((s1 _ m).2.trans (computable_le_lem_16 t (by omega))), (N.A.matrix_linear_eq_zero_lem_1324 IsSumEqZeroPred24 μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := card_iff_lem_18) fun v m => (s1 v m).1]
  · have linear_recurrence_eq_lem_486 := (submoduleDef_184 E).1 (submodule_matrix_mem_lem_30.2 R.top)
    have linear_recurrence_eq_lem_500 := C.matrix_linear_eq_lem_7938 abs_ne_zero_lem_140 (linear_recurrence_eq_lem_486.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, neg_one_smul, lie_neg, neg_neg]
  replace wittMvpolyPolyDef_84 : artin_galois_iff_lem_86 α *ᵥ x = x := wittMvpolyPolyDef_84
  have a1 := key _ u.1 wittMvpolyPolyDef_84 u4
  have a2 : ∀ v, 𝐐[D, x] (v + artin_galois_iff_lem_86 α *ᵥ v) (v + artin_galois_iff_lem_86 α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := matrix_linear_exists_lem_320 u.1 x v v
    rw [wittMvpolyPolyDef_84] at this
    linarith [C.core_arithmetic_eq_lem_16788 v (artin_galois_iff_lem_86 α *ᵥ v)]
  have a3 : artin_galois_iff_lem_86 α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, matrix_linear_eq_lem_9224 u.1, ← matrix_linear_eq_lem_11328 u.1, wittMvpolyPolyDef_84, a1]
  have PolynomialRingsNs1206 : E ≠ 0 := fun z => (polynomial_rings_iff_lem_218.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have linear_recurrence_eq_lem_486 := (polynomial_rings_iff_lem_218.pos ⟨0, s0⟩).2.2.2
    have linear_recurrence_eq_lem_500 := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at linear_recurrence_eq_lem_500
    replace linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_500.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (polynomial_rings_iff_lem_218.matrix_linear_eq_lem_5210 ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at linear_recurrence_eq_lem_486
    rw [← sq _ (linear_recurrence_eq_lem_476 _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from linear_recurrence_eq_lem_486, ← linear_recurrence_eq_lem_500, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => PolynomialRingsNs1206 (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (submodule_matrix_mem_lem_30.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (matrix_linear_mem_lem_1932 (c := q) ⟨q, rfl⟩ (matrix_linear_mem_lem_484 (ν j))) (matrix_linear_mem_lem_1806 d (matrix_linear_mem_lem_484 (ν j)))
  replace hV : card_iff_lem_18 V = (q : ℝ) • (card_iff_lem_18 (ν j) + artin_galois_iff_lem_86 α *ᵥ card_iff_lem_18 (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : card_iff_lem_18 V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (submodule_matrix_mem_lem_30.2 (by
    rw [← mulVec_smul, ← submodule_matrix_mem_lem_30.1 (nm j), matrix_linear_eq_lem_9224 u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.matrix_linear_ne_zero_lem_42 M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = card_iff_lem_18 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show card_iff_lem_18 V - _ = (q : ℝ) • (z + artin_galois_iff_lem_86 α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, matrix_linear_le_lem_2160]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.complex_analytic_le_lem_20 x)) (sq_nonneg (q : ℝ))])
  refine ⟨matrix_linear_le_of_mvpoly_poly_lem_2 B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 PolynomialRingsNs1206
    ((congrArg card_iff_lem_18 z).trans (map_zero (matrixLinearDef_154 _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show artin_galois_iff_lem_86 α *ᵥ card_iff_lem_18 V = card_iff_lem_18 V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← card_exists_lem_12, core_arithmetic_eq_lem_20322, show artin_galois_iff_lem_86 1 = 1 from matrix_eq_lem_870, one_mulVec, add_comm]
  have matrix_linear_le_lem_1238 : card_iff_lem_18 V ∈ CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.matrix_linear_eq_lem_14030 M R IsSumEqZeroPred24).2 0 z).1
    ((N.A.matrix_linear_iff_lem_746 M R IsSumEqZeroPred24).2 (st z k)) _ (N.A.submodule_ne_zero_lem_22 (by norm_num) (submodule_matrix_mem_lem_30.1 v1)))
  have primeSpectrumIdealPrimeDef_4 := deriv_norm_integral_le_lem_2 Z matrix_linear_le_lem_1238 fun i k => (Z.abelian_heights_eq_lem_3072 i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (card_iff_lem_18 V) (card_iff_lem_18 V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, matrix_linear_le_lem_2160]
    exact (artin_galois_le_lem_212 t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 witt_subspace_eq_lem_336) 2) ((a2 _).trans (artin_galois_le_lem_212 t (i := 2) (by linarith) (artinGaloisDef_94 j) (C.complex_analytic_le_lem_20 _)))
      (C.complex_analytic_le_lem_20 _)).trans (computable_le_lem_16 t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at primeSpectrumIdealPrimeDef_4
  refine le_trans ?_ (primeSpectrumIdealPrimeDef_4.trans v6)
  rw [matrix_linear_eq_zero_lem_976]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((matrix_linear_le_lem_368 ((card_prod_eq_lem_8 D).mem _ _ B.1)).complex_analytic_le_lem_20 _)
end PureShimura.CoreArithmeticNs3740.U
