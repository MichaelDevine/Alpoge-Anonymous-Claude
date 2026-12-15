import Proofs.ArtinGalois.UniformBoundsArtinGaloisEq
import Proofs.MatrixLinear.MatrixLinearNs786PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs1394
open IntermediateField GT ArtinGaloisNs3042 Submodule Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844 (matrix_linear_eq_zero_lem_638 matrix_linear_mem_lem_1402 matrix_linear_mem_lem_1366 sum_mem_lem_1288 abs_prod_exists_lem matrix_linear_mem_lem_840)
open UniformBounds.MatrixLinearNs786 (polynomial_rings_eq_lem_3886 matrix_linear_exists_lem matrix_linear_iff_lem_1124 matrix_det_eq_lem_374 coreArithmeticDef_2492 submodule_le_lem_54 zmodZmodDef nz polynomial_rings_eq_lem_4406 matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986)
open DynamicalSetting (ArtinGaloisStruct462)
section
variable {K : Type} [Field K] {W : ValuationSubring K}
theorem artin_galois_eq_zero_lem_558 {a : K} (m : a ∈ W) (m' : a⁻¹ ∈ W) : matrixLinearDef_666 W a⁻¹ = (matrixLinearDef_666 W a)⁻¹ := by
  by_cases z : a = 0
  · rw [z, inv_zero, matrix_linear_eq_zero_lem_638, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (by rw [← matrix_linear_mem_lem_1366 m m', mul_inv_cancel₀ z, matrix_linear_mem_lem_1402])
theorem artin_galois_mem_lem_1246 {a b : K} (matrix_eq_lem_2602 : a ∈ W) (m : b ∈ W) (m' : b⁻¹ ∈ W) : matrixLinearDef_666 W (a / b) = matrixLinearDef_666 W a / matrixLinearDef_666 W b := by
  rw [div_eq_mul_inv, matrix_linear_mem_lem_1366 matrix_eq_lem_2602 m', artin_galois_eq_zero_lem_558 m m', div_eq_mul_inv]
theorem matrix_det_prod_mem_lem {a b : K} (matrix_eq_lem_2602 : a ∈ W) (m' : b⁻¹ ∈ W) : a / b ∈ W := by
  rw [div_eq_mul_inv]; exact mul_mem matrix_eq_lem_2602 m'
theorem matrix_det_prod_eq_lem_12 {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → PolynomialRingsNs1156 W → PolynomialRingsNs1156 W}
    (hD : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (matrixLinearDef_666 W a) = matrixLinearDef_666 W (D i a)) {l : ℕ} {e : Fin l → K} {h : κ → K} (polynomial_rings_mem_lem_312 : ∀ j, e j ∈ W)
    (log_height_discr_finrank_exists_lem : ∀ c, h c ∈ W) (polynomial_rings_eq_lem : (∏ c, h c)⁻¹ ∈ W) (finrankDef_12 : (Matrix.of fun a c => D a (h c)).det ∈ W) (m : ℕ) :
    matrixLinearDef_666 W ((∏ j, e j) * ((Matrix.of fun a c => D a (h c)).det / ∏ c, h c) ^ m) =
      (∏ j, matrixLinearDef_666 W (e j)) * ((Matrix.of fun a c => D' a (matrixLinearDef_666 W (h c))).det / ∏ c, matrixLinearDef_666 W (h c)) ^ m := by
  have q := matrix_det_prod_mem_lem finrankDef_12 polynomial_rings_eq_lem
  have e1 : (Matrix.of fun a c => D a (h c)).map (matrixLinearDef_666 W) = Matrix.of fun a c => D' a (matrixLinearDef_666 W (h c)) :=
    Matrix.ext fun a c => (hD a _ (log_height_discr_finrank_exists_lem c)).2.symm
  rw [matrix_linear_mem_lem_1366 (prod_mem fun j _ => polynomial_rings_mem_lem_312 j) (pow_mem q m), sum_mem_lem_1288 q, artin_galois_mem_lem_1246 finrankDef_12 (prod_mem fun c _ => log_height_discr_finrank_exists_lem c) polynomial_rings_eq_lem, abs_prod_exists_lem _ polynomial_rings_mem_lem_312, abs_prod_exists_lem _ log_height_discr_finrank_exists_lem,
    matrix_det_eq_lem_374 (Matrix.of fun a c => D a (h c)) fun a c => (hD a _ (log_height_discr_finrank_exists_lem c)).1, e1]
end
theorem mvpoly_poly_mem_lem_292 {W : CoreArithmeticNs2910 ArtinGaloisStruct462} (hW : PolynomialRingsNs6 W) {K K' ι σ : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [PolynomialRingsNs1660 ArtinGaloisStruct462 K] [Field K'] [Algebra ArtinGaloisStruct462 K'] [PolynomialRingsNs1660 ArtinGaloisStruct462 K']
    [Algebra K K'] [IsScalarTower ArtinGaloisStruct462 K K'] [Finite ι] [Fintype σ] (x : ι → K') (u : K') {l : ℕ} (e : Fin l → K') (h : σ → K') (d : K')
    {P : MvPolynomial σ K} {γ : σ →₀ ℕ} {A B n : ℕ} (hγ : γ ∈ P.support)
    (m : u ^ A * (∏ j, e j) ^ B * (MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a)) ∈ coreArithmeticDef_62 K x ^ A) :
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], ∃ Q : MvPolynomial σ (PolynomialRingsNs1156 (W K p)), γ ∈ Q.support ∧ Q.totalDegree < p ∧
      matrixLinearDef_666 (W K' p) u ^ A * (∏ j, matrixLinearDef_666 (W K' p) (e j)) ^ B * (matrixLinearDef_666 (W K' p) u ^ n * MvPolynomial.aeval (matrixLinearDef_666 (W K' p) ∘ h) Q /
        (matrixLinearDef_666 (W K' p) d * ∏ a, matrixLinearDef_666 (W K' p) (h a) ^ γ a)) ∈ coreArithmeticDef_62 (PolynomialRingsNs1156 (W K p)) (matrixLinearDef_666 (W K' p) ∘ x) ^ A := by
  have eq : MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a) = u ^ n * MvPolynomial.aeval h P / (d * ∏ a, h a ^ γ a) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [eq] at m
  filter_upwards [(eventually_gt_atTop P.totalDegree).filter_mono (inf_le_left : CombinatoricsGraphNs812 ≤ atTop), matrix_linear_eq_lem_4104 hW K x A,
    nz hW (MvPolynomial.mem_support_iff.1 hγ), (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s),
    eventually_all.2 fun i => hW.mem K' (h i), eventually_all.2 fun i => hW.mem K' (e i), hW.mem K' d, hW.mem K' u,
    hW.mem K' (MvPolynomial.aeval h P), hW.mem K' (d * ∏ a, h a ^ γ a)⁻¹] with p a b c f g polynomial_rings_mem_lem_312 finrankDef_12 mu matrix_linear_mem_lem_2048 polynomial_rings_eq_lem _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := zmodZmodDef (W' := W K' p) P f' (x := h) g
  have sub : Q.support ⊆ P.support := fun s hs => MvPolynomial.mem_support_iff.2 fun z =>
    MvPolynomial.mem_support_iff.1 hs (by rw [witt_subspace_eq_lem_336, z, matrix_linear_eq_zero_lem_638])
  have dg : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) sub
  refine ⟨Q, MvPolynomial.mem_support_iff.2 fun z => c ((witt_subspace_eq_lem_336 γ).symm.trans z), dg.trans_lt a, ?_⟩
  have core_arithmetic_eq_lem_15772 : ∏ j, e j ∈ W K' p := prod_mem fun j _ => polynomial_rings_mem_lem_312 j
  have coreArithmeticDef_2596 : ∏ a, h a ^ γ a ∈ W K' p := prod_mem fun a _ => pow_mem (g a) _
  have coreArithmeticDef_776 : matrixLinearDef_666 (W K' p) (∏ a, h a ^ γ a) = ∏ a, matrixLinearDef_666 (W K' p) (h a) ^ γ a := by
    rw [abs_prod_exists_lem _ fun a => pow_mem (g a) (γ a)]
    exact Finset.prod_congr rfl fun a _ => sum_mem_lem_1288 (g a) _
  have := coreArithmeticDef_2492 (W := W K p) (W' := W K' p) m
  rw [b, matrix_linear_mem_lem_1366 (mul_mem (pow_mem mu A) (pow_mem core_arithmetic_eq_lem_15772 B)) (matrix_det_prod_mem_lem (mul_mem (pow_mem mu n) matrix_linear_mem_lem_2048) polynomial_rings_eq_lem), matrix_linear_mem_lem_1366 (pow_mem mu A) (pow_mem core_arithmetic_eq_lem_15772 B),
    artin_galois_mem_lem_1246 (mul_mem (pow_mem mu n) matrix_linear_mem_lem_2048) (mul_mem finrankDef_12 coreArithmeticDef_2596) polynomial_rings_eq_lem, matrix_linear_mem_lem_1366 (pow_mem mu n) matrix_linear_mem_lem_2048, matrix_linear_mem_lem_1366 finrankDef_12 coreArithmeticDef_2596, coreArithmeticDef_776, ← core_arithmetic_exists_lem_182, sum_mem_lem_1288 core_arithmetic_eq_lem_15772 B, abs_prod_exists_lem _ polynomial_rings_mem_lem_312] at this
  simp only [sum_mem_lem_1288 mu] at this
  exact this
theorem artin_galois_eq_lem_6522 (matrix_linear_eq_lem_9938 : UniformBounds.IsArtinGaloisEqPred298) (polynomial_rings_eq_lem_2574 : UniformBounds.IsPolynomialRingsExistsPred424) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (rel : UniformBounds.MvpolyPolyStruct108) : UniformBounds.IsSubmoduleExistsPred22 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_step_hyp_61992 ht hD _ _ W hW m hm n s hs hk hg
  have hR : ArtinGaloisNs ArtinGaloisStruct462 R := ArtinGaloisNs.trans h_step_hyp_61992 hD.fg
  haveI := polynomial_rings_eq_lem_3886 h_step_hyp_61992
  haveI := polynomial_rings_eq_lem_3886 hR
  obtain ⟨M, b, l, N, c, x, X, e, h, θ, ⟨a1, a2, a3⟩, top, core_arithmetic_exists_lem_50, c0, hθ, hl⟩ := polynomial_rings_eq_lem_2574 Ω R hD.fg κ y D hD m hm n s hs hk hg
  obtain ⟨a, ha⟩ : ∃ a, a = l + 2 + N := ⟨_, rfl⟩
  refine ⟨M, a, c, x, θ, a1, top, core_arithmetic_exists_lem_50, by omega, c0, hθ, fun q d d0 K hK => ?_⟩
  choose MatrixLinearNs766 h_eq_hyp_3142 h_step_hyp_12612 o s0 matrixLinearDef_1608 matrix_linear_le_lem_1054 using a2
  choose P γ A B hγ hP using fun i => hl i (d / X i ^ (m * (c * a + 1) * q)) (div_ne_zero d0 (pow_ne_zero _ (MatrixLinearNs766 i)))
  obtain ⟨D₀, h₀⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 Ω h_step_hyp_61992 τ t ht).1.exists
  obtain ⟨D', h'⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 R hR (τ ⊕ κ) _ (artin_galois_prop_lem_1352 ht hD.tb)).1.exists
  have coreArithmeticDef_430 : ∀ i a, D' (.inr i) a = D i a := (rel ArtinGaloisStruct462 Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have f1 : (coreArithmeticDef_62 Ω (X ^ (l + 2))).FG := artin_galois_eq_lem_3712 _
  have f2 : (span Ω {θ ^ a} * coreArithmeticDef_62 Ω s).FG := (fg_span_singleton _).mul (artin_galois_eq_lem_3712 _)
  have le : CombinatoricsGraphNs812 ≤ atTop := inf_le_left
  unfold ArtinGaloisNs1516 PolynomialRingsNs1928
  filter_upwards [eventually_all.2 fun i => mvpoly_poly_mem_lem_292 hW x (X i) (e i) (h i) d (hγ i) (hP i), (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 Ω).1, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996.prime_eventually_lem_2,
    (matrix_linear_eq_lem_8648 W hW Ω R).2 τ t D₀ (matrix_linear_exists_lem h₀), (matrix_linear_eq_lem_8648 W hW R R).2 _ _ D' (matrix_linear_exists_lem h'),
    (eventually_gt_atTop (m * (c * a + 1) * (m * q) + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_gt_atTop (m * (c * a + 1) * B i + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_ge_atTop (A i + m * (c * a + 1) * q)).filter_mono le,
    eventually_all.2 fun i => hW.mem R (x i), eventually_all.2 fun i => hW.mem R (s i), eventually_all.2 fun i => hW.mem R (s i)⁻¹,
    eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (e i j), eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (h i j),
    eventually_all.2 fun i => hW.mem R (∏ c, h i c)⁻¹, eventually_all.2 fun i => hW.mem R (Matrix.of fun a c => D a (h i c)).det,
    hW.mem R θ, hW.mem R d, nz hW d0, eventually_all.2 fun i => nz hW (MatrixLinearNs766 i), eventually_all.2 fun i => nz hW (s0 i),
    matrix_linear_eq_lem_4104 hW Ω x (l + 2 + N), mvpoly_poly_eq_lem_1986 hW f1 x N, matrix_linear_eq_lem_4104 hW Ω (X ^ (l + 2)) 1, matrix_linear_eq_lem_4104 hW Ω s c, mvpoly_poly_eq_lem_1986 hW f2 x a,
    mvpoly_poly_eq_lem_1986 hW (fg_span_singleton (R := Ω) (θ ^ a)) s 1, polynomial_rings_eq_lem_4406 hW Ω (θ ^ a)]
    with p hI matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 pp linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 matrix_linear_mem_of_mvpoly_poly_lem_134 h_step_hyp_22474 core_arithmetic_exists_lem_672 IsMatrixLinearLePred76 ms h_step_hyp_35058 polynomial_rings_mem_lem_312 log_height_discr_finrank_exists_lem h_step_hyp_55484 matrix_det_eq_lem_248 h_step_hyp_56342 coreArithmeticDef_1244 d1 PolynomialRingsNs1846 s1 c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 matrix_linear_prop_lem_1382 _ C j J hC hp matrix_eq_zero_lem_168
  obtain ⟨⟨_⟩, _, _⟩ := matrix_linear_le_lem_2040
  obtain ⟨⟨_⟩, -⟩ := polynomial_rings_le_lem_1078
  obtain ⟨E₀, f₀, -⟩ := linear_recurrence_eq_lem_486
  obtain ⟨E, f, hE⟩ := linear_recurrence_eq_lem_500
  haveI : IsScalarTower (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996.val_iff_lem_400 _ c
    rw [← matrix_linear_mem_lem_840, ← matrix_linear_mem_lem_840, ← matrix_linear_mem_lem_840, ← IsScalarTower.algebraMap_apply]
  have complexAnalyticDef_58 : matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) ∘ matrixLinearDef_666 (W Ω p) ∘ t) (matrixLinearDef_666 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact matrix_linear_mem_lem_840 _
    · rfl
  rw [complexAnalyticDef_58] at f hC
  have hDE : ∀ i, ∀ g ∈ W R p, D i g ∈ W R p ∧ E (.inr i) (matrixLinearDef_666 (W R p) g) = matrixLinearDef_666 (W R p) (D i g) := fun i g m => by
    have := hE (.inr i) g m
    rw [coreArithmeticDef_430] at this
    exact this
  have mvpolyPolyProdDef_8 : ∀ i, X i ∈ W R p := fun i => by
    obtain ⟨k, hk⟩ := h_eq_hyp_3142 i
    rw [← hk]
    exact IsMatrixLinearLePred76 k
  have rr : ∀ g ∈ range x, matrixLinearDef_666 (W R p) g ∈ range (matrixLinearDef_666 (W R p) ∘ x) := fun g ⟨k, hk⟩ => ⟨k, congrArg (matrixLinearDef_666 (W R p)) hk⟩
  have zmodDef_180 : matrixLinearDef_666 (W R p) ∘ (X ^ (l + 2)) = (matrixLinearDef_666 (W R p) ∘ X) ^ (l + 2) := funext fun i => sum_mem_lem_1288 (mvpolyPolyProdDef_8 i) _
  have h_eq_hyp_6766 : IsPolynomialRingsExistsPred102 (W Ω p) (W R p) (coreArithmeticDef_62 Ω (X ^ (l + 2))) = coreArithmeticDef_62 (PolynomialRingsNs1156 (W Ω p)) ((matrixLinearDef_666 (W R p) ∘ X) ^ (l + 2)) := by
    rw [← zmodDef_180, ← pow_one (coreArithmeticDef_62 Ω (X ^ (l + 2))), matrix_linear_eq_lem_12938, pow_one]
  have h_step_hyp_6756 : IsPolynomialRingsExistsPred102 (W Ω p) (W R p) (span Ω {θ ^ a} * coreArithmeticDef_62 Ω s) = span (PolynomialRingsNs1156 (W Ω p)) {matrixLinearDef_666 (W R p) θ ^ a} * coreArithmeticDef_62 (PolynomialRingsNs1156 (W Ω p)) (matrixLinearDef_666 (W R p) ∘ s) := by
    rw [← pow_one (coreArithmeticDef_62 Ω s), polynomial_rings_prop_lem_1164, pow_one, matrix_linear_prop_lem_1382, sum_mem_lem_1288 h_step_hyp_56342]
  have tensorLiouvilleDef_108 : IsMatrixDetProdExistsPred2 (k := PolynomialRingsNs1156 (W Ω p)) (matrixLinearDef_666 (W R p) ∘ y) (E <| .inr ·) (matrixLinearDef_666 (W R p) ∘ x) m (matrixLinearDef_666 (W R p) ∘ s) (matrixLinearDef_666 (W R p) ∘ X)
      (fun i => matrixLinearDef_666 (W R p) ∘ e i) (fun i => matrixLinearDef_666 (W R p) ∘ h i) N := by
    refine ⟨?_, fun i => ⟨PolynomialRingsNs1846 i, rr _ (h_eq_hyp_3142 i), fun j => ?_, o i, s1 i, fun j => ?_, ?_⟩, ?_⟩
    · have := image_mono (f := matrixLinearDef_666 (W R p)) a1
      rwa [image_insert_eq, matrix_linear_mem_lem_1402, ← range_comp, ← range_comp] at this
    · have := rr _ (h_step_hyp_12612 i j)
      rw [matrix_linear_mem_lem_1366 (mvpolyPolyProdDef_8 i) (polynomial_rings_mem_lem_312 i j)] at this
      exact this
    · have := rr _ (matrixLinearDef_1608 i j)
      rw [artin_galois_mem_lem_1246 (mul_mem (mvpolyPolyProdDef_8 i) (ms j)) (ms _) (h_step_hyp_35058 _), matrix_linear_mem_lem_1366 (mvpolyPolyProdDef_8 i) (ms j)] at this
      exact this
    · exact (congrArg (matrixLinearDef_666 (W R p)) (matrix_linear_le_lem_1054 i)).trans (matrix_det_prod_eq_lem_12 (D := (D ·)) (D' := (E <| .inr ·)) hDE (polynomial_rings_mem_lem_312 i) (log_height_discr_finrank_exists_lem i) (h_step_hyp_55484 i) (matrix_det_eq_lem_248 i) m)
    · have := submodule_le_lem_54 (W Ω p) (W R p) a3
      rwa [c1, c2, h_eq_hyp_6766] at this
  have h_step_hyp_27092 : ∀ i, matrixLinearDef_666 (W R p) θ * (matrixLinearDef_666 (W R p) ∘ x) i ∈ coreArithmeticDef_62 (PolynomialRingsNs1156 (W Ω p)) (matrixLinearDef_666 (W R p) ∘ s) ^ c := fun i => by
    have := coreArithmeticDef_2492 (W := W Ω p) (W' := W R p) (hθ i)
    rw [combinatoricsGraphDef_634, matrix_linear_mem_lem_1366 h_step_hyp_56342 (IsMatrixLinearLePred76 i)] at this
    exact this
  have hj : m * q < j := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right (matrix_linear_mem_of_mvpoly_poly_lem_134.trans_eq hp))
  have hq : m * q ≤ a * j := hj.le.trans (Nat.le_mul_of_pos_left j (by omega))
  have hB : ∀ i, B i ≤ j := fun i => (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right ((h_step_hyp_22474 i).trans_eq hp))).le
  beta_reduce
  rw [combinatoricsGraphDef_290, h_step_hyp_6756]
  refine matrix_linear_iff_lem_1124 (matrix_linear_eq_lem_9938 p (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M n b l N _ _ _ _ _ (matrixLinearDef_666 _ θ) (matrixLinearDef_666 _ d) m c a q j J
    tensorLiouvilleDef_108 h_step_hyp_27092 d1 hm ha hp matrix_eq_zero_lem_168 hq fun i => ?_) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  · obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := hI i
    exact ⟨Q, γ i, A i, B i, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, hB i, core_arithmetic_exists_lem_672 i, matrix_linear_ne_zero_lem_334⟩
  · rw [← sum_mem_lem_1288 h_step_hyp_56342, ← matrix_linear_mem_lem_1366 (pow_mem h_step_hyp_56342 _) coreArithmeticDef_1244]
    exact coreArithmeticDef_2492 hK
end UniformBounds.ArtinGaloisNs1394
