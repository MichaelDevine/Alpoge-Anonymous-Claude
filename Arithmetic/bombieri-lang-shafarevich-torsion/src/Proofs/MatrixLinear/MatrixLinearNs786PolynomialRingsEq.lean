import Proofs.ArtinGalois.UniformBoundsPolynomialRingsNs1928
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.MatrixLinear.MatrixLinearNs2412MatrixLinear284
import Proofs.MatrixLinear.MatrixLinearNs534MatrixLinearEqPart4
import Proofs.ArtinGalois.MatrixLinearNs996PrimeEventually2

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs786
open IntermediateField GT ArtinGaloisNs3042 Submodule Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844 (matrixLinearDef_284 matrix_linear_eq_lem_8380 matrix_linear_eq_zero_lem_258 matrix_linear_eq_zero_lem_638 matrix_linear_mem_lem_1402 matrix_linear_mem_lem_1366 sum_mem_lem_1288 abs_sum_prod_mem_lem_14 abs_prod_exists_lem matrix_linear_iff_lem_860 matrix_linear_mem_lem_840 matrix_linear_iff_lem_712)
open DynamicalSetting (ArtinGaloisStruct462)
theorem polynomial_rings_eq_lem_3886 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (h : ArtinGaloisNs ArtinGaloisStruct462 K) : PolynomialRingsNs1660 ArtinGaloisStruct462 K :=
  { submoduleDef_248 ArtinGaloisStruct462 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem matrix_linear_exists_lem {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : ArtinGaloisNs1316 z D) : MatrixLinearNs718 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.sum_exists_lem_6⟩
theorem matrix_linear_iff_lem_1124 {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {p : ℕ} {y : κ → R} {C : R →+ R} {Θ witt_fld F : Submodule Ω R} (h : CombinatoricsGraphNs888 p y C Θ F)
    (l : Θ ≤ witt_fld) : CombinatoricsGraphNs888 p y C witt_fld F := fun a m => (h a m).imp fun _ q => ⟨l q.1, q.2⟩
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}
theorem matrix_det_eq_lem_374 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K) (h : ∀ i j, A i j ∈ W) : matrixLinearDef_666 W A.det = (A.map (matrixLinearDef_666 W)).det := by
  let B : Matrix n n W := .of fun i j => ⟨A i j, h i j⟩
  have e : A.det = (B.det : K) := (W.subtype.map_det B).symm
  rw [e, matrix_linear_eq_zero_lem_258, (matrixLinearDef_284 W).map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => (matrix_linear_eq_lem_8380 (h i j)).symm)
theorem matrix_linear_eq_lem_2290 {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → PolynomialRingsNs1156 W → PolynomialRingsNs1156 W} (h : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (matrixLinearDef_666 W a) = matrixLinearDef_666 W (D i a))
    {f : Option κ → K} (m : ∀ b, f b ∈ W) : matrixLinearDef_666 W (deriv_dvd_lem D f) = deriv_dvd_lem D' (matrixLinearDef_666 W ∘ f) := by
  rw [deriv_dvd_lem, deriv_dvd_lem, matrix_det_eq_lem_374]
  · refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    rcases a with _ | a
    · rfl
    · exact (h a _ (m b)).2.symm
  · rintro (_ | a) b
    · exact m b
    · exact (h a _ (m b)).1
variable [Algebra K K'] [ArtinGaloisNs2824 W W'] {U U' : Submodule K K'}
theorem coreArithmeticDef_2492 {g : K'} (h : g ∈ U) : matrixLinearDef_666 W' g ∈ IsPolynomialRingsExistsPred102 W W' U := subset_span (mem_image_of_mem _ h)
variable (W W') in
theorem submodule_le_lem_54 (h : U ≤ U') : IsPolynomialRingsExistsPred102 W W' U ≤ IsPolynomialRingsExistsPred102 W W' U' := span_mono (image_mono h)
theorem zmodZmodDef {σ : Type} (P : MvPolynomial σ K) (h : ∀ s, P.coeff s ∈ W) {x : σ → K'} (m : ∀ i, x i ∈ W') :
    ∃ Q : MvPolynomial σ (PolynomialRingsNs1156 W), (∀ s, Q.coeff s = matrixLinearDef_666 W (P.coeff s)) ∧ MvPolynomial.aeval (matrixLinearDef_666 W' ∘ x) Q = matrixLinearDef_666 W' (MvPolynomial.aeval x P) := by
  classical
  refine ⟨∑ s ∈ P.support, MvPolynomial.monomial s (matrixLinearDef_666 W (P.coeff s)), fun s => ?_, ?_⟩
  · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with e
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 e, matrix_linear_eq_zero_lem_638]
  · conv_rhs => rw [P.as_sum]
    have q : ∀ s : σ →₀ ℕ, (s.prod fun i k => x i ^ k) ∈ W' := fun s => prod_mem fun i _ => pow_mem (m i) _
    have r : ∀ s, algebraMap K K' (P.coeff s) ∈ W' := fun s => matrix_linear_iff_lem_712.2 (h s)
    simp only [map_sum, MvPolynomial.aeval_monomial]
    rw [abs_sum_prod_mem_lem_14 _ fun s => mul_mem (r s) (q s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [matrix_linear_mem_lem_1366 (r s) (q s), matrix_linear_mem_lem_840 (W := W), Finsupp.prod, Finsupp.prod, abs_prod_exists_lem _ fun i => pow_mem (m i) _]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (sum_mem_lem_1288 (m i) _).symm)
end
section
variable {W : CoreArithmeticNs2910 ArtinGaloisStruct462} (hW : PolynomialRingsNs6 W) {K K' ι : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [PolynomialRingsNs1660 ArtinGaloisStruct462 K]
include hW
theorem nz {a : K} (h : a ≠ 0) : ∀ᶠ p in CombinatoricsGraphNs812, matrixLinearDef_666 (W K p) a ≠ 0 := by
  filter_upwards [hW.mem K a, hW.mem K a⁻¹] with p m m' e
  exact ((matrix_linear_iff_lem_860 m).1 e).elim h fun n => n m'
variable [Field K'] [Algebra ArtinGaloisStruct462 K'] [PolynomialRingsNs1660 ArtinGaloisStruct462 K'] [Algebra K K'] [IsScalarTower ArtinGaloisStruct462 K K']
variable (K) in
theorem polynomial_rings_eq_lem_4406 (a : K') : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], IsPolynomialRingsExistsPred102 (W K p) (W K' p) (span K {a}) = span _ {matrixLinearDef_666 (W K' p) a} := by
  filter_upwards [(matrix_linear_eq_lem_7804 W hW K K').2.2.1 {a} (finite_singleton a)] with p h _
  rw [h.1, image_singleton]
variable [Finite ι]
variable (K) in
theorem matrix_linear_eq_lem_4104 (x : ι → K') (j : ℕ) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], IsPolynomialRingsExistsPred102 (W K p) (W K' p) (coreArithmeticDef_62 K x ^ j) = coreArithmeticDef_62 _ (matrixLinearDef_666 (W K' p) ∘ x) ^ j := by
  filter_upwards [MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996.matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW K (finite_range x) j] with p a _
  rw [coreArithmeticDef_62, coreArithmeticDef_62, range_comp, a]
theorem mvpoly_poly_eq_lem_1986 {U : Submodule K K'} (f : U.FG) (x : ι → K') (j : ℕ) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)],
    IsPolynomialRingsExistsPred102 (W K p) (W K' p) (U * coreArithmeticDef_62 K x ^ j) = IsPolynomialRingsExistsPred102 (W K p) (W K' p) U * coreArithmeticDef_62 _ (matrixLinearDef_666 (W K' p) ∘ x) ^ j := by
  filter_upwards [matrix_linear_eq_lem_4104 hW K x j, ((matrix_linear_eq_lem_7804 W hW K K').2.2.2 _ _ f ((artin_galois_eq_lem_3712 x).pow j)).1] with p a b _
  rw [b.1, a]
theorem matrix_linear_eq_of_mvpoly_poly_lem_274 {σ : Type} (x : ι → K') (I : σ → ι) {d d' : K'} {l n : ℕ} {P : MvPolynomial σ K} (m : d' ∈ coreArithmeticDef_62 K x ^ l) (P0 : P ≠ 0) (hP : P.IsHomogeneous n)
    (e : d * d' = MvPolynomial.aeval (x ∘ I) P) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], n < p ∧ ∃ d' ∈ coreArithmeticDef_62 (PolynomialRingsNs1156 (W K p)) (matrixLinearDef_666 (W K' p) ∘ x) ^ l,
      ∃ P ≠ (0 : MvPolynomial σ (PolynomialRingsNs1156 (W K p))), P.IsHomogeneous n ∧ matrixLinearDef_666 (W K' p) d * d' = MvPolynomial.aeval ((matrixLinearDef_666 (W K' p) ∘ x) ∘ I) P := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 P0
  filter_upwards [(eventually_gt_atTop n).filter_mono (inf_le_left : CombinatoricsGraphNs812 ≤ atTop), matrix_linear_eq_lem_4104 hW K x l, nz hW hs,
    (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s), eventually_all.2 fun i => hW.mem K' (x i), hW.mem K' d, hW.mem K' d'] with p a b c f g m1 log_sum_prod_exists_lem _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := zmodZmodDef (W' := W K' p) P f' (x := x ∘ I) fun i => g _
  refine ⟨a, matrixLinearDef_666 _ d', ?_, Q, MvPolynomial.ne_zero_iff.2 ⟨s, fun z => c ((witt_subspace_eq_lem_336 s).symm.trans z)⟩, fun s h => hP fun z => h (by rw [witt_subspace_eq_lem_336, z, matrix_linear_eq_zero_lem_638]), ?_⟩
  · rw [← b]; exact coreArithmeticDef_2492 m
  · rw [← matrix_linear_mem_lem_1366 m1 log_sum_prod_exists_lem, e, ← core_arithmetic_exists_lem_182]; rfl
end
theorem matrix_linear_eq_lem_1168 (key : UniformBounds.PolynomialRingsNs954) (deriv_eq_lem_426 : UniformBounds.IsMvpolyPolyExistsPred294) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (rel : UniformBounds.MvpolyPolyStruct108) : UniformBounds.IsSubmoduleCardNeZeroPred := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_61992 ht hD _ _ W hW M x θ e N l K finrankDef_12 m hm d hd d0 hK
  have hR : ArtinGaloisNs ArtinGaloisStruct462 R := ArtinGaloisNs.trans h_step_hyp_61992 hD.fg
  haveI := polynomial_rings_eq_lem_3886 h_step_hyp_61992
  haveI := polynomial_rings_eq_lem_3886 hR
  obtain ⟨D₀, h₀⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 Ω h_step_hyp_61992 τ t ht).1.exists
  obtain ⟨D', h'⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 R hR (τ ⊕ κ) _ (artin_galois_prop_lem_1352 ht hD.tb)).1.exists
  have coreArithmeticDef_430 : ∀ i a, D' (.inr i) a = D i a := (rel ArtinGaloisStruct462 Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have hI : ∀ I : Option κ → Fin M, ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)], matrixLinearDef_666 (W R p) (deriv_dvd_lem (D ·) (x ∘ I)) ≠ 0 → ∃ l', m * l + l' < p ∧
      ∃ d' ∈ coreArithmeticDef_62 (PolynomialRingsNs1156 (W Ω p)) (matrixLinearDef_666 (W R p) ∘ x) ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) (PolynomialRingsNs1156 (W Ω p))), P.IsHomogeneous (m * l + l') ∧
        matrixLinearDef_666 (W R p) d * d' = MvPolynomial.aeval ((matrixLinearDef_666 (W R p) ∘ x) ∘ I) P := fun I => by
    by_cases z : deriv_dvd_lem (D ·) (x ∘ I) = 0
    · exact .of_forall fun p _ h => absurd (by rw [z, matrix_linear_eq_zero_lem_638]) h
    · obtain ⟨l', d', a, P, b, c, f⟩ := deriv_eq_lem_426 Ω R hD.fg κ y D hD M x (m * l) I z d hd d0
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_274 hW x I a b c f] with p h _ _
      exact ⟨l', h⟩
  have h_eq_hyp_2088 : (ArtinGaloisNs2734 Ω (D ·) x).FG := artin_galois_eq_lem_3712 _
  unfold ArtinGaloisNs1516 PolynomialRingsNs1928
  filter_upwards [eventually_all.2 hI, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 Ω).1, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996.prime_eventually_lem_2, (matrix_linear_eq_lem_8648 W hW Ω R).2 τ t D₀ (matrix_linear_exists_lem h₀), (matrix_linear_eq_lem_8648 W hW R R).2 _ _ D' (matrix_linear_exists_lem h'),
    (eventually_gt_atTop (m * (N + e * l + l + 1) + 1)).filter_mono (inf_le_left : CombinatoricsGraphNs812 ≤ atTop), eventually_all.2 fun i => hW.mem R (x i), hW.mem R θ, hW.mem R d,
    nz hW finrankDef_12.ne, (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ (finite_range x), mvpoly_poly_eq_lem_1986 hW (fg_span_singleton (R := Ω) θ) x (N + e * (Fintype.card κ + 1) + 1), polynomial_rings_eq_lem_4406 hW Ω θ, mvpoly_poly_eq_lem_1986 hW (h_eq_hyp_2088.pow e) x N,
    matrix_linear_eq_lem_4104 hW Ω (fun I : Option κ → Fin M => deriv_dvd_lem (D ·) (x ∘ I)) e,
    mvpoly_poly_eq_lem_1986 hW ((fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))).mul (h_eq_hyp_2088.pow 1)) x (Fintype.card κ + 2 - 1 * (Fintype.card κ + 1)),
    mvpoly_poly_eq_lem_1986 hW (fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))) (fun I : Option κ → Fin M => deriv_dvd_lem (D ·) (x ∘ I)) 1, polynomial_rings_eq_lem_4406 hW Ω (θ ^ (Fintype.card κ + 2))]
    with p hI matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 pp linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 matrix_linear_mem_of_mvpoly_poly_lem_134 IsMatrixLinearLePred76 h_step_hyp_56342 coreArithmeticDef_1244 core_arithmetic_exists_lem_50 submoduleDef_184 c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 matrix_linear_prop_lem_1382 _ C j J hC hp matrix_eq_zero_lem_168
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
  have primeSpectrumIdealPrimeSpectrumDef_10 : ∀ I : Option κ → Fin M, matrixLinearDef_666 (W R p) (deriv_dvd_lem (D ·) (x ∘ I)) = deriv_dvd_lem (E <| .inr ·) ((matrixLinearDef_666 (W R p) ∘ x) ∘ I) := fun I =>
    matrix_linear_eq_lem_2290 (fun i a m => by have := hE (.inr i) a m; rw [coreArithmeticDef_430] at this; exact this) fun b => IsMatrixLinearLePred76 _
  have h_step_hyp_40694 : coreArithmeticDef_62 (PolynomialRingsNs1156 (W Ω p)) (matrixLinearDef_666 (W R p) ∘ fun I : Option κ → Fin M => deriv_dvd_lem (D ·) (x ∘ I)) = ArtinGaloisNs2734 (PolynomialRingsNs1156 (W Ω p)) (E <| .inr ·) (matrixLinearDef_666 (W R p) ∘ x) := congrArg (coreArithmeticDef_62 _) (funext primeSpectrumIdealPrimeSpectrumDef_10)
  have md' : MatrixLinearNs1644 (PolynomialRingsNs1156 (W Ω p)) (matrixLinearDef_666 (W R p) ∘ y) (E <| .inr ·) (matrixLinearDef_666 (W R p) ∘ x) (matrixLinearDef_666 (W R p) θ) e N := by
    refine ⟨?_, ?_, core_arithmetic_exists_lem_50, finrankDef_12.pos, ?_⟩
    · have := image_mono (f := matrixLinearDef_666 (W R p)) finrankDef_12.mem
      rwa [image_insert_eq, matrix_linear_mem_lem_1402, ← range_comp, ← range_comp] at this
    · rw [range_comp]; exact submoduleDef_184.2 finrankDef_12.top
    · have := submodule_le_lem_54 (W Ω p) (W R p) finrankDef_12.cert
      rwa [c1, c2, matrix_linear_eq_lem_12938, ArtinGaloisNs2734, combinatoricsGraphDef_634, h_step_hyp_40694] at this
  have coreArithmeticDef_222 : IsPolynomialRingsExistsPred102 (W Ω p) (W R p) (IsMultiplicativeSpectrumPoint Ω (D ·) x θ (Fintype.card κ + 2) 1) = IsMultiplicativeSpectrumPoint (PolynomialRingsNs1156 (W Ω p)) (E <| .inr ·) (matrixLinearDef_666 (W R p) ∘ x) (matrixLinearDef_666 (W R p) θ) (Fintype.card κ + 2) 1 := by
    rw [IsMultiplicativeSpectrumPoint, combinatoricsGraphDef_290, ArtinGaloisNs2734, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382, h_step_hyp_40694, sum_mem_lem_1288 h_step_hyp_56342, IsMultiplicativeSpectrumPoint]
  have hj : N + e * l + l + 1 < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have hJ' : J + e * l = e * (Fintype.card κ + 2) * j + 1 := by rw [matrix_eq_zero_lem_168, hm, Nat.add_sub_cancel]
  have h1 : j ≤ (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (by omega)
  have h2 : j ≤ e * (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (Nat.mul_pos finrankDef_12.pos (by omega))
  beta_reduce
  rw [coreArithmeticDef_222]
  refine matrix_linear_iff_lem_1124 (key p (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M _ _ e N _ m l j J (matrixLinearDef_666 _ d) md' rfl hm hp hJ' (by omega) (by omega) (by omega)
    fun I h => hI I (by rwa [primeSpectrumIdealPrimeSpectrumDef_10])) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  rw [← sum_mem_lem_1288 h_step_hyp_56342, ← matrix_linear_mem_lem_1366 (pow_mem h_step_hyp_56342 _) coreArithmeticDef_1244]
  exact coreArithmeticDef_2492 hK
end UniformBounds.MatrixLinearNs786
