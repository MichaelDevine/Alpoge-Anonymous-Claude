module
public import Proofs.AbelianHeights.SharpFormMatrixLinearValues
public import Proofs.MatrixLinear.CoreArithmeticNs1122DetNeZero

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Matrix
open Fintype (card)

namespace MatrixLinearValuesNs

section Values
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)

theorem polynomial_rings_eq_lem_4206 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [Arithmetic2.V.CoreArithmeticNs62.val, h]

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem z.A)]
  exact map_zero z.φ

theorem artin_galois_mem_lem_22 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (add_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (mul_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem sum_mem_lem_4 {σ : Type} (s : Finset σ) (g : σ → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [artin_galois_eq_zero_lem_6]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, artin_galois_mem_lem_22 z (h i) (sum_mem fun j _ => h j), ih]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_264 {σ : Type} (Y : σ → K) (hY : ∀ o, Y o ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval Y P ∈ z.A ∧ z.val (aeval Y P) = aeval (z.val ∘ Y) P := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    have hn : (n : K) ∈ z.A := intCast_mem z.A n
    refine ⟨by simp [hn], ?_⟩
    have : (⟨(n : K), hn⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
    simp [polynomial_rings_eq_lem_4206 z hn, this]
  | add p q hp hq =>
    rw [map_add, map_add, artin_galois_mem_lem_22 z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p o hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, artin_galois_mem_lem_24 z hp.1 (hY o), hp.2]
    exact ⟨mul_mem hp.1 (hY o), rfl⟩

end Values

theorem deriv_sum_eq_of_mvpoly_poly_lem_2 {K σ : Type} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] (d : Derivation ℚ K K)
    (Y : σ → K) (P : MvPolynomial σ ℤ) : d (aeval Y P) = ∑ o, aeval Y (pderiv o P) * d (Y o) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p o hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, apply_ite (aeval Y),
      map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [add_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => by ring) rfl

theorem sum_eq_lem_1888 (𝒢 : Germ ℚ) (matrix_linear_eq_lem_5150 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (d : Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) : d y = ∑ i, d (𝒢.T i) * 𝒢.D i y := by
  conv_lhs => rw [matrix_linear_eq_lem_5150 d]
  simp

theorem submodule_eq_of_lin_indep_sum_lem (𝒢 : Germ ℚ) (matrix_linear_eq_lem_5150 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (hD : LinearIndependent 𝒢.K 𝒢.D) {μ : Type} [Fintype μ] (w : μ → Derivation ℚ 𝒢.K 𝒢.K)
    (hw : LinearIndependent 𝒢.K w) (hcard : card μ = 𝒢.s) : Submodule.span 𝒢.K (Set.range w) = ⊤ := by
  let derivDef_20 : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Basis.mk hD fun d _ => by
    rw [matrix_linear_eq_lem_5150 d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis derivDef_20
  exact Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hw, Module.finrank_eq_card_basis derivDef_20, Fintype.card_fin, hcard])

end MatrixLinearValuesNs

open MatrixLinearValuesNs in
theorem matrix_linear_eq_lem_2690 : MatrixLinearValuesNs := by
  intro h_step_hyp_4060 _ h_step_hyp_33998 𝒢 a X L ι κ β _ _ _ _ f v u hR hU hB core_arithmetic_eq_lem_15176 artin_galois_le_lem_3434
  have h_step_hyp_21180 := h_step_hyp_4060 ℚ 𝒢 a X L
  have matrix_linear_eq_lem_5150 := h_step_hyp_21180.2.2.1
  have h_lin_indep_hyp_138 : LinearIndependent 𝒢.K 𝒢.D := (h_step_hyp_21180.2.1 hR.2.2.1).1.1
  have hmem : ∀ b l, u b (f l) ∈ 𝒢.z.A := fun b l =>
    (h_step_hyp_21180.2.2.2.2.2.1 (f l) (u b) hR (hU.2 l).1 fun i => hB.1.2 (Sum.inr b) i).1
  have hrank : (𝒢.polynomial_rings_eq_lem_4394 u f)ᵀ.rank = card β := by
    rw [rank_transpose, rank_eq_finrank_span_row, finrank_span_eq_card artin_galois_le_lem_3434]
  obtain ⟨I, hI⟩ := CutOutInWeight.CoreArithmeticNs1122.MatrixLinearNs2904.det_ne_zero_of_lin_indep_matrix_lem_2 _ hrank
  have hInj := CutOutInWeight.CoreArithmeticNs1122.MatrixLinearNs2904.inj_prop_of_matrix_det_lem_2 _ I hI
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun b c => 𝒢.polynomial_rings_eq_lem_4394 u f b (I c)).det ≠ 0 := by
    have : (Matrix.of fun b c => 𝒢.polynomial_rings_eq_lem_4394 u f b (I c)) = ((𝒢.polynomial_rings_eq_lem_4394 u f)ᵀ.submatrix I id)ᵀ := rfl
    rwa [this, det_transpose]
  let IsMatrixLinearSubsetPred4 : Matrix β β 𝒢.z.A := Matrix.of fun b c => ⟨u b (f (I c)), hmem b (I c)⟩
  let PolynomialRingsNs526 : Matrix β β 𝒢.K := Matrix.of fun b c => u b (f (I c))
  have h_step_hyp_19976 : PolynomialRingsNs526.det ≠ 0 := by
    intro h0
    have h1 : 𝒢.z.A.subtype IsMatrixLinearSubsetPred4.det = PolynomialRingsNs526.det := by rw [RingHom.map_det]; rfl
    have h2 : IsMatrixLinearSubsetPred4.det = 0 := Subtype.ext (by simpa using h1.trans h0)
    apply diff_det_eq_of_matrix_lem_6
    have h3 : 𝒢.z.φ IsMatrixLinearSubsetPred4.det = (Matrix.of fun b c => 𝒢.polynomial_rings_eq_lem_4394 u f b (I c)).det := by
      rw [RingHom.map_det]
      congr 1
      ext b c
      simp [IsMatrixLinearSubsetPred4, Germ.polynomial_rings_eq_lem_4394, polynomial_rings_eq_lem_4206 _ (hmem b (I c))]
    rw [← h3, h2, map_zero]
  have hAI : AlgebraicIndependent ℚ (f ∘ I) := by
    refine (h_step_hyp_33998 ℚ 𝒢 β (f ∘ I)).1.mpr (Fintype.linearIndependent_iff.mpr fun g hg => ?_)
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (f (I c)) = 0 := fun i => by
      simpa using congrFun hg i
    have hMg : PolynomialRingsNs526 *ᵥ g = 0 := by
      funext b
      calc (PolynomialRingsNs526 *ᵥ g) b = ∑ c, (∑ i, u b (𝒢.T i) * 𝒢.D i (f (I c))) * g c :=
            Finset.sum_congr rfl fun c _ => by rw [← sum_eq_lem_1888 𝒢 matrix_linear_eq_lem_5150 (u b) (f (I c))]; rfl
        _ = ∑ i, u b (𝒢.T i) * ∑ c, g c * 𝒢.D i (f (I c)) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by simp [hgi]
    exact congrFun (eq_zero_of_mulVec_eq_zero h_step_hyp_19976 hMg)
  have h_step_hyp_14332 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ c, d (f (I c)) = 0) → ∀ l, d (f l) = 0 := by
    intro d hd l
    have htop := submodule_eq_of_lin_indep_sum_lem 𝒢 matrix_linear_eq_lem_5150 h_lin_indep_hyp_138 (Sum.elim v u) hB.1.1 (by rw [Fintype.card_sum, hB.2])
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (htop ▸ Submodule.mem_top : d ∈ _)
    rw [Fintype.sum_sum_type] at hw
    have happ : ∀ y, (∀ k, v k y = 0) → d y = ∑ b, w (Sum.inr b) * u b y := fun y hy => by
      rw [← hw]
      simp [hy]
    have hw0 : (fun b => w (Sum.inr b)) = 0 := eq_zero_of_vecMul_eq_zero h_step_hyp_19976 (by
      funext c
      rw [Pi.zero_apply, ← hd c, happ _ fun k => core_arithmetic_eq_lem_15176 k (I c)]
      rfl)
    rw [happ _ fun k => core_arithmetic_eq_lem_15176 k l]
    simp [congrFun hw0]
  choose P hP using fun l => (h_step_hyp_33998 ℚ 𝒢 β (f ∘ I)).2 a X L (f l) hR hAI (fun c => (hU.2 (I c)).1) (hU.2 l).1
    fun d hd => h_step_hyp_14332 d hd l
  refine ⟨I, P, hInj, diff_det_eq_of_matrix_lem_6, hAI, fun l => ?_⟩
  obtain ⟨Y, h_step_hyp_54166⟩ : ∃ Y : Option β → 𝒢.K, Y = fun o => o.elim (f l) (f ∘ I) := ⟨_, rfl⟩
  have h_step_hyp_32994 : Y none = f l := by rw [h_step_hyp_54166]; rfl
  have h_step_hyp_32108 : ∀ c, Y (some c) = f (I c) := fun c => by rw [h_step_hyp_54166]; rfl
  have hY : ∀ o, Y o ∈ 𝒢.z.A := fun o => by
    cases o with
    | none => rw [h_step_hyp_32994]; exact (hU.2 l).1.1
    | some c => rw [h_step_hyp_32108]; exact (hU.2 (I c)).1.1
  have h_step_hyp_5208 : (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) = 𝒢.z.val ∘ Y := by
    rw [h_step_hyp_54166]
    funext o
    cases o <;> rfl
  obtain ⟨hS, h0, hd⟩ := hP l
  rw [← h_step_hyp_54166] at h0
  rw [h_step_hyp_5208]
  refine ⟨hS, ?_, by rw [h_step_hyp_54166]; exact hd, fun b => ?_⟩
  · rw [← (polynomial_rings_mem_of_mvpoly_poly_lem_264 𝒢.z Y hY (P l)).2, h0, artin_galois_eq_zero_lem_6]
  · have hc := deriv_sum_eq_of_mvpoly_poly_lem_2 (u b) Y (P l)
    rw [h0, map_zero, Fintype.sum_option, h_step_hyp_32994] at hc
    simp only [h_step_hyp_32108] at hc
    have hm : ∀ o, aeval Y (pderiv o (P l)) ∈ 𝒢.z.A := fun o => (polynomial_rings_mem_of_mvpoly_poly_lem_264 𝒢.z Y hY _).1
    have hv' := congrArg 𝒢.z.val hc
    rw [artin_galois_eq_zero_lem_6, artin_galois_mem_lem_22 _ (mul_mem (hm _) (hmem b l)) (sum_mem fun c _ => mul_mem (hm _) (hmem b (I c))),
      artin_galois_mem_lem_24 _ (hm _) (hmem b l), sum_mem_lem_4 _ _ _ fun c => mul_mem (hm _) (hmem b (I c))] at hv'
    simp only [artin_galois_mem_lem_24 _ (hm _) (hmem _ _), (polynomial_rings_mem_of_mvpoly_poly_lem_264 𝒢.z Y hY _).2] at hv'
    exact hv'.symm

end Arithmetic2.V.SharpForm
