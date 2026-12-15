module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
public import Proofs.TensorLiouville.TensorLiouvilleLocalNsLocalMatrixDetLe
public import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open AbcStatement Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (norm_iff_lem WittSubspaceNs188)
open Matrix

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, hz⟩

private theorem matrix_linear_prop_lem_1478 (X : ComplexAnalyticNs64) {g e e' : ℕ} {J : ℝ} (h : X.SchemesCurvesNs180 g e J) (he : e' ≤ e) :
    X.SchemesCurvesNs180 g e' J := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  have matrix_linear_eq_zero_lem_1192 : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨h1, h2, ⟨matrix_linear_eq_zero_lem_1192.trans h3, fun k => le_trans ?_ (h4 k)⟩,
    fun f hf => h5 f (artin_galois_prop_lem_3028 hf he)⟩
  have h0 : 0 ≤ ht (X.z.val (X.c k)) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_1192 h0

private theorem matrix_linear_mem_lem_926 {G G' : ℕ → ℕ} (hGG' : Lift G G') (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (X : ComplexAnalyticNs64)
    {g : ℕ} {J : ℝ} (h_le_hyp_4028 : X.SchemesCurvesNs180 g (G' g) J) (d : Derivation ℚ X.K X.K) {f : X.K}
    (hf : AlgOfSize g X.y f) (hd : AlgOfSize (G g) X.y (d f)) : d f / f ∈ X.z.A := by
  let B : ArtinGaloisNs758 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := h_le_hyp_4028.1.indep }
  have hG := hGG'.1
  have hf' : AlgOfSize (G g) X.y f := artin_galois_prop_lem_3028 hf (hG.core_arithmetic_le_lem_262 1 g)
  have hinv : AlgOfSize (G (G g)) X.y f⁻¹ := (witt_subspace_eq_of_mvpoly_poly_lem_350.1 B (G g) f f hf' hf').2.2.2.1
  have hd' : AlgOfSize (G (G g)) X.y (d f) := artin_galois_prop_lem_3028 hd (hG.core_arithmetic_le_lem_262 1 (G g))
  have hq : AlgOfSize (G (G (G g))) X.y (d f * f⁻¹) := (witt_subspace_eq_of_mvpoly_poly_lem_350.1 B (G (G g)) _ _ hd' hinv).2.1
  rw [div_eq_mul_inv]
  exact h_le_hyp_4028.2.2.2 _ (artin_galois_prop_lem_3028 hq (hGG'.le (i := 3) le_rfl (by norm_num)))

private theorem exp_le_lem_308 {G G' : ℕ → ℕ} (hGG' : Lift G G') {r g : ℕ} (hr : r ≤ g) :
    (r : ℝ) * 3 ^ r ≤ Real.exp (G' g) := by
  have hG := hGG'.1
  have norm_le_lem_480 : r ≤ G^[2] g := hr.trans (hG.core_arithmetic_le_lem_262 2 g)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
  have hp : 3 ^ r ≤ G^[3] g := hG.artin_galois_le_of_nat_deg_lem h3 norm_le_lem_480
  have h_le_hyp_5428 : r ≤ G^[3] g := hG.up norm_le_lem_480 (by norm_num)
  have hn : r * 3 ^ r ≤ G' g := hGG'.le (hG.tensor_liouville_le_lem_8 h_le_hyp_5428 hp) (by norm_num)
  have hn' : (r : ℝ) * 3 ^ r ≤ G' g := by exact_mod_cast hn
  linarith [Real.add_one_le_exp (G' g : ℝ)]

theorem deriv_eq_lem_312 : WittSubspaceNs1152 := by
  intro card_le_lem_860 short G G' hGG' witt_subspace_eq_of_mvpoly_poly_lem_350 deriv h_step_hyp_2574 X E Φ r g v Λ J h_le_hyp_4028 h_step_hyp_33556 h_supp_mem_hyp_54
  classical
  have diff_deriv_eq_lem_12 := deriv X g (Fin r) v h_le_hyp_4028.1 h_supp_mem_hyp_54
  have hr : r ≤ g := by
    have h1 := diff_deriv_eq_lem_12.1
    have h2 := h_le_hyp_4028.1.card_le
    rw [Fintype.card_fin] at h1
    omega
  have h_eq_hyp_8412 : X.SchemesCurvesNs180 g (G g) J := matrix_linear_prop_lem_1478 X h_le_hyp_4028 (hGG'.le (i := 1) le_rfl (by norm_num))
  have hvol := fun w => ((h_step_hyp_2574 X E Φ g (Fin r) v J h_eq_hyp_8412 h_step_hyp_33556 h_supp_mem_hyp_54).1 w).1
  set x : Φ → Fin r → ℚ := fun f => X.row v f with hx
  set R : Option Nat.Primes → Φ → Fin r → ℚ :=
    fun w f => if X.MatrixLinearNs2364 E w f then X.row v f else 0 with hR
  have h_lt_hyp_346 : ∀ w, 0 < combinatorics_graph_le_lem_16 (norm_iff_lem w) (R w) := fun w => hvol w
  have h_step_hyp_37832 : ∀ w f, R w f = x f ∨ R w f = 0 := fun w f => by
    by_cases h : X.MatrixLinearNs2364 E w f
    · left; simp only [hR, hx, h, ↓reduceIte]
    · right; simp only [hR, h, ↓reduceIte]
  have key := MatrixLinearNs12.TensorLiouvilleLocalNs.tensor_liouville_exists_of_prime_abs_lem card_le_lem_860 short x R h_step_hyp_37832 h_lt_hyp_346 (Real.exp_pos (-Λ))
    (Finset.prod_pos fun p _ => (x p.1 p.2).den_pos)
    (fun f a => MatrixLinearNs12.WittSubspaceNs922.witt_subspace_eq_lem_2518 (Finset.dvd_prod_of_mem
      (fun p : Φ × Fin r => (x p.1 p.2).den) (Finset.mem_univ (f, a))))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (f := fun p : Φ × Fin r => |(x p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (f, a))))
  rcases key with ⟨θ, h_ne_zero_hyp_2022, hθ, -⟩ | ⟨e, P, he0, he, -⟩
  · left
    refine ⟨θ, h_ne_zero_hyp_2022, fun w => ?_⟩
    obtain ⟨fr, c, diff_det_eq_of_matrix_lem_6, hc, hsum⟩ := hθ w
    have core_arithmetic_eq_lem_7230 : ∀ k, X.MatrixLinearNs2364 E w (fr k) := fun k => by
      by_contra hk
      exact diff_det_eq_of_matrix_lem_6 (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [hR, hk])
    have artin_galois_le_lem_3434 : ∀ k a, R w (fr k) a = X.row v (fr k) a := fun k a => by
      simp only [hR, core_arithmetic_eq_lem_7230 k, ↓reduceIte]
    refine ⟨fun k => (fr k : X.K), c, fun k => ⟨(fr k).2, core_arithmetic_eq_lem_7230 k, ?_⟩, ?_, fun a => ?_⟩
    · have h1 := hc k
      rcases w with _ | q
      · simpa [bound] using h1
      · simpa [bound] using h1
    · intro h0
      apply diff_det_eq_of_matrix_lem_6
      have hmem : ∀ a i, v a (fr i : X.K) / (fr i : X.K) ∈ X.z.A := fun a i =>
        matrix_linear_mem_lem_926 hGG' witt_subspace_eq_of_mvpoly_poly_lem_350 X h_le_hyp_4028 (v a) (h_step_hyp_33556.1.2 _ (fr i).2)
          (diff_deriv_eq_lem_12.2.1 a _ (h_step_hyp_33556.1.2 _ (fr i).2))
      have e1 := Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.det_mem_of_matrix_lem_30 X.z
        (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)) fun a i => hmem a i
      have e2 : (Matrix.of fun b a => R w (fr b) a) =
          ((Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).map X.z.val)ᵀ := by
        ext b a
        rw [Matrix.of_apply, artin_galois_le_lem_3434]
        rfl
      rw [e2, Matrix.det_transpose, ← e1]
      have h_deriv_hyp_28 : (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).det = 0 := h0
      rw [h_deriv_hyp_28]
      exact Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_eq_zero_lem_6 X.z
    · rw [hsum a]
      simp only [artin_galois_le_lem_3434]
  · right
    refine ⟨eᵀ, by rwa [Matrix.det_transpose], fun w f hf matrix_linear_ne_zero_lem_686 a => ?_⟩
    have e1 : (eᵀ *ᵥ X.row v f) a = ∑ b, R w ⟨f, hf⟩ b * e b a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hR, matrix_linear_ne_zero_lem_686, ↓reduceIte]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [e1]
    refine (he w ⟨f, hf⟩ a).trans ?_
    rcases w with _ | q
    · simp only [Option.elim, bound]
      rw [Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm (Real.exp Λ)]
      exact mul_le_mul_of_nonneg_right (exp_le_lem_308 hGG' hr) (Real.exp_pos _).le
    · simp [bound]

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
