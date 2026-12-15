module
public import Proofs.ArtinGalois.CoreArithmeticNs24MvpolyPolyStruct188

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
open MvPolynomial
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field
open Fintype (card)

namespace PolynomialRingsNs976

theorem artin_galois_prop_lem_3028 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, coeff_ne_zero_of_val_lem, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  exact ⟨H, coeff_ne_zero_of_val_lem, ⟨IsPolyCoeffNatDegLePred6.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

theorem abelian_heights_le_lem_8 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) :=
    (Nat.lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by omega : 1 < b + 2)))
  exact (h1.trans_le (hG.2 b)).le

theorem mono_le_lem_30 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : G (G b) ≤ G^[5] b := by
  have hm : Monotone G^[2] := hG.1.iterate 2
  have h3 : b ≤ G^[3] b := by
    have h := abelian_heights_le_lem_8 hG b
    have h' := abelian_heights_le_lem_8 hG (G b)
    have h'' := abelian_heights_le_lem_8 hG (G (G b))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
    omega
  have h := hm h3
  rw [← Function.iterate_add_apply] at h
  simpa using h

def mvpolyPolyDef_650 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (s : σ) : σ ⊕ ν → K :=
  Sum.elim (fun t => if s = t then 1 else 0)
    (-((Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))⁻¹.mulVec fun i => aeval x (pderiv (.inl s) (ρ i))))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_700 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (h0 : ∀ i, aeval x (ρ i) = 0)
    (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) :
    Tangent2 ρ x (mvpolyPolyDef_650 ρ x) := by
  refine ⟨h0, diff_det_eq_of_matrix_lem_6, fun s t => rfl, fun s i => ?_⟩
  set M : Matrix ν ν K := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hM
  set b : ν → K := fun i => aeval x (pderiv (.inl s) (ρ i)) with hb
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6)
  have h_step_hyp_61964 : M.mulVec (-(M⁻¹.mulVec b)) = -b := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hi := congrFun h_step_hyp_61964 i
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, Matrix.of_apply] at hi
  rw [Fintype.sum_sum_type]
  simp only [mvpolyPolyDef_650, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∑ j, (-(M⁻¹.mulVec b)) j * aeval x (pderiv (.inr j) (ρ i)) = -b i := by
    rw [← hi]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, hb]; ring

end PolynomialRingsNs976

open PolynomialRingsNs976 in
theorem polynomial_rings_eq_lem_1290 : IsMvpolyPolyMatrixExistsPred150 := by
  intro G hG hL hT g σ ν _ _ _ _ ρ S X c' x' hcard hρ hS h0 diff_det_eq_of_matrix_lem_6
  let E : ArtinGaloisNs758 := { K := X.K, τ := S.U ⊕ S.T, y := S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl), indep := hS.indep }
  have core_arithmetic_eq_lem_15176 := polynomial_rings_prop_of_mvpoly_poly_lem_700 ρ x' h0 diff_det_eq_of_matrix_lem_6
  obtain ⟨-, hq, matrix_eq_zero_lem_168⟩ := hT g σ ν X.K ρ x' _ hcard hρ core_arithmetic_eq_lem_15176
  have hx : ∀ l, AlgOfSize (G g) E.y (x' l) := hS.size.2.1
  have hR := fun z (h : QuotOfSize (G g) x' z) => (hL.2.1 E (G g) (σ ⊕ ν)).1 x' z hx h
  refine ⟨mvpolyPolyDef_650 ρ x', core_arithmetic_eq_lem_15176, fun s l => ?_, fun I => ?_⟩
  · exact artin_galois_prop_lem_3028 (hR _ (hq s l)) (mono_le_lem_30 hG g)
  · exact artin_galois_prop_lem_3028 (hR _ (matrix_eq_zero_lem_168 I)) (mono_le_lem_30 hG g)

end Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
