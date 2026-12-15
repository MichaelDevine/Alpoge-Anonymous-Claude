import Proofs.LinearRecurrence.MatrixLinearNs188Coeff2

section

noncomputable section

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
namespace PolynomialRingsNs942
open MvPolynomial TrivSqZeroExt

def combinatoricsGraphDef_18 {S σ : Type} [Fintype S] (φ : S → σ) : σ →₀ ℕ := ∑ s, Finsupp.single (φ s) 1

theorem mvpoly_poly_eq_lem_86 {S σ R : Type} [Fintype S] [CommSemiring R] (φ : S → σ) :
    (∏ s, X (φ s) : MvPolynomial σ R) = monomial (combinatoricsGraphDef_18 φ) 1 := by
  rw [combinatoricsGraphDef_18, monomial_sum_one]
  rfl

theorem prod_prop_of_sum_lem_22 {S σ R : Type} [Fintype S] [DecidableEq S] [Fintype σ] [CommSemiring R]
    (c : S → σ → R) :
    ∏ s, ∑ p, C (c s p) * X p = ∑ φ : S → σ, monomial (combinatoricsGraphDef_18 φ) (∏ s, c s (φ s)) := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) (fun s p => C (c s p) * X p),
      Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, mvpoly_poly_eq_lem_86, C_mul_monomial, mul_one]

theorem matrix_linear_mem_of_coeff_sum_lem_2 {ι σ R : Type} [Fintype ι] [DecidableEq σ] [CommSemiring R]
    (e : ι → σ →₀ ℕ)
    (g : ι → R) (α : σ →₀ ℕ) :
    (∑ i, monomial (e i) (g i)).coeff α = ∑ i ∈ Finset.univ.filter (fun i => e i = α), g i := by
  rw [coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_monomial]

theorem prod_eq_lem_250 {S σ R : Type} [Fintype S] [Fintype σ] [CommSemiring R] (T : σ → R)
    (φ : S → σ) : ∏ s, T (φ s) = ∏ i, T i ^ combinatoricsGraphDef_18 φ i := by
  have h := congrArg (eval T) (mvpoly_poly_eq_lem_86 (R := R) φ)
  rw [map_prod, eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (T i)), one_mul] at h
  simpa only [eval_X] using h

theorem prod_mem_lem_2 {ι R : Type} [CommRing R] (t : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ t, f i).fst = ∏ i ∈ t, (f i).fst := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, fst_mul, ih]

theorem polynomial_rings_eq_lem_2422 {R : Type} [CommRing R] (x : DualNumber R) (t : R) :
    (x * inl t).snd = x.snd * t := by
  simp [snd_mul]

theorem prod_eq_lem_168 {σ R : Type} [Fintype σ] [CommRing R] (T : σ → R) (α : σ →₀ ℕ) :
    ∏ i, (inl (T i) : DualNumber R) ^ α i = inl (∏ i, T i ^ α i) := by
  simp only [← inlHom_apply, ← map_pow, ← map_prod]

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs942

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
open MvPolynomial TrivSqZeroExt
open Fintype (card)

theorem mvpoly_poly_eq_lem_2372 : MatrixLinearNs188.PolynomialRingsNs942 := by
  intro F S σ _ _ _ _ w B θ Λ a b T M s₀ hT hB hΛ hM h_step_hyp_40776 h_step_hyp_25766 witt_subspace_eq_zero_lem_174
  classical
  set Q : MvPolynomial σ (DualNumber F) := ∏ s, ∑ p, C (MatrixLinearNs188.det_sum_exists_lem (a s) (b s) p) * X p with hQ
  have hfst : ∀ s p, (MatrixLinearNs188.det_sum_exists_lem (a s) (b s) p).fst = a s p := fun s p => by simp [MatrixLinearNs188.det_sum_exists_lem]
  have hsnd : ∀ s p, (MatrixLinearNs188.det_sum_exists_lem (a s) (b s) p).snd = b s p := fun s p => by simp [MatrixLinearNs188.det_sum_exists_lem]
  have hcoeff : ∀ α, Q.coeff α = ∑ φ ∈ Finset.univ.filter
      (fun φ : S → σ => PolynomialRingsNs942.combinatoricsGraphDef_18 φ = α),
      ∏ s, MatrixLinearNs188.det_sum_exists_lem (a s) (b s) (φ s) := fun α => by
    rw [hQ, PolynomialRingsNs942.prod_prop_of_sum_lem_22, PolynomialRingsNs942.matrix_linear_mem_of_coeff_sum_lem_2]
  set P := ∏ s, M s with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun s _ => hM s
  have h_card_le_hyp_304 : (Finset.univ : Finset (S → σ)).card ≤ B := by
    rw [Finset.card_univ, Fintype.card_fun]
    exact hB
  have matrix_linear_le_lem_796 : ∀ α, θ * w ((Q.coeff α).fst * ∏ i, T i ^ α i) ≤ P := by
    intro α
    have heq : (Q.coeff α).fst * ∏ i, T i ^ α i =
        ∑ φ ∈ Finset.univ.filter (fun φ : S → σ => PolynomialRingsNs942.combinatoricsGraphDef_18 φ = α), ∏ s, a s
            (φ s) * T (φ s) := by
      rw [hcoeff, fst_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ hφ => ?_
      have h := (Finset.mem_filter.1 hφ).2
      rw [PolynomialRingsNs942.prod_mem_lem_2]
      simp only [hfst]
      rw [← h, ← PolynomialRingsNs942.prod_eq_lem_250, ← Finset.prod_mul_distrib]
    rw [heq]
    refine hT.sum (S → σ) _ _ P ((Finset.card_filter_le _ _).trans h_card_le_hyp_304) hP0 fun φ _ => ?_
    rw [map_prod]
    exact Finset.prod_le_prod₀ (fun s _ => w.nonneg _) fun s _ => h_step_hyp_25766 s (φ s)
  have hsupp : Q.support.card ≤ B := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image PolynomialRingsNs942.combinatoricsGraphDef_18) ?_)
      (Finset.card_image_le.trans h_card_le_hyp_304)
    intro α hα
    rw [MvPolynomial.mem_support_iff, hcoeff] at hα
    obtain ⟨φ, hφ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    exact Finset.mem_image.2 ⟨φ, Finset.mem_univ _, (Finset.mem_filter.1 hφ).2⟩
  set V : DualNumber F := eval (fun p => inl (T p)) Q with hV
  have hV1 : V.snd = ∑ α ∈ Q.support, (Q.coeff α).snd * ∏ i, T i ^ α i := by
    rw [hV, eval_eq', snd_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [PolynomialRingsNs942.prod_eq_lem_168, PolynomialRingsNs942.polynomial_rings_eq_lem_2422]
  have hV2 : V.snd = (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, ∑ p, a s p * T p := by
    have hE : V = ∏ s, ∑ p, MatrixLinearNs188.det_sum_exists_lem (a s) (b s) p * inl (T p) := by
      simp only [hV, hQ, map_prod, map_sum, map_mul, eval_C, eval_X]
    have h_step_hyp_48128 : ∀ s, (∑ p, MatrixLinearNs188.det_sum_exists_lem (a s) (b s) p * inl (T p)).fst = ∑ p, a s p * T p := fun s => by
      simp only [fst_sum, fst_mul, fst_inl, hfst]
    have h_step_hyp_53932 : ∀ s, (∑ p, MatrixLinearNs188.det_sum_exists_lem (a s) (b s) p * inl (T p)).snd = ∑ p, b s p * T p := fun s => by
      simp only [snd_sum, PolynomialRingsNs942.polynomial_rings_eq_lem_2422, hsnd]
    rw [hE, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀), snd_mul,
        PolynomialRingsNs942.prod_mem_lem_2]
    simp only [h_step_hyp_48128, h_step_hyp_53932, witt_subspace_eq_zero_lem_174, zero_smul, zero_add, op_smul_eq_mul]
  have h_abs_hyp_36 : ∀ α ∈ Q.support, w ((Q.coeff α).snd * ∏ i, T i ^ α i) ≤ Λ * P / θ := by
    intro α _
    rw [le_div_iff₀ hT.pos, map_mul]
    calc w (Q.coeff α).snd * w (∏ i, T i ^ α i) * θ
        ≤ Λ * w (Q.coeff α).fst * w (∏ i, T i ^ α i) * θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h_step_hyp_40776 α) (w.nonneg _)) hT.pos.le
      _ = Λ * (θ * w ((Q.coeff α).fst * ∏ i, T i ^ α i)) := by rw [map_mul]; ring
      _ ≤ Λ * P := mul_le_mul_of_nonneg_left (matrix_linear_le_lem_796 α) hΛ
  have hsum : θ * w V.snd ≤ Λ * P / θ := by
    rw [hV1]
    exact hT.sum (σ →₀ ℕ) Q.support _ (Λ * P / θ) hsupp
        (div_nonneg (mul_nonneg hΛ hP0) hT.pos.le) h_abs_hyp_36
  rw [hV2, map_mul, map_prod, le_div_iff₀ hT.pos] at hsum
  have e : ∀ x : ℝ, θ ^ 2 * x = θ * x * θ := fun x => by ring
  rw [e]
  exact hsum

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188
