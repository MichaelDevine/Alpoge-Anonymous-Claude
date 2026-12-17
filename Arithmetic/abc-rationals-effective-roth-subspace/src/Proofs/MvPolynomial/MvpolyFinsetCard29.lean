import Proofs.NumberField.NumberFieldMvpolyPoly119

section

noncomputable section

namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609
namespace AuxNs2880
open MvPolynomial TrivSqZeroExt

def aux_sym_203 {S σ : Type} [Fintype S] (φ : S → σ) : σ →₀ ℕ := ∑ s, Finsupp.single (φ s) 1

theorem mvpoly_prod_lem {S σ R : Type} [Fintype S] [CommSemiring R] (φ : S → σ) :
    (∏ s, X (φ s) : MvPolynomial σ R) = monomial (aux_sym_203 φ) 1 := by
  rw [aux_sym_203, monomial_sum_one]
  rfl

theorem sum_prod_eq_lem_21 {S σ R : Type} [Fintype S] [DecidableEq S] [Fintype σ] [CommSemiring R]
    (c : S → σ → R) :
    ∏ s, ∑ p, C (c s p) * X p = ∑ φ : S → σ, monomial (aux_sym_203 φ) (∏ s, c s (φ s)) := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) (fun s p => C (c s p) * X p),
      Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, mvpoly_prod_lem, C_mul_monomial, mul_one]

theorem coeff_sum_lem_3 {ι σ R : Type} [Fintype ι] [DecidableEq σ] [CommSemiring R]
    (e : ι → σ →₀ ℕ)
    (g : ι → R) (α : σ →₀ ℕ) :
    (∑ i, monomial (e i) (g i)).coeff α = ∑ i ∈ Finset.univ.filter (fun i => e i = α), g i := by
  rw [coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_monomial]

theorem prod_eq_lem_74 {S σ R : Type} [Fintype S] [Fintype σ] [CommSemiring R] (T : σ → R)
    (φ : S → σ) : ∏ s, T (φ s) = ∏ i, T i ^ aux_sym_203 φ i := by
  have h := congrArg (eval T) (mvpoly_prod_lem (R := R) φ)
  rw [map_prod, eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (T i)), one_mul] at h
  simpa only [eval_X] using h

theorem prod_eq_of_finset_lem_2 {ι R : Type} [CommRing R] (t : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ t, f i).fst = ∏ i ∈ t, (f i).fst := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, fst_mul, ih]

theorem aux_eq_lem_5500 {R : Type} [CommRing R] (x : DualNumber R) (t : R) :
    (x * inl t).snd = x.snd * t := by
  simp [snd_mul]

theorem prod_eq_lem_47 {σ R : Type} [Fintype σ] [CommRing R] (T : σ → R) (α : σ →₀ ℕ) :
    ∏ i, (inl (T i) : DualNumber R) ^ α i = inl (∏ i, T i ^ α i) := by
  simp only [← inlHom_apply, ← map_pow, ← map_prod]

end aux_sym_4781.aux_sym_2335.AuxNs609.AuxNs2880

namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609
open MvPolynomial TrivSqZeroExt
open Fintype (card)

theorem aux_lem_29829 : AuxNs609.AuxNs2880 := by
  intro F S σ _ _ _ _ w B θ Λ a b T M s₀ hT hB hΛ hM h_step_36023 h_step_22780 aux_sym_6647
  classical
  set Q : MvPolynomial σ (DualNumber F) := ∏ s, ∑ p, C (AuxNs609.aux_decl_343 (a s) (b s) p) * X p with hQ
  have hfst : ∀ s p, (AuxNs609.aux_decl_343 (a s) (b s) p).fst = a s p := fun s p => by simp [AuxNs609.aux_decl_343]
  have hsnd : ∀ s p, (AuxNs609.aux_decl_343 (a s) (b s) p).snd = b s p := fun s p => by simp [AuxNs609.aux_decl_343]
  have hcoeff : ∀ α, Q.coeff α = ∑ φ ∈ Finset.univ.filter
      (fun φ : S → σ => AuxNs2880.aux_sym_203 φ = α),
      ∏ s, AuxNs609.aux_decl_343 (a s) (b s) (φ s) := fun α => by
    rw [hQ, AuxNs2880.sum_prod_eq_lem_21, AuxNs2880.coeff_sum_lem_3]
  set P := ∏ s, M s with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun s _ => hM s
  have h_step_37152 : (Finset.univ : Finset (S → σ)).card ≤ B := by
    rw [Finset.card_univ, Fintype.card_fun]
    exact hB
  have aux_sym_3753 : ∀ α, θ * w ((Q.coeff α).fst * ∏ i, T i ^ α i) ≤ P := by
    intro α
    have heq : (Q.coeff α).fst * ∏ i, T i ^ α i =
        ∑ φ ∈ Finset.univ.filter (fun φ : S → σ => AuxNs2880.aux_sym_203 φ = α), ∏ s, a s
            (φ s) * T (φ s) := by
      rw [hcoeff, fst_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ hφ => ?_
      have h := (Finset.mem_filter.1 hφ).2
      rw [AuxNs2880.prod_eq_of_finset_lem_2]
      simp only [hfst]
      rw [← h, ← AuxNs2880.prod_eq_lem_74, ← Finset.prod_mul_distrib]
    rw [heq]
    refine hT.sum (S → σ) _ _ P ((Finset.card_filter_le _ _).trans h_step_37152) hP0 fun φ _ => ?_
    rw [map_prod]
    exact Finset.prod_le_prod₀ (fun s _ => w.nonneg _) fun s _ => h_step_22780 s (φ s)
  have hsupp : Q.support.card ≤ B := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image AuxNs2880.aux_sym_203) ?_)
      (Finset.card_image_le.trans h_step_37152)
    intro α hα
    rw [MvPolynomial.mem_support_iff, hcoeff] at hα
    obtain ⟨φ, hφ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    exact Finset.mem_image.2 ⟨φ, Finset.mem_univ _, (Finset.mem_filter.1 hφ).2⟩
  set V : DualNumber F := eval (fun p => inl (T p)) Q with hV
  have hV1 : V.snd = ∑ α ∈ Q.support, (Q.coeff α).snd * ∏ i, T i ^ α i := by
    rw [hV, eval_eq', snd_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [AuxNs2880.prod_eq_lem_47, AuxNs2880.aux_eq_lem_5500]
  have hV2 : V.snd = (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, ∑ p, a s p * T p := by
    have hE : V = ∏ s, ∑ p, AuxNs609.aux_decl_343 (a s) (b s) p * inl (T p) := by
      simp only [hV, hQ, map_prod, map_sum, map_mul, eval_C, eval_X]
    have h_step_42583 : ∀ s, (∑ p, AuxNs609.aux_decl_343 (a s) (b s) p * inl (T p)).fst = ∑ p, a s p * T p := fun s => by
      simp only [fst_sum, fst_mul, fst_inl, hfst]
    have h_step_47734 : ∀ s, (∑ p, AuxNs609.aux_decl_343 (a s) (b s) p * inl (T p)).snd = ∑ p, b s p * T p := fun s => by
      simp only [snd_sum, AuxNs2880.aux_eq_lem_5500, hsnd]
    rw [hE, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀), snd_mul,
        AuxNs2880.prod_eq_of_finset_lem_2]
    simp only [h_step_42583, h_step_47734, aux_sym_6647, zero_smul, zero_add, op_smul_eq_mul]
  have h_step_12338 : ∀ α ∈ Q.support, w ((Q.coeff α).snd * ∏ i, T i ^ α i) ≤ Λ * P / θ := by
    intro α _
    rw [le_div_iff₀ hT.pos, map_mul]
    calc w (Q.coeff α).snd * w (∏ i, T i ^ α i) * θ
        ≤ Λ * w (Q.coeff α).fst * w (∏ i, T i ^ α i) * θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h_step_36023 α) (w.nonneg _)) hT.pos.le
      _ = Λ * (θ * w ((Q.coeff α).fst * ∏ i, T i ^ α i)) := by rw [map_mul]; ring
      _ ≤ Λ * P := mul_le_mul_of_nonneg_left (aux_sym_3753 α) hΛ
  have hsum : θ * w V.snd ≤ Λ * P / θ := by
    rw [hV1]
    exact hT.sum (σ →₀ ℕ) Q.support _ (Λ * P / θ) hsupp
        (div_nonneg (mul_nonneg hΛ hP0) hT.pos.le) h_step_12338
  rw [hV2, map_mul, map_prod, le_div_iff₀ hT.pos] at hsum
  have e : ∀ x : ℝ, θ ^ 2 * x = θ * x * θ := fun x => by ring
  rw [e]
  exact hsum

end aux_sym_4781.aux_sym_2335.AuxNs609
