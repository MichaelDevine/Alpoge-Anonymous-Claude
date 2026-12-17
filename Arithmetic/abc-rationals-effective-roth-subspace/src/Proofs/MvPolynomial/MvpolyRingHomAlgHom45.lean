import Proofs.MvPolynomial.MvpolyMatrixDet176
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs207
open aux_sym_5167 MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs2748

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def aux_decl_544 [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem mvpoly_alg_hom_eq_lem_33 {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem aux_lem_33159 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, AuxNs3157.AuxNs210.AuxNs3435.coeff_eq_of_mvpoly_lem_63] at hγ
  have h := AuxNs3157.AuxNs210.AuxNs3435.mvpoly_le_lem_232 _ (mem_support_iff.mpr hγ)
      (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem coeff_sum_le_of_mvpoly_lem_19 (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18 ((split P).coeff β) ≤
        AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18 P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (AuxNs3157.AuxNs210.AuxNs3435.le_of_mvpoly_lem_15 Sum.swap P)
  unfold AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl
            fun x _ => by rw [split, AuxNs3157.AuxNs210.AuxNs3435.coeff_eq_of_mvpoly_lem_63]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, AuxNs3157.AuxNs210.AuxNs3435.coeff_eq_of_mvpoly_lem_63] at h
        exact mem_support_iff.mpr h

theorem card_of_mvpoly_lem_4 [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : aux_sym_388 g P) :
    aux_sym_388 (g + card Ψ * (g * e)) (aux_decl_544 g num den P) := by
  have h_step_12338 : ∀ β ∈ (split P).support,
      aux_sym_388 (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := AuxNs3157.AuxNs210.AuxNs3435.prod_of_mvpoly_lem_2 Finset.univ
        (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754
          (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 (hnd f).1 (β f))
              (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((aux_lem_33159 hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, aux_sym_388 g ((split P).coeff β) := fun β =>
    AuxNs3157.AuxNs210.AuxNs3435.coeff_of_mvpoly_lem_27
        (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (h_step_12338 β hβ).1)
  · change AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18 _ ≤ _
    calc AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18 (aux_decl_544 g num den P)
        ≤ ∑ β ∈ (split P).support, AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18 ((split P).coeff β) * 2 ^
            (card Ψ * (g * e)) :=
          (AuxNs3157.AuxNs210.AuxNs3435.sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum fun β hβ =>
            (AuxNs3157.AuxNs210.AuxNs3435.le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul_left _ (h_step_12338 β
                hβ).2))
      _ ≤ AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18 P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (coeff_sum_le_of_mvpoly_lem_19 P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem aeval_of_mvpoly_lem_10 [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (aux_decl_544 g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← mvpoly_alg_hom_eq_lem_33, eval₂_eq', aux_decl_544, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((aux_lem_33159 hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end AuxNs2748

open AuxNs2748 in
theorem aux_lem_32669 : AuxNs2748 := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ h_step_17208
  choose num den hnum hden aux_sym_8036 hrel using hq
  have hnd : ∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => aux_sym_8036 f)
  refine ⟨aux_decl_544 g num den P, aux_decl_544 g num den Q, AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 hsize
      (card_of_mvpoly_lem_4 hnd hP),
    AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 hsize (card_of_mvpoly_lem_4 hnd hQ), ?_, ?_⟩
  · rw [aeval_of_mvpoly_lem_10 w q hrel hQ.1]
    exact mul_ne_zero hD h_step_17208
  · rw [aeval_of_mvpoly_lem_10 w q hrel hQ.1, aeval_of_mvpoly_lem_10 w q hrel hP.1]
    field_simp

end aux_sym_4781.aux_sym_9190.AuxNs207
