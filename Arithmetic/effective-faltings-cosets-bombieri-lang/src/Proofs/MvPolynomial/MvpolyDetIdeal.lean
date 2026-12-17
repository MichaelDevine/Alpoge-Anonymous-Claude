module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs417.AuxNs4726
open MvPolynomial aux_sym_5167.V.AuxNs417.AuxNs4726.AuxNs386 aux_sym_5167.V.AuxNs417.AuxNs4726.Field

variable {S : System} {lead : S.B → S.σ}

theorem mvpoly_ideal_of_det_lem (hl : S.auxDef_12805 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) [p.IsPrime]
    [CharZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))]
    (hp : p ∈ ((mvpolyIdealDef_34 S) lead).minimalPrimes) (hΔ : (mvpolyMatrixDef_19 S).det ∉ p) :
    (AuxNs4142 S) lead p ((algebraMap (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p)
      (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))).comp (Ideal.Quotient.mk p)) where
  fld_511 := hl
  minimal := hp
  det_fld := hΔ
  ker r := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  aux_sym_4111 y := by
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) hb, h⟩

def mvpolyDetIdealDef (hl : S.auxDef_12805 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((mvpolyIdealDef_34 S) lead).minimalPrimes) (hΔ : (mvpolyMatrixDef_19 S).det ∉ p) : S.AuxNs400 lead :=
  haveI : p.IsPrime := hp.1.1
  haveI := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (mvpoly_ideal_of_det_lem hl p hp hΔ).aux_decl_200

theorem alg_hom_eq_of_mvpoly_det_lem (hl : S.auxDef_12805 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((mvpolyIdealDef_34 S) lead).minimalPrimes) (hΔ : (mvpolyMatrixDef_19 S).det ∉ p) {F : Type} [Field F]
    [CharZero F] (x : S.σ ⊕ S.ν → F) (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range (mvpolyDetIdealDef hl p hp hΔ).X) →ₐ[ℚ] F,
      ∀ l, φ ((mvpolyDetIdealDef hl p hp hΔ).gen l) = x l :=
  have : p.IsPrime := hp.1.1
  have := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (mvpoly_ideal_of_det_lem hl p hp hΔ).alg_hom_eq_lem_17 x hx

end aux_sym_5167.V.AuxNs417.AuxNs4726

namespace aux_sym_5167.V.AuxNs417
open MvPolynomial aux_sym_5167.V.AuxNs417.AuxNs4726.AuxNs386 aux_sym_5167.V.AuxNs417.AuxNs4726 aux_sym_5167.V.AuxNs417.AuxNs4726.Field

theorem aux_decl_433 : AuxNs4726 := by
  intro S lead hl
  let T : Set (Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) :=
    {p | p ∈ ((mvpolyIdealDef_34 S) lead).minimalPrimes ∧ (mvpolyMatrixDef_19 S).det ∉ p}
  have hT : T.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).subset fun p hp => hp.1
  have := hT.to_subtype
  let e : Fin (Nat.card T) ≃ T := (Finite.equivFin T).symm
  refine ⟨Nat.card T, fun j => mvpolyDetIdealDef hl (e j).1 (e j).2.1 (e j).2.2, ?_⟩
  intro F _ _ x v hx hn
  have hI : (mvpolyIdealDef_34 S) lead ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [mvpolyIdealDef_34, Ideal.span_le]
    rintro r (⟨i, rfl⟩ | ⟨s, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, (aeval_eq_lem_19 S)]
      exact hx.1 i
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [hn.2 s]
  have : (RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hpk⟩ := Ideal.exists_minimalPrimes_le hI
  have hΔ : (mvpolyMatrixDef_19 S).det ∉ p := by
    intro h
    apply hx.2.1
    have := hpk h
    rwa [RingHom.mem_ker, (det_aeval_eq_lem_2 S)] at this
  obtain ⟨j, hj⟩ := e.surjective ⟨p, hp, hΔ⟩
  refine ⟨j, ?_⟩
  have hle : (e j).1 ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [hj]; exact hpk
  exact alg_hom_eq_of_mvpoly_det_lem hl (e j).1 (e j).2.1 (e j).2.2 x hle

end aux_sym_5167.V.AuxNs417
