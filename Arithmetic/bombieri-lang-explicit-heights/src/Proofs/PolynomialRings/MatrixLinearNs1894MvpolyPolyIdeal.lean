module
public import Proofs.MatrixLinear.FieldMatrixLinearNs1670

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894
open MvPolynomial Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.ConvexMeasureNs80 Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.Field

variable {S : System} {lead : S.B → S.σ}

theorem mvpoly_poly_ideal_prop_lem_2 (hl : S.IsWittSubspaceEqPred1426 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) [p.IsPrime]
    [CharZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))]
    (hp : p ∈ ((mvpolyPolyIdealDef_156 S) lead).minimalPrimes) (hΔ : (mvpolyPolyMatrixDef_102 S).det ∉ p) :
    (MatrixLinearNs1670 S) lead p ((algebraMap (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p)
      (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))).comp (Ideal.Quotient.mk p)) where
  val_fld_1102 := hl
  minimal := hp
  val_fld_1822 := hΔ
  ker r := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  mvpoly_poly_exists_lem_126 y := by
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) hb, h⟩

def mvpolyPolyDef_96 (hl : S.IsWittSubspaceEqPred1426 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((mvpolyPolyIdealDef_156 S) lead).minimalPrimes) (hΔ : (mvpolyPolyMatrixDef_102 S).det ∉ p) : S.ArtinGaloisNs80 lead :=
  haveI : p.IsPrime := hp.1.1
  haveI := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (mvpoly_poly_ideal_prop_lem_2 hl p hp hΔ).convexMeasureDef_26

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1246 (hl : S.IsWittSubspaceEqPred1426 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((mvpolyPolyIdealDef_156 S) lead).minimalPrimes) (hΔ : (mvpolyPolyMatrixDef_102 S).det ∉ p) {F : Type} [Field F]
    [CharZero F] (x : S.σ ⊕ S.ν → F) (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range (mvpolyPolyDef_96 hl p hp hΔ).X) →ₐ[ℚ] F,
      ∀ l, φ ((mvpolyPolyDef_96 hl p hp hΔ).gen l) = x l :=
  have : p.IsPrime := hp.1.1
  have := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (mvpoly_poly_ideal_prop_lem_2 hl p hp hΔ).matrix_linear_eq_of_mvpoly_poly_lem_40 x hx

end Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894

namespace Arithmetic2.V.PolynomialRingsNs106
open MvPolynomial Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.ConvexMeasureNs80 Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894 Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.Field

theorem mvpoly_poly_ideal_eq_lem_2 : MatrixLinearNs1894 := by
  intro S lead hl
  let T : Set (Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) :=
    {p | p ∈ ((mvpolyPolyIdealDef_156 S) lead).minimalPrimes ∧ (mvpolyPolyMatrixDef_102 S).det ∉ p}
  have hT : T.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).subset fun p hp => hp.1
  have := hT.to_subtype
  let e : Fin (Nat.card T) ≃ T := (Finite.equivFin T).symm
  refine ⟨Nat.card T, fun j => mvpolyPolyDef_96 hl (e j).1 (e j).2.1 (e j).2.2, ?_⟩
  intro F _ _ x v hx hn
  have hI : (mvpolyPolyIdealDef_156 S) lead ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [mvpolyPolyIdealDef_156, Ideal.span_le]
    rintro r (⟨i, rfl⟩ | ⟨s, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, (matrix_linear_eq_lem_2126 S)]
      exact hx.1 i
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [hn.2 s]
  have : (RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hpk⟩ := Ideal.exists_minimalPrimes_le hI
  have hΔ : (mvpolyPolyMatrixDef_102 S).det ∉ p := by
    intro h
    apply hx.2.1
    have := hpk h
    rwa [RingHom.mem_ker, (matrix_det_eq_of_mvpoly_poly_lem_32 S)] at this
  obtain ⟨j, hj⟩ := e.surjective ⟨p, hp, hΔ⟩
  refine ⟨j, ?_⟩
  have hle : (e j).1 ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [hj]; exact hpk
  exact polynomial_rings_eq_of_mvpoly_poly_lem_1246 hl (e j).1 (e j).2.1 (e j).2.2 x hle

end Arithmetic2.V.PolynomialRingsNs106
