import Proofs.PolynomialRings.SMvpolyPolyFinrank
import Proofs.PolynomialRings.SCardLeMvpoly

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs1618.S
open MvPolynomial Set

theorem ncard_exists_lem_4 (iso : UniformPoints2.S.CardStruct2) : UniformPoints2.S.IsMvpolyPolyNcardExistsPred2 := by
  intro k _ _ _ ι _ δ T h
  classical
  refine ⟨_, (encard_image_le _ _).trans ?_, polynomial_rings_iff_lem_290 T, ?_⟩
  · obtain ⟨Ω, _, _, _, t, ht⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (t : ι → Ω), AlgebraicIndependent k t := ⟨_, _, _, inferInstance, _, propIndicator⟩
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    choose T' a b using fun I : Set ι => mvpoly_poly_exists_lem_76 T I t h
    refine (encard_le_encard fun p m => ?_).trans ((card_le_of_mvpoly_poly_lem_20 Finset.univ _ _ fun I : Set ι =>
      (encard_image_le (fun x : ι → Ω => RingHom.ker (aeval x : MvPolynomial ι k →ₐ[k] Ω)) _).trans (iso Ω ι (δ + 1) (T' I) (a I))).trans_eq ?_)
    · obtain ⟨I, x, e, q⟩ := convexMeasureDef_606 ht m
      refine mem_iUnion₂.2 ⟨I, Finset.mem_univ I, x, ?_, e.symm⟩
      rw [b I]
      exact q
    · rw [Finset.card_univ, Fintype.card_set, ← Nat.cast_mul, ← mul_pow]
      rfl
  · rintro _ ⟨p, m, rfl⟩
    have := m.1.1
    refine ⟨⟨p, Set.ext fun x => ⟨fun a => ⟨trivial, a⟩, fun a => a.2⟩⟩, nonempty_iff_ne_empty.2 fun e => this.one_notMem ((ideal_exists_of_mvpoly_poly_lem_12 p 1).1 (by simp [e])), fun A B z => ?_⟩
    exact (this.mem_or_mem ((ideal_exists_of_mvpoly_poly_lem_12 p _).1 z)).imp (ideal_exists_of_mvpoly_poly_lem_12 p A).2 (ideal_exists_of_mvpoly_poly_lem_12 p B).2
end UniformPoints2.PolynomialRingsNs1618.S
