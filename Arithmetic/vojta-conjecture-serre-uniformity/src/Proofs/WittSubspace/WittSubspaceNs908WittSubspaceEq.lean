import Proofs.WittSubspace.WittSubspaceNs908WittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs908PolynomialRingsEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 ackermannBound wittSumDef_2 absDef_464 polynomial_rings_eq_of_mvpoly_poly_lem_1040 IsWittLtPred4 wittSubspaceDef_96 absDef_12 witt_subspace_prop_of_prime_lem_34 witt_subspace_prop_of_prime_lem_40 witt_subspace_prop_of_prime_lem_82 witt_prop_of_prime_lem_18
  witt_subspace_prop_lem_218 witt_subspace_eq_lem_3512 witt_subspace_prop_of_prime_lem_18)

namespace WittSubspaceNs1182

variable {ι : Type} {s : ℕ}

theorem witt_subspace_eq_of_mvpoly_poly_lem_102 {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S) (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) (pt : PolynomialRingsStruct44 ι Unit s → S)
    (b : ℕ → S) (hb : ∀ k, b k * pt coreArithmeticDef_1746 ^ k = 1) :
    eval₂ f (fun l => pt (Sum.inl l) * b (w l)) U = b E * eval₂ f pt (mvpolyPolySuppDef_24 (s := s) w E U) := by
  classical
  have h1 : pt coreArithmeticDef_1746 * b 1 = 1 := by rw [mul_comm, ← pow_one (pt coreArithmeticDef_1746), hb]
  have hu : IsUnit (pt coreArithmeticDef_1746) := ⟨⟨pt coreArithmeticDef_1746, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [mvpolyPolySuppDef_24, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ E := hE a ha
  have hm : ∀ i, b (w i) ^ (a i) * pt coreArithmeticDef_1746 ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt coreArithmeticDef_1746 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b E * pt coreArithmeticDef_1746 ^ (E - Finsupp.weight w a) * pt coreArithmeticDef_1746 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b E * pt coreArithmeticDef_1746 ^ (E - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X, eval₂_monomial,
    eval₂_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem witt_prop_of_mvpoly_poly_lem (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    {σ τ : Type} (g : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) :
    (WittVector.map (p := p) g.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map (C : K →+* MvPolynomial τ K) := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  simp only [RingHom.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact g.commutes _

end WittSubspaceNs1182

open WittSubspaceNs1182 in
theorem witt_coeff_eq_lem_90 : WittSubspaceNs1182 := by
  intro ι κ _ _ n s k hn τ u p _ ρ E hE i j hj
  constructor
  · have matrix_linear_mem_lem_1702 : ∀ x y : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply matrix_linear_mem_lem_1702
    have h_eq_hyp_9734 : ∀ l : ι, WittVector.truncate n (WittVector.map (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom
        (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l)) =
        WittVector.truncate n (absDef_464 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl l)) *
          WittVector.truncate n (wittSumDef_2 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n (ackermannBound n k τ l)) := by
      intro l
      rw [← map_mul, witt_subspace_prop_of_prime_lem_34]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [threeSiteGhzOrWittVar, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, wittSubspaceDef_96, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom
          (wittMvpolyPolyDef_66 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n (absDef_464 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl l)) *
              WittVector.truncate n (wittSumDef_2 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n (ackermannBound n k τ l))) (ρ i) := by
          rw [wittMvpolyPolyDef_66, eval₂_comp_left, eval₂_comp_left, witt_prop_of_mvpoly_poly_lem]
          simp only [Function.comp_def, h_eq_hyp_9734]
      _ = WittVector.truncate n (wittSumDef_2 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n (E i)) *
            eval₂ ((WittVector.truncate n).comp (WittVector.map C))
              (⇑(WittVector.truncate n) ∘ absDef_464 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n)
              (mvpolyPolySuppDef_24 (s := s) (ackermannBound n k τ) (E i) (ρ i)) :=
          witt_subspace_eq_of_mvpoly_poly_lem_102 _ (ackermannBound n k τ) (E i) (ρ i) (hE i)
            (⇑(WittVector.truncate n) ∘ absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) n)
            (fun IsCoreArithmeticLePred110 => WittVector.truncate n (wittSumDef_2 p (MatrixLinearNs370.AlgClosureLoc6 p) n IsCoreArithmeticLePred110))
            (fun IsCoreArithmeticLePred110 => by
              simp only [Function.comp_apply, witt_subspace_prop_of_prime_lem_40]
              exact witt_prop_of_prime_lem_18 p n hn IsCoreArithmeticLePred110)
      _ = _ := by rw [map_mul, eval₂_comp_left]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n))).coeff m = 0 := by
      intro m h
      exact WittVector.one_coeff_eq_of_pos p _ m h
    have hd : ∀ m, (1 : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n))).coeff m = 0 ∨
        (IsWittLtPred4 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (witt_subspace_prop_of_prime_lem_18 p _ n)
      · exact Or.inl (h1 m h)
    have mvpoly_poly_coeff_eq_lem_106 : ∀ l : PolynomialRingsStruct44 ι Unit s, WittVector.map (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) n hn).toRingHom
        (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι Unit s => n) (MatrixLinearNs370.AlgClosureLoc6 p) l) = absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [witt_subspace_prop_of_prime_lem_34]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact witt_subspace_eq_lem_3512 _ n hn _ (fun h => by
            have := congrArg (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι Unit s => n) => v.1.1) h
            simp [coreArithmeticDef_1746, absDef_12] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + IsWittLtPred4 p (MatrixLinearNs370.AlgClosureLoc6 p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        simp only [threeSiteGhzOrWittVar, IsWittLtPred4, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact witt_subspace_prop_lem_218 _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact witt_subspace_eq_lem_3512 _ n hn _ (fun h => by
              have := congrArg (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι Unit s => n) => v.1.2) h
              simp [absDef_12] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [witt_subspace_prop_of_prime_lem_82]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact witt_subspace_eq_lem_3512 _ n hn _ (fun h => by
            have := congrArg (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι Unit s => n) => v.1.1) h
            simp [coreArithmeticDef_1746, absDef_12] at this)
        · rw [dif_neg hm, map_zero]
    have hr : wittMvpolyPolyDef_66 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i) =
        eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι Unit s => n) (MatrixLinearNs370.AlgClosureLoc6 p))
          (mvpolyPolySuppDef_24 (s := s) (ackermannBound n k τ) (E i) (ρ i)) := rfl
    have hc : polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) n hn ((wittMvpolyPolyDef_66 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) n hn).toRingHom
          (wittMvpolyPolyDef_66 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, witt_prop_of_mvpoly_poly_lem]
    simp only [Function.comp_def, mvpoly_poly_coeff_eq_lem_106]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
