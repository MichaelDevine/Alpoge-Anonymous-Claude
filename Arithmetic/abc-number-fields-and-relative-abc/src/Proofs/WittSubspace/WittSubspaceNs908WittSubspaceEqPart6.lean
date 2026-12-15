import Proofs.WittSubspace.WittSubspaceNs908WittTeichmullerPrimePart2
import Proofs.WittSubspace.WittSubspaceNs908HomMatrixLinearEqPart2
import Proofs.WittSubspace.WittSubspaceNs908WittSubspaceEqPart5
import Proofs.WittSubspace.WittSubspaceNs908WittSubspaceNePart2

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 ackermannBound wittSumDef_2 absDef_464 polynomial_rings_eq_of_mvpoly_poly_lem_1040 IsWittLtPred4 wittSubspaceDef_96 absDef_12 witt_subspace_prop_of_prime_lem_34 witt_subspace_prop_of_prime_lem_40 witt_subspace_prop_of_prime_lem_82
  witt_prop_of_prime_lem_18
  witt_subspace_prop_lem_218 witt_subspace_eq_lem_3512 witt_subspace_prop_of_prime_lem_18)

namespace WittSubspaceNs1182

variable {ι : Type} {s : ℕ}

theorem witt_subspace_eq_of_mvpoly_poly_lem_102 {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S)
    (w : ι → ℕ) (E : ℕ)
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
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X,
      eval₂_monomial,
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
    have h_eq_hyp_9734 : ∀ l : ι, WittVector.truncate n
        (WittVector.map (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom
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
    calc WittVector.truncate n (WittVector.map
          (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom
          (wittMvpolyPolyDef_66 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n
                (absDef_464 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl l)) *
              WittVector.truncate n (wittSumDef_2 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n (ackermannBound n k τ l)))
                  (ρ i) := by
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
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n))).coeff
        m = 0 := by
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
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd),
            AlgHom.toRingHom_eq_coe,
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
    have hc : polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) n hn
        ((wittMvpolyPolyDef_66 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) n hn).toRingHom
          (wittMvpolyPolyDef_66 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, witt_prop_of_mvpoly_poly_lem]
    simp only [Function.comp_def, mvpoly_poly_coeff_eq_lem_106]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908.WittSubspaceNs1204

namespace WittSubspaceNs1192

theorem witt_subspace_prop_of_witt_prime_lem_28 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    WittJetPolynomials.LinearRecurrenceNs54 (schemesCurvesDef_280 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ) 0 m
      (WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
          (fun _ : Arithmetic2.E.WittSubspaceNs908.PolynomialRingsStruct44 ι Unit s => n)) c) := by
  have hk : ∀ x : MatrixLinearNs370.AlgClosureLoc6 p, algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
      (fun _ : Arithmetic2.E.WittSubspaceNs908.PolynomialRingsStruct44 ι Unit s => n)) x ∈
      (schemesCurvesDef_280 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact WittJetPolynomials.LinearRecurrenceNs54.IsAbelianHeightsLePred24 hk c

end WittSubspaceNs1192

open WittSubspaceNs1192 in
theorem witt_subspace_eq_lem_1848 : WittSubspaceNs1192 := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply witt_subspace_mem_lem_80
  have key : WittJetPolynomials.LinearRecurrenceNs54 (schemesCurvesDef_280 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ) (E i : ℤ) j
      (wittMvpolyPolyDef_66 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [wittMvpolyPolyDef_66, relativeLogHeight, mvpolyPolySuppDef_24]
    rw [← coe_eval₂Hom, map_sum]
    refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((witt_subspace_prop_of_witt_prime_lem_28 p n k τ j _).mul (witt_subspace_eq_of_witt_lem_48 _ _ _ (fun v => (Arithmetic2.E.WittSubspaceNs908.absDef_346 n k τ v : ℤ))
      fun v _ => witt_subspace_mem_lem_192 p _ n k τ v j)).core_arithmetic_eq_lem_216 ?_
    rw [zero_add, supp_sum_mem_lem_12, witt_subspace_prop_lem_286 (φ := Unit) (s := s) n k τ _ a
        (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ConstantTuple ConstantTuple.MatrixLinearNs1690 Arithmetic2.E.WittSubspaceNs908.WittSubspaceNs272
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 absDef_130 wittDef wittSubspaceDef_96 IsSubmoduleAbsLtPred IsSubmoduleAbsLePred12 polynomial_rings_eq_of_mvpoly_poly_lem_1040 WittSubspaceHomNs PrimeStruct134 PrimeStruct24 IsWittPrimeSuppEqZeroPred wittSubspaceDef_510
  wittSumDef_2 absDef_464)

theorem witt_subspace_exists_lem_84 : IsWittSubspaceEqPred974 := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn combinatoricsGraphDef_634 τ u p _ ρ E hτ hρ
  rintro _ ⟨B, val_fld_3706, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (MatrixLinearNs370.AlgClosureLoc6 p)
  have h_eq_hyp_7078 := fun l => Arithmetic2.E.WittSubspaceNs908.PolynomialRingsNs398.artin_galois_le_lem_42 (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound (m + 1) k τ) a ≤ E i :=
      fun i => (hρ i).2.1
  obtain ⟨dA, h_step_hyp_19754⟩ := (hΦ ι Unit (m + 1) s k hn τ p (MatrixLinearNs370.AlgClosureLoc6 p) A).2.2.1 k
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (supp_iff_lem_50.2 fun a ha => (sum_le_lem_1482 (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (h_eq_hyp_7078 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hA a ha)
            (Nat.cast_nonneg _))
        simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply,
            nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := factor_zeros_in_closed_ball (r := wittMvpolyPolyDef_66 p (m + 1) (relativeLogHeight (s := s) (m + 1) k τ E ρ u))
      (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (MatrixLinearNs370.AlgClosureLoc6 p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have exp_eventually_lem_18 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      wittSubspaceDef_510 (m + 1) k := by
    have tensorPower : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := tensorPower 4 (by norm_num)
    have h3 := tensorPower 3 (by norm_num)
    have h4 := tensorPower 1 (by norm_num)
    rw [wittSubspaceDef_510, polynomialRingsDef_772]
    nlinarith
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 2 * k ≤ polynomialRingsDef_150 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [polynomialRingsDef_150]
    omega
  generalize wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) k τ = Φ at dA h_step_hyp_19754 phi ⊢
  generalize hz : (Sum.elim (fun i => wittSumDef_2 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p)
      (m + 1) (E i))
    fun i => WittVector.map (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) m.succ_pos).toRingHom
      (wittMvpolyPolyDef_66 p (m + 1) (relativeLogHeight (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMvpolyPolyDef_66 p (m + 1) ρ) B) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun i => threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl i) *
        threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr i)) B) := by
    rw [witt_eq_lem_238, witt_eq_lem_238]
    refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun i => ?_) B
    have t := fun y => witt_eq_lem_228 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1))
          (mvpolyPolySuppDef_24 (s := s) (ackermannBound (m + 1) k τ) (E i) (ρ i))) :=
      WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [ArtinGaloisNs1088.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Submodule (MatrixLinearNs370.AlgClosureLoc6 p)
      (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ IsSubmoduleAbsLePred p _ _ (absDef_130 (m + 1) k τ) (wittSubspaceDef_510 (m + 1) k) ∧
          wittDef p _ (m + 1) k hn τ (wittSubspaceDef_510 (m + 1) k) (X * Φ A) ∈
        submoduleAbsDef_20 p _ (m + 1) (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p (m + 1) (relativeLogHeight (s := s) (m + 1) k τ E ρ u)) *
          IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_510 (m + 1) k : ℝ)) :=
    ⟨(IsSubmoduleAbsLePred p _ _ (absDef_130 (m + 1) k τ) (wittSubspaceDef_510 (m + 1) k) ⊓
      (submoduleAbsDef_20 p _ (m + 1) (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p (m + 1) (relativeLogHeight (s := s) (m + 1) k τ E ρ u)) *
        IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_510 (m + 1) k : ℝ))).comap ({
          toFun := wittDef p _ (m + 1) k hn τ (wittSubspaceDef_510 (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[MatrixLinearNs370.AlgClosureLoc6 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← IsConvexMeasureExistsPred82, e]
  refine MatrixLinearNs1690.matrix_linear_mem_of_mvpoly_poly_lem _ fun a ha => ?_
  have lo := supp_iff_lem_72.1 (witt_subspace_mem_lem_156 val_fld_3706).1 a ha
  have hi := supp_iff_lem_50.1 (witt_subspace_mem_lem_156 val_fld_3706).2 a ha
  obtain ⟨N, β, a', e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 matrix_linear_eq_lem_662).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have polynomial_rings_not_lem_24 := mul_le_mul_of_nonneg_left hi m0
  have prop_fld_1942 := (Nat.cast_le (α := ℝ)).2 exp_eventually_lem_18
  have witt_subspace_eq_lem_336 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have core_arithmetic_exists_lem_182 : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 polynomial_rings_not_lem_24 prop_fld_1942 dA h_step_hyp_19754 hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * wittSubspaceDef_510 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ wittSubspaceDef_510 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have convexMeasureDef_106 : (N' : ℝ) / (p : ℝ) ^ m = wittSubspaceDef_510 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have abelianHeightsDef_260 := witt_subspace_mem_lem_50 e2
  have complexAnalyticDef_38 : β * Φ A ∈ IsSubmoduleAbsLePred p _ _ (absDef_130 (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
      matrix_linear_le_lem_748 (by linarith) (witt_subspace_mem_lem_190 matrix_linear_eq_lem_8308 dA)
  rw [IsConvexMeasureExistsPred82, e1, mul_assoc]
  refine ⟨matrix_linear_le_lem_748 (by linarith) (witt_subspace_mem_lem_190 (witt_subspace_iff_lem_48.1 abelianHeightsDef_260) complexAnalyticDef_38), ?_⟩
  rw [wittDef, Nat.add_sub_cancel, hN', (law N N' _ _).1 abelianHeightsDef_260 (witt_subspace_iff_lem_48.2 complexAnalyticDef_38),
      (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1,
      ⟨supp_iff_lem_72.2 fun x hx => ?_, supp_iff_lem_50.2 fun x hx => ?_⟩, rfl⟩
    (matrix_linear_le_lem_748 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (witt_subspace_mem_lem_190 core_arithmetic_eq_lem_18972 h_step_hyp_19754)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), matrix_linear_eq_lem_9940]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), matrix_linear_eq_lem_9940]
    refine ((sum_le_lem_1482 (fun l => ?_) a).trans hi).trans (by exact_mod_cast matrix_linear_mem_of_mvpoly_poly_lem_134)
    unfold wittSubspaceDef_564
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end
