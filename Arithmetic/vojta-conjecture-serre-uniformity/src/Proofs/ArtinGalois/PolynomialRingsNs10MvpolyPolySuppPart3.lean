module

public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

namespace ArtinGaloisNs1836

variable {σ : Type}

def mvpolyPolySuppDef_88 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_mem_of_mvpoly_poly_lem_38 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    mvpolyPolySuppDef_88 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem supp_le_of_mvpoly_poly_lem_16 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_88 (P + Q) ≤ mvpolyPolySuppDef_88 P + mvpolyPolySuppDef_88 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_38 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_38 P _ Finset.subset_union_left, coeff_sum_mem_of_mvpoly_poly_lem_38 Q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_le_of_mvpoly_poly_lem_62 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_88 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_88 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_88]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supp_le_of_mvpoly_poly_lem_16 _ _).trans (Nat.add_le_add_left ih _)

theorem supp_le_lem_38 (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_88 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpolyPolySuppDef_88]
  · simp [mvpolyPolySuppDef_88, support_monomial, hc]

theorem mvpoly_poly_le_lem_294 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_88 (P * Q) ≤ mvpolyPolySuppDef_88 P * mvpolyPolySuppDef_88 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_poly_lem_62 _ _).trans ?_
  unfold mvpolyPolySuppDef_88
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_62 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, supp_le_lem_38, Int.natAbs_mul]

theorem mvpoly_poly_eq_lem_1250 : mvpolyPolySuppDef_88 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', supp_le_lem_38]
  rfl

theorem mvpoly_poly_abs_le_lem_18 (P : MvPolynomial σ ℤ) (k : ℕ) : mvpolyPolySuppDef_88 (P ^ k) ≤ mvpolyPolySuppDef_88 P ^ k := by
  induction k with
  | zero => simp [mvpoly_poly_eq_lem_1250]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mvpoly_poly_le_lem_294 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (h : g ≤ g') : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem mvpoly_poly_eq_lem_34 (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change mvpolyPolySuppDef_88 (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [mvpoly_poly_eq_lem_1250]
  exact Nat.one_le_two_pow

theorem artin_galois_prop_of_mvpoly_poly_lem_440 {g : ℕ} {c a : MvPolynomial σ ℤ} (hc : Bounded2 g c) (ha : Bounded2 g a) (m : ℕ) :
    Bounded2 (g + m * g) (c * a ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hc.1 ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ha.1))), ?_⟩
  change mvpolyPolySuppDef_88 (c * a ^ m) ≤ _
  refine (mvpoly_poly_le_lem_294 _ _).trans ((Nat.mul_le_mul hc.2 ((mvpoly_poly_abs_le_lem_18 _ _).trans
    (Nat.pow_le_pow_left ha.2 m))).trans (le_of_eq ?_))
  rw [← pow_mul, ← pow_add, Nat.mul_comm g m]

theorem coeff_prop_of_mvpoly_poly_lem_14 {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded2 g H) (k : ℕ) :
    Bounded2 g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  constructor
  · by_cases hk : k ≤ H.totalDegree
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_optionEquivLeft_add_le ℤ σ H k hk).trans hH.1)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, totalDegree_zero]
      · exact Nat.zero_le _
      · rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans_lt (Nat.lt_of_not_le hk)
  · refine le_trans ?_ hH.2
    have hinj : Function.Injective (Finsupp.optionElim k : (σ →₀ ℕ) → Option σ →₀ ℕ) := by
      intro d d' h
      ext i
      simpa using DFunLike.congr_fun h (some i)
    change ∑ d ∈ _, _ ≤ _
    simp_rw [optionEquivLeft_coeff_coeff]
    rw [← Finset.sum_image (f := fun u => (H.coeff u).natAbs) (fun d _ d' _ h => hinj h)]
    refine Finset.sum_le_sum_of_subset fun u hu => ?_
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hd
    exact mem_support_iff.mpr hd

theorem nat_deg_le_of_mvpoly_poly_lem_48 {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded2 g H) :
    (optionEquivLeft ℤ σ H).natDegree ≤ g := by
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree H none).trans hH.1

theorem artin_galois_prop_of_mvpoly_poly_lem_380 {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded2 g H) :
    PolynomialRingsNs1488 (g + g * g) (optionEquivLeft ℤ σ H).integralNormalization := by
  classical
  have hn := nat_deg_le_of_mvpoly_poly_lem_48 hH
  refine ⟨Polynomial.natDegree_integralNormalization.le.trans (hn.trans (Nat.le_add_right _ _)), fun k => ?_⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  · exact mvpoly_poly_eq_lem_34 _
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 (artin_galois_prop_of_mvpoly_poly_lem_440 (coeff_prop_of_mvpoly_poly_lem_14 hH k)
      (coeff_prop_of_mvpoly_poly_lem_14 hH _) _) (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hn)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ ((aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) : MvPolynomial σ ℤ →+* K) x = aeval (fun o : Option σ => o.elim x y) H := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o
    · rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
    · rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X]; simp

theorem inj_prop_lem_200 (E : ArtinGaloisNs758) :
    Function.Injective ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) :=
  E.indep.restrictScalars (K := ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))

theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g ≤ G' g ∧ G (g + g * g) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have core_arithmetic_le_of_exp_norm_lem : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact hle _)
  refine ⟨(core_arithmetic_le_of_exp_norm_lem 99 g).trans (hL.2 g), ?_⟩
  have hsq : g + g * g ≤ G g := by
    refine le_trans ?_ (hL.1.2 g)
    calc g + g * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc G (g + g * g) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hL.1.1 hsq
    _ ≤ G^[2] (G^[97] g) := (hL.1.1.iterate 2) (core_arithmetic_le_of_exp_norm_lem 97 g)
    _ = G^[99] g := (Function.iterate_add_apply G 2 97 g).symm
    _ ≤ G' g := hL.2 g

theorem mvpoly_poly_eq_lem_2186 (E : ArtinGaloisNs758) {x : E.K} (hx : x ∈ gen E.y) :
    ∃ ξ : FractionRing (MvPolynomial E.τ ℤ), IsFractionRing.lift (inj_prop_lem_200 E) ξ = x := by
  let φ : FractionRing (MvPolynomial E.τ ℤ) →+* E.K := IsFractionRing.lift (inj_prop_lem_200 E)
  let T : IntermediateField ℚ E.K := φ.fieldRange.toIntermediateField fun q => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
  have hle : gen E.y ≤ T := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact ⟨algebraMap _ _ (X i), by rw [IsFractionRing.lift_algebraMap]; simp⟩)
  exact RingHom.mem_fieldRange.mp (hle hx)

theorem artin_galois_exists_of_mvpoly_poly_lem_34 (E : ArtinGaloisNs758) {x : E.K} (hx : x ∈ gen E.y) {W : Polynomial (MvPolynomial E.τ ℤ)}
    (hW : W.Monic) (a : MvPolynomial E.τ ℤ)
    (hWx : W.eval₂ ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) (aeval E.y a * x) = 0) :
    ∃ q, W.eval q = 0 ∧ aeval E.y a * x = aeval E.y q := by
  obtain ⟨ξ, hξ⟩ := mvpoly_poly_eq_lem_2186 E hx
  have hφ : ∀ r, IsFractionRing.lift (inj_prop_lem_200 E)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) r) = aeval E.y r :=
    IsFractionRing.lift_algebraMap (inj_prop_lem_200 E)
  have h_step_hyp_49684 : W.eval₂ (algebraMap _ _)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) a * ξ) = 0 := by
    apply (IsFractionRing.lift (inj_prop_lem_200 E)).injective
    rw [Polynomial.hom_eval₂, map_mul, hφ, hξ, map_zero]
    convert hWx using 2
    exact RingHom.ext hφ
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (⟨W, hW, h_step_hyp_49684⟩ : IsIntegral (MvPolynomial E.τ ℤ) (algebraMap _ (FractionRing (MvPolynomial E.τ ℤ)) a * ξ))
  refine ⟨q, IsFractionRing.injective (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) ?_, ?_⟩
  · rw [map_zero, ← Polynomial.eval₂_at_apply, hq]
    exact h_step_hyp_49684
  · rw [← hφ q, hq, map_mul, hφ, hξ]

end ArtinGaloisNs1836

open ArtinGaloisNs1836 in
theorem mvpoly_poly_eq_lem_562 : IsArtinGaloisEqPred1146 := by
  intro G G' hL witt_subspace_prop_of_mvpoly_poly_lem_138 E g x hcard hx hxs
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hxs
  have hψ := inj_prop_lem_200 E
  have hP0 : optionEquivLeft ℤ E.τ H ≠ 0 := fun h =>
    h_ne_zero_hyp_280 ((optionEquivLeft ℤ E.τ).injective (h.trans (map_zero _).symm))
  have hPx := (polynomial_rings_eq_of_mvpoly_poly_lem_666 E.y x H).trans h_step_hyp_45232
  have IsPolyCoeffNatDegLePred6 : 1 ≤ (optionEquivLeft ℤ E.τ H).natDegree := by
    by_contra h
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp (Nat.lt_of_not_le h))
    rw [hC, Polynomial.eval₂_C] at hPx
    exact hP0 (by rw [hC, hψ (hPx.trans (map_zero _).symm), map_zero])
  have ha : aeval E.y (optionEquivLeft ℤ E.τ H).leadingCoeff ≠ 0 := fun h =>
    hP0 (Polynomial.leadingCoeff_eq_zero.mp (hψ (h.trans (map_zero _).symm)))
  obtain ⟨q, h_step_hyp_55964, hq⟩ := artin_galois_exists_of_mvpoly_poly_lem_34 E hx (Polynomial.monic_integralNormalization hP0)
    (optionEquivLeft ℤ E.τ H).leadingCoeff
    ((Polynomial.integralNormalization_eval₂_leadingCoeff_mul IsPolyCoeffNatDegLePred6 _ x).trans (by rw [hPx, mul_zero]))
  have hqb := witt_subspace_prop_of_mvpoly_poly_lem_138 (g + g * g) E.τ _ q (hcard.trans (Nat.le_add_right _ _))
    (Polynomial.monic_integralNormalization hP0) (artin_galois_prop_of_mvpoly_poly_lem_380 h_step_hyp_60686) h_step_hyp_55964
  obtain ⟨hg, hG⟩ := polynomial_rings_le_lem_1000 hL g
  exact ⟨q, _, witt_subspace_prop_of_mvpoly_poly_lem_190 hqb hG, witt_subspace_prop_of_mvpoly_poly_lem_190 (coeff_prop_of_mvpoly_poly_lem_14 h_step_hyp_60686 _) hg, ha, hq⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
