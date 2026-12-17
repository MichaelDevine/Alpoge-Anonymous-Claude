module

public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

namespace AuxNs4068

variable {σ : Type}

def coeffSumDef_13 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_eq_of_mvpoly_lem_47 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    coeffSumDef_13 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem aux_le_lem_10104 (P Q : MvPolynomial σ ℤ) : coeffSumDef_13 (P + Q) ≤ coeffSumDef_13 P + coeffSumDef_13 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_47 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_eq_of_mvpoly_lem_47 P _ Finset.subset_union_left, coeff_sum_eq_of_mvpoly_lem_47 Q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_le_of_mvpoly_finset_lem_18 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSumDef_13 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSumDef_13 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSumDef_13]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (aux_le_lem_10104 _ _).trans (Nat.add_le_add_left ih _)

theorem aux_lem_23678 (m : σ →₀ ℕ) (c : ℤ) : coeffSumDef_13 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffSumDef_13]
  · simp [coeffSumDef_13, support_monomial, hc]

theorem le_of_mvpoly_lem_139 (P Q : MvPolynomial σ ℤ) : coeffSumDef_13 (P * Q) ≤ coeffSumDef_13 P * coeffSumDef_13 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_finset_lem_18 _ _).trans ?_
  unfold coeffSumDef_13
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_18 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, aux_lem_23678, Int.natAbs_mul]

theorem mvpoly_eq_lem_107 : coeffSumDef_13 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', aux_lem_23678]
  rfl

theorem le_of_mvpoly_lem_75 (P : MvPolynomial σ ℤ) (k : ℕ) : coeffSumDef_13 (P ^ k) ≤ coeffSumDef_13 P ^ k := by
  induction k with
  | zero => simp [mvpoly_eq_lem_107]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_139 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (h : g ≤ g') : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_sym_413 (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change coeffSumDef_13 (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [mvpoly_eq_lem_107]
  exact Nat.one_le_two_pow

theorem of_mvpoly_lem_456 {g : ℕ} {c a : MvPolynomial σ ℤ} (hc : aux_sym_388 g c) (ha : aux_sym_388 g a) (m : ℕ) :
    aux_sym_388 (g + m * g) (c * a ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hc.1 ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ha.1))), ?_⟩
  change coeffSumDef_13 (c * a ^ m) ≤ _
  refine (le_of_mvpoly_lem_139 _ _).trans ((Nat.mul_le_mul hc.2 ((le_of_mvpoly_lem_75 _ _).trans
    (Nat.pow_le_pow_left ha.2 m))).trans (le_of_eq ?_))
  rw [← pow_mul, ← pow_add, Nat.mul_comm g m]

theorem coeff_of_mvpoly_option_lem_2 {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : aux_sym_388 g H) (k : ℕ) :
    aux_sym_388 g ((optionEquivLeft ℤ σ H).coeff k) := by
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

theorem poly_le_of_mvpoly_option_lem_4 {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : aux_sym_388 g H) :
    (optionEquivLeft ℤ σ H).natDegree ≤ g := by
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree H none).trans hH.1

theorem of_mvpoly_option_lem_27 {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : aux_sym_388 g H) :
    AuxNs4315 (g + g * g) (optionEquivLeft ℤ σ H).integralNormalization := by
  classical
  have hn := poly_le_of_mvpoly_option_lem_4 hH
  refine ⟨Polynomial.natDegree_integralNormalization.le.trans (hn.trans (Nat.le_add_right _ _)), fun k => ?_⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  · exact aux_sym_413 _
  · refine aux_sym_6714 (of_mvpoly_lem_456 (coeff_of_mvpoly_option_lem_2 hH k)
      (coeff_of_mvpoly_option_lem_2 hH _) _) (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hn)

theorem aeval_eval_of_mvpoly_lem_8 {K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ ((aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) : MvPolynomial σ ℤ →+* K) x = aeval (fun o : Option σ => o.elim x y) H := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o
    · rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
    · rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X]; simp

theorem aux_lem_24769 (E : AuxNs1828) :
    Function.Injective ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) :=
  E.indep.restrictScalars (K := ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))

theorem aux_le_lem_5447 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g ≤ G' g ∧ G (g + g * g) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have aux_sym_6565 : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact hle _)
  refine ⟨(aux_sym_6565 99 g).trans (hL.2 g), ?_⟩
  have hsq : g + g * g ≤ G g := by
    refine le_trans ?_ (hL.1.2 g)
    calc g + g * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc G (g + g * g) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hL.1.1 hsq
    _ ≤ G^[2] (G^[97] g) := (hL.1.1.iterate 2) (aux_sym_6565 97 g)
    _ = G^[99] g := (Function.iterate_add_apply G 2 97 g).symm
    _ ≤ G' g := hL.2 g

theorem mvpoly_localization_eq_lem_7 (E : AuxNs1828) {x : E.K} (hx : x ∈ gen E.y) :
    ∃ ξ : FractionRing (MvPolynomial E.τ ℤ), IsFractionRing.lift (aux_lem_24769 E) ξ = x := by
  let φ : FractionRing (MvPolynomial E.τ ℤ) →+* E.K := IsFractionRing.lift (aux_lem_24769 E)
  let T : IntermediateField ℚ E.K := φ.fieldRange.toIntermediateField fun q => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
  have hle : gen E.y ≤ T := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact ⟨algebraMap _ _ (X i), by rw [IsFractionRing.lift_algebraMap]; simp⟩)
  exact RingHom.mem_fieldRange.mp (hle hx)

theorem aeval_eval_eq_zero_of_mvpoly_lem_5 (E : AuxNs1828) {x : E.K} (hx : x ∈ gen E.y) {W : Polynomial (MvPolynomial E.τ ℤ)}
    (hW : W.Monic) (a : MvPolynomial E.τ ℤ)
    (hWx : W.eval₂ ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) (aeval E.y a * x) = 0) :
    ∃ q, W.eval q = 0 ∧ aeval E.y a * x = aeval E.y q := by
  obtain ⟨ξ, hξ⟩ := mvpoly_localization_eq_lem_7 E hx
  have hφ : ∀ r, IsFractionRing.lift (aux_lem_24769 E)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) r) = aeval E.y r :=
    IsFractionRing.lift_algebraMap (aux_lem_24769 E)
  have h_step_43989 : W.eval₂ (algebraMap _ _)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) a * ξ) = 0 := by
    apply (IsFractionRing.lift (aux_lem_24769 E)).injective
    rw [Polynomial.hom_eval₂, map_mul, hφ, hξ, map_zero]
    convert hWx using 2
    exact RingHom.ext hφ
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (⟨W, hW, h_step_43989⟩ : IsIntegral (MvPolynomial E.τ ℤ) (algebraMap _ (FractionRing (MvPolynomial E.τ ℤ)) a * ξ))
  refine ⟨q, IsFractionRing.injective (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) ?_, ?_⟩
  · rw [map_zero, ← Polynomial.eval₂_at_apply, hq]
    exact h_step_43989
  · rw [← hφ q, hq, map_mul, hφ, hξ]

end AuxNs4068

open AuxNs4068 in
theorem aux_lem_7071 : auxDef_7526 := by
  intro G G' hL aux_sym_5102 E g x hcard hx hxs
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hxs
  have hψ := aux_lem_24769 E
  have hP0 : optionEquivLeft ℤ E.τ H ≠ 0 := fun h =>
    h_step_8519 ((optionEquivLeft ℤ E.τ).injective (h.trans (map_zero _).symm))
  have hPx := (aeval_eval_of_mvpoly_lem_8 E.y x H).trans h_step_39941
  have aux_sym_8921 : 1 ≤ (optionEquivLeft ℤ E.τ H).natDegree := by
    by_contra h
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp (Nat.lt_of_not_le h))
    rw [hC, Polynomial.eval₂_C] at hPx
    exact hP0 (by rw [hC, hψ (hPx.trans (map_zero _).symm), map_zero])
  have ha : aeval E.y (optionEquivLeft ℤ E.τ H).leadingCoeff ≠ 0 := fun h =>
    hP0 (Polynomial.leadingCoeff_eq_zero.mp (hψ (h.trans (map_zero _).symm)))
  obtain ⟨q, h_step_49558, hq⟩ := aeval_eval_eq_zero_of_mvpoly_lem_5 E hx (Polynomial.monic_integralNormalization hP0)
    (optionEquivLeft ℤ E.τ H).leadingCoeff
    ((Polynomial.integralNormalization_eval₂_leadingCoeff_mul aux_sym_8921 _ x).trans (by rw [hPx, mul_zero]))
  have hqb := aux_sym_5102 (g + g * g) E.τ _ q (hcard.trans (Nat.le_add_right _ _))
    (Polynomial.monic_integralNormalization hP0) (of_mvpoly_option_lem_27 h_step_53716) h_step_49558
  obtain ⟨hg, hG⟩ := aux_le_lem_5447 hL g
  exact ⟨q, _, aux_sym_6714 hqb hG, aux_sym_6714 (coeff_of_mvpoly_option_lem_2 h_step_53716 _) hg, ha, hq⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs32
