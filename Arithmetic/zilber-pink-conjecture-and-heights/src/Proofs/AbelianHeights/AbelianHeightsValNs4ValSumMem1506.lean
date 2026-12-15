import Mathlib
import Proofs.AbelianHeights.LRingAbelianHeights726
import Proofs.AbelianHeights.AbelianHeightsLogDerivNsLogDerivInjNeZero
import Proofs.CombinatoricsGraph.AbelianHeightsNs202CombinatoricsGraphEq
import Proofs.SchemesCurves.AbelianHeightsNs60SchemesCurvesEq
import Proofs.CoreArithmetic.LCoreArithmeticEq
import Proofs.AbelianHeights.AbelianHeightsRingNsRingMvpolyPolyPrime

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.L.AbelianHeightsValNs4

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem sum_mem_lem_1506 {towerBound : Type} [Field towerBound] [DecidableEq towerBound] {M : Type} [AddCommMonoid M]
    (l : towerBound) (T : (CoreArithmeticNs2748 l).toAffine.Point) (N : ℕ) (hN : addOrderOf T = N) (hN1 : 0 < N)
    (G : (CoreArithmeticNs2748 l).toAffine.Point → M) :
    ∑ᶠ S ∈ abelianHeightsDef_522 l (AddSubgroup.zmultiples T), G S = ∑ i ∈ Finset.Ioo 0 N, G (i • T) := by
  have hT : IsOfFinAddOrder T := by rw [← addOrderOf_pos_iff]; omega
  rw [← finsum_mem_coe_finset]
  symm
  apply finsum_mem_eq_of_bijOn (fun i : ℕ => i • T)
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi
      refine ⟨AddSubgroup.nsmul_mem_zmultiples T i, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro h0
      have := addOrderOf_le_of_nsmul_eq_zero hi.1 h0
      omega
    · intro i hi j hj hij
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi hj
      exact nsmul_injOn_Iio_addOrderOf (by simp only [Set.mem_Iio]; omega)
        (by simp only [Set.mem_Iio]; omega) hij
    · rintro S ⟨hS, hS0⟩
      rw [SetLike.mem_coe, hT.mem_zmultiples_iff_mem_range_addOrderOf] at hS
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      simp only [Finset.mem_range] at hi
      refine ⟨Nat.pos_of_ne_zero fun h0 => hS0 ?_, by omega⟩
      simp [h0]
  · intro i _; rfl

theorem abelian_heights_eq_lem_322 {A E : Type} [CommRing A] [Field E] (α : A →+* E) {u : A} (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  obtain ⟨U, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, U.inv_mul, map_one])

theorem deriv_eq_lem_686 {R : Type} [CommRing R] (l u : R) :
    (derivative (artinGaloisDef_1580 l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [artinGaloisDef_1580, derivative_mul, derivative_X, derivative_sub, derivative_C, derivative_one,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_zero]
  ring

theorem deriv_eq_lem_558 {R : Type} [CommRing R] (l u : R) : (artinGaloisDef_1580 l).eval u = u * (u - 1) * (u - l) := by
  simp [artinGaloisDef_1580]

section h_step_hyp_1542

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 core_arithmetic_le_lem_1694 : L} {hx : x1 ∈ O} {hy : core_arithmetic_le_lem_1694 ∈ O}

theorem abelian_heights_prop_lem_336 {E : Type} [Field E] [CharZero E] [DecidableEq E]
    (α : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* E) (N : ℕ) (hN1 : 0 < N)
    (hu2 : IsUnit (2 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)) (hu3 : IsUnit (3 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy))
    (h_step_hyp_32366 : IsUnit (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy))
    (hul : IsUnit (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (h_step_hyp_49774 : IsUnit (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy - 1))
    (x y : E) (h : (CoreArithmeticNs2748 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))).toAffine.Nonsingular x y)
    (h_step_hyp_30152 : addOrderOf (Point.some x y h) = N)
    (hX : ∀ i, 0 < i → i < N → wittSubspaceDef_1026 (i • Point.some x y h) = α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1)
    (i : Fin 5) :
    α (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N i) =
      derivCoeffSumDef (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) i := by
  have h_le_hyp_14824 : nat_deg_exists_lem (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = N := by rw [nat_deg_exists_lem, Nat.card_zmultiples, h_step_hyp_30152]
  have hsx : matrixLinearDef_1608 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy j).1 := by
    rw [matrixLinearDef_1608, sum_mem_lem_1506 _ _ N h_step_hyp_30152 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2]
  have core_arithmetic_eq_lem_1284 : lin_indep_iff_of_mvpoly_poly_lem (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (3 * α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy j).1 ^ 2 -
      2 * (1 + α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) * α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy j).1 + α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) := by
    rw [lin_indep_iff_of_mvpoly_poly_lem, sum_mem_lem_1506 _ _ N h_step_hyp_30152 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2, AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2.deriv_eq_lem_626]
  have polynomial_rings_eq_lem_2624 : matrix_linear_iff_of_mvpoly_poly_lem_2 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (2 * (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy j).1 *
      (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy j).1 - 1) * (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy j).1 - α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))) +
      α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy j).1 * (3 * α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy j).1 ^ 2 -
      2 * (1 + α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) * α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy j).1 + α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))) := by
    rw [matrix_linear_iff_of_mvpoly_poly_lem_2, sum_mem_lem_1506 _ _ N h_step_hyp_30152 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj
      rw [hX j hj.1 hj.2, AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2.deriv_eq_lem_626, AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2.deriv_eq_lem_446]
  have h_eq_hyp_3496 : IsUnit (27 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) := by
    have := hu3.pow 3; norm_num at this; exact this
  have h_eq_hyp_32 : IsUnit (9 * (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) ^ 2) := by
    have := (hu3.pow 2).mul (h_step_hyp_32366.pow 2)
    rwa [show (3 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) ^ 2 = 9 by norm_num] at this
  have e2 : α 2 = 2 := map_ofNat α 2
  have matrix_linear_eq_lem_9940 : α 3 = 3 := map_ofNat α 3
  have matrix_linear_eq_lem_662 : α 4 = 4 := map_ofNat α 4
  have matrix_linear_eq_lem_8308 : α 5 = 5 := map_ofNat α 5
  have h_eq_hyp_5750 : α 7 = 7 := map_ofNat α 7
  have core_arithmetic_eq_lem_2660 : α 9 = 9 := map_ofNat α 9
  have h_step_hyp_882 : α 27 = 27 := map_ofNat α 27
  have h2n : IsUnit (2 * (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) ^ 3) := hu2.mul (h_step_hyp_32366.pow 3)
  have hll : IsUnit (2 * abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy * (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy - 1)) := (hu2.mul hul).mul h_step_hyp_49774
  fin_cases i <;>
    simp [abelianHeightsDef_374, derivCoeffSumDef, P, p, Q, R, a, polynomial_rings_le_lem_2, hsx, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624, h_le_hyp_14824, derivAbsDef_2, deriv_eq_lem_686, deriv_eq_lem_558,
      abelian_heights_eq_lem_322 α hu3, abelian_heights_eq_lem_322 α h_step_hyp_32366, abelian_heights_eq_lem_322 α h_eq_hyp_3496, abelian_heights_eq_lem_322 α h_eq_hyp_32, abelian_heights_eq_lem_322 α h2n,
      abelian_heights_eq_lem_322 α hll, div_eq_mul_inv, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, h_eq_hyp_5750, core_arithmetic_eq_lem_2660, h_step_hyp_882]

end h_step_hyp_1542


section Val

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

abbrev IsValIffPred14 : ValuationSubring F := (w.valuation F).valuationSubring

theorem prime_spectrum_val_iff_lem (x : F) : Core.primeSpectrumPrimeSpectrumDef_4 w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.primeSpectrumPrimeSpectrumDef_4, NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ _
    (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w))

theorem prime_spectrum_val_iff_lem_2 (x : F) : Core.primeSpectrumPrimeSpectrumDef_4 w x < 1 ↔ w.valuation F x < 1 := by
  rw [Core.primeSpectrumPrimeSpectrumDef_4, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_lt_coe]
  exact WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem val_iff_of_prime_spectrum_lem_8 (x : F) : Core.primeSpectrumPrimeSpectrumDef_4 w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.primeSpectrumPrimeSpectrumDef_4, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem val_iff_lem_30 (x : F) : (IsValIffPred14 w).valuation x = 1 ↔ Core.primeSpectrumPrimeSpectrumDef_4 w x = 1 := by
  rw [prime_spectrum_val_iff_lem, ((w.valuation F).isEquiv_valuation_valuationSubring).eq_one_iff_eq_one]

theorem val_le_lem_146 (u : IsValIffPred14 w) (h : Core.primeSpectrumPrimeSpectrumDef_4 w (u : F) = 1) : IsUnit u :=
  (ValuationSubring.valuation_eq_one_iff _ u).2 ((val_iff_lem_30 w _).2 h)

theorem abelian_heights_eq_lem_2310 {a b : F} (h : Core.primeSpectrumPrimeSpectrumDef_4 w (a * b) = 1) (ha : Core.primeSpectrumPrimeSpectrumDef_4 w a ≤ 1)
    (hb : Core.primeSpectrumPrimeSpectrumDef_4 w b ≤ 1) : Core.primeSpectrumPrimeSpectrumDef_4 w a = 1 := by
  simp only [Core.primeSpectrumPrimeSpectrumDef_4, map_mul] at h ha hb ⊢
  have h0 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg a
  have h1 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg b
  nlinarith

def idealDef_162 (i : ℕ) : Ideal (IsValIffPred14 w) where
  carrier := {a | w.valuation F (a : F) ≤ WithZero.exp (-(i : ℤ))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact le_trans (Valuation.map_add _ _ _) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [show ((c * a : IsValIffPred14 w) : F) = (c : F) * a from rfl, map_mul]
    exact le_trans (mul_le_of_le_one_left' c.2) ha

theorem abelian_heights_mem_of_ideal_lem_2 {a : IsValIffPred14 w} (ha : a ∈ IsLocalRing.maximalIdeal (IsValIffPred14 w)) : a ∈ idealDef_162 w 1 := by
  have h := (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 ha
  show w.valuation F (a : F) ≤ WithZero.exp (-((1 : ℕ) : ℤ))
  refine (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 ?_
  rwa [← WithZero.exp_add, Nat.cast_one, neg_add_cancel, WithZero.exp_zero]

theorem abelian_heights_mem_lem_26 {i : ℕ} (hi : 1 ≤ i) {a b : IsValIffPred14 w} (ha : a ∈ idealDef_162 w i) (hb : b ∈ idealDef_162 w i) :
    a * b ∈ idealDef_162 w (i + 1) := by
  show w.valuation F ((a * b : IsValIffPred14 w) : F) ≤ _
  rw [show ((a * b : IsValIffPred14 w) : F) = (a : F) * b from rfl, map_mul]
  refine le_trans (mul_le_mul' ha hb) ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]
  push_cast; omega

theorem ideal_le_lem_54 (t : IsValIffPred14 w) (ht : (t : F) ≠ 0) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ a ∈ idealDef_162 w n, a ∈ Ideal.span {t ^ k} := by
  have core_arithmetic_eq_lem_15176 : w.valuation F (t : F) ≠ 0 := by simpa using ht
  refine ⟨(-((k : ℤ) * WithZero.log (w.valuation F (t : F)))).toNat + 1, by omega, fun a ha => ?_⟩
  have ha' : w.valuation F (a : F) ≤ w.valuation F ((t : F) ^ k) := by
    refine le_trans ha ?_
    rw [map_pow, ← WithZero.exp_log core_arithmetic_eq_lem_15176, ← WithZero.exp_nsmul, WithZero.exp_log core_arithmetic_eq_lem_15176,
      WithZero.exp_le_exp, nsmul_eq_mul]
    have := Int.self_le_toNat (-((k : ℤ) * WithZero.log (w.valuation F (t : F))))
    omega
  have abs_exists_of_submodule_lem_2 : ((t : F) ^ k) ≠ 0 := pow_ne_zero _ ht
  have hmem : (a : F) / (t : F) ^ k ∈ IsValIffPred14 w := by
    show w.valuation F _ ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 (by simpa using abs_exists_of_submodule_lem_2))).2 ha'
  refine (Ideal.mem_span_singleton').2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  show (a : F) / (t : F) ^ k * ((t ^ k : IsValIffPred14 w) : F) = a
  rw [show ((t ^ k : IsValIffPred14 w) : F) = (t : F) ^ k from rfl]
  field_simp

end Val

section Ring

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 core_arithmetic_le_lem_1694 : L} {hx : x1 ∈ O} {hy : core_arithmetic_le_lem_1694 ∈ O}

theorem mvpoly_poly_eq_lem_630 (p : MvPolynomial (Fin 2) O) :
    abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (algebraMap _ _ p) = mvpolyPolyIdealDef_180 O x1 core_arithmetic_le_lem_1694 hx hy p :=
  IsLocalization.lift_eq _ _

theorem mvpoly_poly_eq_lem_1656 (c : O) : algebraMap O (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) c =
    algebraMap (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (MvPolynomial.C c) := rfl

theorem abelian_heights_eq_lem_2286 (c : O) : abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (algebraMap O _ c) = c := by
  rw [mvpoly_poly_eq_lem_1656, mvpoly_poly_eq_lem_630]; simp [mvpolyPolyIdealDef_180]

theorem abelian_heights_eq_lem_740 (b : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (hb : IsUnit (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy b)) : IsUnit b := by
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).primeCompl b
  have hs : IsUnit (algebraMap _ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (s : MvPolynomial (Fin 2) O)) :=
    IsLocalization.map_units _ s
  have hp : p ∈ (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).primeCompl := by
    intro hmem
    have hu : IsUnit (mvpolyPolyIdealDef_180 O x1 core_arithmetic_le_lem_1694 hx hy p) := by
      rw [← mvpoly_poly_eq_lem_630, ← hps, map_mul]; exact hb.mul (hs.map _)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu (RingHom.mem_ker.1 hmem)
  have hpu := IsLocalization.map_units (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (⟨p, hp⟩ : (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).primeCompl)
  exact isUnit_of_mul_isUnit_left (show IsUnit (b * _) by rw [hps]; exact hpu)

theorem abelian_heights_prop_lem_104 (Q : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy → Prop) (hC : ∀ c : O, Q (algebraMap O _ c))
    (hX : Q (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) (hY : Q (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy))
    (matrix_linear_le_lem_250 : ∀ a b, Q a → Q b → Q (a + b)) (hmul : ∀ a b, Q a → Q b → Q (a * b))
    (log_height_le_lem_26 : ∀ a s, IsUnit s → Q s → Q (a * s) → Q a) (b : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) : Q b := by
  have hp : ∀ p : MvPolynomial (Fin 2) O, Q (algebraMap _ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [← mvpoly_poly_eq_lem_1656]; exact hC c
    | add p q hp hq => rw [map_add]; exact matrix_linear_le_lem_250 _ _ hp hq
    | mul_X p n hp =>
      rw [map_mul]; refine hmul _ _ hp ?_
      fin_cases n
      · exact hX
      · exact hY
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).primeCompl b
  exact log_height_le_lem_26 b _ (IsLocalization.map_units _ s) (hp _) (by rw [hps]; exact hp p)

theorem abelian_heights_eq_zero_lem_60 {A : Type} [CommRing A] (d : Derivation ℤ A A) {u : A} (hu : IsUnit u)
    (hd : d u = 0) : d (Ring.inverse u) = 0 := by
  have h1 : d (u * Ring.inverse u) = 0 := by
    rw [Ring.mul_inverse_cancel u hu, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul] at h1
  exact hu.mul_right_eq_zero.1 h1

theorem matrix_linear_eq_lem_192 {S : Type} [CommRing S] (h_mem_hyp_2934 h_step_hyp_49720 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* S) (J J' : Ideal S)
    (h_le_hyp_4674 : ∀ a b, a ∈ J → b ∈ J → a * b ∈ J') (hδ : ∀ b, h_mem_hyp_2934 b - h_step_hyp_49720 b ∈ J)
    (hO : ∀ c : O, h_mem_hyp_2934 (algebraMap O _ c) = h_step_hyp_49720 (algebraMap O _ c))
    (d1 d2 : Derivation ℤ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy))
    (h_step_hyp_4076 : IsAbelianHeightsPropPred20 (O := O) d1) (h_step_hyp_39212 : IsAbelianHeightsPropPred20 (O := O) d2)
    (h1x : d1 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) = 2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)
    (h_step_hyp_28336 : d1 (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) = derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy))
    (h_step_hyp_60530 : d2 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) = 0) (h_step_hyp_55360 : d2 (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) = 1)
    (hy2 : IsUnit (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) (l hh : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (hl : h_mem_hyp_2934 l = h_step_hyp_49720 l)
    (h1l : d1 l = 0) (h_ne_zero_hyp_236 : IsUnit (d2 l)) (h_step_hyp_32114 : h_mem_hyp_2934 hh = h_step_hyp_49720 hh) (h_step_hyp_9466 : IsUnit (d1 hh)) :
    ∀ b, h_mem_hyp_2934 b - h_step_hyp_49720 b ∈ J' := by
  obtain ⟨u, hu⟩ : ∃ u, u = h_step_hyp_49720 (Ring.inverse (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) *
      (h_mem_hyp_2934 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) - h_step_hyp_49720 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) := ⟨_, rfl⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, v = (h_mem_hyp_2934 (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) - h_step_hyp_49720 (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) -
      h_step_hyp_49720 (derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) * u := ⟨_, rfl⟩
  have hE : ∀ b, h_mem_hyp_2934 b - h_step_hyp_49720 b - h_step_hyp_49720 (d1 b) * u - h_step_hyp_49720 (d2 b) * v ∈ J' := by
    refine abelian_heights_prop_lem_104 _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c; rw [hO c, h_step_hyp_4076 c, h_step_hyp_39212 c]; simp
    · have h2 : h_step_hyp_49720 (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) * h_step_hyp_49720 (Ring.inverse (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hy2, map_one]
      have e : h_mem_hyp_2934 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) - h_step_hyp_49720 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) - h_step_hyp_49720 (d1 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) * u -
          h_step_hyp_49720 (d2 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) * v = 0 := by
        rw [h1x, h_step_hyp_60530, map_zero, hu]
        linear_combination (-(h_mem_hyp_2934 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) - h_step_hyp_49720 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy))) * h2
      rw [e]; exact J'.zero_mem
    · have e : h_mem_hyp_2934 (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) - h_step_hyp_49720 (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) - h_step_hyp_49720 (d1 (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) * u -
          h_step_hyp_49720 (d2 (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) * v = 0 := by
        rw [h_step_hyp_28336, h_step_hyp_55360, map_one, core_arithmetic_eq_lem_15176]; ring
      rw [e]; exact J'.zero_mem
    · intro a b ha hb
      have e : h_mem_hyp_2934 (a + b) - h_step_hyp_49720 (a + b) - h_step_hyp_49720 (d1 (a + b)) * u - h_step_hyp_49720 (d2 (a + b)) * v =
          (h_mem_hyp_2934 a - h_step_hyp_49720 a - h_step_hyp_49720 (d1 a) * u - h_step_hyp_49720 (d2 a) * v) +
            (h_mem_hyp_2934 b - h_step_hyp_49720 b - h_step_hyp_49720 (d1 b) * u - h_step_hyp_49720 (d2 b) * v) := by
        simp only [map_add]; ring
      rw [e]; exact J'.add_mem ha hb
    · intro a b ha hb
      have e : h_mem_hyp_2934 (a * b) - h_step_hyp_49720 (a * b) - h_step_hyp_49720 (d1 (a * b)) * u - h_step_hyp_49720 (d2 (a * b)) * v =
          h_step_hyp_49720 a * (h_mem_hyp_2934 b - h_step_hyp_49720 b - h_step_hyp_49720 (d1 b) * u - h_step_hyp_49720 (d2 b) * v) +
            h_step_hyp_49720 b * (h_mem_hyp_2934 a - h_step_hyp_49720 a - h_step_hyp_49720 (d1 a) * u - h_step_hyp_49720 (d2 a) * v) +
            (h_mem_hyp_2934 a - h_step_hyp_49720 a) * (h_mem_hyp_2934 b - h_step_hyp_49720 b) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [e]
      exact J'.add_mem (J'.add_mem (J'.mul_mem_left _ hb) (J'.mul_mem_left _ ha))
        (h_le_hyp_4674 _ _ (hδ a) (hδ b))
    · intro a s hs h_le_hyp_532 h_step_hyp_36642
      have e : h_step_hyp_49720 s * (h_mem_hyp_2934 a - h_step_hyp_49720 a - h_step_hyp_49720 (d1 a) * u - h_step_hyp_49720 (d2 a) * v) =
          (h_mem_hyp_2934 (a * s) - h_step_hyp_49720 (a * s) - h_step_hyp_49720 (d1 (a * s)) * u - h_step_hyp_49720 (d2 (a * s)) * v) -
            h_step_hyp_49720 a * (h_mem_hyp_2934 s - h_step_hyp_49720 s - h_step_hyp_49720 (d1 s) * u - h_step_hyp_49720 (d2 s) * v) -
            (h_mem_hyp_2934 a - h_step_hyp_49720 a) * (h_mem_hyp_2934 s - h_step_hyp_49720 s) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [← Ideal.unit_mul_mem_iff_mem _ (hs.map h_step_hyp_49720), e]
      exact J'.sub_mem (J'.sub_mem h_step_hyp_36642 (J'.mul_mem_left _ h_le_hyp_532)) (h_le_hyp_4674 _ _ (hδ a) (hδ s))
  have h_step_hyp_5540 : v ∈ J' := by
    have h := hE l
    rw [hl, h1l, map_zero, sub_self, zero_mul, sub_zero, zero_sub, neg_mem_iff] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (h_ne_zero_hyp_236.map h_step_hyp_49720)).1 h
  have h_mem_hyp_2420 : u ∈ J' := by
    have h := hE hh
    rw [h_step_hyp_32114, sub_self, zero_sub] at h
    have e : h_step_hyp_49720 (d1 hh) * u = -(-(h_step_hyp_49720 (d1 hh) * u) - h_step_hyp_49720 (d2 hh) * v) - h_step_hyp_49720 (d2 hh) * v := by ring
    refine (Ideal.unit_mul_mem_iff_mem _ (h_step_hyp_9466.map h_step_hyp_49720)).1 ?_
    rw [e]; exact J'.sub_mem (J'.neg_mem h) (J'.mul_mem_left _ h_step_hyp_5540)
  intro b
  have e : h_mem_hyp_2934 b - h_step_hyp_49720 b = (h_mem_hyp_2934 b - h_step_hyp_49720 b - h_step_hyp_49720 (d1 b) * u - h_step_hyp_49720 (d2 b) * v) + h_step_hyp_49720 (d1 b) * u +
      h_step_hyp_49720 (d2 b) * v := by ring
  rw [e]; exact J'.add_mem (J'.add_mem (hE b) (J'.mul_mem_left _ h_mem_hyp_2420)) (J'.mul_mem_left _ h_step_hyp_5540)

end Ring

section Sums

theorem sum_mem_lem_774 {A O : Type} [CommRing A] [CommRing O] (complex_analytic_eq_lem_248 : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : complex_analytic_eq_lem_248 b = 0) :
    ∑ j ∈ Finset.range (k + 1), α ((⇑complex_analytic_eq_lem_248)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) = α b := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, hb, AbelianHeightsNs446.G.AbelianHeightsNs202.polynomial_rings_eq_zero_lem_334, map_zero, zero_mul, zero_mul]]
  simp

theorem sum_mem_lem_1970 {A O : Type} [CommRing A] [CommRing O] (complex_analytic_eq_lem_248 : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : complex_analytic_eq_lem_248 b = 1) :
    ∑ j ∈ Finset.range (k + 2), α ((⇑complex_analytic_eq_lem_248)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) =
      α b + t := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hb,
      Derivation.map_one_eq_zero, AbelianHeightsNs446.G.AbelianHeightsNs202.polynomial_rings_eq_zero_lem_334, map_zero, zero_mul, zero_mul]]
  simp [hb]
  ring

theorem artin_galois_eq_lem_10566 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {x y x' y' : E}
    (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (ex : x = x') (mvpolyPolyMvpolyDef_202 : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst ex; subst mvpolyPolyMvpolyDef_202; rfl

end Sums

section TensorLiouvilleNs68

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem abelian_heights_prop_of_ideal_lem_2 {x1 core_arithmetic_le_lem_1694 : F} {hx : x1 ∈ IsValIffPred14 w} {hy : core_arithmetic_le_lem_1694 ∈ IsValIffPred14 w} (N k : ℕ) (schemes_curves_mem_lem_272 : 1 ≤ k)
    (β : IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy →+* IsValIffPred14 w)
    (complex_analytic_eq_lem_248 d1 matrix_exists_lem_224 : Derivation ℤ (IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy))
    (h_mem_hyp_1224 : IsValIffPred14 w) (matrix_linear_exists_lem_1318 : (h_mem_hyp_1224 : F) ≠ 0) (htm : h_mem_hyp_1224 ∈ IsLocalRing.maximalIdeal (IsValIffPred14 w))
    (h_mem_hyp_2992 : h_mem_hyp_1224 = β (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) - abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy))
    (ψ : IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy →+* IsValIffPred14 w ⧸ Ideal.span {h_mem_hyp_1224 ^ k})
    (hψ : ∀ b, ψ b = Ideal.Quotient.mk _ (∑ j ∈ Finset.range k,
      abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy ((⇑complex_analytic_eq_lem_248)^[j] b) * h_mem_hyp_1224 ^ j * Ring.inverse (j.factorial : IsValIffPred14 w)))
    (h_step_hyp_23794 : ∀ b, β b - abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy b ∈ IsLocalRing.maximalIdeal (IsValIffPred14 w))
    (h_step_hyp_62270 : ∀ c : IsValIffPred14 w, β (algebraMap (IsValIffPred14 w) _ c) = c) (h_step_hyp_36348 : β (abelianHeightsDef_168 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N) = 0)
    (prop_fld_2140 : IsAbelianHeightsPropPred20 (O := IsValIffPred14 w) complex_analytic_eq_lem_248) (h_discr_eq_hyp_4 : complex_analytic_eq_lem_248 (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = 1)
    (h_step_hyp_45474 : complex_analytic_eq_lem_248 (abelianHeightsDef_168 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N) = 0)
    (h_step_hyp_41414 : abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_168 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N) = 0)
    (h_step_hyp_4076 : IsAbelianHeightsPropPred20 (O := IsValIffPred14 w) d1) (h1x : d1 (mvpolyPolyDef_28 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = 2 * mvpolyPolyDef_1426 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy)
    (h_step_hyp_28336 : d1 (mvpolyPolyDef_1426 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = derivAbsDef_2 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy))
    (h1l : d1 (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = 0) (h_step_hyp_9466 : IsUnit (d1 (abelianHeightsDef_168 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N)))
    (h_step_hyp_58132 : IsAbelianHeightsPropPred20 (O := IsValIffPred14 w) matrix_exists_lem_224) (h_step_hyp_36608 : matrix_exists_lem_224 (mvpolyPolyDef_28 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = 0)
    (h_step_hyp_16196 : matrix_exists_lem_224 (mvpolyPolyDef_1426 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = 1) (h_ne_zero_hyp_236 : IsUnit (matrix_exists_lem_224 (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy)))
    (hy2 : IsUnit (2 * mvpolyPolyDef_1426 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy)) (b : IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) :
    β b - ∑ j ∈ Finset.range k, abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy ((⇑complex_analytic_eq_lem_248)^[j] b) * h_mem_hyp_1224 ^ j *
      Ring.inverse (j.factorial : IsValIffPred14 w) ∈ Ideal.span {h_mem_hyp_1224 ^ k} := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbase : ∀ b, (Ideal.Quotient.mk (Ideal.span {h_mem_hyp_1224 ^ (k' + 1)})).comp β b - ψ b ∈ (idealDef_162 w 1).map (Ideal.Quotient.mk (Ideal.span {h_mem_hyp_1224 ^ (k' + 1)})) := by
    intro b
    rw [RingHom.comp_apply, hψ, ← map_sub]
    apply Ideal.mem_map_of_mem
    apply abelian_heights_mem_of_ideal_lem_2
    rw [Finset.sum_range_succ']
    have hs : ∑ j ∈ Finset.range k', abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy ((⇑complex_analytic_eq_lem_248)^[j + 1] b) * h_mem_hyp_1224 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : IsValIffPred14 w) ∈ IsLocalRing.maximalIdeal (IsValIffPred14 w) :=
      Ideal.sum_mem _ fun j _ => by
        rw [pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ htm))
    have e : β b - (∑ j ∈ Finset.range k', abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy ((⇑complex_analytic_eq_lem_248)^[j + 1] b) * h_mem_hyp_1224 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : IsValIffPred14 w) + abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy ((⇑complex_analytic_eq_lem_248)^[0] b) * h_mem_hyp_1224 ^ 0 *
        Ring.inverse ((0 : ℕ).factorial : IsValIffPred14 w)) = (β b - abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy b) -
        ∑ j ∈ Finset.range k', abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy ((⇑complex_analytic_eq_lem_248)^[j + 1] b) * h_mem_hyp_1224 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : IsValIffPred14 w) := by
      simp; ring
    rw [e]; exact Ideal.sub_mem _ (h_step_hyp_23794 b) hs
  have core_arithmetic_eq_lem_7230 : ∀ i, 1 ≤ i → ∀ b, (Ideal.Quotient.mk (Ideal.span {h_mem_hyp_1224 ^ (k' + 1)})).comp β b - ψ b ∈
      (idealDef_162 w i).map (Ideal.Quotient.mk (Ideal.span {h_mem_hyp_1224 ^ (k' + 1)})) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hbase
    | succ i hi ih =>
      refine matrix_linear_eq_lem_192 ((Ideal.Quotient.mk (Ideal.span {h_mem_hyp_1224 ^ (k' + 1)})).comp β) ψ _ _ ?_ ih ?_ d1 matrix_exists_lem_224 h_step_hyp_4076 h_step_hyp_58132 h1x h_step_hyp_28336 h_step_hyp_36608 h_step_hyp_16196
        hy2 (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) (abelianHeightsDef_168 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N) ?_ h1l h_ne_zero_hyp_236 ?_ h_step_hyp_9466
      · intro a c ha hc
        obtain ⟨a', ha', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
        obtain ⟨c', hc', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc
        rw [← map_mul]; exact Ideal.mem_map_of_mem _ (abelian_heights_mem_lem_26 w hi ha' hc')
      · intro c
        rw [RingHom.comp_apply, h_step_hyp_62270, hψ, sum_mem_lem_774 _ _ _ _ _ (prop_fld_2140 c), abelian_heights_eq_lem_2286]
      · rw [RingHom.comp_apply, hψ]
        refine Ideal.Quotient.eq.2 ?_
        rcases k' with _ | k''
        · simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id, pow_zero,
            Nat.factorial_zero, Nat.cast_one, Ring.inverse_one, mul_one, ← h_mem_hyp_2992]
          exact Ideal.subset_span (by simp)
        · rw [sum_mem_lem_1970 _ _ _ _ _ h_discr_eq_hyp_4, show β (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) - (abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) + h_mem_hyp_1224) = 0 by rw [h_mem_hyp_2992]; ring]
          exact Ideal.zero_mem _
      · rw [RingHom.comp_apply, hψ, h_step_hyp_36348, sum_mem_lem_774 _ _ _ _ _ h_step_hyp_45474, h_step_hyp_41414]
  obtain ⟨n, hn1, hn⟩ := ideal_le_lem_54 w h_mem_hyp_1224 matrix_linear_exists_lem_1318 (k' + 1)
  obtain ⟨a, ha, hae⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (core_arithmetic_eq_lem_7230 n hn1 b)
  have h0 : (Ideal.Quotient.mk (Ideal.span {h_mem_hyp_1224 ^ (k' + 1)})) (β b) - ψ b = 0 := by
    rw [← RingHom.comp_apply (Ideal.Quotient.mk (Ideal.span {h_mem_hyp_1224 ^ (k' + 1)})) β, ← hae]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hn a ha)
  rw [hψ, ← map_sub] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end TensorLiouvilleNs68

end

end AbelianHeightsNs446.L.AbelianHeightsValNs4

namespace AbelianHeightsNs446.L

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.L.AbelianHeightsValNs4 NumberField IsDedekindDomain

theorem abelian_heights_le_lem_1054 (h_step_hyp_40614 : ValStruct48) (h_step_hyp_54536 : AbelianHeightsStruct212) (h_step_hyp_24140 : AbelianHeightsStruct) : ArtinGaloisNs94 := by
  intro F _ _ _ w N k convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 l' h_step_hyp_55438 h_step_hyp_30708 h h' val_fld_3076 h_step_hyp_30152 h_le_hyp_14824 h_step_hyp_8546 h_le_hyp_7358 hwk h_lt_hyp_2196 h_step_hyp_31528 h_step_hyp_50044
    h_step_hyp_62406 hdx hdy coeff_ne_zero_of_val_lem
  have hle : ∀ n : ℕ, Core.primeSpectrumPrimeSpectrumDef_4 w (n : F) ≤ 1 := fun n =>
    NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n
  have h_val_le_hyp_16 : Core.primeSpectrumPrimeSpectrumDef_4 w 2 ≤ 1 := by
    have := hle 2; rwa [Nat.cast_ofNat] at this
  have h2 : Core.primeSpectrumPrimeSpectrumDef_4 w 2 = 1 := abelian_heights_eq_lem_2310 w h_step_hyp_8546 h_val_le_hyp_16 (hle N)
  have hN1 : Core.primeSpectrumPrimeSpectrumDef_4 w (N : F) = 1 := abelian_heights_eq_lem_2310 w (by rwa [mul_comm] at h_step_hyp_8546) (hle N) h_val_le_hyp_16
  have h_mem_hyp_2976 : IsValEqPred4 (IsValIffPred14 w) convexMeasureDef_642 N := ⟨(val_iff_lem_30 w _).2 h_step_hyp_8546, (val_iff_lem_30 w _).2 h_le_hyp_7358,
    (val_iff_lem_30 w _).2 h_lt_hyp_2196, (val_iff_lem_30 w _).2 h_step_hyp_31528⟩
  obtain ⟨hx, hy, -, -, hy2, -, hxx, h_ne_zero_hyp_608, hmul⟩ := h_step_hyp_40614 F convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N (IsValIffPred14 w) val_fld_3076 h_step_hyp_30152 h_mem_hyp_2976
  obtain ⟨d1, h_step_hyp_4076, h1x, h_step_hyp_28336, h1l, -, h_step_hyp_41414, -, h_step_hyp_9466⟩ :=
    h_step_hyp_54536 F convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N (IsValIffPred14 w) val_fld_3076 h_step_hyp_30152 h_mem_hyp_2976 hx hy
  obtain ⟨⟨complex_analytic_eq_lem_248, prop_fld_2140, h_discr_eq_hyp_4, h_step_hyp_45474⟩, hΦ⟩ := h_step_hyp_24140 F convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N (IsValIffPred14 w) val_fld_3076 h_step_hyp_30152 h_mem_hyp_2976 hx hy
  obtain ⟨-, -, -, -, -, h_step_hyp_40776⟩ := hΦ complex_analytic_eq_lem_248 prop_fld_2140 h_discr_eq_hyp_4 h_step_hyp_45474
  have hc : ∀ (i : Fin 5) (j : ℕ),
      ((abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy ((⇑complex_analytic_eq_lem_248)^[j] (abelianHeightsDef_374 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N i)) : IsValIffPred14 w) : F) =
        MvPolynomial.aeval (derivCoeffSumDef convexMeasureDef_642 (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) := by
    intro i j
    have e := congrArg (PowerSeries.coeff j) (h_step_hyp_40776 i)
    simp only [AbelianHeightsNs446.G.wittSubspaceDef_46, PowerSeries.coeff_mk, RingHom.comp_apply] at e
    exact smul_right_injective F (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))) e
  have h_mem_hyp_1130 : h_step_hyp_55438 - x1 ∈ IsValIffPred14 w := le_of_lt ((prime_spectrum_val_iff_lem_2 w _).1 hdx)
  have h_mem_hyp_934 : h_step_hyp_30708 - core_arithmetic_le_lem_1694 ∈ IsValIffPred14 w := le_of_lt ((prime_spectrum_val_iff_lem_2 w _).1 hdy)
  have hx' : h_step_hyp_55438 ∈ IsValIffPred14 w := by simpa using (IsValIffPred14 w).add_mem _ _ hx h_mem_hyp_1130
  have hy' : h_step_hyp_30708 ∈ IsValIffPred14 w := by simpa using (IsValIffPred14 w).add_mem _ _ hy h_mem_hyp_934
  have h_step_hyp_62116 : (⟨h_step_hyp_55438, hx'⟩ : IsValIffPred14 w) - ⟨x1, hx⟩ ∈ IsLocalRing.maximalIdeal (IsValIffPred14 w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((prime_spectrum_val_iff_lem_2 w _).1 hdx)
  have h_step_hyp_32508 : (⟨h_step_hyp_30708, hy'⟩ : IsValIffPred14 w) - ⟨core_arithmetic_le_lem_1694, hy⟩ ∈ IsLocalRing.maximalIdeal (IsValIffPred14 w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((prime_spectrum_val_iff_lem_2 w _).1 hdy)
  have hres : (IsLocalRing.residue (IsValIffPred14 w)).comp (mvpolyPolyIdealDef_180 (IsValIffPred14 w) h_step_hyp_55438 h_step_hyp_30708 hx' hy') =
      (IsLocalRing.residue (IsValIffPred14 w)).comp (mvpolyPolyIdealDef_180 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [mvpolyPolyIdealDef_180]) (fun i => ?_)
    fin_cases i
    · simp only [RingHom.comp_apply, mvpolyPolyIdealDef_180, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 h_step_hyp_62116
    · simp only [RingHom.comp_apply, mvpolyPolyIdealDef_180, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 h_step_hyp_32508
  obtain ⟨β, hβ⟩ : ∃ β : IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy →+* IsValIffPred14 w,
      ∀ p, β (algebraMap _ _ p) = mvpolyPolyIdealDef_180 (IsValIffPred14 w) h_step_hyp_55438 h_step_hyp_30708 hx' hy' p :=
    ⟨IsLocalization.lift (M := (mvpolyPolyIdealDef_116 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy).primeCompl)
      (g := mvpolyPolyIdealDef_180 (IsValIffPred14 w) h_step_hyp_55438 h_step_hyp_30708 hx' hy') fun u =>
        (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 (by
          exact (RingHom.congr_fun hres u).symm.trans h0)),
     fun p => IsLocalization.lift_eq _ _⟩
  have h_step_hyp_62270 : ∀ c : IsValIffPred14 w, β (algebraMap (IsValIffPred14 w) _ c) = c := fun c => by
    rw [mvpoly_poly_eq_lem_1656, hβ]; simp [mvpolyPolyIdealDef_180]
  have h_step_hyp_41848 : β (mvpolyPolyDef_28 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = ⟨h_step_hyp_55438, hx'⟩ := by rw [mvpolyPolyDef_28, hβ]; simp [mvpolyPolyIdealDef_180]
  have h_step_hyp_11832 : β (mvpolyPolyDef_1426 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = ⟨h_step_hyp_30708, hy'⟩ := by rw [mvpolyPolyDef_1426, hβ]; simp [mvpolyPolyIdealDef_180]
  have h_step_hyp_23794 : ∀ b, β b - abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy b ∈ IsLocalRing.maximalIdeal (IsValIffPred14 w) := by
    have e : (IsLocalRing.residue (IsValIffPred14 w)).comp β =
        (IsLocalRing.residue (IsValIffPred14 w)).comp (abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) := by
      refine IsLocalization.ringHom_ext (mvpolyPolyIdealDef_116 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy).primeCompl (RingHom.ext fun p => ?_)
      simp only [RingHom.comp_apply, hβ, mvpoly_poly_eq_lem_630]
      exact RingHom.congr_fun hres p
    intro b; exact Ideal.Quotient.eq.1 (RingHom.congr_fun e b)
  obtain ⟨α, hα⟩ : ∃ α : IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy →+* F, α = (algebraMap (IsValIffPred14 w) F).comp β :=
    ⟨_, rfl⟩
  have h_step_hyp_14310 : ∀ b, α b = (β b : F) := fun b => by rw [hα]; rfl
  have hαx : α (mvpolyPolyDef_28 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = h_step_hyp_55438 := by rw [h_step_hyp_14310, h_step_hyp_41848]
  have h_step_hyp_14290 : α (mvpolyPolyDef_1426 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = h_step_hyp_30708 := by rw [h_step_hyp_14310, h_step_hyp_11832]
  have hxx' : h_step_hyp_55438 * (h_step_hyp_55438 - 1) ≠ 0 := by
    have := (hxx.map α).ne_zero
    rwa [map_mul, map_sub, map_one, hαx] at this
  have h_step_hyp_15086 : α (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = l' := by
    have e : α (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = h_step_hyp_55438 - h_step_hyp_30708 ^ 2 * (h_step_hyp_55438 * (h_step_hyp_55438 - 1))⁻¹ := by
      rw [abelianHeightsDef_64, map_sub, map_mul, map_pow, abelian_heights_eq_lem_322 α hxx, map_mul, map_sub, map_one, hαx, h_step_hyp_14290]
    have heq := h'.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [CoreArithmeticNs2748, polynomial_rings_le_lem_2] at heq
    have h_step_hyp_36740 : h_step_hyp_30708 ^ 2 = h_step_hyp_55438 * (h_step_hyp_55438 - 1) * (h_step_hyp_55438 - l') := by linear_combination heq
    rw [e, h_step_hyp_36740, mul_comm (h_step_hyp_55438 * (h_step_hyp_55438 - 1)) (h_step_hyp_55438 - l'), mul_assoc, mul_inv_cancel₀ hxx', mul_one]
    ring
  subst h_step_hyp_15086
  have h_exists_hyp_338 : ∀ i, 0 < i → i < N → ∃ hi : (CoreArithmeticNs2748 (α (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy))).toAffine.Nonsingular
      (α (absDef_172 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy i).1) (α (absDef_172 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy i).2),
      Point.some _ _ hi = i • Point.some h_step_hyp_55438 h_step_hyp_30708 h' := by
    intro i matrix_linear_eq_zero_lem_1390 convexMeasureDef_912
    obtain ⟨h1, hi, e⟩ := hmul F α i matrix_linear_eq_zero_lem_1390 convexMeasureDef_912
    exact ⟨hi, by rw [e, artin_galois_eq_lem_10566 h1 h' hαx h_step_hyp_14290]⟩
  have h_step_hyp_38152 : ∀ i, 0 < i → i < N →
      wittSubspaceDef_1026 (i • Point.some h_step_hyp_55438 h_step_hyp_30708 h') = α (absDef_172 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy i).1 := by
    intro i matrix_linear_eq_zero_lem_1390 convexMeasureDef_912; obtain ⟨hi, e⟩ := h_exists_hyp_338 i matrix_linear_eq_zero_lem_1390 convexMeasureDef_912; rw [← e]; rfl
  have h_step_hyp_10416 : ∀ b : IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy,
      Core.primeSpectrumPrimeSpectrumDef_4 w (algebraMap (IsValIffPred14 w) F (abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy b)) = 1 → IsUnit b :=
    fun b hb => abelian_heights_eq_lem_740 b (val_le_lem_146 w _ hb)
  have hu2 : IsUnit (2 : IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) :=
    h_step_hyp_10416 _ (by rw [map_ofNat, map_ofNat]; exact h2)
  have hu3 : IsUnit (3 : IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) :=
    h_step_hyp_10416 _ (by rw [map_ofNat, map_ofNat]; exact h_le_hyp_7358)
  have h_step_hyp_32366 : IsUnit (N : IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) :=
    h_step_hyp_10416 _ (by rw [map_natCast, map_natCast]; exact hN1)
  have hul : IsUnit (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) :=
    h_step_hyp_10416 _ (by rw [ValuationSubring.algebraMap_apply, h_ne_zero_hyp_608]; exact h_lt_hyp_2196)
  have h_step_hyp_49774 : IsUnit (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy - 1) := h_step_hyp_10416 _ (by
    rw [map_sub, map_one, map_sub, map_one, ValuationSubring.algebraMap_apply, h_ne_zero_hyp_608]
    have e := (NumberField.HeightOneSpectrum.adicAbv F w).map_sub (1 : F) convexMeasureDef_642
    show NumberField.HeightOneSpectrum.adicAbv F w (convexMeasureDef_642 - 1) = 1
    rw [← e]; exact h_step_hyp_31528)
  have h_eq_hyp_2118 := abelian_heights_prop_lem_336 α N (by omega) hu2 hu3 h_step_hyp_32366 hul h_step_hyp_49774 h_step_hyp_55438 h_step_hyp_30708 h' h_le_hyp_14824 h_step_hyp_38152
  have h_step_hyp_40678 : α (abelianHeightsDef_168 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N) = 0 := by
    obtain ⟨hi, e⟩ := h_exists_hyp_338 (N - 1) (by omega) (by omega)
    have hneg : (N - 1) • Point.some h_step_hyp_55438 h_step_hyp_30708 h' = -Point.some h_step_hyp_55438 h_step_hyp_30708 h' := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega), ← h_le_hyp_14824, addOrderOf_nsmul_eq_zero]
    rw [hneg, Point.neg_some] at e
    have ex := (Point.some.inj e).1
    rw [abelianHeightsDef_168, map_sub, ex, hαx, sub_self]
  have h_step_hyp_36348 : β (abelianHeightsDef_168 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N) = 0 := Subtype.ext (by rw [← h_step_hyp_14310, h_step_hyp_40678]; rfl)
  obtain ⟨h_mem_hyp_1224, h_mem_hyp_2992⟩ : ∃ h_mem_hyp_1224 : IsValIffPred14 w, h_mem_hyp_1224 = β (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) -
      abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) := ⟨_, rfl⟩
  have htF : (h_mem_hyp_1224 : F) = α (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) - convexMeasureDef_642 := by rw [h_mem_hyp_2992, ← h_ne_zero_hyp_608, h_step_hyp_14310]; rfl
  have htm : h_mem_hyp_1224 ∈ IsLocalRing.maximalIdeal (IsValIffPred14 w) := h_mem_hyp_2992 ▸ h_step_hyp_23794 _
  have matrix_linear_exists_lem_1318 : (h_mem_hyp_1224 : F) ≠ 0 := by rw [htF]; exact sub_ne_zero.2 coeff_ne_zero_of_val_lem
  have hk : IsUnit (k.factorial : IsValIffPred14 w) := val_le_lem_146 w _ (by
    rw [show ((k.factorial : IsValIffPred14 w) : F) = (k.factorial : F) from
      map_natCast (algebraMap (IsValIffPred14 w) F) _]; exact hwk)
  obtain ⟨ψ, hψ⟩ := AbelianHeightsNs446.G.poly_ideal_eq_lem_2 (IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) (IsValIffPred14 w) complex_analytic_eq_lem_248 (abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy)
    h_mem_hyp_1224 k hk
  obtain ⟨matrix_exists_lem_224, hdy, -⟩ := AbelianHeightsNs446.G.schemes_curves_eq_lem_3456 ℤ (MvPolynomial (Fin 2) (IsValIffPred14 w)) (IsSubmoduleIffPred42 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy)
    (mvpolyPolyIdealDef_116 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy).primeCompl ((MvPolynomial.pderiv 1).restrictScalars ℤ)
  have h_step_hyp_36608 : matrix_exists_lem_224 (mvpolyPolyDef_28 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = 0 := by rw [mvpolyPolyDef_28, hdy]; simp
  have h_step_hyp_16196 : matrix_exists_lem_224 (mvpolyPolyDef_1426 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = 1 := by rw [mvpolyPolyDef_1426, hdy]; simp
  have h_step_hyp_58132 : IsAbelianHeightsPropPred20 (O := IsValIffPred14 w) matrix_exists_lem_224 := fun c => by rw [mvpoly_poly_eq_lem_1656, hdy]; simp
  have h_ne_zero_hyp_236 : IsUnit (matrix_exists_lem_224 (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy)) := by
    have hinv : matrix_exists_lem_224 (Ring.inverse (mvpolyPolyDef_28 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy - 1))) = 0 :=
      abelian_heights_eq_zero_lem_60 matrix_exists_lem_224 hxx (by
        rw [Derivation.leibniz, map_sub, h_step_hyp_36608, Derivation.map_one_eq_zero]; simp)
    have e : matrix_exists_lem_224 (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy) = -(2 * mvpolyPolyDef_1426 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy *
        Ring.inverse (mvpolyPolyDef_28 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy - 1))) := by
      rw [abelianHeightsDef_64, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hinv, h_step_hyp_36608, h_step_hyp_16196]; simp; ring
    rw [e]; exact (hy2.mul (isUnit_ringInverse.2 hxx)).neg
  have hcong : ∀ b, β b - ∑ j ∈ Finset.range k, abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy ((⇑complex_analytic_eq_lem_248)^[j] b) * h_mem_hyp_1224 ^ j *
      Ring.inverse (j.factorial : IsValIffPred14 w) ∈ Ideal.span {h_mem_hyp_1224 ^ k} := by
    rcases Nat.eq_zero_or_pos k with core_arithmetic_exists_lem_758 | schemes_curves_mem_lem_272
    · subst core_arithmetic_exists_lem_758; intro b; simp
    exact abelian_heights_prop_of_ideal_lem_2 w N k schemes_curves_mem_lem_272 β complex_analytic_eq_lem_248 d1 matrix_exists_lem_224 h_mem_hyp_1224 matrix_linear_exists_lem_1318 htm h_mem_hyp_2992 ψ hψ h_step_hyp_23794 h_step_hyp_62270 h_step_hyp_36348 prop_fld_2140 h_discr_eq_hyp_4 h_step_hyp_45474 h_step_hyp_41414
      h_step_hyp_4076 h1x h_step_hyp_28336 h1l (abelian_heights_eq_lem_740 _ h_step_hyp_9466) h_step_hyp_58132 h_step_hyp_36608 h_step_hyp_16196 h_ne_zero_hyp_236 hy2
  have h_step_hyp_11662 : ∀ i, derivCoeffSumDef convexMeasureDef_642 (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)) i =
      ((abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_374 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N i) : IsValIffPred14 w) : F) := by
    intro i; have e := hc i 0
    simp only [Function.iterate_zero, id, MvPolynomial.aeval_X] at e; exact e.symm
  have h_step_hyp_27020 : ∀ i, derivCoeffSumDef (α (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some h_step_hyp_55438 h_step_hyp_30708 h')) i =
      ((β (abelianHeightsDef_374 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N i) : IsValIffPred14 w) : F) := fun i => by rw [← h_eq_hyp_2118, h_step_hyp_14310]
  have polynomial_rings_eq_lem_1442 : derivCoeffSumDef (α (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some h_step_hyp_55438 h_step_hyp_30708 h')) 0 -
      derivCoeffSumDef convexMeasureDef_642 (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)) 0 = (h_mem_hyp_1224 : F) := by
    rw [htF]; simp [derivCoeffSumDef]
  unfold Core.WittSubspaceNs48
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun i _ => ?_⟩
  · rw [h_step_hyp_11662]; exact (abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy _).2
  · rw [h_step_hyp_27020]; exact (β _).2
  · rw [polynomial_rings_eq_lem_1442]
    exact (prime_spectrum_val_iff_lem_2 w _).2 ((Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 htm)
  · rw [polynomial_rings_eq_lem_1442]
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (hcong (abelianHeightsDef_374 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N i))
    have h_sum_hyp_110 : algebraMap (IsValIffPred14 w) F (∑ j ∈ Finset.range k, abelianHeightsDef_700 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy
        ((⇑complex_analytic_eq_lem_248)^[j] (abelianHeightsDef_374 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy N i)) * h_mem_hyp_1224 ^ j * Ring.inverse (j.factorial : IsValIffPred14 w)) =
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (derivCoeffSumDef convexMeasureDef_642 (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (h_mem_hyp_1224 : F) ^ j / (j.factorial : F) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, map_mul, map_pow,
        abelian_heights_eq_lem_322 _ (AbelianHeightsNs446.G.AbelianHeightsNs202.combinatorics_graph_prop_lem_282 hk (by simp at hj; omega)), map_natCast,
        div_eq_mul_inv, ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, hc i j]
    have e : derivCoeffSumDef (α (abelianHeightsDef_64 (IsValIffPred14 w) x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some h_step_hyp_55438 h_step_hyp_30708 h')) i -
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (derivCoeffSumDef convexMeasureDef_642 (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (h_mem_hyp_1224 : F) ^ j / (j.factorial : F) =
        (c : F) * (h_mem_hyp_1224 : F) ^ k := by
      rw [h_step_hyp_27020, ← h_sum_hyp_110]
      have := congrArg (algebraMap (IsValIffPred14 w) F) hc'
      rw [map_mul, map_pow, map_sub] at this
      simp only [ValuationSubring.algebraMap_apply] at this ⊢
      rw [← this]
    rw [e]
    simp only [Core.primeSpectrumPrimeSpectrumDef_4, map_mul, map_pow]
    have schemes_curves_mem_lem_272 : NumberField.HeightOneSpectrum.adicAbv F w (k.factorial : F) = 1 := hwk
    have hc1 : NumberField.HeightOneSpectrum.adicAbv F w (c : F) ≤ 1 := (val_iff_of_prime_spectrum_lem_8 w _).2 c.2
    rw [schemes_curves_mem_lem_272, one_mul]
    exact mul_le_of_le_one_left (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc1

theorem abelian_heights_eq_lem_1568 : AbelianHeightsNs446.L.ArtinGaloisNs94 := abelian_heights_le_lem_1054 core_arithmetic_eq_lem_15576 core_arithmetic_eq_lem_1076 abelian_heights_eq_lem_1884

end AbelianHeightsNs446.L
