import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation2
import Proofs.Weierstrass.WeierstrassPolyRingHomInjective
import Proofs.Derivation.DerivationPolyPowerSeriesEq
import Proofs.Derivation.DerivationKaehlerLinearMapEq
import Proofs.General.AuxLemmas66
import Proofs.Weierstrass.WeierstrassValuationDerivation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.L.WeierstrassNumberFieldNs10

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem finset_sum_eq_lem_123 {aux_sym_1797 : Type} [Field aux_sym_1797] [DecidableEq aux_sym_1797] {M : Type} [AddCommMonoid M]
    (l : aux_sym_1797) (T : (aux_sym_7379 l).toAffine.Point) (N : ℕ) (hN : addOrderOf T = N) (hN1 : 0 < N)
    (G : (aux_sym_7379 l).toAffine.Point → M) :
    ∑ᶠ S ∈ auxDef_8330 l (AddSubgroup.zmultiples T), G S = ∑ i ∈ Finset.Ioo 0 N, G (i • T) := by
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

theorem eq_of_ring_hom_lem_55 {A E : Type} [CommRing A] [Field E] (α : A →+* E) {u : A} (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  obtain ⟨U, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, U.inv_mul, map_one])

theorem eval_eq_lem_104 {R : Type} [CommRing R] (l u : R) :
    (derivative (aux_sym_10732 l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [aux_sym_10732, derivative_mul, derivative_X, derivative_sub, derivative_C, derivative_one,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_zero]
  ring

theorem eval_eq_lem_82 {R : Type} [CommRing R] (l u : R) : (aux_sym_10732 l).eval u = u * (u - 1) * (u - l) := by
  simp [aux_sym_10732]

section h_step_1310

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 aux_sym_2778 : L} {hx : x1 ∈ O} {hy : aux_sym_2778 ∈ O}

theorem of_ring_hom_lem_102 {E : Type} [Field E] [CharZero E] [DecidableEq E]
    (α : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* E) (N : ℕ) (hN1 : 0 < N)
    (hu2 : IsUnit (2 : aux_sym_7019 O x1 aux_sym_2778 hx hy)) (hu3 : IsUnit (3 : aux_sym_7019 O x1 aux_sym_2778 hx hy))
    (h_step_28530 : IsUnit (N : aux_sym_7019 O x1 aux_sym_2778 hx hy))
    (hul : IsUnit (aux_sym_966 O x1 aux_sym_2778 hx hy)) (h_step_44067 : IsUnit (aux_sym_966 O x1 aux_sym_2778 hx hy - 1))
    (x y : E) (h : (aux_sym_7379 (α (aux_sym_966 O x1 aux_sym_2778 hx hy))).toAffine.Nonsingular x y)
    (h_step_26621 : addOrderOf (Point.some x y h) = N)
    (hX : ∀ i, 0 < i → i < N → aux_sym_10735 (i • Point.some x y h) = α (auxDef_4087 O x1 aux_sym_2778 hx hy i).1)
    (i : Fin 5) :
    α (finsetEvalSumDef O x1 aux_sym_2778 hx hy N i) =
      aux_sym_2737 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) i := by
  have h_step_53778 : aux_sym_61 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = N := by rw [aux_sym_61, Nat.card_zmultiples, h_step_26621]
  have hsx : aux_sym_10903 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, α (auxDef_4087 O x1 aux_sym_2778 hx hy j).1 := by
    rw [aux_sym_10903, finset_sum_eq_lem_123 _ _ N h_step_26621 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2]
  have aux_sym_799 : aux_decl_162 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (3 * α (auxDef_4087 O x1 aux_sym_2778 hx hy j).1 ^ 2 -
      2 * (1 + α (aux_sym_966 O x1 aux_sym_2778 hx hy)) * α (auxDef_4087 O x1 aux_sym_2778 hx hy j).1 + α (aux_sym_966 O x1 aux_sym_2778 hx hy)) := by
    rw [aux_decl_162, finset_sum_eq_lem_123 _ _ N h_step_26621 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2, aux_sym_8266.V.WeierstrassPolyNs4.eval_eq_lem_97]
  have aux_sym_4050 : aux_decl_177 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (2 * (α (auxDef_4087 O x1 aux_sym_2778 hx hy j).1 *
      (α (auxDef_4087 O x1 aux_sym_2778 hx hy j).1 - 1) * (α (auxDef_4087 O x1 aux_sym_2778 hx hy j).1 - α (aux_sym_966 O x1 aux_sym_2778 hx hy))) +
      α (auxDef_4087 O x1 aux_sym_2778 hx hy j).1 * (3 * α (auxDef_4087 O x1 aux_sym_2778 hx hy j).1 ^ 2 -
      2 * (1 + α (aux_sym_966 O x1 aux_sym_2778 hx hy)) * α (auxDef_4087 O x1 aux_sym_2778 hx hy j).1 + α (aux_sym_966 O x1 aux_sym_2778 hx hy))) := by
    rw [aux_decl_177, finset_sum_eq_lem_123 _ _ N h_step_26621 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj
      rw [hX j hj.1 hj.2, aux_sym_8266.V.WeierstrassPolyNs4.eval_eq_lem_97, aux_sym_8266.V.WeierstrassPolyNs4.eval_eq_lem_71]
  have h_step_19903 : IsUnit (27 : aux_sym_7019 O x1 aux_sym_2778 hx hy) := by
    have := hu3.pow 3; norm_num at this; exact this
  have h_step_256 : IsUnit (9 * (N : aux_sym_7019 O x1 aux_sym_2778 hx hy) ^ 2) := by
    have := (hu3.pow 2).mul (h_step_28530.pow 2)
    rwa [show (3 : aux_sym_7019 O x1 aux_sym_2778 hx hy) ^ 2 = 9 by norm_num] at this
  have e2 : α 2 = 2 := map_ofNat α 2
  have aux_sym_7858 : α 3 = 3 := map_ofNat α 3
  have aux_sym_755 : α 4 = 4 := map_ofNat α 4
  have aux_sym_6595 : α 5 = 5 := map_ofNat α 5
  have h_step_33036 : α 7 = 7 := map_ofNat α 7
  have aux_sym_1340 : α 9 = 9 := map_ofNat α 9
  have h_step_725 : α 27 = 27 := map_ofNat α 27
  have h2n : IsUnit (2 * (N : aux_sym_7019 O x1 aux_sym_2778 hx hy) ^ 3) := hu2.mul (h_step_28530.pow 3)
  have hll : IsUnit (2 * aux_sym_966 O x1 aux_sym_2778 hx hy * (aux_sym_966 O x1 aux_sym_2778 hx hy - 1)) := (hu2.mul hul).mul h_step_44067
  fin_cases i <;>
    simp [finsetEvalSumDef, aux_sym_2737, P, p, Q, R, a, aux_decl_67, hsx, aux_sym_799, aux_sym_4050, h_step_53778, evalDef_4, eval_eq_lem_104, eval_eq_lem_82,
      eq_of_ring_hom_lem_55 α hu3, eq_of_ring_hom_lem_55 α h_step_28530, eq_of_ring_hom_lem_55 α h_step_19903, eq_of_ring_hom_lem_55 α h_step_256, eq_of_ring_hom_lem_55 α h2n,
      eq_of_ring_hom_lem_55 α hll, div_eq_mul_inv, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, h_step_33036, aux_sym_1340, h_step_725]

end h_step_1310


section Val

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

abbrev aux_sym_3723 : ValuationSubring F := (w.valuation F).valuationSubring

theorem aux_iff_lem_1111 (x : F) : Core.numberFieldDef_19 w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.numberFieldDef_19, NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ _
    (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w))

theorem aux_iff_lem_1285 (x : F) : Core.numberFieldDef_19 w x < 1 ↔ w.valuation F x < 1 := by
  rw [Core.numberFieldDef_19, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_lt_coe]
  exact WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem aux_iff_lem_308 (x : F) : Core.numberFieldDef_19 w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.numberFieldDef_19, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem aux_iff_lem_114 (x : F) : (aux_sym_3723 w).valuation x = 1 ↔ Core.numberFieldDef_19 w x = 1 := by
  rw [aux_iff_lem_1111, ((w.valuation F).isEquiv_valuation_valuationSubring).eq_one_iff_eq_one]

theorem aux_lem_16346 (u : aux_sym_3723 w) (h : Core.numberFieldDef_19 w (u : F) = 1) : IsUnit u :=
  (ValuationSubring.valuation_eq_one_iff _ u).2 ((aux_iff_lem_114 w _).2 h)

theorem aux_eq_lem_11926 {a b : F} (h : Core.numberFieldDef_19 w (a * b) = 1) (ha : Core.numberFieldDef_19 w a ≤ 1)
    (hb : Core.numberFieldDef_19 w b ≤ 1) : Core.numberFieldDef_19 w a = 1 := by
  simp only [Core.numberFieldDef_19, map_mul] at h ha hb ⊢
  have h0 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg a
  have h1 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg b
  nlinarith

def valuationIdealExpDef (i : ℕ) : Ideal (aux_sym_3723 w) where
  carrier := {a | w.valuation F (a : F) ≤ WithZero.exp (-(i : ℤ))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact le_trans (Valuation.map_add _ _ _) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [show ((c * a : aux_sym_3723 w) : F) = (c : F) * a from rfl, map_mul]
    exact le_trans (mul_le_of_le_one_left' c.2) ha

theorem mem_of_local_ring_lem {a : aux_sym_3723 w} (ha : a ∈ IsLocalRing.maximalIdeal (aux_sym_3723 w)) : a ∈ valuationIdealExpDef w 1 := by
  have h := (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 ha
  show w.valuation F (a : F) ≤ WithZero.exp (-((1 : ℕ) : ℤ))
  refine (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 ?_
  rwa [← WithZero.exp_add, Nat.cast_one, neg_add_cancel, WithZero.exp_zero]

theorem aux_mem_lem_416 {i : ℕ} (hi : 1 ≤ i) {a b : aux_sym_3723 w} (ha : a ∈ valuationIdealExpDef w i) (hb : b ∈ valuationIdealExpDef w i) :
    a * b ∈ valuationIdealExpDef w (i + 1) := by
  show w.valuation F ((a * b : aux_sym_3723 w) : F) ≤ _
  rw [show ((a * b : aux_sym_3723 w) : F) = (a : F) * b from rfl, map_mul]
  refine le_trans (mul_le_mul' ha hb) ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]
  push_cast; omega

theorem ideal_le_lem_20 (t : aux_sym_3723 w) (ht : (t : F) ≠ 0) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ a ∈ valuationIdealExpDef w n, a ∈ Ideal.span {t ^ k} := by
  have aux_sym_6589 : w.valuation F (t : F) ≠ 0 := by simpa using ht
  refine ⟨(-((k : ℤ) * WithZero.log (w.valuation F (t : F)))).toNat + 1, by omega, fun a ha => ?_⟩
  have ha' : w.valuation F (a : F) ≤ w.valuation F ((t : F) ^ k) := by
    refine le_trans ha ?_
    rw [map_pow, ← WithZero.exp_log aux_sym_6589, ← WithZero.exp_nsmul, WithZero.exp_log aux_sym_6589,
      WithZero.exp_le_exp, nsmul_eq_mul]
    have := Int.self_le_toNat (-((k : ℤ) * WithZero.log (w.valuation F (t : F))))
    omega
  have aux_sym_3163 : ((t : F) ^ k) ≠ 0 := pow_ne_zero _ ht
  have hmem : (a : F) / (t : F) ^ k ∈ aux_sym_3723 w := by
    show w.valuation F _ ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 (by simpa using aux_sym_3163))).2 ha'
  refine (Ideal.mem_span_singleton').2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  show (a : F) / (t : F) ^ k * ((t ^ k : aux_sym_3723 w) : F) = a
  rw [show ((t ^ k : aux_sym_3723 w) : F) = (t : F) ^ k from rfl]
  field_simp

end Val

section Ring

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 aux_sym_2778 : L} {hx : x1 ∈ O} {hy : aux_sym_2778 ∈ O}

theorem alg_hom_eq_of_mvpoly_lem_5 (p : MvPolynomial (Fin 2) O) :
    aux_sym_9029 O x1 aux_sym_2778 hx hy (algebraMap _ _ p) = aux_sym_8985 O x1 aux_sym_2778 hx hy p :=
  IsLocalization.lift_eq _ _

theorem mvpoly_alg_hom_lem_17 (c : O) : algebraMap O (aux_sym_7019 O x1 aux_sym_2778 hx hy) c =
    algebraMap (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy) (MvPolynomial.C c) := rfl

theorem alg_hom_eq_lem_286 (c : O) : aux_sym_9029 O x1 aux_sym_2778 hx hy (algebraMap O _ c) = c := by
  rw [mvpoly_alg_hom_lem_17, alg_hom_eq_of_mvpoly_lem_5]; simp [aux_sym_8985]

theorem aux_lem_7546 (b : aux_sym_7019 O x1 aux_sym_2778 hx hy) (hb : IsUnit (aux_sym_9029 O x1 aux_sym_2778 hx hy b)) : IsUnit b := by
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (aux_sym_5665 O x1 aux_sym_2778 hx hy).primeCompl b
  have hs : IsUnit (algebraMap _ (aux_sym_7019 O x1 aux_sym_2778 hx hy) (s : MvPolynomial (Fin 2) O)) :=
    IsLocalization.map_units _ s
  have hp : p ∈ (aux_sym_5665 O x1 aux_sym_2778 hx hy).primeCompl := by
    intro hmem
    have hu : IsUnit (aux_sym_8985 O x1 aux_sym_2778 hx hy p) := by
      rw [← alg_hom_eq_of_mvpoly_lem_5, ← hps, map_mul]; exact hb.mul (hs.map _)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu (RingHom.mem_ker.1 hmem)
  have hpu := IsLocalization.map_units (aux_sym_7019 O x1 aux_sym_2778 hx hy) (⟨p, hp⟩ : (aux_sym_5665 O x1 aux_sym_2778 hx hy).primeCompl)
  exact isUnit_of_mul_isUnit_left (show IsUnit (b * _) by rw [hps]; exact hpu)

theorem of_alg_hom_lem_36 (Q : aux_sym_7019 O x1 aux_sym_2778 hx hy → Prop) (hC : ∀ c : O, Q (algebraMap O _ c))
    (hX : Q (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) (hY : Q (aux_sym_10926 O x1 aux_sym_2778 hx hy))
    (aux_sym_1264 : ∀ a b, Q a → Q b → Q (a + b)) (hmul : ∀ a b, Q a → Q b → Q (a * b))
    (aux_sym_2075 : ∀ a s, IsUnit s → Q s → Q (a * s) → Q a) (b : aux_sym_7019 O x1 aux_sym_2778 hx hy) : Q b := by
  have hp : ∀ p : MvPolynomial (Fin 2) O, Q (algebraMap _ (aux_sym_7019 O x1 aux_sym_2778 hx hy) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [← mvpoly_alg_hom_lem_17]; exact hC c
    | add p q hp hq => rw [map_add]; exact aux_sym_1264 _ _ hp hq
    | mul_X p n hp =>
      rw [map_mul]; refine hmul _ _ hp ?_
      fin_cases n
      · exact hX
      · exact hY
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (aux_sym_5665 O x1 aux_sym_2778 hx hy).primeCompl b
  exact aux_sym_2075 b _ (IsLocalization.map_units _ s) (hp _) (by rw [hps]; exact hp p)

theorem eq_zero_of_derivation_lem_30 {A : Type} [CommRing A] (d : Derivation ℤ A A) {u : A} (hu : IsUnit u)
    (hd : d u = 0) : d (Ring.inverse u) = 0 := by
  have h1 : d (u * Ring.inverse u) = 0 := by
    rw [Ring.mul_inverse_cancel u hu, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul] at h1
  exact hu.mul_right_eq_zero.1 h1

theorem aux_sym_302 {S : Type} [CommRing S] (h_step_37974 h_step_44019 : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* S) (J J' : Ideal S)
    (h_step_16957 : ∀ a b, a ∈ J → b ∈ J → a * b ∈ J') (hδ : ∀ b, h_step_37974 b - h_step_44019 b ∈ J)
    (hO : ∀ c : O, h_step_37974 (algebraMap O _ c) = h_step_44019 (algebraMap O _ c))
    (d1 d2 : Derivation ℤ (aux_sym_7019 O x1 aux_sym_2778 hx hy) (aux_sym_7019 O x1 aux_sym_2778 hx hy))
    (h_step_3590 : derivationAlgHomDef_27 (O := O) d1) (h_step_34653 : derivationAlgHomDef_27 (O := O) d2)
    (h1x : d1 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) = 2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)
    (h_step_25047 : d1 (aux_sym_10926 O x1 aux_sym_2778 hx hy) = evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy))
    (h_step_53569 : d2 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) = 0) (h_step_49017 : d2 (aux_sym_10926 O x1 aux_sym_2778 hx hy) = 1)
    (hy2 : IsUnit (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)) (l hh : aux_sym_7019 O x1 aux_sym_2778 hx hy) (hl : h_step_37974 l = h_step_44019 l)
    (h1l : d1 l = 0) (h_step_7046 : IsUnit (d2 l)) (h_step_28323 : h_step_37974 hh = h_step_44019 hh) (h_step_8310 : IsUnit (d1 hh)) :
    ∀ b, h_step_37974 b - h_step_44019 b ∈ J' := by
  obtain ⟨u, hu⟩ : ∃ u, u = h_step_44019 (Ring.inverse (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)) *
      (h_step_37974 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) - h_step_44019 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) := ⟨_, rfl⟩
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, v = (h_step_37974 (aux_sym_10926 O x1 aux_sym_2778 hx hy) - h_step_44019 (aux_sym_10926 O x1 aux_sym_2778 hx hy)) -
      h_step_44019 (evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) * u := ⟨_, rfl⟩
  have hE : ∀ b, h_step_37974 b - h_step_44019 b - h_step_44019 (d1 b) * u - h_step_44019 (d2 b) * v ∈ J' := by
    refine of_alg_hom_lem_36 _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c; rw [hO c, h_step_3590 c, h_step_34653 c]; simp
    · have h2 : h_step_44019 (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy) * h_step_44019 (Ring.inverse (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hy2, map_one]
      have e : h_step_37974 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) - h_step_44019 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) - h_step_44019 (d1 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) * u -
          h_step_44019 (d2 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) * v = 0 := by
        rw [h1x, h_step_53569, map_zero, hu]
        linear_combination (-(h_step_37974 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) - h_step_44019 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy))) * h2
      rw [e]; exact J'.zero_mem
    · have e : h_step_37974 (aux_sym_10926 O x1 aux_sym_2778 hx hy) - h_step_44019 (aux_sym_10926 O x1 aux_sym_2778 hx hy) - h_step_44019 (d1 (aux_sym_10926 O x1 aux_sym_2778 hx hy)) * u -
          h_step_44019 (d2 (aux_sym_10926 O x1 aux_sym_2778 hx hy)) * v = 0 := by
        rw [h_step_25047, h_step_49017, map_one, aux_sym_6589]; ring
      rw [e]; exact J'.zero_mem
    · intro a b ha hb
      have e : h_step_37974 (a + b) - h_step_44019 (a + b) - h_step_44019 (d1 (a + b)) * u - h_step_44019 (d2 (a + b)) * v =
          (h_step_37974 a - h_step_44019 a - h_step_44019 (d1 a) * u - h_step_44019 (d2 a) * v) +
            (h_step_37974 b - h_step_44019 b - h_step_44019 (d1 b) * u - h_step_44019 (d2 b) * v) := by
        simp only [map_add]; ring
      rw [e]; exact J'.add_mem ha hb
    · intro a b ha hb
      have e : h_step_37974 (a * b) - h_step_44019 (a * b) - h_step_44019 (d1 (a * b)) * u - h_step_44019 (d2 (a * b)) * v =
          h_step_44019 a * (h_step_37974 b - h_step_44019 b - h_step_44019 (d1 b) * u - h_step_44019 (d2 b) * v) +
            h_step_44019 b * (h_step_37974 a - h_step_44019 a - h_step_44019 (d1 a) * u - h_step_44019 (d2 a) * v) +
            (h_step_37974 a - h_step_44019 a) * (h_step_37974 b - h_step_44019 b) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [e]
      exact J'.add_mem (J'.add_mem (J'.mul_mem_left _ hb) (J'.mul_mem_left _ ha))
        (h_step_16957 _ _ (hδ a) (hδ b))
    · intro a s hs h_step_1917 h_step_32338
      have e : h_step_44019 s * (h_step_37974 a - h_step_44019 a - h_step_44019 (d1 a) * u - h_step_44019 (d2 a) * v) =
          (h_step_37974 (a * s) - h_step_44019 (a * s) - h_step_44019 (d1 (a * s)) * u - h_step_44019 (d2 (a * s)) * v) -
            h_step_44019 a * (h_step_37974 s - h_step_44019 s - h_step_44019 (d1 s) * u - h_step_44019 (d2 s) * v) -
            (h_step_37974 a - h_step_44019 a) * (h_step_37974 s - h_step_44019 s) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [← Ideal.unit_mul_mem_iff_mem _ (hs.map h_step_44019), e]
      exact J'.sub_mem (J'.sub_mem h_step_32338 (J'.mul_mem_left _ h_step_1917)) (h_step_16957 _ _ (hδ a) (hδ s))
  have h_step_4865 : v ∈ J' := by
    have h := hE l
    rw [hl, h1l, map_zero, sub_self, zero_mul, sub_zero, zero_sub, neg_mem_iff] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (h_step_7046.map h_step_44019)).1 h
  have h_step_31377 : u ∈ J' := by
    have h := hE hh
    rw [h_step_28323, sub_self, zero_sub] at h
    have e : h_step_44019 (d1 hh) * u = -(-(h_step_44019 (d1 hh) * u) - h_step_44019 (d2 hh) * v) - h_step_44019 (d2 hh) * v := by ring
    refine (Ideal.unit_mul_mem_iff_mem _ (h_step_8310.map h_step_44019)).1 ?_
    rw [e]; exact J'.sub_mem (J'.neg_mem h) (J'.mul_mem_left _ h_step_4865)
  intro b
  have e : h_step_37974 b - h_step_44019 b = (h_step_37974 b - h_step_44019 b - h_step_44019 (d1 b) * u - h_step_44019 (d2 b) * v) + h_step_44019 (d1 b) * u +
      h_step_44019 (d2 b) * v := by ring
  rw [e]; exact J'.add_mem (J'.add_mem (hE b) (J'.mul_mem_left _ h_step_31377)) (J'.mul_mem_left _ h_step_4865)

end Ring

section Sums

theorem finset_sum_eq_of_derivation_lem {A O : Type} [CommRing A] [CommRing O] (aux_sym_2868 : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : aux_sym_2868 b = 0) :
    ∑ j ∈ Finset.range (k + 1), α ((⇑aux_sym_2868)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) = α b := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, hb, aux_sym_8266.G.AuxNs2443.aux_lem_21324, map_zero, zero_mul, zero_mul]]
  simp

theorem finset_sum_mem_of_derivation_lem_5 {A O : Type} [CommRing A] [CommRing O] (aux_sym_2868 : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : aux_sym_2868 b = 1) :
    ∑ j ∈ Finset.range (k + 2), α ((⇑aux_sym_2868)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) =
      α b + t := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hb,
      Derivation.map_one_eq_zero, aux_sym_8266.G.AuxNs2443.aux_lem_21324, map_zero, zero_mul, zero_mul]]
  simp [hb]
  ring

theorem eq_of_weierstrass_lem_98 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {x y x' y' : E}
    (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (ex : x = x') (aux_sym_5223 : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst ex; subst aux_sym_5223; rfl

end Sums

section AuxNs1940

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem ideal_finset_mem_of_derivation_lem {x1 aux_sym_2778 : F} {hx : x1 ∈ aux_sym_3723 w} {hy : aux_sym_2778 ∈ aux_sym_3723 w} (N k : ℕ) (aux_sym_6640 : 1 ≤ k)
    (β : aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy →+* aux_sym_3723 w)
    (aux_sym_2868 d1 aux_sym_8322 : Derivation ℤ (aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) (aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy))
    (h_step_15089 : aux_sym_3723 w) (aux_sym_9449 : (h_step_15089 : F) ≠ 0) (htm : h_step_15089 ∈ IsLocalRing.maximalIdeal (aux_sym_3723 w))
    (h_step_38711 : h_step_15089 = β (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) - aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy))
    (ψ : aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy →+* aux_sym_3723 w ⧸ Ideal.span {h_step_15089 ^ k})
    (hψ : ∀ b, ψ b = Ideal.Quotient.mk _ (∑ j ∈ Finset.range k,
      aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy ((⇑aux_sym_2868)^[j] b) * h_step_15089 ^ j * Ring.inverse (j.factorial : aux_sym_3723 w)))
    (h_step_21072 : ∀ b, β b - aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy b ∈ IsLocalRing.maximalIdeal (aux_sym_3723 w))
    (h_step_55129 : ∀ c : aux_sym_3723 w, β (algebraMap (aux_sym_3723 w) _ c) = c) (h_step_32068 : β (aux_sym_1977 (aux_sym_3723 w) x1 aux_sym_2778 hx hy N) = 0)
    (aux_sym_9857 : derivationAlgHomDef_27 (O := aux_sym_3723 w) aux_sym_2868) (h_step_44293 : aux_sym_2868 (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = 1)
    (h_step_40137 : aux_sym_2868 (aux_sym_1977 (aux_sym_3723 w) x1 aux_sym_2778 hx hy N) = 0)
    (h_step_36564 : aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy (aux_sym_1977 (aux_sym_3723 w) x1 aux_sym_2778 hx hy N) = 0)
    (h_step_3590 : derivationAlgHomDef_27 (O := aux_sym_3723 w) d1) (h1x : d1 (mvpolyAlgHomDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = 2 * aux_sym_10926 (aux_sym_3723 w) x1 aux_sym_2778 hx hy)
    (h_step_25047 : d1 (aux_sym_10926 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = evalDef_4 (aux_sym_3723 w) x1 aux_sym_2778 hx hy (mvpolyAlgHomDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy))
    (h1l : d1 (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = 0) (h_step_8310 : IsUnit (d1 (aux_sym_1977 (aux_sym_3723 w) x1 aux_sym_2778 hx hy N)))
    (h_step_51437 : derivationAlgHomDef_27 (O := aux_sym_3723 w) aux_sym_8322) (h_step_32306 : aux_sym_8322 (mvpolyAlgHomDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = 0)
    (h_step_14275 : aux_sym_8322 (aux_sym_10926 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = 1) (h_step_7046 : IsUnit (aux_sym_8322 (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy)))
    (hy2 : IsUnit (2 * aux_sym_10926 (aux_sym_3723 w) x1 aux_sym_2778 hx hy)) (b : aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) :
    β b - ∑ j ∈ Finset.range k, aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy ((⇑aux_sym_2868)^[j] b) * h_step_15089 ^ j *
      Ring.inverse (j.factorial : aux_sym_3723 w) ∈ Ideal.span {h_step_15089 ^ k} := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbase : ∀ b, (Ideal.Quotient.mk (Ideal.span {h_step_15089 ^ (k' + 1)})).comp β b - ψ b ∈ (valuationIdealExpDef w 1).map (Ideal.Quotient.mk (Ideal.span {h_step_15089 ^ (k' + 1)})) := by
    intro b
    rw [RingHom.comp_apply, hψ, ← map_sub]
    apply Ideal.mem_map_of_mem
    apply mem_of_local_ring_lem
    rw [Finset.sum_range_succ']
    have hs : ∑ j ∈ Finset.range k', aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy ((⇑aux_sym_2868)^[j + 1] b) * h_step_15089 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : aux_sym_3723 w) ∈ IsLocalRing.maximalIdeal (aux_sym_3723 w) :=
      Ideal.sum_mem _ fun j _ => by
        rw [pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ htm))
    have e : β b - (∑ j ∈ Finset.range k', aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy ((⇑aux_sym_2868)^[j + 1] b) * h_step_15089 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : aux_sym_3723 w) + aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy ((⇑aux_sym_2868)^[0] b) * h_step_15089 ^ 0 *
        Ring.inverse ((0 : ℕ).factorial : aux_sym_3723 w)) = (β b - aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy b) -
        ∑ j ∈ Finset.range k', aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy ((⇑aux_sym_2868)^[j + 1] b) * h_step_15089 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : aux_sym_3723 w) := by
      simp; ring
    rw [e]; exact Ideal.sub_mem _ (h_step_21072 b) hs
  have aux_sym_3246 : ∀ i, 1 ≤ i → ∀ b, (Ideal.Quotient.mk (Ideal.span {h_step_15089 ^ (k' + 1)})).comp β b - ψ b ∈
      (valuationIdealExpDef w i).map (Ideal.Quotient.mk (Ideal.span {h_step_15089 ^ (k' + 1)})) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hbase
    | succ i hi ih =>
      refine aux_sym_302 ((Ideal.Quotient.mk (Ideal.span {h_step_15089 ^ (k' + 1)})).comp β) ψ _ _ ?_ ih ?_ d1 aux_sym_8322 h_step_3590 h_step_51437 h1x h_step_25047 h_step_32306 h_step_14275
        hy2 (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) (aux_sym_1977 (aux_sym_3723 w) x1 aux_sym_2778 hx hy N) ?_ h1l h_step_7046 ?_ h_step_8310
      · intro a c ha hc
        obtain ⟨a', ha', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
        obtain ⟨c', hc', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc
        rw [← map_mul]; exact Ideal.mem_map_of_mem _ (aux_mem_lem_416 w hi ha' hc')
      · intro c
        rw [RingHom.comp_apply, h_step_55129, hψ, finset_sum_eq_of_derivation_lem _ _ _ _ _ (aux_sym_9857 c), alg_hom_eq_lem_286]
      · rw [RingHom.comp_apply, hψ]
        refine Ideal.Quotient.eq.2 ?_
        rcases k' with _ | k''
        · simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id, pow_zero,
            Nat.factorial_zero, Nat.cast_one, Ring.inverse_one, mul_one, ← h_step_38711]
          exact Ideal.subset_span (by simp)
        · rw [finset_sum_mem_of_derivation_lem_5 _ _ _ _ _ h_step_44293, show β (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) - (aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) + h_step_15089) = 0 by rw [h_step_38711]; ring]
          exact Ideal.zero_mem _
      · rw [RingHom.comp_apply, hψ, h_step_32068, finset_sum_eq_of_derivation_lem _ _ _ _ _ h_step_40137, h_step_36564]
  obtain ⟨n, hn1, hn⟩ := ideal_le_lem_20 w h_step_15089 aux_sym_9449 (k' + 1)
  obtain ⟨a, ha, hae⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (aux_sym_3246 n hn1 b)
  have h0 : (Ideal.Quotient.mk (Ideal.span {h_step_15089 ^ (k' + 1)})) (β b) - ψ b = 0 := by
    rw [← RingHom.comp_apply (Ideal.Quotient.mk (Ideal.span {h_step_15089 ^ (k' + 1)})) β, ← hae]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hn a ha)
  rw [hψ, ← map_sub] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end AuxNs1940

end

end aux_sym_8266.L.WeierstrassNumberFieldNs10

namespace aux_sym_8266.L

open Polynomial WeierstrassCurve.Affine aux_sym_8266.L.WeierstrassNumberFieldNs10 NumberField IsDedekindDomain

theorem aux_lem_29481 (h_step_35892 : ringHomDef_109) (h_step_48292 : derivationDef_120) (h_step_21387 : derivationMvpolyPowerSeriesDef) : AuxNs459 := by
  intro F _ _ _ w N k aux_sym_7933 x1 aux_sym_2778 l' h_step_49086 h_step_27106 h h' aux_sym_5204 h_step_26621 h_step_53778 h_step_7526 h_step_26305 hwk h_step_53748 h_step_27807 h_step_44282
    h_step_55251 hdx hdy aux_sym_8036
  have hle : ∀ n : ℕ, Core.numberFieldDef_19 w (n : F) ≤ 1 := fun n =>
    NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n
  have h_step_31538 : Core.numberFieldDef_19 w 2 ≤ 1 := by
    have := hle 2; rwa [Nat.cast_ofNat] at this
  have h2 : Core.numberFieldDef_19 w 2 = 1 := aux_eq_lem_11926 w h_step_7526 h_step_31538 (hle N)
  have hN1 : Core.numberFieldDef_19 w (N : F) = 1 := aux_eq_lem_11926 w (by rwa [mul_comm] at h_step_7526) (hle N) h_step_31538
  have h_step_38500 : auxDef_10305 (aux_sym_3723 w) aux_sym_7933 N := ⟨(aux_iff_lem_114 w _).2 h_step_7526, (aux_iff_lem_114 w _).2 h_step_26305,
    (aux_iff_lem_114 w _).2 h_step_53748, (aux_iff_lem_114 w _).2 h_step_27807⟩
  obtain ⟨hx, hy, -, -, hy2, -, hxx, h_step_17229, hmul⟩ := h_step_35892 F aux_sym_7933 x1 aux_sym_2778 h N (aux_sym_3723 w) aux_sym_5204 h_step_26621 h_step_38500
  obtain ⟨d1, h_step_3590, h1x, h_step_25047, h1l, -, h_step_36564, -, h_step_8310⟩ :=
    h_step_48292 F aux_sym_7933 x1 aux_sym_2778 h N (aux_sym_3723 w) aux_sym_5204 h_step_26621 h_step_38500 hx hy
  obtain ⟨⟨aux_sym_2868, aux_sym_9857, h_step_44293, h_step_40137⟩, hΦ⟩ := h_step_21387 F aux_sym_7933 x1 aux_sym_2778 h N (aux_sym_3723 w) aux_sym_5204 h_step_26621 h_step_38500 hx hy
  obtain ⟨-, -, -, -, -, h_step_36023⟩ := hΦ aux_sym_2868 aux_sym_9857 h_step_44293 h_step_40137
  have hc : ∀ (i : Fin 5) (j : ℕ),
      ((aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy ((⇑aux_sym_2868)^[j] (finsetEvalSumDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy N i)) : aux_sym_3723 w) : F) =
        MvPolynomial.aeval (aux_sym_2737 aux_sym_7933 (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) := by
    intro i j
    have e := congrArg (PowerSeries.coeff j) (h_step_36023 i)
    simp only [aux_sym_8266.G.derivationPowerSeriesRingHomDef, PowerSeries.coeff_mk, RingHom.comp_apply] at e
    exact smul_right_injective F (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))) e
  have h_step_14100 : h_step_49086 - x1 ∈ aux_sym_3723 w := le_of_lt ((aux_iff_lem_1285 w _).1 hdx)
  have h_step_11672 : h_step_27106 - aux_sym_2778 ∈ aux_sym_3723 w := le_of_lt ((aux_iff_lem_1285 w _).1 hdy)
  have hx' : h_step_49086 ∈ aux_sym_3723 w := by simpa using (aux_sym_3723 w).add_mem _ _ hx h_step_14100
  have hy' : h_step_27106 ∈ aux_sym_3723 w := by simpa using (aux_sym_3723 w).add_mem _ _ hy h_step_11672
  have h_step_54988 : (⟨h_step_49086, hx'⟩ : aux_sym_3723 w) - ⟨x1, hx⟩ ∈ IsLocalRing.maximalIdeal (aux_sym_3723 w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((aux_iff_lem_1285 w _).1 hdx)
  have h_step_28654 : (⟨h_step_27106, hy'⟩ : aux_sym_3723 w) - ⟨aux_sym_2778, hy⟩ ∈ IsLocalRing.maximalIdeal (aux_sym_3723 w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((aux_iff_lem_1285 w _).1 hdy)
  have hres : (IsLocalRing.residue (aux_sym_3723 w)).comp (aux_sym_8985 (aux_sym_3723 w) h_step_49086 h_step_27106 hx' hy') =
      (IsLocalRing.residue (aux_sym_3723 w)).comp (aux_sym_8985 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [aux_sym_8985]) (fun i => ?_)
    fin_cases i
    · simp only [RingHom.comp_apply, aux_sym_8985, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 h_step_54988
    · simp only [RingHom.comp_apply, aux_sym_8985, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 h_step_28654
  obtain ⟨β, hβ⟩ : ∃ β : aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy →+* aux_sym_3723 w,
      ∀ p, β (algebraMap _ _ p) = aux_sym_8985 (aux_sym_3723 w) h_step_49086 h_step_27106 hx' hy' p :=
    ⟨IsLocalization.lift (M := (aux_sym_5665 (aux_sym_3723 w) x1 aux_sym_2778 hx hy).primeCompl)
      (g := aux_sym_8985 (aux_sym_3723 w) h_step_49086 h_step_27106 hx' hy') fun u =>
        (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 (by
          exact (RingHom.congr_fun hres u).symm.trans h0)),
     fun p => IsLocalization.lift_eq _ _⟩
  have h_step_55129 : ∀ c : aux_sym_3723 w, β (algebraMap (aux_sym_3723 w) _ c) = c := fun c => by
    rw [mvpoly_alg_hom_lem_17, hβ]; simp [aux_sym_8985]
  have h_step_36925 : β (mvpolyAlgHomDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = ⟨h_step_49086, hx'⟩ := by rw [mvpolyAlgHomDef, hβ]; simp [aux_sym_8985]
  have h_step_10423 : β (aux_sym_10926 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = ⟨h_step_27106, hy'⟩ := by rw [aux_sym_10926, hβ]; simp [aux_sym_8985]
  have h_step_21072 : ∀ b, β b - aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy b ∈ IsLocalRing.maximalIdeal (aux_sym_3723 w) := by
    have e : (IsLocalRing.residue (aux_sym_3723 w)).comp β =
        (IsLocalRing.residue (aux_sym_3723 w)).comp (aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) := by
      refine IsLocalization.ringHom_ext (aux_sym_5665 (aux_sym_3723 w) x1 aux_sym_2778 hx hy).primeCompl (RingHom.ext fun p => ?_)
      simp only [RingHom.comp_apply, hβ, alg_hom_eq_of_mvpoly_lem_5]
      exact RingHom.congr_fun hres p
    intro b; exact Ideal.Quotient.eq.1 (RingHom.congr_fun e b)
  obtain ⟨α, hα⟩ : ∃ α : aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy →+* F, α = (algebraMap (aux_sym_3723 w) F).comp β :=
    ⟨_, rfl⟩
  have h_step_12611 : ∀ b, α b = (β b : F) := fun b => by rw [hα]; rfl
  have hαx : α (mvpolyAlgHomDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = h_step_49086 := by rw [h_step_12611, h_step_36925]
  have h_step_12594 : α (aux_sym_10926 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = h_step_27106 := by rw [h_step_12611, h_step_10423]
  have hxx' : h_step_49086 * (h_step_49086 - 1) ≠ 0 := by
    have := (hxx.map α).ne_zero
    rwa [map_mul, map_sub, map_one, hαx] at this
  have h_step_13320 : α (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = l' := by
    have e : α (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = h_step_49086 - h_step_27106 ^ 2 * (h_step_49086 * (h_step_49086 - 1))⁻¹ := by
      rw [aux_sym_966, map_sub, map_mul, map_pow, eq_of_ring_hom_lem_55 α hxx, map_mul, map_sub, map_one, hαx, h_step_12594]
    have heq := h'.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [aux_sym_7379, aux_decl_67] at heq
    have h_step_32435 : h_step_27106 ^ 2 = h_step_49086 * (h_step_49086 - 1) * (h_step_49086 - l') := by linear_combination heq
    rw [e, h_step_32435, mul_comm (h_step_49086 * (h_step_49086 - 1)) (h_step_49086 - l'), mul_assoc, mul_inv_cancel₀ hxx', mul_one]
    ring
  subst h_step_13320
  have h_step_41845 : ∀ i, 0 < i → i < N → ∃ hi : (aux_sym_7379 (α (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy))).toAffine.Nonsingular
      (α (auxDef_4087 (aux_sym_3723 w) x1 aux_sym_2778 hx hy i).1) (α (auxDef_4087 (aux_sym_3723 w) x1 aux_sym_2778 hx hy i).2),
      Point.some _ _ hi = i • Point.some h_step_49086 h_step_27106 h' := by
    intro i aux_sym_8999 aux_sym_11024
    obtain ⟨h1, hi, e⟩ := hmul F α i aux_sym_8999 aux_sym_11024
    exact ⟨hi, by rw [e, eq_of_weierstrass_lem_98 h1 h' hαx h_step_12594]⟩
  have h_step_33693 : ∀ i, 0 < i → i < N →
      aux_sym_10735 (i • Point.some h_step_49086 h_step_27106 h') = α (auxDef_4087 (aux_sym_3723 w) x1 aux_sym_2778 hx hy i).1 := by
    intro i aux_sym_8999 aux_sym_11024; obtain ⟨hi, e⟩ := h_step_41845 i aux_sym_8999 aux_sym_11024; rw [← e]; rfl
  have h_step_9159 : ∀ b : aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy,
      Core.numberFieldDef_19 w (algebraMap (aux_sym_3723 w) F (aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy b)) = 1 → IsUnit b :=
    fun b hb => aux_lem_7546 b (aux_lem_16346 w _ hb)
  have hu2 : IsUnit (2 : aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) :=
    h_step_9159 _ (by rw [map_ofNat, map_ofNat]; exact h2)
  have hu3 : IsUnit (3 : aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) :=
    h_step_9159 _ (by rw [map_ofNat, map_ofNat]; exact h_step_26305)
  have h_step_28530 : IsUnit (N : aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) :=
    h_step_9159 _ (by rw [map_natCast, map_natCast]; exact hN1)
  have hul : IsUnit (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) :=
    h_step_9159 _ (by rw [ValuationSubring.algebraMap_apply, h_step_17229]; exact h_step_53748)
  have h_step_44067 : IsUnit (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy - 1) := h_step_9159 _ (by
    rw [map_sub, map_one, map_sub, map_one, ValuationSubring.algebraMap_apply, h_step_17229]
    have e := (NumberField.HeightOneSpectrum.adicAbv F w).map_sub (1 : F) aux_sym_7933
    show NumberField.HeightOneSpectrum.adicAbv F w (aux_sym_7933 - 1) = 1
    rw [← e]; exact h_step_27807)
  have h_step_12075 := of_ring_hom_lem_102 α N (by omega) hu2 hu3 h_step_28530 hul h_step_44067 h_step_49086 h_step_27106 h' h_step_53778 h_step_33693
  have h_step_35938 : α (aux_sym_1977 (aux_sym_3723 w) x1 aux_sym_2778 hx hy N) = 0 := by
    obtain ⟨hi, e⟩ := h_step_41845 (N - 1) (by omega) (by omega)
    have hneg : (N - 1) • Point.some h_step_49086 h_step_27106 h' = -Point.some h_step_49086 h_step_27106 h' := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega), ← h_step_53778, addOrderOf_nsmul_eq_zero]
    rw [hneg, Point.neg_some] at e
    have ex := (Point.some.inj e).1
    rw [aux_sym_1977, map_sub, ex, hαx, sub_self]
  have h_step_32068 : β (aux_sym_1977 (aux_sym_3723 w) x1 aux_sym_2778 hx hy N) = 0 := Subtype.ext (by rw [← h_step_12611, h_step_35938]; rfl)
  obtain ⟨h_step_15089, h_step_38711⟩ : ∃ h_step_15089 : aux_sym_3723 w, h_step_15089 = β (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) -
      aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) := ⟨_, rfl⟩
  have htF : (h_step_15089 : F) = α (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) - aux_sym_7933 := by rw [h_step_38711, ← h_step_17229, h_step_12611]; rfl
  have htm : h_step_15089 ∈ IsLocalRing.maximalIdeal (aux_sym_3723 w) := h_step_38711 ▸ h_step_21072 _
  have aux_sym_9449 : (h_step_15089 : F) ≠ 0 := by rw [htF]; exact sub_ne_zero.2 aux_sym_8036
  have hk : IsUnit (k.factorial : aux_sym_3723 w) := aux_lem_16346 w _ (by
    rw [show ((k.factorial : aux_sym_3723 w) : F) = (k.factorial : F) from
      map_natCast (algebraMap (aux_sym_3723 w) F) _]; exact hwk)
  obtain ⟨ψ, hψ⟩ := aux_sym_8266.G.aux_lem_14686 (aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) (aux_sym_3723 w) aux_sym_2868 (aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy)
    h_step_15089 k hk
  obtain ⟨aux_sym_8322, hdy, -⟩ := aux_sym_8266.G.aux_lem_28559 ℤ (MvPolynomial (Fin 2) (aux_sym_3723 w)) (aux_sym_7019 (aux_sym_3723 w) x1 aux_sym_2778 hx hy)
    (aux_sym_5665 (aux_sym_3723 w) x1 aux_sym_2778 hx hy).primeCompl ((MvPolynomial.pderiv 1).restrictScalars ℤ)
  have h_step_32306 : aux_sym_8322 (mvpolyAlgHomDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = 0 := by rw [mvpolyAlgHomDef, hdy]; simp
  have h_step_14275 : aux_sym_8322 (aux_sym_10926 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = 1 := by rw [aux_sym_10926, hdy]; simp
  have h_step_51437 : derivationAlgHomDef_27 (O := aux_sym_3723 w) aux_sym_8322 := fun c => by rw [mvpoly_alg_hom_lem_17, hdy]; simp
  have h_step_7046 : IsUnit (aux_sym_8322 (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy)) := by
    have hinv : aux_sym_8322 (Ring.inverse (mvpolyAlgHomDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy - 1))) = 0 :=
      eq_zero_of_derivation_lem_30 aux_sym_8322 hxx (by
        rw [Derivation.leibniz, map_sub, h_step_32306, Derivation.map_one_eq_zero]; simp)
    have e : aux_sym_8322 (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy) = -(2 * aux_sym_10926 (aux_sym_3723 w) x1 aux_sym_2778 hx hy *
        Ring.inverse (mvpolyAlgHomDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy - 1))) := by
      rw [aux_sym_966, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hinv, h_step_32306, h_step_14275]; simp; ring
    rw [e]; exact (hy2.mul (isUnit_ringInverse.2 hxx)).neg
  have hcong : ∀ b, β b - ∑ j ∈ Finset.range k, aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy ((⇑aux_sym_2868)^[j] b) * h_step_15089 ^ j *
      Ring.inverse (j.factorial : aux_sym_3723 w) ∈ Ideal.span {h_step_15089 ^ k} := by
    rcases Nat.eq_zero_or_pos k with aux_sym_6142 | aux_sym_6640
    · subst aux_sym_6142; intro b; simp
    exact ideal_finset_mem_of_derivation_lem w N k aux_sym_6640 β aux_sym_2868 d1 aux_sym_8322 h_step_15089 aux_sym_9449 htm h_step_38711 ψ hψ h_step_21072 h_step_55129 h_step_32068 aux_sym_9857 h_step_44293 h_step_40137 h_step_36564
      h_step_3590 h1x h_step_25047 h1l (aux_lem_7546 _ h_step_8310) h_step_51437 h_step_32306 h_step_14275 h_step_7046 hy2
  have h_step_10256 : ∀ i, aux_sym_2737 aux_sym_7933 (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)) i =
      ((aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy (finsetEvalSumDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy N i) : aux_sym_3723 w) : F) := by
    intro i; have e := hc i 0
    simp only [Function.iterate_zero, id, MvPolynomial.aeval_X] at e; exact e.symm
  have h_step_23895 : ∀ i, aux_sym_2737 (α (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some h_step_49086 h_step_27106 h')) i =
      ((β (finsetEvalSumDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy N i) : aux_sym_3723 w) : F) := fun i => by rw [← h_step_12075, h_step_12611]
  have aux_sym_2439 : aux_sym_2737 (α (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some h_step_49086 h_step_27106 h')) 0 -
      aux_sym_2737 aux_sym_7933 (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)) 0 = (h_step_15089 : F) := by
    rw [htF]; simp [aux_sym_2737]
  unfold Core.AuxNs272
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun i _ => ?_⟩
  · rw [h_step_10256]; exact (aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy _).2
  · rw [h_step_23895]; exact (β _).2
  · rw [aux_sym_2439]
    exact (aux_iff_lem_1285 w _).2 ((Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 htm)
  · rw [aux_sym_2439]
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (hcong (finsetEvalSumDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy N i))
    have h_step_21604 : algebraMap (aux_sym_3723 w) F (∑ j ∈ Finset.range k, aux_sym_9029 (aux_sym_3723 w) x1 aux_sym_2778 hx hy
        ((⇑aux_sym_2868)^[j] (finsetEvalSumDef (aux_sym_3723 w) x1 aux_sym_2778 hx hy N i)) * h_step_15089 ^ j * Ring.inverse (j.factorial : aux_sym_3723 w)) =
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (aux_sym_2737 aux_sym_7933 (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (h_step_15089 : F) ^ j / (j.factorial : F) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, map_mul, map_pow,
        eq_of_ring_hom_lem_55 _ (aux_sym_8266.G.AuxNs2443.aux_lem_6228 hk (by simp at hj; omega)), map_natCast,
        div_eq_mul_inv, ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, hc i j]
    have e : aux_sym_2737 (α (aux_sym_966 (aux_sym_3723 w) x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some h_step_49086 h_step_27106 h')) i -
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (aux_sym_2737 aux_sym_7933 (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (h_step_15089 : F) ^ j / (j.factorial : F) =
        (c : F) * (h_step_15089 : F) ^ k := by
      rw [h_step_23895, ← h_step_21604]
      have := congrArg (algebraMap (aux_sym_3723 w) F) hc'
      rw [map_mul, map_pow, map_sub] at this
      simp only [ValuationSubring.algebraMap_apply] at this ⊢
      rw [← this]
    rw [e]
    simp only [Core.numberFieldDef_19, map_mul, map_pow]
    have aux_sym_6640 : NumberField.HeightOneSpectrum.adicAbv F w (k.factorial : F) = 1 := hwk
    have hc1 : NumberField.HeightOneSpectrum.adicAbv F w (c : F) ≤ 1 := (aux_iff_lem_308 w _).2 c.2
    rw [aux_sym_6640, one_mul]
    exact mul_le_of_le_one_left (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc1

theorem aux_lem_15994 : aux_sym_8266.L.AuxNs459 := aux_lem_29481 aux_lem_20111 aux_lem_1560 aux_lem_19305

end aux_sym_8266.L
