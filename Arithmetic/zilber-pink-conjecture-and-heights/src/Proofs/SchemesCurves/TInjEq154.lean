import Proofs.PolynomialRings.CoreArithmeticNs1968CoeffStruct6
import Proofs.CoreArithmetic.CoreArithmeticNs3984PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1352WittSubspaceEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.T
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs3984 Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs1828)

variable {n l m p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R']
  {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m R'} {I : Ideal A} {π : A} {x x' : R →+* A} {Z : IsPolynomialRingsEqPred490 n A} {g k Y : CoreArithmeticNs1920 n A}
theorem inj_eq_lem_154 (G : ArtinGaloisNs636 H μ A) (t : ad H.L A Z ^ 3 = 0) : ex H (-Z) * ex H Z = 1 := by
  rw [pow_three] at t
  simp only [ex, L.matrix_linear_eq_lem_11984, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, mul_neg,
    neg_neg, t, mul_zero, smul_zero, neg_zero, add_zero]
  linear_combination (norm := module) G.IsCoreArithmeticEqPred2 • (ad H.L A Z * ad H.L A Z)
theorem core_arithmetic_eq_lem_8690 (G : ArtinGaloisNs636 H μ A) (t : ad H.L A Z ^ 3 = 0) (z : LinearRecurrenceNs128 H Λ Z) : IsArtinGaloisNeZeroPred6 H Λ (ex H Z) := by
  have s : IsMultiplicativeSpectrumPoint H Λ (ad H.L A Z) := z.ad
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (inj_eq_lem_154 G t)), fun x => ?_⟩,
    ((linear_recurrence_eq_lem_772 (H := H) (S := Λ) Λ.zero_mem _).add s).add (IsMultiplicativeSpectrumPoint.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  rw [pow_three] at t
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.matrix_linear_eq_lem_4996, zero_mulVec, L.sum_eq_zero_lem_176] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.matrix_linear_eq_lem_7480, L.matrix_linear_eq_zero_lem_1314, L.matrix_linear_eq_lem_4996]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := matrix_eq_lem_2352 G.complex_analytic_ne_zero_lem_6.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.IsCoreArithmeticEqPred2 • (a * (b * a) - b * (a * a))
theorem artin_galois_eq_lem_8278 (t : ad H.L A Z ^ 3 = 0) (c : A) : ad H.L A (c • Z) ^ 3 = 0 := by rw [L.matrix_linear_eq_zero_lem_1314, smul_pow, t, smul_zero]
theorem schemes_curves_eq_zero_lem_18 (t : ad H.L A Z ^ 3 = 0) : ad H.L A (-Z) ^ 3 = 0 := neg_one_smul A Z ▸ artin_galois_eq_lem_8278 t _
theorem matrix_eq_zero_lem_38 {B : Type} [CommRing B] (τ : A →+* B) : ad H.L B (τ ∘ Z) ^ 3 = (ad H.L A Z ^ 3).map τ := by
  rw [matrix_sum_eq_lem_132]; exact (map_pow τ.mapMatrix _ _).symm
theorem schemes_curves_eq_zero_lem_66 (u : IsArtinGaloisNeZeroPred6 H Λ k) (t : ad H.L A Z ^ 3 = 0) : ad H.L A (k *ᵥ Z) ^ 3 = 0 := u.1.1.mul_left_eq_zero.1 (by
  rw [← show SemiconjBy k _ _ from SemiconjBy.pow_right (u.1.2 Z) 3, t, mul_zero])
theorem schemes_curves_lt_lem_112 (u : IsArtinGaloisNeZeroPred6 H Λ k) (Z : IsPolynomialRingsEqPred490 n A) : k * ex H Z = ex H (k *ᵥ Z) * k := by
  simp only [ex, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, u.1.2 Z,
    (SemiconjBy.pow_right (u.1.2 Z) 2).eq]
theorem matrix_det_dvd_lem (f : CoreArithmeticNs3732 H μ k) (i j : Fin n) (h : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : π ∣ (ex H (-(π • Z)) * k) i j := by
  rw [← smul_neg]
  simp only [ex, add_mul, one_mul, L.matrix_linear_eq_zero_lem_1314, smul_pow, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply, f i j h, smul_eq_mul]
  exact dvd_add (dvd_add (dvd_zero _) (dvd_mul_right _ _)) (((dvd_pow_self π two_ne_zero).mul_right _).mul_left _)
theorem schemes_curves_eq_of_det_lem_2 (f : CoreArithmeticNs3732 H μ (g * k)) (f' : CoreArithmeticNs3732 H μ (Y * k)) (u : IsUnit Y.det) (v : IsUnit k.det) : CoreArithmeticNs3732 H μ (g * Y⁻¹) := by
  have := matrix_linear_le_lem_816 f (det_eq_lem f' (det_mul Y k ▸ u.mul v))
  rwa [Matrix.mul_inv_rev, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ v] at this
theorem absDef (K : WittSubspaceNs754 p H μ Λ) (o : a.ConvexMeasureSitesNs2 p H μ Λ) (d : MatrixLinearNs1610 p I π) (x : R →+* A) (u : IsArtinGaloisNeZeroPred6 H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) :
    ∃ x' Y, TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ SchemesCurvesNs588 H a I x x' Y ∧ IsArtinGaloisNeZeroPred6 H Λ Y ∧ CoreArithmeticNs3732 H μ (g * Y⁻¹) := by
  obtain ⟨Z, ⟨z, f⟩, -⟩ := (K.artinGaloisDef_1108 _ _ a o A I π x d).2 g u h
  obtain ⟨x', ⟨c, Y, y, f'⟩, -⟩ := (K.artinGaloisDef_1108 _ _ a o A I π x d).1 Z z
  have v := ((K.ty _ _ a o A I π x x' d c).2 Y y).1
  exact ⟨x', Y, c, y, v, schemes_curves_eq_of_det_lem_2 f f' (det_eq_of_matrix_lem_126 v) (det_eq_of_matrix_lem_126 ((K.tac_step_4 A I d.2.2.1 d.2.2.2.1).linear_recurrence_eq_lem_116 (Λ := Λ) fun i e =>
    z i (right_ne_zero_of_mul e)))⟩
theorem ideal_eq_of_prime_lem_32 (hp : p.Prime) (h3 : 3 < p) (h : MatrixLinearNs1720 p A) (B : ℕ) : MatrixLinearNs1610 p (Ideal.span {(p : A)}) (p ^ (B + 1)) :=
  have m := Ideal.mem_span_singleton_self (p : A)
  witt_subspace_prop_of_prime_lem_68 hp h.1 (h.1.pow _) h.2 m (Ideal.pow_mem_of_mem _ m _ B.succ_pos) fun j v e =>
    have : 2 * v ≤ j := (Nat.mul_le_mul_right v (by omega)).trans e
    ⟨p ^ (B * j) * p ^ (j - v), Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow m _)), by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]; ring⟩

theorem sum_mem_lem_1484 (o : a.ConvexMeasureSitesNs2 p H μ Λ) (c : (p : A) ∈ I) {k : ℕ} (h : TensorLiouvilleNs16 I x x') (d : ∀ i, x' (a.t i) - x (a.t i) ∈ I ^ k) (f : R) :
    x' f - (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i))) ∈ I ^ (k + 1) := by
  let q := Ideal.Quotient.mk (I ^ (k + 1))
  let y : R →+* A ⧸ I ^ (k + 1) :=
    { toFun f := q (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i)))
      map_one' := by simp
      map_zero' := by simp
      map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' f g := (Ideal.Quotient.eq.2 (by
        convert MatrixLinearNs1352.matrix_linear_mem_lem_1880 (I.sum_mem fun i (_ : i ∈ Finset.univ) => I.mul_mem_left (x (a.d i f)) (h (a.t i)))
          (Ideal.sum_mem _ fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (x (a.d i g)) (d i)) using 1
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring)).symm }
  have e : ∀ z ∈ I, q z ∈ I.map q := fun _ => Ideal.mem_map_of_mem q
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun ((o.measurableDef_2 _ (I.map q) (witt_subspace_le_lem_1314 (J := ⊥) (k := k + 1)
    inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 Ideal.mk_ker.ge))
    (map_natCast q p ▸ e _ c) (q.comp x) (fun i => q (x' (a.t i))) fun i => e _ (h _)).unique (y₁ := q.comp x') (y₂ := y)
      ⟨fun f => e _ (h f), fun _ => rfl⟩ ⟨fun f => e (x f + _ - x f) (by
        rw [add_sub_cancel_left]; exact I.sum_mem fun i _ => I.mul_mem_left _ (h _)), fun j => congrArg q (by simp [o.dt])⟩) f)
theorem lift (hp : p.Prime ∧ 3 < p) (o : a.ConvexMeasureSitesNs2 p H μ Λ) (o' : b.ConvexMeasureSitesNs2 p H μ Λ) {η : R' →+* R} (U : ArtinGaloisLocNs p η) (h : IsAdicComplete I A)
    (c : (p : A) ∈ I) (x : R →+* A) (y : R' →+* A) (e : TensorLiouvilleNs16 I (x.comp η) y) : ∃ x', TensorLiouvilleNs16 I x x' ∧ x'.comp η = y := by
  have mp := Ideal.mem_span_singleton_self (p : R)
  have : ∀ k, ∃ w : Fin m → R, ∀ j, (p : R) ∣ ∑ i, a.d i (η (b.t j)) * w i - (1 : CoreArithmeticNs1920 m R) j k := fun k => by
    obtain ⟨y, ⟨core_arithmetic_le_lem_1694, y2⟩, -⟩ := o'.measurableDef_2 _ _ o.pad.1.2 mp η (fun j => η (b.t j) + p * (1 : CoreArithmeticNs1920 m R) j k) fun j => by
      rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ mp
    obtain ⟨u, u1, rfl⟩ := U _ _ _ (.id R) y (ideal_eq_of_prime_lem_26 hp.1 hp.2 o.pad.1) core_arithmetic_le_lem_1694
    have q := fun i => Ideal.mem_span_singleton.1 (u1 (a.t i))
    have := polynomial_rings_eq_lem_4466 o mp u1 (Ideal.span_singleton_pow _ 2).le q
    choose w hw using q
    refine ⟨w, fun j => dvd_sub_comm.1 ?_⟩
    obtain ⟨s, hs⟩ := this (η (b.t j))
    refine ⟨s, o.pad.1.1.left ?_⟩
    rw [show u (η (b.t j)) = _ from y2 j] at hs
    simp only [RingHom.id_apply] at hs hw
    simp only [hw, mul_left_comm _ (p : R), ← Finset.mul_sum] at hs ⊢
    linear_combination hs
  choose w hw using this
  have st : ∀ k (z : {z // TensorLiouvilleNs16 I x z ∧ ∀ j, y (b.t j) - z (η (b.t j)) ∈ I ^ (k + 1)}),
      ∃ z' : {z // TensorLiouvilleNs16 I x z ∧ ∀ j, y (b.t j) - z (η (b.t j)) ∈ I ^ (k + 1 + 1)}, ∀ i, z'.1 (a.t i) - z.1 (a.t i) ∈ I ^ (k + 1) := by
    rintro k ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩
    have q : ∀ i, z (a.t i) + ∑ r, z (w r i) * (y (b.t r) - z (η (b.t r))) - z (a.t i) ∈ I ^ (k + 1) := fun i => by
      rw [add_sub_cancel_left]; exact Ideal.sum_mem _ fun r _ => Ideal.mul_mem_left _ _ (matrix_linear_ne_zero_lem_38 r)
    obtain ⟨u, ⟨u1, core_arithmetic_eq_lem_20322⟩, -⟩ := o.measurableDef_2 _ I h c z _ fun i => Ideal.pow_le_self k.succ_ne_zero (q i)
    refine ⟨⟨u, matrixDerivCoeffDef_2 matrix_linear_mem_lem_1776 u1, fun j => ?_⟩, fun i => (core_arithmetic_eq_lem_20322 i).symm ▸ q i⟩
    have := neg_mem (add_mem (sum_mem_lem_1484 o c u1 (fun i => (core_arithmetic_eq_lem_20322 i).symm ▸ q i) (η (b.t j))) (Ideal.sum_mem _ fun r (_ : r ∈ Finset.univ) =>
      MatrixLinearNs1352.matrix_linear_mem_lem_1880 (I.mem_of_dvd (map_natCast z p ▸ map_dvd z (hw r j)) c) (matrix_linear_ne_zero_lem_38 r)))
    convert this using 1
    generalize hδ : (fun r => y (b.t r) - z (η (b.t r))) = δ
    simp only [core_arithmetic_eq_lem_20322, add_sub_cancel_left, congrFun hδ, map_sub, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum, mul_assoc, Matrix.one_apply, apply_ite z, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [Finset.sum_comm, ← congrFun hδ j]; ring
  choose s hs using st
  let z : ∀ k, {z // TensorLiouvilleNs16 I x z ∧ ∀ j, y (b.t j) - z (η (b.t j)) ∈ I ^ (k + 1)} :=
    Nat.rec ⟨x, witt_subspace_eq_lem_886 x, fun j => (pow_one I).ge (e _)⟩ s
  choose τ hτ using fun i => MatrixLinearNs1352.ideal_abs_exists_lem h (fun k => (z k).1 (a.t i)) fun k =>
    neg_sub _ ((z k).1 _) ▸ neg_mem (Ideal.pow_le_pow_right k.le_succ (hs k (z k) i))
  obtain ⟨u, ⟨u1, core_arithmetic_eq_lem_20322⟩, -⟩ := o.measurableDef_2 _ I h c x τ fun i =>
    sub_sub_sub_cancel_left (x (a.t i)) (τ i) _ ▸ sub_mem ((z 1).2.1 _) ((pow_one I).le (hτ i 1))
  refine ⟨u, u1, (o'.measurableDef_2 _ I h c (x.comp η) _ fun j => e _).unique ⟨fun f => u1 _, fun j => (sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 h fun k => ?_)).symm⟩
    ⟨e, fun _ => rfl⟩⟩
  have q : ∀ i, (z k).1 (a.t i) - u (a.t i) ∈ I ^ k := fun i => (core_arithmetic_eq_lem_20322 i).symm ▸ hτ i k
  have := add_mem (Ideal.pow_le_pow_right k.le_succ (add_mem ((z k).2.2 j) (sum_mem_lem_1484 o c (matrixDerivCoeffDef_2 (witt_subspace_eq_lem_3536 u1) (z k).2.1) q (η (b.t j)))))
    (Ideal.sum_mem _ fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (u (a.d i (η (b.t j)))) (q i))
  convert this using 1
  rw [RingHom.comp_apply]; ring

theorem abs_eq_lem_542 {φ : R →+* R} (f : Lift p φ) (s : Function.Surjective φ) (h : MatrixLinearNs1720 p A) (c : TensorLiouvilleNs16 (Ideal.span {(p : A)}) x x') : x' = x := by
  have : ∀ k r, (p : A) ^ (k + 1) ∣ x' r - x r := fun k => by
    induction k with
    | zero => exact fun r => (pow_one (p : A)).dvd.trans (Ideal.mem_span_singleton.1 (c r))
    | succ k ih =>
      intro r
      obtain ⟨r, rfl⟩ := s r
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (f r)
      obtain ⟨z, hz⟩ := ih r
      obtain ⟨w, hw⟩ := Polynomial.binomExpansion (.X ^ p) (x r) (p ^ (k + 1) * z)
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ih y
      refine ⟨v + x r ^ (p - 1) * z + w * p ^ k * z ^ 2, ?_⟩
      simp only [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hw
      simp only [eq_add_of_sub_eq hy, map_add, map_mul, map_pow, map_natCast, eq_add_of_sub_eq' hz, hw]
      linear_combination p * core_arithmetic_eq_lem_15176
  exact RingHom.ext fun r => sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 h.2 fun k => by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (pow_dvd_pow _ k.le_succ).trans (this k r))
theorem schemes_curves_eq_lem_3174 {σ : Type} (h : MatrixLinearNs1720 p A) : MatrixLinearNs1720 p (MvPowerSeries σ A) := by
  rw [MatrixLinearNs1720, ← map_natCast (MvPowerSeries.C : A →+* MvPowerSeries σ A) p]; exact ⟨MatrixLinearNs1352.ideal_coeff_eq_lem h.1, MatrixLinearNs1352.ideal_prop_lem_102 h.2⟩
theorem schemes_curves_ne_zero_lem_78 {σ : Type} (ev : MvPowerSeries σ A →ₐ[A] A) [Nontrivial A] (G) : ¬ IsUnit (ev G - G.constantCoeff) := fun u => by
  obtain ⟨c, e⟩ := u.exists_left_inv
  have := (MvPowerSeries.isUnit_iff_constantCoeff.2 (show IsUnit (MvPowerSeries.constantCoeff
    (1 - .C c * (G - .C G.constantCoeff))) by simp)).map ev
  simp only [map_sub, map_one, map_mul, show ∀ a, ev (.C a) = a from ev.commutes, e, sub_self] at this
  exact not_isUnit_zero this
theorem core_arithmetic_eventually_lem_74 (h : MatrixLinearNs1720 p A) (c : A) : ∃ ev : PowerSeries A →ₐ[A] A, ev .X = p * c :=
  let ⟨f, u, v⟩ := MatrixLinearNs1352.convex_measure_exists_of_measurable_lem_2 (σ := Unit) h.2 (.id A) (fun _ => p * c) fun _ => Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  ⟨⟨f, u⟩, v ()⟩
theorem schemes_curves_eq_zero_of_diff_on_diff_lem [IsDomain A] (h : MatrixLinearNs1720 p A) {G : PowerSeries A} (z : ∀ ev : PowerSeries A →ₐ[A] A, ev G = 0) : G = 0 := by
  have : ∀ k, PowerSeries.X ^ k ∣ G := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨U, rfl⟩ := ih
      refine pow_succ (PowerSeries.X : PowerSeries A) k ▸ mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 (by_contra fun c => ?_))
      obtain ⟨ev, e⟩ := core_arithmetic_eventually_lem_74 h U.constantCoeff
      have := z ev
      rw [map_mul, map_pow, e, U.eq_X_mul_shift_add_const, map_add ev, map_mul ev, e, show ev (.C _) = _ from ev.commutes _,
        ← U.eq_X_mul_shift_add_const] at this
      exact (matrix_det_le_lem_18 h.2 (z := p * ev _ + 1) (Ideal.mem_span_singleton.2 ⟨_, add_sub_cancel_right _ _⟩)).ne_zero (mul_left_cancel₀ c (by
        linear_combination (exp := 1) (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero h.1.ne_zero c))))
  exact PowerSeries.ext fun k => PowerSeries.X_pow_dvd_iff.1 (this (k + 1)) k k.lt_succ_self
variable (x) in
def MatrixLinearNs380 (d : R →+ A) : Prop := ∀ f g, d (f * g) = x f * d g + x g * d f
def MatrixLinearNs380.polynomial_rings_exists_lem_14 {d : R →+ A} (h : MatrixLinearNs380 x d) : R →+* DualNumber A where
  toFun f := ⟨x f, d f⟩
  map_one' := TrivSqZeroExt.ext (map_one x) (by simpa using h 1 1)
  map_zero' := TrivSqZeroExt.ext (map_zero x) (map_zero d)
  map_add' f g := TrivSqZeroExt.ext (map_add x f g) (map_add d f g)
  map_mul' f g := TrivSqZeroExt.ext (map_mul x f g) ((h f g).trans (congrArg (x f * d g + ·) (mul_comm _ _)))
theorem schemes_curves_eq_lem_154 (h : MatrixLinearNs1720 p A) : MatrixLinearNs1720 p (DualNumber A) := by
  have e : ∀ (k : ℕ) (z : DualNumber A), ((p : DualNumber A) ^ k * z).fst = p ^ k * z.fst ∧ ((p : DualNumber A) ^ k * z).snd = p ^ k * z.snd :=
    fun k z => by rw [← Nat.cast_pow, ← nsmul_eq_mul]; simp
  have m : ∀ k (z : DualNumber A), z ∈ Ideal.span {(p : DualNumber A)} ^ k ↔
      z.fst ∈ Ideal.span {(p : A)} ^ k ∧ z.snd ∈ Ideal.span {(p : A)} ^ k := fun k z => by
    simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨fun ⟨w, q⟩ => q ▸ ⟨⟨_, (e k w).1⟩, _, (e k w).2⟩, fun ⟨⟨u, q⟩, v, r⟩ => ⟨⟨u, v⟩,
      TrivSqZeroExt.ext (q.trans (e k ⟨u, v⟩).1.symm) (r.trans (e k ⟨u, v⟩).2.symm)⟩⟩
  refine ⟨isRegular_iff_eq_zero_of_mul.2 ⟨fun z q => ?_, fun z q => ?_⟩, { haus' := fun z q => ?_, prec' := fun f q => ?_ }⟩
  on_goal 2 => rw [mul_comm] at q
  iterate 2
    have := e 1 z
    rw [pow_one, pow_one, q] at this
    exact TrivSqZeroExt.ext (h.1.left.mul_left_eq_zero_iff.1 this.1.symm) (h.1.left.mul_left_eq_zero_iff.1 this.2.symm)
  · simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top, m] at q
    exact TrivSqZeroExt.ext (witt_subspace_eq_zero_lem_8 h.2 fun k => (q k).1) (witt_subspace_eq_zero_lem_8 h.2 fun k => (q k).2)
  · simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, m] at q ⊢
    obtain ⟨u, hu⟩ := MatrixLinearNs1352.prec' h.2 (fun k => (f k).fst) fun l => (q l).1
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1352.prec' h.2 (fun k => (f k).snd) fun l => (q l).2
    exact ⟨⟨u, v⟩, fun k => ⟨hu k, core_arithmetic_eq_lem_15176 k⟩⟩
theorem polynomial_rings_eq_zero_of_inj_lem_4 (h : MatrixLinearNs1720 p A) {ι : Type} {f : ι → R} (u : (R ⧸ Ideal.span {(p : R)})ˣ)
    (c : u.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)))
    (measurableDef_2 : (Subring.closure (insert u⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale)
    {d : R →+ A} (L : MatrixLinearNs380 x d) (z : ∀ j, d (f j) = 0) (r : R) : d r = 0 := witt_subspace_eq_zero_lem_8 h.2 fun k => by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  induction k generalizing d r with
  | zero => simp
  | succ k ih =>
    let q := Ideal.Quotient.mk (Ideal.span {(p : A)})
    have p0 : (p : DualNumber (A ⧸ Ideal.span {(p : A)})) = 0 := (map_natCast ((algebraMap _ _).comp q) p).symm.trans
      ((congrArg (algebraMap _ _) (Ideal.Quotient.mk_singleton_self _)).trans (map_zero _))
    have v : ∀ y : R →+* DualNumber (A ⧸ Ideal.span {(p : A)}), ∀ s ∈ Ideal.span {(p : R)}, y s = 0 := fun y s m => by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 m
      rw [map_mul, map_natCast, p0, zero_mul]
    have L1 : MatrixLinearNs380 (q.comp x) (q.toAddMonoidHom.comp d) := fun f g => (congrArg q (L f g)).trans (by simp)
    have h_eq_hyp_7516 : MatrixLinearNs380 (q.comp x) 0 := fun f g => by simp
    let core_arithmetic_le_lem_1694 := Ideal.Quotient.lift _ _ (v L1.polynomial_rings_exists_lem_14)
    let sumDef_200 := Ideal.Quotient.lift _ _ (v h_eq_hyp_7516.polynomial_rings_exists_lem_14)
    have s0 : Set.range (fun j => Ideal.Quotient.mk (Ideal.span {(p : R)}) (f j)) ⊆ core_arithmetic_le_lem_1694.eqLocus sumDef_200 := by
      rintro _ ⟨j, rfl⟩
      exact congrArg (Prod.mk (q (x (f j)))) ((congrArg q (z j)).trans (map_zero q))
    have s1 := Subring.closure_le.2 (Set.insert_subset (congrArg (fun v : (DualNumber _)ˣ => v⁻¹.1) (Units.ext
      (Subring.closure_le.2 s0 c) : Units.map core_arithmetic_le_lem_1694.toMonoidHom u = Units.map sumDef_200.toMonoidHom u)) s0)
    generalize Subring.closure (insert u⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j))) = S at measurableDef_2 s1
    have : Algebra.Etale S (R ⧸ Ideal.span {(p : R)}) := measurableDef_2
    let _ := (sumDef_200.comp S.subtype).toAlgebra
    have := Algebra.FormallyUnramified.ext' (R := S) (TrivSqZeroExt.fstHom ℤ _ _).toRingHom ⟨2, by
      rw [sq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      exact fun a (ha : a.fst = 0) b (hb : b.fst = 0) => TrivSqZeroExt.ext (by simp [ha]) (by simp [ha, hb])⟩
      ⟨core_arithmetic_le_lem_1694, fun s => s1 s.2⟩ ⟨sumDef_200, fun _ => rfl⟩ fun s => by obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s; rfl
    choose d' hd using fun s => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
      (show q (d s) = 0 from congrArg TrivSqZeroExt.snd (DFunLike.congr_fun this (Ideal.Quotient.mk _ s))))
    rw [hd, pow_succ']
    exact mul_dvd_mul_left _ (ih (d := .mk' d' fun a b => h.1.left (by simp only [mul_add, ← hd, map_add]))
      (fun a b => h.1.left (by simp only [AddMonoidHom.mk'_apply, mul_add, mul_left_comm (p : A), ← hd, L a b]))
      (fun j => h.1.left (by simp only [AddMonoidHom.mk'_apply, ← hd, z, mul_zero])) r)

theorem rel {κ ι : Type} [Algebra ℂ A] (S : Subalgebra ℂ (A × (κ → ℂ))) {ρ : ι → A} {r : κ → ι → ℂ} (h : ∀ j, (ρ j, (r · j)) ∈ S)
    {s : A} {u : κ → ℂ} (k : (s, u) ∈ S) (P : Polynomial (MvPolynomial ι ℂ)) :
    (P.eval₂ (MvPolynomial.aeval ρ).toRingHom s, fun z => P.eval₂ (MvPolynomial.eval (r z)) (u z)) ∈ S := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    induction a using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C]; exact S.algebraMap_mem a
    | add f g hf hg => simp only [map_add]; exact add_mem hf hg
    | mul_X f j hf => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; exact mul_mem hf (h j)
  | add f g hf hg => simp only [Polynomial.eval₂_add]; exact add_mem hf hg
  | monomial i a ih => simp only [pow_succ, ← mul_assoc, Polynomial.eval₂_mul_X]; exact mul_mem ih k
def IsMatrixLinearEqPred1230 : Subalgebra ℂ (PowerSeries ℂ × (ℂ → ℂ)) where
  carrier := {z | CoeffStruct6 z.2 z.1}
  add_mem' h k := ⟨h.1.add k.1, fun i => by
    rw [Prod.fst_add, map_add, h.2, k.2, ← add_div, Prod.snd_add, iteratedDeriv_add h.1.contDiffAt k.1.contDiffAt]⟩
  mul_mem' h k := ⟨h.1.mul k.1, fun i => by
    rw [Prod.fst_mul, PowerSeries.coeff_mul, Prod.snd_mul, iteratedDeriv_mul h.1.contDiffAt k.1.contDiffAt,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun j m => ?_
    rw [h.2, k.2, Nat.cast_choose ℂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 m))]
    have : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    field_simp⟩
  algebraMap_mem' c := ⟨analyticAt_const, fun i => by
    change PowerSeries.coeff i (.C c) = iteratedDeriv i (fun _ => c) 0 / _
    rw [PowerSeries.coeff_C, iteratedDeriv_const]
    split_ifs with e <;> simp [e]⟩
theorem schemes_curves_eq_lem_1228 {φ ψ S} (h : CoeffStruct6 φ S) (e : φ =ᶠ[𝓝 0] ψ) : CoeffStruct6 ψ S := ⟨h.1.congr e, fun i => by rw [h.2, e.iteratedDeriv_eq]⟩
theorem mvpoly_poly_deriv_eventually_lem {φ S} (h : CoeffStruct6 φ S) : S.constantCoeff = φ 0 := by simpa using h.2 0
theorem schemes_curves_prop_of_mvpoly_poly_lem_80 {ι : Type} {ρ : ι → PowerSeries ℂ} {r : ℂ → ι → ℂ} (h : ∀ j, CoeffStruct6 (r · j) (ρ j)) {φ : ℂ → ℂ} (matrix_linear_eq_lem_6810 : AnalyticAt ℂ φ 0)
    {P : Polynomial (MvPolynomial ι ℂ)} (e : ∀ᶠ z in 𝓝 0, P.eval₂ (MvPolynomial.eval (r z)) (φ z) = 0)
    (d : P.derivative.eval₂ (MvPolynomial.eval (r 0)) (φ 0) ≠ 0) {S : PowerSeries ℂ}
    (z : P.eval₂ (MvPolynomial.aeval ρ).toRingHom S = 0) (c : S.constantCoeff = φ 0) : CoeffStruct6 φ S := by
  have t : CoeffStruct6 φ (.mk _) := ⟨matrix_linear_eq_lem_6810, fun i => PowerSeries.coeff_mk i _⟩
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P.map (MvPolynomial.aeval ρ).toRingHom) ?_
    ((Polynomial.eval_map _ _).trans z) ?_ ?_ ▸ t
  · exact (Polynomial.eval_map _ _).trans (PowerSeries.ext fun i => ((schemes_curves_eq_lem_1228 (rel IsMatrixLinearEqPred1230 h t P) e).2 i).trans ((IsMatrixLinearEqPred1230.zero_mem).2 i).symm)
  · rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, mvpoly_poly_deriv_eventually_lem t, c, sub_self]; exact not_isUnit_zero
  · rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.derivative_map, Polynomial.eval_map]
    exact ((mvpoly_poly_deriv_eventually_lem (rel IsMatrixLinearEqPred1230 h t P.derivative)).trans_ne d).isUnit
def IsAbsExistsPred92 (V : ValuationSubring ℂ) : Subalgebra ℂ (PowerSeries ℂ × ((PowerSeries V →ₐ[V] V) → ℂ)) where
  carrier := {z | ∃ (c : V) (G : PowerSeries V), c ≠ 0 ∧ .C c.1 * z.1 = G.map V.subtype ∧ ∀ ev, c * z.2 ev = ev G}
  add_mem' := fun ⟨c, G, c0, u, v⟩ ⟨d, F, d0, s, t⟩ => ⟨c * d, .C d * G + .C c * F, mul_ne_zero c0 d0, by
    simp only [map_add, map_mul, PowerSeries.map_C, ← u, ← s, MulMemClass.coe_mul, Prod.fst_add, ValuationSubring.subtype_apply]
    ring, fun ev => by
    simp only [map_add, map_mul, show ∀ a, ev (.C a) = a from ev.commutes, MulMemClass.coe_mul, AddMemClass.coe_add, ← v, ← t,
      Prod.snd_add, Pi.add_apply]
    ring⟩
  mul_mem' := fun ⟨c, G, c0, u, v⟩ ⟨d, F, d0, s, t⟩ => ⟨c * d, G * F, mul_ne_zero c0 d0, by
    simp only [map_mul, ← u, ← s, MulMemClass.coe_mul, Prod.fst_mul]; ring, fun ev => by
    simp only [map_mul, MulMemClass.coe_mul, ← v, ← t, Prod.snd_mul, Pi.mul_apply]; ring⟩
  algebraMap_mem' a := by
    obtain ⟨⟨b, c⟩, e⟩ := IsLocalization.surj (nonZeroDivisors V) a
    exact ⟨c, .C b, nonZeroDivisors.coe_ne_zero c, (map_mul _ _ a).symm.trans ((congrArg _ ((mul_comm _ _).trans e)).trans
      (PowerSeries.map_C _ b).symm), fun ev => ((mul_comm _ _).trans e).trans (congrArg _ (ev.commutes b).symm)⟩
theorem abs_le_lem_1890 {V : ValuationSubring ℂ} (G : PowerSeries V) : (G.map V.subtype, fun ev => (ev G).1) ∈ IsAbsExistsPred92 V :=
  ⟨1, G, one_ne_zero, by simp, fun _ => one_mul _⟩
theorem schemes_curves_eq_zero_lem_36 {V : ValuationSubring ℂ} (h : MatrixLinearNs1720 p V) {S u} (m : (S, u) ∈ IsAbsExistsPred92 V) (z : ∀ ev, u ev = 0) : S = 0 := by
  obtain ⟨c, G, c0, s, t⟩ := m
  rw [schemes_curves_eq_zero_of_diff_on_diff_lem h fun ev => Subtype.ext ((t ev).symm.trans (mul_eq_zero_of_right _ (z ev))), map_zero] at s
  exact (mul_eq_zero.1 s).resolve_left fun e => c0 (Subtype.ext (PowerSeries.C_injective (e.trans (map_zero _).symm)))

end PureShimura.CoreArithmeticNs1968.T
