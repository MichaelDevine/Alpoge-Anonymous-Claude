import Proofs.CoreArithmetic.CoreArithmeticNs2402Fix

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix MvPowerSeries
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l p m : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A R : Type} [CommRing A] [CommRing R] {a : CoreArithmeticNs812 n m R}

variable (m A) in
abbrev IsIdealCoeffSumIffPred : Ideal (MatrixLinearNs1250 m A) := Ideal.span (Set.range X)
theorem coeff_sum_eq_zero_lem_26 (r : ℕ) (f : MatrixLinearNs1250 m A) : f ∈ IsIdealCoeffSumIffPred m A ^ r ↔ ∀ d : Fin m →₀ ℕ, ∑ i, d i < r → coeff d f = 0 := by
  classical
  have artinGaloisDef_132 : ∀ i (g : MatrixLinearNs1250 m A) d, coeff d (X i * g) = if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) g else 0 :=
    fun i g d => by rw [X_def, coeff_monomial_mul, one_mul]
  have dg : ∀ i (d : Fin m →₀ ℕ), ∑ j, (d + Finsupp.single i 1 : Fin m →₀ ℕ) j = ∑ j, d j + 1 := fun i d => by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    refine ⟨fun h => Submodule.mul_induction_on (C := fun f => ∀ d : Fin m →₀ ℕ, ∑ i, d i < r + 1 → coeff d f = 0) h
      (fun u hu v core_arithmetic_eq_lem_15176 d e => ?_) fun u v a b d e => by rw [map_add, a d e, b d e, add_zero],
      fun h => ?_⟩
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hu
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_comm (c i), mul_assoc, artinGaloisDef_132]
      split_ifs with q
      · refine (ih _).1 (Ideal.mul_mem_left _ _ core_arithmetic_eq_lem_15176) _ ?_
        have := dg i (d - Finsupp.single i 1)
        rw [tsub_add_cancel_of_le q] at this
        omega
      · rfl
    obtain ⟨g, hg⟩ : ∃ g : Fin m → MatrixLinearNs1250 m A, ∀ i d, coeff d (g i) = if ∀ j < i, d j = 0 then coeff (d + Finsupp.single i 1) f else 0 :=
      ⟨fun i d => _, fun _ _ => rfl⟩
    have e : f = ∑ i, X i * g i := MvPowerSeries.ext fun d => by
      have t : ∀ i, coeff d (X i * g i) = if d i ≠ 0 ∧ ∀ j < i, d j = 0 then coeff d f else 0 := fun i => by
        rw [artinGaloisDef_132, hg, ite_and]
        refine ite_congr (by rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]) (fun q => ite_congr (propext (forall₂_congr
          fun j c => by simp [c.ne])) (fun _ => ?_) fun _ => rfl) fun _ => rfl
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 q))]
      simp only [map_sum, t]
      by_cases z : ∃ i, d i ≠ 0
      · obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := (wellFounded_lt (α := Fin m)).has_min {i | d i ≠ 0} z
        have core_arithmetic_le_lem_3670 : ∀ j < i, d j = 0 := fun j c => by_contra fun q => core_arithmetic_le_lem_2850 j q c
        rw [Finset.sum_eq_single i (fun j _ c => ite_eq_right fun q => (lt_or_gt_of_ne c).elim (fun c => q.1 (core_arithmetic_le_lem_3670 j c))
          fun c => core_arithmetic_le_lem_4728 (q.2 i c)) (by simp), ite_eq_left ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_3670⟩]
      · simp [h d (by simp [fun i => not_not.1 (not_exists.1 z i)])]
    rw [e]
    refine sum_mem fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) ((ih _).2 fun d c => ?_)
    rw [hg, h _ (by rw [dg]; omega), ite_self]
theorem matrix_linear_iff_lem_1156 (f : MatrixLinearNs1250 m A) : f ∈ IsIdealCoeffSumIffPred m A ↔ constantCoeff f = 0 := by
  rw [← pow_one (IsIdealCoeffSumIffPred m A), coeff_sum_eq_zero_lem_26]
  refine ⟨fun h => h 0 (by simp), fun h d c => ?_⟩
  rwa [show d = 0 from Finsupp.ext fun i => Finset.sum_eq_zero_iff.1 (Nat.lt_one_iff.1 c) i (Finset.mem_univ i)]
theorem matrix_linear_eq_lem_9524 (P : MatrixLinearNs1720 p A) (r : ℕ) : MatrixLinearNs1720 p (MatrixLinearNs1250 m A ⧸ IsIdealCoeffSumIffPred m A ^ r) := by
  classical
  refine matrix_linear_eq_lem_4088 (ι := {d : Fin m →₀ ℕ // ∑ i, d i < r}) (AddEquiv.ofBijective (QuotientAddGroup.lift (IsIdealCoeffSumIffPred m A ^ r).toAddSubgroup
    (Pi.addMonoidHom fun d : {d : Fin m →₀ ℕ // ∑ i, d i < r} => (coeff d.1).toAddMonoidHom)
    fun f h => funext fun d => (coeff_sum_eq_zero_lem_26 r f).1 h d.1 d.2) ⟨?_, fun v => ?_⟩) P
  · refine (injective_iff_map_eq_zero _).2 fun f h => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((coeff_sum_eq_zero_lem_26 r f).2 fun d c => congrFun h ⟨d, c⟩)
  · exact ⟨Ideal.Quotient.mk _ fun d => if c : ∑ i, d i < r then v ⟨d, c⟩ else 0, funext fun d => dif_pos d.2⟩

variable (p H μ Λ a) in
def IdealStruct40 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x', MatrixLinearNs1610 p I π → TensorLiouvilleNs16 (Ideal.span {π}) x x' →
  (∃! Y, SchemesCurvesNs588 H a I x x' Y) ∧ ∀ Y, SchemesCurvesNs588 H a I x x' Y → IsArtinGaloisNeZeroPred6 H Λ Y ∧ MatrixLinearNs1452.IsIdealMemPred4 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', IsArtinGaloisNeZeroPred6 H Λ Y' ∧ Y * coeffDef_30 p H μ A = coeffDef_30 p H μ A * Y') ∧
    ∀ x'' Y', TensorLiouvilleNs16 (Ideal.span {π}) x' x'' → SchemesCurvesNs588 H a I x' x'' Y' → SchemesCurvesNs588 H a I x x'' (Y' * Y)
variable (p H μ Λ a) in
def IdealStruct90 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x, MatrixLinearNs1610 p I π →
  ∀ Z, AbelianHeightsNs112 H μ Λ Z → ∃! x', TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ ∃ Y, SchemesCurvesNs588 H a I x x' Y ∧ CoreArithmeticNs3732 H μ (Y * ex H (π • Z))
variable (p H μ Λ) in
structure CoreArithmeticNs1810 : Prop where
  hp : p.Prime ∧ 3 < p
  tac_step_4 : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → ArtinGaloisNs636 H μ A
  ch : ∀ m (R : Type) [CommRing R] (a : CoreArithmeticNs812 n m R), a.ConvexMeasureSitesNs2 p H μ Λ → IdealStruct40 p H μ Λ a ∧ IdealStruct80 p H μ Λ a ∧ IdealStruct90 p H μ Λ a
theorem schemes_curves_eq_lem_2 (ty : IsPolynomialRingsEqPred130) (fb : IsFinrankExistsPred178) (artinGaloisDef_1108 : CoreArithmeticNs1694) : MatrixLinearStruct116 fun p _ _ H μ Λ _ => CoreArithmeticNs1810 p H μ Λ :=
  both ty (both fb (both artinGaloisDef_1108 (core_arithmetic_prop_of_ideal_prime_lem_6 fun _ _ _ _ _ _ _ hp o E artinGaloisDef_1108 fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (artinGaloisDef_1108 m R a k A I π x h).1⟩⟩)))
namespace CoreArithmeticNs1810
variable (W : CoreArithmeticNs1810 p H μ Λ) (o : a.ConvexMeasureSitesNs2 p H μ Λ)
include W
theorem mvpolyPolySumDef (P : MatrixLinearNs1720 p A) : ArtinGaloisNs636 H μ A := W.tac_step_4 A _ P.2 (Ideal.mem_span_singleton_self _)
include o
theorem sum_ne_zero_of_abs_lem {I : Ideal A} {π : A} (d : MatrixLinearNs1610 p I π) (x : R →+* A) {k : CoreArithmeticNs1920 n A} (linear_recurrence_eq_lem_486 : IsArtinGaloisNeZeroPred6 H Λ k)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ k i j) : ∃! s : (R →+* A) × CoreArithmeticNs1920 n A, TensorLiouvilleNs16 (Ideal.span {π}) x s.1 ∧
      SchemesCurvesNs588 H a I x s.1 s.2 ∧ CoreArithmeticNs3732 H μ (k * s.2⁻¹) := by
  obtain ⟨ty, -, artinGaloisDef_1108⟩ := W.ch _ _ a o
  have := d.2.2.1
  have E := W.tac_step_4 A I this d.2.2.2.1
  obtain ⟨Z, ⟨z, f⟩, -⟩ := E.matrix_linear_exists_of_ideal_lem_2 d.2.1 (IsAdicComplete.le_jacobson_bot I d.2.2.2.2.1) linear_recurrence_eq_lem_486 h
  obtain ⟨x', ⟨m1, Y, t, y⟩, u⟩ := artinGaloisDef_1108 A I π x d Z z
  have e := E.linear_recurrence_eq_lem_116 (LinearRecurrenceNs128.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)
  refine ⟨(x', Y), ⟨m1, t, ?_⟩, fun s ⟨log_sum_prod_exists_lem, t', y'⟩ => ?_⟩
  · have := matrix_linear_le_lem_816 f (det_eq_lem y (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 ((ty A I π x x' d m1).2 Y t).1 e)))
    rwa [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 e)] at this
  have b := ((ty A I π x _ d log_sum_prod_exists_lem).2 _ t').1
  have := matrix_linear_le_lem_816 (det_eq_lem y' (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_872 b)))) f
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486), nonsing_inv_nonsing_inv _ (det_eq_of_matrix_lem_126 b)] at this
  obtain rfl := u _ ⟨log_sum_prod_exists_lem, _, t', this⟩
  exact Prod.ext rfl ((ty A I π x _ d log_sum_prod_exists_lem).1.unique t' t)
theorem move {φ : A →+* A} (P : MatrixLinearNs1720 p A) (L' : Lift p φ) (r : IsCoreArithmeticDvdPred p A) {x : R →+* A} {G₀ G k : CoreArithmeticNs1920 n A} (b : CoreArithmeticNs2796 p H a φ x G₀)
    (w : coreArithmeticDef_382 p H μ Λ G) (linear_recurrence_eq_lem_486 : IsArtinGaloisNeZeroPred6 H Λ k) (c : ConvexMeasureCellNs6 φ G₀ G k) : ∃! s : (R →+* A) × CoreArithmeticNs1920 n A, ConvexMeasureNs1988 p H μ Λ a φ G s.1 s.2 ∧
      ∃ Y, SchemesCurvesNs588 H a (Ideal.span {(p : A)}) x s.1 Y ∧ s.2 * Y = k := by
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  have d := matrix_eq_lem_36 W.hp.1 W.hp.2 P
  obtain ⟨⟨x', Y⟩, ⟨m1, t, y⟩, u⟩ := W.sum_ne_zero_of_abs_lem o d x linear_recurrence_eq_lem_486 fun i j h => zmodZmodDef L' r (by
    obtain ⟨g, -, rfl⟩ := w
    obtain ⟨g₀, g1, rfl⟩ := ((fb A φ x P L').2 _ b).1
    have e : coeffDef_30 p H μ A * (g * k * g₀⁻¹) = k.map φ * coeffDef_30 p H μ A := by
      rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 g1)]
    have e := congrFun₂ e i j
    have := abs_le.1 ((W.mvpolyPolySumDef P).w i); have := abs_le.1 ((W.mvpolyPolySumDef P).w j)
    obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
      ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
    rw [coeffDef_30, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (k.map φ i j), pow_succ', mul_assoc] at e
    exact ⟨_, ((P.1.pow _).left e).symm⟩)
  have core_arithmetic_le_lem_1694 := ((ty A _ _ x _ d m1).2 _ t).1
  obtain ⟨G₁, mvpoly_poly_eq_lem_1986, -⟩ := (fb A φ x' P L').1
  refine ⟨(x', k * Y⁻¹), ⟨⟨linear_recurrence_eq_lem_954 linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_872 core_arithmetic_le_lem_1694), y, G₁, mvpoly_poly_eq_lem_1986, matrix_det_eq_zero_lem_2 (matrix_eq_lem_2070 (((fb A φ x P L').2 _ b).2.2 _ _ _ mvpoly_poly_eq_lem_1986 t) (det_eq_of_matrix_lem_126 core_arithmetic_le_lem_1694)) c⟩, Y, t,
    nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 core_arithmetic_le_lem_1694)⟩, ?_⟩
  rintro ⟨x₂, k₂⟩ ⟨f, Y₂, t₂, rfl⟩
  have e := mul_nonsing_inv_cancel_right Y₂ k₂ (det_eq_of_matrix_lem_126 ((ty A _ _ x _ d t₂.1).2 _ t₂).1)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (u (x₂, Y₂) ⟨t₂.1, t₂, e.symm ▸ f.2.1⟩)
  exact Prod.ext rfl e.symm
theorem core_arithmetic_eq_lem_1748 (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) {m' : ℕ} {φ₀ : A →+* A} {φ : MatrixLinearNs1250 m' A →+* MatrixLinearNs1250 m' A} (w : IsCoreArithmeticEqPred306 p φ₀ φ) {G : CoreArithmeticNs1920 n (MatrixLinearNs1250 m' A)} (wn : coreArithmeticDef_382 p H μ Λ G)
    {x : R →+* A} {k : CoreArithmeticNs1920 n A} (f : ConvexMeasureNs1988 p H μ Λ a φ₀ (G.map constantCoeff) x k) : ∃! s : (R →+* MatrixLinearNs1250 m' A) × CoreArithmeticNs1920 n (MatrixLinearNs1250 m' A),
      ConvexMeasureNs1988 p H μ Λ a φ G s.1 s.2 ∧ constantCoeff.comp s.1 = x ∧ s.2.map constantCoeff = k := by
  obtain ⟨-, l', P, -, -, c1, c2, -⟩ := mvpolyPolyIdealDef_138 p m' A φ₀ W.hp.1 w.1 w.2.1
  obtain ⟨-, fb, -⟩ := W.ch _ _ a o
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, G₁, b, c⟩ := matrix_linear_prop_lem_1016 f C (RingHom.ext w.2.2.2)
  rw [Ideal.span_insert] at c2
  have j : IsIdealCoeffSumIffPred m' A ≤ (IsIdealCoeffSumIffPred m' A ^ 2).comap φ := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact show φ (X i) ∈ _ from w.2.2.1 i ▸ Ideal.pow_le_pow_right W.hp.1.two_le (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) p))
  refine (existsUnique_congr fun s => and_congr_right' (and_congr ?_ ?_)).1 (matrix_linear_prop_of_matrix_lem o fb (W.mvpolyPolySumDef P) (IsIdealCoeffSumIffPred m' A) c2 P
    (matrix_linear_eq_lem_9524 w.1) (l' φ w) (fun r => (Ideal.pow_right_mono j _).trans ((Ideal.le_comap_pow φ _).trans (Ideal.comap_mono (by
      rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega))))) wn (z₀ := C.comp x) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 fun G₂ b' => ?_)
  · exact (forall_congr' fun f => (matrix_linear_iff_lem_1156 _).trans (by rw [map_sub, sub_eq_zero]; rfl)).trans RingHom.ext_iff.symm
  · exact (forall₂_congr fun i j => (matrix_linear_iff_lem_1156 _).trans (by rw [Matrix.sub_apply, map_sub, sub_eq_zero]; rfl)).trans Matrix.ext_iff
  · rw [(fb _ φ _ P (l' φ w)).1.unique b' b, ← c, Matrix.map_mul, Matrix.map_mul]
    exact congrArg (· * _) (Matrix.ext fun i j => Ideal.Quotient.eq.2 (by rw [pow_one, matrix_linear_iff_lem_1156]; simp))
end CoreArithmeticNs1810

theorem matrix_linear_eq_lem_308 (ty : IsPolynomialRingsEqPred130) (fb : IsFinrankExistsPred178) (artinGaloisDef_1108 : CoreArithmeticNs1694) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) : IsIdealExistsPred44 := both (schemes_curves_eq_lem_2 ty fb artinGaloisDef_1108) (core_arithmetic_prop_of_ideal_prime_lem_6 fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn linear_recurrence_eq_lem_486 c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (prime_eventually_lem_4 wn _) linear_recurrence_eq_lem_486 c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.core_arithmetic_eq_lem_1748 o mvpolyPolyIdealDef_138 w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨matrix_linear_prop_lem_1016 ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ constantCoeff (core_arithmetic_eq_lem_1262 mvpolyPolyIdealDef_138 hp w).symm, IsWittSubspaceLtPred50⟩)
  exact u' y ⟨⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩, this⟩)

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
