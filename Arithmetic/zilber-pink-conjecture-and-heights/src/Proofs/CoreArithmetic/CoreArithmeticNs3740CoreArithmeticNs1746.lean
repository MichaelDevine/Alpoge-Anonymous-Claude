import Proofs.CoreArithmetic.CoreArithmeticNs3740WittSubspaceNs754

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PureShimura.SchemesCurvesNs588 (CoreArithmeticNs2678 matrix_linear_eq_lem_3778 core_arithmetic_prop_of_ideal_lem_10 combinatorics_graph_eq_lem_798 ideal_le_lem_62 matrix_linear_le_lem core_arithmetic_eq_of_prime_lem_26 core_arithmetic_eq_lem_6920 SchemesCurvesNs856 ideal_exists_lem_74)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : CoreArithmeticNs1920 n A}
  {Z Z' : IsPolynomialRingsEqPred490 n A}

variable (H μ) in
def CoreArithmeticNs1746 (s : ℤ) (c : A) (g : CoreArithmeticNs1920 n A) : Prop := ∀ i j, s ≤ H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ → c ∣ g i j
variable {s : ℤ} {c : A} {u : CoreArithmeticNs1920 n A} {ν : Fin l → ℤ}
theorem CoreArithmeticNs1746.artin_galois_le_lem_818 (f : CoreArithmeticNs3732 H (-μ) g) (h : CoreArithmeticNs1746 H μ s c g') : CoreArithmeticNs1746 H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g i r = 0
  · rw [e, zero_mul]; exact dvd_zero _
  · have := mt (f i r) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h r j (by omega)).mul_left _
theorem CoreArithmeticNs1746.artin_galois_iff_lem_86 (h : CoreArithmeticNs1746 H μ s c g) (f : CoreArithmeticNs3732 H (-μ) g') : CoreArithmeticNs1746 H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g' r j = 0
  · rw [e, mul_zero]; exact dvd_zero _
  · have := mt (f r j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h i r (by omega)).mul_right _
theorem CoreArithmeticNs1746.add (h : CoreArithmeticNs1746 H μ s c g) (h' : CoreArithmeticNs1746 H μ s c g') : CoreArithmeticNs1746 H μ s c (g + g') := fun i j q => (h i j q).add (h' i j q)
theorem val_iff_lem_404 (f : CoreArithmeticNs3732 H (-μ) g) : CoreArithmeticNs1746 H μ 1 c g := fun i j q => by
  rw [f i j (by simp only [dotProduct_neg]; omega)]; exact dvd_zero c
theorem CoreArithmeticNs1746.matrix_linear_eventually_of_ideal_prime_lem (P : MatrixLinearNs1720 p A) (h : ∀ k, CoreArithmeticNs1746 H μ 1 ((p : A) ^ k) g) : CoreArithmeticNs3732 H (-μ) g := fun i j q => by
  have := P.2
  refine ideal_exists_lem_74 (I := polynomial_rings_eq_lem_4420 p A) fun k => ?_
  rw [dotProduct_neg, dotProduct_neg] at q
  rw [Ideal.span_singleton_pow, mem_span_singleton]; exact h k i j (by omega)
theorem CoreArithmeticNs1746.core_arithmetic_dvd_lem_136 (P : MatrixLinearNs1720 p A) (h : ∀ k, CoreArithmeticNs1746 H μ 1 ((p : A) ^ k) (g - 1)) : CoreArithmeticNs3732 H (-μ) g :=
  sub_add_cancel g 1 ▸ CoreArithmeticNs1746.matrix_linear_eventually_of_ideal_prime_lem P fun k => (h k).add (val_iff_lem_404 (schemes_curves_eq_lem_3642 _))
theorem core_arithmetic_dvd_lem_60 (d : MatrixLinearRingNs4 A) (h : (p : A) ^ k ∣ c) : (p : A) ^ k ∣ d c := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem core_arithmetic_dvd_lem_164 (f : A →+* B) (h : (p : A) ^ k ∣ c) : (p : B) ^ k ∣ f c := by simpa using map_dvd f h
theorem core_arithmetic_eq_lem_22152 (P : MatrixLinearNs1720 p A) (z : AbelianHeightsNs112 H μ Λ Z) : CoreArithmeticNs3732 H (-μ) (ex H Z) ∧ CoreArithmeticNs1746 H μ 0 c (ex H Z - 1) := by
  have h : ∀ c, CoreArithmeticNs1746 H μ 0 c (ad H.L A Z) := fun c i j q => by
    rw [show ad H.L A Z i j = 0 from by_contra fun e => by
      have : _ ⬝ᵥ μ = -1 := ArtinGaloisNs636.lo z i j e
      rw [sub_dotProduct] at this; omega]
    exact dvd_zero c
  have h' : ∀ c, CoreArithmeticNs1746 H μ 0 c (ex H Z - 1) := fun c => by
    rw [ex, add_assoc, add_sub_cancel_left, sq]
    exact (h c).add fun i j q => ((h c).artin_galois_iff_lem_86 (CoreArithmeticNs1746.matrix_linear_eventually_of_ideal_prime_lem P fun _ i j q => h _ i j (by omega)) i j q).mul_left _
  exact ⟨CoreArithmeticNs1746.core_arithmetic_dvd_lem_136 P fun _ i j q => h' _ i j (by omega), h' c⟩
theorem convex_measure_le_lem_46 (ok : a.ConvexMeasureSitesNs2 p H μ Λ) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {u : CoreArithmeticNs1920 n R} (hu : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) u) (e : a.G = coeffDef_30 p H μ R * u)
    (s0 : 0 ≤ s) (k : ℕ) (h : ∀ i, CoreArithmeticNs1746 H μ s ((p : R) ^ k) (u.map (a.d i))) (i) : CoreArithmeticNs1746 H μ s ((p : R) ^ k) (ad H.L R (a.A i)) := by
  induction k generalizing i with
  | zero => exact fun _ _ _ => (pow_zero (p : R)).symm ▸ one_dvd _
  | succ k ih =>
    have ih := ih fun i a b q => (pow_dvd_pow _ k.le_succ).trans (h i a b q)
    choose r hr using fun j => show (p : R) ∣ a.d i (a.φ (a.t j)) by
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := mem_span_singleton.1 (ok.pad.2 (a.t j))
      rw [sub_eq_iff_eq_add.1 core_arithmetic_eq_lem_15176, map_add, Derivation.leibniz_pow, ← nsmul_eq_mul, map_nsmul, ← smul_add, nsmul_eq_mul]
      exact dvd_mul_right _ _
    have f := ok.flat i
    rw [e, PureShimura.SchemesCurvesNs588.ArtinGaloisNs2926.matrix_eq_zero_lem_228, show (coeffDef_30 p H μ R).map (a.d i) = 0 by ext; simp [coeffDef_30, diagonal_apply, apply_ite (a.d i)], zero_mul, zero_add,
      mul_assoc, ← mul_add, PureShimura.SchemesCurvesNs588.ideal_sum_le_lem_4 (x := a.φ), ← core_arithmetic_eq_zero_lem_584 hu, ← mul_assoc] at f
    simp only [hr, mul_smul, ← Finset.smul_sum, smul_mul_assoc (p : R) _ u] at f
    have hM := CoreArithmeticNs1746.artin_galois_iff_lem_86 (s := s) (g := ∑ j, r j • (ad H.L R (a.A j)).map a.φ) (fun b c q => by
      rw [Matrix.sum_apply]; exact Finset.dvd_sum fun j _ => (core_arithmetic_dvd_lem_164 a.φ (ih j b c q)).mul_left _) (core_arithmetic_eq_of_matrix_lem_476.1 hu).2.2
    rw [← nonsing_inv_mul_cancel_left u (ad H.L R (a.A i)) (det_eq_of_matrix_lem_126 hu)]
    refine .artin_galois_le_lem_818 (det_eq_lem (core_arithmetic_eq_of_matrix_lem_476.1 hu).2.2 (det_eq_of_matrix_lem_126 hu)) fun b c q => (dvd_add_right (h i b c q)).1 ?_
    have f := congrFun (congrFun f b) c
    have := abs_le.1 (w b)
    rw [coeffDef_30, diagonal_mul, mul_diagonal, show (1 - H.wt c ⬝ᵥ μ).toNat = (H.wt b ⬝ᵥ μ - H.wt c ⬝ᵥ μ).toNat + (1 - H.wt b ⬝ᵥ μ).toNat by
      omega, pow_add, ← mul_assoc, mul_comm] at f
    rw [← Matrix.add_apply, (ok.pad.1.1.pow _).2 f, pow_succ']
    exact (mul_dvd_mul_left _ (hM b c q)).mul_right _
theorem IsAbsExistsPred204 (f : ∀ i, CoreArithmeticNs3732 H (-μ) (ad H.L R (a.A i))) (h : ∀ i, CoreArithmeticNs1746 H μ s ((p : R) ^ k) (ad H.L R (a.A i))) (w) :
    (CoreArithmeticNs3732 H (-μ) (mvpoly_poly_ideal_eq_zero_lem_10 H a w) ∧ ∀ d : MatrixLinearRingNs4 R, CoreArithmeticNs1746 H μ s ((p : R) ^ k) ((mvpoly_poly_ideal_eq_zero_lem_10 H a w).map d)) ∧
      (w ≠ [] → CoreArithmeticNs1746 H μ s ((p : R) ^ k) (mvpoly_poly_ideal_eq_zero_lem_10 H a w)) := by
  induction w with
  | nil => exact ⟨⟨schemes_curves_eq_lem_3642 _, fun d => by rw [mvpoly_poly_ideal_eq_zero_lem_10, artin_galois_le_lem_1080]; exact fun _ _ _ => dvd_zero _⟩, fun c => (c rfl).elim⟩
  | cons i w ih =>
    have z := (ih.1.2 (a.d i)).add (.artin_galois_le_lem_818 ih.1.1 (h i))
    exact ⟨⟨fun b c q => by rw [mvpoly_poly_ideal_eq_zero_lem_10, Matrix.add_apply, Matrix.map_apply, ih.1.1 b c q, map_zero, matrix_linear_le_lem_816 ih.1.1 (f i) b c q, add_zero],
      fun d b c q => core_arithmetic_dvd_lem_60 d (z b c q)⟩, fun _ => z⟩
theorem core_arithmetic_eq_lem_12602 (t : SchemesCurvesNs588 H a (polynomial_rings_eq_lem_4420 p A) x x' Y) (h : ∀ w ≠ [], CoreArithmeticNs1746 H μ s ((p : R) ^ k) (mvpoly_poly_ideal_eq_zero_lem_10 H a w)) : CoreArithmeticNs1746 H μ s ((p : A) ^ k) (Y - 1) := by
  intro i j e
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := t.2
  obtain ⟨M, u, v⟩ := ((core_arithmetic_exists_lem_182 k).and (Filter.eventually_gt_atTop 0)).exists
  have u := u i j
  rw [Ideal.span_singleton_pow, mem_span_singleton, ← Finset.add_sum_erase _ _ (a := 0) (by simp [v]), show q 0 = 1 by simpa using witt_subspace_eq_lem_336 0,
    show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] by simp, mvpoly_poly_ideal_eq_zero_lem_10,
    Matrix.map_one _ (map_zero x) (map_one x), one_smul, ← sub_sub, Matrix.sub_apply, Matrix.sum_apply] at u
  exact (dvd_sub_left (Finset.dvd_sum fun J matrix_eq_zero_lem_168 => (core_arithmetic_dvd_lem_164 x (h _ (fun c => Finset.ne_of_mem_erase matrix_eq_zero_lem_168 (funext fun r =>
    List.replicate_eq_nil_iff r |>.1 (List.flatMap_eq_nil_iff.1 c r (List.mem_finRange r)))) i j e)).mul_left _)).1 u
theorem matrix_linear_eq_lem_13306 (h : LinearRecurrenceNatNs8 p k g 1) (h' : LinearRecurrenceNatNs8 p k g' 1) : LinearRecurrenceNatNs8 p k (g * g') 1 := fun i j => by
  rw [← sub_add_sub_cancel _ (1 * g'), ← sub_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  exact add_mem (sum_mem fun r _ => Ideal.mul_mem_right _ _ (h i r)) (h' i j)
theorem matrix_eq_lem_2536 (h : LinearRecurrenceNatNs8 p k g 1) (f : A →+* B) : LinearRecurrenceNatNs8 p k (g.map f) 1 := fun i j => by
  rw [← Matrix.map_one f (map_zero f) (map_one f), ← Matrix.map_sub _ (map_sub f)]
  exact mem_span_singleton.2 (core_arithmetic_dvd_lem_164 f (mem_span_singleton.1 (h i j)))
theorem core_arithmetic_eq_lem_9904 (z : AbelianHeightsNs112 H μ Λ Z) : AbelianHeightsNs112 H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
theorem matrix_linear_eq_lem_13588 (z : AbelianHeightsNs112 H μ Λ Z) (c : A) : AbelianHeightsNs112 H μ Λ (c • Z) := fun i e => z i (right_ne_zero_of_mul e)
theorem WittSubspaceNs754.core_arithmetic_exists_lem_116 (K : WittSubspaceNs754 p H μ) (ok : a.ConvexMeasureSitesNs2 p H μ ⊤) (P : MatrixLinearNs1720 p A) (s : ConvexMeasureNs1308 p H μ k a.G) (f : CoreArithmeticNs2796 p H a φ x G) :
    ∃ Z u, AbelianHeightsNs112 H μ ⊤ Z ∧ IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) u ∧ LinearRecurrenceNatNs8 p k u 1 ∧ G = coeffDef_30 p H μ A * ex H Z * u := by
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := s
  obtain ⟨Y, t, rfl⟩ := f
  have E := K.tac_step_4 P
  have c1 := fun k => convex_measure_le_lem_46 ok E.w u1 wittMvpolyPolyDef_84 zero_le_one k fun i => val_iff_lem_404 fun b c q =>
    (congrArg (a.d i) ((core_arithmetic_eq_of_matrix_lem_476.1 u1).2.2 b c q)).trans (map_zero _)
  have f := fun i => CoreArithmeticNs1746.matrix_linear_eventually_of_ideal_prime_lem ok.pad.1 (c1 · i)
  have sumDef_200 := core_arithmetic_eq_lem_12602 t fun w => (IsAbsExistsPred204 f (convex_measure_le_lem_46 ok E.w u1 wittMvpolyPolyDef_84 le_rfl k fun i b c _ => by
    rw [← sub_zero (u.map _), ← artin_galois_le_lem_1080 (a.d i), ← Matrix.map_sub _ (map_sub _)]
    exact core_arithmetic_dvd_lem_60 (a.d i) (mem_span_singleton.1 (core_arithmetic_eq_lem_20322 b c))) w).2
  obtain ⟨y2, h_val_hyp_172⟩ := K.core_arithmetic_dvd_lem_104 ok P t
  obtain ⟨Z, ⟨z, matrix_linear_mem_lem_1776⟩, -⟩ := E.matrix_linear_exists_of_ideal_lem_2 P.1 (matrix_linear_eq_lem_128 P) y2 (PureShimura.SchemesCurvesNs588.low h_val_hyp_172)
  obtain ⟨e1, e0⟩ := core_arithmetic_eq_lem_22152 P (matrix_linear_eq_lem_13588 z p)
  have hm := core_arithmetic_eq_of_matrix_lem_476.2 ⟨linear_recurrence_eq_lem_954 y2 (E.linear_recurrence_eq_lem_116 (matrix_linear_eq_lem_13588 z p)), matrix_linear_mem_lem_1776, matrix_linear_le_lem_816 (CoreArithmeticNs1746.core_arithmetic_dvd_lem_136 P fun k => core_arithmetic_eq_lem_12602 t fun w => (IsAbsExistsPred204 f (c1 k) w).2) e1⟩
  have m1 := (sumDef_200.artin_galois_iff_lem_86 e1).add e0
  have log_sum_prod_exists_lem : Y * ex H ((p : A) • Z) * ex H ((p : A) • -Z) = Y := by
    rw [mul_assoc, ← E.artin_galois_eq_lem_10166 (matrix_linear_eq_lem_13588 z p) (matrix_linear_eq_lem_13588 (core_arithmetic_eq_lem_9904 z) p), smul_neg, add_neg_cancel, ArtinGaloisNs636.torus_fourier_ne_zero_lem, mul_one]
  rw [sub_mul, one_mul, sub_add_sub_cancel] at m1
  generalize Y * ex H ((p : A) • Z) = v at matrix_linear_mem_lem_1776 hm m1 log_sum_prod_exists_lem
  refine ⟨_, _, E.core_arithmetic_le_lem_1584 (core_arithmetic_eq_of_matrix_lem_476.1 hm).1 (core_arithmetic_eq_of_matrix_lem_476.1 hm).2.2 (core_arithmetic_eq_lem_9904 z), linear_recurrence_eq_lem_954 hm (polynomial_rings_prop_lem_392 u1 x), matrix_linear_eq_lem_13306 (fun i j => ?_) (matrix_eq_lem_2536 core_arithmetic_eq_lem_20322 x), ?_⟩
  · obtain q | q := lt_or_ge (H.wt i ⬝ᵥ μ) (H.wt j ⬝ᵥ μ)
    · rw [Matrix.sub_apply, matrix_linear_mem_lem_1776 i j q, show (1 : CoreArithmeticNs1920 n A) i j = 0 from schemes_curves_eq_lem_3642 _ i j q, sub_zero]; exact zero_mem _
    · exact mem_span_singleton.2 (m1 i j (by omega))
  · rw [wittMvpolyPolyDef_84, Matrix.map_mul, linear_recurrence_eq_lem_474, ← mul_assoc, ← mul_assoc, mul_assoc _ _ v, ← core_arithmetic_eq_lem_24082 (hm.1.2 _), ← mul_assoc, ← core_arithmetic_eq_zero_lem_584 hm,
      mul_assoc v, E.matrix_linear_eq_lem_830 (core_arithmetic_eq_lem_9904 z), ← mul_assoc, log_sum_prod_exists_lem]
theorem core_arithmetic_le_of_abs_lem_2 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : CoreArithmeticNs3786 p H ⊤ (2 * N) (cont_eq_lem_108 p H μ N ν A) := by
  have b : ∀ i, -(2 * N) ≤ H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ _ := fun i => abs_le.1 (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, two_mul]
    refine (abs_add_le _ _).trans (add_le_add (h i) ?_)
    rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Int.natCast_nonneg N) (w i))
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (2 * N + H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [cont_eq_lem_108, ← smul_mul_assoc, ← diagonal_smul]
    refine convexMeasureDef_422 (μ := ν + (N : ℤ) • μ) _ _ _ (fun q i j e => ?_) x
    have := b q; have := b i; have := b j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [cont_eq_lem_108, diagonal_mul_diagonal, smul_one_eq_diagonal]
    refine congrArg _ (funext fun i => ?_)
    have := b i
    rw [← pow_add]; congr 1; omega
theorem core_arithmetic_eq_lem_5016 (r : IsRegular (p : A)) (U : CoreArithmeticNs3786 p H Λ N Γ) (h : IsArtinGaloisNeZeroPred6 H Λ' g) (e : g' * Γ = Γ * g) : IsArtinGaloisNeZeroPred6 H ⊤ g' := by
  obtain ⟨Γ', q⟩ := U.2.1
  refine polynomial_rings_exists_lem_10 ⟨(isUnit_iff_isUnit_det _).2 (((det_eq_lem_190 r U).2 (show g'.det * _ = g.det * _ by
    rw [← det_mul, e, det_mul, mul_comm])).symm ▸ det_eq_of_matrix_lem_126 h), fun y => matrix_eq_lem_2352 (r.pow (2 * N)) (det_eq_lem_66 (r.pow _) q ?_)⟩
  rw [← mul_smul_comm, ← smul_mul_assoc, ← L.matrix_linear_eq_zero_lem_1314, ← L.matrix_linear_eq_zero_lem_1314, ← mulVec_smul, ← one_mulVec y, ← smul_mulVec, ← q,
    ← mulVec_mulVec, mul_assoc, ← U.1, mul_assoc, e, mulVec_mulVec _ g', e, ← mulVec_mulVec, ← mul_assoc, ← U.1, mul_smul_comm,
    ← mul_assoc, e, mul_assoc, h.1.2, smul_mul_assoc, mul_assoc]
theorem WittSubspaceNs754.core_arithmetic_exists_lem_528 (K : WittSubspaceNs754 p H μ) (ok : a.ConvexMeasureSitesNs2 p H μ ⊤) (P : MatrixLinearNs1720 p A) (s : ConvexMeasureNs1308 p H μ k a.G) (f : CoreArithmeticNs2796 p H a φ x G) (q : 4 * N < k)
    (P' : MatrixLinearNs1720 p W) {σ : W →+* W} {j : W →+* A} (e : φ.comp j = j.comp σ) {Γ} (h : Γ ∈ AbelianHeightsNs22 p H μ σ N) :
    CoreArithmeticNs3786 p H ⊤ (2 * N) (Γ.map j) ∧ ∃ G', coreArithmeticDef_382 p H μ ⊤ G' ∧ ConvexMeasureCellNs6 φ G G' (Γ.map j) := by
  obtain ⟨Z, u, z, u1, core_arithmetic_eq_lem_20322, rfl⟩ := K.core_arithmetic_exists_lem_116 ok P s f
  obtain ⟨ν, g, ⟨v, v'⟩, h, rfl⟩ := h
  have E := K.tac_step_4 P
  have matrixLinearDef_510 : ∀ {B : Type} [CommRing B] (j : W →+* B), (cont_eq_lem_108 p H μ N ν W * g).map j = cont_eq_lem_108 p H μ N ν B * g.map j := fun j => by
    rw [Matrix.map_mul, cont_eq_lem_108, diagonal_map (map_zero j)]; simp only [map_pow, map_natCast, cont_eq_lem_108]
  have v := polynomial_rings_prop_lem_392 (K.matrixLinearDef_1292 P' v) j
  simp only [ConvexMeasureCellNs6]
  rw [show (Matrix.map _ j).map φ = (Matrix.map _ σ).map j from congrArg (fun f : W →+* A => Matrix.map _ f) e, matrixLinearDef_510 σ, v', matrixLinearDef_510 j]
  have U : CoreArithmeticNs3786 p H ⊤ (2 * N) _ := schemes_curves_eq_lem_1120 (core_arithmetic_le_of_abs_lem_2 E.w h) (core_arithmetic_eq_lem_7518 (core_arithmetic_eq_of_matrix_lem_476.1 v).1)
  have c : coeffDef_30 p H μ A * (cont_eq_lem_108 p H μ N ν A * g.map j) = cont_eq_lem_108 p H μ N ν A * g.map j * coeffDef_30 p H μ A := by
    rw [mul_assoc, core_arithmetic_eq_zero_lem_584 v, ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) (commute_diagonal _ _)
  choose Z' IsConvexMeasureExistsPred82 using fun i => show (p : A) ^ (2 * N) ∣ ((cont_eq_lem_108 p H μ N ν A * g.map j) *ᵥ Z) i by
    rw [← mulVec_mulVec, cont_eq_lem_108, mulVec_diagonal]
    by_cases o : (g.map j *ᵥ Z) i = 0
    · rw [o, mul_zero]; exact dvd_zero _
    have := abs_le.1 (h i)
    rw [dotProduct_add, dotProduct_smul, (E.core_arithmetic_le_lem_1584 (core_arithmetic_eq_of_matrix_lem_476.1 v).1 (core_arithmetic_eq_of_matrix_lem_476.1 v).2.2 z i o).1, smul_eq_mul]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  generalize cont_eq_lem_108 p H μ N ν A * g.map j = Γ at U c IsConvexMeasureExistsPred82
  obtain ⟨Γ', e⟩ := U.2.1
  choose M hM using fun i j => mem_span_singleton.1 (core_arithmetic_eq_lem_20322 i j)
  have e' : Γ' * Γ = _ := (isRegular_of_isLeftRegular_det (det_eq_lem_190 P.1 U).1).1 (show Γ * _ = Γ * (p : A) ^ (2 * (2 * N)) • 1 by
    rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  have e1 : ex H Z' * (1 + (p : A) ^ (k - 2 * (2 * N)) • (Γ * of M * Γ')) * Γ = Γ * (ex H Z * u) := by
    rw [← mul_assoc Γ (ex H Z), core_arithmetic_eq_lem_24082 (Z' := Z') (matrix_eq_lem_2352 (P.1.pow (2 * N)) (by
      rw [U.1, show Γ *ᵥ Z = (p : A) ^ (2 * N) • Z' from funext IsConvexMeasureExistsPred82, L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc])), mul_assoc, mul_assoc (ex H Z'),
      sub_eq_iff_eq_add'.1 (show u - 1 = (p : A) ^ k • of M from Matrix.ext hM), add_mul, mul_add Γ, smul_mul_assoc, mul_assoc _ Γ', e',
      mul_smul_comm, smul_smul, ← pow_add, Nat.sub_add_cancel (by omega), mul_smul_comm, one_mul, mul_one, mul_one]
  exact ⟨U, _, ⟨_, core_arithmetic_eq_lem_5016 P.1 U (linear_recurrence_eq_lem_954 (E.linear_recurrence_eq_lem_116 z) (core_arithmetic_eq_of_matrix_lem_476.1 u1).1) e1, rfl⟩, by
    rw [mul_assoc, e1, ← mul_assoc, c, mul_assoc, mul_assoc]⟩

theorem core_arithmetic_eq_lem_15522 : IsSchemesCurvesExistsPred76 := core_arithmetic_prop_lem_2186 fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w mvpoly_poly_le_of_submodule_lem _ I _ _ _ _ _ P h_step_hyp_60564 f =>
  ⟨K.core_arithmetic_exists_lem_116 I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.core_arithmetic_exists_lem_528 I.ok.1 P I.ok.2.2 f q w.2.1 (core_arithmetic_mem_of_ideal_lem_12 (mem_span_singleton_self _) (core_arithmetic_exists_lem_1356 w) (ideal_le_lem_62 h_step_hyp_60564 mvpoly_poly_le_of_submodule_lem)) h).2⟩

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
