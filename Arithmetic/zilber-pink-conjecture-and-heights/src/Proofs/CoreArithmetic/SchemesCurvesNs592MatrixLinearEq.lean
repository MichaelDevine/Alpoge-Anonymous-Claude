import Proofs.CoreArithmetic.SchemesCurvesNs592CoreArithmeticEqPart2
import Proofs.CoreArithmetic.SchemesCurvesNs592ConvexMeasure624

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs1452 (G PolynomialRingsNs1658 MatrixLinearNs2206)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : CoreArithmeticNs1920 n A}

theorem matrix_linear_eq_zero_lem_1342 (γ : MatrixLinearNs1452.ArtinGaloisNs636 H A) {S} {y : IsPolynomialRingsEqPred490 n A} (h : ∀ a, -H.wt a ∉ S → (matrix_linear_mem_lem_2370 H.L A *ᵥ y) a = 0) : y ∈ MatrixLinearNs1452.submoduleDef_222 H A S := by
  obtain ⟨v, a, b, -⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_592 (H := H) S y
  have : matrix_linear_mem_lem_2370 H.L A *ᵥ (v - y) = 0 := funext fun i => by
    by_cases e : -H.wt i ∈ S
    · exact MatrixLinearNs1452.convexMeasureDef_372 b (not_not.2 e)
    · rw [mulVec_sub, Pi.sub_apply, MatrixLinearNs1452.convexMeasureDef_372 a e, h i e, sub_zero]; rfl
  have : v - y = 0 := by rw [← one_mulVec (v - y), ← nonsing_inv_mul _ γ.matrix_linear_mem_lem_2370, ← mulVec_mulVec, this, mulVec_zero]
  exact sub_eq_zero.1 this ▸ a
theorem core_arithmetic_eq_lem_20328 (u : IsUnit (matrix_linear_mem_lem_2370 H.L A).det) : ∑ i, ad H.L A ((matrix_linear_mem_lem_2370 H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = 1 := by
  have d : ∀ i x, ((matrix_linear_mem_lem_2370 H.L A)⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ matrix_linear_mem_lem_2370 H.L A *ᵥ x = x i := fun i x => by
    rw [L.matrix_linear_eq_lem_2948, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, dotProduct_single, mul_one]
  have : matrix_linear_mem_lem_2370 H.L A * ∑ i, ad H.L A ((matrix_linear_mem_lem_2370 H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = matrix_linear_mem_lem_2370 H.L A := L.mvpoly_poly_coeff_eq_lem_76 fun x y => by
    rw [L.matrix_linear_eq_lem_12614, ← mulVec_mulVec, sum_mulVec, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mulVec_mulVec, ← neg_neg (x ⬝ᵥ _), ← L.matrix_eq_lem_1636, L.matrix_eq_lem_1910 _ x, L.matrix_eq_lem_1910 _ y, mulVec_neg, neg_dotProduct, dotProduct_neg,
      neg_neg, L.matrix_eq_lem_1636, neg_neg, d, mulVec_mulVec, mulVec_single_one]; rfl
  rw [← nonsing_inv_mul_cancel_left _ (∑ i, _) u, this, nonsing_inv_mul _ u]
theorem tendsto_norm_eq_lem_4 (γ : MatrixLinearNs1452.ArtinGaloisNs636 H A) (q : A →+* B) (s : Function.Surjective q) (sq : ∀ x ∈ RingHom.ker q, ∀ y ∈ RingHom.ker q, x * y = 0)
    {h : CoreArithmeticNs1920 n B} (a : IsArtinGaloisNeZeroPred6 H Λ h) : ∃ g, IsArtinGaloisNeZeroPred6 H Λ g ∧ g.map q = h := by
  classical
  have un : ∀ g : CoreArithmeticNs1920 n A, g.map q = h → IsUnit g.det := fun g e => by
    obtain ⟨y, hy⟩ := (det_eq_of_matrix_lem_126 a).exists_right_inv
    obtain ⟨y, rfl⟩ := s y
    have : g.det * y - 1 ∈ RingHom.ker q := by
      rw [RingHom.mem_ker, map_sub, map_mul, q.map_det, RingHom.mapMatrix_apply, e, hy, map_one, sub_self]
    exact .of_mul_eq_one (y * (2 - g.det * y)) (by linear_combination -sq _ this _ this)
  choose t ht using s
  let g : CoreArithmeticNs1920 n A := of fun i j => if H.wt i - H.wt j ∈ Λ then t (h i j) else 0
  have e : g.map q = h := Matrix.ext fun i j => by
    by_cases z : H.wt i - H.wt j ∈ Λ
    · exact (congrArg q (if_pos z)).trans (ht _)
    · exact (congrArg q (if_neg z)).trans ((map_zero q).trans (core_arithmetic_iff_lem_672.2 a.2 i j z).symm)
  have sg : g ∈ PolynomialRingsNs1658 H A Λ := fun i j z => if_neg z
  have hI : ∀ x, (ad H.L A (g *ᵥ x) * g - g * ad H.L A x).map q = 0 := fun x => by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_mul, Matrix.map_mul, ← matrix_sum_eq_lem_132, ← matrix_sum_eq_lem_132, ← linear_recurrence_eq_lem_50, e, a.1.2, sub_self]
  have N := matrix_linear_ne_of_mvpoly_poly_lem (L.matrixDef_478 H.L A) L.matrix_eq_lem_1910 L.matrix_linear_eq_lem_128 (core_arithmetic_eq_lem_20328 γ.matrix_linear_mem_lem_2370) (fun y => by
      rw [← L.matrix_linear_eq_lem_13338, ← mul_nonsing_inv_cancel_right _ (ad H.L A y)ᵀ γ.matrix_linear_mem_lem_2370, L.matrix_linear_eq_lem_290, neg_mul, mul_neg, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ γ.matrix_linear_mem_lem_2370])
    sq (mul_nonsing_inv _ (un g e)) (fun x i j => congrFun₂ (hI x) i j) rfl
  simp only [← L.matrix_linear_eq_lem_13338] at N
  refine (fun {f : CoreArithmeticNs1920 n A} (N : L.MatrixLinearNs2814 H.L f) (s : f ∈ PolynomialRingsNs1658 H A Λ) (e' : f.map q = h) =>
    (⟨f, ⟨⟨(isUnit_iff_isUnit_det _).2 (un _ e'), N⟩, core_arithmetic_iff_lem_672.1 s⟩, e'⟩ : ∃ g, IsArtinGaloisNeZeroPred6 H Λ g ∧ g.map q = h)) N
      (sub_mem sg (sum_mem fun i _ => ?_)) ?_
  · have s1 := MatrixLinearNs1452.matrix_linear_eq_zero_lem_206 (H := H) (R := A) (S := {H.wt i}) rfl
    refine MatrixLinearNs1452.matrix_abs_lt_lem_56 (S := {v | v + H.wt i ∈ Λ}) (S' := {v | v - H.wt i ∈ Λ})
      (MatrixLinearNs1452.submodule_eq_zero_lem_20 (MatrixLinearNs1452.matrix_linear_exists_lem_472 sg (matrix_linear_eq_zero_lem_1342 γ (S := {-H.wt i}) fun b z => ?_) ?_)) (sub_mem (MatrixLinearNs1452.matrix_abs_lt_lem_56 (S := {v | v - H.wt i ∈ Λ})
        (MatrixLinearNs1452.submodule_eq_zero_lem_20 (MatrixLinearNs1452.matrix_linear_exists_lem_472 sg s1 ?_)) sg fun v x w y => ?_) (MatrixLinearNs1452.matrix_abs_lt_lem_56 sg (MatrixLinearNs1452.submodule_eq_zero_lem_20 s1) ?_)) fun v x w y => ?_
    · rw [mulVec_mulVec, mul_nonsing_inv _ γ.matrix_linear_mem_lem_2370, one_mulVec]; exact Pi.single_eq_of_ne (fun f => z (by rw [f]; rfl)) _
    · rintro v x _ rfl; simpa using x
    · rintro v x _ rfl; simpa using x
    · have := Λ.add_mem x y; rwa [sub_add_eq_add_sub] at this
    · rintro v x _ rfl; simpa using x
    · exact Set.mem_of_eq_of_mem (show v + w = v + H.wt i + (w - H.wt i) by abel) (Λ.add_mem x y)
  · rw [Matrix.map_sub _ (map_sub q), e, sub_eq_self, ← RingHom.mapMatrix_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [RingHom.mapMatrix_apply, Matrix.map_mul, hI, mul_zero]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_152 : LinearRecurrenceNatNs8 p k g g' ↔ g.map (mk (span {(p : A) ^ k})) = g'.map (mk (span {(p : A) ^ k})) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem ideal_matrix_iff_lem : LinearRecurrenceNatNs8 p k g g' ↔ ∃ X, g = g' + (p : A) ^ k • X := ⟨fun h => by
    choose X hX using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of X, eq_add_of_sub_eq' (Matrix.ext hX)⟩,
  fun ⟨X, e⟩ i j => Ideal.mem_span_singleton.2 ⟨X i j, congrFun₂ (sub_eq_of_eq_add' e) i j⟩⟩
theorem core_arithmetic_eq_lem_17228 : LinearRecurrenceNatNs8 p k g g := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.2 rfl
theorem polynomial_rings_eq_lem_6320 (h : LinearRecurrenceNatNs8 p k g g') : LinearRecurrenceNatNs8 p k g' g := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.2 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 h).symm
theorem polynomial_rings_eq_lem_6474 (h : LinearRecurrenceNatNs8 p k g g') (h' : LinearRecurrenceNatNs8 p k g' g'') : LinearRecurrenceNatNs8 p k g g'' := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.2 ((polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 h).trans (polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 h'))
theorem matrix_linear_eq_lem_13306 {f f' : CoreArithmeticNs1920 n A} (h : LinearRecurrenceNatNs8 p k g g') (h' : LinearRecurrenceNatNs8 p k f f') : LinearRecurrenceNatNs8 p k (g * f) (g' * f') :=
  polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.2 (by rw [Matrix.map_mul, Matrix.map_mul, polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 h, polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 h'])
theorem ideal_eq_lem_292 {j : ℕ} (e : j ≤ k) (h : LinearRecurrenceNatNs8 p k g g') : LinearRecurrenceNatNs8 p j g g' := fun a b =>
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e) (h a b)
theorem sum_eq_of_matrix_lem_222 (h : LinearRecurrenceNatNs8 p k g g') (f : A →+* B) : LinearRecurrenceNatNs8 p k (g.map f) (g'.map f) := fun i j => Ideal.mem_span_singleton.2 (by
  simpa using map_dvd f (Ideal.mem_span_singleton.1 (h i j)))
theorem ideal_det_eq_lem_4 : LinearRecurrenceNatNs8 p 0 g g' := fun _ _ => Ideal.mem_span_singleton.2 (by simp)
theorem core_arithmetic_eq_of_det_lem_2 {f : CoreArithmeticNs1920 n A} (u : IsUnit f.det) (h : LinearRecurrenceNatNs8 p k (g * f) (g' * f)) : LinearRecurrenceNatNs8 p k g g' := by
  simpa only [mul_nonsing_inv_cancel_right _ _ u] using matrix_linear_eq_lem_13306 h (core_arithmetic_eq_lem_17228 (g := f⁻¹))
theorem matrix_eq_zero_lem_114 (h : LinearRecurrenceNatNs8 p (k + 1) g g') {f : A →+* B} (e : (p : B) = 0) : g.map f = g'.map f := Matrix.ext fun i j =>
  sub_eq_zero.1 (by simpa [e] using sum_eq_of_matrix_lem_222 h f i j)
theorem mvpoly_poly_lin_indep_le_lem (P : MatrixLinearNs1720 p A) {x : A} (h : ∀ j, mk (span {(p : A) ^ j}) x = 0) : x = 0 :=
  MatrixLinearNs1352.witt_subspace_eq_zero_lem_8 P.2 fun j => Ideal.span_singleton_pow (p : A) j ▸ Ideal.Quotient.eq_zero_iff_mem.1 (h j)
theorem schemes_curves_eq_lem_1380 (P : MatrixLinearNs1720 p A) {x : A} (h : IsUnit (mk (span {(p : A) ^ (k + 1)}) x)) : IsUnit x :=
  haveI := isLocalHom_of_le_jacobson_bot (span {(p : A) ^ (k + 1)})
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ (matrix_linear_eq_lem_128 P) _ k.succ_pos))
  (isUnit_map_iff _ x).1 h
theorem artin_galois_exists_lem_752 (P : MatrixLinearNs1720 p A) (h : ∀ j, IsArtinGaloisNeZeroPred6 H Λ (g.map (mk (span {(p : A) ^ j})))) : IsArtinGaloisNeZeroPred6 H Λ g :=
  ⟨⟨(isUnit_iff_isUnit_det _).2 (schemes_curves_eq_lem_1380 (k := 0) P (by rw [RingHom.map_det]; exact det_eq_of_matrix_lem_126 (h 1))), fun x => Matrix.ext fun a b =>
    sub_eq_zero.1 (mvpoly_poly_lin_indep_le_lem P fun j => by
      have := (h j).1.2 (mk _ ∘ x)
      rw [linear_recurrence_eq_lem_50, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, ← Matrix.map_mul, ← Matrix.map_mul] at this
      exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ this a b)))⟩,
   core_arithmetic_iff_lem_672.1 fun a b z => mvpoly_poly_lin_indep_le_lem P fun j => core_arithmetic_iff_lem_672.2 (h j).2 a b z⟩
theorem core_arithmetic_exists_lem_868 (γ : MatrixLinearNs2206 H A) (P : MatrixLinearNs1720 p A) (a : IsArtinGaloisNeZeroPred6 H Λ (g.map (mk (span {(p : A) ^ (k + 1)})))) :
    ∃ g', IsArtinGaloisNeZeroPred6 H Λ g' ∧ LinearRecurrenceNatNs8 p (k + 1) g' g := by
  have le : ∀ {i j : ℕ}, i ≤ j → span {(p : A) ^ j} ≤ span {(p : A) ^ i} := fun e =>
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e)
  let X := fun j => {f : CoreArithmeticNs1920 n A // IsArtinGaloisNeZeroPred6 H Λ (f.map (mk (span {(p : A) ^ (k + 1 + j)})))}
  have st : ∀ j (f : X j), ∃ f' : X (j + 1), LinearRecurrenceNatNs8 p (k + 1 + j) f'.1 f.1 := fun j f => by
    obtain ⟨y, hy, e⟩ := tendsto_norm_eq_lem_4 (γ.map (mk _)).toArtinGaloisNs636 (Ideal.Quotient.factor (le (k + 1 + j).le_succ))
      (Ideal.Quotient.factor_surjective _) (fun x hx y hy => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine (map_mul _ x y).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (j := k + 1 + j + (k + 1 + j)) (by omega) ?_))
        rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]
        exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 hx) (Ideal.Quotient.eq_zero_iff_mem.1 hy)) f.2
    choose t ht using fun a b => Ideal.Quotient.mk_surjective (y a b)
    obtain rfl : (of t).map (mk _) = y := Matrix.ext ht
    exact ⟨⟨of t, hy⟩, polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.2 e⟩
  choose F hF using st
  let s : ∀ j, X j := Nat.rec ⟨g, a⟩ F
  have hs : ∀ j, LinearRecurrenceNatNs8 p (k + 1 + j) (s (j + 1)).1 (s j).1 := fun j => hF j _
  choose t ht using fun a b => MatrixLinearNs1352.ideal_abs_exists_lem P.2 (fun j => (s j).1 a b) fun j =>
    Ideal.span_singleton_pow (p : A) j ▸ ideal_eq_lem_292 (by omega) (polynomial_rings_eq_lem_6320 (hs j)) a b
  have ht' : ∀ j, LinearRecurrenceNatNs8 p j (of t) (s j).1 := fun j => polynomial_rings_eq_lem_6320 fun a b => Ideal.span_singleton_pow (p : A) j ▸ ht a b j
  have h0 : ∀ j, LinearRecurrenceNatNs8 p (k + 1) (s j).1 g := Nat.rec core_arithmetic_eq_lem_17228 fun j h => polynomial_rings_eq_lem_6474 (ideal_eq_lem_292 (by omega) (hs j)) h
  exact ⟨of t, artin_galois_exists_lem_752 P fun j => polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 (ht' j) ▸ polynomial_rings_prop_lem_392 (s j).2 (Ideal.Quotient.factor (le (by omega))), 
    polynomial_rings_eq_lem_6474 (ht' (k + 1)) (h0 (k + 1))⟩

theorem has_deriv_deriv_eq_lem_10 : IsPolynomialRingsEqPred730 := fun _ _ _ σ => let ⟨c, c0, submoduleZmodDef_2⟩ := σ.submoduleZmodDef_2
  ⟨c, c0, fun _ _ _ hp hc _ A _ _ k P linear_recurrence_eq_lem_476 => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero linear_recurrence_eq_lem_476.ne'
    exact core_arithmetic_exists_lem_868 (submoduleZmodDef_2 c le_rfl A (core_arithmetic_eq_of_prime_lem_112 hp hc (matrix_linear_eq_lem_128 P))).1 P⟩

end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
