import Proofs.MatrixLinear.MatrixLinearNs1556ZmodZmod
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs1556
open Matrix Complex Filter Topology PureShimura.L MatrixLinearNs636 MatrixLinearNs2740
def MatrixLinearNs1734 : Subalgebra ℚ (ℕ → ℚ) where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∀ m, ∃ z : ℤ, d * x m = z}
  mul_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨z * z', by push_cast; rw [← h, ← h', Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨d' * z + d * z', by push_cast; rw [← h, ← h', Pi.add_apply]; ring⟩⟩
  algebraMap_mem' := fun q => ⟨q.den, q.den_pos, fun _ => ⟨q.num, q.den_mul_eq_num⟩⟩
def ArtinGaloisNs2240 : Ideal MatrixLinearNs1734 where
  carrier := {x | ∀ M : ℕ, 0 < M → ∀ᶠ m in atTop, ∃ z : ℤ, x.1 m = M * z}
  add_mem' := fun a b M h => ((a M h).and (b M h)).mono fun _ ⟨⟨z, u⟩, z', v⟩ =>
    ⟨z + z', (congrArg₂ (· + ·) u v).trans (by push_cast; ring)⟩
  zero_mem' := fun _ _ => .of_forall fun _ => ⟨0, by simp⟩
  smul_mem' := fun ⟨c, d, d0, hc⟩ x a M h => (a (M * d) (mul_pos h d0)).mono fun m ⟨z, u⟩ => by
    obtain ⟨w, v⟩ := hc m
    exact ⟨w * z, (congrArg (c m * ·) u).trans (by push_cast; rw [← v]; ring)⟩
abbrev SchemesCurvesNs4 := MatrixLinearNs1734 ⧸ ArtinGaloisNs2240
abbrev mk : MatrixLinearNs1734 →+* SchemesCurvesNs4 := Ideal.Quotient.mk ArtinGaloisNs2240
def ev (m : ℕ) : MatrixLinearNs1734 →+* ℚ := (Pi.evalRingHom _ m).comp MatrixLinearNs1734.val.toRingHom
def IsPolynomialRingsIffPred36 : (ℕ → ℤ) →+* MatrixLinearNs1734 := ((Int.castRingHom ℚ).compLeft ℕ).codRestrict MatrixLinearNs1734 fun x => ⟨1, one_pos, fun m => ⟨x m, by simp⟩⟩
def separable_eq_lem_16 (N m : ℕ) : (ℕ → ℤ) →+* ZMod N := (Int.castRingHom _).comp (Pi.evalRingHom _ m)
def matrixDetDef_42 : (ℕ → ℤ) →+* SchemesCurvesNs4 := mk.comp IsPolynomialRingsIffPred36
abbrev matrixMatrixDef_106 {n : ℕ} (R : Type) [CommRing R] : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n R := (Int.castRingHom R).mapMatrix
def IsMatrixEqPred42 {n : ℕ} (B : ℕ → CoreArithmeticNs1920 n ℤ) : CoreArithmeticNs1920 n (ℕ → ℤ) := of fun i j m => B m i j
variable {n : ℕ} {D : PolynomialRingsNs280} {e : CoreArithmeticNs1920 D.n ℝ} {π : CoreArithmeticNs1920 D.n ℚ}
theorem ext {A B : CoreArithmeticNs1920 n MatrixLinearNs1734} (h : ∀ m, (ev m).mapMatrix A = (ev m).mapMatrix B) : A = B :=
  Matrix.ext fun i j => Subtype.ext (funext fun m => congrFun₂ (h m) i j)
theorem matrix_eq_lem_2128 (B : ℕ → CoreArithmeticNs1920 n ℤ) (m) : (ev m).mapMatrix (IsPolynomialRingsIffPred36.mapMatrix (IsMatrixEqPred42 B)) = matrixMatrixDef_106 ℚ (B m) := rfl
theorem matrix_eventually_lem_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : CoreArithmeticNs1920 n ℤ) : f.mapMatrix (matrixMatrixDef_106 R A) = matrixMatrixDef_106 S A :=
  Matrix.ext fun _ _ => map_intCast f _
theorem ideal_zmod_eventually_lem {x y} (h : matrixDetDef_42 x = matrixDetDef_42 y) {N} (MatrixLinearNs996 : 0 < N) : ∀ᶠ m in atTop, separable_eq_lem_16 N m x = separable_eq_lem_16 N m y :=
  (Ideal.Quotient.eq.1 h N MatrixLinearNs996).mono fun m ⟨z, u⟩ => ((ZMod.intCast_eq_intCast_iff_dvd_sub (y m) (x m) N).2 ⟨z, by
    have : (x m : ℚ) - y m = N * z := u
    exact_mod_cast this⟩).symm
theorem mvpolyPolyDef_950 {A B : CoreArithmeticNs1920 n (ℕ → ℤ)} (h : matrixDetDef_42.mapMatrix A = matrixDetDef_42.mapMatrix B) {N} (MatrixLinearNs996 : 0 < N) :
    ∀ᶠ m in atTop, (separable_eq_lem_16 N m).mapMatrix A = (separable_eq_lem_16 N m).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all] at h ⊢
  exact fun i j => ideal_zmod_eventually_lem (h i j) MatrixLinearNs996
theorem matrix_zmod_iff_lem_18 {N : ℕ} {A B : CoreArithmeticNs1920 n ℤ} : MatrixLinearNs774 N A B ↔ matrixMatrixDef_106 (ZMod N) A = matrixMatrixDef_106 (ZMod N) B :=
  (forall₂_congr fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).symm.trans eq_comm)).trans Matrix.ext_iff
theorem core_arithmetic_le_lem_6248 {N N' : ℕ} (h : N ∣ N') : D.core_arithmetic_eq_of_matrix_lem_476 N' ≤ D.core_arithmetic_eq_of_matrix_lem_476 N := Subgroup.closure_mono fun _ a =>
  ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem core_arithmetic_mem_lem_1012 {N : ℕ} {β} (h : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) : matrixMatrixDef_106 (ZMod N) β.1 = 1 := (matrix_zmod_iff_lem_18.1 (((card_abs_eq_lem_4 D N).1 β).1 h).2).trans (map_one _)
theorem sum_ne_zero_of_abs_lem {A B : CoreArithmeticNs1920 D.n MatrixLinearNs1734} (h : ∀ N, 0 < N → 3 ∣ N → ∀ᶠ m in atTop, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N,
    (ev m).mapMatrix A = submoduleDef_162 β * (ev m).mapMatrix B) : mk.mapMatrix A = mk.mapMatrix B := Matrix.ext fun i j =>
  Ideal.Quotient.eq.2 fun M M0 => by
    choose d d0 z hz using fun k => (B k j).2
    refine (h (3 * M * ∏ k, d k) (mul_pos (mul_pos three_pos M0) (Finset.prod_pos fun k _ => d0 k))
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mono fun m ⟨β, b, c⟩ => ?_
    choose t ht using (((card_abs_eq_lem_4 D _).1 β).1 b).2 i
    choose s hs using fun k => Finset.dvd_prod_of_mem d (Finset.mem_univ k)
    refine ⟨∑ k, 3 * s k * t k * z k m, ?_⟩
    show ((ev m).mapMatrix A - (ev m).mapMatrix B) i j = _
    rw [c, ← sub_one_mul, show submoduleDef_162 β - 1 = matrixMatrixDef_106 ℚ (β.1 - 1) by rw [map_sub, map_one]; rfl, mul_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (((β.1 - 1) i k : ℤ) : ℚ) * (B k j).1 m = _
    rw [ht, hs k, ← hz]; push_cast; ring
theorem matrix_mem_lem_168 {A : CoreArithmeticNs1920 D.n MatrixLinearNs1734} (h : ∀ m, MatrixLinearNs2814 D.L ((ev m).mapMatrix A)) : MatrixLinearNs2814 D.L A := fun x => ext fun m => by
  rw [map_mul, map_mul, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, ← sum_eq_lem_322, h m]
theorem matrix_det_eq_lem_254 (el : IsAbsExistsPred82) (κ : ℕ → matrixLinearDef_768 D.n) (h : ∀ m, κ m ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : N.MatrixLinearNs34 D (IsPolynomialRingsIffPred36.mapMatrix (IsMatrixEqPred42 fun m => (κ m).1)) :=
  ⟨isUnit_det_of_right_inverse (B := IsPolynomialRingsIffPred36.mapMatrix (IsMatrixEqPred42 fun m => (κ m)⁻¹.1)) (ext fun m => by
    rw [map_mul, map_one, matrix_eq_lem_2128, matrix_eq_lem_2128, ← map_mul, Units.mul_inv, map_one]), matrix_mem_lem_168 fun m => (det_eq_lem_84 el ((el D).2.2.1 _ (h m))).2⟩

theorem val_lt_lem_128 (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (el : IsAbsExistsPred82) (fx : ArtinGaloisStruct484) (absDef_436 : IsFinrankInjEqZeroPred) (val_fld_3346 : F.PolynomialRingsNs1912) (abs_subset_lem : F.IsAbsMemPred16) (h : MatrixLinearNs342 e π) {V} (t : D.CoreArithmeticNs236 V D.y₀)
    (s : D.submoduleAbsDef V D.y₀ = D.X) (polynomial_rings_eq_lem_3886 : ∀ v, π *ᵥ v ∈ V) {ν} (T : CombinatoricsGraphNs618 D e ν) (a : ℕ → ℕ) (a0 : ∀ m, 0 < a m ∧ 3 ∣ a m)
    (a1 : ∀ N, 0 < N → ∀ᶠ m in atTop, N ∣ a m) : ∃ u, N.MatrixLinearNs34 D u ∧ u * (1 - mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 π) = 1 - mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 π ∧ ∀ g, PolynomialRingsNs2040 D g →
      ∀ A : CoreArithmeticNs1920 D.n MatrixLinearNs1734, (∀ m, (ev m).mapMatrix A = ν (a m) g) → mk.mapMatrix A * u = u * mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 g := by
  have h0 : ∀ g, PolynomialRingsNs2040 D g → ∃ A : CoreArithmeticNs1920 D.n MatrixLinearNs1734, ∀ m, (ev m).mapMatrix A = ν (a m) g := fun g k => by
    choose β _ b using fun m => (T.mem 3 g k).2 (a m) (a0 m).1 dvd_rfl (a0 m).2
    exact ⟨IsPolynomialRingsIffPred36.mapMatrix (IsMatrixEqPred42 fun m => (β m).1) * mvpolyPolyMvpolyDef_106 MatrixLinearNs1734 (ν 3 g), fun m => by rw [map_mul, b, matrix_eq_lem_1014]; rfl⟩
  choose! R hR using h0
  obtain ⟨c, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (abs_subset_lem D).2.2 ⊤ D.y₀ ⟨t.1.1, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩⟩
  obtain ⟨e', i, -, mvpoly_poly_eq_lem_1066, -⟩ := tensor_liouville_eq_lem D
  rw [← MatrixLinearNs2868.matrix_linear_eq_lem_13270 matrix_linear_eq_lem_10350 h.matrix_linear_eq_lem_2184 i] at mvpoly_poly_eq_lem_1066
  have artinGaloisDef_1108 : ∀ {g g'}, PolynomialRingsNs2040 D g → PolynomialRingsNs2040 D g' → PolynomialRingsNs2040 D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have mu : ∀ g g', PolynomialRingsNs2040 D g → PolynomialRingsNs2040 D g' → mk.mapMatrix (R (g * g')) = mk.mapMatrix (R g) * mk.mapMatrix (R g') := fun g g' k k' => by
    rw [← map_mul]
    refine sum_ne_zero_of_abs_lem fun N MatrixLinearNs996 MatrixLinearNs1366 => ?_
    obtain ⟨N', matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := T.mul N g g' MatrixLinearNs996 MatrixLinearNs1366 k k'
    refine (a1 N' matrix_linear_eq_lem_4104).mono fun m d => ?_
    obtain ⟨β, c1, c2⟩ := polynomial_rings_eq_lem_4406 _ (a0 m).1 d
    obtain ⟨β₁, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := (T.mem N _ (artinGaloisDef_1108 k k')).2 _ (a0 m).1 MatrixLinearNs1366 (mvpoly_poly_eq_lem_1986.trans d)
    obtain ⟨β₂, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ := (T.mem N _ k).2 _ (a0 m).1 MatrixLinearNs1366 (mvpoly_poly_eq_lem_1986.trans d)
    refine ⟨β₁ * β * β₂⁻¹, mul_mem (mul_mem matrix_linear_eq_lem_12938 c1) (inv_mem combinatoricsGraphDef_290), ?_⟩
    rw [map_mul, hR _ (artinGaloisDef_1108 k k'), hR _ k, hR _ k', combinatoricsGraphDef_634, c2, polynomial_rings_prop_lem_1164, ← mul_assoc (submoduleDef_162 (_ * _)), ← mul_assoc (submoduleDef_162 (_ * _)),
      show submoduleDef_162 (β₁ * β * β₂⁻¹) * submoduleDef_162 β₂ = submoduleDef_162 β₁ * submoduleDef_162 β from (matrix_eq_lem_940 _ _).symm.trans (by rw [inv_mul_cancel_right, matrix_eq_lem_940]; rfl)]
    simp only [mul_assoc]
  have cp : ∀ (z : CoreArithmeticNs1920 D.n ℚ) (A : CoreArithmeticNs1920 D.n MatrixLinearNs1734), (∀ m, (ev m).mapMatrix A * z = z * (ev m).mapMatrix A) →
      mk.mapMatrix A * mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 z = mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 z * mk.mapMatrix A := fun z A k => by
    rw [← matrix_eq_lem_1014 mk, ← map_mul, ← map_mul]
    exact congrArg _ (ext fun m => by rw [map_mul, map_mul, matrix_eq_lem_1014]; exact k m)
  have IsTensorLiouvilleLePred : LinearRecurrenceNs142 (mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 π) := h.ce.map (algebraMap ℚ SchemesCurvesNs4)
  have G : ∀ g, PolynomialRingsNs2040 D g → mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 g * mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 π = mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 π * mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 g := fun g k => by rw [← map_mul, h.polynomialRingsDef_124 el k, map_mul]
  have G' : ∀ g, PolynomialRingsNs2040 D g → mk.mapMatrix (R g) * mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 π = mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 π * mk.mapMatrix (R g) := fun g k =>
    cp _ _ fun m => by rw [hR g k]; exact h.polynomialRingsDef_124 el (T.mem _ g k).1
  obtain ⟨u, u1, -, wittMvpolyPolyDef_84, u4⟩ := artin_galois_exists_of_det_lem_2 (p := mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 π) el absDef_436 fx t s h.ce (fun x => Submodule.subset_span ⟨_, polynomial_rings_eq_lem_3886 x, rfl⟩) cm
    self_mem_nhdsWithin rfl G _ (h.polynomial_rings_dvd_of_mvpoly_poly_lem tensor_liouville_eq_lem matrix_linear_eq_lem_10350 val_fld_3346) (fun g => mk.mapMatrix (R g)) fun g k _ => ⟨⟨by
      choose β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun m => (T.int _ (a0 m).1 (a0 m).2 1 (one_mem _)).1
      have g1 := (el D).2.2.1 1 (one_mem _)
      have := (matrix_det_eq_lem_208 mk (matrix_det_eq_lem_254 el β mvpoly_poly_eq_lem_1986)).1
      rw [← show R (submoduleDef_162 1) = IsPolynomialRingsIffPred36.mapMatrix (IsMatrixEqPred42 fun m => (β m).1) from ext fun m => (hR _ g1 m).trans (polynomial_rings_eq_lem_4406 m), show submoduleDef_162 (1 : matrixLinearDef_768 D.n) = g * g⁻¹ from
        matrix_eq_lem_1670.trans (mul_nonsing_inv _ (det_eq_lem_84 el k).1).symm, mu _ _ k ((el D).2.1 g k).1, det_mul] at this
      exact isUnit_of_mul_isUnit_left this, (matrix_iff_lem_24 _ _).2 fun j => congrArg _ (matrix_mem_lem_168 (fun m => by
        rw [hR g k]; exact (det_eq_lem_84 el (T.mem _ g k).1).2) _)⟩, G' g k, fun g' k' _ _ => by rw [mu g g' k k'], fun q hq f => by
      obtain ⟨δ, η, d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330⟩ := T.coeffAbsSumDef g q hq k f
      choose κ linear_recurrence_eq_lem_486 β linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 using fun m => combinatorics_graph_eq_lem_3330 _ (a0 m).1 (a0 m).2
      have matrix_linear_mem_lem_1776 := matrix_det_eq_lem_208 mk (matrix_det_eq_lem_254 el κ linear_recurrence_eq_lem_486)
      have matrix_linear_ne_zero_lem_38 := cp π (IsPolynomialRingsIffPred36.mapMatrix (IsMatrixEqPred42 fun m => (κ m).1)) fun m => h.polynomialRingsDef_124 el ((el D).2.2.1 _ (linear_recurrence_eq_lem_486 m))
      have matrix_linear_mem_lem_616 := fun l : ℝ →ₗ[ℚ] ℚ => cp (e.map l) (IsPolynomialRingsIffPred36.mapMatrix (IsMatrixEqPred42 fun m => (κ m).1)) fun m => (matrix_eq_lem_2870 l _).symm.trans
        ((congrArg (·.map l) (mvpoly_poly_eq_lem_1066 _ ((el D).2.1 _ ((el D).2.2.1 _ (linear_recurrence_eq_lem_486 m))).2.1)).trans (matrix_eq_lem_2124 l _))
      have polynomialRingsDef_754 := sum_ne_zero_of_abs_lem (A := R g * IsPolynomialRingsIffPred36.mapMatrix (IsMatrixEqPred42 fun m => (κ m).1)) (B := IsPolynomialRingsIffPred36.mapMatrix (IsMatrixEqPred42 fun m => (κ m).1) * mvpolyPolyMvpolyDef_106 MatrixLinearNs1734 δ)
        fun N MatrixLinearNs996 _ => (a1 N MatrixLinearNs996).mono fun m d => ⟨β m, core_arithmetic_le_lem_6248 d (linear_recurrence_eq_lem_500 m), by
          rw [map_mul, map_mul, hR g k, linear_recurrence_eq_lem_320, matrix_eq_lem_1014, matrix_eq_lem_2128, mul_assoc, show submoduleDef_162 (κ m)⁻¹ * matrixMatrixDef_106 ℚ (κ m).1 = 1 from (matrix_linear_eq_lem_8980 _).2,
            mul_one, show submoduleDef_162 (β m * κ m) = submoduleDef_162 (β m) * matrixMatrixDef_106 ℚ (κ m).1 from matrix_eq_lem_940 _ _, mul_assoc]; rfl⟩
      rw [map_mul, map_mul, matrix_eq_lem_1014] at polynomialRingsDef_754
      generalize mk.mapMatrix (IsPolynomialRingsIffPred36.mapMatrix (IsMatrixEqPred42 fun m => (κ m).1)) = w at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 polynomialRingsDef_754
      refine ⟨?_, fun x b => ?_⟩
      · rintro _ ⟨l, rfl⟩
        have t1 : (e * submoduleMatrixMatrixDef_2 δ).trace = (e * submoduleMatrixMatrixDef_2 g).trace := ofReal_injective (by
          have := congrArg (fun M => (M * η⁻¹).trace) core_arithmetic_le_lem_3474
          simp only [mul_nonsing_inv_cancel_right _ _ d2.1] at this
          rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ d2.1] at this
          exact (AddMonoidHom.map_trace ofRealHom _).trans (this.trans (AddMonoidHom.map_trace ofRealHom _).symm))
        show (mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 (e.map l) * _).trace = algebraMap ℚ SchemesCurvesNs4 (e.map l * π * g).trace
        rw [← mul_nonsing_inv_cancel_right w (mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 (e.map l) * _) matrix_linear_mem_lem_1776.1, mul_assoc _ _ w, mul_assoc _ _ w, ← matrix_linear_ne_zero_lem_38, ← mul_assoc _ w, polynomialRingsDef_754,
          mul_assoc w, ← mul_assoc _ w, ← matrix_linear_mem_lem_616, trace_mul_comm, mul_assoc w, nonsing_inv_mul_cancel_left _ _ matrix_linear_mem_lem_1776.1, ← map_mul, ← map_mul,
          h.polynomialRingsDef_124 el d1, mul_assoc, matrix_linear_eq_lem_1830, matrix_eq_lem_2850, ← mul_assoc e, h.tensor_liouville_eq_lem, ← t1, ← h.tensor_liouville_eq_lem, mul_assoc, ← matrix_eq_lem_2850, ← matrix_linear_eq_lem_1830, h.tensor_liouville_eq_lem]
        exact (AddMonoidHom.map_trace (algebraMap ℚ SchemesCurvesNs4) _).symm
      · obtain ⟨x', c⟩ := h.core_arithmetic_eq_lem_154 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 el b d1 d2 d3 core_arithmetic_le_lem_3474
        exact ⟨_, ConvexMeasureGenNs.conj IsTensorLiouvilleLePred matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 (by rw [map_mul, mul_assoc, G δ d1]) (by rw [mul_assoc, G' g k]) (by
          rw [mul_assoc, polynomialRingsDef_754, map_mul, ← mul_assoc, ← matrix_linear_ne_zero_lem_38, mul_assoc]) (matrix_linear_prop_lem_240 SchemesCurvesNs4 c)⟩⟩
  refine ⟨u, u1, wittMvpolyPolyDef_84, fun g k A hA => ?_⟩
  obtain rfl : A = R g := ext fun m => (hA m).trans (hR g k m).symm
  have v1 := congrArg (mvpolyPolyMvpolyDef_106 SchemesCurvesNs4) (h.polynomial_rings_exists_lem k)
  have v2 := congrArg mk.mapMatrix (ext (A := R g * mvpolyPolyMvpolyDef_106 MatrixLinearNs1734 (1 - π)) (B := mvpolyPolyMvpolyDef_106 MatrixLinearNs1734 (1 - π)) fun m => by
    rw [map_mul, matrix_eq_lem_1014, hR g k]; exact h.polynomial_rings_exists_lem (T.mem _ g k).1)
  rw [map_mul, matrix_eq_lem_1014] at v2
  rw [map_mul] at v1
  rw [map_sub, map_one] at v1 v2
  rw [← mul_one (_ * u), ← mul_one (u * _), ← add_sub_cancel (mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 π) 1, add_sub_assoc', add_sub_assoc, mul_add, mul_add,
    u4 g k self_mem_nhdsWithin, mul_assoc _ u (1 - _), wittMvpolyPolyDef_84, v2, mul_assoc u _ (1 - _), v1, wittMvpolyPolyDef_84]

end PureShimura.MatrixLinearNs826.MatrixLinearNs1556
