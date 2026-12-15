import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.CoreArithmetic.MatrixLinearNs1292MatrixLinearMvpoly
import Proofs.MatrixLinear.PolynomialRingsNs1360MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.PolynomialRingsNs1360
open PureShimura PureShimura.L PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056 Matrix Submodule Set PureShimuraBounds.PolynomialRingsNs274
open PureShimura.LT.A (coeff_deg_sum_mem_lem)
open PureShimuraBounds.K.CoreArithmeticNs186 (norm_le_lem_130 polynomialRingsDef_528 core_arithmetic_eq_lem_4304 core_arithmetic_eq_lem_8224)
open PureShimuraBounds.K (coreArithmeticDef_2880 CoreArithmeticNs1070 LinearRecurrenceNs138 matrix_linear_prop_lem_1002 absDef core_arithmetic_le_lem_2526)
variable {F G : Sc} {R n m : ℕ} {U V : MatrixLinearNs1520 n}

theorem abs_exists_lem_220 {x : IsPolynomialRingsEqPred490 n ℚ} (h : LinearRecurrenceNs128 R x) : LinearRecurrenceNs128 R (coeff_deg_sum_mem_lem x) := fun i => coeff_ne_zero_lem_18 (Rat.castHom ℂ) (h i)
theorem computable_abs_exists_lem {q : ℚ} (h : PolynomialRingsNs410 R q) : ∃ a : ℤ, R.factorial * q = a ∧ |a| ≤ (R.factorial * R : ℕ) :=
  sum_le_lem_304 ((norm_le_lem_130 R q (coeff_ne_zero_lem_18 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl)
theorem toc (h : WittSubspaceNs628 R U) : core_arithmetic_le_lem U ≤ span ℂ {x ∈ core_arithmetic_le_lem U | LinearRecurrenceNs128 R x} :=
  (matrix_linear_le_lem_2324 h).trans (span_mono (by rintro _ ⟨x, p, rfl⟩; exact ⟨matrix_linear_iff_lem_1016.2 p.1, abs_exists_lem_220 p.2⟩))
theorem matrix_linear_le_lem_1398 (h : WittSubspaceNs628 R U) : MatrixLinearNs806.MatrixLinearNs1724 U (R.factorial * R) := submodule_abs_sum_iff_lem_6 h R.factorial_pos fun _ p i => computable_abs_exists_lem (p i)
section
variable (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R)
include g b
theorem linear_recurrence_eq_lem_6 : R.factorial ≤ F R := (absDef (coreArithmeticDef_2880 b) _ 9).trans (g.le R)
theorem linear_recurrence_eq_lem_10 : R.factorial * R ≤ F R := (absDef (coreArithmeticDef_2880 b) _ 9).trans (g.le R)
theorem linear_recurrence_eq_lem_228 : R * (R.factorial * R) ≤ F R := (absDef (coreArithmeticDef_2880 b) _ 9).trans (g.le R)
variable (l : n ≤ R)
include l
theorem card_eq_lem_70 {T : Set (IsPolynomialRingsEqPred490 n ℂ)} (t : ∀ l ∈ T, LinearRecurrenceNs128 R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ coeff_deg_sum_mem_lem x = 0) : WittSubspaceNs628 (F R) U := by
  refine (artin_galois_eq_lem_7226 fun x p i => (core_arithmetic_eq_lem_4304 (Fin n) R T b ((Fintype.card_fin n).trans_le l) fun l p => matrix_linear_iff_lem_164.2 (t l p)).1 x ((h x).1 p) i).trans
    (span_mono fun x p => ⟨(h x).2 p.1, fun i => polynomial_rings_le_lem_1476 ?_ (artin_galois_le_lem_1810 g R (k := 1))⟩)
  obtain ⟨u, v⟩ := p.2 i
  rw [← Rat.coe_int_num_of_den_eq_one u] at v ⊢
  exact polynomial_rings_le_of_abs_lem_8 (by exact_mod_cast v) ((polynomial_rings_eq_lem_4406 b).trans (matrix_linear_le_lem_576 1 R))
theorem matrix_iff_of_submodule_lem {T : Set (IsPolynomialRingsEqPred490 n ℚ)} (t : ∀ l ∈ T, LinearRecurrenceNs128 R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ x = 0) : WittSubspaceNs628 (F R) U :=
  card_eq_lem_70 g b l (T := coeff_deg_sum_mem_lem '' T) (forall_mem_image.2 fun l p => abs_exists_lem_220 (t l p)) fun x => by
    simp only [h, forall_mem_image, matrix_linear_exists_lem_1202, Rat.cast_eq_zero]
theorem core_arithmetic_prop_lem_2 (h : core_arithmetic_le_lem U ≤ span ℂ {x ∈ core_arithmetic_le_lem U | LinearRecurrenceNs128 R x}) : ∃ T : Set (IsPolynomialRingsEqPred490 n ℂ), (∀ l ∈ T, LinearRecurrenceNs128 (F R) l) ∧ ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ coeff_deg_sum_mem_lem x = 0 := by
  have := ((matrix_linear_prop_of_mvpoly_poly_lem_16 g.le R (Fin n) {x ∈ core_arithmetic_le_lem U | LinearRecurrenceNs128 R x} (of fun x => x.1) 0 ⊤ b ((Fintype.card_fin n).trans_le l) (fun x => x.2.2)
    fun _ => polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1
  refine ⟨_, ?_, poly_deriv_ne_zero_of_inf_place_finrank_lem (fun _ => And.left) h ?_ fun l p => this l (funext fun s => p s.1 s.2)⟩
  exacts [fun _ p => p.2.1, fun l p s q => congrFun p.1 ⟨s, q⟩]
theorem matrix_linear_eq_of_abs_lem_4 (h : core_arithmetic_le_lem U ≤ span ℂ {x ∈ core_arithmetic_le_lem U | LinearRecurrenceNs128 R x}) : WittSubspaceNs628 (F (F R)) U :=
  let ⟨_, t, k⟩ := core_arithmetic_prop_lem_2 g b l h; card_eq_lem_70 g (abs_lt_lem_418 g b) (l.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) t k
theorem convex_measure_prop_lem_8 (h : WittSubspaceNs628 R U) (h' : WittSubspaceNs628 R V) : WittSubspaceNs628 (F (F R)) (U ⊓ V) :=
  let ⟨T, t, k⟩ := core_arithmetic_prop_lem_2 g b l (toc h); let ⟨T', t', k'⟩ := core_arithmetic_prop_lem_2 g b l (toc h')
  card_eq_lem_70 g (abs_lt_lem_418 g b) (l.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) (T := T ∪ T') (fun l p => p.elim (t l) (t' l)) fun x => by rw [mem_inf, k, k', forall_mem_union]
variable {C : Fin n → Matrix (Fin n) (Fin n) ℂ} (c : ∀ i, CoreArithmeticNs3798 R (C i))
include c
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1298 {a} (h : {a | a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a}.Countable)
    (p : a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a) : CoreArithmeticNs3798 (F^[5] R) a := by
  have := PureShimuraBounds.K.MatrixLinearNs502.coreArithmeticDef_2880 core_arithmetic_eq_lem_8224 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) n 0 := ⟨l⟩
  have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have d : IsArtinGaloisEqPred1512 (A 40 R) fun a : Matrix (Fin n) (Fin n) ℂ => a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a := matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 b) 40
  exact fun i j => polynomial_rings_le_lem_1476 (CoreArithmeticNs98.card_le_of_mvpoly_poly_lem_20 (b.trans (matrix_linear_le_lem_576 40 R)) (absDef (coreArithmeticDef_2880 b) _ 40) d h p (i, j, ())) ((core_arithmetic_le_lem_2860 3 40 R).le.trans (core_arithmetic_le_lem_2526 g (by omega) R))
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem polynomial_rings_exists_of_card_lem_8 (l' : m ≤ R) {u : Fin m → Fin n → ℂ} (k : ∀ i, LinearRecurrenceNs128 R (u i)) {x}
    (h : {x : Fin n → ℂ | (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i}.Countable)
    (p : (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i) : LinearRecurrenceNs128 (F^[5] R) x := by
  have := PureShimuraBounds.K.MatrixLinearNs502.coreArithmeticDef_2880 core_arithmetic_eq_lem_8224 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) n 0 := ⟨l⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) m 0 := ⟨l'⟩
  have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 b) u 0 := ⟨fun y => k y.1 y.2.1⟩
  have d : IsArtinGaloisEqPred1512 (A 40 R) fun x : Fin n → ℂ => (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i := matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 b) 40
  exact fun i => polynomial_rings_le_lem_1476 (CoreArithmeticNs98.card_le_of_mvpoly_poly_lem_20 (b.trans (matrix_linear_le_lem_576 40 R)) (absDef (coreArithmeticDef_2880 b) _ 40) d h p (i, ())) ((core_arithmetic_le_lem_2860 3 40 R).le.trans (core_arithmetic_le_lem_2526 g (by omega) R))
end
section
variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} (g : PolynomialRingsNs712 F) (s : PolynomialRingsNs1906 R D.L)
include s
theorem mvpoly_poly_matrix_eq_lem_12 {K : Type} [CommRing K] (i) : CoreArithmeticNs3798 R ((D.L.c i).map (Int.cast : ℤ → K)) := fun j k => polynomial_rings_le_of_abs_lem_8 (s.2.2 i j k) (polynomial_rings_eq_lem_4406 s.1)
include g
theorem artin_galois_eq_lem_1396 {K : Type} [CommRing K] : CoreArithmeticNs3798 (F (F R)) (matrix_linear_mem_lem_2370 D.L K) := fun i j => coeff_ne_zero_lem_18 (Int.castRingHom K)
  (sum_prod_le_lem_16 g (abs_lt_lem_418 g s.1) (((Finset.card_fin _).trans_le s.2.1).trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) fun k _ =>
    coeff_exists_lem_14 g s.1 ((Fintype.card_fin _).trans_le s.2.1) (mvpoly_poly_matrix_eq_lem_12 (K := ℤ) s i) (mvpoly_poly_matrix_eq_lem_12 s j) k k)
theorem mvpolyPolyIdealDef_2 (h : ∀ x, ∀ z ∈ U, ad D.L ℚ x *ᵥ z ∈ U) : WittSubspaceNs628 (F^[7] R) U := by
  obtain ⟨a, p, q, r⟩ := polyIdealPrimeDef h
  have := polynomial_rings_eq_of_mvpoly_poly_lem_1298 g s.1 s.2.1 (mvpoly_poly_matrix_eq_lem_12 s) (mvpoly_poly_prop_lem_134 D) p
  exact matrix_linear_eq_of_abs_lem_4 g (artin_galois_le_lem_900 g s.1 5) (s.2.1.trans (up g R 0 5)) (r.trans (span_mono (forall_mem_range.2 fun j => ⟨q j, (this · j)⟩)))
theorem matrix_linear_eq_lem_9048 {y} (h : D.CombinatoricsGraphNs366 y) (k : LinearRecurrenceNs128 R y) : WittSubspaceNs628 (F (F R)) (D.submoduleDef_14 y) := by
  obtain ⟨W, p, q⟩ := matrix_linear_iff_lem_1060 h
  have w : WittSubspaceNs628 (F R) W := card_eq_lem_70 g s.1 s.2.1 (T := {mvpoly_poly_eq_lem_10 y}) (forall_eq.2 fun i => coeff_ne_zero_lem_18 Complex.ofRealHom (k i)) fun l => (p l).trans (by simp)
  exact matrix_iff_of_submodule_lem g (abs_lt_lem_418 g s.1) (s.2.1.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) (T := {x ∈ W | LinearRecurrenceNs128 (F R) x}) (fun _ => And.right) fun x =>
    (q x).trans ⟨fun a l c => a l c.1, fun a l c => matrix_linear_eq_zero_lem_1342 a (w c)⟩
variable (h : WittSubspaceNs628 R U)
include h
theorem matrix_linear_eq_lem_8018 (c : U ≤ D.cen U) {x} (p : x ∈ core_arithmetic_le_lem U) (q : ad D.L ℂ x ^ 3 = -ad D.L ℂ x) : LinearRecurrenceNs128 (F^[5] R) x := by
  obtain ⟨m, l, u, k, e⟩ := sum_iff_of_submodule_abs_lem (toc h)
  exact polynomial_rings_exists_of_card_lem_8 g s.1 s.2.1 (mvpoly_poly_matrix_eq_lem_12 s) (l.trans s.2.1) k ((matrix_linear_eq_lem_3298 c).mono fun x a => And.intro ((e x).1 a.1) a.2) (And.intro ((e x).2 p) q)
theorem matrix_linear_eq_lem_12542 : WittSubspaceNs628 (F (F R)) (D.cen U) :=
  matrix_iff_of_submodule_lem g (abs_lt_lem_418 g s.1) (s.2.1.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) (by rintro _ ⟨x, p, i, rfl⟩; exact matrix_eq_lem_2300 g s p.2 i) (abs_iff_lem_186 (fun _ => And.left) h)
theorem matrix_linear_eq_lem_10610 : WittSubspaceNs628 (F (F R)) (D.deriv_sum_eq_of_coeff_lem U) := schemes_curves_le_lem_428 h fun x p z q => subset_span ⟨subset_span ⟨x, p.1, z, q.1, rfl⟩, card_eq_lem_36 g s p.2 q.2⟩
theorem matrix_linear_eq_lem_7350 {N} (d : D.SchemesCurvesNs30 U N) : D.SchemesCurvesNs30 U (F^[4] R).factorial := (matrix_linear_iff_lem_1012 (Nat.factorial_pos _)).2 fun i => by
  obtain ⟨T, t, k⟩ := core_arithmetic_prop_lem_2 g s.1 s.2.1 (toc h)
  obtain ⟨z, p, -⟩ := (matrix_linear_iff_lem_1012 d.1).1 d i
  have e := matrix_linear_ne_zero_lem_22 k (fun _ => And.left) h i
  have c := (Fintype.card_fin _).trans_le s.2.1
  have v : ∀ x : {x ∈ U | LinearRecurrenceNs128 R x}, LinearRecurrenceNs128 (F^[3] R) (coeff_deg_sum_mem_lem (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x)) := fun x =>
    abs_exists_lem_220 (matrix_card_le_lem_38 g (artin_galois_le_lem_900 g s.1 2) (c.trans (up g R 0 2)) (artin_galois_eq_lem_1396 g s) (x.2.2.mono (up g R 0 2)))
  obtain ⟨w, a, o⟩ := (matrix_linear_prop_of_mvpoly_poly_lem_16 g.le (F^[3] R) _ _ _ _ ⊤ (artin_galois_le_lem_900 g s.1 3) (c.trans (up g R 0 3)) (by
    rintro (l | x); exacts [(t l l.2).mono (up g R 1 3), v x]) (by rintro (l | x); exacts [polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (artin_galois_le_lem_900 g s.1 3)), v x i])).2 z ((e z).2 p)
  exact ⟨w, (e w).1 a, fun j => (computable_abs_exists_lem (o j)).imp fun _ => And.left⟩
end
variable (h : ArtinGaloisNs3068 F G)
include h
theorem matrixLinearDef_1370 : CoreArithmeticNs3092 G := fun D R U V s => have g := h.1
  ⟨fun a => (matrix_linear_eq_of_abs_lem_4 g s.1 s.2.1 a).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 2), fun a => (mvpolyPolyIdealDef_2 g s a).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 7), fun _ a b => (matrix_linear_eq_lem_9048 g s a b).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 2), fun a =>
    ⟨fun b => (convex_measure_prop_lem_8 g s.1 s.2.1 a b).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 2), (matrix_linear_eq_lem_12542 g s a).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 2), (matrix_linear_eq_lem_10610 g s a).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 2),
      fun _ d => ⟨_, (linear_recurrence_eq_lem_6 g (artin_galois_le_lem_900 g s.1 4)).trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 5), matrix_linear_eq_lem_7350 g s a d⟩, fun _ p c i => polynomial_rings_le_lem_1476 (polynomial_rings_eq_of_coeff_lem_18 Complex.ofRealHom Complex.ofReal_injective
        (matrix_linear_eq_lem_8018 g s a c (PureShimura.LT.A.artin_galois_iff_lem_40.2 p.2.2) (convexMeasureDef_696 p.1) i)) (h.mvpoly_poly_tot_deg_ne_zero_lem R 5), let ⟨m, φ, r, b, e⟩ := IsAbsExistsPred10 (matrix_linear_le_lem_1398 a)
      ⟨m, φ, r, fun i j => polynomial_rings_le_of_abs_lem_8 (K := ℤ) ((b i j).trans (Int.ofNat_le.2 (((Nat.mul_le_mul_right _ s.2.1).trans (linear_recurrence_eq_lem_228 g s.1)).trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 1))))
        ((polynomial_rings_eq_lem_4406 s.1).trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 0)), e⟩⟩⟩
theorem matrix_linear_eq_lem_13878 : IsMatrixLinearLePred44 G := fun _ R _ s a c _ p q => (matrix_linear_eq_lem_8018 h.1 s a c p q).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 5)
theorem artin_galois_le_of_submodule_sum_lem : IsLinIndepExistsPred20 G := fun R _ _ b _ => ⟨fun a => (matrix_linear_le_lem_1398 a).trans (span_mono fun _ ⟨p, z, e, k⟩ => ⟨p, z, e, fun i =>
    (k i).trans (Int.ofNat_le.2 ((linear_recurrence_eq_lem_10 h.1 b).trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 1)))⟩),
  fun a => le_trans a (span_mono (by rintro _ ⟨p, z, rfl, k⟩; exact ⟨p, fun i => polynomial_rings_le_of_abs_lem_8 (k i) (polynomial_rings_eq_lem_4406 b)⟩))⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem : IsMvpolyPolySumExistsPred10 G := fun R σ _ S b c s => by
  have g := h.1
  obtain ⟨f, k, -⟩ := polynomialRingsDef_528 R {z | PolynomialRingsNs410 R z} b fun _ => id
  obtain ⟨m, l, u, p, i, q⟩ := lin_indep_exists_lem f s
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) {z : ℂ | PolynomialRingsNs410 R z}.ncard 1 := ⟨k⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card σ) 0 := ⟨c⟩
  replace l : m ≤ F R := l.trans ((absDef (coreArithmeticDef_2880 b) _ 9).trans (g.le R))
  obtain ⟨t, a, j, e⟩ := matrix_linear_exists_lem_1214 (S := S) i (fun k => subset_span (p k)) (F (F R)).factorial_pos fun x o => by
    obtain ⟨z, r⟩ := q x o
    obtain ⟨w, r', v⟩ := (matrix_linear_prop_of_mvpoly_poly_lem_16 g.le (F R) (Fin m) σ (of u)ᵀ x ⊤ (abs_lt_lem_418 g b) ((Fintype.card_fin m).trans_le l)
      (fun i k => polynomial_rings_le_lem_1476 (s _ (p k) i) (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) ((s x o).mono (witt_subspace_le_of_fin_place_ideal_lem_2 g R))).2 z ((matrix_linear_eq_lem_120 u z).trans r)
    exact ⟨w, (matrix_linear_eq_lem_120 u w).symm.trans r', fun k => (computable_abs_exists_lem (v k)).imp fun _ => And.left⟩
  obtain ⟨β, w⟩ := matrix_linear_exists_lem_774 j e
  have d : ((F (F R)).factorial : ℤ) ≤ (F^[3] R : ℕ) := Int.ofNat_le.2 (linear_recurrence_eq_lem_6 g (artin_galois_le_lem_900 g b 2))
  refine ⟨m, l.trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 1), β, fun j => ?_⟩
  have polynomial_rings_eq_lem_3516 := artin_galois_le_lem_900 g b 3
  have v := fun k => artin_galois_eq_lem_796 g polynomial_rings_eq_lem_3516 (polynomial_rings_le_of_abs_lem_8 (K := ℚ) ((a j k).trans d) (polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516))
    (poly_coeff_nat_deg_ne_zero_lem (polynomial_rings_le_of_abs_lem_8 (K := ℚ) (c := ((F (F R)).factorial : ℕ)) ((Nat.abs_cast _).trans_le d) (polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516)))
  simp only [Int.cast_natCast] at v
  have z := matrix_card_le_lem_38 g (abs_lt_lem_418 g polynomial_rings_eq_lem_3516) (M := (of u)ᵀ) (((Fintype.card_fin m).trans_le l).trans (up g R 1 4))
    (fun i k => polynomial_rings_le_lem_1476 (s _ (p k) i) (up g R 0 4)) (abs_exists_lem_220 v)
  rw [w, ← matrix_linear_eq_lem_120]
  exact z.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 5)

end PureShimuraBounds.MatrixLinearNs1292.PolynomialRingsNs1360
