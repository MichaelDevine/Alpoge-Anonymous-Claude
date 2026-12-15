import Proofs.MatrixLinear.MatrixLinearNs1292LinearRecurrenceNs94
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.ArtinGalois.AArtinGaloisIff
import Proofs.MatrixLinear.LTMatrixLinear828

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2270
open PureShimura Matrix Complex PureShimura.L PureShimura.Lie PureShimura.LT.A PureShimuraBounds.PolynomialRingsNs274 Submodule
variable {F G : Sc} {R R' k n r : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} {E : Top.CoreArithmeticNs2402} {M : MatrixLinearNs942 r} {U : MatrixLinearNs1520 n} {x y : IsPolynomialRingsEqPred490 n ℂ} {z : ℂ}

theorem polynomial_rings_eq_lem_4406 (b : ContainsSpecialLinear R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem polynomial_rings_le_lem_80 (g : PolynomialRingsNs712 F) (R : ℕ) : A 1 R ≤ F R := (mono_eq_lem_126 (by omega) R).trans (g.le R)
theorem witt_subspace_le_of_fin_place_ideal_lem_2 (g : PolynomialRingsNs712 F) (R : ℕ) : R ≤ F R := (matrix_linear_le_lem_576 1 R).trans (polynomial_rings_le_lem_80 g R)
theorem polynomial_rings_eq_lem_4284 (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (k : ℕ) (h : k ≤ 16384 := by omega) : tensorPower^[k] R ≤ F R := (mvpoly_poly_le_lem_174 b h).trans (polynomial_rings_le_lem_80 g R)
theorem up (g : PolynomialRingsNs712 F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (witt_subspace_le_of_fin_place_ideal_lem_2 g) h R
theorem matrix_linear_le_lem_2164 {σ K : Type} [CommRing K] {x : σ → K} (h : LinearRecurrenceNs128 R x) (l : R ≤ R') : LinearRecurrenceNs128 R' x := fun i => polynomial_rings_le_lem_1476 (h i) l
theorem inj_iff_lem_26 (h : PolynomialRingsNs1906 R L) (l : R ≤ R') : PolynomialRingsNs1906 R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem poly_iff_of_inj_lem {K : Type} [CommRing K] (f : K →+* ℂ) (i : Function.Injective f) {x : K} : PolynomialRingsNs410 R (f x) ↔ PolynomialRingsNs410 R x :=
  exists_congr fun P => by rw [show Polynomial.aeval (f x) P = f _ from Polynomial.aeval_algHom_apply f.toIntAlgHom x P, map_eq_zero_iff f i]
theorem poly_le_lem_50 (σ : LinearRecurrenceNs94) (h : PolynomialRingsNs410 R z) : PolynomialRingsNs410 R (σ z) := (poly_iff_of_inj_lem σ.toRingHom σ.injective).2 h
open Polynomial in
theorem polynomial_rings_exists_lem_342 (l : 2 ≤ R) : PolynomialRingsNs410 R I := by
  refine ⟨.X ^ 2 + .C 1, (monic_X_pow_add_C (1 : ℤ) two_ne_zero).ne_zero, by rwa [natDegree_X_pow_add_C], fun i => ?_, by simp⟩
  rw [coeff_add, coeff_X_pow, coeff_C, abs_le]
  split_ifs <;> omega
theorem sum_eq_lem_42 {u v : Fin n → ℂ} (l : 2 ≤ R) (c : n ≤ R) (h : LinearRecurrenceNs128 R u) (h' : LinearRecurrenceNs128 R v) : PolynomialRingsNs410 (tensorPower^[8] R) (∑ a, u a * v a) :=
  card_sum_prod_le_lem_10 (R := tensorPower^[4] R) (((Finset.card_fin n).trans_le c).trans (polynomial_rings_le_lem_384 4 R)) fun a _ => card_sum_le_lem_134 (h a) (h' a) l
theorem matrix_eq_lem_1740 (s : PolynomialRingsNs1906 R L) (h : LinearRecurrenceNs128 R x) : CoreArithmeticNs3798 (tensorPower^[8] R) (ad L ℂ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact sum_eq_lem_42 (polynomial_rings_eq_lem_4406 s.1) s.2.1 h fun a => polynomial_rings_le_of_abs_lem_8 (s.2.2 a i j) (polynomial_rings_eq_lem_4406 s.1)
theorem matrix_linear_eq_lem_6978 (s : PolynomialRingsNs1906 R L) (h : LinearRecurrenceNs128 R x) (h' : LinearRecurrenceNs128 R y) : LinearRecurrenceNs128 (tensorPower^[16] R) (B L x y) := fun i =>
  sum_eq_lem_42 (R := tensorPower^[8] R) ((polynomial_rings_eq_lem_4406 s.1).trans (polynomial_rings_le_lem_384 8 R)) (s.2.1.trans (polynomial_rings_le_lem_384 8 R)) (matrix_eq_lem_1740 s h i) (matrix_linear_le_lem_2164 h' (polynomial_rings_le_lem_384 8 R))
theorem artin_galois_le_of_submodule_sum_lem (s : PolynomialRingsNs1906 R L) {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (w : Lie.Sub L W) : ∃ k ≤ n, Lie.Sub L (span ℂ {x ∈ W | LinearRecurrenceNs128 (tensorPower^[16 * k] R) x}) := by
  by_contra! c
  have : ∀ k ≤ n + 1, k ≤ Module.finrank ℂ (span ℂ {x ∈ W | LinearRecurrenceNs128 (tensorPower^[16 * k] R) x}) := fun k => by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      refine fun l => (ih (by omega)).trans_lt (finrank_lt_finrank_of_lt (lt_of_le_of_ne (span_mono fun x a =>
        ⟨a.1, matrix_linear_le_lem_2164 a.2 (polynomial_rings_le_lem_1484 (by omega) R)⟩) fun e => c k (by omega) fun x a y b => e.ge ?_))
      refine (span_le (p := comap ((B L).flip y) (span ℂ {x ∈ W | LinearRecurrenceNs128 (tensorPower^[16 * (k + 1)] R) x}))).2 (fun x a => ?_) a
      refine (span_le (p := comap (B L x) (span ℂ {x ∈ W | LinearRecurrenceNs128 (tensorPower^[16 * (k + 1)] R) x}))).2
        (fun y b => subset_span ⟨w x a.1 y b.1, ?_⟩) b
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      exact matrix_linear_eq_lem_6978 (inj_iff_lem_26 s (polynomial_rings_le_lem_384 _ R)) a.2 b.2
  exact absurd (((this _ le_rfl).trans (finrank_le _)).trans_eq (Module.finrank_fin_fun ℂ)) (by omega)
theorem matrix_det_ne_zero_of_sum_lem_6 (c : CombinatoricsGraphAlgNs M) : M.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := c.pos
  obtain ⟨v, a, e⟩ := exists_vecMul_eq_zero_iff.2 z
  exact (p.dotProduct_mulVec_pos a).ne' (by rw [star_trivial, dotProduct_mulVec, ← vecMul_vecMul, e, zero_vecMul, zero_dotProduct])
variable (P : MatrixLinearNs946 L J E M U)
include P
theorem card_le_of_matrix_lem : r ≤ n := by
  have t := det_eq_lem_342 P
  have li : LinearIndependent ℂ fun j => B L (P.e j) (P.f j) := Fintype.linearIndependent_iff.2 fun c z => congrFun
    (eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom ℂ).mapMatrix M)
      (by rw [← RingHom.map_det]; exact Int.cast_ne_zero.2 (matrix_det_ne_zero_of_sum_lem_6 P.matrix_linear_le_lem_378.1)) (funext fun i => by
        have := congrArg (B L · (P.e i)) z
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, t.he, smul_smul, ← Finset.sum_smul, map_zero,
          LinearMap.zero_apply] at this
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans ((smul_eq_zero.1 this).resolve_right (t.e0 i))))
  simpa using li.fintype_card_le_finrank
theorem matrix_linear_eq_zero_lem_170 (h : J ∈ matrix_linear_nonempty_lem_12 L) (a : x ∈ core_arithmetic_le_lem U) (b : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 := by
  have s : Lie.Sub L (core_arithmetic_le_lem U) := P.gen.1.1
  have polynomial_rings_mem_lem_312 := fun σ i => submodule_matrix_mem_lem_18 σ _ (submodule_le_lem_98 P (submodule_mem_lem_332 i))
  refine polynomial_rings_dvd_of_mvpoly_poly_lem h (submodule_matrix_mem_lem_18 val_lt_lem_128) (fun w a => (gen P (deriv_sum_eq_of_coeff_lem s s (mvpoly_poly_eq_lem_10 J)) (fun σ i => ⟨polynomial_rings_mem_lem_312 σ i,
    mem_comap.2 (by rw [matrix_linear_eq_lem_5466]; exact smul_mem _ _ (polynomial_rings_mem_lem_312 σ i))⟩) a).2) x a fun u c => ?_
  have k : ∀ u ∈ core_arithmetic_le_lem U, ∀ y, toBilin' (matrix_linear_mem_lem_2370 L ℂ) x (B L u y) = 0 := fun u c y => by
    rw [toBilin'_apply', artin_galois_eq_lem_5694, ← neg_eq_zero, ← matrix_eq_lem_1636, ← artin_galois_eq_lem_5694, det_sum_eq_of_matrix_lem,
      show B L x u = 0 from (gen P (deriv_sum_eq_of_coeff_lem s matrix_linear_iff_lem_1272 x) (fun σ i => ⟨polynomial_rings_mem_lem_312 σ i, b σ i⟩) c).2, neg_zero, zero_dotProduct]
  refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := core_arithmetic_le_lem U ⊓ LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 L ℂ) x))
    (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨polynomial_rings_mem_lem_312 σ i, ?_⟩) c).2
  have := k _ (submodule_matrix_mem_lem_18 σ _ (submodule_le_lem_98 P (artin_galois_mem_lem_134 (submodule_mem_lem_332 i) (submodule_le_lem_174 i)))) (S σ (P.e i))
  rw [← matrix_eq_lem_1498, (det_eq_lem_342 P).artinGaloisDef_18, artin_galois_eq_lem_8172, map_smul, map_ofNat] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem abs_le_lem_452 (h : J ∈ matrix_linear_nonempty_lem_12 L) (σ : LinearRecurrenceNs94) (i : Fin r) : |P.μ σ i| ≤ 1 := by
  obtain ⟨m, a, b⟩ := LT.norm_le_of_matrix_abs_lem_2 h (artin_galois_exists_lem_728 ((det_eq_lem_342 P).e0 i)) (matrix_linear_eq_lem_5466 P σ i)
  rwa [Int.cast_injective (mul_left_cancel₀ I_ne_zero b)]
theorem matrix_linear_eq_lem_12198 (s : PolynomialRingsNs1906 R L) {i : Fin r} (h : LinearRecurrenceNs128 R (P.e i)) : LinearRecurrenceNs128 (tensorPower^[40] R) (P.f i) := fun k => by
  have t := det_eq_lem_342 P
  have l : ∀ j, 2 ≤ tensorPower^[j] R := fun j => (polynomial_rings_eq_lem_4406 s.1).trans (polynomial_rings_le_lem_384 j R)
  have c : LinearRecurrenceNs128 R (S val_lt_lem_128 (P.e i)) := fun k => poly_le_lem_50 val_lt_lem_128 (h k)
  obtain ⟨j, a⟩ := Function.ne_iff.1 (t.e0 i)
  have := card_sum_le_lem_134 (card_sum_le_lem_134 (polynomial_rings_le_lem_1476 (polynomial_rings_le_lem_932 (h j) (h j) (l 0)) (polynomial_rings_le_lem_1484 (l := 32) (by omega) R))
    (poly_coeff_nat_deg_ne_zero_lem (matrix_linear_eq_lem_6978 (inj_iff_lem_26 s (polynomial_rings_le_lem_384 16 R)) (matrix_linear_eq_lem_6978 s h c) (matrix_linear_le_lem_2164 h (polynomial_rings_le_lem_384 16 R)) j)) (l 32)) (polynomial_rings_le_lem_1476 (c k) (polynomial_rings_le_lem_384 36 R)) (l 36)
  rw [t.polynomial_rings_eq_lem_2330, map_smul, map_smul, LinearMap.smul_apply, t.artinGaloisDef_18] at this
  have e : P.f i k = (P.e i j + P.e i j) * (P.c i * (2 * P.e i j))⁻¹ * (P.c i * P.f i k) := by
    have := t.coeff_eq_lem_2 i
    replace a : P.e i j ≠ 0 := a
    field_simp <;> ring
  exact (congrArg (PolynomialRingsNs410 _) e).mpr this
omit P

theorem matrix_linear_eq_lem_11564 (g : PolynomialRingsNs712 F) (h : ∀ R, IsCombinatoricsGraphLePred60 F R ≤ G R) (lin : SumStruct4 F) (matrixLinearDef_1370 : CoreArithmeticNs3092 F) : ArtinGaloisNs2522 G := fun D R J E r M U P s matrix_eq_zero_lem_168 _ p => by
  have t := det_eq_lem_342 P
  have hp : J ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ matrix_eq_zero_lem_168
  have prop_fld_1360 : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => inj_iff_lem_26 s (up g R 0 k)
  have polynomial_rings_eq_lem_2330 : ∀ σ i, LinearRecurrenceNs128 R (S σ (P.e i)) := fun σ i k => poly_le_lem_50 σ ((p.2 i).1 k)
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := artin_galois_le_of_submodule_sum_lem s (W := core_arithmetic_le_lem U) P.gen.1.1
  have sqrtNormIntegralDef : tensorPower^[16 * k] R ≤ F^[2] R := ((submodule_abs_le_lem_32.iterate _ (witt_subspace_le_of_fin_place_ideal_lem_2 g R)).trans (polynomial_rings_le_lem_660 (((mul_assoc 4 16 k).ge.trans
    (tensor_liouville_le_lem_8 (polynomial_rings_eq_lem_4406 s.1) (linear_recurrence_eq_lem_486.trans s.2.1))).trans (polynomial_rings_eq_lem_4284 g s.1 1)))).trans (polynomial_rings_le_lem_80 g _)
  have sp : core_arithmetic_le_lem U ≤ span ℂ {x ∈ core_arithmetic_le_lem U | LinearRecurrenceNs128 (F^[2] R) x} := (gen P linear_recurrence_eq_lem_500 fun σ i => subset_span
    ⟨submodule_matrix_mem_lem_18 σ _ (submodule_le_lem_98 P (submodule_mem_lem_332 i)), matrix_linear_le_lem_2164 (polynomial_rings_eq_lem_2330 σ i) (polynomial_rings_le_lem_384 _ R)⟩).trans (span_mono fun _ a => ⟨a.1, matrix_linear_le_lem_2164 a.2 sqrtNormIntegralDef⟩)
  refine ⟨card_le_of_matrix_lem P, fun i => ?_, le_trans ((matrixLinearDef_1370 D _ U U (sl 2)).1 sp) (span_mono fun _ a => ⟨a.1, matrix_linear_le_lem_2164 a.2 (prop_fld_1360 3 (by omega))⟩), fun hj => ?_⟩
  · obtain ⟨k, a⟩ := Function.ne_iff.1 (t.linear_recurrence_eq_lem_96 i)
    rw [(eq_mul_inv_iff_mul_eq₀ a).2 (congrFun (t.polynomial_rings_eq_lem_2330 i) k).symm]
    exact polynomial_rings_le_lem_1476 (card_sum_le_lem_134 (polynomial_rings_eq_lem_2330 val_lt_lem_128 i k) (poly_coeff_nat_deg_ne_zero_lem ((p.2 i).2 k)) (polynomial_rings_eq_lem_4406 s.1)) ((polynomial_rings_eq_lem_4284 g s.1 4).trans (prop_fld_1360 1 (by omega)))
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, -⟩ := exists_fun_fin_finrank_span_eq ℂ {x ∈ core_arithmetic_le_lem U | LinearRecurrenceNs128 (F^[2] R) x}
  have c := ((finrank_le (span ℂ {x ∈ core_arithmetic_le_lem U | LinearRecurrenceNs128 (F^[2] R) x})).trans_eq (Module.finrank_fin_fun ℂ)).trans s.2.1
  obtain ⟨w, hw⟩ := (mem_span_range_iff_exists_fun ℂ).1 (core_arithmetic_eq_lem_20322.ge (sp (artin_galois_iff_lem_40.2 hj)))
  have mv : ∀ w (q : LinearRecurrenceNs94 × Fin r × Fin D.n), (of (fun (q : LinearRecurrenceNs94 × Fin r × Fin D.n) a => B D.L (u a) (S q.1 (P.e q.2.1)) q.2.2) *ᵥ w) q =
      B D.L (∑ a, w a • u a) (S q.1 (P.e q.2.1)) q.2.2 := fun w q => by
    simp only [mulVec, dotProduct, of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨v, v1, v2, -⟩ := ((lin (F^[3] R) _ _ _ (fun q : LinearRecurrenceNs94 × Fin r × Fin D.n => B D.L (mvpoly_poly_eq_lem_10 J) (S q.1 (P.e q.2.1)) q.2.2) ⊤ (sl 3).1
    (((Fintype.card_fin _).trans_le c).trans (up g R 0 3))
    (fun q a => polynomial_rings_le_lem_1476 (matrix_linear_eq_lem_6978 (sl 2) (u1 a).2 (matrix_linear_le_lem_2164 (polynomial_rings_eq_lem_2330 _ _) (up g R 0 2)) q.2.2) (polynomial_rings_eq_lem_4284 g (sl 2).1 16)) fun q => by
      beta_reduce
      rw [matrix_linear_eq_lem_5466 P]
      exact polynomial_rings_le_lem_1476 (card_sum_le_lem_134 (card_sum_le_lem_134 (polynomial_rings_exists_lem_342 (polynomial_rings_eq_lem_4406 s.1)) (polynomial_rings_le_of_abs_lem_8 ((abs_le_lem_452 P hp _ _).trans (Int.ofNat_le.2 (polynomial_rings_eq_lem_4406 s.1 (k := 1)))) (polynomial_rings_eq_lem_4406 s.1)) (polynomial_rings_eq_lem_4406 s.1))
        (polynomial_rings_le_lem_1476 (polynomial_rings_eq_lem_2330 _ _ _) (polynomial_rings_le_lem_384 4 R)) ((polynomial_rings_eq_lem_4406 s.1).trans (polynomial_rings_le_lem_384 4 R))) ((polynomial_rings_eq_lem_4284 g s.1 8).trans (up g R 1 3))).1
    fun _ => ⟨trivial, fun _ => trivial⟩).2 w (funext fun q => (mv w q).trans (by rw [hw]))
  have e := sub_eq_zero.1 (matrix_linear_eq_zero_lem_170 P hp (sub_mem (artin_galois_iff_lem_40.2 hj) (sum_mem fun a (_ : a ∈ Finset.univ) => smul_mem _ (v a) (u1 a).1)) fun σ i => by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact funext fun l => ((mv v (σ, i, l)).symm.trans (congrFun v1 _)).symm)
  refine fun l => (poly_iff_of_inj_lem ofRealHom ofReal_injective).1 ?_
  rw [show ofRealHom (J l) = ∑ a, v a * u a l from (congrFun e l).trans (Finset.sum_apply _ _ _)]
  exact polynomial_rings_le_lem_1476 (sum_eq_lem_42 (polynomial_rings_eq_lem_4406 (sl 4).1) (c.trans (up g R 0 4)) v2 fun a => polynomial_rings_le_lem_1476 ((u1 a).2 l) (up g R 2 4))
    ((polynomial_rings_eq_lem_4284 g (sl 4).1 8).trans (prop_fld_1360 5 (by omega)))

theorem matrixLinearDef_426 (b : ContainsSpecialLinear R) : ∃ E, CombinatoricsGraphNs366 E ∧ PolynomialRingsNs90 R E ∧ ∀ l, PolynomialRingsNs410 R l → (∀ σ : LinearRecurrenceNs94, star (σ l) = -σ l) → l ∈ E := by
  have m : ∀ l, PolynomialRingsNs410 R l → (∀ σ : LinearRecurrenceNs94, star (σ l) = -σ l) → l ∈ IntermediateField.adjoin ℚ {l : ℂ | PolynomialRingsNs410 R l ∧ ∀ σ : LinearRecurrenceNs94, star (σ l) = -σ l} :=
    fun l a c => IntermediateField.subset_adjoin ℚ _ (by exact ⟨a, c⟩)
  have : Finite {l : ℂ | PolynomialRingsNs410 R l ∧ ∀ σ : LinearRecurrenceNs94, star (σ l) = -σ l} := (K.CoreArithmeticNs186.polynomialRingsDef_528 R _ b fun _ a => a.1).1
  refine ⟨IntermediateField.adjoin ℚ {l : ℂ | PolynomialRingsNs410 R l ∧ ∀ σ : LinearRecurrenceNs94, star (σ l) = -σ l}, ⟨IntermediateField.finiteDimensional_adjoin fun l ⟨⟨P, k⟩, _⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
    ⟨P, k.1, k.2.2.2⟩).isIntegral, ⟨I, m I (polynomial_rings_exists_lem_342 (polynomial_rings_eq_lem_4406 b)) fun σ => ?_, by simp⟩, fun σ a k => ?_⟩,
    IntermediateField.adjoin.mono _ _ _ fun l a => ⟨m l a.1 a.2, a.1⟩, m⟩
  · obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 (show σ I ^ 2 = I ^ 2 by rw [← map_pow, I_sq, map_neg, map_one]) <;> simp [e]
  induction k using IntermediateField.adjoin_induction with
  | mem a k => exact ⟨m _ (poly_le_lem_50 σ k.1) fun τ => k.2 (σ.trans τ), by rw [k.2 σ, show star a = -a from k.2 (.refl ℂ), map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2270

namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2270
open PureShimura Matrix Complex PureShimura.L PureShimura.Lie PureShimura.LT PureShimuraBounds.PolynomialRingsNs274 Module
variable {F G : Sc} {R n : ℕ} {L : MatrixMatrixSumStruct n} {y : IsPolynomialRingsEqPred490 n ℝ} {E : Top.CoreArithmeticNs2402}
def SchemesCurvesNs920 (F : Sc) : Prop := ∀ R n (M : CoreArithmeticNs1920 n ℂ) (l : ℂ) x, ContainsSpecialLinear R → n ≤ R → CoreArithmeticNs3798 R M → x ≠ 0 → M *ᵥ x = l • x → PolynomialRingsNs410 (F R) l
variable (L y E) in
def sumDef_210 (H : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)) (Q : IsPolynomialRingsEqPred490 n ℂ → Prop) : Prop := mvpoly_poly_eq_lem_10 y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
  (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
  ∀ (β : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : IsPolynomialRingsEqPred490 n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧ Q w ∧
    ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w
theorem matrix_linear_exists_lem_882 (g : PolynomialRingsNs712 F) (ln : SumStruct4 F) (ev : SchemesCurvesNs920 F) (s : PolynomialRingsNs1906 R L) (h : y ∈ matrix_linear_nonempty_lem_12 L) {a : MatrixLinearNs1520 n} (a0 : WittSubspaceNs628 R a) (a1 : y ∈ matrixLinearDef_666 a)
    (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) : ∃ H E, CombinatoricsGraphNs366 E ∧ PolynomialRingsNs90 (F^[2] R) E ∧ sumDef_210 L y E H (LinearRecurrenceNs128 (F^[4] R)) := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (matrixLinearDef_828 n '' a) ↔ ∀ t ∈ a, ad L ℂ (matrixLinearDef_828 n t) *ᵥ x = 0 := fun x =>
    (matrix_linear_mem_of_submodule_lem_112 (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((matrix_linear_eq_lem_13454 t ▸ matrix_linear_eq_lem_12494 φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← matrix_linear_eq_lem_12494, ← matrix_linear_eq_lem_13454, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (T : Set (IsPolynomialRingsEqPred490 n ℚ)) (β : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ T, ad L ℂ (matrixLinearDef_828 n t) *ᵥ z = β (matrixLinearDef_828 n t) • z) →
      ∀ x ∈ Submodule.span ℂ (matrixLinearDef_828 n '' T), ad L ℂ x *ᵥ z = β x • z := fun T β z k x u => (matrix_eq_lem_1910 x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (matrix_eq_lem_1910 _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (matrix_linear_prop_of_prime_lem_26 t) *ᵥ y = 0 := fun t u => matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun x v => by
    rw [matrix_linear_eq_lem_6016, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => mvpolyPolySumDef_28 (x := x) (l := l) h ((matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← matrix_linear_eq_lem_13572] at sk
  have sl := fun k => inj_iff_lem_26 s (up g R 0 k)
  obtain ⟨E, cm, sf, m⟩ := matrixLinearDef_426 (sl 2).1
  refine ⟨_, E, cm, sf, (hc _).2 fun t u => by rw [matrix_linear_eq_lem_13572, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← matrix_linear_eq_lem_2016 σ, ← matrix_eq_lem_910, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin _ 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  have polynomialRingsDef_692 : ∀ t, LinearRecurrenceNs128 R t → CoreArithmeticNs3798 (F R) (ad L ℂ (matrixLinearDef_828 n t)) := fun t u i =>
    matrix_linear_le_lem_2164 (matrix_eq_lem_1740 s (fun j => (poly_iff_of_inj_lem (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).2 (u j)) i) (polynomial_rings_eq_lem_4284 g s.1 8)
  have artin_galois_le_lem_2234 : ∀ t ∈ a, LinearRecurrenceNs128 R t → PolynomialRingsNs410 (F^[2] R) (β (matrixLinearDef_828 n t)) := fun t u v => ev _ _ _ _ _ (sl 1).1 (sl 1).2.1 (polynomialRingsDef_692 t v) d (k t u)
  have e : ∀ t w, (ad L ℂ (matrixLinearDef_828 n t) + diagonal fun _ => -β (matrixLinearDef_828 n t)) *ᵥ w = 0 ↔ ad L ℂ (matrixLinearDef_828 n t) *ᵥ w = β (matrixLinearDef_828 n t) • w := fun t w => by
    rw [add_mulVec, diagonal_const_mulVec, neg_smul, add_neg_eq_zero]
  let N : Matrix ({t // t ∈ a ∧ LinearRecurrenceNs128 R t} × Fin n) (Fin n) ℂ := of fun q j => ad L ℂ (matrixLinearDef_828 n q.1) q.2 j + diagonal (fun _ => -β (matrixLinearDef_828 n q.1)) q.2 j
  have mv : ∀ w, N *ᵥ w = 0 ↔ ∀ t ∈ {t | t ∈ a ∧ LinearRecurrenceNs128 R t}, ad L ℂ (matrixLinearDef_828 n t) *ᵥ w = β (matrixLinearDef_828 n t) • w := fun w =>
    ⟨fun o t v => (e t w).1 (funext fun i => by exact congrFun o (⟨t, v⟩, i)),
      fun o => funext fun q => by exact congrFun ((e _ w).2 (o _ q.1.2)) q.2⟩
  have n1 : CoreArithmeticNs3798 (F^[3] R) N := fun q j => by
    refine polynomial_rings_le_lem_1476 (polynomial_rings_le_lem_932 (R := F^[2] R) (polynomial_rings_le_lem_1476 (polynomialRingsDef_692 _ q.1.2.2 q.2 j) (up g R 1 2)) ?_ (polynomial_rings_eq_lem_4406 (sl 2).1)) (polynomial_rings_eq_lem_4284 g (sl 2).1 4)
    rw [diagonal_apply]
    split_ifs
    · rw [← (sk _ q.1.2.1 z _).1 d (k _ q.1.2.1)]
      exact poly_le_lem_50 starRingAut (artin_galois_le_lem_2234 _ q.1.2.1 q.1.2.2)
    · exact polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (sl 2).1)
  have polynomial_rings_not_lem_24 : ∀ q j, N q j ∈ E := fun q j => by
    refine add_mem (matrix_mem_lem_234 (fun _ => E.algebraMap_mem _) _ j) ?_
    rw [diagonal_apply]
    split_ifs
    · refine neg_mem (m _ (artin_galois_le_lem_2234 _ q.1.2.1 q.1.2.2) fun σ => (sk _ q.1.2.1 _ _).1 (combinatorics_graph_ne_lem_46 σ d) (matrix_linear_mem_lem_1770 σ ?_))
      rw [matrix_linear_eq_lem_2016]
      exact k _ q.1.2.1
    · exact zero_mem E
  have sp := ((ln (F^[3] R) (Fin n) _ N 0 E (sl 3).1 ((Fintype.card_fin n).trans_le (sl 3).2.1) n1 fun _ => polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (sl 3).1)).1
    fun q => ⟨zero_mem E, polynomial_rings_not_lem_24 q⟩).1 z ((mv z).2 fun t v => k t v.1)
  obtain ⟨w, polynomial_rings_lt_lem_158⟩ := not_forall.1 (mt Submodule.span_eq_bot.2 fun q => d (q.le sp))
  obtain ⟨⟨polynomial_rings_lt_lem_158, complexAnalyticDef_66, complexAnalyticDef_38⟩, abelianHeightsDef_260⟩ := Classical.not_imp.1 polynomial_rings_lt_lem_158
  have complexAnalyticDef_128 : ∀ t ∈ a, ad L ℂ (matrixLinearDef_828 n t) *ᵥ w = β (matrixLinearDef_828 n t) • w := fun t u => lin _ β w ((mv w).1 polynomial_rings_lt_lem_158) _ ((Submodule.span_le
    (p := ((Submodule.span ℂ (matrixLinearDef_828 n '' {t | t ∈ a ∧ LinearRecurrenceNs128 R t})).restrictScalars ℚ).comap (matrixLinearDef_828 n))).2
    (fun t v => Submodule.subset_span ⟨t, v, rfl⟩) (a0 u))
  exact ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_66, fun x u => ⟨lin _ β w complexAnalyticDef_128 x u, lin _ (-β) _ (fun t v => (matrix_linear_mem_lem_1770 starRingAut ((matrix_linear_eq_lem_2016 _ t).symm ▸ complexAnalyticDef_128 t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 abelianHeightsDef_260 (complexAnalyticDef_128 t v)))) x u⟩⟩

theorem matrix_linear_prop_lem_264 (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (p : y ∈ matrix_linear_nonempty_lem_12 L) (convex_measure_eq_lem_564 : ConvexMeasureNs18 L) (cm : CombinatoricsGraphNs366 E) {H Q} (t : sumDef_210 L y E H Q) :
    ∃ r A, ∃ P : MatrixLinearNs946 L y E (r := r) A ⊤, (∀ σ, IsAbsLePred64 A (P.μ σ)) ∧ ∀ i, Q (P.e i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := t
  obtain ⟨r, A, e, f, α, S, matrix_linear_le_lem_378, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → IsPolynomialRingsEqPred490 n ℂ)
      (α : Fin r → IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] ℂ) (s : Set (IsPolynomialRingsEqPred490 n ℂ)), (CombinatoricsGraphAlgNs A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, ComplexAnalyticNs2 A v → ∃ y : IsPolynomialRingsEqPred490 n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := primeDef_224 L ℂ; letI := la L ℂ
    have := matrix_linear_eq_lem_12496 L ℂ p
    have := Fin.pos_iff_nonempty.1 convex_measure_eq_lem_564.1
    exact matrix_exists_lem_70 (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_66 complexAnalyticDef_128 using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (complexAnalyticDef_128 i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (complexAnalyticDef_128 i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ abelianHeightsDef_260 i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (abelianHeightsDef_260 i))
  have mvpoly_poly_eq_lem_1986 : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have polynomial_rings_eq_lem_4406 : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [mvpoly_poly_eq_lem_1986, div_self (s0 i), one_smul]
  have polynomial_rings_eq_lem_3516 : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have polynomial_rings_exists_lem_690 : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have absDef_436 := fun (σ : ℂ ≃+* ℂ) i => matrix_linear_mem_lem_1770 σ (complexAnalyticDef_128 i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => norm_le_of_matrix_abs_lem_2 p (combinatorics_graph_ne_lem_46 σ (abelianHeightsDef_260 i)) (absDef_436 σ i)
  have artin_galois_le_lem_2234 : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => artin_galois_eq_lem_10278 W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨r, A, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, matrix_linear_le_lem_378, fun i => ⟨abelianHeightsDef_260 i, fun k => ⟨complexAnalyticDef_38 i k, ?_⟩, polynomial_rings_exists_lem_690 i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (polynomial_rings_eq_lem_4406 j)).trans (polynomial_rings_eq_lem_3516 i j), fun d => (mvpoly_poly_eq_lem_1986 i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ absDef_436 σ i, fun σ i j => h3 _ (h2 σ _ ((polynomial_rings_eq_lem_4406 i).symm ▸ (g1 i).2.2.1 :)) _ ((polynomial_rings_eq_lem_4406 j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial, fun _ _ => matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_, complexAnalyticDef_66⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (complexAnalyticDef_38 i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (abelianHeightsDef_260 i)
    have := div_mem (sum_exists_lem_160 (L := L) (sum_exists_lem_160 (L := L) (complexAnalyticDef_38 i) st) (complexAnalyticDef_38 i) j) (add_mem (complexAnalyticDef_38 i j) (complexAnalyticDef_38 i j))
    rw [polynomial_rings_exists_lem_690, mulVec_smul, polynomial_rings_eq_lem_4406, matrix_linear_eq_zero_lem_1314, smul_mulVec, polynomial_rings_eq_lem_3516, matrix_linear_le_lem_378.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [polynomial_rings_exists_lem_690, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ artin_galois_le_lem_2234 ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => matrix_linear_eq_lem_13994 σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (matrix_eq_lem_910 σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (polynomial_rings_exists_lem_690 i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := polynomial_rings_eq_lem_2386 aut (abelianHeightsDef_260 ⟨0, matrix_linear_le_lem_378.2⟩) (complexAnalyticDef_38 _) (W := V) fun σ => by
      rw [← hs, matrix_linear_eq_lem_13994]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((convex_measure_eq_lem_564.2 ((V.restrictScalars ℚ).comap (matrixLinearDef_828 n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change matrixLinearDef_828 n (ad L ℚ x *ᵥ z) ∈ V
    rw [matrix_linear_eq_lem_12662]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (matrixLinearDef_828 n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, coreArithmeticDef_2204 (matrixLinearDef_828 n x) v k, by rw [matrix_eq_lem_910, matrix_linear_eq_lem_2016]; rfl⟩
  · rw [matrix_linear_le_of_matrix_lem_2, ← hs j, mulVec_smul]
    exact W.smul_mem _ (artin_galois_le_lem_2234 W u v (coreArithmeticDef_2204 _ _ (g1 j).2.1))
  · obtain ⟨z, z0, matrix_linear_mem_lem_1776⟩ := artin_galois_eq_lem_1364 v k
    obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := norm_le_of_matrix_abs_lem_2 p (combinatorics_graph_ne_lem_46 σ z0) (matrix_linear_mem_lem_1770 σ (matrix_linear_mem_lem_1776 _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at log_sum_prod_exists_lem
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast log_sum_prod_exists_lem) ▸ m1

theorem matrix_linear_le_lem_252 (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (g : PolynomialRingsNs712 F) (h : ∀ R, IsCombinatoricsGraphLePred60 F R ≤ G R) (ln : SumStruct4 F) (ev : SchemesCurvesNs920 F) (tor : IsFinrankNcardAbsLePred8 F) : IsMatrixLinearExistsPred480 G := fun D R s convex_measure_eq_lem_564 => by
  have prop_fld_1360 : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => inj_iff_lem_26 (L := D.L) ⟨s.1, s.2.1⟩ (up g R 0 k)
  obtain ⟨y, -, a, core_arithmetic_le_lem_1694, a2, a0, y2⟩ := tor D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial)
    ⟨D.y₀, trivial, mem_connectedComponentIn D.4⟩
  have p : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ core_arithmetic_le_lem_1694.1
  obtain ⟨H, E, cm, sf, t⟩ := matrix_linear_exists_lem_882 g ln ev (sl 1) p a0 core_arithmetic_le_lem_1694.2.2 fun z => (SetLike.ext_iff.1 a2 z).symm.trans matrix_linear_iff_lem_1120
  obtain ⟨r, M, P, m, q⟩ := matrix_linear_prop_lem_264 aut p convex_measure_eq_lem_564 cm t
  exact ⟨y, core_arithmetic_le_lem_1694.1, E, r, M, cm, P, m, ⟨le_trans sf (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, polynomial_rings_le_lem_1476 a.2 (prop_fld_1360 3 (by omega))⟩),
    fun i => ⟨matrix_linear_le_lem_2164 (q i) (prop_fld_1360 5 (by omega)), matrix_linear_le_lem_2164 (matrix_linear_eq_lem_12198 P (sl 5) (q i)) ((polynomial_rings_eq_lem_4284 g (sl 5).1 40).trans (prop_fld_1360 6 (by omega)))⟩⟩, matrix_linear_le_lem_2164 y2 (prop_fld_1360 1 (by omega))⟩
end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2270
