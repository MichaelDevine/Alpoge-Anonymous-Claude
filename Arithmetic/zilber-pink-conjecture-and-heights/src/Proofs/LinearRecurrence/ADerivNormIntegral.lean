import Proofs.LinearRecurrence.ACoreArithmeticNs3552
import Proofs.MatrixLinear.APolynomialRingsNorm

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.A
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module
open PolynomialRingsNs606 (CoreArithmeticNs2466 ArtinGaloisNs2372)
variable {n l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n}

abbrev up : CoreArithmeticNs1920 n ℤ_[l] →+* CoreArithmeticNs1920 n ℚ_[l] := (algebraMap ℤ_[l] ℚ_[l]).mapMatrix
abbrev deriv_norm_integral_le_lem_2 : CoreArithmeticNs1920 n ℤ_[l] →+* CoreArithmeticNs1920 n (ZMod l) := (PadicInt.toZMod (p := l)).mapMatrix
theorem polynomial_rings_eq_lem_1100 : Function.Injective (up (n := n) (l := l)) := Matrix.map_injective Subtype.val_injective
theorem matrix_linear_exists_of_abs_lem_10 {A : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖A‖ ≤ 1) : ∃ B, up B = A := ⟨of fun i j => ⟨A i j, norm_iff_lem_80.1 h i j⟩, rfl⟩
theorem norm_le_lem_222 {x : IsPolynomialRingsEqPred490 n ℚ_[l]} (h : ‖x‖ ≤ 1) : ∃ y : IsPolynomialRingsEqPred490 n ℤ_[l], (fun i => algebraMap ℤ_[l] ℚ_[l] (y i)) = x :=
  ⟨fun i => ⟨x i, (norm_le_pi_norm x i).trans h⟩, rfl⟩
theorem norm_zmod_iff_lem_2 (y : IsPolynomialRingsEqPred490 n ℤ_[l]) : ‖fun i => algebraMap ℤ_[l] ℚ_[l] (y i)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (y i).2
theorem matrix_exists_lem_240 {z : ℤ_[l]} : PadicInt.toZMod z = 0 ↔ ‖algebraMap ℤ_[l] ℚ_[l] z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]; rfl
theorem poly_prod_mem_lem_4 {A B : CoreArithmeticNs1920 n ℤ_[l]} (h : ‖up A - up B‖ < 1) : deriv_norm_integral_le_lem_2 A = deriv_norm_integral_le_lem_2 B := by
  rw [← map_sub] at h
  rw [← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => matrix_exists_lem_240.2 ((matrix_norm_iff_lem one_pos).1 h i j)

omit [Fact l.Prime] in
theorem finrank_prime_coeff_ne_zero_lem {K : Type} [Field K] {u : CoreArithmeticNs1920 n K} (h : u * u = u) : (1 - u).trace = finrank K (LinearMap.ker (toLin' u)) := by
  rw [← trace_toLin'_eq]
  exact LinearMap.IsProj.trace ⟨fun x => show u *ᵥ (1 - u) *ᵥ x = 0 by rw [mulVec_mulVec, mul_sub, mul_one, h, sub_self, zero_mulVec],
    fun x m => show (1 - u) *ᵥ x = x by rw [sub_mulVec, one_mulVec, show u *ᵥ x = 0 from m, sub_zero]⟩
omit [Fact l.Prime] in
theorem finrank_submodule_le_of_coeff_lem {K : Type} [Field K] {Y : CoreArithmeticNs1920 n K} {ρ : ℕ} (h : Y.charpoly.coeff ρ ≠ 0) : finrank K (LinearMap.ker (toLin' Y)) ≤ ρ :=
  (Submodule.finrank_mono (t := End.maxGenEigenspace (toLin' Y) 0) fun x m => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa using m⟩).trans
    ((LinearMap.finrank_maxGenEigenspace_zero_eq _).trans_le (Polynomial.natTrailingDegree_le_of_ne_zero (by rwa [charpoly_toLin'])))
theorem finrank_lt_of_coeff_lem (ln : n < l) {Y u : CoreArithmeticNs1920 n ℤ_[l]} (id : u * u = u) {k ρ : ℕ} (a : deriv_norm_integral_le_lem_2 Y ^ (k + 1) = deriv_norm_integral_le_lem_2 u)
    (h : ∀ i ≤ ρ, (deriv_norm_integral_le_lem_2 Y).charpoly.coeff i = 0) : ρ < finrank ℚ_[l] (LinearMap.ker (toLin' (up u))) := by
  have id' : deriv_norm_integral_le_lem_2 u * deriv_norm_integral_le_lem_2 u = deriv_norm_integral_le_lem_2 u := by rw [← map_mul, id]
  have e1 := finrank_prime_coeff_ne_zero_lem (u := up u) (by rw [← map_mul, id])
  have e2 := finrank_prime_coeff_ne_zero_lem id'
  rw [← map_one up, ← map_sub, ← map_natCast (algebraMap ℤ_[l] ℚ_[l])] at e1
  rw [← map_one deriv_norm_integral_le_lem_2, ← map_sub] at e2
  have matrix_linear_eq_lem_9940 := (AddMonoidHom.map_trace (PadicInt.toZMod (p := l)) (1 - u)).trans e2
  rw [Subtype.val_injective ((AddMonoidHom.map_trace (algebraMap ℤ_[l] ℚ_[l]) (1 - u)).trans e1), map_natCast,
    ZMod.natCast_eq_natCast_iff] at matrix_linear_eq_lem_9940
  rw [matrix_linear_eq_lem_9940.eq_of_lt_of_lt ((Submodule.finrank_le _).trans_lt (by simpa using ln)) ((Submodule.finrank_le _).trans_lt (by simpa using ln))]
  refine lt_of_lt_of_le ?_ (Submodule.finrank_mono (s := End.maxGenEigenspace (toLin' (deriv_norm_integral_le_lem_2 Y)) 0) fun x m => ?_)
  · rw [LinearMap.finrank_maxGenEigenspace_zero_eq, charpoly_toLin']
    exact Polynomial.le_natTrailingDegree (charpoly_monic _).ne_zero fun i m => h i (Nat.lt_succ_iff.1 m)
  · obtain ⟨j, hj⟩ := (End.mem_maxGenEigenspace _ _ _).1 m
    rw [zero_smul, sub_zero] at hj
    rw [← IsIdempotentElem.pow_succ_eq j id', ← a, ← pow_mul, toLin'_pow]
    exact End.pow_map_zero_of_le (by nlinarith) hj

omit [Fact l.Prime] in
theorem linear_recurrence_eq_lem_1018 {K : Type} [Field K] [CharZero K] {X H : CoreArithmeticNs1920 n K} (h : X * H - H * X = X) : IsNilpotent X := by
  by_contra nn
  refine Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := K)) (fun j => End.hasEigenvalue_of_hasEigenvector
    (x := X ^ j) ⟨End.mem_eigenspace_iff.2 ?_, fun z => nn ⟨j, z⟩⟩)
    (End.finite_hasEigenvalue (LinearMap.mulRight K H - LinearMap.mulLeft K H))
  show X ^ j * H - H * X ^ j = _
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_assoc, eq_add_of_sub_eq h, mul_add, ← mul_assoc, eq_add_of_sub_eq ih, Nat.cast_succ, add_smul,
      one_smul, add_mul, smul_mul_assoc, mul_assoc]; abel

omit [Fact l.Prime] in
theorem linear_recurrence_exists_of_det_lem {k : Type} [Field k] (u : (matrix_linear_mem_lem_2370 L k).det ≠ 0) {P : CoreArithmeticNs1920 n k} (id : P * P = P) (polynomialRingsDef_692 : Pᵀ * matrix_linear_mem_lem_2370 L k = matrix_linear_mem_lem_2370 L k * P) {y : IsPolynomialRingsEqPred490 n k}
    (m : P *ᵥ y = y) (c : ad L k y * P = P * ad L k y) (nil : IsNilpotent (ad L k y)) : ∃ h, (ad L k y * P) *ᵥ h = y := by
  by_contra f
  have kf : ∀ x y, (P *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 L k *ᵥ y = x ⬝ᵥ matrix_linear_mem_lem_2370 L k *ᵥ P *ᵥ y := fun x y => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, polynomialRingsDef_692]
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L k y * P).mulVecLin) f inferInstance
  obtain ⟨z, hz⟩ : ∃ z, ∀ x, x ⬝ᵥ matrix_linear_mem_lem_2370 L k *ᵥ z = φ x := ⟨(matrix_linear_mem_lem_2370 L k)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  have e : ad L k y *ᵥ P *ᵥ z = 0 := matrix_linear_iff_of_det_lem u fun x => by
    rw [← neg_eq_zero, ← matrix_eq_lem_1636, ← kf, mulVec_mulVec, ← c, hz]
    exact q.le ⟨_, ⟨x, rfl⟩, rfl⟩
  have e' := matrix_linear_eq_lem_4996 (L := L) y (P *ᵥ z)
  rw [e, sum_eq_zero_lem_176, eq_comm, sub_eq_zero] at e'
  refine p ?_
  rw [← hz, ← m, kf, matrix_linear_eq_lem_12614]
  exact (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_right e' nil)).eq_zero

variable {π : CoreArithmeticNs1920 n ℚ_[l]} {V : CoreArithmeticNs2466 n ℚ_[l]}
theorem linear_recurrence_eq_of_det_lem (u : (matrix_linear_mem_lem_2370 L ℚ_[l]).det ≠ 0) (h : MatrixLinearNs342 L π V) {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (m : ∀ x ∈ V, ad L ℚ_[l] y *ᵥ x ∈ V) :
    ad L ℚ_[l] y * π = π * ad L ℚ_[l] y := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← witt_subspace_eq_lem_922 h (m _ (matrix_linear_mem_of_separable_lem h x)), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
  exact matrix_linear_iff_of_det_lem u fun w => by
    rw [← witt_subspace_mem_lem_256 h, ← neg_eq_zero, ← matrix_eq_lem_1636, ← witt_subspace_eq_lem_922 h (m _ (matrix_linear_mem_of_separable_lem h w)), witt_subspace_mem_lem_256 h, mulVec_sub π, witt_subspace_eq_lem_922 h (matrix_linear_mem_of_separable_lem h x), sub_self,
      mulVec_zero, dotProduct_zero]

theorem linear_recurrence_exists_of_det_norm_lem (ln : n < l) (u1 : ‖(matrix_linear_mem_lem_2370 L ℚ_[l]).det‖ = 1) (h : MatrixLinearNs342 L π V) {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (m : y ∈ V) (n1 : ‖y‖ = 1) {k : ℕ}
    (t : ‖ad L ℚ_[l] y ^ (k + 1)‖ < 1) : ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z)) := by
  have c := linear_recurrence_eq_of_det_lem (norm_ne_zero_iff.1 (u1.trans_ne one_ne_zero)) h (h.2.2.2.2 y m)
  obtain ⟨x, IsMatrixLinearLePred76, IsCombinatoricsGraphLePred60, d⟩ : ∃ x ∈ V, ‖x‖ ≤ 1 ∧ ‖(ad L ℚ_[l] x - 1) *ᵥ y‖ < 1 := by
    have f := witt_subspace_eq_lem_922 h m
    obtain ⟨P, rfl⟩ := matrix_linear_exists_of_abs_lem_10 ((norm_iff_lem_82 zero_le_one).1 h.1)
    obtain ⟨y, rfl⟩ := norm_le_lem_222 n1.le
    rw [← matrix_sum_eq_lem_132] at c t
    obtain ⟨x, hx⟩ := linear_recurrence_exists_of_det_lem (L := L) (P := deriv_norm_integral_le_lem_2 P) (y := fun i => PadicInt.toZMod (y i)) (by
        rw [← ideal_matrix_prime_exists_lem (PadicInt.toZMod (p := l)), ← RingHom.map_det, Ne, matrix_exists_lem_240, RingHom.map_det, ideal_matrix_prime_exists_lem, u1]; exact lt_irrefl 1)
      (by rw [← map_mul, polynomial_rings_eq_lem_1100 ((map_mul _ _ _).trans h.2.1)]) (by
        have artinGaloisDef_1286 : Pᵀ * matrix_linear_mem_lem_2370 L ℤ_[l] = matrix_linear_mem_lem_2370 L ℤ_[l] * P := polynomial_rings_eq_lem_1100 (by rw [map_mul, map_mul, ideal_matrix_prime_exists_lem]; exact h.2.2.1)
        have := congrArg deriv_norm_integral_le_lem_2 artinGaloisDef_1286
        rw [map_mul, map_mul, ideal_matrix_prime_exists_lem] at this
        exact this)
      (by rw [sum_eq_lem_322, show P *ᵥ y = y from funext fun i => Subtype.val_injective (congrFun ((sum_eq_lem_322 _ P y).symm.trans f) i)])
      (by rw [← matrix_sum_eq_lem_132, ← map_mul, ← map_mul, polynomial_rings_eq_lem_1100 ((map_mul _ _ _).trans (c.trans (map_mul _ _ _).symm))])
      ⟨k + 1, by rw [← matrix_sum_eq_lem_132, ← map_pow, poly_prod_mem_lem_4 (B := 0) (by rwa [map_zero, sub_zero, map_pow]), map_zero]⟩
    choose x' hx' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (x i)
    rw [← funext hx', ← matrix_sum_eq_lem_132, ← map_mul, sum_eq_lem_322] at hx
    refine ⟨_, neg_mem (matrix_linear_mem_of_separable_lem h _), (norm_neg _).trans_le ((norm_le_lem_68 ((norm_iff_lem_82 zero_le_one).1 h.1) _).trans (norm_zmod_iff_lem_2 x')), ?_⟩
    rw [sub_mulVec, one_mulVec, matrix_linear_eq_lem_11984, neg_mulVec, ← matrix_eq_lem_1910, mulVec_mulVec, ← matrix_sum_eq_lem_132, ← map_mul, sum_eq_lem_322]
    exact (pi_norm_lt_iff one_pos).2 fun i => by
      rw [Pi.sub_apply, ← map_sub, ← matrix_exists_lem_240, map_sub, congrFun hx i, sub_self]
  have h_eq_hyp_1158 := (polynomial_rings_eq_lem_2428 (L := L) x).trans IsCombinatoricsGraphLePred60
  obtain ⟨Q, h_eq_hyp_8096, mQ, IsZmodLePred10, id, -, cl⟩ := submoduleDef_50 (matrix_le_lem_102 h_eq_hyp_1158 E.MatrixLinearNs1720.polynomial_rings_le_lem_8)
  have coreArithmeticDef_2880 : ad L ℚ_[l] x - 1 ∈ artin_galois_exists_of_submodule_lem V := sub_mem (h.2.2.2.2 x IsMatrixLinearLePred76) (one_mem _)
  obtain ⟨z, hz⟩ : ∃ z, z = y - ((ad L ℚ_[l] x - 1) * Q) *ᵥ y := ⟨_, rfl⟩
  have z0 : z ≠ 0 := fun e => by
    rw [hz, sub_eq_zero, IsZmodLePred10, ← mulVec_mulVec] at e
    exact (n1.symm.trans_le ((congrArg norm e).trans_le (norm_le_lem_68 h_eq_hyp_8096 _))).not_gt d
  have submoduleDef_248 := (cl z).1 (by rw [hz, mulVec_sub, mulVec_mulVec, id, sub_self])
  rw [map_sub, toLin'_one, ← End.one_eq_id, ← one_smul ℚ_[l] (1 : End _ _)] at submoduleDef_248
  exact ⟨x, IsMatrixLinearLePred76, z, hz ▸ sub_mem m (mul_mem coreArithmeticDef_2880 (mQ (artin_galois_exists_of_submodule_lem V).toSubmodule fun k => (artin_galois_exists_of_submodule_lem V).pow_mem coreArithmeticDef_2880 k) y m), fun e => (submoduleDef_248.norm_le_of_matrix_abs_lem_2 (c := -1) (by simp [e]) z0).ne
    (by simp), n, matrix_linear_eq_lem_6384 ln IsCombinatoricsGraphLePred60 (submoduleDef_248.map ((Commute.refl _).sub_left ((Commute.one_left _).smul_left _)) (norm_le_lem_510 IsCombinatoricsGraphLePred60))⟩

theorem mvpolyPolyDef_574 {d m : ℕ} {F : MvPolynomial (Fin d) ℤ_[l]} (hom : F.IsHomogeneous m) (m0 : m ≠ 0) (h : m < d) :
    ∃ c : Fin d → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ PadicInt.toZMod (MvPolynomial.eval c F) = 0 := by
  classical
  replace hom := hom.map (PadicInt.toZMod (p := l))
  have z0 : MvPolynomial.eval (0 : Fin d → ZMod l) (MvPolynomial.map (PadicInt.toZMod (p := l)) F) = 0 := by
    rw [MvPolynomial.eval_zero]; exact hom.coeff_eq_zero (d := 0) (by simpa using m0.symm)
  have val_iff_lem_160 := char_dvd_card_solutions l (hom.totalDegree_le.trans_lt (h.trans_eq (Fintype.card_fin d).symm))
  obtain ⟨⟨c, hc⟩, c0⟩ := Fintype.exists_ne_of_one_lt_card ((Fact.out : l.Prime).one_lt.trans_le (Nat.le_of_dvd
    (Fintype.card_pos_iff.2 ⟨⟨0, z0⟩⟩) val_iff_lem_160)) ⟨0, z0⟩
  choose c' hc' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (c i)
  obtain rfl : (fun i => PadicInt.toZMod (c' i)) = c := funext hc'
  refine ⟨c', fun e => c0 (Subtype.ext e), Eq.trans ?_ hc⟩
  rw [MvPolynomial.eval_map]
  exact MvPolynomial.eval₂_comp _ _ _
theorem linear_recurrence_prop_of_norm_lem_6 {h x y : IsPolynomialRingsEqPred490 n ℚ_[l]} (n1 : ‖h‖ ≤ 1) (a : ConvexMeasureGenNs (toLin' (ad L ℚ_[l] h)) x) (b : ConvexMeasureGenNs (toLin' (ad L ℚ_[l] h)) y) :
    ConvexMeasureGenNs (toLin' (ad L ℚ_[l] h)) (ad L ℚ_[l] x *ᵥ y) := by simpa using linear_recurrence_prop_of_norm_lem_4 n1 (c := 0) (by simp) a (by simpa using b)

set_option maxHeartbeats 1000000 in
theorem finrank_abs_eq_lem_8 : IsDetNormExistsPred4 := by
  rintro n L l _ ⟨J, matrix_eq_zero_lem_168⟩ ln u1 π V h
  induction hd : finrank ℚ_[l] V using Nat.strong_induction_on generalizing π V with
  | _ d ih =>
  intro sum_le_lem_288
  by_contra no
  have u := det_ne_zero_lem_14 (R := ℚ_[l]) matrix_eq_zero_lem_168
  obtain ⟨V', hV'⟩ : ∃ V', V' = Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b} := ⟨_, rfl⟩
  have le : V' ≤ V := hV' ▸ Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact h.2.2.2.2 a p b q)
  have matrix_linear_le_of_matrix_lem_2 : ∀ a ∈ V, ∀ b ∈ V, ad L ℚ_[l] a *ᵥ b ∈ V' := fun a p b q => hV' ▸ Submodule.subset_span ⟨a, p, b, q, rfl⟩
  obtain ⟨P, rfl⟩ := matrix_linear_exists_of_abs_lem_10 ((norm_iff_lem_82 zero_le_one).1 h.1)
  obtain ⟨j, hj⟩ : ∃ j : IsPolynomialRingsEqPred490 n ℤ_[l] →ₗ[ℤ_[l]] IsPolynomialRingsEqPred490 n ℚ_[l], ∀ x, j x = fun i => algebraMap ℤ_[l] ℚ_[l] (x i) :=
    ⟨(Algebra.linearMap ℤ_[l] ℚ_[l]).compLeft _, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ_[l] (IsPolynomialRingsEqPred490 n ℤ_[l]), ∀ x, x ∈ N ↔ j x ∈ V' := ⟨(V'.restrictScalars _).comap j, fun _ => Iff.rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : N →ₗ[ℤ_[l]] End ℤ_[l] (IsPolynomialRingsEqPred490 n ℤ_[l]), ∀ x, φ x = toLin' (ad L ℤ_[l] x.1 * P) :=
    ⟨(toLin' (R := ℤ_[l]) (m := Fin n) (n := Fin n)).toLinearMap ∘ₗ LinearMap.mulRight _ P ∘ₗ matrixDef_478 L ℤ_[l] ∘ₗ N.subtype, fun _ => rfl⟩
  let b := finBasis ℤ_[l] N
  have ev : ∀ c i, MvPolynomial.eval c ((φ.polyCharpoly b).coeff i) = (ad L ℤ_[l] (b.equivFun.symm c).1 * P).charpoly.coeff i :=
    fun c i => by
    have := φ.polyCharpoly_coeff_eval b (b.equivFun.symm c) i
    rwa [hφ, charpoly_toLin', ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  have gen : ∀ c₀, ∃ c, finrank ℚ_[l] (LinearMap.ker (toLin' (ad L ℚ_[l] (j (b.equivFun.symm (c₀ + (l : ℤ_[l]) ^ 3 • c)).1) * up P))) ≤
      φ.nilRank := fun c₀ => by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero b (MvPolynomial.funext_set (fun i => Set.range fun t => c₀ i + (l : ℤ_[l]) ^ 3 * t)
      (fun i => Set.infinite_range_of_injective fun s t e => mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.2
        (Fact.out : l.Prime).ne_zero)) (add_left_cancel e)) fun x m => ?_)
    choose c hc using fun i => m i trivial
    obtain rfl : c₀ + (l : ℤ_[l]) ^ 3 • c = x := funext hc
    rw [map_zero, ev]
    refine by_contra fun k => (z c).not_ge (finrank_submodule_le_of_coeff_lem ?_)
    rw [hj, ← matrix_sum_eq_lem_132, ← map_mul, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map]
    exact fun e => k (Subtype.val_injective e)
  have rk : finrank ℚ_[l] V' ≤ finrank ℤ_[l] N := (Submodule.finrank_mono (t := Submodule.span ℚ_[l] (Set.range fun i => j (b i).1))
    fun x m => by
      obtain ⟨k, hk⟩ := (matrixLinearDef_60 (l := l) ‖x‖ one_pos).exists
      obtain ⟨y, hy⟩ := norm_le_lem_222 (x := (l : ℚ_[l]) ^ k • x) (by rw [norm_smul, norm_pow]; exact hk.le)
      rw [← hj] at hy
      have := congrArg (j ∘ₗ N.subtype) (b.sum_repr ⟨y, (hN y).2 (hy ▸ V'.smul_mem _ m)⟩)
      rw [map_sum] at this
      refine (Submodule.smul_mem_iff _ (pow_ne_zero k (convexMeasureDef_642 (l := l)))).1 ((this.trans hy) ▸ sum_mem fun i _ => ?_)
      rw [map_smul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  have dg : n - φ.nilRank < finrank ℤ_[l] N := by
    obtain ⟨c, hc⟩ := gen 0
    have IsMatrixLinearLePred76 := (hN _).1 (b.equivFun.symm (0 + (l : ℤ_[l]) ^ 3 • c)).2
    generalize j _ = x at hc IsMatrixLinearLePred76
    have e := (toLin' (ad L ℚ_[l] x * up P)).finrank_range_add_finrank_ker
    have lt := Submodule.finrank_lt_finrank_of_lt (s := LinearMap.range (toLin' (ad L ℚ_[l] x * up P))) (t := V') (lt_of_le_not_ge
      (by rintro _ ⟨w, rfl⟩; rw [toLin'_apply, ← mulVec_mulVec]; exact matrix_linear_le_of_matrix_lem_2 x (le IsMatrixLinearLePred76) _ (matrix_linear_mem_of_separable_lem h w)) fun ge => by
        obtain ⟨w, hw⟩ := ge IsMatrixLinearLePred76
        rw [toLin'_apply, ← mulVec_mulVec] at hw
        refine no ⟨x, le IsMatrixLinearLePred76, _, matrix_linear_mem_of_separable_lem h w, fun z => ?_, hw.symm ▸ linear_recurrence_eq_lem_1018 ((matrix_linear_eq_lem_4996 x _).symm.trans (congrArg _ hw))⟩
        obtain ⟨a, p, q⟩ := sum_le_lem_288
        refine q fun b' r => ?_
        obtain ⟨w', hw'⟩ := ge (matrix_linear_le_of_matrix_lem_2 a p b' r)
        rw [← hw, z, sum_eq_zero_lem_176, zero_mul, map_zero] at hw'
        exact hw'.symm)
    rw [finrank_fin_fun] at e
    have d0 : 0 < finrank ℤ_[l] N := (Nat.zero_le _).trans_lt (lt.trans_le rk)
    exact (Nat.sub_lt_iff_lt_add' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))).2
      (e.symm.trans_lt ((Nat.add_lt_add_of_lt_of_le (lt.trans_le rk) hc).trans_eq (add_comm _ _)))
  have hom := (φ.polyCharpoly_coeff_isHomogeneous b φ.nilRank (n - φ.nilRank) (by
    rw [finrank_fin_fun]; exact Nat.add_sub_cancel' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))))
  obtain ⟨c, c0, hc⟩ : ∃ c : _ → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ (φ.nilRank = n ∨
      PadicInt.toZMod (MvPolynomial.eval c ((φ.polyCharpoly b).coeff φ.nilRank)) = 0) := by
    by_cases z : n - φ.nilRank = 0
    · exact ⟨1, fun e => one_ne_zero ((map_one _).symm.trans (congrFun e ⟨0, z ▸ dg⟩)), .inl (le_antisymm
        (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _)) (Nat.sub_eq_zero_iff_le.1 z))⟩
    exact (mvpolyPolyDef_574 hom z dg).imp fun _ k => ⟨k.1, .inr k.2⟩
  obtain ⟨c', hc'⟩ := gen c
  rw [ev] at hc
  rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul] at hc'
  have lo := φ.nilRank_le_natTrailingDegree_charpoly (b.equivFun.symm c)
  rw [hφ, charpoly_toLin'] at lo
  obtain ⟨⟨w, submodule_eq_lem_196⟩, hw⟩ : ∃ w, w = b.equivFun.symm c' := ⟨_, rfl⟩
  obtain ⟨⟨Y, sumDef_106⟩, hY⟩ : ∃ w, w = b.equivFun.symm c := ⟨_, rfl⟩
  rw [← hY] at hc hc' lo
  rw [← hw] at hc'
  have my := (hN Y).1 sumDef_106
  have n1 : ‖j Y‖ = 1 := le_antisymm (hj Y ▸ norm_zmod_iff_lem_2 Y) (not_lt.1 fun lt => c0 (by
    rw [hj] at lt
    have h_le_hyp_10762 := (pi_norm_lt_iff one_pos).1 lt
    choose t ht using fun i => (PadicInt.norm_lt_one_iff_dvd (Y i)).1 (h_le_hyp_10762 i)
    obtain rfl : Y = (l : ℤ_[l]) • t := funext ht
    rw [map_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], V'.smul_mem_iff convexMeasureDef_642] at my
    have := congrArg b.equivFun (show (l : ℤ_[l]) • (⟨t, (hN t).2 my⟩ : N) = _ from hY)
    rw [LinearEquiv.apply_symm_apply, map_smul] at this
    exact funext fun i => by simp [← this]))
  have zmodDef_270 : up (ad L ℤ_[l] Y) = ad L ℚ_[l] (j Y) := hj Y ▸ matrix_sum_eq_lem_132 _ Y
  generalize j Y = y at *
  have ny := (polynomial_rings_eq_lem_2428 (L := L) y).trans n1.le
  have ideal_norm_ideal_iff_lem := linear_recurrence_eq_of_det_lem u h (h.2.2.2.2 y (le my))
  obtain ⟨Q, h_eq_hyp_8096, mQ, IsZmodLePred10, id, ⟨k, hk⟩, cl⟩ := submoduleDef_50 ((matrixLinearDef_216 ny _).trans ny)
  have c2 : Commute (ad L ℚ_[l] y * ad L ℚ_[l] y) (up P) := Commute.mul_left ideal_norm_ideal_iff_lem ideal_norm_ideal_iff_lem
  have mvpoly_poly_eq_lem_1628 : Commute Q (up P) := (mQ (PolynomialRingsNs1822 (up P) 0).toSubmodule fun k => ⟨c2.pow_left k, mul_zero _⟩).1
  have IsMatrixSumEqPred2 : (ad L ℚ_[l] y * ad L ℚ_[l] y)ᵀ * matrix_linear_mem_lem_2370 L ℚ_[l] = matrix_linear_mem_lem_2370 L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) := by
    rw [transpose_mul, mul_assoc, matrix_linear_eq_lem_290, mul_neg, ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, neg_neg, mul_assoc]
  have sQ : Qᵀ * matrix_linear_mem_lem_2370 L ℚ_[l] = matrix_linear_mem_lem_2370 L ℚ_[l] * Q := mQ (LinearMap.eqLocus (LinearMap.mulRight _ (matrix_linear_mem_lem_2370 L ℚ_[l]) ∘ₗ
    (transposeLinearEquiv _ _ _ _).toLinearMap) (LinearMap.mulLeft _ (matrix_linear_mem_lem_2370 L ℚ_[l]))) fun k =>
      show ((ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k)ᵀ * matrix_linear_mem_lem_2370 L ℚ_[l] = matrix_linear_mem_lem_2370 L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k by
        rw [transpose_pow]
        exact (SemiconjBy.pow_right (a := matrix_linear_mem_lem_2370 L ℚ_[l]) (x := ad L ℚ_[l] y * ad L ℚ_[l] y) IsMatrixSumEqPred2.symm k).eq.symm
  have h_mem_hyp_4370 : ∀ x, (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) *ᵥ x = 0 ↔ ConvexMeasureGenNs (toLin' (ad L ℚ_[l] y)) x := fun x => (cl x).trans (by
    rw [toLin'_mul]
    exact ⟨fun a => witt_subspace_eq_lem_2496 (m := 2) (norm_le_lem_510 n1.le) (by rw [pow_two]; exact a), fun a => a.mul (Commute.refl _) (norm_le_lem_510 n1.le)⟩)
  have sU : (ad L ℚ_[l] y * ad L ℚ_[l] y * Q)ᵀ * matrix_linear_mem_lem_2370 L ℚ_[l] = matrix_linear_mem_lem_2370 L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) := by
    rw [transpose_mul, mul_assoc, IsMatrixSumEqPred2, ← mul_assoc, sQ, mul_assoc, ← IsZmodLePred10]
  have h_le_hyp_6934 := c2.mul_left mvpoly_poly_eq_lem_1628
  obtain ⟨U, hU⟩ := matrix_linear_exists_of_abs_lem_10 ((matrixLinearDef_216 ((matrixLinearDef_216 ny _).trans ny) Q).trans h_eq_hyp_8096)
  have linear_recurrence_eq_lem_486 : ∀ x, ad L ℚ_[l] y *ᵥ x = 0 → up U *ᵥ x = 0 := fun x e => by
    rw [hU, IsZmodLePred10, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_zero, mulVec_zero]
  have linear_recurrence_eq_lem_500 : ∀ x, ad L ℚ_[l] y *ᵥ (ad L ℚ_[l] y * Q) *ᵥ x = up U *ᵥ x := fun x => by rw [hU, mulVec_mulVec, mul_assoc]
  have sz : ∀ x ∈ V, (ad L ℚ_[l] y * Q) *ᵥ x ∈ V := fun x m => by
    rw [← witt_subspace_eq_lem_922 h m, mulVec_mulVec, (Commute.mul_left ideal_norm_ideal_iff_lem mvpoly_poly_eq_lem_1628).eq, ← mulVec_mulVec]; exact matrix_linear_mem_of_separable_lem h _
  rw [← hU] at id hk h_mem_hyp_4370 sU h_le_hyp_6934
  obtain ⟨E, hE⟩ : ∃ E : CoreArithmeticNs2466 n ℚ_[l], ∀ x, x ∈ E ↔ x ∈ V ∧ up U *ᵥ x = 0 := ⟨V ⊓ LinearMap.ker (up U).mulVecLin, fun _ => Iff.rfl⟩
  have core_arithmetic_eq_lem_15772 : ∀ x ∈ V, x - up U *ᵥ x ∈ E := fun x m => (hE _).2 ⟨sub_mem m (linear_recurrence_eq_lem_500 x ▸ h.2.2.2.2 y (le my) _ (sz x m)), by
    rw [mulVec_sub, mulVec_mulVec, id, sub_self]⟩
  by_cases all : V ≤ E
  · obtain ⟨k, hk⟩ := norm_exists_of_submodule_lem_8 ln n1.le (hV' ▸ my) fun x m => (h_mem_hyp_4370 x).1 ((hE x).1 (all m)).2
    exact no (linear_recurrence_exists_of_det_norm_lem ln u1 h (le my) n1 hk)
  have MvpolyPolyStruct214 : E ≤ V := fun x m => ((hE x).1 m).1
  by_cases matrixLinearDef_184 : ∃ x ∈ E, ¬ E ≤ tensorKronecker L x
  · have c1 : Commute (1 - up U) (up P) := (Commute.one_left _).sub_left h_le_hyp_6934
    obtain ⟨x, p, z, q, r⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge MvpolyPolyStruct214 all)) ((1 - up U) * up P) E
      ⟨(norm_iff_lem_82 zero_le_one).2 ((matrixLinearDef_216 (matrix_le_lem_102 PureShimura.E.MatrixLinearNs1720.polynomial_rings_le_lem_8 (norm_iff_lem_80.2 fun i j => (U i j).2)) _).trans ((norm_iff_lem_82 zero_le_one).1 h.1)),
        IsIdempotentElem.mul_of_commute c1 (IsIdempotentElem.one_sub id) h.2.1,
        by rw [transpose_mul, mul_assoc, transpose_sub, transpose_one, sub_mul, one_mul, sU, ← mul_one_sub, ← mul_assoc, h.2.2.1,
          mul_assoc, c1.eq], le_antisymm (by
          rintro _ ⟨x, rfl⟩
          rw [mulVecLin_apply, ← mulVec_mulVec, sub_mulVec, one_mulVec]; exact core_arithmetic_eq_lem_15772 _ (matrix_linear_mem_of_separable_lem h x)) fun x m => ⟨x, by
          rw [mulVecLin_apply, ← mulVec_mulVec, witt_subspace_eq_lem_922 h (MvpolyPolyStruct214 m), sub_mulVec, one_mulVec, ((hE x).1 m).2, sub_zero]⟩,
        fun a p a' q => (hE _).2 ⟨h.2.2.2.2 a (MvpolyPolyStruct214 p) a' (MvpolyPolyStruct214 q), (h_mem_hyp_4370 _).2
          (linear_recurrence_prop_of_norm_lem_6 n1.le ((h_mem_hyp_4370 a).1 ((hE a).1 p).2) ((h_mem_hyp_4370 a').1 ((hE a').1 q).2))⟩⟩ rfl matrixLinearDef_184
    exact no ⟨x, MvpolyPolyStruct214 p, z, MvpolyPolyStruct214 q, r⟩
  push Not at matrixLinearDef_184
  have coreArithmeticDef_222 : V ⊓ tensorKronecker L y = E := le_antisymm (fun x m => (hE x).2 ⟨m.1, linear_recurrence_eq_lem_486 x m.2⟩) (le_inf MvpolyPolyStruct214 (matrixLinearDef_184 y ((hE y).2 ⟨le my, linear_recurrence_eq_lem_486 y (matrix_linear_eq_zero_lem_986 y)⟩)))
  obtain ⟨v, ⟨core_arithmetic_eq_lem_15176, ev⟩, -⟩ := norm_exists_lem_10 (b := 1) (le my) (add_mem (le my) (V.smul_of_tower_mem ((l : ℤ_[l]) ^ 3) (le ((hN w).1 submodule_eq_lem_196)))) h.2.2.2.2
    le_rfl n1.le (coreArithmeticDef_222.symm ▸ matrixLinearDef_184) (fun x m => ⟨_, sz x m, (norm_le_lem_68 ((matrixLinearDef_216 ny Q).trans h_eq_hyp_8096) x).trans_eq (one_mul _).symm,
      linear_recurrence_eq_lem_500 x ▸ (coreArithmeticDef_222.ge (core_arithmetic_eq_lem_15772 x m)).2⟩) (by
      rw [one_pow, one_mul, add_sub_cancel_left, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
        Nat.cast_pow, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (hj w ▸ norm_zmod_iff_lem_2 w))
  have IsNormLePred22 := (matrix_linear_eq_lem_7918 (π' := 0) core_arithmetic_eq_lem_15176 fun x m => ⟨linear_recurrence_eq_of_det_lem u h (h.2.2.2.2 x m), mul_zero _⟩).2.1
  have matrix_linear_le_lem_2210 : finrank ℚ_[l] (LinearMap.ker (toLin' (up (U * P)))) ≤ φ.nilRank := ((finrank_eq_lem_206 (f := v) fun x _ e =>
    norm_le_zero_iff.1 ((norm_le_lem_528 core_arithmetic_eq_lem_15176 x).trans_eq (by rw [e, norm_zero]))).symm.trans_le (Submodule.finrank_mono (by
      rintro _ ⟨x, m, rfl⟩
      have := (ev.le ⟨_, coreArithmeticDef_222.ge ((hE _).2 ⟨matrix_linear_mem_of_separable_lem h x, (mulVec_mulVec _ _ _).trans (map_mul up U P ▸ m)⟩), rfl⟩).2
      rw [mulVecLin_apply, mulVec_mulVec, IsNormLePred22, ← mulVec_mulVec] at this
      rw [LinearMap.mem_ker, toLin'_apply, ← mulVec_mulVec]
      exact abs_sum_iff_lem_2.1 this))).trans hc'
  have artin_galois_eq_lem_7932 : U * P * (U * P) = U * P := polynomial_rings_eq_lem_1100 (by
    simp only [map_mul]; exact IsIdempotentElem.mul_of_commute h_le_hyp_6934 id h.2.1)
  have a2 : deriv_norm_integral_le_lem_2 (ad L ℤ_[l] Y * P) ^ (2 * k + 1 + 1) = deriv_norm_integral_le_lem_2 (U * P) := by
    rw [← map_pow]
    refine poly_prod_mem_lem_4 ?_
    rw [map_pow, map_mul, map_mul, zmodDef_270, Commute.mul_pow ideal_norm_ideal_iff_lem, IsIdempotentElem.pow_succ_eq _ h.2.1, ← sub_mul,
      show 2 * k + 1 + 1 = 2 * (k + 1) from rfl, pow_mul, pow_two]
    exact (norm_sum_eq_lem_28 ((norm_iff_lem_82 zero_le_one).1 h.1) _).trans_lt hk
  have co : ∀ i < φ.nilRank, (deriv_norm_integral_le_lem_2 (ad L ℤ_[l] Y * P)).charpoly.coeff i = 0 := fun i m => by
    rw [RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (m.trans_le lo),
      map_zero]
  rcases hc with hc | hc
  · obtain ⟨x, p, q⟩ := SetLike.not_le_iff_exists.1 all
    have n0 : n ≠ 0 := by rintro rfl; exact q (Subsingleton.elim 0 x ▸ zero_mem E)
    have lt := finrank_lt_of_coeff_lem ln artin_galois_eq_lem_7932 a2 (ρ := n - 1) fun i m => co i (by omega)
    have := Submodule.eq_top_of_finrank_eq (S := LinearMap.ker (toLin' (up (U * P)))) (le_antisymm (Submodule.finrank_le _)
      (by rw [finrank_fin_fun]; exact (by omega : n ≤ n - 1 + 1).trans lt))
    exact q ((hE x).2 ⟨p, by rw [← witt_subspace_eq_lem_922 h p, mulVec_mulVec, ← map_mul]; exact this.ge (x := x) trivial⟩)
  · exact (finrank_lt_of_coeff_lem ln artin_galois_eq_lem_7932 a2 fun i m => m.eq_or_lt.elim (fun e => by
      rw [e, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, hc]) (co i)).not_ge matrix_linear_le_lem_2210

end PureShimura.ArtinGaloisNs896.A
