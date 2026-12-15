import Proofs.MatrixLinear.YMatrixLinearExistsPart2
import Proofs.MatrixLinear.UMatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A
open NormedSpace (exp)
open W (IsPolynomialRingsNeZeroPred SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open MatrixLinearNs2372 (AbelianHeightsNs14 toR matrixMatrixDef_80 PolynomialRingsNs660)

variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : IsPolynomialRingsEqPred490 D.n ℝ} {l l' : CoreArithmeticNs1920 D.n ℚ} {g : ℕ}
theorem artin_galois_eq_of_mvpoly_poly_lem_104 {n : ℕ} {S : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} {A : CoreArithmeticNs1920 n ℝ} {x : IsPolynomialRingsEqPred490 n ℝ} (h : ∀ t : ℝ, exp (t • A) *ᵥ x - x ∈ S) : A *ᵥ x ∈ S :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).1 fun f m => (MatrixLinearNs826.MatrixLinearNs1796.derivDef_58 A x f).unique (by
    simpa only [fun t => sub_eq_zero.1 ((map_sub f _ _).symm.trans ((Submodule.mem_dualAnnihilator f).1 m _ (h t)))]
      using hasDerivAt_const (0 : ℝ) (f x))
theorem polynomial_rings_mem_lem_534 (s : IsPolynomialRingsNeZeroPred H) {U : MatrixLinearNs1520 H.n} (h : ∀ y ∈ H.X, ∀ x ∈ H.X, x - y ∈ matrixLinearDef_666 U) (v : IsPolynomialRingsEqPred490 H.n ℚ) : v ∈ U :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun f m => abs_eq_lem_542 f (fun u v => (Submodule.mem_dualAnnihilator f).1 m _
    ((top s (U := U.comap (ad H.L ℚ u).mulVecLin) fun y p => submodule_matrix_iff_lem_6.2 (matrix_eq_lem_2154 (L := H.L) u ▸ artin_galois_eq_of_mvpoly_poly_lem_104 fun t =>
      h y p _ (matrix_linear_eq_zero_lem_1314 (L := H.L) t _ ▸ cont_mem_lem_18 _ p))).ge (Submodule.mem_top (x := v)))) v
variable (s : MatrixStruct80 D l' H φ z)
include s
theorem matrix_linear_mem_lem_994 (f : SchemesCurvesNs450 D (artin_galois_iff_lem_86 l') ⊆ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : (∀ x, artin_galois_iff_lem_86 l *ᵥ submoduleMatrixMatrixDef_2 φ *ᵥ x = submoduleMatrixMatrixDef_2 φ *ᵥ x) ∧ artin_galois_iff_lem_86 l *ᵥ z = z := by
  have a : ∀ y ∈ H.X, submoduleMatrixMatrixDef_2 l *ᵥ (submoduleMatrixMatrixDef_2 φ *ᵥ y + z) = submoduleMatrixMatrixDef_2 φ *ᵥ y + z := fun y m => (f (s.IsAbsExistsPred156.subset ⟨y, m, rfl⟩)).2
  have b : l * φ = φ := mulVec_injective (funext (polynomial_rings_mem_lem_534 s.hom.1 (U := LinearMap.eqLocus (l * φ).mulVecLin φ.mulVecLin) fun y p x r =>
    matrix_linear_iff_lem_1258.2 fun t => show (l * φ) *ᵥ _ = φ *ᵥ _ by
      rw [← matrix_iff_lem_134, ← matrix_iff_lem_134, matrix_eq_lem_2850, ← mulVec_mulVec, mulVec_sub, ← add_sub_add_right_eq_sub _ _ z, mulVec_sub, a x r, a y p]))
  have c : ∀ x, submoduleMatrixMatrixDef_2 l *ᵥ submoduleMatrixMatrixDef_2 φ *ᵥ x = submoduleMatrixMatrixDef_2 φ *ᵥ x := fun x => by rw [mulVec_mulVec, ← matrix_eq_lem_2850, b]
  exact ⟨c, add_left_cancel (((congrArg (· + submoduleMatrixMatrixDef_2 l *ᵥ z) (c _)).symm.trans (mulVec_add _ _ _).symm).trans (a _ mvpoly_poly_coeff_le_lem_62))⟩
theorem matrix_linear_iff_lem_946 (i : D.MatrixLinearNs62 D l') {v : IsPolynomialRingsEqPred490 D.n ℚ} (f : artin_galois_iff_lem_86 l' *ᵥ matrix_linear_prop_of_prime_lem_26 v = matrix_linear_prop_of_prime_lem_26 v) : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 v) *ᵥ z = 0 := by
  obtain ⟨q, q0, k⟩ := s.matrix_linear_mem_lem_2370
  have h := tensor_liouville_eq_lem_842 s k
  have a : ∀ y ∈ H.X, ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 v) *ᵥ (submoduleMatrixMatrixDef_2 φ *ᵥ y + z) ∈ matrixLinearDef_666 (Submodule.map φ.mulVecLin ⊤) := fun y m => artin_galois_eq_of_mvpoly_poly_lem_104 fun t => by
    have e : exp _ * submoduleMatrixMatrixDef_2 l' = submoduleMatrixMatrixDef_2 l' * exp _ := submodule_mem_lem (MatrixLinearNs442 _) (matrix_eq_lem_384 t (show ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 v) * submoduleMatrixMatrixDef_2 l' = submoduleMatrixMatrixDef_2 l' * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 v) by
      rw [submodule_abs_mem_lem_16 i.2.2, show submoduleMatrixMatrixDef_2 l' *ᵥ matrix_linear_prop_of_prime_lem_26 v = _ from f]))
    obtain ⟨x, -, r⟩ := s.IsAbsExistsPred156.superset (show exp (t • ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 v)) *ᵥ (submoduleMatrixMatrixDef_2 φ *ᵥ y + z) ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l') from
      ⟨matrix_linear_eq_zero_lem_1314 (L := D.L) t _ ▸ cont_mem_lem_18 _ (h.mem y m), (matrix_linear_eq_zero_lem_964 e _).symm.trans (congrArg _ (s.IsAbsExistsPred156.subset ⟨y, m, rfl⟩).2)⟩)
    exact submodule_mem_lem_98 φ ▸ ⟨x - y, matrix_linear_mem_lem_2534, by rw [← r, map_sub, add_sub_add_right_eq_sub]; rfl⟩
  have e : ∀ y, submoduleMatrixMatrixDef_2 (ad D.L ℚ v * φ) *ᵥ y = ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 v) *ᵥ submoduleMatrixMatrixDef_2 φ *ᵥ y := fun y => by rw [matrix_eq_lem_2850, matrix_eq_lem_2154, mulVec_mulVec]
  have b := submodule_matrix_iff_lem_6.1 (matrix_linear_iff_lem_1258.2 fun t => polynomial_rings_mem_lem_534 s.hom.1 (U := (Submodule.map φ.mulVecLin ⊤).comap (ad D.L ℚ v * φ).mulVecLin)
    (fun y p x r => submodule_matrix_iff_lem_6.2 (by
      rw [e, mulVec_sub, ← add_sub_add_right_eq_sub _ _ z, mulVec_sub]; exact sub_mem (a x r) (a y p))) (t ∘ H.y₀))
  obtain ⟨u, -, r⟩ := (submodule_mem_lem_98 φ).le (sub_mem (a _ mvpoly_poly_coeff_le_lem_62) b)
  rw [e, mulVec_add, add_sub_cancel_left, mulVecLin_apply] at r
  rw [← r, eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_14 (R := ℝ) H.mem) (dotProduct_eq_zero (u ᵥ* _) fun x => ?_), mulVec_zero]
  refine (smul_eq_zero_iff_right (Rat.cast_ne_zero.2 q0.ne' : (q : ℝ) ≠ 0)).1 ?_
  rw [← dotProduct_mulVec, ← dotProduct_smul, ← smul_mulVec, ← h.matrix_linear_mem_lem_2370, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u,
    vecMul_transpose, r, matrix_eq_lem_1910, neg_dotProduct, matrix_eq_lem_1636, mulVec_mulVec x, h.submoduleDef_248]
  simp
omit s
theorem matrix_sum_eq_lem_168 (r : Fin D.n → AbelianHeightsNs14 g ℚ) (x : IsPolynomialRingsEqPred490 H.n ℝ) : core_arithmetic_le_lem_14 H (fun k => ∑ i, φ i k • r i) x = core_arithmetic_le_lem_14 D r (submoduleMatrixMatrixDef_2 φ *ᵥ x) := Matrix.ext fun a b => by
  simp only [core_arithmetic_le_lem_14, toR, submoduleMatrixMatrixDef_2, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
theorem matrix_linear_exists_lem_980 {A : AbelianHeightsNs14 g ℤ} (h : PolynomialRingsNs660 (matrixMatrixDef_80 A)) : PolynomialRingsNs660 A ∧ ((matrixDef_582 A : ℤ) : ℝ) = -(matrixMatrixDef_80 A ^ 2).trace := by
  let f : AbelianHeightsNs14 g ℤ →+* AbelianHeightsNs14 g ℝ := (Int.castRingHom ℝ).mapMatrix
  have a : PolynomialRingsNs660 A := Matrix.map_injective (Int.cast_injective (α := ℝ)) (show f _ = f 0 by
    rw [map_add, map_mul, map_mul, map_zero, show f (J _ ℤ) = J _ ℝ from Matrix.map_J _ _]; exact h)
  refine ⟨a, ?_⟩
  rw [matrixDef_582, mul_assoc _ Aᵀ, eq_neg_of_add_eq_zero_left a, mul_neg, ← mul_assoc, J_squared, neg_mul, neg_mul, one_mul, neg_mul, neg_neg,
    ← sq, show matrixMatrixDef_80 A ^ 2 = f (A ^ 2) from (map_pow f A 2).symm]
  simp [f, trace, -map_pow]
theorem matrix_linear_eq_lem_5338 (w : IsConvexMeasureExistsPred44) (mvpolyPolyDef_976 : CardStruct10) (mvpolyPolyDef_720 : IsMatrixLinearExistsPred208) : IsMatrixLinearSubsetPred := fun q' n g q => by
  obtain ⟨c₁, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 n
  obtain ⟨c₂, matrix_linear_le_lem_368⟩ := U.matrix_linear_eq_lem_3254 w mvpolyPolyDef_976 n
  refine ⟨n * 2 + 1 + (2 * c₁ + 2) * c₂ + ⌈q'⌉₊, fun D l r τ B deriv_norm_integral_le_lem_2 s d C l' H φ z f i _ dl S ⟨o, artin_galois_eq_lem_252, matrix_linear_le_lem_2040, h_diff_hyp_18⟩ k => ?_⟩
  have h := tensor_liouville_eq_lem_842 S k
  have fx : ∀ y ∈ H.X, submoduleMatrixMatrixDef_2 φ *ᵥ y + z ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l') := fun y m => S.IsAbsExistsPred156.subset ⟨y, m, rfl⟩
  obtain ⟨⟨f1, f2⟩, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := matrix_linear_mem_lem_994 S f, matrix_linear_mem_lem_994 S subset_rfl
  choose e e0 e1 e2 using C.inv.2.2.2.1
  choose R hR using fun i a b => ((e2 i a b).trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))
  have PolynomialRingsNs1206 : 0 < ∏ i, e i := Finset.prod_pos fun i _ => e0 i
  have CoreArithmeticNs3744 : ∏ i, e i ≤ (B + 2) ^ n := (Finset.prod_le_pow_card _ _ (B + 2) fun i _ => (e1 i).trans (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by simpa using deriv_norm_integral_le_lem_2))
  generalize ∏ i, e i = E at hR PolynomialRingsNs1206 CoreArithmeticNs3744
  replace hR : ∀ i a b, (E : ℚ) * r i a b = (R i a b * (r i a b).num : ℤ) := fun i a b => by
    rw [hR i a b]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  have tensorPower : ∀ {a b}, a ≤ b → (B + 2) ^ a ≤ (B + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have mvpoly_poly_eq_lem_1986 : B ≤ (B + 2) ^ 1 := by simp
  obtain ⟨ζ, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := C.cen
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, -⟩ := mvpolyPolyDef_720 D B deriv_norm_integral_le_lem_2 s d B l' _ i dl (fx _ mvpoly_poly_coeff_le_lem_62)
  obtain ⟨v, a, a1, a2⟩ := matrix_linear_le_lem_368 D B deriv_norm_integral_le_lem_2 s d ((B + B + 2) ^ c₁ + B) ![l, l'] y (by positivity) (Fin.forall_fin_two.2
    ⟨⟨C.inv.1, MatrixLinearNs2072.matrix_linear_eq_lem_4126 C.inv.2.2.1 le_add_self, (f core_arithmetic_le_lem_1694).2⟩, i, MatrixLinearNs2072.matrix_linear_eq_lem_4126 dl le_add_self, core_arithmetic_le_lem_1694.2⟩) (MatrixLinearNs2072.matrix_linear_le_lem_1340 y2 le_self_add)
  simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one] at a1 a2
  let ρ : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
  have A1 : ∀ j, ∃ A : AbelianHeightsNs14 g ℤ, matrixMatrixDef_80 A = (E : ℝ) • ρ (card_iff_lem_18 (a j)) := fun j => ⟨of fun b c => ∑ i, a j i * (R i b c * (r i b c).num),
    Matrix.ext fun b c => by
      simp only [ρ, matrixMatrixDef_80, toR, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul,
        Finset.mul_sum, Int.cast_sum, Int.cast_mul (a j _)]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]; exact congrArg₂ _ (Rat.cast_intCast _).symm (by exact_mod_cast (hR i b c).symm)⟩
  choose A A1 using A1
  have cm : ∀ j u, artin_galois_iff_lem_86 l *ᵥ u = u → artin_galois_iff_lem_86 l' *ᵥ u = u → matrixMatrixDef_80 (A j) * ρ u = ρ u * matrixMatrixDef_80 (A j) := fun j u p p' => by
    have := (C.lie u _ p (a1 j).1.1.2).2
    rw [(a2 u ⟨p, p'⟩).1 j, show core_arithmetic_le_lem_14 D r 0 = 0 from ρ.map_zero, sub_eq_zero] at this
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this.symm
  have core_arithmetic_eq_of_matrix_lem_184 : ∀ M N : AbelianHeightsNs14 g ℤ, matrixMatrixDef_80 M * matrixMatrixDef_80 N = matrixMatrixDef_80 N * matrixMatrixDef_80 M → M * N = N * M := fun M N e => Matrix.map_injective
    (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans (e.trans (Matrix.map_mul (f := Int.castRingHom ℝ)).symm))
  have norm_abs_le_lem_50 : ∀ M ∈ Z, ∀ j, M * A j = A j * M := fun M m j => core_arithmetic_eq_of_matrix_lem_184 _ _ (by
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ ((matrix_linear_ne_zero_lem_38 M m).2.2.2 _ (a1 j).1.1.2))
  have nn : ∀ y v, euclid_norm_eq_lem_8 D (submoduleMatrixMatrixDef_2 φ *ᵥ y + z) (submoduleMatrixMatrixDef_2 φ *ᵥ v) = q' * euclid_norm_eq_lem_8 H y v := fun y v => by
    rw [euclid_norm_eq_lem_8, ← vecMul_transpose _ v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec,
      show (submoduleMatrixMatrixDef_2 φ)ᵀ * D.exp_norm_exists_lem_6 (submoduleMatrixMatrixDef_2 φ *ᵥ y + z) * submoduleMatrixMatrixDef_2 φ = _ from h.matrixMatrixDef_250 y, smul_mulVec, dotProduct_smul]; rfl
  refine ⟨⟨⟨by simp, rfl, by simp, fun y m => by simpa using m⟩, mul_one _, ⟨1, one_pos, tensorPower (Nat.zero_le _), fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, fun k => ⟨E, PolynomialRingsNs1206, CoreArithmeticNs3744.trans (tensorPower (by omega)), fun b c => ?_⟩, mul_pos C.inv.2.2.2.2 (linear_recurrence_lt_lem_2 S k)⟩,
    fun x x' _ _ => ?_, ⟨ζ + (2 : ℝ) • ρ z, Z ∪ Set.range A, add_mem (Submodule.span_mono (Set.image_mono Set.subset_union_left) matrix_linear_mem_lem_1776)
      (Submodule.smul_mem _ _ (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((a2 z ⟨f2, linear_recurrence_eq_lem_836⟩).2 fun j => matrix_linear_iff_lem_946 S i (a1 j).1.2.1)))), ?_,
      fun y m => ⟨(matrix_linear_mem_lem_616 _ (f (fx y m.1))).1, ?_⟩⟩, fun y m u _ => ⟨?_, fun t => ?_⟩⟩
  · obtain rfl : o = 1 := by omega
    rw [← Int.natCast_dvd_natCast, show (∑ i, φ i k • r i) b c = Rat.divInt (∑ i, (φ i k).num * (R i b c * (r i b c).num)) E by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast PolynomialRingsNs1206.ne'), Matrix.sum_apply, Finset.sum_mul, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Int.cast_mul, ← hR, Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (h_diff_hyp_18 i k))]; simp; ring]
    exact Rat.den_dvd _ _
  · simp only [matrix_sum_eq_lem_168, ← matrix_linear_eq_zero_lem_964 (h.hom x)]
    exact C.lie _ _ (f1 x) (f1 x')
  · rintro _ ⟨j, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 PolynomialRingsNs1206.ne' : (E : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨_, .inr ⟨j, rfl⟩,
      (A1 j).trans (ρ.map_smul _ _).symm⟩)
  · rintro M (m | ⟨j, rfl⟩)
    · exact ⟨(matrix_linear_ne_zero_lem_38 M m).1.trans (Nat.cast_le.2 (mvpoly_poly_eq_lem_1986.trans (tensorPower (by omega)))), (matrix_linear_ne_zero_lem_38 M m).2.1, by
        rintro N (t | ⟨j, rfl⟩); exacts [(matrix_linear_ne_zero_lem_38 M m).2.2.1 N t, norm_abs_le_lem_50 M m j], fun x _ => matrix_sum_eq_lem_168 r x ▸ (matrix_linear_ne_zero_lem_38 M m).2.2.2 _ (f1 x)⟩
    obtain ⟨p1, p2⟩ := matrix_linear_exists_lem_980 (A := A j) (by
      rw [A1, PolynomialRingsNs660, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add]
      exact smul_eq_zero_of_right _ (C.lie _ _ (a1 j).1.1.2 f2).1)
    refine ⟨Int.cast_le (R := ℝ).1 ?_, p1, ?_, fun x _ => matrix_sum_eq_lem_168 r x ▸ cm j _ (f1 x) (linear_recurrence_eq_lem_228 x)⟩
    · have t := ((C.mvpoly_poly_tot_deg_le_lem_20 y (f core_arithmetic_le_lem_1694) _ (a1 j).1.1.2).2 ((a2 y ⟨(f core_arithmetic_le_lem_1694).2, core_arithmetic_le_lem_1694.2⟩).1 j)).trans (mul_le_mul_of_nonneg_left (a1 j).2 B.cast_nonneg)
      rw [p2, A1, smul_pow, trace_smul, ← smul_neg, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans ?_
      have u : (B + B + 2) ^ c₁ ≤ (B + 2) ^ (2 * c₁) := (Nat.pow_le_pow_left (by nlinarith) _).trans_eq (pow_mul _ 2 _).symm
      have : E ^ 2 * (B * (B + ((B + B + 2) ^ c₁ + B) + 2) ^ c₂) ≤ _ := (Nat.mul_le_mul (Nat.pow_le_pow_left CoreArithmeticNs3744 2) (Nat.mul_le_mul mvpoly_poly_eq_lem_1986
        (Nat.pow_le_pow_left (show _ ≤ (B + 2) ^ (2 * c₁ + 2) by
          rw [pow_add]; nlinarith [Nat.le_mul_of_pos_right B (show 0 < (B + 2) ^ (2 * c₁) by positivity), Nat.one_le_pow (2 * c₁) (B + 2)
            (by omega), Nat.zero_le (B * B * (B + 2) ^ (2 * c₁))]) _))).trans
        ((le_of_eq (by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc])).trans (tensorPower (Nat.le_add_right _ ⌈q'⌉₊)))
      exact_mod_cast this
    · rintro N (t | ⟨j', rfl⟩)
      exacts [(norm_abs_le_lem_50 N t j).symm, core_arithmetic_eq_of_matrix_lem_184 _ _ (by rw [A1 j', mul_smul_comm, smul_mul_assoc, cm j _ (a1 j').1.1.2 (a1 j').1.2.2])]
  · rw [matrix_sum_eq_lem_168]
    exact (matrix_linear_mem_lem_616 _ (f (fx y m.1))).2.trans ((congrArg ((2 : ℝ) • · + ζ) (ρ.map_add _ _)).trans (by
      rw [smul_add, add_assoc, add_comm _ ζ]; rfl))
  · rintro ⟨u, rfl⟩
    rw [matrix_sum_eq_lem_168, mulVecLin_apply, (C.mvpoly_poly_tot_deg_le_lem_20 _ (f (fx y m.1)) _ (f1 _)).1 ⟨_, matrix_linear_eq_zero_lem_964 (h.matrix_eq_zero_lem_70 y) u⟩, nn, Rat.cast_mul, mul_assoc]
  · rw [matrix_sum_eq_lem_168]
    refine ((C.mvpoly_poly_tot_deg_le_lem_20 _ (f (fx y m.1)) _ (f1 _)).2 (by rw [matrix_linear_eq_zero_lem_964 (h.matrix_eq_zero_lem_70 y), t, mulVec_zero])).trans ?_
    rw [nn, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (show (q' : ℝ) ≤ (⌈q'⌉₊ : ℕ) by exact_mod_cast Nat.le_ceil q')
      B.cast_nonneg).trans ?_) (MatrixLinearNs2072.matrix_linear_le_lem_2120 m.1 u)
    exact_mod_cast (Nat.mul_le_mul mvpoly_poly_eq_lem_1986 (MatrixLinearNs2072.matrix_linear_exists_lem_1464 _ B)).trans ((pow_add _ _ _).ge.trans (tensorPower (by omega)))
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
