import Mathlib
import Proofs.PolynomialRings.PolynomialRingsNs768CoreArithmeticNs3798
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs126Measurable6

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs16
open Polynomial MatrixLinearNs2372.CurveReduction PureShimura.H.CombinatoricsGraphNs126

def IsAbsLePred36 : ℕ → ℕ
  | 0 => 1
  | n + 1 => 7 * IsAbsLePred36 n + 2

theorem polynomial_rings_le_of_abs_lem_14 : ∀ n, MvpolyPolyCardStruct42 n (IsAbsLePred36 n)
  | 0 => PureShimura.H.CombinatoricsGraphNs126.ArtinGaloisStruct12
  | n + 1 => PureShimura.H.CombinatoricsGraphNs126.matrix_linear_eq_lem_192 (polynomial_rings_le_of_abs_lem_14 n)

theorem abs_le_lem_2198 (n : ℕ) : IsAbsLePred36 n + 1 ≤ 2 * 7 ^ n := by
  induction n with
  | zero => simp [IsAbsLePred36]
  | succ n ih => rw [IsAbsLePred36, pow_succ]; omega

theorem polynomial_rings_le_lem_1876 {n R : ℕ} (hR : 65536 ≤ R) (hn : n ≤ R) : 5 * IsAbsLePred36 n ≤ CoreArithmeticNs1418.E 2 R := by
  have a1 := abs_le_lem_2198 n
  have a2 : 7 ^ n ≤ 16 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have a3 : 5 * IsAbsLePred36 n ≤ 2 ^ (4 * (n + 1)) := by
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, pow_succ]
    omega
  have polynomial_rings_le_lem_1128 : 4 * (n + 1) ≤ 2 ^ R := by
    have := CoreArithmeticNs1418.sqrt_norm_sum_le_lem (x := R) hR
    nlinarith
  have polynomial_rings_le_lem_1056 : 2 ^ 2 ^ R ≤ CoreArithmeticNs1418.E 2 R := by
    refine le_trans ?_ (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (show 1 ≤ 2 by norm_num) R)
    change 2 ^ 2 ^ R ≤ CoreArithmeticNs1418.E (0 + 1) R
    rw [CoreArithmeticNs1418.core_arithmetic_eq_lem_20330, CoreArithmeticNs1418.core_arithmetic_eq_lem_9652]
    refine le_trans ?_ (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (show 2 ≤ R by omega) R)
    exact le_of_eq rfl
  exact a3.trans ((Nat.pow_le_pow_right two_pos polynomial_rings_le_lem_1128).trans polynomial_rings_le_lem_1056)

theorem core_arithmetic_ne_zero_of_computable_lem {n c : ℕ} (h : MvpolyPolyCardStruct42 n c) : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
    (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, MatrixLinearNs2372.CurveReduction.CoreArithmeticNs1650 T (x i) Y (2 ^ Y)) →
    Module.finrank (MatrixLinearNs2372.CurveReduction.CoreArithmeticNs98 T) (IntermediateField.adjoin (MatrixLinearNs2372.CurveReduction.CoreArithmeticNs98 T) (Set.range x)) ≤ Y → (∀ φ : MatrixLinearNs2372.CurveReduction.mvpolyPolyDef_588 T →+* ℂ, ∃ i, MatrixLinearNs2372.CurveReduction.val φ (x i) ≠ 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ (5 * c) ∧ ∀ 𝔪 : Ideal (MatrixLinearNs2372.CurveReduction.polynomial_rings_mem_of_mvpoly_poly_lem_112 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : MatrixLinearNs2372.CurveReduction.polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∈ 𝔪 :=
  fun L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  classical
  haveI : Algebra.IsAlgebraic (MatrixLinearNs2372.CurveReduction.CoreArithmeticNs98 T) L := hT.isAlgebraic_field
  let E := IntermediateField.adjoin (MatrixLinearNs2372.CurveReduction.CoreArithmeticNs98 T) (Set.range x)
  haveI : FiniteDimensional (MatrixLinearNs2372.CurveReduction.CoreArithmeticNs98 T) E := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have h_step_hyp_17430 : ∀ i, x i ∈ E := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have abelianHeightsDef_260 : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let y := fun a : Fin (Y * Y + 1) => ∑ i, (((a : ℕ) ^ w i : ℕ) : L) * x i
  have core_arithmetic_le_lem_1694 : ∀ a, MatrixLinearNs2372.CurveReduction.CoreArithmeticNs1650 T (y a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (MatrixLinearNs2372.CurveReduction.CoreArithmeticNs1650.core_arithmetic_prop_lem_8 _ fun i _ => ((MatrixLinearNs2372.CurveReduction.CoreArithmeticNs1650.natCast _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (core_arithmetic_le_lem_4040 hY a (abelianHeightsDef_260 i) hκ).1) (by positivity))).mono le_rfl (core_arithmetic_le_lem_4040 hY a le_rfl hκ).2
  have y2 : ∀ a, deg_ne_lem T (y a) ≤ Y := fun a => by
    haveI : Module.Free (MatrixLinearNs2372.CurveReduction.CoreArithmeticNs98 T) E := Module.Free.of_divisionRing _ _
    have : y a ∈ E := sum_mem fun i _ => mul_mem (natCast_mem _ _) (h_step_hyp_17430 i)
    exact ((congrArg natDegree (IntermediateField.minpoly_eq (⟨y a, this⟩ : E))).ge.trans (minpoly.natDegree_le _)).trans h2
  have h_val_hyp_172 : ∀ (F : Type) [Field F] (A : Subring L) (φ : A →+* F) (v : κ → L), (∀ i, v i ∈ A) → ∀ a : ℕ,
      MatrixLinearNs2372.CurveReduction.val φ (∑ i, ((a ^ w i : ℕ) : L) * v i) = ∑ i, (a : F) ^ w i * MatrixLinearNs2372.CurveReduction.val φ (v i) := fun F _ A φ v core_arithmetic_eq_lem_15176 a => by
    rw [sum_mem_lem_4 φ _ fun i _ => mul_mem (natCast_mem _ _) (core_arithmetic_eq_lem_15176 i)]
    exact Finset.sum_congr rfl fun i _ => by rw [artin_galois_mem_lem_24 φ (natCast_mem _ _) (core_arithmetic_eq_lem_15176 i), sum_mem_lem, Nat.cast_pow]
  choose p p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 using fun a => CoreArithmeticNs186.core_arithmetic_eq_lem_106 _ L T hT (y a) (core_arithmetic_le_lem_1694 a).1
  have c1 : Y * Y + 1 ≤ Y ^ 5 ∧ (Y * (2 * Y + 2) + 1) * Y ≤ Y ^ 5 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    ring_nf
    omega
  have c2 : ∀ a, MatrixLinearNs1270 ((p a).coeff 0) (Y ^ 5) (2 ^ Y ^ 5) := fun a => (matrix_linear_le_lem_512 a _ _ (one_le_pow₀ (one_le_pow₀ one_le_two)) (core_arithmetic_le_lem_1694 a) 0).mono
    ((Nat.mul_le_mul_right Y (y2 a)).trans (Nat.le_of_succ_le c1.1)) (by
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left _ (y2 a)).trans c1.2))
  have matrix_linear_eq_lem_12938 : ∀ t : Fin n → ℂ, ∃ a, MvPolynomial.aeval t ((p a).coeff 0) ≠ 0 := fun t => by
    obtain ⟨φ, hφ⟩ := (CombinatoricsGraphNs720.tensorLiouvilleDef_12 _ L T hT ℂ).1 t
    obtain ⟨a, ha⟩ := measurableDef_6 (Fin.val_injective.comp (Fintype.equivFin κ).injective) abelianHeightsDef_260
      (Finset.univ.image fun (ι : E →ₐ[MatrixLinearNs2372.CurveReduction.CoreArithmeticNs98 T] L) i => MatrixLinearNs2372.CurveReduction.val φ (ι ⟨x i, h_step_hyp_17430 i⟩))
      (Finset.card_image_le.trans ((AlgHom.card (MatrixLinearNs2372.CurveReduction.CoreArithmeticNs98 T) E L).trans_le h2))
    refine ⟨a, fun e => ?_⟩
    obtain ⟨r, -, r1, r2⟩ := (CombinatoricsGraphNs720.tensorLiouvilleDef_12 _ L T hT ℂ).2 φ ((p a).map (mvpolyPolyDef_146 T)) 0 ((p1 a).map _)
      (fun k => by rw [coeff_map]; exact artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_198 T) _) (by
        rw [Finset.sum_range_succ', coeff_map, show MatrixLinearNs2372.CurveReduction.val φ (mvpolyPolyDef_146 T _) = _ from mvpoly_poly_mem_lem_304 φ (artin_galois_mem_lem_198 T) _, funext hφ, e]
        simp)
    obtain ⟨s, -, s1, s2⟩ := polynomial_rings_eq_of_card_nat_deg_lem (K := MatrixLinearNs2372.CurveReduction.CoreArithmeticNs98 T) (y a)
    rw [core_arithmetic_ne_zero_lem_70, s1] at r1
    obtain ⟨g, rfl⟩ := s2 r (roots_multiset_prod_X_sub_C s ▸ (mem_roots (monic_multiset_prod_of_monic _ _
      fun _ _ => monic_X_sub_C _).ne_zero).2 r1)
    have g1 := fun b (hb : b ∈ MatrixLinearNs2372.CurveReduction.mvpolyPolyDef_588 T) => abs_lt_lem_94 (g : L →+* L) (artin_galois_eq_lem_5568 g) hb
    obtain ⟨i, hi⟩ := h3 (φ.comp ((g : L →+* L).restrict _ _ g1))
    refine hi (((artin_galois_eq_lem_2930 _ (h1 i).artin_galois_le_lem_2152).trans (artin_galois_eq_lem_2930 φ (g1 _ (h1 i).artin_galois_le_lem_2152)).symm).trans
      (congrFun (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g.toAlgHom.comp E.val))) ?_) i))
    simp only [y, map_sum, map_mul, map_natCast] at r2
    exact (h_val_hyp_172 ℂ _ φ _ (fun i => g1 _ (h1 i).artin_galois_le_lem_2152) a).symm.trans r2
  obtain ⟨N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := h _ _ (Y ^ 5) (hY.trans (Nat.le_self_pow (by norm_num) Y)) ((Fintype.card_fin _).trans_le c1.1) c2 matrix_linear_eq_lem_12938
  refine ⟨N, n1, pow_mul Y 5 c ▸ polynomial_rings_not_lem_24, fun 𝔪 h_step_hyp_60104 hx => ?_⟩
  let ψ := (algebraMap _ (FractionRing (MatrixLinearNs2372.CurveReduction.polynomial_rings_mem_of_mvpoly_poly_lem_112 T ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪)
  have polynomial_rings_eq_lem_7434 : ∀ b, ψ b = 0 ↔ b ∈ 𝔪 := fun b => (map_eq_zero_iff _ (IsFractionRing.injective (MatrixLinearNs2372.CurveReduction.polynomial_rings_mem_of_mvpoly_poly_lem_112 T ⧸ 𝔪) _)).trans
    Ideal.Quotient.eq_zero_iff_mem
  refine (polynomial_rings_eq_lem_7434 _).1 ((map_natCast ψ N).trans (convexMeasureDef_106 _ (fun i => MatrixLinearNs2372.CurveReduction.val ψ (T i)) fun a => ?_))
  have e1 : (p a).eval₂ (mvpolyPolyDef_146 T) (y a) = 0 := by rw [← eval_map, core_arithmetic_ne_zero_lem_70, eval_map_algebraMap, minpoly.aeval]
  have e2 : ∀ k, mvpolyPolyDef_146 T ((p a).coeff k) ∈ MatrixLinearNs2372.CurveReduction.polynomial_rings_mem_of_mvpoly_poly_lem_112 T := fun k => artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_346 T) _
  have matrix_linear_eq_lem_9940 : MatrixLinearNs2372.CurveReduction.val ψ (y a) = 0 := (h_val_hyp_172 _ _ ψ x (fun i => (h1 i).1) a).trans (Finset.sum_eq_zero fun i _ => by
    rw [artin_galois_eq_lem_2930 ψ (h1 i).1, (polynomial_rings_eq_lem_7434 _).2 (hx i _), mul_zero])
  have matrix_linear_eq_lem_662 := congrArg (MatrixLinearNs2372.CurveReduction.val ψ) e1
  rw [eval₂_eq_sum_range, sum_mem_lem_4 ψ _ fun k _ => mul_mem (e2 k) (pow_mem (core_arithmetic_le_lem_1694 a).1 k), Finset.sum_range_succ'] at matrix_linear_eq_lem_662
  simp only [artin_galois_mem_lem_24 ψ (e2 _) (pow_mem (core_arithmetic_le_lem_1694 a).1 _), artin_galois_eq_zero_lem_8 ψ (core_arithmetic_le_lem_1694 a).1, matrix_linear_eq_lem_9940] at matrix_linear_eq_lem_662
  rw [← mvpoly_poly_mem_lem_304 ψ (artin_galois_mem_lem_346 T)]
  simpa using matrix_linear_eq_lem_662

theorem polynomial_rings_eq_lem_1340 : IsAbsNeZeroPred40 := fun n R hR hn L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  obtain ⟨N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := core_arithmetic_ne_zero_of_computable_lem (polynomial_rings_le_of_abs_lem_14 n) L T κ x Y hT hY hκ h1 h2 h3
  exact ⟨N, n1, polynomial_rings_not_lem_24.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (polynomial_rings_le_lem_1876 hR hn))), convexMeasureDef_106⟩

end PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs16
