import Proofs.CoreArithmetic.CoreArithmeticNs3380MatrixEq2668
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CoreArithmeticNs3380
open Matrix Finset CoreArithmeticNs1486 CoreArithmeticNs3164
open E (AlgClosureLoc10)
open W (coreArithmeticDef_224)
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {v : Val K} {r r' b : ℝ} {g k : GL (Fin n) K}
end
section
variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q)
end
variable {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q c₁ C C' q₁ : ℕ} {s : CoreArithmeticNs1540 i c q} {τ : CoreArithmeticNs1994 s}
theorem core_arithmetic_eq_lem_8942 [PureShimuraBounds.T.Sc] (lim : CombinatoricsGraphNs804) (zmodZmodDef_76 : PureShimura.CoreArithmeticNs2568.T.IsMatrixLinearMemPred82) (card_le_of_mvpoly_poly_lem_20 : IsArtinGaloisEqPred1374) (ex : IsMatrixExistsPred210) (card_eq_lem_106 : IsCoprimeNormIffPred) (artin_galois_exists_lem_586 : PureShimura.CoreArithmeticNs2568.T.IsCardLePred102) : PureShimura.CoreArithmeticNs2568.T.IsMatrixLinearExistsPred246 := by
  intro C₃ c c₁
  obtain ⟨C₀, zmodZmodDef_76⟩ := zmodZmodDef_76 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨_, zmodZmodDef_76⟩ := zmodZmodDef_76 C C' hC
  refine ⟨C₃ + (C + 3 * C') * c₁ ^ 2, fun D D' i q s τ q₁ κ => ?_⟩
  replace zmodZmodDef_76 := zmodZmodDef_76 D D' i q s τ q₁ κ
  have h_eq_hyp_9224 := s.det_le_lem_16.1.fa.2.2.1
  choose Φ hΦ using fun l : CoreArithmeticInjNs2 => (ex _ _ _ _ _ κ.b h_eq_hyp_9224).1 _ (τ.v l).κ
  have M0 : 0 < κ.M ^ 3 := pow_pos κ.g.pos.2.1 3
  refine ⟨⟨⟨{X | ∃ A : CoreArithmeticNs1920 D.n ℤ, A.map Int.cast = X ∧ ∀ l : CoreArithmeticInjNs2, ∃ k, AbelianHeightsNs314 (polynomialRingsDef_1212 l) 1 k.1 ∧ (Φ l k).1 ∈ κ.g.P l ∧
    MatrixLinearNs2280 (polynomialRingsDef_1212 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (k.1.1 - matrixMatrixDef_208 _ A)}, ?_⟩, 1, Matrix.map_one _ Int.cast_zero Int.cast_one, fun l =>
      ⟨1, ⟨mvpoly_poly_matrix_le_lem_16, mvpoly_poly_matrix_le_lem_16⟩, by rw [map_one]; exact one_mem _, fun a b => by simp [matrixMatrixDef_208]⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl, a⟩ ⟨B, rfl, b⟩
    refine ⟨A * B, Matrix.map_mul (f := Int.castRingHom _), fun l => ?_⟩
    obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := a l
    obtain ⟨k', k1', matrix_linear_eq_lem_1882, h_step_hyp_49152⟩ := b l
    refine ⟨k * k', one_mul (1 : ℝ) ▸ norm_le_lem_362 linear_recurrence_eq_lem_486 k1' one_pos.le one_pos.le, by rw [map_mul]; exact mul_mem linear_recurrence_eq_lem_500 matrix_linear_eq_lem_1882, ?_⟩
    rw [show (k * k').1.1 - matrixMatrixDef_208 _ (A * B) = k.1.1 * (k'.1.1 - matrixMatrixDef_208 _ B) + (k.1.1 - matrixMatrixDef_208 _ A) * matrixMatrixDef_208 _ B by
      rw [show matrixMatrixDef_208 ℚ_[l] (A * B) = matrixMatrixDef_208 _ A * matrixMatrixDef_208 _ B from Matrix.map_mul (f := Int.castRingHom _), Subgroup.coe_mul, Units.val_mul]
      noncomm_ring]
    exact MatrixLinearNs2280.add (by simpa only [one_mul] using linear_recurrence_eq_lem_486.1.mul h_step_hyp_49152 one_pos.le (norm_nonneg _))
      (by simpa only [mul_one] using linear_recurrence_eq_lem_320.mul (core_arithmetic_iff_of_matrix_lem_24 B) (norm_nonneg _) one_pos.le)
  · rintro R r2 matrix_linear_le_lem_1950 γ₀ hγ ⟨A, hA, a⟩ α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hα
    obtain ⟨matrixDetDef_12, convexMeasureDef_680⟩ := (((card_eq_lem_106 D).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ₀, hγ, rfl⟩
    obtain ⟨γ₁, g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_eq_lem_494 κ.b card_eq_lem_106 ex h_eq_hyp_9224 matrixDetDef_12
    obtain ⟨y, hy, γ, hγ, e⟩ := matrix_linear_le_lem_1950 (γ₁⁻¹ * x) ⟨mul_mem (inv_mem g1) (r2 hx).1, fun l => by
      obtain ⟨k₀, p₀, p₁⟩ := (r2 hx).2 l
      obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := a l
      obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := (core_arithmetic_iff_lem_560 (norm_nonneg _)).1 (convexMeasureDef_680 l)
      have matrix_linear_mem_lem_616 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (matrixMatrixDef_208 _ A - (convexMeasureDef_662 l (submoduleZmodDef_2 γ₀)).1) := fun a b => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ hA a b).symm
        change ‖((A a b : ℤ) : ℚ_[l]) - ((γ₀.1 a b : ℚ) : ℚ_[l])‖ ≤ _
        rw [Rat.cast_intCast, ← Int.cast_sub, hz, Int.cast_mul, norm_mul, Int.cast_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
      have := witt_subspace_le_lem_306 κ.g l (mul_mem (inv_mem linear_recurrence_eq_lem_500) p₀) (core_arithmetic_mem_lem_300 κ.b (fun k => (hΦ l k).1) (norm_nonneg _) (⟨_, matrix_linear_mem_lem_1776⟩⁻¹ * k)
        ((core_arithmetic_iff_lem_560 (norm_nonneg _)).2 ⟨Subtype.property _, one_mul (1 : ℝ) ▸ norm_le_lem_362 ⟨matrix_linear_ne_zero_lem_38.2, matrix_linear_ne_zero_lem_38.1⟩ linear_recurrence_eq_lem_486 one_pos.le one_pos.le, by
          have := matrix_linear_ne_zero_lem_38.2.mul (linear_recurrence_eq_lem_320.add matrix_linear_mem_lem_616) one_pos.le (norm_nonneg _)
          rwa [one_mul, sub_add_sub_cancel, mul_sub, Units.inv_mul] at this⟩))
      rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        show (Φ l ⟨_, matrix_linear_mem_lem_1776⟩).1 = convexMeasureDef_662 l γ₁ from Units.ext ((hΦ l _).1.trans (coreArithmeticDef_2204 l).1.symm)] at this
      exact ⟨_, mul_mem (inv_mem linear_recurrence_eq_lem_500) p₀, by simpa [mul_assoc] using mul_mem this p₁⟩⟩
    refine ⟨_, mem_image_of_mem _ hy, γ⁻¹, inv_mem hγ, ?_⟩
    change _ * (submoduleZmodDef_2 γ₀).1 = (submoduleZmodDef_2 γ⁻¹).1 * _
    rw [map_inv, e, Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  intro Γ _ ρ IsMvpolyPolyCoeffEventuallyPred h
  choose ϱ li _ using fun l : CoreArithmeticInjNs2 => lim D Γ ρ l (τ.v l) IsMvpolyPolyCoeffEventuallyPred
  have tensorKronecker : ∀ (l : CoreArithmeticInjNs2) j, j ≤ (C + 3 * C') * q₁.factorization l → let H := (IsMvpolyPolyTotDegEqZeroPred2 D.L (polynomialRingsDef_1212 l) (l.1 ^ j)⁻¹).comap (ϱ l)
      H.index ≠ 0 ∧ H.index ≤ l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) := fun l j hj => by
    obtain ⟨t, t1, t2⟩ := card_le_of_mvpoly_poly_lem_20 _ D.L l 0 j
    have := IsArtinGaloisLtPred2 (ϱ l) _ t fun g => t2 _ (li l g).1.1 ((pow_zero (l.1 : ℝ)).symm ▸ ((core_arithmetic_iff_lem_560 (norm_nonneg _)).1 (li l g).1).2.1)
    refine ⟨this.1, this.2.trans (t1.trans (Nat.pow_le_pow_right l.2.pos ?_))⟩
    rw [mul_zero, zero_add, mul_right_comm]
    exact Nat.mul_le_mul hj (Nat.pow_le_pow_left (inj_le_lem_42 κ) 2)
  classical
  have key : ∀ l : CoreArithmeticInjNs2, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ (if l ∈ τ.𝓛 then C₃ else 1) *
      l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) ∧ ∀ g ∈ H, (Φ l ⟨_, (li l g).1.1⟩).1 ∈ κ.g.P l := fun l => by
    split_ifs with m
    · obtain ⟨a, b⟩ := h l m _ (li l)
      obtain ⟨a', b'⟩ := tensorKronecker l (C * q₁.factorization l) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      exact ⟨_, Subgroup.index_inf_ne_zero a a', Subgroup.index_inf_le.trans (Nat.mul_le_mul b b'), fun g k =>
        zmodZmodDef_76 l m _ k.2 k.1 _ (Subtype.property _) (hΦ l _).1⟩
    · obtain ⟨a', b'⟩ := tensorKronecker l (3 * κ.M.factorization l) (by nlinarith only [coprime_le_lem_2 κ m, Nat.zero_le (C * q₁.factorization l)])
      exact ⟨_, a', b'.trans_eq (one_mul _).symm, fun g k => (κ.off l m).2.1 ▸
        core_arithmetic_mem_lem_300 κ.b (fun k => (hΦ l k).1) (by positivity) _ k⟩
  choose H h1 h2 h3 using key
  refine ⟨⨅ l : κ.g.T, H l, Subgroup.index_iInf_ne_zero fun l => h1 l, (Subgroup.index_iInf_le _).trans ?_, fun g m =>
    ⟨_, rfl, fun l => ?_⟩⟩
  · have MatrixLinearNs996 : 0 < i.N := s.hy.2.2.2.2.2.2.2.2.1.1
    obtain ⟨_, val_iff_lem_160⟩ := artin_galois_exists_lem_586 0
    rw [prod_coe_sort κ.g.T fun l => (H l).index]
    refine (prod_le_prod' fun l _ => h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const, pow_add]
    refine Nat.mul_le_mul ((artin_galois_le_of_nat_deg_lem (core_arithmetic_le_lem_1066 le_rfl C₃) _).trans ?_) ((Nat.le_of_dvd (pow_pos κ.b.complexAnalyticDef_134.2.1 _) (ideal_prod_mem_of_prime_spectrum_lem_4 _ _ fun l _ => by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)).trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ ((pow_pos two_pos _).trans_le (val_iff_lem_160 _ MatrixLinearNs996).2)) _))
    rw [pow_mul']
    refine Nat.pow_le_pow_left (((Nat.pow_le_pow_right two_pos (card_le_card_of_injOn Subtype.val (fun l m => ?_)
      Subtype.val_injective.injOn)).trans (val_iff_lem_160 _ MatrixLinearNs996).2).trans (Nat.le_mul_of_pos_left _ κ.b.complexAnalyticDef_134.2.1)) _
    obtain ⟨-, a, b, -⟩ := τ.pl l (mem_inter.1 m).2
    exact Nat.mem_primeFactors.2 ⟨l.2, (dvd_pow_self _ a.ne').trans b, MatrixLinearNs996.ne'⟩
  by_cases t : l ∈ κ.g.T
  · exact ⟨_, ((core_arithmetic_iff_lem_560 (norm_nonneg _)).1 (li l g).1).2.1, h3 l g (Subgroup.mem_iInf.1 m ⟨l, t⟩), (li l g).2 _ M0⟩
  · refine ⟨1, ⟨mvpoly_poly_matrix_le_lem_16, mvpoly_poly_matrix_le_lem_16⟩, by rw [map_one]; exact one_mem _, ?_⟩
    rw [Nat.cast_pow, norm_pow, norm_integral_eq_of_measurable_lem l κ.g.pos.2.1, Nat.factorization_eq_zero_of_not_dvd (mt (κ.g.pos.2.2.2 l).2 t), pow_zero,
      inv_one, one_pow, sub_eq_add_neg]
    exact mvpoly_poly_matrix_le_lem_16.add (matrix_eq_lem_1926 (core_arithmetic_iff_of_matrix_lem_24 _))
end PureShimura.CoreArithmeticNs2568.CoreArithmeticNs3380
