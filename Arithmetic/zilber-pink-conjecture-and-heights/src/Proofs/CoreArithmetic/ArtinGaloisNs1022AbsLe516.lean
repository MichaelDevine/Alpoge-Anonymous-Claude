import Proofs.ArtinGalois.ArtinGaloisNs1022CoreArithmeticLe
import Proofs.ArtinGalois.ArtinGaloisNs746CombinatoricsGraph36
import Proofs.ArtinGalois.AArtinGaloisEqPart3
import Proofs.MatrixLinear.UGaloisMem4

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1022
open PureShimura Matrix Finset PolynomialRingsNs274 K K.P PureShimura.L PureShimura.LT.A
open PureShimura.Lie (MatrixLinearNs946 CombinatoricsGraphNs366 IsMatrixLinearExistsPred280)
open PureShimura.Top (CoreArithmeticNs2402)

theorem abs_le_lem_516 {N M : ℝ} (t₀ : ℝ) (h : 2 ≤ N) (e : M = 2 * N ^ 3) : ∃ a : ℤ, |(a : ℝ)| ≤ M * |t₀| + 1 ∧
    (∀ κ, 1 ≤ N * κ → 1 < κ * (N / (M * t₀ - a)) ^ 2) ∧ ∀ t κ, |κ| ≤ N → 1 ≤ N * |t - t₀| → |κ * (N / (M * t - a)) ^ 2| < 1 := by
  obtain ⟨a, a1, a2⟩ : ∃ a : ℤ, -1 ≤ M * t₀ - a ∧ M * t₀ - a < 0 := ⟨⌊M * t₀⌋ + 1, by
    push_cast; linarith [Int.floor_le (M * t₀)], by push_cast; linarith [Int.lt_floor_add_one (M * t₀)]⟩
  have MatrixLinearNs996 : 0 < N := by linarith
  have p : 0 < M := by rw [e]; positivity
  refine ⟨a, ?_, fun κ k => ?_, fun t κ k d => ?_⟩
  · have u := abs_mul M t₀
    rw [abs_of_pos p] at u
    exact abs_le.2 ⟨by linarith [neg_abs_le (M * t₀)], by linarith [le_abs_self (M * t₀)]⟩
  · rw [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero a2.ne)]
    generalize M * t₀ - a = u at a1 a2
    nlinarith [mul_le_mul_of_nonneg_right k MatrixLinearNs996.le]
  · have u := abs_sub_abs_le_abs_sub (M * (t - t₀)) (-(M * t₀ - a))
    rw [abs_mul, abs_of_pos p, abs_of_pos (neg_pos.2 a2), show M * (t - t₀) - -(M * t₀ - a) = M * t - a by ring] at u
    have v : 2 * N ^ 2 ≤ M * |t - t₀| := by rw [e]; nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg N)]
    have f := pow_le_pow_left₀ (sq_nonneg N) (by nlinarith : N ^ 2 ≤ |M * t - a|) 2
    rw [sq_abs] at f
    have g : |κ| * N ^ 2 < (M * t - a) ^ 2 :=
      ((mul_lt_mul_of_pos_right (k.trans_lt (by nlinarith : N < N ^ 2)) (by positivity)).trans_eq (sq _).symm).trans_le f
    rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) g)).2 g
theorem artin_galois_exists_of_submodule_lem {α : Type} {S : ℕ → Set α} (B : Finset α) (m : ∀ k, S k ⊆ S (k + 1)) (h : ∀ k, S k ⊆ B) : ∃ k ≤ #B, S (k + 1) ⊆ S k := by
  by_contra! a
  have : ∀ k ≤ #B + 1, k ≤ (S k).ncard := fun k => k.rec (fun _ => Nat.zero_le _) fun k u l =>
    (u (by omega)).trans_lt (Set.ncard_lt_ncard ⟨m k, a k (by omega)⟩ (B.finite_toSet.subset (h _)))
  have := (this _ le_rfl).trans ((Set.ncard_le_ncard (h _) B.finite_toSet).trans_eq (Set.ncard_coe_finset B))
  omega

variable {s : K.Sc} {j n r : ℕ} {L : MatrixMatrixSumStruct n} {E : CoreArithmeticNs2402} {A : MatrixLinearNs942 r} {J : IsPolynomialRingsEqPred490 n ℝ} {θ : ℂ} {F G : Sc}
theorem core_arithmetic_eq_lem_17984 (c : ConvexMeasurePermNs L (s.convex_measure_le_lem_54 0)) {w v : IsPolynomialRingsEqPred490 n ℂ} (a : LinearRecurrenceNs128 (s.convex_measure_le_lem_54 j) w) (b : LinearRecurrenceNs128 (s.convex_measure_le_lem_54 j) v) : LinearRecurrenceNs128 (s.convex_measure_le_lem_54 (j + 10)) (X L w v) := fun k =>
  mvpoly_poly_coeff_ne_zero_lem (up (mvpoly_poly_coeff_ne_zero_lem (up (b k)) (ArtinGaloisNs746.artin_galois_le_lem_508 c a b k))) (core_arithmetic_le_lem_90 (poly_coeff_nat_deg_ne_zero_lem (polynomial_rings_eq_lem_2 (c := 2) (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _)))) (ArtinGaloisNs746.artin_galois_le_lem_508 c (fun i => up (a i)) (ArtinGaloisNs746.artin_galois_le_lem_508 c a b) k))
section
variable (cm : CombinatoricsGraphNs366 E) (h_le_hyp_7984 : θ ∈ E) (h_step_hyp_47404 : star θ = θ) (core_arithmetic_exists_lem_50 : PolynomialRingsNs410 (s.convex_measure_le_lem_54 0) θ)
include cm h_le_hyp_7984 h_step_hyp_47404 core_arithmetic_exists_lem_50
theorem IsSchemesCurvesNeZeroPred (σ : LinearRecurrenceNs94) {c : ℂ} (IsSumEqPred54 : c ∈ E) (cr : star c = c) (c0 : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) c) : ∃ x ∈ E, star x = x ∧ PolynomialRingsNs410 (s.convex_measure_le_lem_54 (j + 7)) x ∧
    (0 < (σ c).re → 1 < (σ c).re * (σ x).re ^ 2) ∧ ∀ ρ : LinearRecurrenceNs94, ρ θ ≠ σ θ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
  obtain ⟨N, hN⟩ : ∃ N, N = s.convex_measure_le_lem_54 (j + 2) + 1 := ⟨_, rfl⟩
  have norm_sum_eq_lem_28 : ∀ (z : ℂ) (t : ℝ), t = z → PolynomialRingsNs410 (s.convex_measure_le_lem_54 (j + 2)) z → |t| ≤ N ∧ (z ≠ 0 → 1 ≤ N * |t|) := by
    rintro _ t rfl u
    have := MatrixLinearNs2644.norm_le_lem_130 _ _ u
    rw [Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_succ, Nat.succ_eq_add_one, ← hN] at this
    exact ⟨this.1, this.2.1⟩
  have N2 : 4 ≤ s.convex_measure_le_lem_54 (j + 2) := IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _)
  have q : 2 * N ^ 3 * N + 1 ≤ s.convex_measure_le_lem_54 (j + 3) := le_trans (by
    nlinarith [N.zero_le, (N ^ 2).zero_le, (N ^ 3).zero_le, (N ^ 4).zero_le, (N ^ 5).zero_le])
    ((artin_galois_le_of_nat_deg_lem (a := N + 1) (b := 5) (by omega) (by omega)).trans (s.matrix_linear_le_lem_32 (j + 2) 1))
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * N ^ 3 := ⟨_, rfl⟩
  have h_step_hyp_37818 := fun ρ => polynomial_rings_eq_lem_4386 cm ρ h_le_hyp_7984 h_step_hyp_47404
  have rc := fun ρ : LinearRecurrenceNs94 => norm_sum_eq_lem_28 _ _ (polynomial_rings_eq_lem_4386 cm ρ IsSumEqPred54 cr) (up (coeff_ne_zero_lem_18 ρ.toRingHom c0))
  obtain ⟨a, a1, a2, a3⟩ := abs_le_lem_516 (N := N) (M := M) (σ θ).re (by exact_mod_cast (by omega : 2 ≤ N)) (by exact_mod_cast hM)
  have M0 : 0 < M := hM ▸ Nat.mul_pos two_pos (Nat.pow_pos (by omega))
  rw [← hM] at q
  have k : ∀ ρ : LinearRecurrenceNs94, (ρ (N / (M * θ - a))).re = N / (M * (ρ θ).re - a) := fun ρ => by
    rw [map_div₀, map_sub, map_mul, map_natCast, map_natCast, map_intCast, ← h_step_hyp_37818]; norm_cast
  refine ⟨N / (M * θ - a), div_mem (natCast_mem E N) (sub_mem (mul_mem (natCast_mem E M) h_le_hyp_7984) (intCast_mem E a)), by simp [h_step_hyp_47404],
    core_arithmetic_le_lem_90 (up (polynomial_rings_eq_lem_2 (j := j + 3) (by nlinarith))) (poly_coeff_nat_deg_ne_zero_lem (artin_galois_le_lem_2234 (core_arithmetic_le_lem_90 (polynomial_rings_eq_lem_2 (j := j + 3) (by nlinarith)) (up core_arithmetic_exists_lem_50)) (up (submoduleDef_176 (j := j + 3) ?_)))),
    fun p => ?_, fun ρ d => ?_⟩
  · have := a1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (norm_sum_eq_lem_28 _ _ (h_step_hyp_37818 σ) (up (coeff_ne_zero_lem_18 σ.toRingHom core_arithmetic_exists_lem_50))).1 M.cast_nonneg) 1)
    exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 q)
  · rw [k]; exact a2 _ (abs_of_pos p ▸ (rc σ).2 fun z => p.ne' (congrArg Complex.re z))
  · rw [k]
    exact a3 _ _ (rc ρ).1 ((norm_sum_eq_lem_28 (ρ θ - σ θ) _ (by rw [Complex.ofReal_sub, h_step_hyp_37818, h_step_hyp_37818]) (artin_galois_le_lem_2234 (up (coeff_ne_zero_lem_18 ρ.toRingHom core_arithmetic_exists_lem_50))
      (up (coeff_ne_zero_lem_18 σ.toRingHom core_arithmetic_exists_lem_50)))).2 (sub_ne_zero.2 d))
theorem matrix_linear_eq_lem_192 (h_step_hyp_20378 : ∀ σ ρ : LinearRecurrenceNs94, σ θ = ρ θ → LT.A.CoreArithmeticNs226 E σ ρ) (c : ConvexMeasurePermNs L (s.convex_measure_le_lem_54 0)) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (P : MatrixLinearNs946 L J E A ⊤) (f : P.Full)
    (h : ∀ i, LinearRecurrenceNs128 (s.convex_measure_le_lem_54 j) (P.e i) ∧ LinearRecurrenceNs128 (s.convex_measure_le_lem_54 j) (P.f i)) (σ₀ : LinearRecurrenceNs94) (i : Fin r) : ∃ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ P' : MatrixLinearNs946 L J' E A ⊤, P'.Full ∧
      (∀ k, LinearRecurrenceNs128 (s.convex_measure_le_lem_54 (j + 34)) (P'.e k) ∧ LinearRecurrenceNs128 (s.convex_measure_le_lem_54 (j + 34)) (P'.f k)) ∧ (∀ k, P'.μ σ₀ k = P.μ σ₀ k - A k i * P.μ σ₀ i) ∧
      ∀ σ, ¬ LT.A.CoreArithmeticNs226 E σ σ₀ → P'.μ σ = P.μ σ := by
  have t := det_eq_lem_342 P
  obtain ⟨k, o⟩ := Function.ne_iff.1 (t.linear_recurrence_eq_lem_96 i)
  have c0 : PolynomialRingsNs410 (s.convex_measure_le_lem_54 (j + 1)) (P.c i) := by
    rw [(eq_mul_inv_iff_mul_eq₀ o).2 (congrFun (P.mem i).2.2 k).symm]
    exact core_arithmetic_le_lem_90 (matrix_linear_le_lem_32 ((h i).1 k)) (poly_coeff_nat_deg_ne_zero_lem ((h i).2 k))
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, x0, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := IsSchemesCurvesNeZeroPred cm h_le_hyp_7984 h_step_hyp_47404 core_arithmetic_exists_lem_50 σ₀ (t.IsSumEqPred54 i cm) (t.sumDef i) c0
  exact artin_galois_prop_of_abs_lem_4 cm matrix_eq_zero_lem_168 P f σ₀ i x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 (fun ρ p => core_arithmetic_le_lem_306 ρ (mt (h_step_hyp_20378 _ _) p)) h fun v u => ⟨fun k => up (u k),
    core_arithmetic_eq_lem_17984 c (fun k => up (core_arithmetic_le_lem_90 (core_arithmetic_le_lem_90 (up c0) x0) (up ((h i).2 k)))) (core_arithmetic_eq_lem_17984 c (fun k => core_arithmetic_le_lem_90 (core_arithmetic_le_lem_90 (up x0) (poly_coeff_nat_deg_ne_zero_lem (artin_galois_le_lem_2234 matrix_linear_le_lem_2040 (core_arithmetic_le_lem_90 (up c0)
      (mvpoly_poly_submodule_iff_lem_2 x0 (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _))))))) (up ((h i).1 k))) fun k => up (u k))⟩
end

theorem move (h : ArtinGaloisNs3068 F G) (matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48 F) (pj : ArtinGaloisNs2522 F) : PolynomialRingsStruct36 G := fun D E r A P R ⟨b, c, _⟩ cm sp matrixLinearDef_580 μ w hμ => by
  classical
  obtain ⟨θ, h_le_hyp_7984, core_arithmetic_exists_lem_50, -, h_step_hyp_47404, h_step_hyp_20378, T, MatrixLinearNs2180, T1, MatrixLinearNs352⟩ := ((matrix_linear_eq_lem_7804 R E b sp.1).2.2.2.2 cm).2.2
  let g := coreArithmeticDef_1832 h.1 b
  let s := sum_eq_lem_62 0 (g.abs_lt_lem_418 1)
  have sl : ∀ j, PolynomialRingsNs1906 (g.convex_measure_le_lem_54 j) D.L := fun j => ⟨g.abs_lt_lem_418 j, c.1.trans (g.up j.zero_le), fun p q t =>
    (c.2 p q t).trans (Int.ofNat_le.2 (g.up j.zero_le))⟩
  let Q := fun k ν => ∃ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D.L D.y₀, ∃ P' : MatrixLinearNs946 D.L y E A ⊤, P'.Full ∧
    (∀ i, LinearRecurrenceNs128 (s.convex_measure_le_lem_54 (34 * k)) (P'.e i) ∧ LinearRecurrenceNs128 (s.convex_measure_le_lem_54 (34 * k)) (P'.f i)) ∧ P'.μ = ν
  have ex : ∀ {y} (P' : MatrixLinearNs946 D.L y E A ⊤) (ν : LinearRecurrenceNs94 → Fin r → ℤ), (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → ν σ' = -ν σ) →
      (∀ σ ∈ T, P'.μ σ = ν σ) → P'.μ = ν := fun P' ν u v => funext fun ρ => by
    obtain ⟨σ, m, p⟩ := T1 ρ
    rcases (h_step_hyp_20378 _ _ p).IsCoreArithmeticEqPred2 cm with k | k
    · rw [polynomial_rings_eq_lem_2986 P' k, v σ m]
      exact neg_injective ((u σ (σ.trans val_lt_lem_128) fun _ _ => rfl).symm.trans (u ρ _ fun u v => congrArg star (k u v).symm))
    · rw [artin_galois_eq_lem_8808 P' k, v σ m, u σ ρ k]
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := artin_galois_exists_of_submodule_lem (S := fun k => (fun ν (p : T × Fin r) => ν p.1 p.2) '' {ν | Q k ν})
    (Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (fun k => Set.image_mono fun ν ⟨y, core_arithmetic_le_lem_1694, P', a, u, e⟩ =>
      ⟨y, core_arithmetic_le_lem_1694, P', a, fun i => ⟨fun l => up ((u i).1 l), fun l => up ((u i).2 l)⟩, e⟩) fun k => by
    rintro _ ⟨_, ⟨y, core_arithmetic_le_lem_1694, P', -, -, rfl⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun p => have := Top.U.box P' (connectedComponentIn_subset _ _ core_arithmetic_le_lem_1694) p.1
      mem_Icc.2 ⟨this.1 p.2, this.2 p.2⟩
  have word : ∀ ν, Q k ν → ∀ σ₀ ξ, IsMatrixLinearExistsPred280 A (ν σ₀) ξ → ∃ ν', Q k ν' ∧ ν' σ₀ = ξ ∧ ∀ σ, ¬ LT.A.CoreArithmeticNs226 E σ σ₀ → ν' σ = ν σ := by
    rintro ν q σ₀ _ ⟨m, o, rfl⟩
    induction o with
    | z => exact ⟨ν, q, by simp, fun _ _ => rfl⟩
    | s m i _ ih =>
      obtain ⟨_, ⟨y, core_arithmetic_le_lem_1694, P', a, u, rfl⟩, e, d⟩ := ih
      obtain ⟨z, matrix_linear_mem_lem_1776, P'', a', u', b', c'⟩ := matrix_linear_eq_lem_192 (s := s) cm h_le_hyp_7984 h_step_hyp_47404 core_arithmetic_exists_lem_50 h_step_hyp_20378 (sl 1).2 (connectedComponentIn_subset _ _ core_arithmetic_le_lem_1694) P' a u σ₀ i
      obtain ⟨_, ⟨y', y2, P₃, a₃, u₃, rfl⟩, v⟩ := linear_recurrence_eq_lem_500 ⟨_, ⟨z, artin_galois_exists_lem_970 core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776, P'', a', u', rfl⟩, rfl⟩
      refine ⟨_, ⟨y', y2, P₃, a₃, u₃, ex P₃ P''.μ (fun _ _ => artin_galois_eq_lem_8808 P'') fun σ m => funext fun l => congrFun v (⟨σ, m⟩, l)⟩,
        funext fun j => ?_, fun σ p => (c' σ p).trans (d σ p)⟩
      rw [b', e, vecMul_transpose, mulVec_add, ← sub_sub]
      exact congrArg _ (dotProduct_single (A j) _ i).symm
  have convexMeasureDef_642 : R ≤ s.convex_measure_le_lem_54 (34 * k) := (g.up (i := 0) (j := 1)).trans (s.up (i := 0))
  have ind : ∀ T' ⊆ T, ∃ ν, Q k ν ∧ ∀ σ ∈ T, ν σ = if σ ∈ T' then μ σ else P.μ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨_, ⟨_, mem_connectedComponentIn D.mem, P, matrixLinearDef_580, fun i => ⟨fun l => polynomial_rings_le_lem_1476 ((sp.2 i).1 l) convexMeasureDef_642,
        fun l => polynomial_rings_le_lem_1476 ((sp.2 i).2 l) convexMeasureDef_642⟩, rfl⟩, by simp⟩
    | insert σ T' d ih =>
      intro o
      obtain ⟨m, o⟩ := insert_subset_iff.1 o
      obtain ⟨ν, q, e⟩ := ih o
      obtain ⟨ν', q', b', c'⟩ := word ν q σ (μ σ) (by rw [e σ m, if_neg d]; exact w σ)
      refine ⟨ν', q', fun ρ k => ?_⟩
      obtain rfl | v := eq_or_ne ρ σ
      · rw [b', if_pos (mem_insert_self _ _)]
      · simp only [c' ρ fun p => v (MatrixLinearNs352 ρ k σ m (p θ h_le_hyp_7984 h_step_hyp_47404)), e ρ k, mem_insert, v, false_or]
  obtain ⟨_, ⟨y, core_arithmetic_le_lem_1694, P', a, u, rfl⟩, e⟩ := ind T subset_rfl
  have l : s.convex_measure_le_lem_54 (34 * k) ≤ g.convex_measure_le_lem_54 3 := by
    have r1 : r ≤ g.convex_measure_le_lem_54 1 := (pj D R _ E r A ⊤ P ⟨b, c⟩ (mem_connectedComponentIn D.mem) cm sp).1.trans (sl 1).2.1
    have mvpoly_poly_eq_lem_1986 : 65536 ≤ tensorPower (g.convex_measure_le_lem_54 1) := (g.abs_lt_lem_418 1).trans (matrix_linear_exists_lem_1464 _)
    have linear_recurrence_eq_lem_320 : k ≤ tensorPower (tensorPower (g.convex_measure_le_lem_54 1)) := linear_recurrence_eq_lem_486.trans (le_trans (by simp) (artin_galois_le_of_nat_deg_lem (a := 3) (by omega)
      ((tensor_liouville_le_lem_8 (x := g.convex_measure_le_lem_54 1) MatrixLinearNs2180 r1).trans (Nat.le_add_right _ _))))
    have matrix_linear_mem_lem_1776 := (matrix_linear_exists_lem_1464 (g.convex_measure_le_lem_54 1)).trans (matrix_linear_exists_lem_1464 _)
    have matrix_linear_ne_zero_lem_38 := tensor_liouville_le_lem_8 (a := 35) (le_trans (by omega) (matrix_linear_exists_lem_1464 (tensorPower (g.convex_measure_le_lem_54 1)))) le_rfl
    exact (polynomial_rings_le_lem_586 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : g.convex_measure_le_lem_54 1 + 34 * k ≤ _) (matrix_linear_ne_zero_lem_38.trans (g.matrix_linear_le_lem_32 1 3)))).trans
      ((polynomial_rings_le_lem_12 h.1 (g.convex_measure_le_lem_54 2)).trans (g.computable_eq_lem_30 2).ge))
  have p : ∀ X, g.convex_measure_le_lem_54 3 ≤ X → IsMultiplicativeSpectrumPoint X P' := fun X o => ⟨PolynomialRingsNs90.up sp.1 (convexMeasureDef_642.trans (l.trans o)), fun i =>
    ⟨fun t => polynomial_rings_le_lem_1476 ((u i).1 t) (l.trans o), fun t => polynomial_rings_le_lem_1476 ((u i).2 t) (l.trans o)⟩⟩
  exact ⟨y, core_arithmetic_le_lem_1694, P', a, ex P' μ hμ fun σ m => (e σ m).trans (if_pos m), p _ (fin h b 3), fun t => polynomial_rings_le_lem_1476
    ((pj D _ y E r A ⊤ P' (sl 3) core_arithmetic_le_lem_1694 cm (p _ le_rfl)).2.2.2 matrix_linear_mem_lem_2534 t) ((g.computable_eq_lem_30 3).ge.trans (fin h b 4))⟩
end PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1022
