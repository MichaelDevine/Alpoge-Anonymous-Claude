import Proofs.CoreArithmetic.CoreArithmeticNs216CoreArithmeticEqPart3
import Proofs.ConvexMeasure.LiftDataInj48
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CoreArithmeticNs1142
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs216

theorem matrix_linear_prop_of_matrix_lem (h_step_hyp_18070 : ZmodStruct2) (h_step_hyp_22340 : ZmodStruct38) (h_step_hyp_34088 : ConvexMeasureStruct108) (hCA : CoreArithmeticNs3096)
    {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n)
    (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (h_le_hyp_2840 : 2 * k + 8 ≤ S.pmin)
    (hint : IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)))
    (h_step_hyp_26864 : ∀ (g : SchemesCurvesNs400) E, IsZmodZmodExistsPred4 ((P : ℕ) ^ n) (convexMeasureDef_90 g Z) E p →
        dist (A.primeDef_126 P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (h_step_hyp_26672 : dist (A.primeDef_126 P (F.convex_measure_eq_lem_120 s)) (primeDef_4 (K := AlgebraicClosure (ZMod P)) P
        (fun v => zmodZmodDef_250 (N v : ZMod P))
        (fun v => A.primeDef_126 P (F.E.z v)) (zmodZmodDef_250 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : IsZmodZmodExistsPred4 ((P : ℕ) ^ n) Z E (p - π')) :
    let artinGaloisDef_162 := Function.update E α fun ω =>
        (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := norm_integral_eq_of_measurable_lem (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := mass_2 n S.κ (fun j => a (α, j)) - mass_2 n S.κ (fun j => a (γ, j)) + S.val_fld_3810 k
        (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ tensorLiouvilleDef_126 (A.primeDef_126 P (F.convex_measure_eq_lem_120 s)) (S.ζ P artinGaloisDef_162 a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.primeDef_126 P (F.convex_measure_eq_lem_120 s)) (S.ζ P artinGaloisDef_162 a) ≤ δ / k + √(2 * μ / k) ∧
      norm_integral_eq_of_measurable_lem (A.primeDef_126 P (F.convex_measure_eq_lem_120 s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.primeDef_126 P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := h_step_hyp_18070 ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ
        (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := h_step_hyp_22340 ((P : ℕ) ^ n) _ (convexMeasureDef_90 (F.g v) Z) _ (p - π') π' h1 (h_step_hyp_34088 _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := h_step_hyp_26864 (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.convexMeasureDef_462 v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.val_fld_3810 k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.primeDef_126 P (F.E.z v)) (A.primeDef_126 P (F.convex_measure_eq_lem_120 s))
    (S.convex_measure_prop_lem_1608 P hP) (S.IsCoreArithmeticLtPred24 P hP α γ a k hαγ hint h_le_hyp_2840) hn hαγ hk hE.1 hinj hnd hu h_step_hyp_26672

theorem zmod_prop_of_prime_lem_16 (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩

theorem core_arithmetic_eq_lem_21060 : IsCoreArithmeticEqPred994 := by
  intro hV hW hR _ _ _ _ hCA h_step_hyp_53930
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_22340, -, -, h_step_hyp_18070, h_step_hyp_62726, -,
      h_step_hyp_34088, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, h_step_hyp_57938, -, h_step_hyp_18134, -⟩ := hW
  obtain ⟨-, -, -, -, -, h_step_hyp_11042, -, -, -, h_step_hyp_7602, -, -, h_step_hyp_27718, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ h_step_hyp_52250 _ hrep hint hk matrix_linear_eq_lem_7668 h_step_hyp_2238 hT
  obtain ⟨h_le_hyp_2840, h_le_hyp_338⟩ := matrix_linear_eq_lem_7668
  intro δ μ m'
  have h1 := h_step_hyp_27718 S Z (fun P E => S.ζ P E a) y e p m hrep (h_step_hyp_7602 S a).1 h_step_hyp_52250
  have h2 := h_step_hyp_53930 F S s T h_step_hyp_2238 h_le_hyp_338 hT
  obtain ⟨B, hB, h_step_hyp_58940⟩ := h_step_hyp_57938 S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP h_le_hyp_15198 E' h_exp_le_hyp_114 => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨h_step_hyp_26864, hnd, hinj, -, h_step_hyp_26672⟩ := h_step_hyp_58940 P hP h_le_hyp_15198
    obtain ⟨E, hE, rfl⟩ := h_step_hyp_62726 _ Z E' (p - π') α γ s.2 s.1 hαγ
        (zmod_prop_of_prime_lem_16 P n s.2 hnd) h_exp_le_hyp_114
    have hc := matrix_linear_prop_of_matrix_lem h_step_hyp_18070 h_step_hyp_22340 h_step_hyp_34088 hCA F S s a e p P hP hn hαγ hk h_le_hyp_2840 hint h_step_hyp_26864 hnd hinj
        h_step_hyp_26672 E hE
    dsimp only at hc
    show dist (A.primeDef_126 P ((k : ℝ≥0)⁻¹ • F.convex_measure_eq_lem_120 s)) _ ≤ _
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨h_step_hyp_26864, hnd, hinj, -, h_step_hyp_26672⟩, E, hE⟩ :=
      h_step_hyp_18134 S _ _ (h_step_hyp_57938 S _ _ _ _ ⟨B, hB', h_step_hyp_58940⟩ hF) hcard
    have hc := matrix_linear_prop_of_matrix_lem h_step_hyp_18070 h_step_hyp_22340 h_step_hyp_34088 hCA F S s a e p P hP hn hαγ hk h_le_hyp_2840 hint h_step_hyp_26864 hnd hinj
        h_step_hyp_26672 E hE
    dsimp only at hc
    obtain ⟨c1, -, matrix_linear_eq_lem_12938⟩ := hc
    have h_step_hyp_53932 := (h_step_hyp_18070 _ Z E (p - π') α γ s.2 s.1 hE hαγ (zmod_prop_of_prime_lem_16 P n s.2 hnd)).1
    obtain ⟨artinGaloisDef_162, h_step_hyp_47148⟩ : ∃ artinGaloisDef_162, artinGaloisDef_162 = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← h_step_hyp_47148] at h_step_hyp_53932 c1
    have hr : norm_integral_eq_of_measurable_lem (S.ζ P E a) = tac_step_4 S a 0 := (h_step_hyp_11042 S P E a a hP hE.1).2.1
    have hrs := (h_step_hyp_11042 S P _ a a hP h_step_hyp_53932).2.1
    have h_eq_hyp_8354 := (S.convex_measure_prop_lem_1608 P hP).mean _ a h_step_hyp_53932
    have hip := FilteredRingGrading.convex_measure_eq_lem_3122 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.primeDef_126 P (F.convex_measure_eq_lem_120 s))
        (S.ζ P artinGaloisDef_162 a)
    rw [h_eq_hyp_8354, mul_zero, sub_zero] at hip
    have e2 : norm_integral_eq_of_measurable_lem (A.primeDef_126 P (F.convex_measure_eq_lem_120 s)).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 s).matrix_linear_eq_lem_3254 := by
      rw [← MatrixLinearNs370.Lift.core_arithmetic_eq_zero_lem_838, MatrixLinearNs110.convex_measure_eq_lem_3584]
    rw [hr] at c1 matrix_linear_eq_lem_12938
    refine ⟨c1.trans ?_, (FilteredRingGrading.matrix_linear_le_lem_668 (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((abs_le_lem_606 _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (FilteredRingGrading.matrix_linear_le_lem_668 (L := (A.res P).M.Sub Unit) (A.res P).mass _)
          (convex_measure_eq_zero_lem_728 _)
    · rw [← MatrixLinearNs110.convex_measure_eq_lem_3584 P (F.convex_measure_eq_lem_120 s)]
      exact matrix_linear_eq_lem_12938

end Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CoreArithmeticNs1142
