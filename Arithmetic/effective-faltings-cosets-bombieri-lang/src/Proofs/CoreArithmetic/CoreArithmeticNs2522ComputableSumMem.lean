import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct552Part2
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinear1114Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixExists182Part2
import Proofs.SchemesCurves.CoreArithmeticNs2522MatrixMatrix74
import Proofs.MatrixLinear.CoreArithmeticNs2522Diff12

section

open ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522

open Finset CombinatoricsGraphNs334

private theorem computable_sum_mem_lem_12 {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g =>
    ((List.range (t + 1)).map (f g)).sum).sum from
    LinearRecurrenceNatNs4.computable_eq_lem_356 (LinearRecurrenceNatNs4.computable_eq_lem_338 (by
      fun_prop) (LinearRecurrenceNatNs4.computable_eq_lem_356 (LinearRecurrenceNatNs4.computable_eq_lem_338 (by
        fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computable_prop_lem_16 (he : Computable e) (hC : Computable₂ C) :
    Computable (sumDef_604 e) ∧ Computable (sumDef_68 e C) := by
  obtain ⟨N, hN, coreArithmeticDef_782⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * coreArithmeticDef_1530 x.1 :=
    ⟨_, by unfold coreArithmeticDef_1530; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, core_arithmetic_exists_lem_920⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = coreArithmeticDef_2762 x.1 x.2 (N x) :=
    ⟨_, by unfold coreArithmeticDef_2762; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = artinGaloisDef_554 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold artinGaloisDef_554 wittSubspaceDef_174; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, sum_eq_lem_1098⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = coreArithmeticDef_2118 (n x) :=
    ⟨_, by unfold coreArithmeticDef_2118; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, artin_galois_le_lem_2990⟩ :
    ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = coreArithmeticDef_2918 e (n x) (s x * d x + 1) :=
    ⟨_, (WittSubspaceNs1178.computable_eq_lem_1238 he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, norm_sum_le_lem_4⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      LinearRecurrenceNatNs4.computable_eq_lem_356 (LinearRecurrenceNatNs4.computable_eq_lem_338
        (LinearRecurrenceNatNs4.computable_eq_lem_790 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, primeSpectrumIdealPrimeSpectrumDef_10⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = coreArithmeticDef_538 x.1 (N x) :=
    ⟨_, Computable₂.comp (f := coreArithmeticDef_538) (computable_eq_lem_1332.comp computable_eq_lem_1238) .fst hN,
      fun _ => rfl⟩
  refine ⟨LinearRecurrenceNatNs4.computable_eq_lem_1212 (.const 2) (LinearRecurrenceNatNs4.computable_eq_lem_1208
    (computable_sum_mem_lem_12 ?_)), computable_sum_mem_lem_12 ?_⟩
  · simp only [← coreArithmeticDef_782, ← core_arithmetic_exists_lem_920, ← en, artinGaloisDef_1532, ← sum_eq_lem_1098, ← artin_galois_le_lem_2990]
    fun_prop
  · simp only [← coreArithmeticDef_782, ← core_arithmetic_exists_lem_920, ← en, artinGaloisDef_1114, coreArithmeticDef_418, ← sum_eq_lem_1098, ← artin_galois_le_lem_2990, ← norm_sum_le_lem_4, ← primeSpectrumIdealPrimeSpectrumDef_10]
    fun_prop

attribute [local irreducible] Computable sumDef_604 sumDef_68 in
theorem computable_eq_lem_1312 (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (torsionBound e C) := by
  obtain ⟨hr, hB⟩ := computable_prop_lem_16 he hC
  have hz : Computable coreArithmeticDef_1506 := by
    unfold coreArithmeticDef_1506 wittSubspaceDef_174
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := LinearRecurrenceNatNs4.computable_eq_lem_1032 .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := LinearRecurrenceNatNs4.computable_eq_lem_1048 .fst k
  have a := LinearRecurrenceNatNs4.computable_eq_lem_1208 (hz.comp (LinearRecurrenceNatNs4.computable_eq_lem_1048 t
    (hr.comp t)))
  have p := LinearRecurrenceNatNs4.computable_eq_lem_512 (LinearRecurrenceNatNs4.computable_eq_lem_1212 a k) .fst
  have step : Computable fun G => ((sum_exists_lem_172 e C G)^[G + 1] (1, 1)).2 :=
    LinearRecurrenceNatNs4.computable_eq_lem_90 (LinearRecurrenceNatNs4.computable_eq_lem_1300 (h := sum_exists_lem_172 e C)
    ((LinearRecurrenceNatNs4.computable_eq_lem_1212 (LinearRecurrenceNatNs4.computable_eq_lem_1212 k k) a).pair
      (LinearRecurrenceNatNs4.computable_eq_lem_1212 (LinearRecurrenceNatNs4.computable_eq_lem_90 .snd)
      (LinearRecurrenceNatNs4.computable_eq_lem_1048 (LinearRecurrenceNatNs4.computable_eq_lem_1048 (hB.comp t)
      (LinearRecurrenceNatNs4.computable_eq_lem_1212 p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * coreArithmeticDef_2448 (x.1 + x.2)) (by
    unfold coreArithmeticDef_2448; fun_prop)

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Module

theorem ncard_abs_exists_of_finrank_lem {t : ℕ} {K : schemesCurvesDef_174} [NumberField K] (A : SchemesCurvesStruct128 K)
    (ht : schemesCurvesDef_674 A + finrank ℚ K ≤ t) :
      ∃ (Γ : _) (X : PolynomialRingsNs1366 (8 * schemesCurvesDef_674 A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ coreArithmeticDef_2448 t ∧
        {P : SchemesCurvesStruct194 A | IsOfFinAddOrder P ∧ ∀ s : primeDef_36 K,
          s • P = P}.encard ≤ X.finrank_abs_zmod_ne_zero_lem.encard := by
  have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨_, _, X, π, k⟩ :=
    AbelianHeightsNs338.schemes_curves_exists_lem_258 (g := schemesCurvesDef_674 A) (AbelianHeightsNs338.matrixDef_248 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := matrix_exists_lem_182 (n := Fin (8 * schemesCurvesDef_674 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, logDef_28, -⟩ :=
    ArtinGaloisNs2628.artin_galois_mem_of_finrank_lem (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, wittSubspaceDef_304, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_dvd_hyp_98 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := schemes_curves_finite_lem_40 matrix_eq_lem_1900
    (AbelianHeightsNs338.matrixDef_248 A) h_dvd_hyp_98
  obtain ⟨L, _, le₂, logDef_44, fix⟩ := ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (primeDef_158 K) (SchemesCurvesStruct92 (AbelianHeightsNs338.matrixDef_248 A))).comp
      (core_arithmetic_prop_of_inj_lem le₁)) fin
    ((matrix_eq_lem_1900 _ (AbelianHeightsNs338.matrixDef_248 A) _ h_dvd_hyp_98).2.le.trans
      (Nat.pow_le_pow_right h_dvd_hyp_98.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((schemes_curves_mem_lem_170 fin).imp fun S k γ => k (core_arithmetic_prop_of_inj_lem le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.convexMeasureDef_26 (le₁.trans le₂) fun γ => lift _ ⟨(fix (core_arithmetic_prop_of_inj_lem le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, polynomial_rings_ne_zero_of_matrix_abs_lem, IsConvexMeasureExistsPred82⟩ := core_arithmetic_mem_lem_254 Y
  choose! a ha using k.combinatorics_graph_eq_lem_462
  refine ⟨_, Z, finrank_ne_zero_lem_16.1, finrank_ne_zero_lem_16.2.trans (logDef_44.trans (Nat.mul_le_mul_left _ (logDef_28.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => IsConvexMeasureExistsPred82 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, polynomial_rings_ne_zero_of_matrix_abs_lem, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end CoreArithmeticNs2522

end

namespace CoreArithmeticNs2522

open Finset CombinatoricsGraphNs334

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def IsCoreArithmeticEqPred1888 : Prop :=
  ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C → ∀ g d, SchemesCurvesNs338 g d (torsionBound e C g d)

end CoreArithmeticNs2522

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

theorem PolynomialRingsNs1366.core_arithmetic_exists_lem_442 {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)}
    (X : PolynomialRingsNs1366 g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.ArtinGaloisNs3030 r) :
    ∃ p, X.MatrixStruct114 p (coreArithmeticDef_1506 t).factorial ∧
      ∀ y ∈ X.finrank_abs_zmod_ne_zero_lem, ∃ a, (coreArithmeticDef_1506 t).factorial • y = (p a : WittSubspaceStruct296 (Fin g)) := by
  unfold coreArithmeticDef_1506
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.matrixLinearDef_1112 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.matrixLinearDef_1112 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.matrixLinearDef_1112 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := matrix_linear_ne_zero_lem_124 g (2 * (r * k)) X.Ω H
    {G | AbelianHeightsNs520 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.absDef_314
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y =>
      ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ :=
          ((X.matrix_linear_iff_lem_10 hF).tensorLiouvilleDef_6 r₀).deriv_exists_of_mvpoly_poly_lem_14 X.absDef_314 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha =>
          mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show wittSubspaceDef_174 g (2 * (r * k)) ^ 2 ≤
      wittSubspaceDef_174 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold wittSubspaceDef_174
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (wittSubspaceDef_174 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (wittSubspaceDef_174 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.matrixLinearDef_1618) : a ∈ X.coreArithmeticDef_690 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.coreArithmeticDef_690 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.coreArithmeticDef_690 (r ^ 2)) :
    ∃ l, (c : ℝ) • (wittSubspaceDef_998 a - e (wittSubspaceDef_998 a)) = (k : ℝ) • wittSubspaceDef_170 l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.matrix_linear_iff_lem_344.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, core_arithmetic_eq_zero_lem_986, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := matrix_linear_eq_zero_of_submodule_lem_10 (e := e) fun l => by
    obtain ⟨a, ha⟩ := complex_analytic_exists_lem_112 (core_arithmetic_prop_lem_2208 l)
    obtain ⟨l', hl'⟩ :=
      index (period (X.exponent a (complex_analytic_iff_lem_10.2 ⟨l, ha⟩)))
    rw [show wittSubspaceDef_998 (k • a) = k • wittSubspaceDef_998 a from map_nsmul matrixLinearDef_536 k a, ha,
      ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_zero_lem_986,
      ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.coreArithmeticDef_690 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := complex_analytic_exists_lem_112 (core_arithmetic_prop_lem_2208 l)
    convert X.exponent b (complex_analytic_iff_lem_10.2 ⟨l, hb⟩) using 1
    refine inj_eq_lem_38 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul matrixLinearDef_536 c _).trans (((congrArg _ (map_sub matrixLinearDef_536 _ _)).trans hl).trans
      (map_nsmul matrixLinearDef_536 k b).symm)
  replace range (a) : p a ∈ X.coreArithmeticDef_690 (r ^ 2) := by
    rw [← X.matrix_linear_iff_lem_344, ← mem, hp, ← map_smul]
    exact range _
  have core_arithmetic_eq_lem_15624 (a b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_82 (wittSubspaceDef_998 a) (wittSubspaceDef_998 b) = wittSubspaceDef_194 a b := by
      simp [wittSubspaceDef_82, wittSubspaceDef_194, wittSubspaceDef_998, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by
    rw [hp, hA], fun a b => ?_, fun a => inj_eq_lem_38 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← core_arithmetic_eq_lem_15624, ← core_arithmetic_eq_lem_15624, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => matrix_linear_ne_zero_lem_384 X.absDef_314 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b,
      .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2
      (index (X.matrix_linear_mem_lem_2730 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end CoreArithmeticNs2522

end
