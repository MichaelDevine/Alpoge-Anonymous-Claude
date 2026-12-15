import Proofs.SchemesCurves.TorusFourierNs22CoreArithmeticNe
import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticNs3030
import Proofs.CoreArithmetic.CoreArithmeticNs2522DiscrFinrankLePart2
import Proofs.MatrixLinear.CoreArithmeticNs2522FinrankLe108Part2
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExistsPart2
import Proofs.ArtinGalois.AbelianHeightsNs338SumExists298

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

open Matrix NumberField Module

theorem combinatorics_graph_eq_of_matrix_lem_60 {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : CoreArithmeticNs3030 Ω Ω 1 :=
  ⟨1, le_rfl, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
    ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

theorem AbelianHeightsNs294.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : AbelianHeightsNs294 H Ω) (le : H ≤ H') :
    AbelianHeightsNs294 H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open Matrix Module NumberField

theorem abelian_heights_exists_of_discr_finrank_lem {K L : artinGaloisDef_1604} [NumberField K] [NumberField L] {e ε g D n}
    (Y : MatrixLinearStruct148 K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : primeDef_158 L, IsArtinGaloisPropPred146 Y.Φ (core_arithmetic_prop_of_inj_lem le γ) 32) (hL : finrank ℚ L ≤ n ∧
      (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (polynomial_rings_eq_zero_of_inj_lem_4 : ∀ (w : Place L) (E : SchemesCurvesPointsNs4 w) (γ : primeDef_158 L), n < E.p →
      IsPrimePropPred8 E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      IsArtinGaloisPropPred146 Y.Φ (core_arithmetic_prop_of_inj_lem le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) →
        Prop} (hP : IsDiscrFinrankLePred D n P) :
    ∃ Λ, P Λ ∧ IsPolynomialRingsIffPred28 Λ (matrixMatrixDef_12 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ :=
    AbelianHeightsNs338.inj_exists_lem_6 (Φ := Y.Φ.comp (core_arithmetic_prop_of_inj_lem le)) Y.finrankDef_12 fun γ a _ o => by
    obtain ⟨c, q⟩ := ArtinGaloisNs1422.schemes_curves_eq_lem_700 Y (fix γ) o
    obtain ⟨s, -, hs⟩ := AbelianHeightsNs338.schemes_curves_ne_zero_lem_38 Y.finrankDef_12 a
    refine ⟨c, fun c0 =>
      (AbelianHeightsNs338.schemes_curves_prop_lem_1386 Y.finrankDef_12).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b =>
        ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : schemesCurvesDef_874 B = g :=
    (b₁.finrank_eq_lem_102 (AbelianHeightsNs338.schemes_curves_prop_lem_1386 Y.finrankDef_12)).trans (by simp)
  obtain ⟨a⟩ := schemes_curves_eq_lem_2508 L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L artinGaloisDef_782))
  obtain ⟨T, hT⟩ := b₁.schemes_curves_eq_lem_3046 (AbelianHeightsNs338.schemes_curves_prop_lem_1386 Y.finrankDef_12) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F,
    h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : SchemesCurvesPointsNs4 w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.artin_galois_iff_lem_444 _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p :=
      (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.artin_galois_iff_lem_444 _).1 ((SchemesCurvesPointsNs4.artin_galois_iff_lem_444 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ :=
      b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _),
      y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (polynomial_rings_eq_zero_of_inj_lem_4 w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by
    simp [fromCols_mulVec, matrixDef_640]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, matrixDef_640]; rfl) o⟩⟩

theorem abelian_heights_exists_of_discr_finrank_lem_2 (b n : ℕ) : IsDiscrFinrankLePred b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ,
    MatrixLinearNs2824 Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c →
      ∃ (L : artinGaloisDef_1604) (_ : NumberField L) (z : WittSubspaceNs800 (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ ArtinGaloisNs2628.IsFinrankNeZeroPred c ∧
        Real.log |(discr L : ℝ)| ≤ (ArtinGaloisNs2628.towerConst (ArtinGaloisNs2628.IsFinrankNeZeroPred c) *
          (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, IsDiscrFinrankLePred (coreArithmeticDef_1242 b) (IsDiscrFinrankMatrixExistsPred8 b n) P →
      ∃ Λ', P Λ' ∧ IsPolynomialRingsIffPred28 Λ' (matrixMatrixDef_12 (matrixMatrixDef_58 Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : artinGaloisDef_782 →+* ℂ, e.comp (algebraMap K artinGaloisDef_782) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K artinGaloisDef_782 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨_, _, X, π, k⟩ :=
    AbelianHeightsNs338.schemes_curves_exists_lem_258 (g := schemesCurvesDef_674 A) (AbelianHeightsNs338.matrixDef_248 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_le_hyp_1426, h_le_hyp_2404, h_step_hyp_12990⟩ :=
    AbelianHeightsNs338.matrix_iff_lem_132 (n := Fin (8 * schemesCurvesDef_674 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ :=
    AbelianHeightsNs338.artin_galois_prop_of_matrix_lem_24 k z.sg z₂ z₃ h_le_hyp_2404 h_le_hyp_1426 h_step_hyp_12990 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker :=
    (schemes_curves_eq_lem_3990 K (AbelianHeightsNs338.matrixDef_248 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have card_le_of_mvpoly_poly_lem_20 : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have artin_galois_mem_lem_156 : Q * N = 1 := matrix_linear_eq_of_matrix_lem_1436 (Λ := u.ker) card_le_of_mvpoly_poly_lem_20 fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, artin_galois_mem_lem_156, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ h_dvd_hyp_98 hc hM => ?_, fun P hP =>
      ?_⟩
  · obtain ⟨S, out, size⟩ := coprime_exists_of_sum_lem K n
    obtain ⟨L, _, y, e, deg, matrix_linear_eq_lem_10600⟩ :=
      core_arithmetic_prop_of_finrank_matrix_lem_4 (hb.trans hc) (hA.trans hc) M₀ hM h_dvd_hyp_98
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by
        omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, matrix_linear_eq_lem_10600.trans (discr_abs_le_of_finrank_lem_2 hK size).2⟩
  obtain ⟨φ', z', mvpoly_poly_le_of_submodule_lem⟩ := core_arithmetic_prop_of_matrix_lem_16 z
  have matrix_linear_le_lem_796 : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, wittSubspaceDef_304, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, logDef_28, h_step_hyp_52016⟩ := ArtinGaloisNs2628.artin_galois_mem_of_finrank_lem (K := K) (by norm_num) matrix_linear_le_lem_796
  have h_dvd_hyp_98 : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := schemes_curves_finite_lem_40 matrix_eq_lem_1900
    (AbelianHeightsNs338.matrixDef_248 A) h_dvd_hyp_98
  obtain ⟨K₂, _, le₂, logDef_44, h_step_hyp_42250⟩ := ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (primeDef_158 K) (SchemesCurvesStruct92 (AbelianHeightsNs338.matrixDef_248 A))).comp
      (core_arithmetic_prop_of_inj_lem le₁)) fin
    ((matrix_eq_lem_1900 _ (AbelianHeightsNs338.matrixDef_248 A) _ h_dvd_hyp_98).2.le.trans
      (Nat.pow_le_pow_right h_dvd_hyp_98.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((schemes_curves_mem_lem_170 fin).imp fun S k γ => k (core_arithmetic_prop_of_inj_lem le₁ γ))
  obtain ⟨Y, h_step_hyp_61992, hY⟩ := prime_eq_zero_lem_62 z' (le₁.trans le₂) fun γ =>
    mvpoly_poly_le_of_submodule_lem _ (z₁ _ ⟨(h_step_hyp_42250 (core_arithmetic_prop_of_inj_lem le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, h_step_hyp_32924, h_step_hyp_62380, h_le_hyp_4024⟩ :=
    ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem Y.Φ (ncard_abs_eq_zero_lem_22 h32).1
    ((ncard_abs_eq_zero_lem_22 h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.IsIntegralExistsPred.cont _ h32)
  have deg : finrank ℚ L ≤ coreArithmeticDef_1242 b := (h_step_hyp_62380.trans (Nat.mul_le_mul_left _ (logDef_44.trans
    (Nat.mul_le_mul_left _ (logDef_28.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 32 * b + 2 ≤ coreArithmeticDef_1242 b := le_add_self
  have IsMatrixMatrixExistsPred12 {w : Place K} (E : SchemesCurvesPointsNs4 w) (lt : n < E.p) {γ : primeDef_158 K}
    (h : IsPrimePropPred8 E.e 1 γ.1) (a : ℕ) (R : SchemesCurvesStruct92 (AbelianHeightsNs338.matrixDef_248 A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R :=
        good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.artin_galois_iff_lem_444 _).1 d))
  obtain ⟨S, s₁, s₂⟩ := coprime_exists_of_sum_lem K n
  have matrix_linear_eq_lem_10600 := ideal_norm_ideal_le_of_finrank_lem_4 deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : SchemesCurvesPointsNs4 w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j :=
      fun c => hf ((E.artin_galois_iff_lem_444 _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := h_step_hyp_52016 γ (artin_galois_eq_lem_566 E (fun d =>
      odd 4 (Int.natCast_dvd_natCast.1 ((E.artin_galois_iff_lem_444 _).1 d))) h matrix_linear_le_lem_796)
    have h₂ := (h_step_hyp_42250 ⟨γ.1, h₁⟩).2 fun R => IsMatrixMatrixExistsPred12 E (s₁ w hw F) h _ R (odd 3)
    exact (h_le_hyp_4024 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (IsMatrixMatrixExistsPred12 E (s₁ w hw F) h) _ (odd 5))
  exact h_step_hyp_61992 ▸ abelian_heights_exists_of_discr_finrank_lem Y h_step_hyp_32924 (fun γ => (h_le_hyp_4024 (core_arithmetic_prop_of_inj_lem h_step_hyp_32924 γ)).1 γ.2)
    ⟨le_add_right (le_add_right deg),
    le_add_left (core_arithmetic_le_of_log_abs_lem_4 hK s₂ matrix_linear_eq_lem_10600)⟩ (le_trans (by omega) matrix_linear_mem_of_mvpoly_poly_lem_134) deg (fun w E γ lt h =>
      hY (core_arithmetic_prop_of_inj_lem h_step_hyp_32924 γ) _ E.prime.out
        (IsMatrixMatrixExistsPred12 (w := Place.primeSpectrumIdealDef_10 (E.e.comp (algebraMap K artinGaloisDef_782))) ⟨E.p, E.e, fun _ =>
        Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module

theorem discr_finrank_matrix_iff_lem {a n b M : ℕ} (hM : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    IsDiscrFinrankLePred a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g →
      ℂ)),
      ComplexAnalyticNs12 W → (∀ z, z ∈ matrixMatrixDef_12 W ↔ T z ∈ Λ) →
        ∃ (L : artinGaloisDef_1604) (_ : NumberField L) (z : WittSubspaceNs800 g M L), z.Ω = W ∧
        finrank ℚ L ≤ ArtinGaloisNs2628.IsFinrankNeZeroPred b ∧
          Real.log |(discr L : ℝ)| ≤ (ArtinGaloisNs2628.towerConst (ArtinGaloisNs2628.IsFinrankNeZeroPred b) *
            (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW polynomial_rings_ne_zero_of_matrix_abs_lem
  obtain ⟨S, out, size⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ :=
    AbelianHeightsNs338.schemes_curves_prop_of_matrix_lem_4 (A := AbelianHeightsNs338.matrixDef_248 A) (g := schemesCurvesDef_674 A)
    (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((polynomial_rings_ne_zero_of_matrix_abs_lem z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (polynomial_rings_ne_zero_of_matrix_abs_lem _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, matrix_linear_eq_lem_10600⟩ :=
    core_arithmetic_prop_of_finrank_matrix_lem_4 (ha.trans hn) (hA.trans hn) hM hb h_dvd_hyp_98
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (k.artin_galois_eq_lem_5934 one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.artin_galois_eq_lem_5018 one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, matrix_linear_eq_lem_10600.trans (discr_abs_le_of_finrank_lem_2 hK size).2⟩

theorem CoreArithmeticNs1016.log_height_le_of_discr_finrank_lem {g M c D Y : ℕ} {C : ℕ → ℕ} (h : CoreArithmeticNs1016 g M C) {L : artinGaloisDef_1604}
    [NumberField L]
    (z : WittSubspaceNs800 g M L) (hc : C (finrank ℚ L) ≤ c) (matrix_linear_eq_lem_10600 : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

end CoreArithmeticNs2522

end
