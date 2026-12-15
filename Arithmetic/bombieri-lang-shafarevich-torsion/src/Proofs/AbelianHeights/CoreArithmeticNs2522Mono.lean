import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs3030
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticMatrix
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart9
import Proofs.CoreArithmetic.CoreArithmeticNs2522CardEq10
import Proofs.CoreArithmetic.CoreArithmeticNs2522MonoPart4
import Proofs.CoreArithmetic.CoreArithmeticNs2522WittPrime

namespace CoreArithmeticNs2522

theorem AbelianHeightsNs294.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : AbelianHeightsNs294 H Ω) (le : H ≤ H') : AbelianHeightsNs294 H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open ArtinGaloisNs2628 ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 NumberField

theorem abelian_heights_exists_of_discr_finrank_lem {K L : AlgClosureLoc10} [NumberField K] [NumberField L] {e ε g D n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : CoreArithmeticNs92 L, core_arithmetic_prop_lem_394 Y.Φ (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (polynomial_rings_eq_zero_of_inj_lem_4 : ∀ (w : ArtinGaloisNs2550 L) (E : CoreArithmeticNs40 w) (γ : CoreArithmeticNs92 L), n < E.p → IsNormAbsPrimeLePred E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      core_arithmetic_prop_lem_394 Y.Φ (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : IsDiscrFinrankLePred D n P) :
    ∃ Λ, P Λ ∧ IsPolynomialRingsIffPred28 Λ (matrixMatrixDef_12 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ := CoreArithmeticNs896.witt_subspace_exists_lem_108 (Φ := Y.Φ.comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le)) Y.finrankDef_12 fun γ a _ o => by
    obtain ⟨c, q⟩ := CoreArithmeticNs2796.core_arithmetic_eq_lem_2910 Y (fix γ) o
    obtain ⟨s, -, hs⟩ := CoreArithmeticNs896.witt_subspace_eq_of_matrix_lem_138 Y.finrankDef_12 a
    refine ⟨c, fun c0 => (CoreArithmeticNs896.tor Y.finrankDef_12).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b => ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : SchemesCurvesNs36.dim B = g := (b₁.dim (CoreArithmeticNs896.tor Y.finrankDef_12)).trans (by simp)
  obtain ⟨a⟩ := schemes_curves_eq_lem_2772 L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L AlgebraicNumbers))
  obtain ⟨T, hT⟩ := b₁.exp (CoreArithmeticNs896.tor Y.finrankDef_12) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : CoreArithmeticNs40 w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.val_iff_lem_74 _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p := (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.val_iff_lem_74 _).1 ((CoreArithmeticNs40.val_iff_lem_74 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ := b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _), y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (polynomial_rings_eq_zero_of_inj_lem_4 w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by simp [fromCols_mulVec, CoreArithmeticNs1168.K.convex_measure_exists_lem_240]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, CoreArithmeticNs1168.K.convex_measure_exists_lem_240]; rfl) o⟩⟩

def IsDiscrFinrankMatrixExistsPred8 (b n : ℕ) : ℕ := coreArithmeticDef_1242 b + n + 3 ^ (towerConst (coreArithmeticDef_1242 b) * (n * n.factorial + n + 1))

theorem abelian_heights_exists_of_discr_finrank_lem_2 (b n : ℕ) : IsDiscrFinrankLePred b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, MatrixLinearNs2824 Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c → ∃ (L : AlgClosureLoc10) (_ : NumberField L) (z : WittSubspaceNs800 (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ IsFinrankNeZeroPred c ∧
        Real.log |(discr L : ℝ)| ≤ (towerConst (IsFinrankNeZeroPred c) * (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, IsDiscrFinrankLePred (coreArithmeticDef_1242 b) (IsDiscrFinrankMatrixExistsPred8 b n) P →
      ∃ Λ', P Λ' ∧ IsPolynomialRingsIffPred28 Λ' (matrixMatrixDef_12 (matrixMatrixDef_58 Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨_, _, X, π, k⟩ := schemes_curves_exists_lem_18 (g := SchemesCurvesGaloisNs4.dim A) (IsNormLePred22 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_le_hyp_1426, h_le_hyp_2404, h_step_hyp_12990⟩ := factor_zeros_in_closed_ball (n := Fin (8 * SchemesCurvesGaloisNs4.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ := artin_galois_prop_of_matrix_lem_14 k z.sg z₂ z₃ h_le_hyp_2404 h_le_hyp_1426 h_step_hyp_12990 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker := (schemes_curves_eq_lem_1756 K (IsNormLePred22 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have card_le_of_mvpoly_poly_lem_20 : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have artin_galois_mem_lem_156 : Q * N = 1 := matrix_linear_eq_of_matrix_lem_1436 (Λ := u.ker) card_le_of_mvpoly_poly_lem_20 fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, artin_galois_mem_lem_156, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ h_dvd_hyp_98 hc hM => ?_, fun P hP => ?_⟩
  · obtain ⟨S, out, size⟩ := coprime_exists_of_sum_lem K n
    obtain ⟨L, _, y, e, deg, matrix_linear_eq_lem_10600⟩ := core_arithmetic_prop_of_finrank_matrix_lem (hb.trans hc) (hA.trans hc) M₀ hM h_dvd_hyp_98
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, matrix_linear_eq_lem_10600.trans (discr_abs_le_of_finrank_lem_2 hK size).2⟩
  obtain ⟨φ', z', mvpoly_poly_le_of_submodule_lem⟩ := core_arithmetic_prop_of_matrix_lem_16 z
  have matrix_linear_le_lem_796 : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, logDef_28, h_step_hyp_52016⟩ := artin_galois_mem_of_finrank_lem (K := K) (by norm_num) matrix_linear_le_lem_796
  have h_dvd_hyp_98 : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 (IsNormLePred22 A) h_dvd_hyp_98
  obtain ⟨K₂, _, le₂, logDef_44, h_step_hyp_42250⟩ := artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A))).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁)) fin
    ((PolynomialRingsNs410.sumDef_10 _ (IsNormLePred22 A) _ h_dvd_hyp_98).2.le.trans (Nat.pow_le_pow_right h_dvd_hyp_98.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin).imp fun S k γ => k (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁ γ))
  obtain ⟨Y, h_step_hyp_61992, hY⟩ := abelian_heights_exists_lem_34 z' (le₁.trans le₂) fun γ =>
    mvpoly_poly_le_of_submodule_lem _ (z₁ _ ⟨(h_step_hyp_42250 (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, h_step_hyp_32924, h_step_hyp_62380, h_le_hyp_4024⟩ := artin_galois_iff_of_finrank_ncard_lem Y.Φ (ncard_abs_eq_zero_lem_18 h32).1 ((ncard_abs_eq_zero_lem_18 h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.IsIntegralExistsPred.cont _ h32)
  have deg : finrank ℚ L ≤ coreArithmeticDef_1242 b := (h_step_hyp_62380.trans (Nat.mul_le_mul_left _ (logDef_44.trans
    (Nat.mul_le_mul_left _ (logDef_28.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 32 * b + 2 ≤ coreArithmeticDef_1242 b := le_add_self
  have IsMatrixMatrixExistsPred12 {w : ArtinGaloisNs2550 K} (E : CoreArithmeticNs40 w) (lt : n < E.p) {γ : CoreArithmeticNs92 K} (h : IsNormAbsPrimeLePred E.e 1 γ.1) (a : ℕ) (R : SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R := good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.val_iff_lem_74 _).1 d))
  obtain ⟨S, s₁, s₂⟩ := coprime_exists_of_sum_lem K n
  have matrix_linear_eq_lem_10600 := ideal_norm_ideal_le_of_finrank_lem_2 deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : CoreArithmeticNs40 w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j := fun c => hf ((E.val_iff_lem_74 _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := h_step_hyp_52016 γ (EuclideanPlaneR2.core_arithmetic_eq_lem_6888 E (fun d => odd 4 (Int.natCast_dvd_natCast.1 ((E.val_iff_lem_74 _).1 d))) h matrix_linear_le_lem_796)
    have h₂ := (h_step_hyp_42250 ⟨γ.1, h₁⟩).2 fun R => IsMatrixMatrixExistsPred12 E (s₁ w hw F) h _ R (odd 3)
    exact (h_le_hyp_4024 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (IsMatrixMatrixExistsPred12 E (s₁ w hw F) h) _ (odd 5))
  exact h_step_hyp_61992 ▸ abelian_heights_exists_of_discr_finrank_lem Y h_step_hyp_32924 (fun γ => (h_le_hyp_4024 (ArtinGaloisNs790.tensor_liouville_le_lem_2 h_step_hyp_32924 γ)).1 γ.2) ⟨le_add_right (le_add_right deg),
    le_add_left (core_arithmetic_le_of_log_abs_lem_4 hK s₂ matrix_linear_eq_lem_10600)⟩ (le_trans (by omega) matrix_linear_mem_of_mvpoly_poly_lem_134) deg (fun w E γ lt h =>
      hY (ArtinGaloisNs790.tensor_liouville_le_lem_2 h_step_hyp_32924 γ) _ E.prime.out (IsMatrixMatrixExistsPred12 (w := ArtinGaloisNs2322.prime_eventually_lem (E.e.comp (algebraMap K AlgebraicNumbers))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module ArtinGaloisNs2628 ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 CoreArithmeticNs3620

theorem discr_finrank_matrix_iff_lem {a n b M : ℕ} (hM : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    IsDiscrFinrankLePred a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      CoreArithmeticNs1168.K.MatrixLinearNs1282 W → (∀ z, z ∈ matrixMatrixDef_12 W ↔ T z ∈ Λ) → ∃ (L : AlgClosureLoc10) (_ : NumberField L) (z : WittSubspaceNs800 g M L), z.Ω = W ∧
        finrank ℚ L ≤ IsFinrankNeZeroPred b ∧
          Real.log |(discr L : ℝ)| ≤ (towerConst (IsFinrankNeZeroPred b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW polynomial_rings_ne_zero_of_matrix_abs_lem
  obtain ⟨S, out, size⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (g := SchemesCurvesGaloisNs4.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((polynomial_rings_ne_zero_of_matrix_abs_lem z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (polynomial_rings_ne_zero_of_matrix_abs_lem _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, matrix_linear_eq_lem_10600⟩ := core_arithmetic_prop_of_finrank_matrix_lem (ha.trans hn) (hA.trans hn) hM hb h_dvd_hyp_98
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.subsetEqualIndicator one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.mvpoly_poly_le_of_submodule_lem one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, matrix_linear_eq_lem_10600.trans (discr_abs_le_of_finrank_lem_2 hK size).2⟩

theorem CoreArithmeticNs1016.log_height_le_of_discr_finrank_lem {g M c D Y : ℕ} {C : ℕ → ℕ} (h : CoreArithmeticNs1016 g M C) {L : AlgClosureLoc10} [NumberField L]
    (z : WittSubspaceNs800 g M L) (hc : C (finrank ℚ L) ≤ c) (matrix_linear_eq_lem_10600 : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

theorem matrix_computable_exists_lem {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IsWittSubspaceNeZeroPred26 M C) (level : ∀ g, polynomialRingsDef_776 g ∣ M g) (b : ℕ) :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, IsDiscrFinrankLePred b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
      MatrixLinearNs2824 Λ Ω ∧ AbelianHeightsNs294 (H n) Ω ∧ MatrixLinearNs2484 (matrixMatrixDef_136 Ω) j ∧ CoreArithmeticNs2872 j (-J _ ℤ) (H n) := by
  obtain ⟨S, hS, s⟩ := wittPrimeDef
  obtain ⟨m, hm⟩ := ((Set.finite_Iic (32 * b)).image M).bddAbove
  generalize hD : IsFinrankNeZeroPred (coreArithmeticDef_1242 b + m) = D
  obtain ⟨c, hc⟩ := (((Set.finite_Iic (32 * b)).prod (Set.finite_Iic D)).image fun x => C x.1 x.2).bddAbove
  obtain ⟨e, he⟩ := ((Set.finite_Iic (32 * b)).image fun g => M g ^ g * M g ^ g * (M g ^ g * M g ^ g)).bddAbove
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map computable_eq_lem_1242 (ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_26 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      towerConst D * (IsDiscrFinrankMatrixExistsPred8 b n * (IsDiscrFinrankMatrixExistsPred8 b n).factorial + IsDiscrFinrankMatrixExistsPred8 b n + 1) := by
    have : Computable (IsDiscrFinrankMatrixExistsPred8 b) := by
      unfold IsDiscrFinrankMatrixExistsPred8
      generalize towerConst _ = τ
      generalize coreArithmeticDef_1242 b = d
      fun_prop
    generalize towerConst D = τ, IsDiscrFinrankMatrixExistsPred8 b = P at this ⊢
    exact ⟨fun n => τ * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c * (1 + Y n) + D)) + 1) ^ e + 16 * b) + 3 ^ (c * (1 + Y n) + D), by fun_prop,
    fun n K _ A σ U t u hb hA hK good x => ?_⟩
  have g₁ : 8 * SchemesCurvesGaloisNs4.dim A ≤ 32 * b := by omega
  have g₄ : 8 * SchemesCurvesGaloisNs4.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := abelian_heights_exists_of_discr_finrank_lem_2 b n K A σ U t u hb hA hK good x
  obtain ⟨j, convex_measure_exists_lem_240, pr⟩ := matrix_linear_exists_of_matrix_lem_58 factor.1
  refine ⟨Ω, j, factor, ?_, convex_measure_exists_lem_240, ?_⟩
  · obtain ⟨M₀, h_dvd_hyp_98, θ⟩ := h (8 * SchemesCurvesGaloisNs4.dim A)
    obtain ⟨L, _, z, rfl, deg, matrix_linear_eq_lem_10600⟩ := own _ (coreArithmeticDef_1242 b + m) M₀ h_dvd_hyp_98
      (le_add_right (le_add_left (by omega))) (le_add_left (hm ⟨_, g₁, rfl⟩))
    rw [hD] at deg matrix_linear_eq_lem_10600
    have le : n ≤ IsDiscrFinrankMatrixExistsPred8 b n := le_add_right le_add_self
    exact (z.witt_subspace_prop_of_log_height_finrank_lem M₀ h_dvd_hyp_98 (le_add_left deg) (θ.log_height_le_of_discr_finrank_lem z (hc ⟨(_, _), ⟨g₁, deg⟩, rfl⟩)
      (matrix_linear_eq_lem_10600.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_dvd_hyp_98, θ⟩ := h (8 * SchemesCurvesGaloisNs4.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (discr_finrank_matrix_iff_lem (b := coreArithmeticDef_1242 b + m) M₀ h_dvd_hyp_98 le_self_add
    (le_add_left (hm ⟨_, g₄, rfl⟩)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (convex_measure_exists_lem_240.power_2.core_arithmetic_prop_of_finrank_lem
    (H := 3 ^ (c * (1 + Y n) + D)) M₀ h_dvd_hyp_98 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ => ?_)).mono le_self_add
  · rw [IsFinrankExistsPred2, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he ⟨_, g₄, rfl⟩))
  obtain ⟨L, _, z, rfl, deg, matrix_linear_eq_lem_10600⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [polynomial_rings_ne_zero_of_matrix_abs_lem, ← matrix_linear_eq_of_matrix_lem_554, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg matrix_linear_eq_lem_10600
  rw [← y] at matrix_linear_eq_lem_10600
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    log_height_finrank_ne_zero_lem_10 (θ.log_height_le_of_discr_finrank_lem z (hc ⟨(_, _), ⟨g₄, deg⟩, rfl⟩) matrix_linear_eq_lem_10600)⟩

theorem abelian_heights_prop_lem_296 (f : IsMatrixDetComputableExistsPred) (q : IsFinrankMatrixComputableExistsPred) {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IsWittSubspaceNeZeroPred26 M C)
    (level : ∀ g, polynomialRingsDef_776 g ∣ M g) : IsComputableExistsPred106 := fun b => by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := matrix_computable_exists_lem h level b
  have := computable_eq_lem_78
  obtain ⟨k, hk, e⟩ : ∃ k : ℕ → ℕ, Computable k ∧ ∀ n, F (S n + 16 * b) = k n := ⟨_, by fun_prop, fun _ => rfl⟩
  have hH : Computable fun n => Q (computableDef_24 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) + k n := by
    fun_prop
  refine ⟨_, _, hH, computable_eq_lem_1242.comp hH, fun n K _ A σ U t u hb hA hK good x => ?_⟩
  obtain ⟨W, j, factor, low, convex_measure_exists_lem_240, span⟩ := s n K A σ U t u hb hA hK good x
  obtain ⟨Ω, N, h_step_hyp_61992, hN, ker, exp, inside⟩ := f _ _ (S n + 16 * b) _ W j (by omega) factor convex_measure_exists_lem_240 (span.mono le_self_add)
  rw [e] at exp inside
  have k₀ := (k n).factorial_ne_zero
  obtain ⟨T, out, -⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (g := SchemesCurvesGaloisNs4.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_hyp_61992 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := core_arithmetic_prop_of_finrank_matrix_lem (n := b + 8 + (k n).factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.subsetEqualIndicator k₀ r)
    (by omega) k₀ le_add_self fun _ => B.mvpoly_poly_le_of_submodule_lem k₀ r
  have low := (eq ▸ q _ _ _ (computableDef_24 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) L z W
    (le_add_left (by omega)) k₀ (le_add_right (le_add_right (le_add_right deg))) factor.1
    (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside) : AbelianHeightsNs294 _ X.Ω).mono (le_self_add (b := k n))
  refine ⟨_, N, h_step_hyp_61992, hN, ker, fun v core_arithmetic_eq_lem_15176 => ?_, low, low.IsCoreArithmeticMemPred22⟩
  obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (k n)
    (Q (computableDef_24 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial))))
  rw [ha, mul_nsmul]
  exact nsmul_mem (exp v core_arithmetic_eq_lem_15176) a

end CoreArithmeticNs2522
