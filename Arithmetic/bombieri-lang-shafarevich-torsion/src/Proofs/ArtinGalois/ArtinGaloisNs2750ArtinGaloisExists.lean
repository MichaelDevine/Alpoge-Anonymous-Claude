import Proofs.ArtinGalois.UniformBoundsCoeffStruct6
import Proofs.PolynomialRings.CoreArithmeticNs3646MvpolyPolyExists
import Proofs.ArtinGalois.ArtinGaloisNs1020LinIndepEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs2750
open IntermediateField Submodule Set Filter Module MvPowerSeries

theorem artin_galois_exists_lem_958 {A I c M q B κ : ℕ} (h : A ^ (q + 1) ≤ c * I) (hB : B + 1 ≤ M * A) (hκ : c * M ^ q ≤ κ) (l : κ < A) (p : 0 < κ) : ∃ N, N * (B + 1) ^ q < I ∧ A ≤ 2 * κ * N := by
  obtain ⟨N, a, b, d⟩ : ∃ N, N * κ ≤ A - 1 ∧ A - 1 < κ * (N + 1) ∧ 0 < N := ⟨(A - 1) / κ, Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ p, Nat.div_pos (by omega) p⟩
  refine ⟨N, lt_of_not_ge fun e => h.not_gt ?_, ?_⟩
  · calc c * I ≤ c * (N * (M * A) ^ q) := Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB q)))
      _ = N * (c * M ^ q) * A ^ q := by ring
      _ ≤ N * κ * A ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hκ)
      _ < A * A ^ q := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = A ^ (q + 1) := (pow_succ' A q).symm
  · have : κ * (N + 1) ≤ 2 * κ * N := by nlinarith
    omega

variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k K] {U U' : Submodule k K}
theorem artin_galois_exists_lem_380 (f : ArtinGaloisNs k K) : ∃ (q : ℕ) (t : Fin q → K), IsTranscendenceBasis k t ∧ Algebra.trdeg k K = q := by
  obtain ⟨σ, _, z, hz⟩ := CoreArithmeticNs3646.PolynomialRingsStruct100 f
  have h := (isTranscendenceBasis_equiv (Finite.equivFin σ).symm).2 hz
  exact ⟨_, _, h, h.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin _)⟩
theorem artin_galois_eq_lem_8836 (n : U ≠ ⊥) (g : IsSubmoduleAbsExistsPred18 k (U' : Set K)) : IsSubmoduleAbsExistsPred18 k ((U * U' :) : Set K) := by
  obtain ⟨u, m, u0⟩ := U.exists_mem_ne_zero_of_ne_bot n
  exact top_unique (g.ge.trans (adjoin.mono _ _ _ fun _ ⟨a, matrix_eq_lem_2602, b, coreArithmeticDef_2492, e⟩ => ⟨_, Submodule.mul_mem_mul m matrix_eq_lem_2602, _, Submodule.mul_mem_mul m coreArithmeticDef_2492, e.trans (mul_div_mul_left a b u0).symm⟩))
theorem artin_galois_eq_lem_7992 (n : U ≠ ⊥) (g : IsSubmoduleAbsExistsPred18 k (U : Set K)) {j : ℕ} (h : 0 < j) : IsSubmoduleAbsExistsPred18 k ((U ^ j :) : Set K) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
  rw [_root_.pow_succ]
  exact artin_galois_eq_lem_8836 (pow_ne_zero j n) g
variable [Algebra k F] [Algebra F K] {τ : F →ₐ[k] MvPowerSeries σ F}
omit [Algebra k K] in
theorem artin_galois_mem_lem_730 {ι : Type} [Fintype ι] {S : Set K} {u : ι → K} (h : ∀ i, u i ∈ S) (c : ι → F) : coeffSumDef_2 τ u c ∈ CoreArithmeticStepNs2 τ S :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
omit [Algebra k K] in
theorem artin_galois_mem_lem_1060 {S : Set K} {u : K} (h : u ∈ S) : C u ∈ CoreArithmeticStepNs2 τ S := by
  simpa [coeffSumDef_2] using artin_galois_mem_lem_730 (τ := τ) (u := fun _ : Unit => u) (fun _ => h) fun _ => 1
theorem artin_galois_mem_lem_518 {s s' : MvPowerSeries σ K} (h : s ∈ CoreArithmeticStepNs2 τ (U : Set K)) (h' : s' ∈ CoreArithmeticStepNs2 τ (U' : Set K)) : s * s' ∈ CoreArithmeticStepNs2 τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, m, rfl⟩ := h
  obtain ⟨n', u', c', m', rfl⟩ := h'
  have : coeffSumDef_2 τ u c * coeffSumDef_2 τ u' c' = coeffSumDef_2 τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [coeffSumDef_2, Finset.sum_mul_sum, Fintype.sum_prod_type, _root_.map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rw [this]
  exact artin_galois_mem_lem_730 (fun p : Fin n × Fin n' => Submodule.mul_mem_mul (m (mem_range_self p.1)) (m' (mem_range_self p.2))) _
theorem submodule_deg_abs_le_lem {s : MvPowerSeries σ K} (h : s ∈ CoreArithmeticStepNs2 τ (U : Set K)) (i : ℕ) : s ^ i ∈ CoreArithmeticStepNs2 τ ((U ^ i :) : Set K) := by
  induction i with
  | zero =>
    rw [_root_.pow_zero, _root_.pow_zero, ← _root_.map_one C]
    exact artin_galois_mem_lem_1060 (Submodule.one_le.1 le_rfl)
  | succ i ih =>
    rw [_root_.pow_succ, _root_.pow_succ]
    exact artin_galois_mem_lem_518 ih h
theorem deg_le_lem_28 [LinearOrder σ] {T j : ℕ} (h : PolynomialRingsNs2332 τ U T) (ideal_zmod_eventually_lem : 0 < j) : ∀ γ ∈ IsCoeffAbsExistsPred τ ((U ^ j :) : Set K), γ.degree ≤ T * j := fun γ ⟨s, m, n, l⟩ => by
  have c := h j ideal_zmod_eventually_lem s m fun z => n (by rw [z, _root_.map_zero])
  by_contra! g
  exact (ENat.natCast_lt_natCast.2 g).not_ge ((MvPowerSeries.le_order fun d hd => by_contra fun e => hd.not_ge (Nat.cast_le.2 (Finsupp.DegLex.monotone_degree (l d e)))).trans c)
variable [IsScalarTower k F K]
theorem finrank_submodule_eq_lem_8 (j : ℕ) : artinGaloisDef_56 F ((U ^ j :) : Set K) = finrank F (span F (U : Set K) ^ j :) := by
  rw [artinGaloisDef_56, Submodule.pow_eq_span_pow_set, span_span_of_tower, Submodule.span_pow]

def matrixLinearDef_800 (n : ℕ) : ℕ := n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n
theorem low (core_arithmetic_eq_lem_25148 : IsFinrankSubmoduleFrequentlyPred) (matrix_linear_eq_lem_13264 : ArtinDedekindLSeries) (matrix_linear_eq_lem_3946 : MatrixZmodStruct14) (cn : IsIdealNcardEventuallyPred) [CharZero k] (f : ArtinGaloisNs k K) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K) {n₀ n q a : ℕ} {t : Fin (q + 1) → F} {D : _} {τ : F →ₐ[k] MvPowerSeries (Fin (q + 1)) F}
    (ty : CoeffStruct6 t D τ) (hn : n ≤ n₀) (hq : q + 1 ≤ n₀) (hd : Algebra.trdeg F K ≤ n₀) (fg : U.FG) (ne : U ≠ ⊥) (g : IsSubmoduleAbsExistsPred18 k (U : Set K)) (a0 : 0 < a) (is : SubmoduleSumSubmoduleStruct τ U a) (cp : PolynomialRingsNs2332 τ U (2 * 2 ^ n * a)) :
    ∃ j > 0, ∃ N, Box k F ((U ^ j :) : Set K) N ∧ a * j ≤ 3 * n₀ * (2 * matrixLinearDef_800 n₀) * N := by
  have := submoduleDef_248 k F
  obtain ⟨j₁, p₁, S, N₁, hS, hX⟩ := matrix_linear_eq_lem_3946 k F K f polynomial_rings_eq_lem_2166 _ t D τ U ty fg a is
  have val_fld_1588 : span F ((U ^ j₁ :) : Set K) ≠ ⊥ := fun z => pow_ne_zero j₁ ne ((Submodule.eq_bot_iff _).2 (span_eq_bot.1 z))
  have h_eq_hyp_444 : (span F ((U ^ j₁ :) : Set K)).FG := (fg.pow j₁).elim fun T h => ⟨T, by rw [← h, span_span_of_tower]⟩
  obtain ⟨j, h₁, h₂, h₃⟩ := (((core_arithmetic_eq_lem_25148 F K _ n₀ h_eq_hyp_444 hd).2 val_fld_1588).and_eventually ((cn k F K f polynomial_rings_eq_lem_2166 _ t D τ _ ty (fg.pow j₁) (pow_ne_zero j₁ ne) (artin_galois_eq_lem_7992 ne g p₁) q.succ_pos (a * j₁) N₁ S hS hX).and
    (eventually_gt_atTop (matrixLinearDef_800 n₀)))).exists
  have ideal_zmod_eventually_lem : 0 < j := (Nat.zero_le _).trans_lt h₃
  have IsMvpolyPolyCardExistsPred10 := deg_le_lem_28 cp (j := j₁ * (3 * j)) (by positivity)
  rw [pow_mul] at IsMvpolyPolyCardExistsPred10
  have h₄ := (h₂ ((Finsupp.finite_of_degree_le _).subset IsMvpolyPolyCardExistsPred10)).trans (Nat.mul_le_mul_left _ ((finrank_submodule_eq_lem_8 _).le.trans h₁))
  have abelianHeightsDef_526 : 0 < finrank F (span F ((U ^ j₁ :) : Set K) ^ j :) :=
    have := Module.Finite.iff_fg.2 (h_eq_hyp_444.pow j)
    Nat.pos_of_ne_zero fun z => pow_ne_zero j val_fld_1588 (Submodule.finrank_eq_zero.1 z)
  rw [finrank_submodule_eq_lem_8, ← mul_assoc, mul_comm] at h₄
  have h₅ := (Nat.pow_succ_le_ascFactorial (a * j₁ * j) (q + 1)).trans ((Nat.ascFactorial_eq_factorial_mul_choose' _ _).le.trans
    (Nat.mul_le_mul (Nat.factorial_le hq) (Nat.le_of_mul_le_mul_right h₄ abelianHeightsDef_526)))
  rw [mul_comm _ (2 * 3 ^ n₀), ← mul_assoc] at h₅
  have PolynomialRingsNs498 : 0 < a * j₁ := Nat.mul_pos a0 p₁
  obtain ⟨N, h₆, h₇⟩ := artin_galois_exists_lem_958 (M := 2 * 2 ^ n₀ * 3 + 1) (B := 2 * 2 ^ n * a * (j₁ * (3 * j))) (κ := matrixLinearDef_800 n₀) h₅
    (by nlinarith [Nat.mul_le_mul_right (a * j₁ * j) (Nat.pow_le_pow_right two_pos hn), Nat.mul_pos PolynomialRingsNs498 ideal_zmod_eventually_lem])
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_succ_le hq))) (h₃.trans_le (Nat.le_mul_of_pos_left _ PolynomialRingsNs498)) (by unfold matrixLinearDef_800; positivity)
  refine ⟨j₁ * (3 * j) * (q + 1), by positivity, N, ?_, ?_⟩
  · rw [pow_mul, pow_mul]
    exact (matrix_linear_eq_lem_13264 k F K f polynomial_rings_eq_lem_2166 _ t D τ _ ty ((fg.pow j₁).pow _)).2.2 _ N IsMvpolyPolyCardExistsPred10 h₆
  · calc a * (j₁ * (3 * j) * (q + 1)) = 3 * (q + 1) * (a * j₁ * j) := by ring
      _ ≤ 3 * n₀ * (2 * matrixLinearDef_800 n₀ * N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) h₇
      _ = _ := by ring

theorem artin_galois_eq_lem_8444 : UniformBounds.IsArtinGaloisEqPred518 := by
  intro matrixLinearDef_1116 sumDef_528 core_arithmetic_eq_lem_25148 matrix_linear_eq_lem_13264 ord abelian_heights_eq_lem_3072 matrix_linear_eq_lem_3946 cn n₀
  refine ⟨2 ^ n₀ * (3 * n₀ * (2 * matrixLinearDef_800 n₀)), fun k K _ _ _ _ f polynomial_rings_eq_lem_2166 n hn mvpolyPolyIdealDef_142 U B b i fU schemesCurvesDef_832 matrix_linear_le_lem_1332 matrix_linear_eq_of_cont_lem_18 matrix_linear_eq_lem_4104 i0 hb => ?_⟩
  obtain ⟨n', t, ht, e⟩ := artin_galois_exists_lem_380 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans mvpolyPolyIdealDef_142)
  obtain ⟨D, hD, -⟩ := (matrixLinearDef_1116 k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (sumDef_528.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, h_step_hyp_2702⟩ := (ord k K polynomial_rings_eq_lem_2166 _ t D τ U ty fU).1 b hb
  obtain ⟨β, coreArithmeticDef_504, h_ne_zero_hyp_1158⟩ := B.exists_mem_ne_zero_of_ne_bot matrix_linear_le_lem_1332
  have wittSubspaceDef_592 : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have h_ne_hyp_412 : U ^ i * B ≠ ⊥ := mul_ne_zero wittSubspaceDef_592 matrix_linear_le_lem_1332
  have polynomial_rings_eq_lem_1896 := (fU.pow i).mul schemesCurvesDef_832
  obtain ⟨j, ideal_zmod_eventually_lem, a, ha, cp, hs⟩ := (ord k K polynomial_rings_eq_lem_2166 _ t D τ _ ty polynomial_rings_eq_lem_1896).2.2 (b * i) (Nat.mul_pos matrix_linear_eq_lem_4104 i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, artin_galois_mem_lem_518 (submodule_deg_abs_le_lem ms i) (artin_galois_mem_lem_1060 coreArithmeticDef_504),
    mul_ne_zero (pow_ne_zero i s0) fun z => h_ne_zero_hyp_1158 (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right h_step_hyp_2702 i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos matrix_linear_eq_lem_4104 i0) ideal_zmod_eventually_lem).trans_le ha)
  obtain ⟨F, h_step_hyp_52440, diffOnDiffProdDef, hF⟩ := abelian_heights_eq_lem_3072 k K polynomial_rings_eq_lem_2166 _ t D τ _ ty (polynomial_rings_eq_lem_1896.pow j) a a0 hs
  have IsArtinGaloisExistsPred252 : ArtinGaloisNs k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.ArtinGaloisNs1020.artin_galois_eq_lem_6846 le_top f))
  obtain ⟨q, t', ht', e'⟩ := artin_galois_exists_lem_380 IsArtinGaloisExistsPred252
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_step_hyp_52440 (bot_unique fun x m => polynomial_rings_eq_lem_2166 x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (matrixLinearDef_1116 k F IsArtinGaloisExistsPred252 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (sumDef_528.1 k F IsArtinGaloisExistsPred252 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans mvpolyPolyIdealDef_142).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, artin_galois_eq_lem_2998, l⟩ := low core_arithmetic_eq_lem_25148 matrix_linear_eq_lem_13264 matrix_linear_eq_lem_3946 cn f polynomial_rings_eq_lem_2166 ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (polynomial_rings_eq_lem_1896.pow j) (pow_ne_zero j h_ne_hyp_412)
    (artin_galois_eq_lem_7992 h_ne_hyp_412 (artin_galois_eq_lem_8836 wittSubspaceDef_592 matrix_linear_eq_of_cont_lem_18) ideal_zmod_eventually_lem) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_step_hyp_52440, diffOnDiffProdDef, j * j', Nat.mul_pos ideal_zmod_eventually_lem p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * matrixLinearDef_800 n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end UniformBounds.ArtinGaloisNs2750
