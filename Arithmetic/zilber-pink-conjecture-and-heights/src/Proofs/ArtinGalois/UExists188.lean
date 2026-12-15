import Proofs.PolynomialRings.PolynomialRingsNs768PolynomialRingsEq
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.ArtinGalois.UArtinGaloisEqPart3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField
open NumberField
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m m₀ c : ℕ}
theorem val_exists_lem_188 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (fr : PureShimuraBounds.PolynomialRingsNs768.PolynomialRingsNs1590 C ζ m₀ c) (z : IsArtinGaloisMemPred14 C ζ) (matrix_linear_le_lem_378 : IsPolynomialRingsLtPred34 C) : ∀ (I : CoreArithmeticNs30 C m) x S X U N v σ₁ u₁, ArtinGaloisNs1958 I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → IsComplexAnalyticMemPred8 D U (x false) → D.MatrixLinearNs80 U N v → C.SchemesCurvesNs244 σ₁ (x false) (x true) u₁ →
    ∀ l Y (Λ : CoreArithmeticNs428 C ζ m₀ l Y), 0 < l → 2 ≤ Y → ∃ (M : ℕ) (v' : _), 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → ArtinGaloisNs1728 O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      CoreArithmeticNs3660 I Λ (matrix_linear_exists_lem_470 l v) v' X x S O true := by
  intro I x S X U N v σ₁ u₁ hat his t alg matrix_det_le_of_cont_lem hpr m1 l Y Λ convexMeasureDef_642 WittSubspaceNs1126
  obtain ⟨M, M0, MatrixLinearNs328, fr⟩ := fr l Y Λ WittSubspaceNs1126 _ (hat.2 true).1 _ (hat.2 true).2.1
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, matrix_linear_exists_lem_470 l (u₁ l) * matrix_linear_exists_lem_470 l v * matrix_linear_exists_lem_470 l (u' l), M0, MatrixLinearNs328, fun O σ h_eq_hyp_8952 hO polynomial_rings_eq_lem_5384 e f g rel => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := hat.2 true
  obtain ⟨u, mk⟩ := artin_galois_eq_lem_6502 D C ζ z σ I.c₀ _ a1 _ mvpoly_poly_eq_lem_1986 a2 e fun c => by rw [← a3, ← polynomial_rings_eq_lem_3516, f]
  obtain ⟨g', r, h⟩ := Λ.galois_mem_lem_4 σ _ _ u e mk
  obtain ⟨T, q, A, -, PolynomialRingsNs498, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr O h_eq_hyp_8952 (fun c => polynomial_rings_eq_lem_3516 c ▸ hO _) ⟨T, q, by
      simp only [← polynomial_rings_eq_lem_3516]
      exact MatrixLinearNs2372.CoreArithmeticNs3844.artin_galois_ne_zero_lem_688 _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, PolynomialRingsNs498 t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := polynomial_rings_mem_lem_442 (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (polynomial_rings_eq_lem_5384 _ (mvpoly_poly_eq_lem_1000 alg b) (artin_galois_iff_lem_48.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have core_arithmetic_le_lem_4728 := matrix_zmod_eq_lem_14 (i l convexMeasureDef_642)
  have core_arithmetic_le_lem_2850 := matrix_zmod_eq_lem_14 (matrix_linear_le_lem_378 _ _ _ U N v (C.mul _ _ _ _ _ _ _ mk m') matrix_det_le_of_cont_lem hpr l convexMeasureDef_642)
  simp only [matrix_eq_lem_990] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  rw [r, mul_assoc, mul_assoc, ← core_arithmetic_le_lem_2850, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (core_arithmetic_le_lem_4728.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem artin_galois_ne_zero_lem_648 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (fr : PureShimuraBounds.PolynomialRingsNs768.PolynomialRingsNs1590 C ζ m₀ c) (matrix_eq_zero_lem_168 : MatrixLinearNs2372.ComplexAnalyticNs108.IsArtinGaloisExistsPred68) (hH : MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct) (z : IsArtinGaloisMemPred14 C ζ) (matrix_linear_le_lem_378 : IsPolynomialRingsLtPred34 C) (e : MatrixLinearNs1768 (C.r 3) Empty ↪ Fin m)
    {a : ℕ} (ho : WittSubspaceNs114 a ζ) : ∀ y (k k₁ : AlgClosureLoc10) [NumberField k₁] η U N v c₀ T (φ : k₁ →+* ℂ) c₁ (s : Finset ℕ) (B : ℕ), C.ArtinGaloisNs846 k y →
    C.PolynomialRingsNs56 k y η → k ≤ k₁ → ζ ∈ k₁ → IsComplexAnalyticMemPred8 D U y → D.MatrixLinearNs80 U N v → C.θ 3 y c₀ ≠ 0 → T ∈ C.𝒯 3 →
    (m * ((C.r 3 + 6) * (a + 1)) + 1) * Module.finrank ℚ k₁ ^ 2 ≤ B → s.Nonempty →
    (∀ p ∈ s, CoreArithmeticNs1878 ζ (linear_recurrence_le_lem (C.θ 3) c₀ y) T φ c₁ p) → ConvexMeasureGenNs C ζ m₀ m c B η y v s := by
  have coreArithmeticDef_1202 := val_exists_lem_188 (m := m) artin_galois_eq_lem_6502 fr z matrix_linear_le_lem_378
  rintro y k k₁ _ η U N v c₀ T φ c₁ s B core_arithmetic_prop_lem_2620 hs le abs_mem_lem_412 matrix_det_le_of_cont_lem hpr n0 hT hB ⟨p₁, hp₁⟩ hQ
  obtain ⟨-, O₁, τ, -, -, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, -⟩ := hQ p₁ hp₁
  obtain ⟨x', u₁, m1, -⟩ := (C.ex 3 τ three_pos dvd_rfl (polynomial_rings_exists_lem_56 z f1)).1 y core_arithmetic_prop_lem_2620.1
  obtain ⟨n1, r1⟩ := ArtinGaloisNs2130.artin_galois_iff_lem_162 z f1 m1 c₀
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := finrank_exists_lem_52 k₁ φ
  have h_step_hyp_12540 : ∀ b ∈ k₁, b ∈ k' := fun b h => (congrArg (· ∈ k') (hι ⟨b, h⟩)).mp (ι ⟨b, h⟩).2
  have h_step_hyp_59498 : ∀ b ∈ k₁, τ b ∈ k' := fun b h => (congrArg (· ∈ k') ((hι' ⟨b, h⟩).trans (f2 ⟨b, h⟩).symm)).mp (ι' ⟨b, h⟩).2
  have h_exists_hyp_138 : ∀ c, linear_recurrence_le_lem (C.θ 3) c₀ y c ∈ k₁ := fun c => le (core_arithmetic_prop_lem_2620.2.2.2 c c₀)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = linear_recurrence_le_lem (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = τ (linear_recurrence_le_lem (C.θ 3) c₀ y c) :=
    ⟨fun j c => cond j ⟨_, h_step_hyp_59498 _ (h_exists_hyp_138 c)⟩ ⟨_, h_step_hyp_12540 _ (h_exists_hyp_138 c)⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, h_step_hyp_56290, h_step_hyp_52004, log_eventually_fld, h_step_hyp_42266, -, -, core_arithmetic_eq_lem_7230⟩ := combinatorics_graph_eq_of_finrank_lem e c₀ true (u false c₁ - u true c₁) ⟨ζ, h_step_hyp_12540 _ abs_mem_lem_412⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => linear_recurrence_eq_lem_228 (by rw [← core_arithmetic_eq_lem_20322, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ((∏ c ∈ T, u true c : k') : ℂ) = τ (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) := by simp [core_arithmetic_eq_lem_20322]
  have p0 : ∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at linear_recurrence_eq_lem_836
  have hat : ArtinGaloisNs1958 (coreArithmeticDef_924 e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [h_step_hyp_56290], Bool.forall_bool.2
    ⟨⟨core_arithmetic_prop_lem_2620.1, n0, fun c => by simp only [log_eventually_fld, u1]; rfl⟩, (C.wf _ _ _ _ m1).2.1, n1.1 n0, fun c => by simp only [log_eventually_fld, core_arithmetic_eq_lem_20322, r1]; rfl⟩⟩
  have his : ∀ X, Is (coreArithmeticDef_924 e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [h_step_hyp_52004, log_eventually_fld, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 (p2.symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, log_eventually_fld, log_eventually_fld]⟩, fun c => by rw [yz, log_eventually_fld, log_eventually_fld, h_step_hyp_42266, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have val_fld_3528 := hs.1
  obtain ⟨t, idealDef_134, t0, t1, t2⟩ := mvpoly_poly_coeff_le_lem_2 hs n0
  obtain ⟨H, h_le_hyp_1782, h_step_hyp_49376⟩ : ∃ H : ℝ, Module.finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ B * (η + 1) :=
    ⟨Module.finrank ℚ k₁ ^ 2 * ((a + 1) * (η + 1)), mul_le_mul (by exact_mod_cast hk') (by nlinarith [mul_nonneg a.cast_nonneg val_fld_3528])
      (by positivity) (by positivity), by
      have : ((m * ((C.r 3 + 6) * (a + 1)) * Module.finrank ℚ k₁ ^ 2 : ℕ) : ℝ) ≤ B :=
        Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hB)
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      push_cast; ring⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')
  have d1 := mul_nonneg d0 val_fld_3528
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, Height.logHeight₁ (u j c) ≤ H := Bool.forall_bool.2
    ⟨fun c => (artin_galois_eq_lem_5498 _ (h_step_hyp_12540 _ (le idealDef_134)) t0 t1 (u1 c ▸ t2 c)).trans (by linarith), fun c => (artin_galois_eq_lem_5498 _ (h_step_hyp_59498 _ (le idealDef_134))
      ((map_ne_zero τ).2 t0) (t1.map τ) (by rw [core_arithmetic_eq_lem_20322, ← map_mul]; exact (t2 c).map τ)).trans (by linarith)⟩
  have hd : ∀ c, Height.logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := Height.logHeight₁_sub_le (u false c) (u true c)
    rw [totalWeight_eq_finrank] at a
    have := mul_le_of_le_one_right d0 (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose! pp O σ vp polynomial_rings_eq_lem_5384 g1 g2 _ un mem IsMatrixLinearLePred76 using hQ
  have coreArithmeticDef_2204 : ∀ p ∈ s, ∀ b ∈ k₁, σ p b = τ b := fun p h b c => (g2 p h ⟨b, c⟩).trans (f2 ⟨b, c⟩).symm
  have lt : ∀ p ∈ s, ∀ b ∈ k₁, b ∈ O p → (O p).valuation (b - τ b) < 1 := fun p h b c d => by
    rw [Valuation.map_sub_swap, ← coreArithmeticDef_2204 p h b c]; exact polynomial_rings_eq_lem_5384 p h b (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 _ c) d
  have wittSubspaceDef_1018 : ∀ p ∈ s, ∀ i, (y' i : ℂ) ∈ O p := fun p h => by
    have matrixLinearDef_510 := fun c => ((O p).valuation_le_one_iff _).1 (lt p h _ (h_exists_hyp_138 c) (mem p h c)).le
    refine core_arithmetic_eq_lem_7230 (fun x => (x : ℂ) ∈ O p) (zero_mem _) (by simpa [u1, core_arithmetic_eq_lem_20322] using matrixLinearDef_510 c₁) (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_mem_lem_808 _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem p h c, fun c => by simpa [core_arithmetic_eq_lem_20322] using sub_mem (mem p h c) (matrixLinearDef_510 c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt p h _ (prod_mem fun c _ => h_exists_hyp_138 c) (prod_mem (t := T) fun c _ => mem p h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un p h, inv_one]
      · rw [p2, ← sub_sub_cancel (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) (τ _), Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un p h).symm),
          un p h, inv_one]
    · simpa [u1, core_arithmetic_eq_lem_20322, coreArithmeticDef_2204 p h _ (h_exists_hyp_138 _)] using div_le_one_of_le₀ (IsMatrixLinearLePred76 p h c) zero_le
  have wp := fun p h => (val_iff_lem_312 (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p h)
  refine ⟨coreArithmeticDef_924 e c₀ true, (cond · x' y), k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz],
    hk'.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB), (log_height_le_lem_18 hH (core_arithmetic_eq_lem_7230 (Height.logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [Height.logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((artin_galois_eq_lem_5498 _ (one_mem _) one_ne_zero (log_height_finrank_ne_zero_lem.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [Height.logHeight₁_inv]; linarith [log_height_prod_le_lem_4 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, log_height_le_lem_154 (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [Height.logHeight₁_zero]; linarith) (·.elim))).trans h_step_hyp_49376, fun P _ => ⟨his P, fun p h => ⟨pp p h, wp p h, wittSubspaceDef_1018 p h,
      (val_iff_lem_312 _ _ _).2 (by simpa [yz, u1, core_arithmetic_eq_lem_20322] using lt p h _ (h_exists_hyp_138 c₁) (mem p h c₁))⟩, fun l Y Λ lp _ WittSubspaceNs1126 => ?_⟩⟩
  obtain ⟨M, v', M0, MatrixLinearNs328, hM⟩ := coreArithmeticDef_1202 _ _ _ P U N v τ u₁ hat (polynomial_rings_eq_lem_5760 (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 _ (y' i).2) matrix_det_le_of_cont_lem hpr m1 l Y Λ lp.pos WittSubspaceNs1126
  refine ⟨M, v', M0, MatrixLinearNs328.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)), fun p h n O' e' => ?_⟩
  replace e' : O'.comap (algebraMap k' ℂ) = (O p).comap (algebraMap k' ℂ) := e'
  obtain ⟨σ', h_step_hyp_43948, hσ'⟩ := matrix_eq_zero_lem_168 k' (O p) O' (σ p) e'.symm (polynomial_rings_eq_lem_5384 p h)
  have artin_galois_eq_lem_10278 : ∀ b ∈ k₁, σ' b = τ b := fun b c => (hσ' b (h_step_hyp_12540 b c) (coreArithmeticDef_2204 p h b c ▸ h_step_hyp_59498 b c)).trans (coreArithmeticDef_2204 p h b c)
  exact hM O' σ' (val_eq_of_prime_lem_42 O' (by rw [← map_natCast (algebraMap k' ℂ), ← val_iff_lem_312, e']; exact wp p h) (pp p h) n)
    (fun i => (e'.ge (wittSubspaceDef_1018 p h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) h_step_hyp_43948 ((artin_galois_eq_lem_10278 _ abs_mem_lem_412).trans f1) fun c => by
      simp only [log_eventually_fld, u1, core_arithmetic_eq_lem_20322, artin_galois_eq_lem_10278 _ (h_exists_hyp_138 c)]
end PureShimura.H.U
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField
open NumberField
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
theorem artin_galois_eq_lem_8962 : PureShimuraBounds.PolynomialRingsNs768.IsPolynomialRingsEqPred64 := by
  intro matrix_linear_eq_lem_13958 zeta fr artin_galois_eq_lem_6502 matrix_eq_zero_lem_168 hH D C ζ z m₀ R submoduleDef_248 matrix_linear_eq_lem_4104 matrix_linear_le_lem_378
  classical
  have abs_lt_lem_418 : CoreArithmeticNs1418.ContainsSpecialLinear R := submoduleDef_248.1
  have matrix_linear_le_of_matrix_lem_2 := submoduleDef_248.2.1
  obtain ⟨a, matrix_linear_prop_lem_860, a0, ho, fx, polynomialRingsDef_528⟩ := zeta ζ R abs_lt_lem_418 z.1 submoduleDef_248.2.2.1
  have cl := artin_galois_ne_zero_lem_648 artin_galois_eq_lem_6502 (fr D C ζ z m₀ R submoduleDef_248 matrix_linear_eq_lem_4104) matrix_eq_zero_lem_168 hH z matrix_linear_le_lem_378 (Fintype.equivFin _).toEmbedding ho
  have injDef_100 : Fintype.card (MatrixLinearNs1768 (C.r 3) Empty) ≤ PureShimuraBounds.A 3 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_bool, Fintype.card_empty]
    exact (PureShimuraBounds.PolynomialRingsNs768.abelian_heights_eq_lem_14 abs_lt_lem_418).trans (matrix_linear_eq_lem_13958 1 R abs_lt_lem_418 (PureShimuraBounds.PolynomialRingsNs768.abelian_heights_eq_lem_14 abs_lt_lem_418))
  replace matrix_linear_prop_lem_860 := matrix_linear_prop_lem_860.trans (matrix_linear_eq_lem_13958 5 R abs_lt_lem_418 (PureShimuraBounds.PolynomialRingsNs768.abelian_heights_eq_lem_14 abs_lt_lem_418))
  have u : ∀ {x}, x ≤ CoreArithmeticNs1418.E 2 (PureShimuraBounds.A 3 R) → x ≤ PureShimuraBounds.A 9 R := fun h => h.trans
    ((matrix_linear_eq_lem_13958 2 _ (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (PureShimuraBounds.PolynomialRingsNs768.abelian_heights_eq_lem_14 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418))).trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))))
  replace matrix_linear_le_of_matrix_lem_2 := (le_self_add.trans matrix_linear_le_of_matrix_lem_2).trans (PureShimuraBounds.PolynomialRingsNs768.matrix_linear_le_lem_576 3 R)
  replace abs_lt_lem_418 : CoreArithmeticNs1418.ContainsSpecialLinear (PureShimuraBounds.A 3 R) := PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418
  generalize PureShimuraBounds.A 3 R = c at cl injDef_100 matrix_linear_prop_lem_860 u matrix_linear_le_of_matrix_lem_2 abs_lt_lem_418
  generalize Fintype.card (MatrixLinearNs1768 (C.r 3) Empty) = m at cl injDef_100
  have pa := CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.mul (.const a)
  obtain ⟨d, core_arithmetic_eq_lem_23704, hd⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (((CoreArithmeticNs1418.ArtinGaloisNs394.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((CoreArithmeticNs1418.ArtinGaloisNs394.const (C.r 3)).mul ((CoreArithmeticNs1418.ArtinGaloisNs394.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  replace core_arithmetic_eq_lem_23704 : d + c ≤ m * ((C.r 3 + 6) * (a + 1)) + 3 * a + 2 * C.r 3 + 2 ^ C.r 3 + 9 + c := by
    generalize m * ((C.r 3 + 6) * (a + 1)) = u1 at core_arithmetic_eq_lem_23704 ⊢
    generalize 2 ^ C.r 3 = core_arithmetic_eq_lem_20322 at core_arithmetic_eq_lem_23704 ⊢
    omega
  refine ⟨m, d + c, u (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 injDef_100), u (CoreArithmeticNs1418.up (core_arithmetic_eq_lem_23704.trans (PureShimuraBounds.PolynomialRingsNs768.abelian_heights_eq_lem_14 abs_lt_lem_418))), fun y k η U N P v 𝒬 core_arithmetic_prop_lem_2620 hs matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hQ => ?_⟩
  clear core_arithmetic_eq_lem_23704 injDef_100 matrix_linear_prop_lem_860 matrix_linear_le_of_matrix_lem_2 matrix_linear_eq_lem_4104 u
  have := core_arithmetic_prop_lem_2620.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, abs_mem_lem_412, r⟩ := polynomialRingsDef_528 k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P BinaryPolynomial).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (CoreArithmeticNs96.core_arithmetic_eq_lem_128 (W := ConvexMeasureGenNs C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => log_sum_le_of_prime_lem_14 a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => CoreArithmeticNs96.card_prop_lem_14
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        CoreArithmeticNs1878 ζ (linear_recurrence_le_lem (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .mvpoly_poly_eq_lem
      (cl y k k₁ η U N v _ _ _ _ t B core_arithmetic_prop_lem_2620 hs le abs_mem_lem_412 matrix_det_le_of_cont_lem hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := ConvexMeasureGenNs C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, schemes_curves_prop_lem_1272, g⟩ := hQ p (h p b).1
    obtain ⟨σ, polynomial_rings_eq_lem_5384, x, artinGaloisDef_1474, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := artin_galois_eq_lem_7100 C core_arithmetic_prop_lem_2620.1 O
    have f := fx O σ (val_eq_of_prime_lem_42 O vp pp (h p b).2) polynomial_rings_eq_lem_5384
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact schemes_curves_prop_lem_1272.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, IsMatrixLinearLePred76⟩ := Finite.exists_max fun c => O.valuation (linear_recurrence_le_lem (C.θ 3) c₀ y c - σ (linear_recurrence_le_lem (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, polynomial_rings_eq_lem_5384, f, fun _ => rfl, fun e => mv ?_, un, mem, IsMatrixLinearLePred76⟩
    have q : ∀ c, σ (linear_recurrence_le_lem (C.θ 3) c₀ y c) = linear_recurrence_le_lem (C.θ 3) c₀ y c := fun c => by
      have := IsMatrixLinearLePred76 c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : AlgClosureLoc10 := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨core_arithmetic_prop_lem_2620.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨core_arithmetic_prop_lem_2620.2.2.1, polynomial_rings_exists_lem_56 z f⟩, fun i j => ⟨core_arithmetic_prop_lem_2620.2.2.2 i j, ?_⟩⟩ artinGaloisDef_1474).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith
end PureShimura.H.U
