import Proofs.CoreArithmetic.RCoreArithmetic2060
import Proofs.ArtinGalois.ArtinGaloisNs1126CoreArithmetic1202
import Proofs.PolynomialRings.PolynomialRingsNs768PolynomialRingsEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.U.ArtinGaloisNs1126
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisNs1728)
open OptimalSubvarieties.MatrixLinearNs1842 (ht ConvexMeasureNs1494)
open MixedShimura.R (CoreArithmeticNs226)
open NumberField PureShimura.H.PolynomialRingsNs2178 Height Module
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m m₀ c : ℕ}
theorem val_exists_lem_188 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (fr : PureShimuraBounds.PolynomialRingsNs768.PolynomialRingsNs1590 C ζ m₀ c) (z : IsArtinGaloisMemPred14 C ζ) : ∀ (I : CoreArithmeticNs30 C m) x S X σ₁ u₁, ArtinGaloisNs1958 I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → C.SchemesCurvesNs244 σ₁ (x false) (x true) u₁ → ∀ l Y (Λ : CoreArithmeticNs428 C ζ m₀ l Y), 0 < l → 2 ≤ Y →
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ v, MixedShimura.CombinatoricsGraphAlgNs C (x false) v → ∃ v', ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → ArtinGaloisNs1728 O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      CoreArithmeticNs3660 I Λ (matrix_linear_exists_lem_470 l v) v' X x S O true := by
  intro I x S X σ₁ u₁ hat his t alg m1 l Y Λ convexMeasureDef_642 WittSubspaceNs1126
  obtain ⟨M, M0, MatrixLinearNs328, fr⟩ := fr l Y Λ WittSubspaceNs1126 _ (hat.2 true).1 _ (hat.2 true).2.1
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, M0, MatrixLinearNs328, fun v matrix_linear_le_lem_378 => ⟨matrix_linear_exists_lem_470 l (u₁ l) * matrix_linear_exists_lem_470 l v * matrix_linear_exists_lem_470 l (u' l), fun O σ h_eq_hyp_8952 hO polynomial_rings_eq_lem_5384 e f g rel => ?_⟩⟩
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
  have core_arithmetic_le_lem_2850 := matrix_zmod_eq_lem_14 (matrix_linear_le_lem_378 _ _ (C.mul _ _ _ _ _ _ _ mk m') l convexMeasureDef_642)
  simp only [matrix_eq_lem_990] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  rw [r, mul_assoc, mul_assoc, ← core_arithmetic_le_lem_2850, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (core_arithmetic_le_lem_4728.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem artin_galois_ne_zero_lem_648 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (fr : PureShimuraBounds.PolynomialRingsNs768.PolynomialRingsNs1590 C ζ m₀ c) (matrix_eq_zero_lem_168 : MatrixLinearNs2372.ComplexAnalyticNs108.IsArtinGaloisExistsPred68) (z : IsArtinGaloisMemPred14 C ζ) (e : MatrixLinearNs1768 (C.r 3) Empty ↪ Fin m) {a : ℕ} (ho : WittSubspaceNs114 a ζ) :
    ∀ y x' (k k' : AlgClosureLoc10) [NumberField k'] (η : ℝ) c₀ T c₁ (s : CoreArithmeticNs226) (B : ℕ), C.ArtinGaloisNs846 k y → C.ArtinGaloisNs846 k x' → 0 ≤ η →
    (∀ c (σ : ℂ ≃+* ℂ), CoreArithmeticNs2000 η (σ (linear_recurrence_le_lem (C.θ 3) c₀ y c))) → k ≤ k' → ζ ∈ k' → finrank ℚ k' ≤ B * finrank ℚ k → C.θ 3 y c₀ ≠ 0 →
    T ∈ C.𝒯 3 → m * ((C.r 3 + 6) * (a + 1)) ≤ B → (∃ O, s O) →
    (∀ O, s O → CoreArithmeticNs1878 ζ (linear_recurrence_le_lem (C.θ 3) c₀ y) (linear_recurrence_le_lem (C.θ 3) c₀ x') T c₁ O) → ConvexMeasureGenNs C ζ m₀ m c B η k y s := by
  have coreArithmeticDef_1202 := val_exists_lem_188 (m := m) artin_galois_eq_lem_6502 fr z
  rintro y x' k k' _ η c₀ T c₁ s B core_arithmetic_prop_lem_2620 h_le_hyp_178 val_fld_3528 hs le abs_mem_lem_412 rk n0 hT hB ⟨O₁, hp₁⟩ hQ
  obtain ⟨τ, -, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, -⟩ := hQ O₁ hp₁
  obtain ⟨u₁, m1⟩ := artin_galois_eq_lem_6502 D C ζ z τ c₀ y core_arithmetic_prop_lem_2620.1 x' h_le_hyp_178.1 n0 f1 f2
  have h_exists_hyp_138 : ∀ c, linear_recurrence_le_lem (C.θ 3) c₀ y c ∈ k' := fun c => le (core_arithmetic_prop_lem_2620.2.2.2 c c₀)
  have h_step_hyp_29516 : ∀ c, linear_recurrence_le_lem (C.θ 3) c₀ x' c ∈ k' := fun c => le (h_le_hyp_178.2.2.2 c c₀)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = linear_recurrence_le_lem (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = linear_recurrence_le_lem (C.θ 3) c₀ x' c := ⟨fun j c => cond j ⟨_, h_step_hyp_29516 c⟩ ⟨_, h_exists_hyp_138 c⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, h_step_hyp_56290, h_step_hyp_52004, log_eventually_fld, h_step_hyp_42266, -, -, core_arithmetic_eq_lem_7230⟩ := combinatorics_graph_eq_of_finrank_lem e c₀ true (u false c₁ - u true c₁) ⟨ζ, abs_mem_lem_412⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => linear_recurrence_eq_lem_228 (by rw [← core_arithmetic_eq_lem_20322, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ∀ σ : ℂ ≃+* ℂ, (∀ c, σ (linear_recurrence_le_lem (C.θ 3) c₀ y c) = linear_recurrence_le_lem (C.θ 3) c₀ x' c) →
      ((∏ c ∈ T, u true c : k') : ℂ) = σ (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) := fun σ h => by simp [core_arithmetic_eq_lem_20322, h]
  have p0 : ∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at linear_recurrence_eq_lem_836
  have hat : ArtinGaloisNs1958 (coreArithmeticDef_924 e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [h_step_hyp_56290], Bool.forall_bool.2
    ⟨⟨core_arithmetic_prop_lem_2620.1, n0, fun c => by simp only [log_eventually_fld, u1]; rfl⟩, h_le_hyp_178.1, (ArtinGaloisNs2130.artin_galois_iff_lem_162 z f1 m1 c₀).1.1 n0, fun c => by simp only [log_eventually_fld, core_arithmetic_eq_lem_20322]; rfl⟩⟩
  have his : ∀ X, Is (coreArithmeticDef_924 e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [h_step_hyp_52004, log_eventually_fld, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 ((p2 τ f2).symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, log_eventually_fld, log_eventually_fld]⟩, fun c => by rw [yz, log_eventually_fld, log_eventually_fld, h_step_hyp_42266, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (finrank ℚ k')
  obtain ⟨H, h_le_hyp_1782, h_step_hyp_49376⟩ : ∃ H : ℝ, finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ finrank ℚ k' * (B * (η + 1)) :=
    ⟨finrank ℚ k' * ((a + 1) * (η + 1)), mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a.cast_nonneg val_fld_3528]) d0, by
      have : ((m * ((C.r 3 + 6) * (a + 1)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 hB
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) d0)
      push_cast; ring⟩
  have d1 := mul_nonneg d0 val_fld_3528
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, logHeight₁ (u j c) ≤ H := Bool.forall_bool.2 ⟨fun c => (hs c (.refl ℂ) k' _ (u1 c)).trans (by linarith),
    fun c => (hs c τ k' _ ((core_arithmetic_eq_lem_20322 c).trans (f2 c).symm)).trans (by linarith)⟩
  have hd : ∀ c, logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := matrix_linear_le_lem_250 (H := H) (by linarith) (u false c) (-u true c)
    rw [logHeight₁_neg, ← sub_eq_add_neg] at a
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose σ polynomial_rings_eq_lem_5384 g1 g2 _ un mem IsMatrixLinearLePred76 using hQ
  have lt : ∀ (O : ValuationSubring ℂ) h, ∀ b ∈ k', b ∈ O → O.valuation (b - σ O h b) < 1 := fun O h b c d => by
    rw [Valuation.map_sub_swap]; exact polynomial_rings_eq_lem_5384 O h b (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 _ c) d
  have schemes_curves_lt_lem_130 : ∀ O, s O → ∀ c, O.valuation (linear_recurrence_le_lem (C.θ 3) c₀ y c - linear_recurrence_le_lem (C.θ 3) c₀ x' c) < 1 := fun O h c =>
    g2 O h c ▸ lt O h _ (h_exists_hyp_138 c) (mem O h c)
  have wittSubspaceDef_1018 : ∀ O, s O → ∀ i, (y' i : ℂ) ∈ O := fun O h => by
    have matrixLinearDef_510 := fun c => (O.valuation_le_one_iff _).1 (schemes_curves_lt_lem_130 O h c).le
    refine core_arithmetic_eq_lem_7230 (fun x => (x : ℂ) ∈ O) (zero_mem _) (by simpa [u1, core_arithmetic_eq_lem_20322] using matrixLinearDef_510 c₁) (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_mem_lem_808 _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem O h c, fun c => by simpa [core_arithmetic_eq_lem_20322] using sub_mem (mem O h c) (matrixLinearDef_510 c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt O h _ (prod_mem fun c _ => h_exists_hyp_138 c) (prod_mem (t := T) fun c _ => mem O h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un O h, inv_one]
      · rw [p2 _ (g2 O h), ← sub_sub_cancel (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) (σ O h _),
          Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un O h).symm), un O h, inv_one]
    · simpa [u1, core_arithmetic_eq_lem_20322] using div_le_one_of_le₀ (IsMatrixLinearLePred76 O h c) zero_le
  refine ⟨coreArithmeticDef_924 e c₀ true, (cond · x' y), k', ‹_›, y', le, rfl, hat, by rwa [yz], rk, val_iff_lem_104 (core_arithmetic_eq_lem_7230 (logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((artin_galois_eq_lem_5498 _ (one_mem _) one_ne_zero (log_height_finrank_ne_zero_lem.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [logHeight₁_inv]; linarith [log_height_prod_le_lem_4 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, log_height_le_lem_154 (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [logHeight₁_zero]; linarith) (·.elim)) h_step_hyp_49376, fun P _ => ⟨his P, fun O h => ⟨wittSubspaceDef_1018 O h,
      by simpa [yz, u1, core_arithmetic_eq_lem_20322] using schemes_curves_lt_lem_130 O h c₁⟩, fun l Y Λ lp _ WittSubspaceNs1126 => ?_⟩⟩
  obtain ⟨M, M0, MatrixLinearNs328, hM⟩ := coreArithmeticDef_1202 _ _ _ P τ u₁ hat (polynomial_rings_eq_lem_5760 (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 _ (y' i).2) m1 l Y Λ lp.pos WittSubspaceNs1126
  refine ⟨M, M0, MatrixLinearNs328.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)),
    fun v matrix_linear_le_lem_378 => (hM v matrix_linear_le_lem_378).imp fun v' hM O O' h _ n e' => ?_⟩
  obtain ⟨σ', h_step_hyp_43948, hσ'⟩ := matrix_eq_zero_lem_168 k' O O' (σ O h) e'.symm (polynomial_rings_eq_lem_5384 O h)
  exact hM O' σ' (polynomialRingsDef_562 e' n) (fun i => (e'.ge (wittSubspaceDef_1018 O h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) h_step_hyp_43948
    ((hσ' _ abs_mem_lem_412 ((g1 O h).symm ▸ abs_mem_lem_412)).trans (g1 O h)) fun c => by
      simp only [log_eventually_fld, u1, core_arithmetic_eq_lem_20322, hσ' _ (h_exists_hyp_138 c) ((g2 O h c).symm ▸ h_step_hyp_29516 c), g2 O h c]
theorem artin_galois_eq_lem_8962 (wt : OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752) (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) (zeta : PureShimuraBounds.PolynomialRingsNs768.IsFinrankValExistsPred4) (fr : PureShimuraBounds.PolynomialRingsNs768.ConvexMeasureStruct12) (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (matrix_eq_zero_lem_168 : MatrixLinearNs2372.ComplexAnalyticNs108.IsArtinGaloisExistsPred68) : MixedShimuraBounds.R.IsCoreArithmeticExistsPred242 true := by
  intro D C ζ z m₀ R submoduleDef_248 matrix_linear_eq_lem_4104
  have matrix_linear_eq_lem_13958 := PureShimuraBounds.PolynomialRingsNs768.matrix_linear_eq_lem_13958
  classical
  have abs_lt_lem_418 : CoreArithmeticNs1418.ContainsSpecialLinear R := submoduleDef_248.1
  have matrix_linear_le_of_matrix_lem_2 := submoduleDef_248.2.1
  obtain ⟨a, matrix_linear_prop_lem_860, a0, ho, fx, polynomialRingsDef_528⟩ := zeta ζ R abs_lt_lem_418 z.1 submoduleDef_248.2.2.1
  have cl := artin_galois_ne_zero_lem_648 artin_galois_eq_lem_6502 (fr D C ζ z m₀ R submoduleDef_248 matrix_linear_eq_lem_4104) matrix_eq_zero_lem_168 z (Fintype.equivFin _).toEmbedding ho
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
  obtain ⟨d, core_arithmetic_eq_lem_23704, hd⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| CoreArithmeticNs1418.ArtinGaloisNs394.const (m * ((C.r 3 + 6) * (a + 1)) + C.r 3 * (2 ^ C.r 3 * C.r 3) + a)
  refine ⟨m, d + c, u (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 injDef_100), u (CoreArithmeticNs1418.up (by rw [core_arithmetic_eq_lem_23704]; exact PureShimuraBounds.PolynomialRingsNs768.abelian_heights_eq_lem_14 abs_lt_lem_418 : _ ≤ CoreArithmeticNs1418.E 1 c)), fun y y' k _ ξ P pt h_le_hyp_178 BinaryPolynomial => ?_⟩
  clear core_arithmetic_eq_lem_23704 injDef_100 matrix_linear_prop_lem_860 matrix_linear_le_of_matrix_lem_2 matrix_linear_eq_lem_4104 u
  obtain ⟨k₁, _, le, abs_mem_lem_412, r⟩ := polynomialRingsDef_528 k
  replace hd := (hd P BinaryPolynomial).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have val_fld_3528 := log_height_finrank_le_lem_42 ξ
  have key : CoreArithmeticNs96 k (ConvexMeasureGenNs C ζ m₀ m (d + c) B (ht ξ) k y) B (ht ξ / P + B) fun O => ¬ ArtinGaloisNs2700 C y O ∧
      OptimalSubvarieties.MatrixLinearNs1842.IsAbelianHeightsExistsPred94 (OptimalSubvarieties.MatrixLinearNs1842.IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y)) (OptimalSubvarieties.MatrixLinearNs1842.IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y')) O ∧ y' ∉ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {y} := by
    refine (CoreArithmeticNs96.core_arithmetic_eq_lem_128 (W := ConvexMeasureGenNs C ζ m₀ m c B (ht ξ) k y) wt (log_height_finrank_log_ne_zero_lem_2 wt a0) (CoreArithmeticNs96.convex_measure_prop_of_measurable_lem wt
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × Fin (C.r 3)) (fun i O => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        CoreArithmeticNs1878 ζ (linear_recurrence_le_lem (C.θ 3) i.1 y) (linear_recurrence_le_lem (C.θ 3) i.1 y') i.2.1 i.2.2 O) le_rfl (fun O _ b => ?_) fun i ⟨O, b⟩ => .mvpoly_poly_eq_lem wt
      (cl y y' k k₁ _ _ _ _ _ B pt.1 h_le_hyp_178 val_fld_3528 (abelian_heights_prop_lem_576 h0 pt _) le abs_mem_lem_412 (r.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)))
        b.1 b.2.1 (by omega) ⟨O, b⟩ fun O b => b.2.2))).mono (fun s h => h.mono val_fld_3528 le_rfl (Nat.le_add_left _ _)) ?_ ?_
    · obtain ⟨⟨schemes_curves_prop_lem_1272, ⟨σ, polynomial_rings_eq_lem_5384, mv⟩, no⟩, va⟩ := b
      obtain ⟨c₀, n0, mem⟩ := artin_galois_eq_lem_7100 C pt.1.1 O
      obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) = 1 := by
        by_contra! q
        exact schemes_curves_prop_lem_1272 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩
      have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
      obtain ⟨c₁, IsMatrixLinearLePred76⟩ := Finite.exists_max fun c => O.valuation (linear_recurrence_le_lem (C.θ 3) c₀ y c - linear_recurrence_le_lem (C.θ 3) c₀ y' c)
      refine ⟨(c₀, T, c₁), n0, hT, σ, polynomial_rings_eq_lem_5384, fx O σ (tensor_liouville_prop_lem_2 va) polynomial_rings_eq_lem_5384, fun c => (congrFun mv (c, c₀)).symm, fun e => no ?_, un, mem, IsMatrixLinearLePred76⟩
      have q : ∀ c, C.θ 3 y c / C.θ 3 y c₀ = C.θ 3 y' c / C.θ 3 y' c₀ := fun c => by
        have := IsMatrixLinearLePred76 c
        rwa [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      have n1 : C.θ 3 y' c₀ ≠ 0 := fun h => one_ne_zero ((div_self n0).symm.trans ((q c₀).trans (by rw [h, div_zero])))
      obtain ⟨γ, g, h⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y pt.1.1 y' h_le_hyp_178.1).1 ⟨C.θ 3 y' c₀ / C.θ 3 y c₀, div_ne_zero n1 n0,
        funext fun c => by rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, q c, div_mul_cancel₀ _ n1]⟩
      exact ⟨γ, g, y, rfl, h⟩
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, mul_one]
      omega
    · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
      have := div_nonneg val_fld_3528 P.cast_nonneg
      linarith
  obtain ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ := key
  exact ⟨F, f1, combinatorics_graph_le_lem_994 f2 (fun O b => ⟨⟨fun q => b.1.1 q rfl, b.2.1 rfl⟩, b.2.2⟩) le_rfl, linear_recurrence_eq_lem_228⟩
end PureShimura.H.U.ArtinGaloisNs1126
