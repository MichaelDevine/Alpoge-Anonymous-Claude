import Proofs.ArtinGalois.UCoreArithmeticNs96
import Proofs.ArtinGalois.ArtinGaloisNs2130ComplexAnalytic130

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField
open NumberField
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m m₀ : ℕ}

theorem matrix_zmod_eq_lem_14 {n l : ℕ} {A B : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 l A B) : matrix_linear_exists_lem_470 l A = matrix_linear_exists_lem_470 l B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Int.cast_sub _ _).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i j)))
theorem matrix_eq_lem_990 {n l : ℕ} (A B : CoreArithmeticNs1920 n ℤ) : matrix_linear_exists_lem_470 l (A * B) = matrix_linear_exists_lem_470 l A * matrix_linear_exists_lem_470 l B := Matrix.map_mul (f := Int.castRingHom _)
theorem coreArithmeticDef_1202 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (fr : ConvexMeasureStruct12) (z : IsArtinGaloisMemPred14 C ζ) (matrix_linear_le_lem_378 : IsPolynomialRingsLtPred34 C) : ∃ c : ℕ, ∀ (I : CoreArithmeticNs30 C m) x S X U N v σ₁ u₁, ArtinGaloisNs1958 I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → IsComplexAnalyticMemPred8 D U (x false) → D.MatrixLinearNs80 U N v → C.SchemesCurvesNs244 σ₁ (x false) (x true) u₁ →
    ∀ l Y (Λ : CoreArithmeticNs428 C ζ m₀ l Y), 0 < l → 2 ≤ Y → ∃ (M : ℕ) (v' : _), 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → ArtinGaloisNs1728 O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      CoreArithmeticNs3660 I Λ (matrix_linear_exists_lem_470 l v) v' X x S O true := by
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  refine ⟨c, fun I x S X U N v σ₁ u₁ hat his t alg matrix_det_le_of_cont_lem hpr m1 l Y Λ convexMeasureDef_642 WittSubspaceNs1126 => ?_⟩
  obtain ⟨M, M0, MatrixLinearNs328, fr⟩ := fr l Y Λ WittSubspaceNs1126
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, matrix_linear_exists_lem_470 l (u₁ l) * matrix_linear_exists_lem_470 l v * matrix_linear_exists_lem_470 l (u' l), M0, MatrixLinearNs328, fun O σ h_eq_hyp_8952 hO polynomial_rings_eq_lem_5384 e f g rel => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := hat.2 true
  obtain ⟨u, mk⟩ := artin_galois_eq_lem_6502 D C ζ z σ I.c₀ _ a1 _ mvpoly_poly_eq_lem_1986 a2 e fun c => by rw [← a3, ← polynomial_rings_eq_lem_3516, f]
  obtain ⟨g', r, h⟩ := Λ.galois_mem_lem_4 σ _ _ u e mk
  obtain ⟨T, q, A, -, PolynomialRingsNs498, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr _ mvpoly_poly_eq_lem_1986 _ O polynomial_rings_eq_lem_4406 h_eq_hyp_8952 (fun c => polynomial_rings_eq_lem_3516 c ▸ hO _) ⟨T, q, by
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
theorem log_height_le_lem_18 (hH : MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct) {k : Type} [Field k] [NumberField k] {y : Fin m → k} {H : ℝ} (h : ∀ i, Height.logHeight₁ (y i) ≤ H) :
    (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) ≤ m * H := by
  simpa using (hH k k _ y).2.2.trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i)
theorem log_height_prod_le_lem_4 {k : Type} [Field k] [NumberField k] {r : ℕ} {u : Fin r → k} {H : ℝ} (h : ∀ c, Height.logHeight₁ (u c) ≤ H)
    (H0 : 0 ≤ H) (T : Finset (Fin r)) : Height.logHeight₁ (∏ c ∈ T, u c) ≤ r * H := by
  have := (Height.logHeight₁_prod_le T u).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => h c)
  rw [nsmul_eq_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by simpa using T.card_le_univ)) H0)
theorem log_sum_le_of_prime_lem_14 {c : ℕ} (c0 : 0 < c) (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ p ∣ c) : ∑ p ∈ s, Real.log p ≤ c :=
  (log_sum_le_of_prime_lem_58 s c0 h).trans (log_le_lem_1356 c0 Nat.lt_two_pow_self.le)

def CoreArithmeticNs1878 (ζ : ℂ) {r : ℕ} (u : Fin r → ℂ) (T : Finset (Fin r)) {k : AlgClosureLoc10} (φ : k →+* ℂ) (c₁ : Fin r) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), O.valuation (p : ℂ) < 1 ∧ ArtinGaloisNs1728 O σ ∧ σ ζ = ζ ∧ (∀ a : k, σ a = φ a) ∧
    σ (u c₁) ≠ u c₁ ∧ O.valuation (∏ c ∈ T, u c) = 1 ∧ (∀ c, u c ∈ O) ∧ ∀ c, O.valuation (u c - σ (u c)) ≤ O.valuation (u c₁ - σ (u c₁))
theorem log_height_finrank_ne_zero_lem_6 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (fr : ConvexMeasureStruct12) (matrix_eq_zero_lem_168 : MatrixLinearNs2372.ComplexAnalyticNs108.IsArtinGaloisExistsPred68) (hH : MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct) (z : IsArtinGaloisMemPred14 C ζ) (matrix_linear_le_lem_378 : IsPolynomialRingsLtPred34 C) (e : MatrixLinearNs1768 (C.r 3) Empty ↪ Fin m)
    {a : ℕ} (ho : WittSubspaceNs114 a ζ) : ∃ c : ℕ, ∀ y (k k₁ : AlgClosureLoc10) [NumberField k₁] η U N v c₀ T (φ : k₁ →+* ℂ) c₁ (s : Finset ℕ) (B : ℕ), C.ArtinGaloisNs846 k y →
    C.PolynomialRingsNs56 k y η → k ≤ k₁ → ζ ∈ k₁ → IsComplexAnalyticMemPred8 D U y → D.MatrixLinearNs80 U N v → C.θ 3 y c₀ ≠ 0 → T ∈ C.𝒯 3 →
    (m * ((C.r 3 + 6) * (a + 1)) + 1) * Module.finrank ℚ k₁ ^ 2 ≤ B → s.Nonempty →
    (∀ p ∈ s, CoreArithmeticNs1878 ζ (linear_recurrence_le_lem (C.θ 3) c₀ y) T φ c₁ p) → ConvexMeasureGenNs C ζ m₀ m c B η y v s := by
  obtain ⟨c, coreArithmeticDef_1202⟩ := coreArithmeticDef_1202 (m := m) (m₀ := m₀) artin_galois_eq_lem_6502 fr z matrix_linear_le_lem_378
  refine ⟨c, fun y k k₁ _ η U N v c₀ T φ c₁ s B core_arithmetic_prop_lem_2620 hs le abs_mem_lem_412 matrix_det_le_of_cont_lem hpr n0 hT hB ⟨p₁, hp₁⟩ hQ => ?_⟩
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
