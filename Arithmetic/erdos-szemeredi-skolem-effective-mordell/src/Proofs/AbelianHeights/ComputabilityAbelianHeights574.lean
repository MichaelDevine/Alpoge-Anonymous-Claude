module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
import Proofs.AbelianHeights.AbelianHeightsLocalNs2LocalLogHeightEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField Height Module AbelianHeightsLocalNs2

private def abelianHeightsDef_574 (N r : ℕ) : ℕ := 2 * N + r + 1

private def abelianHeightsDef_300 (N p r : ℕ) : ℕ := p * (N * N + 2 * abelianHeightsDef_574 N r)

private def abelianHeightsDef_626 (N p r : ℕ) : ℕ := (1 + N) * abelianHeightsDef_300 N p r + N

private def abelianHeightsDef_270 (N p r : ℕ) : ℕ := N * (N + 1) ^ (2 * N) + N * (2 * N * abelianHeightsDef_626 N p r)

private def abelianHeightsDef_806 (N p r : ℕ) : ℕ := p * (N * abelianHeightsDef_270 N p r + 2 * abelianHeightsDef_574 N r)

private def abelianHeightsDef_740 (N p b r : ℕ) : ℕ :=
  b * (N * (abelianHeightsDef_806 N p r + abelianHeightsDef_270 N p r) + 2 * abelianHeightsDef_574 N r)

private def computableDef_12 (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * abelianHeightsDef_574 N r) + abelianHeightsDef_300 N p r + abelianHeightsDef_626 N p r + abelianHeightsDef_806 N p r +
    abelianHeightsDef_740 N p b r

section Computability

variable {α : Type} [Primcodable α] {f g : α → ℕ}

private lemma computable_eq_lem_402 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma computable_eq_lem_344 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma computable_eq_lem_318 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

variable {N m p b r : α → ℕ}

private lemma computable_eq_lem_1262 (hN : Computable N) (hr : Computable r) :
    Computable fun a => abelianHeightsDef_574 (N a) (r a) := by
  unfold abelianHeightsDef_574
  exact computable_eq_lem_402 (computable_eq_lem_402 (computable_eq_lem_344 (Computable.const 2) hN) hr)
    (Computable.const 1)

private lemma computable_eq_lem_450 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => abelianHeightsDef_300 (N a) (p a) (r a) := by
  unfold abelianHeightsDef_300
  exact computable_eq_lem_344 hp (computable_eq_lem_402 (computable_eq_lem_344 hN hN)
    (computable_eq_lem_344 (Computable.const 2) (computable_eq_lem_1262 hN hr)))

private lemma computable_eq_lem_1136 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => abelianHeightsDef_626 (N a) (p a) (r a) := by
  unfold abelianHeightsDef_626
  exact computable_eq_lem_402 (computable_eq_lem_344 (computable_eq_lem_402 (Computable.const 1) hN)
    (computable_eq_lem_450 hN hp hr)) hN

private lemma computable_eq_lem_1122 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => abelianHeightsDef_270 (N a) (p a) (r a) := by
  unfold abelianHeightsDef_270
  exact computable_eq_lem_402 (computable_eq_lem_344 hN (computable_eq_lem_318
    (computable_eq_lem_402 hN (Computable.const 1)) (computable_eq_lem_344 (Computable.const 2) hN)))
    (computable_eq_lem_344 hN (computable_eq_lem_344 (computable_eq_lem_344 (Computable.const 2) hN)
      (computable_eq_lem_1136 hN hp hr)))

private lemma computable_eq_lem_764 (hN : Computable N) (hp : Computable p)
    (hr : Computable r) : Computable fun a => abelianHeightsDef_806 (N a) (p a) (r a) := by
  unfold abelianHeightsDef_806
  exact computable_eq_lem_344 hp (computable_eq_lem_402
    (computable_eq_lem_344 hN (computable_eq_lem_1122 hN hp hr))
    (computable_eq_lem_344 (Computable.const 2) (computable_eq_lem_1262 hN hr)))

private lemma computable_eq_lem_852 (hN : Computable N) (hp : Computable p) (hb : Computable b)
    (hr : Computable r) : Computable fun a => abelianHeightsDef_740 (N a) (p a) (b a) (r a) := by
  unfold abelianHeightsDef_740
  exact computable_eq_lem_344 hb (computable_eq_lem_402 (computable_eq_lem_344 hN (computable_eq_lem_402
    (computable_eq_lem_764 hN hp hr) (computable_eq_lem_1122 hN hp hr)))
    (computable_eq_lem_344 (Computable.const 2) (computable_eq_lem_1262 hN hr)))

private lemma computable_eq_lem_1058 (hN : Computable N) (hm : Computable m)
    (hp : Computable p) (hb : Computable b) (hr : Computable r) :
    Computable fun a => computableDef_12 (N a) (m a) (p a) (b a) (r a) := by
  unfold computableDef_12
  exact computable_eq_lem_402 (computable_eq_lem_402 (computable_eq_lem_402 (computable_eq_lem_402
    (computable_eq_lem_344 hm (computable_eq_lem_402 (Computable.const 0)
      (computable_eq_lem_344 (Computable.const 2) (computable_eq_lem_1262 hN hr))))
    (computable_eq_lem_450 hN hp hr)) (computable_eq_lem_1136 hN hp hr))
    (computable_eq_lem_764 hN hp hr)) (computable_eq_lem_852 hN hp hb hr)

end Computability

private lemma abelian_heights_prop_of_abs_lem {c₀ coreArithmeticDef_1042 FP IsFinrankExistsPred178 FS MatrixLinearNs1232 : ℕ → ℕ}
    (h_step_hyp_53352 : IsLogHeightPadicValFinrankExistsPred c₀ coreArithmeticDef_1042) (h_step_hyp_34954 : IsPrimeSpectrumLogHeightIdealExistsPred FP)
    (h_step_hyp_43508 : IsPrimeSpectrumIdealFinrankExistsPred2 IsFinrankExistsPred178) (h_step_hyp_31478 : IsExpNormEqZeroPred FS)
    (h_step_hyp_1614 : IsLogHeightDiscrFinrankEqZeroPred MatrixLinearNs1232) {𝒞 : Cone} {N g d K C₀ : ℕ} (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hsize : 𝒞.AbelianHeightsNs38 N) (hg : g ≤ N) (hd : d ≤ N) (hK : K ≤ N) (hC₀ : C₀ ≤ N)
    {E h_step_hyp_36252 ConvexMeasureGenNs LinearRecurrenceNatNs8 CoreArithmeticNs1612 LinearRecurrenceNs138 CA C : ℝ} (hE : E = 2 * N + MatrixLinearNs1232 N + 1)
    (h_step_hyp_3598 : h_step_hyp_36252 = |(coreArithmeticDef_1042 N : ℝ)| * (0 + 2 * E)) (h_step_hyp_9172 : ConvexMeasureGenNs = |(FP N : ℝ)| * (N * N + 2 * E))
    (h_mvpoly_poly_ne_zero_hyp_6 : LinearRecurrenceNatNs8 = (1 + N) * ConvexMeasureGenNs + N)
    (h_le_hyp_8244 : CoreArithmeticNs1612 = ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) + N * (2 * N * LinearRecurrenceNatNs8))
    (hCs : LinearRecurrenceNs138 = |(FP N : ℝ)| * (N * CoreArithmeticNs1612 + 2 * E))
    (hCA : CA = |(IsFinrankExistsPred178 N : ℝ)| * (N * (LinearRecurrenceNs138 + CoreArithmeticNs1612) + 2 * E)) (hC : h_step_hyp_36252 + ConvexMeasureGenNs + LinearRecurrenceNatNs8 + LinearRecurrenceNs138 + CA ≤ C) :
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : CoreArithmeticNs3828 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y → D.IsSumNeZeroPred2 g t y → D.IsExpNormExistsPred14 C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.IsPolyPrimeSpectrumIdealMemPred S n t y →
      ∑ q ∈ S, Real.log q ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      ∃ IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L', IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y ∧ IsMvpolyPolyExistsPred176.IsPadicValSubmoduleExistsPred S (c₀ N) t y ∧
        logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.val_fld_3814] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        logHeight ![(1 : L), IsMvpolyPolyExistsPred176.mvpolyPolyDef_720] / finrank ℚ L ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        logHeight ![(1 : L), IsMvpolyPolyExistsPred176.s / D.s] / finrank ℚ L ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1)) ∧
        logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.G] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.A f] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1) := by
  have h_eq_hyp_9294 := (h_step_hyp_53352 N d hd).2
  have hD := h_step_hyp_1614 𝒞 N d hsize hd
  have h_finrank_le_hyp_28 := h_step_hyp_31478 𝒞 N hsize
  obtain ⟨-, -, -, -, -, -, h_le_hyp_7372, h_le_hyp_1516, h_nat_deg_lt_hyp_10, -, h_step_hyp_13564, -, h_le_hyp_8788, -, -⟩ := hsize
  have h_eq_hyp_274 := h_step_hyp_34954 N d 𝒞.θ hd h_le_hyp_7372
  have h_eq_hyp_9354 := h_step_hyp_34954 N d 𝒞.Φ hd h_nat_deg_lt_hyp_10
  have hB := h_step_hyp_43508 N d g 𝒞.Φ hd hg h_nat_deg_lt_hyp_10
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_det_le_hyp : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have h_le_hyp_4284 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg C₀
  have h_card_le_hyp_206 : (Fintype.card 𝒞.θ : ℝ) ≤ N := by exact_mod_cast h_le_hyp_7372
  have h_card_le_hyp_278 : (Fintype.card 𝒞.Φ : ℝ) ≤ N := by exact_mod_cast h_nat_deg_lt_hyp_10
  have h_card_hyp_180 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
  have h_mem_hyp_3984 : (Fintype.card (𝒞.θ ⊕ 𝒞.η) : ℝ) ≤ 2 * N := by exact_mod_cast h_card_hyp_180
  have h_step_hyp_4904 : 0 ≤ E := by rw [hE]; positivity
  have h_le_hyp_356 : 0 ≤ h_step_hyp_36252 := by rw [h_step_hyp_3598]; exact mul_nonneg (abs_nonneg _) (by linarith)
  have h_le_hyp_6408 : 0 ≤ ConvexMeasureGenNs := by
    rw [h_step_hyp_9172]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg val_fld_4070 val_fld_4070) (by linarith))
  have h_le_hyp_4082 : 0 ≤ LinearRecurrenceNatNs8 := by rw [h_mvpoly_poly_ne_zero_hyp_6]; exact add_nonneg (mul_nonneg (by linarith) h_le_hyp_6408) val_fld_4070
  have h_le_hyp_9540 : (0 : ℝ) ≤ ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_12774 : 0 ≤ CoreArithmeticNs1612 := by
    rw [h_le_hyp_8244]; exact add_nonneg h_le_hyp_9540 (mul_nonneg val_fld_4070 (mul_nonneg (by linarith) h_le_hyp_4082))
  have h_le_hyp_10382 : 0 ≤ LinearRecurrenceNs138 := by
    rw [hCs]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg val_fld_4070 h_le_hyp_12774) (by linarith))
  have h_le_hyp_14510 : 0 ≤ CA := by
    rw [hCA]
    exact mul_nonneg (abs_nonneg _)
      (add_nonneg (mul_nonneg val_fld_4070 (add_nonneg h_le_hyp_10382 h_le_hyp_12774)) (by linarith))
  have h_step_hyp_9670 : (K : ℝ) + |(MatrixLinearNs1232 N : ℝ)| ≤ E := by
    have hKN : (K : ℝ) ≤ N := by exact_mod_cast hK
    rw [abs_of_nonneg (Nat.cast_nonneg _), hE]
    linarith
  have h_step_hyp_22614 : (C₀ : ℝ) + 1 ≤ E := by
    rw [hE]
    linarith [(Nat.cast_nonneg (MatrixLinearNs1232 N) : (0 : ℝ) ≤ MatrixLinearNs1232 N)]
  intro L L' _ _ _ _ _ t y D n S h_step_hyp_58940 hvalid _ matrix_linear_exists_lem_288 hSp _ h_log_sum_mem_hyp_26
  obtain ⟨IsPolyCoeffNatDegLePred6, hgen, hrel, -, matrix_linear_exists_lem_1318, ⟨f₀, hf₀⟩, hdisc⟩ := h_step_hyp_58940
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have matrix_eq_zero_lem_168 : 0 ≤ logHeightFinrankDef_4 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, logHeightFinrankDef_4 t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at matrix_linear_exists_lem_288 h_log_sum_mem_hyp_26 hdisc ⊢
  have h_le_hyp_7142 : 1 ≤ Λ := by linarith
  have h_le_hyp_6862 : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have h_finrank_le_hyp_44 : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) IsPolyCoeffNatDegLePred6
  have h_finrank_le_hyp_120 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_finrank_le_hyp_136 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have h_log_abs_le_hyp_2 := discr_log_abs_le_lem_12 L
  have h_log_abs_le_hyp_10 := discr_log_abs_le_lem_12 L'
  have h_finrank_le_hyp_168 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (MatrixLinearNs1232 N : ℝ)]) h_le_hyp_6862)
  have h_log_sum_mem_hyp_16 : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right h_step_hyp_22614 h_le_hyp_6862
    nlinarith
  have h_log_abs_hyp_4 : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' IsPolyCoeffNatDegLePred6 t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold logHeightFinrankDef_4
      field_simp
    have h_prod_hyp_16 : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg h_finrank_le_hyp_120.le h_le_hyp_6862
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_finrank_le_hyp_120).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self (MatrixLinearNs1232 N : ℝ)) P
    have MatrixLinearNs2338 := le_mul_of_one_le_right (mul_nonneg (abs_nonneg (MatrixLinearNs1232 N : ℝ)) P) matrix_linear_eq_zero_lem_1192
    have MatrixLinearNs224 := mul_le_mul_of_nonneg_right h_step_hyp_9670 (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ h_finrank_le_hyp_136, h_prod_hyp_16]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have h_log_sum_mem_hyp_10 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact log_prime_sum_mem_lem_6 S hSp
  have h_step_hyp_9802 : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have h_diff_hyp : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, h_step_hyp_26250, -, h_step_hyp_25792, h_log_height_hyp_22⟩ := h_eq_hyp_9294 L h_finrank_le_hyp_44 S'
  obtain ⟨θ', h_step_hyp_51298, -, h_step_hyp_44858, h_step_hyp_34476⟩ := h_eq_hyp_9294 L' IsPolyCoeffNatDegLePred6 S'
  rw [h_log_sum_mem_hyp_10] at h_log_height_hyp_22 h_step_hyp_34476
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs matrix_linear_exists_lem_1318) (congr_fun h a₀)
  obtain ⟨l, h_ne_zero_hyp_608, h_integral_hyp_52, h_step_hyp_40318, hlh⟩ := h_eq_hyp_274 L h_finrank_le_hyp_44 (fun a => D.s * t a) hu S'
  rw [h_log_sum_mem_hyp_10] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using h_integral_hyp_52 a
  set x := 𝒞.wittPolyDef (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, witt_subspace_eq_lem_3406, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero h_ne_zero_hyp_608 hDs)))
  obtain ⟨σ, h_le_hyp_11494, h_step_hyp_63012, h_step_hyp_36264, h_le_hyp_13238⟩ := h_eq_hyp_9354 L' IsPolyCoeffNatDegLePred6 _ hWx S'
  rw [h_log_sum_mem_hyp_10] at h_le_hyp_13238
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [h_le_hyp_11494] using this
  obtain ⟨A, h_sum_hyp_230, hAint, h_step_hyp_20170⟩ := hB L' IsPolyCoeffNatDegLePred6 _ S' hω h_step_hyp_63012 h_step_hyp_36264
  rw [h_log_sum_mem_hyp_10] at h_step_hyp_20170
  have h_mem_hyp_2646 : logHeight ![(1 : L), l] / finrank ℚ L ≤ ConvexMeasureGenNs * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ C₀ * Λ := fun a => by
      rw [← log_height_finrank_eq_lem_74 (L' := L')]
      exact matrix_linear_exists_lem_288 (Sum.inl a)
    have hX := card_sum_le_lem_86 hb
    have h_card_le_hyp_314 : (Fintype.card 𝒞.θ : ℝ) * (C₀ * Λ) ≤ N * N * Λ := by
      have h1 : (Fintype.card 𝒞.θ : ℝ) * C₀ ≤ N * N := mul_le_mul h_card_le_hyp_206 h_det_le_hyp h_le_hyp_4284 val_fld_4070
      have := mul_le_mul_of_nonneg_right h1 h_le_hyp_6862
      linarith
    have h := abs_le_lem_2080 h_finrank_le_hyp_120 (Finset.sum_nonneg fun a _ => logHeight_nonneg _) h_log_abs_le_hyp_2
      h_diff_hyp hlh (a := N * N) (hX.trans h_card_le_hyp_314) h_finrank_le_hyp_168 h_log_sum_mem_hyp_16
    rw [h_step_hyp_9172]
    exact h
  have h_log_height_hyp_4 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ ConvexMeasureGenNs * Λ := by
    rw [log_height_finrank_eq_lem_74]
    exact h_mem_hyp_2646
  have h_log_height_hyp_2 : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ LinearRecurrenceNatNs8 * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.mvpolyPolyIdealDef v * D.core_arithmetic_nonempty_lem t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.wittPolyDef, CoreArithmeticNs3828.core_arithmetic_nonempty_lem, Cone.mvpolyPolyIdealDef, mul_pow, mul_assoc]
    have hw : (𝒞.mvpolyPolyIdealDef v : ℝ) ≤ 1 + N := by
      rcases v with a | j
      · simp only [Cone.mvpolyPolyIdealDef, Sum.elim_inl, Nat.cast_one]
        linarith
      · simp only [Cone.mvpolyPolyIdealDef, Sum.elim_inr]
        have := (Nat.cast_le (α := ℝ)).mpr (h_step_hyp_13564 j)
        linarith
    have h1 := log_height_le_lem_86 (algebraMap L L' l ^ 𝒞.mvpolyPolyIdealDef v) (D.core_arithmetic_nonempty_lem t y v)
    rw [log_height_eq_lem_42] at h1
    have h2 := (div_le_iff₀ h_finrank_le_hyp_136).mp (matrix_linear_exists_lem_288 v)
    have PolynomialRingsNs1186 := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_finrank_le_hyp_136).mp h_log_height_hyp_4)
      (Nat.cast_nonneg (𝒞.mvpolyPolyIdealDef v))
    have MatrixLinearNs1124 := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg h_le_hyp_6408 h_le_hyp_6862) h_finrank_le_hyp_136.le)
    have PolynomialRingsNs2176 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_det_le_hyp h_le_hyp_6862) h_finrank_le_hyp_136.le
    rw [e, div_le_iff₀ h_finrank_le_hyp_136, h_mvpoly_poly_ne_zero_hyp_6]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] / finrank ℚ L' ≤ CoreArithmeticNs1612 * Λ := fun f => by
    have h := log_height_finrank_le_of_mvpoly_poly_lem_2 (𝒞.W f) L' x
    have hBf := log_supp_le_of_mvpoly_poly_lem_8 (𝒞.W f) N (h_le_hyp_8788 f).1 (h_le_hyp_8788 f).2 h_card_hyp_180
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (LinearRecurrenceNatNs8 * Λ) * finrank ℚ L' := by
      have := card_sum_le_lem_86 (d := (finrank ℚ L' : ℝ)) h_log_height_hyp_2
      rwa [div_le_iff₀ h_finrank_le_hyp_136] at this
    have hs' := mul_le_mul_of_nonneg_right h_mem_hyp_3984 (mul_nonneg (mul_nonneg h_le_hyp_4082 h_le_hyp_6862) h_finrank_le_hyp_136.le)
    have h_tot_deg_le_hyp_12 : ((𝒞.W f).totalDegree : ℝ) ≤ N := by exact_mod_cast (h_le_hyp_8788 f).1
    have CoreArithmeticNs3954 : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        N * (2 * N * (LinearRecurrenceNatNs8 * Λ * finrank ℚ L')) :=
      mul_le_mul h_tot_deg_le_hyp_12 (by linarith) (Finset.sum_nonneg fun v _ => logHeight_nonneg _) val_fld_4070
    have G2 : (finrank ℚ L' : ℝ) * Real.log (1 + ∑ d ∈ (𝒞.W f).support, |((𝒞.W f).coeff d : ℝ)|) ≤
        finrank ℚ L' * (((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) * Λ) :=
      mul_le_mul_of_nonneg_left (hBf.trans (le_mul_of_one_le_right h_le_hyp_9540 h_le_hyp_7142)) h_finrank_le_hyp_136.le
    rw [div_le_iff₀ h_finrank_le_hyp_136, h_le_hyp_8244]
    linarith
  have h_log_height_hyp_40 : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ LinearRecurrenceNs138 * Λ := by
    have hX := card_sum_le_lem_86 hW
    have h_card_le_hyp_326 : (Fintype.card 𝒞.Φ : ℝ) * (CoreArithmeticNs1612 * Λ) ≤ N * CoreArithmeticNs1612 * Λ := by
      have := mul_le_mul_of_nonneg_right h_card_le_hyp_278 (mul_nonneg h_le_hyp_12774 h_le_hyp_6862)
      linarith
    have h := abs_le_lem_2080 h_finrank_le_hyp_136 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_log_abs_le_hyp_10
      h_diff_hyp h_le_hyp_13238 (a := N * CoreArithmeticNs1612) (hX.trans h_card_le_hyp_326) h_log_abs_hyp_4 h_log_sum_mem_hyp_16
    rw [hCs]
    exact h
  have h_log_height_hyp_6 : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (LinearRecurrenceNs138 + CoreArithmeticNs1612) * Λ := fun f => by
    have h1 := log_height_le_lem_86 σ (aeval x (𝒞.W f))
    have h2 := h_log_height_hyp_40
    have h3 := hW f
    rw [div_le_iff₀ h_finrank_le_hyp_136] at h2 h3 ⊢
    linarith
  have h_step_hyp_146 : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := card_sum_le_lem_86 h_log_height_hyp_6
    have h_card_le_hyp_326 : (Fintype.card 𝒞.Φ : ℝ) * ((LinearRecurrenceNs138 + CoreArithmeticNs1612) * Λ) ≤ N * (LinearRecurrenceNs138 + CoreArithmeticNs1612) * Λ := by
      have := mul_le_mul_of_nonneg_right h_card_le_hyp_278 (mul_nonneg (add_nonneg h_le_hyp_10382 h_le_hyp_12774) h_le_hyp_6862)
      linarith
    have h := abs_le_lem_2080 h_finrank_le_hyp_136 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_log_abs_le_hyp_10
      h_diff_hyp (h_step_hyp_20170 f) (a := N * (LinearRecurrenceNs138 + CoreArithmeticNs1612)) (hX.trans h_card_le_hyp_326) h_log_abs_hyp_4 h_log_sum_mem_hyp_16
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ h_step_hyp_36252 + ConvexMeasureGenNs + LinearRecurrenceNatNs8 + LinearRecurrenceNs138 + CA → c * Λ ≤ C * Λ :=
    fun hc => mul_le_mul_of_nonneg_right (hc.trans hC) h_le_hyp_6862
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨h_step_hyp_51298, h_step_hyp_26250, mul_ne_zero h_ne_zero_hyp_608 hDs, inv_ne_zero h_le_hyp_11494, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => h_step_hyp_25792 _ (h_step_hyp_9802 q hq)⟩, ⟨θ', rfl, fun q hq => h_step_hyp_44858 _ (h_step_hyp_9802 q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h_sum_hyp_230, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => val_le_of_prime_spectrum_lem_26 w ((hsS a).algebraMap), ?_⟩
    exact val_exists_of_prime_spectrum_ideal_lem (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (h_step_hyp_40318 _ (h_step_hyp_9802 q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact val_le_of_prime_spectrum_lem_26 w ((h_finrank_le_hyp_28 L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (h_step_hyp_9802 q hq) w hw
  · intro w hw
    have h_step_hyp_12938 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : CoreArithmeticNs3828 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, CoreArithmeticNs3828.omega, CoreArithmeticNs3828.core_arithmetic_nonempty_lem, div_inv_eq_mul, mul_comm]
    simp only [h_step_hyp_12938]
    exact ⟨fun f => val_le_of_prime_spectrum_lem_26 w (h_step_hyp_63012 f), h_step_hyp_36264 _ (h_step_hyp_9802 q hq) w hw⟩
  · have h := abs_le_lem_2080 h_finrank_le_hyp_136 le_rfl h_log_abs_le_hyp_10 h_diff_hyp (X := 0) (C := coreArithmeticDef_1042 N) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ (coreArithmeticDef_1042 N : ℝ) * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_step_hyp_34476)
      (by simp) h_log_abs_hyp_4 h_log_sum_mem_hyp_16
    rw [← h_step_hyp_3598] at h
    exact h.trans (hle (by linarith))
  · have h := abs_le_lem_2080 h_finrank_le_hyp_120 le_rfl h_log_abs_le_hyp_2 h_diff_hyp (X := 0) (C := coreArithmeticDef_1042 N) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ (coreArithmeticDef_1042 N : ℝ) * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_log_height_hyp_22)
      (by simp) h_finrank_le_hyp_168 h_log_sum_mem_hyp_16
    rw [← h_step_hyp_3598] at h
    exact h.trans (hle (by linarith))
  · change logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact h_mem_hyp_2646.trans (hle (by linarith))
  · exact fun v => (h_log_height_hyp_2 v).trans (hle (by linarith))
  · change logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [log_height_eq_lem_44]
    exact h_log_height_hyp_40.trans (hle (by linarith))
  · exact fun f => (h_step_hyp_146 f).trans (hle (by linarith))

theorem computable_abs_eq_lem_12 : IsWittSubspaceEqPred1172 := by
  rintro ⟨c₀, coreArithmeticDef_1042, h_computable_hyp_24, h_step_hyp_59010, h_step_hyp_53352⟩ ⟨FP, h_step_hyp_2466, h_step_hyp_34954⟩ ⟨IsFinrankExistsPred178, h_step_hyp_54314, h_step_hyp_43508⟩ ⟨FS, -, h_step_hyp_31478⟩ ⟨MatrixLinearNs1232, h_step_hyp_45238, h_step_hyp_1614⟩
  refine ⟨c₀, fun N => computableDef_12 N (coreArithmeticDef_1042 N) (FP N) (IsFinrankExistsPred178 N) (MatrixLinearNs1232 N), h_computable_hyp_24,
    computable_eq_lem_1058 Computable.id h_step_hyp_59010 h_step_hyp_2466 h_step_hyp_54314 h_step_hyp_45238, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α hsize hg hd hK hC₀
  have h_step_hyp_12104 : |(FP N : ℝ)| = FP N := abs_of_nonneg (Nat.cast_nonneg _)
  have h_step_hyp_48964 : |(IsFinrankExistsPred178 N : ℝ)| = IsFinrankExistsPred178 N := abs_of_nonneg (Nat.cast_nonneg _)
  have prop_fld_480 : |(coreArithmeticDef_1042 N : ℝ)| = coreArithmeticDef_1042 N := abs_of_nonneg (Nat.cast_nonneg _)
  refine ⟨(h_step_hyp_53352 N d hd).1, abelian_heights_prop_of_abs_lem h_step_hyp_53352 h_step_hyp_34954 h_step_hyp_43508 h_step_hyp_31478 h_step_hyp_1614 a₀ α hsize hg hd
    hK hC₀ (E := abelianHeightsDef_574 N (MatrixLinearNs1232 N)) (ConvexMeasureGenNs := abelianHeightsDef_300 N (FP N) (MatrixLinearNs1232 N))
    (LinearRecurrenceNatNs8 := abelianHeightsDef_626 N (FP N) (MatrixLinearNs1232 N)) (CoreArithmeticNs1612 := abelianHeightsDef_270 N (FP N) (MatrixLinearNs1232 N))
    (LinearRecurrenceNs138 := abelianHeightsDef_806 N (FP N) (MatrixLinearNs1232 N)) (CA := abelianHeightsDef_740 N (FP N) (IsFinrankExistsPred178 N) (MatrixLinearNs1232 N))
    (by unfold abelianHeightsDef_574; push_cast; ring) rfl
    (by rw [h_step_hyp_12104]; unfold abelianHeightsDef_300; push_cast; ring) (by unfold abelianHeightsDef_626; push_cast; ring)
    (by unfold abelianHeightsDef_270; push_cast; ring) (by rw [h_step_hyp_12104]; unfold abelianHeightsDef_806; push_cast; ring)
    (by rw [h_step_hyp_48964]; unfold abelianHeightsDef_740; push_cast; ring)
    (le_of_eq (by rw [prop_fld_480]; unfold computableDef_12; push_cast; ring))⟩

end Arithmetic2.AbelianHeights
