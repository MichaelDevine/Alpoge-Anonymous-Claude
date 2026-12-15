module
public import Proofs.WittSubspace.MatrixLinearNs2836MatrixStruct28
public import Proofs.AbelianHeights.LogHeightDiscr
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module PolynomialRingsNs1904

namespace AbelianHeightsNs88

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {s s' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 s P) (hs : s ≤ s') :
    Bounded2 s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem abelian_heights_prop_of_mvpoly_poly_lem_40 {σ : Type} {s s' : ℕ} {I : Ideal (MvPolynomial σ ℤ)} (h : ArtinGaloisNs1256.ArtinGaloisNs2364 s I)
    (hs : s ≤ s') : ArtinGaloisNs1256.ArtinGaloisNs2364 s' I := by
  obtain ⟨f, hf, h_mem_hyp_2074⟩ := h
  refine ⟨fun j => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < s
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, witt_subspace_prop_of_mvpoly_poly_lem_190 (hf _).2 hs⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded2]⟩
  · obtain ⟨a, ha⟩ := h_mem_hyp_2074 F hF
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hs
    have hsub : Ideal.span (Set.range f) ≤
        Ideal.span (Set.range fun j : Fin s' => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0) := by
      apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, lt_of_lt_of_le j.2 hs⟩, by simp [j.2]⟩
    refine ⟨a, ?_⟩
    rw [hk, mul_pow, mul_comm, ← smul_smul]
    exact nsmul_mem (hsub ha) _

private theorem polynomial_rings_prop_lem_1226 {𝒞 : Cone} {g : ℕ} {𝓗 : WittSubspaceLawsNs2 𝒞 g} {s s' : ℕ} (h : 𝓗.Sized2 s) (hs : s ≤ s') :
    𝓗.Sized2 s' where
  matrix_linear_le_lem_2140 := h.matrix_linear_le_lem_2140.trans hs
  forms := ⟨fun f => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.forms.1 f) hs, fun E => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.forms.2.1 E) hs,
    fun a e e' c => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.forms.2.2.1 a e e' c) hs, fun α => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.forms.2.2.2 α) hs⟩
  generated := abelian_heights_prop_of_mvpoly_poly_lem_40 h.generated hs
  integral y := by
    obtain ⟨q, hq, hb, hI⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hs, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (hb.2 k) hs⟩, hI⟩

private theorem abelian_heights_prop_lem_482 {𝒞 : Cone} {g : ℕ} {𝓗 : WittSubspaceLawsNs2 𝒞 g} {N s s' : ℕ} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {y : 𝒞.θ → L} {x : 𝒞.θ ⊕ 𝒞.η → L'} {a₀ : 𝒞.θ}
    {E₀ : Fin g → 𝓗.E} (h : 𝓗.CoreArithmeticNs3170 N s y x a₀ E₀) (hs : s ≤ s') : 𝓗.CoreArithmeticNs3170 N s' y x a₀ E₀ := by
  have hs' : (s : ℝ) ≤ s' := by exact_mod_cast hs
  have hr : (s : ℝ) * finrank ℚ L' ≤ s' * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)
  have hy : 0 ≤ Real.log |(discr L : ℝ)| + logHeight y + 1 := by
    have := discr_abs_le_lem_22 L
    have := logHeight_nonneg y
    linarith
  exact ⟨h.degree.trans hs, h.base, h.one, h.isOpen, h.ne_zero, h.injective, h.frames.trans (by linarith),
    h.IsMvpolyPolySubmoduleExistsPred18.trans (by linarith), fun D hD Ψ hΨ hh => le_trans (by linarith) (h.positive D hD Ψ hΨ hh),
    h.polynomial_rings_eq_lem_5214.trans (by linarith), h.discriminant.trans (mul_le_mul_of_nonneg_right hs' hy)⟩

private theorem abelian_heights_le_lem_6 {G : ℕ → ℕ} (hG : V.EffectiveForm.CoreArithmeticNs3170 G) {g n M d s : ℕ} (hs : s ≤ G (g + M + G (g + M))) :
    G (G (s + matrix_linear_le_lem_536 g n + d) + G s + n) ≤ G^[11] (g + n + M + d) := by
  have hB : g + n + M + d + 2 ≤ G^[1] (g + n + M + d) := by
    rw [Function.iterate_one]; exact hG.witt_subspace_le_lem_236 _
  have h0 : g + M ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hd : d ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hn : n ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hg1 : g + 1 ≤ G^[1] (g + n + M + d) := by omega
  have hn1 : n + 1 ≤ G^[1] (g + n + M + d) := by omega
  have h1 : G (g + M) ≤ G^[1] (g + n + M + d) := hG.abelian_heights_le_lem_2 h0
  have h2 : g + M + G (g + M) ≤ G^[2] (g + n + M + d) := hG.log_le_lem_14 (hG.up h0 (by norm_num)) h1
  have h3 : s ≤ G^[3] (g + n + M + d) := hs.trans (hG.abelian_heights_le_lem_2 h2)
  have h_le_hyp_11280 : 100 ≤ G^[3] (g + n + M + d) := hG.up ((by norm_num : 100 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 _)) (by norm_num)
  have hsq : (g + 1) ^ 2 ≤ G^[3] (g + n + M + d) := by
    rw [sq]; exact hG.tensor_liouville_le_lem_8 (i := 2) (hG.up hg1 (by norm_num)) (hG.up hg1 (by norm_num))
  have h4 : 100 * (g + 1) ^ 2 ≤ G^[4] (g + n + M + d) := hG.tensor_liouville_le_lem_8 (i := 3) h_le_hyp_11280 hsq
  have hN : matrix_linear_le_lem_536 g n ≤ G^[5] (g + n + M + d) := hG.tensor_liouville_le_lem_8 (i := 4) h4 (hG.up hn1 (by norm_num))
  have core_arithmetic_eq_lem_23628 : s + matrix_linear_le_lem_536 g n ≤ G^[6] (g + n + M + d) := hG.log_le_lem_14 (i := 5) (hG.up h3 (by norm_num)) hN
  have h7 : s + matrix_linear_le_lem_536 g n + d ≤ G^[7] (g + n + M + d) := hG.log_le_lem_14 (i := 6) core_arithmetic_eq_lem_23628 (hG.up hd (by norm_num))
  have h_dvd_hyp_98 : G (s + matrix_linear_le_lem_536 g n + d) ≤ G^[8] (g + n + M + d) := hG.abelian_heights_le_lem_2 h7
  have h_eq_hyp_1048 : G s ≤ G^[4] (g + n + M + d) := hG.abelian_heights_le_lem_2 h3
  have h_eq_hyp_32 : G (s + matrix_linear_le_lem_536 g n + d) + G s ≤ G^[9] (g + n + M + d) := hG.log_le_lem_14 (i := 8) h_dvd_hyp_98 (hG.up h_eq_hyp_1048 (by norm_num))
  have h_step_hyp_48100 : G (s + matrix_linear_le_lem_536 g n + d) + G s + n ≤ G^[10] (g + n + M + d) :=
    hG.log_le_lem_14 (i := 9) h_eq_hyp_32 (hG.up hn (by norm_num))
  exact hG.abelian_heights_le_lem_2 h_step_hyp_48100

private theorem polynomial_rings_le_lem_14 (hL : PolynomialRingsNs730) {M₁ : ℕ → ℕ} {M₂ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : V.EffectiveForm.CoreArithmeticNs3170 G)
    (hC : IsWittSubspaceExistsPred92 G M₁) (hR : IsMvpolyPolyExistsPred168 G) (hS : IsWittSubspaceEqPred56 G) (h_step_hyp_6162 : IsWittSubspaceExistsPred272 G)
    (hP : IsAbsExistsPred316 M₂ G) (hA : CoreArithmeticNs3806 G) {g n M : ℕ} (hg : 2 ≤ g) (hM : 0 < M)
    (hdvd : M₁ g * M₂ g (matrix_linear_le_lem_536 g n) ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : CoreArithmeticNs3768 g M → L}
    (hy : IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y) :
    2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
      (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
  have hD := discr_abs_le_lem_22 L
  have hK : (0 : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    have : (0 : ℝ) ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext h)
  set y₁ : CoreArithmeticNs3768 g M → L := (y c₀)⁻¹ • y with hy₁
  have hh₁ : logHeight y₁ = logHeight y := logHeight_smul_eq_logHeight y (inv_ne_zero hc₀)
  have hp₁ : IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y₁ := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ * i (y c₀), funext fun c => ?_⟩
    rw [hκ]
    simp only [hy₁, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [mul_assoc, mul_inv_cancel_left₀ ((map_ne_zero i).mpr hc₀)]
  have matrix_linear_le_lem_796 : y₁ c₀ = 1 := by simp [hy₁, hc₀]
  have hM₁ : M₁ g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hM₂ : M₂ g (matrix_linear_le_lem_536 g n) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨h_step_hyp_24042, hcone⟩ := (hC g hg).2 M hM hM₁
  obtain ⟨s, hs₀, hsle, T, hT⟩ := hcone (G (g + M))
  obtain ⟨R, h_step_hyp_16080⟩ := hR g M hM (dvd_trans (by norm_num) h_step_hyp_24042.2.2.1)
  have hRs : IsMvpolyPolyPropPred154 s R := fun a e e' =>
    ⟨fun c => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 ((h_step_hyp_16080 a e e').1 c).1 hs₀, ((h_step_hyp_16080 a e e').1 c).2⟩, (h_step_hyp_16080 a e e').2⟩
  obtain ⟨f, -, -, -, hα⟩ := hT.artin_galois_iff_of_mvpoly_poly_lem_72
  choose wittSubspaceDef_592 U hU using fun α => (hα α).2
  have hUs : ∀ α, Bounded2 s (U α) ∧ ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • U α := fun α =>
    ⟨(hU α).2.2.1, wittSubspaceDef_592 α, (hU α).1.choose, (hU α).1.choose_spec, (hU α).2.1⟩
  have h_step_hyp_45532 : (mvpolyPolyDef_358 T R U).Sized2 (G s) := hS g M s T R U h_step_hyp_24042 hT hRs hUs
  have h_le_hyp_10040 : (mvpolyPolyDef_358 T R U).CoreArithmeticNs134 := hL g M s T R U h_step_hyp_24042 hT hRs hUs
  obtain ⟨b, hb, hcol⟩ := h_step_hyp_6162 g M s T R U h_step_hyp_24042 hT hRs hUs
  obtain ⟨L', _, _, _, x, E₀, h_step_hyp_58940⟩ := hP g M s T R U h_step_hyp_24042 hT hRs hUs (matrix_linear_le_lem_536 g n) hM₂ τ hτ L i y₁
    (T.val_fld_4770.symm c₀) hp₁ (by simpa using matrix_linear_le_lem_796)
  have h_finrank_eq_hyp_20 : (mvpolyPolyDef_358 T R U).WittSubspaceNs788 b (G (s + matrix_linear_le_lem_536 g n + finrank ℚ L) + G s + n) := by
    intro p _ hp
    exact hcol p (by omega)
  have hbelow := hA _ g n b T.cone (mvpolyPolyDef_358 T R U) L L' (y₁ ∘ T.val_fld_4770) x (T.val_fld_4770.symm c₀) E₀
    (polynomial_rings_prop_lem_1226 h_step_hyp_45532 (by omega)) h_le_hyp_10040 (by omega) h_finrank_eq_hyp_20 (abelian_heights_prop_lem_482 h_step_hyp_58940 (by omega))
  beta_reduce at hbelow
  unfold Below at hbelow
  rw [logHeight_comp_equiv, hh₁] at hbelow
  have hc : (G (G (s + matrix_linear_le_lem_536 g n + finrank ℚ L) + G s + n) : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
    exact_mod_cast abelian_heights_le_lem_6 hG hsle
  linarith

end AbelianHeightsNs88

open AbelianHeightsNs88 in
public theorem abelian_heights_eq_lem_2178 : AbelianHeightsNs88 := by
  intro hdiag hL M₁ M₂ G G' hGG' hM₂ hC hR hS h_step_hyp_6162 hP hA g n
  have hG := hGG'.1
  rcases Nat.lt_or_ge g 2 with hg | hg
  · have hpos : 0 < M₁ 2 * M₂ 2 (matrix_linear_le_lem_536 2 n) := Nat.mul_pos (hC 2 le_rfl).1 (hM₂ 2 (matrix_linear_le_lem_536 2 n) le_rfl)
    interval_cases g
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have hD := discr_abs_le_lem_22 L
      have : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
      have : (0 : ℝ) ≤ (G' (0 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      linarith
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      change M₁ 2 * M₂ 2 (matrix_linear_le_lem_536 2 n) ∣ M at hdvd
      have hD := discr_abs_le_lem_22 L
      have he : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by positivity
      have hK0 : (0 : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        push_cast
        linarith
      obtain ⟨hs, mvpoly_poly_tot_deg_le_lem_206⟩ := hdiag M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : CoreArithmeticNs3768 2 M → L :=
        (fun q : CoreArithmeticNs3768 1 M × CoreArithmeticNs3768 1 M => y q.1 * y q.2) ∘ abelianHeightsDef_672 M with hY
      have hY' : IsAbelianHeightsExistsPred10 i (matrixDef_668 M (matrixMatrixDef_146 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [mvpoly_poly_tot_deg_le_lem_206 c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := polynomial_rings_le_lem_14 hL hG hC hR hS h_step_hyp_6162 hP hA le_rfl hM hdvd hs hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have h1 : 2 + n + M + finrank ℚ L ≤ G^[1] (1 + n + M + finrank ℚ L) := by
        rw [Function.iterate_one]
        have := hG.witt_subspace_le_lem_236 (1 + n + M + finrank ℚ L)
        omega
      have hc : (G^[11] (2 + n + M + finrank ℚ L) : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := by
        exact_mod_cast hGG'.le (hG.core_arithmetic_le_lem_6198 11 h1) (by norm_num)
      have hk : (((2 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      have hk' : (((1 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| / 2 + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      rw [hk] at hb
      rw [hk']
      have h0 := logHeight_nonneg y
      linarith
  · simp only [max_eq_left hg]
    refine ⟨Nat.mul_pos (hC g hg).1 (hM₂ g _ hg), fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
    have hb := polynomial_rings_le_lem_14 hL hG hC hR hS h_step_hyp_6162 hP hA hg hM hdvd hτ hy
    have hc : ((G^[11] (g + n + M + finrank ℚ L) : ℕ) : ℝ) ≤ (G' (g + n + M + finrank ℚ L) : ℕ) := by
      exact_mod_cast hGG'.le le_rfl (by norm_num)
    linarith

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
