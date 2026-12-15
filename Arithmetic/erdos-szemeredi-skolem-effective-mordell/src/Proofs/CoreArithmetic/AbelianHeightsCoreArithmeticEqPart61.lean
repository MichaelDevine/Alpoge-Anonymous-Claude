module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRings1526

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Module

private theorem core_arithmetic_eq_lem_15730 {n : ℝ} (hn : 0 < n) {x x' : EReal}
    (h : (n : EReal) * x = (n : EReal) * x') : x = x' := by
  have hinv : ∀ z : EReal, ((n⁻¹ : ℝ) : EReal) * ((n : EReal) * z) = z := fun z => by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hn.ne', EReal.coe_one, one_mul]
  rw [← hinv x, h, hinv]

theorem core_arithmetic_prop_lem_2078
    (h_step_hyp_23234 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM)
    (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_9172 : IsMvpolyPolyMatrixExistsPred12) (h_le_hyp_3118 : IsMvpolyPolyMatrixEqZeroPred8)
    (h_step_hyp_29716 : IsCoprimeExistsPred22) (h_step_hyp_15928 : PolynomialRingsStruct22) (h_step_hyp_44922 : IsCoprimeExistsPred28)
    (hTS : IsNormLtPred2) (h_step_hyp_34406 : IsMvpolyPolyMatrixIffPred8)
    (h_eq_hyp_5880 : IsMvpolyPolyMatrixIffPred10) : IsMvpolyPolyMatrixExistsPred10 := by
  intro g
  obtain ⟨M₂, hM₂, h₂⟩ := h_step_hyp_23234 g
  obtain ⟨M₃, h_eq_hyp_1848, h₃⟩ := hIn g
  obtain ⟨M₄, h_eq_hyp_1144, h₄⟩ := h_step_hyp_9172 g
  refine ⟨M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ s => ?_⟩
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₂ * M₄, by ring⟩ hdvd
  have h_step_hyp_28846 : M₄ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  obtain ⟨N₁, δ, b₀, -, -, -, -, -, -, h_step_hyp_9082⟩ := h₃ M hM d₃
  obtain ⟨⟨ζ, h_step_hyp_34728⟩, k, hk, matrix_linear_exists_of_surj_lem⟩ := h_step_hyp_29716 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := h_step_hyp_44922 g M hM k hk
  obtain ⟨φ, hφ⟩ := h_step_hyp_15928 L i s
  have h_step_hyp_21298 : φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k := by
    rw [← h_step_hyp_34728, hφ]
    exact matrix_linear_exists_of_surj_lem ζ h_step_hyp_34728
  obtain ⟨τ', κ₁, hτ', -, hiff⟩ := h₂ M hM d₂ φ k hk h_step_hyp_21298 σ hσ τ hτ
  obtain ⟨hrel, -⟩ := h_step_hyp_34406 g M L i s φ τ τ' σ (IsSumLtPred22 M k) hφ hiff
  have det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ (IsSumLtPred22 M k) :=
    hρ.trans hrel
  have hε : ∀ c, ‖IsSumLtPred22 M k c‖ = 1 := (hTS g M hM k).1
  have hε0 : ∀ c, IsSumLtPred22 M k c ≠ 0 := fun c h => by
    have h1 := hε c
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨τ', σ, IsSumLtPred22 M k, hτ', hε, det_exists_lem_30, h_le_hyp_3118 g M hM L i τ F ρ hτ hρ,
    h_eq_hyp_5880 g M L i s φ τ τ' σ _ hε0 hφ h_step_hyp_50860 hiff (fun p hp hP => h₄ M hM h_step_hyp_28846 τ' hτ' p hp hP) F ρ hρ,
    h_step_hyp_9082 τ hτ L i y hy F ρ hρ s τ' σ _ hτ' hε det_exists_lem_30⟩

theorem core_arithmetic_prop_lem_3400 (h_step_hyp_57816 : IsPrimeSpectrumFinrankMatrixExistsPred2) (h_mem_hyp_3206 : IsMatrixLtPred50)
    (prop_fld_2140 : IsMatrixLtPred12) (h_mem_hyp_1476 : IsMvpolyPolyMatrixExistsPred86)
    (h_step_hyp_37278 : IsMvpolyPolyMatrixExistsPred102) (h_eq_hyp_8652 : IsMvpolyPolyMatrixExistsPred114) (h_step_hyp_16080 : IsMvpolyPolyMatrixExistsPred46)
    (h_step_hyp_9402 : IsGaloisExistsPred)
    (h_le_hyp_9956 : IsArtinGaloisEqPred118) (hBC : IsArtinGaloisMemPred22)
    (h_step_hyp_42394 : ArtinGaloisStruct130) : IsPrimeSpectrumExistsPred6 := by
  intro K _ A hA S hS
  obtain ⟨σ, Ω, h_step_hyp_61992, h_le_hyp_8720⟩ := hA
  obtain ⟨U, t, u, N, h_step_hyp_22250⟩ := h_le_hyp_8720
  obtain ⟨M₁, hM₁, h₁⟩ := h_mem_hyp_1476 A.dim
  obtain ⟨M₂, hM₂, h₂⟩ := h_step_hyp_37278 A.dim
  obtain ⟨M₃, h_eq_hyp_1848, h₃⟩ := h_eq_hyp_8652 A.dim
  obtain ⟨M₄, h_eq_hyp_1144, h₄⟩ := h_step_hyp_16080 A.dim
  have hM : 0 < 8 * (M₁ * M₂ * M₃ * M₄) := by positivity
  have h_dvd_hyp_98 : 8 ∣ 8 * (M₁ * M₂ * M₃ * M₄) := dvd_mul_right 8 _
  have d₁ : M₁ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₂ * M₃ * M₄, by ring⟩
  have d₂ : M₂ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₃ * M₄, by ring⟩
  have d₃ : M₃ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₄, by ring⟩
  have h_step_hyp_28846 : M₄ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₃, by ring⟩
  obtain ⟨D, -, hL⟩ := h_step_hyp_57816 _ hM h_dvd_hyp_98 A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, h_eq_hyp_8870, -, hi, hy, hζ, h_step_hyp_50694, -⟩ :=
    hL K A σ Ω S rfl rfl h_step_hyp_61992 ⟨U, t, u, N, h_step_hyp_22250⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := h_mem_hyp_3206 _ hM h_dvd_hyp_98 K A σ Ω h_step_hyp_61992 ⟨U, t, u, N, h_step_hyp_22250⟩ L j i y hi hy h_step_hyp_50694
  have h_step_hyp_50860 := prop_fld_2140 _ hM h_dvd_hyp_98 K A σ Ω U t u N h_step_hyp_61992 h_step_hyp_22250 L j i y hi hy h_step_hyp_50694
  obtain ⟨m₁, hm₁, r, hr⟩ := h₁ _ hM d₁ Ω h_step_hyp_61992 L i y hy hζ h_step_hyp_50860 F ρ hρ
  have h_step_hyp_45128 := h₃ _ hM d₃ Ω h_step_hyp_61992 L i y hy hζ h_step_hyp_50860 F ρ hρ
  have h_step_hyp_6248 := h₄ _ hM h_step_hyp_28846 Ω h_step_hyp_61992 L i y hy hζ h_step_hyp_50860 F ρ hρ
  obtain ⟨m, hm, m', hm', matrix_linear_eq_lem_10524, hcf, matrix_linear_eq_zero_lem_1486⟩ :=
    h_step_hyp_9402 A.dim K L A.SchemesCurvesStruct8 _ φ hcomp h_step_hyp_45128 h_step_hyp_6248 ⟨m₁, hm₁⟩
      (h_le_hyp_9956 A.dim K L A.SchemesCurvesStruct8 _ φ hcomp ⟨m₁⟩)
  have hh := hBC A.dim K L A.SchemesCurvesStruct8 _ φ hcomp (h_step_hyp_42394 K A) m m' hm hm' matrix_linear_eq_lem_10524 hcf matrix_linear_eq_zero_lem_1486
  have hu := h₂ _ hM d₂ Ω h_step_hyp_61992 L i y hy hζ h_step_hyp_50860 F ρ hρ m' m₁ hm' hm₁
  have hn : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨m, hm, r / finrank K L, core_arithmetic_eq_lem_15730 hn ?_⟩
  rw [← hh, hu, hr, ← EReal.coe_mul, mul_div_cancel₀ r hn.ne']

theorem core_arithmetic_prop_lem_3762 (h_step_hyp_57816 : IsPrimeSpectrumFinrankMatrixExistsPred2) (h_mem_hyp_3206 : IsMatrixLtPred50)
    (prop_fld_2140 : IsMatrixLtPred12) (h_step_hyp_37278 : IsMvpolyPolyMatrixExistsPred102)
    (h_step_hyp_51490 : IsCoeffExistsPred) (hBC : IsArtinGaloisMemPred22)
    (h_step_hyp_42394 : ArtinGaloisStruct130) : IsPrimeSpectrumEqPred8 := by
  intro K _ A hA S hS m m' hm hm'
  obtain ⟨σ, Ω, h_step_hyp_61992, h_le_hyp_8720⟩ := hA
  obtain ⟨U, t, u, N, h_step_hyp_22250⟩ := h_le_hyp_8720
  obtain ⟨M₂, hM₂, h₂⟩ := h_step_hyp_37278 A.dim
  have hM : 0 < 8 * M₂ := by positivity
  have h_dvd_hyp_98 : 8 ∣ 8 * M₂ := dvd_mul_right 8 _
  have d₂ : M₂ ∣ 8 * M₂ := dvd_mul_left M₂ 8
  obtain ⟨D, -, hL⟩ := h_step_hyp_57816 _ hM h_dvd_hyp_98 A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, h_eq_hyp_8870, -, hi, hy, hζ, h_step_hyp_50694, -⟩ :=
    hL K A σ Ω S rfl rfl h_step_hyp_61992 ⟨U, t, u, N, h_step_hyp_22250⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := h_mem_hyp_3206 _ hM h_dvd_hyp_98 K A σ Ω h_step_hyp_61992 ⟨U, t, u, N, h_step_hyp_22250⟩ L j i y hi hy h_step_hyp_50694
  have h_step_hyp_50860 := prop_fld_2140 _ hM h_dvd_hyp_98 K A σ Ω U t u N h_step_hyp_61992 h_step_hyp_22250 L j i y hi hy h_step_hyp_50694
  obtain ⟨n, matrix_linear_eq_lem_10524, hcf, matrix_linear_eq_zero_lem_1486⟩ := h_step_hyp_51490 A.dim K L A.SchemesCurvesStruct8 _ φ hcomp m
  obtain ⟨n', h_le_hyp_13870, h_le_hyp_13950, h_step_hyp_29570⟩ := h_step_hyp_51490 A.dim K L A.SchemesCurvesStruct8 _ φ hcomp m'
  have hn : AbelianHeightsNs168.Regular2 n := fun s => by rw [matrix_linear_eq_zero_lem_1486 s]; exact hm _
  have hn' : AbelianHeightsNs168.Regular2 n' := fun s => by rw [h_step_hyp_29570 s]; exact hm' _
  have hh := hBC A.dim K L A.SchemesCurvesStruct8 _ φ hcomp (h_step_hyp_42394 K A) m n hm hn matrix_linear_eq_lem_10524 hcf matrix_linear_eq_zero_lem_1486
  have hh' := hBC A.dim K L A.SchemesCurvesStruct8 _ φ hcomp (h_step_hyp_42394 K A) m' n' hm' hn' h_le_hyp_13870 h_le_hyp_13950 h_step_hyp_29570
  have hu := h₂ _ hM d₂ Ω h_step_hyp_61992 L i y hy hζ h_step_hyp_50860 F ρ hρ n n' hn hn'
  have hk : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  exact core_arithmetic_eq_lem_15730 hk (by rw [← hh, ← hh', hu])

end Arithmetic2.AbelianHeights
