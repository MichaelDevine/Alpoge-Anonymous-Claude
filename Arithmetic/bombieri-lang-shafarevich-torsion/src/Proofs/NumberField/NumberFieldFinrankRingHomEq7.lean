module
public import Proofs.Measure.MeasureGaloisIntermediateField
public import Proofs.Measure.MeasureMvpolyDet

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Module

private theorem aux_eq_lem_10149 {n : ℝ} (hn : 0 < n) {x x' : EReal}
    (h : (n : EReal) * x = (n : EReal) * x') : x = x' := by
  have hinv : ∀ z : EReal, ((n⁻¹ : ℝ) : EReal) * ((n : EReal) * z) = z := fun z => by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hn.ne', EReal.coe_one, one_mul]
  rw [← hinv x, h, hinv]

theorem aux_lem_17394
    (h_step_20556 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → mvpolyMatrixRingHomDef g M hM)
    (hIn : auxDef_10957) (h_step_8071 : mvpolyMatrixRingHomDef_4) (h_step_11496 : mvpolyMatrixRingHomDef_24)
    (h_step_26262 : ringHomCoprimeComplexDef) (h_step_14043 : numberFieldRingHomComplexDef) (h_step_39657 : coprimeDef_21)
    (hTS : normDef_21) (h_step_30335 : mvpolyMatrixRingHomDef_19)
    (h_step_33833 : mvpolyMatrixRingHomDef_20) : numberFieldMvpolyMatrixDef_5 := by
  intro g
  obtain ⟨M₂, hM₂, h₂⟩ := h_step_20556 g
  obtain ⟨M₃, h_step_10582, h₃⟩ := hIn g
  obtain ⟨M₄, h_step_6531, h₄⟩ := h_step_8071 g
  refine ⟨M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hρ s => ?_⟩
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₂ * M₄, by ring⟩ hdvd
  have h_step_25487 : M₄ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  obtain ⟨N₁, δ, b₀, -, -, -, -, -, -, h_step_7988⟩ := h₃ M hM d₃
  obtain ⟨⟨ζ, h_step_30604⟩, k, hk, aux_sym_1427⟩ := h_step_26262 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := h_step_39657 g M hM k hk
  obtain ⟨φ, hφ⟩ := h_step_14043 L i s
  have h_step_18826 : φ (complexExpDef_8 M 1) = complexExpDef_8 M k := by
    rw [← h_step_30604, hφ]
    exact aux_sym_1427 ζ h_step_30604
  obtain ⟨τ', κ₁, hτ', -, hiff⟩ := h₂ M hM d₂ φ k hk h_step_18826 σ hσ τ hτ
  obtain ⟨hrel, -⟩ := h_step_30335 g M L i s φ τ τ' σ (complexExpSumDef_5 M k) hφ hiff
  have aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ (complexExpSumDef_5 M k) :=
    hρ.trans hrel
  have hε : ∀ c, ‖complexExpSumDef_5 M k c‖ = 1 := (hTS g M hM k).1
  have hε0 : ∀ c, complexExpSumDef_5 M k c ≠ 0 := fun c h => by
    have h1 := hε c
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨τ', σ, complexExpSumDef_5 M k, hτ', hε, aux_sym_5181, h_step_11496 g M hM L i τ F ρ hτ hρ,
    h_step_33833 g M L i s φ τ τ' σ _ hε0 hφ h_step_45035 hiff (fun p hp hP => h₄ M hM h_step_25487 τ' hτ' p hp hP) F ρ hρ,
    h_step_7988 τ hτ L i y hy F ρ hρ s τ' σ _ hτ' hε aux_sym_5181⟩

theorem aux_lem_29003 (h_step_51169 : galoisIntermediateFieldNumberFieldDef_8) (h_step_41530 : intermediateFieldNumberFieldMvpolyDef_23)
    (aux_sym_9857 : intermediateFieldNumberFieldMatrixDef_5) (h_step_18265 : numberFieldMvpolyMatrixDef_32)
    (h_step_32912 : numberFieldMvpolyMatrixDef_37) (h_step_49374 : numberFieldMvpolyMatrixDef_43) (h_step_14193 : numberFieldMvpolyMatrixDef_20)
    (h_step_8254 : galoisNumberFieldRingHomDef)
    (h_step_35481 : ringHomAlgHomDef_5) (hBC : numberFieldFinrankRingHomDef_14)
    (h_step_37416 : algHomDef_47) : intermediateFieldNumberFieldFinsetDef_2 := by
  intro K _ A hA S hS
  obtain ⟨σ, Ω, h_step_54887, h_step_31185⟩ := hA
  obtain ⟨U, t, u, N, h_step_19676⟩ := h_step_31185
  obtain ⟨M₁, hM₁, h₁⟩ := h_step_18265 A.dim
  obtain ⟨M₂, hM₂, h₂⟩ := h_step_32912 A.dim
  obtain ⟨M₃, h_step_10582, h₃⟩ := h_step_49374 A.dim
  obtain ⟨M₄, h_step_6531, h₄⟩ := h_step_14193 A.dim
  have hM : 0 < 8 * (M₁ * M₂ * M₃ * M₄) := by positivity
  have h_step_21241 : 8 ∣ 8 * (M₁ * M₂ * M₃ * M₄) := dvd_mul_right 8 _
  have d₁ : M₁ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₂ * M₃ * M₄, by ring⟩
  have d₂ : M₂ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₃ * M₄, by ring⟩
  have d₃ : M₃ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₄, by ring⟩
  have h_step_25487 : M₄ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₃, by ring⟩
  obtain ⟨D, -, hL⟩ := h_step_51169 _ hM h_step_21241 A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, h_step_50758, -, hi, hy, hζ, h_step_44887, -⟩ :=
    hL K A σ Ω S rfl rfl h_step_54887 ⟨U, t, u, N, h_step_19676⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := h_step_41530 _ hM h_step_21241 K A σ Ω h_step_54887 ⟨U, t, u, N, h_step_19676⟩ L j i y hi hy h_step_44887
  have h_step_45035 := aux_sym_9857 _ hM h_step_21241 K A σ Ω U t u N h_step_54887 h_step_19676 L j i y hi hy h_step_44887
  obtain ⟨m₁, hm₁, r, hr⟩ := h₁ _ hM d₁ Ω h_step_54887 L i y hy hζ h_step_45035 F ρ hρ
  have h_step_39849 := h₃ _ hM d₃ Ω h_step_54887 L i y hy hζ h_step_45035 F ρ hρ
  have h_step_5457 := h₄ _ hM h_step_25487 Ω h_step_54887 L i y hy hζ h_step_45035 F ρ hρ
  obtain ⟨m, hm, m', hm', aux_sym_8282, hcf, aux_sym_9696⟩ :=
    h_step_8254 A.dim K L A.auxDef_212 _ φ hcomp h_step_39849 h_step_5457 ⟨m₁, hm₁⟩
      (h_step_35481 A.dim K L A.auxDef_212 _ φ hcomp ⟨m₁⟩)
  have hh := hBC A.dim K L A.auxDef_212 _ φ hcomp (h_step_37416 K A) m m' hm hm' aux_sym_8282 hcf aux_sym_9696
  have hu := h₂ _ hM d₂ Ω h_step_54887 L i y hy hζ h_step_45035 F ρ hρ m' m₁ hm' hm₁
  have hn : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨m, hm, r / finrank K L, aux_eq_lem_10149 hn ?_⟩
  rw [← hh, hu, hr, ← EReal.coe_mul, mul_div_cancel₀ r hn.ne']

theorem aux_lem_31981 (h_step_51169 : galoisIntermediateFieldNumberFieldDef_8) (h_step_41530 : intermediateFieldNumberFieldMvpolyDef_23)
    (aux_sym_9857 : intermediateFieldNumberFieldMatrixDef_5) (h_step_32912 : numberFieldMvpolyMatrixDef_37)
    (h_step_45603 : numberFieldRingHomAlgHomDef) (hBC : numberFieldFinrankRingHomDef_14)
    (h_step_37416 : algHomDef_47) : intermediateFieldNumberFieldFinsetDef := by
  intro K _ A hA S hS m m' hm hm'
  obtain ⟨σ, Ω, h_step_54887, h_step_31185⟩ := hA
  obtain ⟨U, t, u, N, h_step_19676⟩ := h_step_31185
  obtain ⟨M₂, hM₂, h₂⟩ := h_step_32912 A.dim
  have hM : 0 < 8 * M₂ := by positivity
  have h_step_21241 : 8 ∣ 8 * M₂ := dvd_mul_right 8 _
  have d₂ : M₂ ∣ 8 * M₂ := dvd_mul_left M₂ 8
  obtain ⟨D, -, hL⟩ := h_step_51169 _ hM h_step_21241 A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, h_step_50758, -, hi, hy, hζ, h_step_44887, -⟩ :=
    hL K A σ Ω S rfl rfl h_step_54887 ⟨U, t, u, N, h_step_19676⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := h_step_41530 _ hM h_step_21241 K A σ Ω h_step_54887 ⟨U, t, u, N, h_step_19676⟩ L j i y hi hy h_step_44887
  have h_step_45035 := aux_sym_9857 _ hM h_step_21241 K A σ Ω U t u N h_step_54887 h_step_19676 L j i y hi hy h_step_44887
  obtain ⟨n, aux_sym_8282, hcf, aux_sym_9696⟩ := h_step_45603 A.dim K L A.auxDef_212 _ φ hcomp m
  obtain ⟨n', h_step_50177, h_step_50498, h_step_26128⟩ := h_step_45603 A.dim K L A.auxDef_212 _ φ hcomp m'
  have hn : AuxNs1953.AuxNs315 n := fun s => by rw [aux_sym_9696 s]; exact hm _
  have hn' : AuxNs1953.AuxNs315 n' := fun s => by rw [h_step_26128 s]; exact hm' _
  have hh := hBC A.dim K L A.auxDef_212 _ φ hcomp (h_step_37416 K A) m n hm hn aux_sym_8282 hcf aux_sym_9696
  have hh' := hBC A.dim K L A.auxDef_212 _ φ hcomp (h_step_37416 K A) m' n' hm' hn' h_step_50177 h_step_50498 h_step_26128
  have hu := h₂ _ hM d₂ Ω h_step_54887 L i y hy hζ h_step_45035 F ρ hρ n n' hn hn'
  have hk : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  exact aux_eq_lem_10149 hk (by rw [← hh, ← hh', hu])

end aux_sym_5167.aux_sym_6953
