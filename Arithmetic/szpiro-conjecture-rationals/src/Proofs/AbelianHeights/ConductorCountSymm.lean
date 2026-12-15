module

public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem AbelianHeightsNs274.symm {W W' : WeierstrassCurve ℤ_[p]} (h : AbelianHeightsNs274 W W') :
    AbelianHeightsNs274 W' W := by
  obtain ⟨r, s, t, rfl⟩ := h
  set C : VariableChange ℤ_[p] := ⟨1, r, s, t⟩
  have hu : C⁻¹.u = 1 := inv_one
  have hC : (⟨1, C⁻¹.r, C⁻¹.s, C⁻¹.t⟩ : VariableChange ℤ_[p]) = C⁻¹ := by rw [← hu]
  exact ⟨C⁻¹.r, C⁻¹.s, C⁻¹.t, by rw [hC, inv_smul_smul]⟩

private theorem AbelianHeightsNs274.abelian_heights_eq_lem_1160 {W W' : WeierstrassCurve ℤ_[p]} (h : AbelianHeightsNs274 W W') :
    W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private theorem AbelianHeightsNs274.abelian_heights_eq_lem_1830 {W W' : WeierstrassCurve ℤ_[p]} (h : AbelianHeightsNs274 W W') :
    W'.c₄ = W.c₄ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_c₄]

private theorem HasCoefficientOrders.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ h_step_hyp_6280 : ℕ} (h : HasCoefficientOrders W j₁ j₂ j₃ j₄ h_step_hyp_6280)
    (h₁ : i₁ ≤ j₁ := by omega) (h₂ : i₂ ≤ j₂ := by omega) (h₃ : i₃ ≤ j₃ := by omega)
    (h₄ : i₄ ≤ j₄ := by omega) (h₆ : i₆ ≤ h_step_hyp_6280 := by omega) :
    HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆ :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1, (pow_dvd_pow _ h₃).trans h.2.2.1,
    (pow_dvd_pow _ h₄).trans h.2.2.2.1, (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem HasCuspAtOrigin.discr_finrank_dvd_lem {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin W) :
    (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨y₂, hb₂⟩⟩ := h
  have h_ne_zero_hyp_388 : W.b₄ = p * (2 * x₄ + W.a₁ * x₃) := by rw [b₄, h₃, h₄]; ring
  have h_eq_hyp_7738 : W.b₆ = p * (p * x₃ ^ 2 + 4 * x₆) := by rw [b₆, h₃, h₆]; ring
  refine ⟨⟨-p * y₂ ^ 2 * W.b₈ - 8 * p ^ 2 * (2 * x₄ + W.a₁ * x₃) ^ 3 -
      27 * p * (p * x₃ ^ 2 + 4 * x₆) ^ 2 + 9 * p ^ 2 * y₂ * (2 * x₄ + W.a₁ * x₃) *
      (p * x₃ ^ 2 + 4 * x₆), ?_⟩, ⟨p * y₂ ^ 2 - 24 * (2 * x₄ + W.a₁ * x₃), ?_⟩⟩
  · rw [Δ, hb₂, h_ne_zero_hyp_388, h_eq_hyp_7738]; ring
  · rw [c₄, hb₂, h_ne_zero_hyp_388]; ring

private theorem HasCoefficientOrders.matrix_linear_le_of_mvpoly_poly_lem_2 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 1 2 2 3) : HasCuspAtOrigin W := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ :=
    HasCoefficientOrders.mono (i₁ := 1) (i₂ := 1) (i₃ := 1) (i₄ := 1) (i₆ := 1) h
  rw [pow_one] at h₁ h₂ h₃ h₄ h₆
  exact ⟨h₃, h₄, h₆, dvd_add (dvd_pow h₁ two_ne_zero) (h₂.mul_left 4)⟩

private theorem HasCoefficientOrders.abelian_heights_dvd_lem_60 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₈ := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p ^ 2 * x₁ ^ 2 * x₆ + 4 * p * x₂ * x₆ - p ^ 2 * x₁ * x₃ * x₄ + p ^ 2 * x₂ * x₃ ^ 2 -
    p * x₄ ^ 2, ?_⟩
  rw [b₈, h₁, h₂, h₃, h₄, h₆]; ring

private theorem HasCoefficientOrders.abelian_heights_dvd_lem_150 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem HasCoefficientOrders.abelian_heights_dvd_lem_172 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 2 3 3 5) : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem HasCoefficientOrders.abelian_heights_dvd_lem_126 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 1 2 3 4) : (p : ℤ_[p]) ^ 7 ∣ cubicDisc W := by
  obtain ⟨-, ⟨x₂, h₂⟩, -, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p * x₂ ^ 2 * x₄ ^ 2 - 4 * p ^ 2 * x₄ ^ 3 - 4 * x₂ ^ 3 * x₆ + 18 * p * x₂ * x₄ * x₆ -
    27 * p * x₆ ^ 2, ?_⟩
  rw [cubicDisc, h₂, h₄, h₆]; ring

private def AbelianHeightsNs430 (W : WeierstrassCurve ℤ_[p]) : ℕ → Prop
  | 0 => True
  | 1 => HasCuspAtOrigin W
  | 2 => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | 3 => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | 4 => HasCoefficientOrders W 1 1 2 2 3
  | 5 => HasCoefficientOrders W 1 1 2 3 4
  | 6 => HasCoefficientOrders W 1 2 2 3 4
  | 7 => HasCoefficientOrders W 1 2 3 3 5
  | 8 => HasCoefficientOrders W 1 2 3 4 5
  | _ + 9 => HasCoefficientOrders W 1 2 3 4 6

private theorem AbelianHeightsNs430.abs_eq_lem_32 {W : WeierstrassCurve ℤ_[p]} :
    ∀ {i : ℕ}, AbelianHeightsNs430 W (i + 1) → AbelianHeightsNs430 W i
  | 0, _ => trivial
  | 1, h => h.1
  | 2, h => ⟨h.1, h.2.1⟩
  | 3, h => ⟨HasCoefficientOrders.matrix_linear_le_of_mvpoly_poly_lem_2 h,
      (pow_dvd_pow _ (by norm_num)).trans (h : HasCoefficientOrders W 1 1 2 2 3).2.2.2.2,
      HasCoefficientOrders.abelian_heights_dvd_lem_60 h⟩
  | 4, h => HasCoefficientOrders.mono (j₄ := 3) (h_step_hyp_6280 := 4) h
  | 5, h => HasCoefficientOrders.mono (j₂ := 2) (j₃ := 2) h
  | 6, h => HasCoefficientOrders.mono (j₃ := 3) (j₄ := 3) (h_step_hyp_6280 := 5) h
  | 7, h => HasCoefficientOrders.mono (j₄ := 4) (h_step_hyp_6280 := 5) h
  | 8, h => HasCoefficientOrders.mono (h_step_hyp_6280 := 6) h
  | _ + 9, h => h

private theorem AbelianHeightsNs430.mono {W : WeierstrassCurve ℤ_[p]} {i j : ℕ} (h : AbelianHeightsNs430 W j)
    (hij : i ≤ j) : AbelianHeightsNs430 W i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact h
  | succ k ih => exact ih (AbelianHeightsNs430.abs_eq_lem_32 h) (by omega)

private def artinGaloisDef_40 : AbelianHeightsNs354 → ℕ
  | .val_fld_2236 _ => 0
  | .val_fld_5436 => 1
  | .val_fld_5670 => 2
  | .val_fld_2224 => 3
  | .val_fld_2836 0 => 4
  | .val_fld_2836 (_ + 1) => 5
  | .val_fld_1134 => 6
  | .val_fld_1782 => 7
  | .val_fld_6626 => 8

private theorem discr_log_abs_le_lem_54 (κ : AbelianHeightsNs354) : artinGaloisDef_40 κ ≤ 8 := by
  unfold artinGaloisDef_40; split <;> omega

private theorem abs_eq_lem_514 {W : WeierstrassCurve ℤ_[p]} :
    ∀ {κ : AbelianHeightsNs354}, IsAbsEqZeroPred26 W κ → AbelianHeightsNs430 W (artinGaloisDef_40 κ)
  | .val_fld_2236 _, _ => trivial
  | .val_fld_5436, h => h.1
  | .val_fld_5670, h => ⟨h.1, h.2.1⟩
  | .val_fld_2224, h => ⟨h.1, h.2.1, h.2.2.1⟩
  | .val_fld_2836 0, h => h.1
  | .val_fld_2836 (_ + 1), h => HasCoefficientOrders.mono (i₃ := 2) (i₄ := 3) (i₆ := 4) h.1.1
  | .val_fld_1134, h => h.1
  | .val_fld_1782, h => h.1
  | .val_fld_6626, h => h.1

private theorem abs_eq_lem_1418 (hcusp : IsPrimeDvdPred) (h_step_hyp_42614 : IsPrimeDvdPred8)
    (h_step_hyp_40160 : IsPrimeDvdPred26) {W W' : WeierstrassCurve ℤ_[p]} (hT : AbelianHeightsNs274 W' W) :
    ∀ {κ : AbelianHeightsNs354}, IsAbsEqZeroPred26 W κ → ¬ AbelianHeightsNs430 W' (artinGaloisDef_40 κ + 1)
  | .val_fld_2236 n, h, h' => by
    obtain ⟨hΔ, hc₄⟩ := HasCuspAtOrigin.discr_finrank_dvd_lem (W := W') h'
    rw [← hT.abelian_heights_eq_lem_1160] at hΔ
    rw [← hT.abelian_heights_eq_lem_1830] at hc₄
    obtain ⟨-, hn, rfl | hn'⟩ := h
    · exact hn (by rwa [zero_add, pow_one])
    · exact hn' hc₄
  | .val_fld_5436, h, h' => h.2 ((hcusp p W' W hT h'.1 h.1).1 h'.2)
  | .val_fld_5670, h, h' => h.2.2 ((hcusp p W' W hT h'.1 h.1).2.1 h'.2.1 h'.2.2)
  | .val_fld_2224, h, h' => by
    obtain ⟨hc, h_ne_zero_hyp_1466, h_eq_hyp_9462⟩ : AbelianHeightsNs430 W' 3 := AbelianHeightsNs430.abs_eq_lem_32 h'
    exact h.2.2.2 ((hcusp p W' W hT hc h.1).2.2 h_ne_zero_hyp_1466 h_eq_hyp_9462 (HasCoefficientOrders.abelian_heights_dvd_lem_150 h'))
  | .val_fld_2836 0, h, h' => h.2 ((h_step_hyp_42614 p W' W hT).1 (HasCoefficientOrders.mono h') h.1
      (HasCoefficientOrders.abelian_heights_dvd_lem_126 h'))
  | .val_fld_2836 (_ + 1), h, h' => h.1.2 ((h_step_hyp_42614 p W' W hT).2 (HasCoefficientOrders.mono h')
      (HasCoefficientOrders.mono h.1.1) (h' : HasCoefficientOrders W' 1 2 2 3 4).2.1)
  | .val_fld_1134, h, h' => h.2 ((h_step_hyp_40160 p W' W hT).1 (HasCoefficientOrders.mono h') h.1
      (HasCoefficientOrders.abelian_heights_dvd_lem_172 h'))
  | .val_fld_1782, h, h' => h.2 ((h_step_hyp_40160 p W' W hT).2.1 (HasCoefficientOrders.mono h') h.1
      (h' : HasCoefficientOrders W' 1 2 3 4 5).2.2.2.1)
  | .val_fld_6626, h, h' => h.2 ((h_step_hyp_40160 p W' W hT).2.2 (HasCoefficientOrders.mono h') h.1
      (h' : HasCoefficientOrders W' 1 2 3 4 6).2.2.2.2)

private theorem HasStarOrders.polynomial_rings_eq_zero_lem_486 {W : WeierstrassCurve ℤ_[p]} {n m : ℕ} (h : HasStarOrders W m)
    (hnm : n < m) : HasStarOrders W n ∧ ¬ SatisfiesStarCondition W n := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩ := h
  refine ⟨⟨HasCoefficientOrders.mono ⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩, ?_⟩
  unfold SatisfiesStarCondition
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := hn
    rw [not_not, b₆]
    refine dvd_add ((pow_dvd_pow _ (by omega : 2 * k + 1 + 4 ≤ (m + 4) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega)).trans (h₆.mul_left 4))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd h₃ 2
  · rw [not_not]
    refine dvd_sub ((pow_dvd_pow _ (by omega : n + 5 ≤ (m + 5) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega : n + 5 ≤ 1 + (m + 3))).trans ?_)
    · rw [pow_mul]
      exact pow_dvd_pow_of_dvd h₄ 2
    · rw [pow_add]
      exact (mul_dvd_mul h₂ h₆).trans ⟨4, by ring⟩

private theorem abelian_heights_eq_lem_1332 {W W' : WeierstrassCurve ℤ_[p]} (hT : AbelianHeightsNs274 W W') {n m : ℕ}
    (h : IsAbsEqZeroPred26 W (.val_fld_2236 n)) (h' : IsAbsEqZeroPred26 W' (.val_fld_2236 m)) : n = m := by
  obtain ⟨hn, hn', -⟩ := h
  obtain ⟨hm, hm', -⟩ := h'
  rw [hT.abelian_heights_eq_lem_1160] at hm hm'
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · exact (hn' ((pow_dvd_pow _ hlt).trans hm)).elim
  · rfl
  · exact (hm' ((pow_dvd_pow _ hlt).trans hn)).elim

private theorem abelian_heights_lt_lem_138 (h_eq_hyp_2502 : IsPrimeLePred106) {W W' : WeierstrassCurve ℤ_[p]}
    (hT : AbelianHeightsNs274 W W') {n m : ℕ} (h : IsAbsEqZeroPred26 W (.val_fld_2836 (n + 1)))
    (h' : IsAbsEqZeroPred26 W' (.val_fld_2836 (m + 1))) : ¬ n < m := fun hnm =>
  have h'' := HasStarOrders.polynomial_rings_eq_zero_lem_486 h'.1 (n := n + 1) (by omega)
  h''.2 (h_eq_hyp_2502 p W W' (n + 1) hT (by omega) h.1 h''.1 h.2)

theorem abelian_heights_eq_lem_2308 : IsWittSubspaceEqPred1224 := by
  intro hcusp h_step_hyp_42614 h_step_hyp_40160 h_eq_hyp_2502 p _ W W' κ hT hW
  have hT' := hT.symm
  refine ⟨fun κ' hW' => ?_, fun h => abs_eq_lem_1418 hcusp h_step_hyp_42614 h_step_hyp_40160 hT' hW
    (AbelianHeightsNs430.mono (j := 9) h (by have := discr_log_abs_le_lem_54 κ; omega))⟩
  rcases lt_trichotomy (artinGaloisDef_40 κ) (artinGaloisDef_40 κ') with hlt | heq | hlt
  · exact (abs_eq_lem_1418 hcusp h_step_hyp_42614 h_step_hyp_40160 hT' hW
      (AbelianHeightsNs430.mono (abs_eq_lem_514 hW') hlt)).elim
  · rcases κ with n | _ | _ | _ | (_ | n) | _ | _ | _ <;>
      rcases κ' with m | _ | _ | _ | (_ | m) | _ | _ | _ <;>
      simp only [artinGaloisDef_40] at heq <;> first | rfl | omega | skip
    · rw [abelian_heights_eq_lem_1332 hT hW hW']
    · rw [le_antisymm (not_lt.1 (abelian_heights_lt_lem_138 h_eq_hyp_2502 hT' hW' hW))
        (not_lt.1 (abelian_heights_lt_lem_138 h_eq_hyp_2502 hT hW hW'))]
  · exact (abs_eq_lem_1418 hcusp h_step_hyp_42614 h_step_hyp_40160 hT hW'
      (AbelianHeightsNs430.mono (abs_eq_lem_514 hW) hlt)).elim

end Corollaries.ConductorCount
