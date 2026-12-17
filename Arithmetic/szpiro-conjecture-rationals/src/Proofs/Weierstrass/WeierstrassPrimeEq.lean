module

public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem AuxNs3178.symm {W W' : WeierstrassCurve ℤ_[p]} (h : AuxNs3178 W W') :
    AuxNs3178 W' W := by
  obtain ⟨r, s, t, rfl⟩ := h
  set C : VariableChange ℤ_[p] := ⟨1, r, s, t⟩
  have hu : C⁻¹.u = 1 := inv_one
  have hC : (⟨1, C⁻¹.r, C⁻¹.s, C⁻¹.t⟩ : VariableChange ℤ_[p]) = C⁻¹ := by rw [← hu]
  exact ⟨C⁻¹.r, C⁻¹.s, C⁻¹.t, by rw [hC, inv_smul_smul]⟩

private theorem AuxNs3178.aux_sym_4008 {W W' : WeierstrassCurve ℤ_[p]} (h : AuxNs3178 W W') :
    W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private theorem AuxNs3178.eq_of_weierstrass_lem_57 {W W' : WeierstrassCurve ℤ_[p]} (h : AuxNs3178 W W') :
    W'.c₄ = W.c₄ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_c₄]

private theorem AuxNs631.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ h_step_5483 : ℕ} (h : AuxNs631 W j₁ j₂ j₃ j₄ h_step_5483)
    (h₁ : i₁ ≤ j₁ := by omega) (h₂ : i₂ ≤ j₂ := by omega) (h₃ : i₃ ≤ j₃ := by omega)
    (h₄ : i₄ ≤ j₄ := by omega) (h₆ : i₆ ≤ h_step_5483 := by omega) :
    AuxNs631 W i₁ i₂ i₃ i₄ i₆ :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1, (pow_dvd_pow _ h₃).trans h.2.2.1,
    (pow_dvd_pow _ h₄).trans h.2.2.2.1, (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem HasCuspAtOriginInternal.aux_sym_148 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOriginInternal W) :
    (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨y₂, hb₂⟩⟩ := h
  have h_step_11590 : W.b₄ = p * (2 * x₄ + W.a₁ * x₃) := by rw [b₄, h₃, h₄]; ring
  have h_step_44475 : W.b₆ = p * (p * x₃ ^ 2 + 4 * x₆) := by rw [b₆, h₃, h₆]; ring
  refine ⟨⟨-p * y₂ ^ 2 * W.b₈ - 8 * p ^ 2 * (2 * x₄ + W.a₁ * x₃) ^ 3 -
      27 * p * (p * x₃ ^ 2 + 4 * x₆) ^ 2 + 9 * p ^ 2 * y₂ * (2 * x₄ + W.a₁ * x₃) *
      (p * x₃ ^ 2 + 4 * x₆), ?_⟩, ⟨p * y₂ ^ 2 - 24 * (2 * x₄ + W.a₁ * x₃), ?_⟩⟩
  · rw [Δ, hb₂, h_step_11590, h_step_44475]; ring
  · rw [c₄, hb₂, h_step_11590]; ring

private theorem AuxNs631.aux_sym_554 {W : WeierstrassCurve ℤ_[p]}
    (h : AuxNs631 W 1 1 2 2 3) : HasCuspAtOriginInternal W := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ :=
    AuxNs631.mono (i₁ := 1) (i₂ := 1) (i₃ := 1) (i₄ := 1) (i₆ := 1) h
  rw [pow_one] at h₁ h₂ h₃ h₄ h₆
  exact ⟨h₃, h₄, h₆, dvd_add (dvd_pow h₁ two_ne_zero) (h₂.mul_left 4)⟩

private theorem AuxNs631.of_weierstrass_lem_24 {W : WeierstrassCurve ℤ_[p]}
    (h : AuxNs631 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₈ := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p ^ 2 * x₁ ^ 2 * x₆ + 4 * p * x₂ * x₆ - p ^ 2 * x₁ * x₃ * x₄ + p ^ 2 * x₂ * x₃ ^ 2 -
    p * x₄ ^ 2, ?_⟩
  rw [b₈, h₁, h₂, h₃, h₄, h₆]; ring

private theorem AuxNs631.of_weierstrass_lem_48 {W : WeierstrassCurve ℤ_[p]}
    (h : AuxNs631 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem AuxNs631.of_weierstrass_lem_54 {W : WeierstrassCurve ℤ_[p]}
    (h : AuxNs631 W 1 2 3 3 5) : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem AuxNs631.of_weierstrass_lem_43 {W : WeierstrassCurve ℤ_[p]}
    (h : AuxNs631 W 1 1 2 3 4) : (p : ℤ_[p]) ^ 7 ∣ aux_sym_4929 W := by
  obtain ⟨-, ⟨x₂, h₂⟩, -, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p * x₂ ^ 2 * x₄ ^ 2 - 4 * p ^ 2 * x₄ ^ 3 - 4 * x₂ ^ 3 * x₆ + 18 * p * x₂ * x₄ * x₆ -
    27 * p * x₆ ^ 2, ?_⟩
  rw [aux_sym_4929, h₂, h₄, h₆]; ring

private def AuxNs5001 (W : WeierstrassCurve ℤ_[p]) : ℕ → Prop
  | 0 => True
  | 1 => HasCuspAtOriginInternal W
  | 2 => HasCuspAtOriginInternal W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | 3 => HasCuspAtOriginInternal W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | 4 => AuxNs631 W 1 1 2 2 3
  | 5 => AuxNs631 W 1 1 2 3 4
  | 6 => AuxNs631 W 1 2 2 3 4
  | 7 => AuxNs631 W 1 2 3 3 5
  | 8 => AuxNs631 W 1 2 3 4 5
  | _ + 9 => AuxNs631 W 1 2 3 4 6

private theorem AuxNs5001.of_weierstrass_lem {W : WeierstrassCurve ℤ_[p]} :
    ∀ {i : ℕ}, AuxNs5001 W (i + 1) → AuxNs5001 W i
  | 0, _ => trivial
  | 1, h => h.1
  | 2, h => ⟨h.1, h.2.1⟩
  | 3, h => ⟨AuxNs631.aux_sym_554 h,
      (pow_dvd_pow _ (by norm_num)).trans (h : AuxNs631 W 1 1 2 2 3).2.2.2.2,
      AuxNs631.of_weierstrass_lem_24 h⟩
  | 4, h => AuxNs631.mono (j₄ := 3) (h_step_5483 := 4) h
  | 5, h => AuxNs631.mono (j₂ := 2) (j₃ := 2) h
  | 6, h => AuxNs631.mono (j₃ := 3) (j₄ := 3) (h_step_5483 := 5) h
  | 7, h => AuxNs631.mono (j₄ := 4) (h_step_5483 := 5) h
  | 8, h => AuxNs631.mono (h_step_5483 := 6) h
  | _ + 9, h => h

private theorem AuxNs5001.mono {W : WeierstrassCurve ℤ_[p]} {i j : ℕ} (h : AuxNs5001 W j)
    (hij : i ≤ j) : AuxNs5001 W i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact h
  | succ k ih => exact ih (AuxNs5001.of_weierstrass_lem h) (by omega)

private def aux_sym_217 : KodairaSymbolInternal → ℕ
  | .ctor_4 _ => 0
  | .ctor_8 => 1
  | .ctor_9 => 2
  | .ctor_3 => 3
  | .ctor_5 0 => 4
  | .ctor_5 (_ + 1) => 5
  | .ctor => 6
  | .ctor_2 => 7
  | .ctor_10 => 8

private theorem aux_sym_10940 (κ : KodairaSymbolInternal) : aux_sym_217 κ ≤ 8 := by
  unfold aux_sym_217; split <;> omega

private theorem of_weierstrass_lem_22 {W : WeierstrassCurve ℤ_[p]} :
    ∀ {κ : KodairaSymbolInternal}, weierstrassDef_58 W κ → AuxNs5001 W (aux_sym_217 κ)
  | .ctor_4 _, _ => trivial
  | .ctor_8, h => h.1
  | .ctor_9, h => ⟨h.1, h.2.1⟩
  | .ctor_3, h => ⟨h.1, h.2.1, h.2.2.1⟩
  | .ctor_5 0, h => h.1
  | .ctor_5 (_ + 1), h => AuxNs631.mono (i₃ := 2) (i₄ := 3) (i₆ := 4) h.1.1
  | .ctor, h => h.1
  | .ctor_2, h => h.1
  | .ctor_10, h => h.1

private theorem of_weierstrass_lem_63 (hcusp : weierstrassPrimeDef_6) (h_step_37622 : weierstrassPrimeDef_10)
    (h_step_35456 : weierstrassPrimeDef_45) {W W' : WeierstrassCurve ℤ_[p]} (hT : AuxNs3178 W' W) :
    ∀ {κ : KodairaSymbolInternal}, weierstrassDef_58 W κ → ¬ AuxNs5001 W' (aux_sym_217 κ + 1)
  | .ctor_4 n, h, h' => by
    obtain ⟨hΔ, hc₄⟩ := HasCuspAtOriginInternal.aux_sym_148 (W := W') h'
    rw [← hT.aux_sym_4008] at hΔ
    rw [← hT.eq_of_weierstrass_lem_57] at hc₄
    obtain ⟨-, hn, rfl | hn'⟩ := h
    · exact hn (by rwa [zero_add, pow_one])
    · exact hn' hc₄
  | .ctor_8, h, h' => h.2 ((hcusp p W' W hT h'.1 h.1).1 h'.2)
  | .ctor_9, h, h' => h.2.2 ((hcusp p W' W hT h'.1 h.1).2.1 h'.2.1 h'.2.2)
  | .ctor_3, h, h' => by
    obtain ⟨hc, h_step_40617, h_step_54017⟩ : AuxNs5001 W' 3 := AuxNs5001.of_weierstrass_lem h'
    exact h.2.2.2 ((hcusp p W' W hT hc h.1).2.2 h_step_40617 h_step_54017 (AuxNs631.of_weierstrass_lem_48 h'))
  | .ctor_5 0, h, h' => h.2 ((h_step_37622 p W' W hT).1 (AuxNs631.mono h') h.1
      (AuxNs631.of_weierstrass_lem_43 h'))
  | .ctor_5 (_ + 1), h, h' => h.1.2 ((h_step_37622 p W' W hT).2 (AuxNs631.mono h')
      (AuxNs631.mono h.1.1) (h' : AuxNs631 W' 1 2 2 3 4).2.1)
  | .ctor, h, h' => h.2 ((h_step_35456 p W' W hT).1 (AuxNs631.mono h') h.1
      (AuxNs631.of_weierstrass_lem_54 h'))
  | .ctor_2, h, h' => h.2 ((h_step_35456 p W' W hT).2.1 (AuxNs631.mono h') h.1
      (h' : AuxNs631 W' 1 2 3 4 5).2.2.2.1)
  | .ctor_10, h, h' => h.2 ((h_step_35456 p W' W hT).2.2 (AuxNs631.mono h') h.1
      (h' : AuxNs631 W' 1 2 3 4 6).2.2.2.2)

private theorem HasStarOrdersInternal.aux_lem_31034 {W : WeierstrassCurve ℤ_[p]} {n m : ℕ} (h : HasStarOrdersInternal W m)
    (hnm : n < m) : HasStarOrdersInternal W n ∧ ¬ SatisfiesStarConditionInternal W n := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩ := h
  refine ⟨⟨AuxNs631.mono ⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩, ?_⟩
  unfold SatisfiesStarConditionInternal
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

private theorem eq_of_weierstrass_lem_42 {W W' : WeierstrassCurve ℤ_[p]} (hT : AuxNs3178 W W') {n m : ℕ}
    (h : weierstrassDef_58 W (.ctor_4 n)) (h' : weierstrassDef_58 W' (.ctor_4 m)) : n = m := by
  obtain ⟨hn, hn', -⟩ := h
  obtain ⟨hm, hm', -⟩ := h'
  rw [hT.aux_sym_4008] at hm hm'
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · exact (hn' ((pow_dvd_pow _ hlt).trans hm)).elim
  · rfl
  · exact (hm' ((pow_dvd_pow _ hlt).trans hn)).elim

private theorem lt_of_weierstrass_lem_15 (h_step_14244 : weierstrassPrimeDef_50) {W W' : WeierstrassCurve ℤ_[p]}
    (hT : AuxNs3178 W W') {n m : ℕ} (h : weierstrassDef_58 W (.ctor_5 (n + 1)))
    (h' : weierstrassDef_58 W' (.ctor_5 (m + 1))) : ¬ n < m := fun hnm =>
  have h'' := HasStarOrdersInternal.aux_lem_31034 h'.1 (n := n + 1) (by omega)
  h''.2 (h_step_14244 p W W' (n + 1) hT (by omega) h.1 h''.1 h.2)

theorem aux_lem_23903 : auxDef_10948 := by
  intro hcusp h_step_37622 h_step_35456 h_step_14244 p _ W W' κ hT hW
  have hT' := hT.symm
  refine ⟨fun κ' hW' => ?_, fun h => of_weierstrass_lem_63 hcusp h_step_37622 h_step_35456 hT' hW
    (AuxNs5001.mono (j := 9) h (by have := aux_sym_10940 κ; omega))⟩
  rcases lt_trichotomy (aux_sym_217 κ) (aux_sym_217 κ') with hlt | heq | hlt
  · exact (of_weierstrass_lem_63 hcusp h_step_37622 h_step_35456 hT' hW
      (AuxNs5001.mono (of_weierstrass_lem_22 hW') hlt)).elim
  · rcases κ with n | _ | _ | _ | (_ | n) | _ | _ | _ <;>
      rcases κ' with m | _ | _ | _ | (_ | m) | _ | _ | _ <;>
      simp only [aux_sym_217] at heq <;> first | rfl | omega | skip
    · rw [eq_of_weierstrass_lem_42 hT hW hW']
    · rw [le_antisymm (not_lt.1 (lt_of_weierstrass_lem_15 h_step_14244 hT' hW' hW))
        (not_lt.1 (lt_of_weierstrass_lem_15 h_step_14244 hT hW hW'))]
  · exact (of_weierstrass_lem_63 hcusp h_step_37622 h_step_35456 hT hW'
      (AuxNs5001.mono (of_weierstrass_lem_22 hW) hlt)).elim

end AuxNs3019.AuxNs531
