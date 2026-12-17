module
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Measure.MeasurableMeasureIntegralEq38

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5731

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

private theorem aux_lem_2916 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] (y : AuxStruct302 w Γ) {R B o ρ : ℝ}
    (h : ∀ X : aux_sym_1797 → Γ, AuxNs2909 X → w.aux_sym_49 (y.Y X) R B o) (hρ : R ≤ ρ) : AuxNs207.AuxNs5581 y ρ o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, aux_sym_4249.aux_sym_1256.aux_sym_740.aux_sym_1710 hu.range hρ, hd⟩

private theorem log_le_lem_805 {G e N S : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * G) (hS : S = N * (G + 2)) :
    8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3 ≤ (G / e) ^ 20 := by
  set K := e⁻¹ with hK
  have hK1 : 1 ≤ K := one_le_inv_iff₀.2 ⟨he, he1⟩
  have h_step_41509 : 0 ≤ G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have aux_sym_2784 : S ≤ 4 * G ^ 2 := by
    rw [hS]; nlinarith
  have h_step_35753 : 1 ≤ 2 * S / e := by
    rw [le_div_iff₀ he, hS]; nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg h_step_35753
  have aux_sym_5417 : Real.log (2 * S / e) ≤ 8 * G ^ 2 * K := by
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    rw [div_eq_mul_inv, ← hK]
    nlinarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have aux_sym_6163 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_46964 : (10 : ℝ) ^ 20 ≤ G ^ 10 := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ G ^ 10 := pow_le_pow_left₀ (by norm_num) hG 10
  have h_step_48209 : K ≤ K ^ 20 := le_self_pow₀ hK1 (by norm_num)
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3
      = 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) := by ring
    _ ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * ((2 * G) * G + 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 2 * K)) := by
        gcongr
    _ = 256 * G ^ 5 * (2 * G ^ 2 + 128000 * G ^ 5 * K) := by ring
    _ ≤ 256 * G ^ 5 * (130000 * G ^ 5 * K) := by
        gcongr
        nlinarith [mul_le_mul aux_sym_6163 hK1 zero_le_one (by positivity : (0 : ℝ) ≤ G ^ 5)]
    _ = 33280000 * G ^ 10 * K := by ring
    _ ≤ G ^ 10 * G ^ 10 * K ^ 20 := by
        have hK0 : 0 ≤ K := by linarith
        have h1 : 33280000 * G ^ 10 * K ≤ G ^ 10 * G ^ 10 * K := by
          have : (33280000 : ℝ) ≤ G ^ 10 := by linarith
          have h_step_15045 : 0 ≤ G ^ 10 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg h_step_15045 hK0)]
        exact h1.trans (mul_le_mul_of_nonneg_left h_step_48209 (by positivity))
    _ = (G / e) ^ 20 := by rw [div_eq_mul_inv, mul_pow, ← hK]; ring

theorem nnreal_le_lem_6 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      AuxNs207.AuxNs5581 (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u) ρ (sc.T ^ c₁)⁻¹ ∧
      AuxNs207.AuxNs5581 (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N) ρ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨h_step_49064, h_step_37913⟩ := dist_nnreal_le_lem_18 hS c₁
  refine ⟨max h_step_49064 (c₁ + 2), fun c hc w sc g hR hβ Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 J u hu ρ hρ => ?_⟩
  have h_step_53332 := h_step_37913 c (le_of_max_le_left hc) w sc g hR hβ e st m l L q₀ N Q H h_step_10179 J u hu
  refine ⟨?_, aux_lem_2916 _ h_step_53332.2.2.2.1 hρ⟩
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_step_10179.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  set aux_sym_9563 := Fintype.card σ + 1 with h_step_45970
  have h_step_14743 : (aux_sym_9563 : ℝ) ≤ sc.T + 1 := by rw [h_step_45970]; push_cast; linarith
  have h_step_22466 : (1 : ℝ) ≤ aux_sym_9563 := by rw [h_step_45970]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one (by linarith)]; linarith)
  intro X hX
  have hXs : AuxNs2909 fun o => e.aux_sym_4519 u (X o) := AuxNs207.aux_lem_24513 (e.aux_lem_9120 u) X hX
  have h_step_6166 : ∀ α, AuxNs2909 fun o => e.aux_sym_4519 u (X o) α := fun α =>
    of_zmod_lem_169 (X := fun α o => e.aux_sym_4519 u (X o) α) hXs α
  obtain ⟨h_step_35244, -⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := aux_sym_9563) (by rw [h_step_45970, Finset.card_univ]; omega)
    (by rw [h_step_45970]; omega) (fun α => (J α).Y fun o => e.aux_sym_4519 u (X o) α) (fun _ => 1) sc.ω
    (fun α _ => (J α).mean _ (h_step_6166 α)) (fun α _ => (J α).approx _ (h_step_6166 α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) he he1 one_pos rfl
    ((log_le_lem_805 (by linarith) he he1 h_step_22466 (by linarith) rfl).trans sc.fld_1990)
  simp only [one_smul] at h_step_35244
  obtain ⟨y, hy, hd⟩ := h_step_35244
  refine ⟨y, aux_sym_4249.aux_sym_1256.aux_sym_740.aux_sym_1710 hy.range ?_, hd.trans ?_⟩
  · have h_step_41509 : 0 ≤ sc.G := by linarith
    have h3 : (12 : ℝ) ≤ sc.G ^    3 := by
      calc (12 : ℝ) ≤ 100 ^ 3 :=   by norm_num
        _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h5 : sc.G ^ 5 = sc.G ^    2 * sc.G ^ 3 := by ring
    have h_step_41074 : (aux_sym_9563 : ℝ) ≤ 2 * sc.G := by linarith
    have : 2 * ((aux_sym_9563 : ℝ) * (sc.G + 2)) ≤ 12 * sc.G ^ 2 := by nlinarith
    refine le_trans ?_ hρ
    rw [h5]
    nlinarith [sq_nonneg sc.G]
  · have h_step_18917 : 0 < sc.T := by linarith
    have aux_sym_7728 : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
      refine hR.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 ?_))
      exact le_trans (le_max_right _ _) hc
    have h_step_41701 : 20 * (aux_sym_9563 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hsplit : (sc.T ^ (c₁ +    2))⁻¹ * sc.T ^ 2 = (sc.T ^ c₁)⁻¹ := by
      rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    calc 20 * (aux_sym_9563 : ℝ) * sc.e ≤ sc.T ^ 2 * (sc.T ^ (c₁ + 2))⁻¹ :=
          mul_le_mul h_step_41701 aux_sym_7728 he.le (by positivity)
      _ = (sc.T ^ c₁)⁻¹ := by rw   [mul_comm, hsplit]

end aux_sym_10207.AuxNs124.AuxNs5731
