module

public import Proofs.Galois.GaloisNumberFieldAlgHom9
public import Proofs.Measure.MeasureGaloisNumberFieldEq37

@[expose] public section

noncomputable section

open MeasureTheory

namespace aux_sym_10207.AuxNs5117

open MeasureGaloisNs70

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem integral_log_le_of_alg_hom_lem (E : AuxNs3964 L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : AuxNs3964.AuxNs2220 L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.expDef_32 (E.aux_sym_7328 - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (h_step_28062 : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (h_step_52168 : ∀ σ j, j < E.aux_sym_7328 →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) ∨ Real.log (a₀ / E.expDef_32 j) < v) →
      ∀ μ ∈ E.aux_sym_3794 j, g σ (Real.log (a₀ / μ)) = c σ j)
    {k : ℕ} (hk : 1 ≤ k) (τ : L ≃ₐ[ℚ] L) :
    ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.aux_sym_2504 ^ k * τ) (Real.log (a₀ / μ)) ≤
      ∑ j ∈ (Finset.range E.aux_sym_7328).filter (fun j => j + k * E.m₁ < E.aux_sym_7328),
          E.auxDef_5233 * E.expDef_32 j * (c (E.aux_sym_2504 ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) +
        4 * (n : ℝ) ^ 2 * (E.expDef_32 (E.aux_sym_7328 - E.m₁) / (E.P : ℝ) ^ k) *
          ((J + 1) * E.auxDef_5233 + 1 / ((E.N₁ : ℝ) - 1)) := by
  classical
  set F : L ≃ₐ[ℚ] L := E.aux_sym_2504 ^ k * τ with hF
  have hβ : 0 < E.g.β := E.g.fld_2271
  have hη : 0 < E.g.η := E.g.fld_2681
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
  have hN1 : 0 < (E.N₁ : ℝ) - 1 := by linarith
  have h_step_25930 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.aux_sym_10850
  have h_step_13890 : 0 < (E.P : ℝ) ^ k := pow_pos (by linarith) k
  have hlen : E.g.η ≤ E.auxDef_5233 := by unfold AuxNs3964.auxDef_5233; nlinarith
  have h_step_20644 : E.auxDef_5233 ≤ E.N₁ * E.g.η := by unfold AuxNs3964.auxDef_5233; nlinarith
  have h_step_1900 : E.auxDef_5233 ≤ 1 := by have := E.fld_1624; linarith
  have hlen0 : 0 < E.auxDef_5233 := lt_of_lt_of_le hη hlen
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have aux_sym_8976 := aux_lt_lem_1328 E
  set f : ℝ → ℝ := fun μ => g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g F (Real.log (a₀ / μ)) with h_step_21895
  have aux_sym_875 : ∀ μ, f μ ≤ (n : ℝ) ^ 2 := fun μ => by
    rw [sq]; exact mul_le_mul (hgn _ _) (hgn _ _) (hg0 _ _) aux_sym_1930
  have hshift : ∀ μ, 0 < μ →
      Real.log (a₀ / μ) - k * Real.log E.P = Real.log (a₀ / ((E.P : ℝ) ^ k * μ)) := by
    intro μ hμ
    rw [Real.log_div ha.ne' hμ.ne', Real.log_div ha.ne' (mul_pos h_step_13890 hμ).ne', Real.log_mul h_step_13890.ne' hμ.ne',
      Real.log_pow]
    ring
  have hinv : ∀ x, 0 < x → a₀ * Real.exp (-Real.log (a₀ / x)) = x := by
    intro x hx
    rw [Real.exp_neg, Real.exp_log (div_pos ha hx)]
    field_simp
  have h_step_23251 : ∀ μ, 0 < μ → f μ ≠ 0 → E.g.β < μ ∧ (E.P : ℝ) ^ k * μ ≤ E.expDef_32 (E.aux_sym_7328 - E.m₁) := by
    intro μ hμ aux_sym_8036
    have h1 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) ≠ 0 := fun h => aux_sym_8036 (by simp only [h_step_21895, h, zero_mul])
    have h2 : g F (Real.log (a₀ / μ)) ≠ 0 := fun h => aux_sym_8036 (by simp only [h_step_21895, h, mul_zero])
    have s1 := (hsupp τ _ h1).2
    have s2 := (hsupp F _ h2).1
    rw [hshift μ hμ, hinv _ (by positivity)] at s1
    rw [hinv _ hμ] at s2
    exact ⟨s2, s1⟩
  have h_step_37926 : 0 ≤ 4 * (n : ℝ) ^ 2 * (E.expDef_32 (E.aux_sym_7328 - E.m₁) / (E.P : ℝ) ^ k) *
      ((J + 1) * E.auxDef_5233 + 1 / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (aux_sym_8976 _).le h_step_13890.le))
      (add_nonneg (mul_nonneg (by positivity) hlen0.le) (one_div_nonneg.2 hN1.le))
  have h_step_28609 : 0 ≤ ∑ j ∈ (Finset.range E.aux_sym_7328).filter (fun j => j + k * E.m₁ < E.aux_sym_7328),
      E.auxDef_5233 * E.expDef_32 j * (c F j : ℝ) * c τ (j + k * E.m₁) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (aux_sym_8976 j).le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have aux_sym_9143 : (k + 1) * E.m₁ = k * E.m₁ + E.m₁ := by ring
  have h_step_34737 := E.fld_2823
  by_cases hM : (k + 1) * E.m₁ ≤ E.aux_sym_7328
  swap
  · have hz : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ = 0 := by
      intro μ hμ
      by_contra aux_sym_8036
      obtain ⟨h1, h2⟩ := h_step_23251 μ hμ aux_sym_8036
      have hlt : E.aux_sym_7328 - E.m₁ < 0 + k * E.m₁ := by
        rw [aux_sym_9143] at hM; rw [zero_add]
        generalize k * E.m₁ = t at hM ⊢
        omega
      have h3 := aux_lt_lem_99 E hlt
      rw [aux_eq_lem_7306, aux_eq_lem_2839] at h3
      have := mul_lt_mul_of_pos_left h1 h_step_13890
      linarith
    rw [setIntegral_eq_zero_of_forall_eq_zero hz]
    linarith

  set M := E.aux_sym_7328 - (k + 1) * E.m₁ with h_step_20107
  have hMk : M + k * E.m₁ = E.aux_sym_7328 - E.m₁ := by
    have h := hM
    rw [aux_sym_9143] at h
    rw [h_step_20107, aux_sym_9143]
    generalize k * E.m₁ = t at h ⊢
    omega
  have h_step_17673 : M ≤ E.aux_sym_7328 := Nat.sub_le _ _
  set X := E.expDef_32 M with hX
  have h_step_54353 : 0 < X := aux_sym_8976 M
  have h_step_52942 : (E.P : ℝ) ^ k * X = E.expDef_32 (E.aux_sym_7328 - E.m₁) := by rw [← hMk, aux_eq_lem_7306]
  have h_step_29448 : E.expDef_32 (E.aux_sym_7328 - E.m₁) / (E.P : ℝ) ^ k = X := by rw [← h_step_52942]; field_simp
  rw [h_step_29448]
  set h_step_40846 : (L ≃ₐ[ℚ] L) → ℕ → Prop := fun σ i => ∀ v ∈ s σ,
    v < Real.log (a₀ / (E.expDef_32 i * Real.exp E.auxDef_5233)) ∨ Real.log (a₀ / E.expDef_32 i) < v with h_step_52666
  set G := (Finset.range M).filter (fun j => h_step_40846 F j ∧ h_step_40846 τ (j + k * E.m₁)) with hG
  set aux_sym_5701 := (Finset.range M).filter (fun j => ¬(h_step_40846 F j ∧ h_step_40846 τ (j + k * E.m₁))) with h_step_14542
  have h_step_39851 : ∀ j, j < M → j < E.aux_sym_7328 ∧ j + k * E.m₁ < E.aux_sym_7328 := by
    intro j hj
    have := Nat.sub_le E.aux_sym_7328 E.m₁
    have h2 := hMk
    generalize k * E.m₁ = t at h2 ⊢
    constructor <;> omega
  have h_step_52890 : 1 < Real.exp E.auxDef_5233 := by linarith [Real.add_one_le_exp E.auxDef_5233]
  have h_step_44564 : (aux_sym_5701.card : ℝ) ≤ 2 * J := by
    have hc : aux_sym_5701.card ≤ J + J :=
      (finset_card_lem_4 E ha (s F) (s τ) (k * E.m₁) M).trans (add_le_add (hs F) (hs τ))
    have : (aux_sym_5701.card : ℝ) ≤ ((J + J : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at this; linarith
  have aux_sym_4071 : ∀ j ∈ G, (c F j : ℝ) ≤ n ∧ (c τ (j + k * E.m₁) : ℝ) ≤ n := by
    intro j hj
    obtain ⟨h_step_27819, aux_sym_3576, h_step_41797⟩ := Finset.mem_filter.1 hj
    obtain ⟨hj1, hj2⟩ := h_step_39851 j (Finset.mem_range.1 h_step_27819)
    have hmem : ∀ i, E.expDef_32 i * Real.exp E.auxDef_5233 ∈ E.aux_sym_3794 i := fun i => by
      rw [exp_eq_lem_57]
      exact ⟨by have := mul_lt_mul_of_pos_left h_step_52890 (aux_sym_8976 i); linarith, le_rfl⟩
    exact ⟨by rw [← h_step_52168 F j hj1 aux_sym_3576 _ (hmem j)]; exact hgn _ _,
      by rw [← h_step_52168 τ _ hj2 h_step_41797 _ (hmem _)]; exact hgn _ _⟩

  have hind : ∀ a b C : ℝ, Integrable ((Set.Ioc a b).indicator (fun _ : ℝ => C)) := fun a b C =>
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have h_step_14282 : ∀ a b C : ℝ, a ≤ b → ∫ x, (Set.Ioc a b).indicator (fun _ : ℝ => C) x = (b - a) * C :=
    fun a b C hab => by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  have hpe : ∀ j, E.expDef_32 j ≤ E.expDef_32 j * Real.exp E.auxDef_5233 := fun j => by
    have := mul_le_mul_of_nonneg_left h_step_52890.le (aux_sym_8976 j).le
    linarith
  have aux_sym_1561 : ∀ j, E.expDef_32 j * Real.exp E.auxDef_5233 ≤ E.expDef_32 (j + 1) := fun j => by
    rw [exp_eq_lem_107]
    have h3 : 1 ≤ Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η]
    have := mul_le_mul_of_nonneg_left h3 (mul_pos (aux_sym_8976 j) (Real.exp_pos E.auxDef_5233)).le
    linarith
  set S1 : ℝ → ℝ := fun μ => ∑ j ∈ G, (Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233)).indicator
    (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ with hS1
  set aux_sym_7370 : ℝ → ℝ := fun μ => ∑ j ∈ aux_sym_5701, (Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233)).indicator
    (fun _ => (n : ℝ) ^ 2) μ with hS2
  set aux_sym_9301 : ℝ → ℝ := fun μ => ∑ j ∈ Finset.range M,
    (Set.Ioc (E.expDef_32 j * Real.exp E.auxDef_5233) (E.expDef_32 (j + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ with aux_sym_6639
  have h_step_36010 : ∀ μ, 0 ≤ S1 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h_step_14798 : ∀ μ, 0 ≤ aux_sym_7370 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h_step_52864 : ∀ μ, 0 ≤ aux_sym_9301 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h_step_1396 : Integrable S1 := integrable_finset_sum _ fun j _ => hind _ _ _
  have h_step_56108 : Integrable aux_sym_7370 := integrable_finset_sum _ fun j _ => hind _ _ _
  have h_step_47294 : Integrable aux_sym_9301 := integrable_finset_sum _ fun j _ => hind _ _ _
  have aux_sym_2202 : ∀ μ, 0 < μ → f μ ≤ S1 μ + aux_sym_7370 μ + aux_sym_9301 μ := by
    intro μ hμ
    by_cases aux_sym_8036 : f μ = 0
    · rw [aux_sym_8036]; linarith [h_step_36010 μ, h_step_14798 μ, h_step_52864 μ]
    obtain ⟨h_step_27247, h_step_28649⟩ := h_step_23251 μ hμ aux_sym_8036
    have h_step_48595 : μ ≤ X := by
      rw [← h_step_52942] at h_step_28649
      exact le_of_mul_le_mul_left h_step_28649 h_step_13890
    have aux_sym_7333 : M ≠ 0 := by
      intro h0
      have : X = E.g.β := by rw [hX, h0, aux_eq_lem_2839]
      linarith
    have hex : ∃ i, μ ≤ E.expDef_32 (i + 1) :=
      ⟨M - 1, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero aux_sym_7333)]; exact h_step_48595⟩
    have hj1 : μ ≤ E.expDef_32 (Nat.find hex + 1) := Nat.find_spec hex
    have hj0 : E.expDef_32 (Nat.find hex) < μ := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, aux_eq_lem_2839]; exact h_step_27247
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel hpos] at this
        exact lt_of_not_ge this
    have h_step_27819 : Nat.find hex < M := by
      have := Nat.find_min' hex (show μ ≤ E.expDef_32 (M - 1 + 1) by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero aux_sym_7333)]; exact h_step_48595)
      omega
    set j := Nat.find hex with h_step_49728
    have h_step_15774 : j ∈ Finset.range M := Finset.mem_range.2 h_step_27819
    by_cases aux_sym_7472 : μ ≤ E.expDef_32 j * Real.exp E.auxDef_5233
    · have hI : μ ∈ Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233) := ⟨hj0, aux_sym_7472⟩
      by_cases hgd : h_step_40846 F j ∧ h_step_40846 τ (j + k * E.m₁)
      · have h_step_24780 : j ∈ G := Finset.mem_filter.2 ⟨h_step_15774, hgd⟩
        obtain ⟨h_step_18756, h_step_24068⟩ := h_step_39851 j h_step_27819
        have e1 : g F (Real.log (a₀ / μ)) = c F j :=
          h_step_52168 F j h_step_18756 hgd.1 μ (by rw [exp_eq_lem_57]; exact hI)
        have hI' : (E.P : ℝ) ^ k * μ ∈ E.aux_sym_3794 (j + k * E.m₁) := by
          rw [exp_eq_lem_57, aux_eq_lem_7306]
          exact ⟨mul_lt_mul_of_pos_left hj0 h_step_13890, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left aux_sym_7472 h_step_13890.le⟩
        have e2 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) = c τ (j + k * E.m₁) := by
          rw [hshift μ hμ]; exact h_step_52168 τ _ h_step_24068 hgd.2 _ hI'
        have hfμ : f μ = (c F j : ℝ) * c τ (j + k * E.m₁) := by
          simp only [h_step_21895, e1, e2]; ring
        have hle : f μ ≤ S1 μ := by
          rw [hfμ, hS1]
          calc (c F j : ℝ) * c τ (j + k * E.m₁)
              = (Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233)).indicator
                  (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.expDef_32 i)
                  (E.expDef_32 i * Real.exp E.auxDef_5233)).indicator (fun _ => (c F i : ℝ) * c τ (i + k * E.m₁)) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_step_24780
        linarith [h_step_14798 μ, h_step_52864 μ]
      · have h_step_27973 : j ∈ aux_sym_5701 := Finset.mem_filter.2 ⟨h_step_15774, hgd⟩
        have hle : (n : ℝ) ^ 2 ≤ aux_sym_7370 μ := by
          rw [hS2]
          calc (n : ℝ) ^ 2 = (Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233)).indicator
                  (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.expDef_32 i)
                  (E.expDef_32 i * Real.exp E.auxDef_5233)).indicator (fun _ => (n : ℝ) ^ 2) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_step_27973
        linarith [aux_sym_875 μ, h_step_36010 μ, h_step_52864 μ]
    · have h_step_15045 : μ ∈ Set.Ioc (E.expDef_32 j * Real.exp E.auxDef_5233) (E.expDef_32 (j + 1)) := ⟨lt_of_not_ge aux_sym_7472, hj1⟩
      have hle : (n : ℝ) ^ 2 ≤ aux_sym_9301 μ := by
        rw [aux_sym_6639]
        calc (n : ℝ) ^ 2 = (Set.Ioc (E.expDef_32 j * Real.exp E.auxDef_5233) (E.expDef_32 (j + 1))).indicator
                (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem h_step_15045]
          _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.expDef_32 i * Real.exp E.auxDef_5233)
                (E.expDef_32 (i + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ)
              (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_step_15774
      linarith [aux_sym_875 μ, h_step_36010 μ, h_step_14798 μ]

  have aux_sym_706 : ∀ μ, 0 ≤ f μ := fun μ => mul_nonneg (hg0 _ _) (hg0 _ _)
  have h_step_38964 : Integrable (fun μ => S1 μ + aux_sym_7370 μ + aux_sym_9301 μ) := (h_step_1396.add h_step_56108).add h_step_47294
  have aux_sym_6716 : ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ in Set.Ioi 0, (S1 μ + aux_sym_7370 μ + aux_sym_9301 μ) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => aux_sym_706 μ) h_step_38964.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => aux_sym_2202 μ hμ)
  have aux_sym_7381 : ∫ μ in Set.Ioi 0, (S1 μ + aux_sym_7370 μ + aux_sym_9301 μ) ≤ ∫ μ, (S1 μ + aux_sym_7370 μ + aux_sym_9301 μ) :=
    setIntegral_le_integral h_step_38964
      (Filter.Eventually.of_forall fun μ => by
        show (0 : ℝ) ≤ S1 μ + aux_sym_7370 μ + aux_sym_9301 μ
        linarith [h_step_36010 μ, h_step_14798 μ, h_step_52864 μ])
  have hsplit : ∫ μ, (S1 μ + aux_sym_7370 μ + aux_sym_9301 μ) = (∫ μ, S1 μ) + (∫ μ, aux_sym_7370 μ) + ∫ μ, aux_sym_9301 μ := by
    have e1 := integral_add (h_step_1396.add h_step_56108) h_step_47294
    have e2 := integral_add h_step_1396 h_step_56108
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2]
  have hI1 : ∫ μ, S1 μ = ∑ j ∈ G, (E.expDef_32 j * Real.exp E.auxDef_5233 - E.expDef_32 j) *
      ((c F j : ℝ) * c τ (j + k * E.m₁)) := by
    simp only [hS1]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_step_14282 _ _ _ (hpe j)
  have hI2 : ∫ μ, aux_sym_7370 μ = ∑ j ∈ aux_sym_5701, (E.expDef_32 j * Real.exp E.auxDef_5233 - E.expDef_32 j) * (n : ℝ) ^ 2 := by
    simp only [hS2]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_step_14282 _ _ _ (hpe j)
  have aux_sym_6526 : ∫ μ, aux_sym_9301 μ = ∑ j ∈ Finset.range M,
      (E.expDef_32 (j + 1) - E.expDef_32 j * Real.exp E.auxDef_5233) * (n : ℝ) ^ 2 := by
    simp only [aux_sym_6639]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_step_14282 _ _ _ (aux_sym_1561 j)
  set aux_sym_10453 := ∑ j ∈ Finset.range M, E.expDef_32 j with h_step_50624
  have h_step_31674 : 0 ≤ aux_sym_10453 := Finset.sum_nonneg fun j _ => (aux_sym_8976 j).le
  have h_step_39632 : (Real.exp E.auxDef_5233 * Real.exp E.g.η - 1) * aux_sym_10453 = X - E.g.β := exp_finset_eq_lem_3 E M
  have hr : E.N₁ * E.g.η ≤ Real.exp E.auxDef_5233 * Real.exp E.g.η - 1 := by
    rw [← Real.exp_add]
    have e : E.auxDef_5233 + E.g.η = E.N₁ * E.g.η := by unfold AuxNs3964.auxDef_5233; ring
    have := Real.add_one_le_exp (E.auxDef_5233 + E.g.η)
    linarith
  have h_step_44574 : (E.N₁ : ℝ) * E.g.η * aux_sym_10453 ≤ X := by
    have := mul_le_mul_of_nonneg_right hr h_step_31674
    linarith
  have h_step_55228 : E.g.η * aux_sym_10453 ≤ X / ((E.N₁ : ℝ) - 1) := by
    rw [le_div_iff₀ hN1]
    have h0 := mul_nonneg hη.le h_step_31674
    have e : E.g.η * aux_sym_10453 * ((E.N₁ : ℝ) - 1) = (E.N₁ : ℝ) * E.g.η * aux_sym_10453 - E.g.η * aux_sym_10453 := by ring
    rw [e]
    linarith
  have h_step_3018 : Real.exp E.auxDef_5233 - 1 ≤ E.auxDef_5233 + E.auxDef_5233 ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := E.auxDef_5233) (by rw [abs_of_pos hlen0]; exact h_step_1900)
    linarith [le_abs_self (Real.exp E.auxDef_5233 - 1 - E.auxDef_5233)]

  have aux_sym_9572 : ∑ j ∈ G, (E.expDef_32 j * Real.exp E.auxDef_5233 - E.expDef_32 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
      ∑ j ∈ (Finset.range E.aux_sym_7328).filter (fun j => j + k * E.m₁ < E.aux_sym_7328),
        E.auxDef_5233 * E.expDef_32 j * (c F j : ℝ) * c τ (j + k * E.m₁) + (n : ℝ) ^ 2 * X * E.auxDef_5233 := by
    have hper : ∀ j ∈ G, (E.expDef_32 j * Real.exp E.auxDef_5233 - E.expDef_32 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
        E.auxDef_5233 * E.expDef_32 j * (c F j : ℝ) * c τ (j + k * E.m₁) + E.auxDef_5233 ^ 2 * (n : ℝ) ^ 2 * E.expDef_32 j := by
      intro j hj
      obtain ⟨h1, h2⟩ := aux_sym_4071 j hj
      have ha' := (aux_sym_8976 j).le
      have hcc : (c F j : ℝ) * c τ (j + k * E.m₁) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) aux_sym_1930
      have h_step_37600 : 0 ≤ (c F j : ℝ) * c τ (j + k * E.m₁) := by positivity
      have aux_sym_1323 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_3018 ha') h_step_37600
      have aux_sym_1492 := mul_le_mul_of_nonneg_left hcc (mul_nonneg (sq_nonneg E.auxDef_5233) ha')
      linarith
    have hsub : G ⊆ (Finset.range E.aux_sym_7328).filter (fun j => j + k * E.m₁ < E.aux_sym_7328) := by
      intro j hj
      obtain ⟨h_step_27819, -⟩ := Finset.mem_filter.1 hj
      obtain ⟨h1, h2⟩ := h_step_39851 j (Finset.mem_range.1 h_step_27819)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩
    have hs1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (aux_sym_8976 j).le) (Nat.cast_nonneg (c F j)))
        (Nat.cast_nonneg (c τ (j + k * E.m₁))))
    have aux_sym_4074 : ∑ j ∈ G, E.expDef_32 j ≤ aux_sym_10453 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => (aux_sym_8976 j).le)
    have h_step_49251 : E.auxDef_5233 ^ 2 * aux_sym_10453 ≤ E.auxDef_5233 * X := by
      have a0 := mul_le_mul_of_nonneg_right h_step_20644 h_step_31674
      have a1 := mul_le_mul_of_nonneg_left a0 hlen0.le
      have a2 := mul_le_mul_of_nonneg_left h_step_44574 hlen0.le
      linarith
    have aux_sym_8407 := mul_le_mul_of_nonneg_left aux_sym_4074 (mul_nonneg (sq_nonneg E.auxDef_5233) (sq_nonneg (n : ℝ)))
    have aux_sym_6691 := mul_le_mul_of_nonneg_left h_step_49251 (sq_nonneg (n : ℝ))
    calc _ ≤ ∑ j ∈ G, (E.auxDef_5233 * E.expDef_32 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.auxDef_5233 ^ 2 * (n : ℝ) ^ 2 * E.expDef_32 j) := Finset.sum_le_sum hper
      _ = ∑ j ∈ G, E.auxDef_5233 * E.expDef_32 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.auxDef_5233 ^ 2 * (n : ℝ) ^ 2 * ∑ j ∈ G, E.expDef_32 j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have aux_sym_10464 : ∑ j ∈ aux_sym_5701, (E.expDef_32 j * Real.exp E.auxDef_5233 - E.expDef_32 j) * (n : ℝ) ^ 2 ≤
      2 * J * (2 * E.auxDef_5233 * X * (n : ℝ) ^ 2) := by
    have aux_sym_2439 : 0 ≤ 2 * E.auxDef_5233 * X * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlen0.le) h_step_54353.le) (sq_nonneg _)
    have hper : ∀ j ∈ aux_sym_5701, (E.expDef_32 j * Real.exp E.auxDef_5233 - E.expDef_32 j) * (n : ℝ) ^ 2 ≤
        2 * E.auxDef_5233 * X * (n : ℝ) ^ 2 := by
      intro j hj
      have h_step_27819 := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      have h_step_34167 : E.expDef_32 j ≤ X := aux_le_lem_8824 E h_step_27819.le
      have aux_sym_1323 := mul_le_mul_of_nonneg_left h_step_3018 (aux_sym_8976 j).le
      have hsq : E.auxDef_5233 ^ 2 ≤ E.auxDef_5233 := by
        have := mul_le_mul_of_nonneg_left h_step_1900 hlen0.le
        linarith
      have aux_sym_1492 : E.expDef_32 j * (E.auxDef_5233 + E.auxDef_5233 ^ 2) ≤ X * (2 * E.auxDef_5233) :=
        mul_le_mul h_step_34167 (by linarith) (add_nonneg hlen0.le (sq_nonneg _)) h_step_54353.le
      have aux_sym_4257 : E.expDef_32 j * Real.exp E.auxDef_5233 - E.expDef_32 j ≤ 2 * E.auxDef_5233 * X := by linarith
      exact mul_le_mul_of_nonneg_right aux_sym_4257 (sq_nonneg _)
    calc _ ≤ ∑ _j ∈ aux_sym_5701, 2 * E.auxDef_5233 * X * (n : ℝ) ^ 2 := Finset.sum_le_sum hper
      _ = aux_sym_5701.card * (2 * E.auxDef_5233 * X * (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_step_44564 aux_sym_2439
  have aux_sym_9278 : ∑ j ∈ Finset.range M, (E.expDef_32 (j + 1) - E.expDef_32 j * Real.exp E.auxDef_5233) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1) + E.auxDef_5233 * X) := by
    have hper : ∀ j ∈ Finset.range M, (E.expDef_32 (j + 1) - E.expDef_32 j * Real.exp E.auxDef_5233) * (n : ℝ) ^ 2 ≤
        E.g.η * (Real.exp E.auxDef_5233 * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.expDef_32 j := by
      intro j _
      have h4 : 0 < E.expDef_32 j * Real.exp E.auxDef_5233 := mul_pos (aux_sym_8976 j) (Real.exp_pos _)
      have q := mul_le_mul_of_nonneg_left (exp_le_lem_279 E.g.η) h4.le
      have q' : E.expDef_32 (j + 1) - E.expDef_32 j * Real.exp E.auxDef_5233 ≤
          E.g.η * (Real.exp E.auxDef_5233 * Real.exp E.g.η) * E.expDef_32 j := by
        rw [exp_eq_lem_107]; linarith
      have := mul_le_mul_of_nonneg_right q' (sq_nonneg (n : ℝ))
      linarith
    have hsum : ∑ j ∈ Finset.range M, E.g.η * (Real.exp E.auxDef_5233 * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.expDef_32 j =
        E.g.η * (Real.exp E.auxDef_5233 * Real.exp E.g.η) * (n : ℝ) ^ 2 * aux_sym_10453 := by
      rw [h_step_50624, Finset.mul_sum]
    have hrS : (Real.exp E.auxDef_5233 * Real.exp E.g.η) * aux_sym_10453 ≤ aux_sym_10453 + X := by linarith
    have h_step_41178 : E.g.η * X ≤ E.auxDef_5233 * X := mul_le_mul_of_nonneg_right hlen h_step_54353.le
    have c1 := mul_le_mul_of_nonneg_left hrS (mul_nonneg hη.le (sq_nonneg (n : ℝ)))
    have c2 := mul_le_mul_of_nonneg_left (add_le_add h_step_55228 h_step_41178) (sq_nonneg (n : ℝ))
    calc _ ≤ _ := Finset.sum_le_sum hper
      _ = _ := hsum
      _ ≤ _ := by linarith
  have aux_sym_1386 : 0 ≤ (n : ℝ) ^ 2 * X * E.auxDef_5233 := mul_nonneg (mul_nonneg (sq_nonneg _) h_step_54353.le) hlen0.le
  have aux_sym_5010 : 0 ≤ (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg h_step_54353.le hN1.le)
  have hq3 : X / ((E.N₁ : ℝ) - 1) = X * (1 / ((E.N₁ : ℝ) - 1)) := by ring
  calc ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ, (S1 μ + aux_sym_7370 μ + aux_sym_9301 μ) := aux_sym_6716.trans aux_sym_7381
    _ = _ := by rw [hsplit, hI1, hI2, aux_sym_6526]
    _ ≤ _ := by rw [hq3] at aux_sym_9278 aux_sym_5010; linarith

end aux_sym_10207.AuxNs5117
