module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886

open NumberField IsDedekindDomain Module AuxNs6654
open scoped Nat

namespace AuxNs2487

theorem of_number_field_lem_33 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : AuxNs1953 L K g} {H H' : ℝ} (h : auxDef_326 m H) (le : H ≤ H') : auxDef_326 m H' := by
  obtain ⟨L₁, _, _, a, hL⟩ := h
  exact ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => by
    obtain ⟨I, h₀, h₁, h₂⟩ := hL L' K' b hb
    exact ⟨I, h₀, h₁, h₂.trans le⟩⟩

theorem aux_le_lem_178 (D d : ℕ) :
    0 ≤ logDef_144 D d ∧ logDef_144 D d ≤ D * d * (D + D !) := by
  have h₁ : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have h₂ : 0 ≤ Real.log (D ! : ℕ) := Real.log_natCast_nonneg _
  have h₃ : Real.log D ≤ D := Real.log_le_self (Nat.cast_nonneg _)
  have h₄ : Real.log (D ! : ℕ) ≤ (D ! : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  unfold logDef_144
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity)⟩

theorem aux_lem_1077 {h B h_step_51748 X aux_sym_4261 E c₁ T c₂ d k q g : ℝ} (hh : 2 * h ≤ B * h_step_51748 + c₁)
    (hΔ : h_step_51748 ≤ k * X + aux_sym_4261) (hq : q = d * k) (hd : 1 ≤ d) (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hBg : B ≤ g + 1) (hCD : 0 ≤ aux_sym_4261) (hCE : aux_sym_4261 ≤ E) (hc₁ : 0 ≤ c₁) (h_step_14040 : c₁ ≤ T) :
    2 * h / q + c₂ ≤ B * (X / d) + ((g + 1) * E + T + c₂) := by
  have hdk : 1 ≤ d * k := one_le_mul_of_one_le_of_one_le hd hk
  have aux_sym_6653 : d ≠ 0 := by positivity
  have hR : 0 ≤ B * aux_sym_4261 + c₁ := by positivity
  have main : 2 * h / q ≤ B * (X / d) + (B * aux_sym_4261 + c₁) := by
    rw [hq, div_le_iff₀ (by positivity)]
    have e : (B * (X / d) + (B * aux_sym_4261 + c₁)) * (d * k) = B * X * k + (B * aux_sym_4261 + c₁) * (d * k) := by
      field_simp
    have h₁ : B * h_step_51748 ≤ B * (k * X + aux_sym_4261) := mul_le_mul_of_nonneg_left hΔ hB
    have h₂ : B * aux_sym_4261 + c₁ ≤ (B * aux_sym_4261 + c₁) * (d * k) := le_mul_of_one_le_right hR hdk
    nlinarith
  have h_step_31046 : B * aux_sym_4261 ≤ (g + 1) * E :=
    (mul_le_mul_of_nonneg_right hBg hCD).trans (mul_le_mul_of_nonneg_left hCE (by linarith))
  linarith

end AuxNs2487

open AuxNs2487 in
public theorem aux_lem_21130 : AuxNs2487 := by
  intro h_step_7145 h_step_5457 h_step_29544 h_step_16375 h_step_6774 hdisc hrel M₁ M₂ C₁ C₂ hθ aux_sym_4595 n K _ A aux_sym_10215 S hS m hm
  obtain ⟨_, h_step_23956⟩ := hθ A.dim n
  obtain ⟨_, h_step_27032⟩ := aux_sym_4595 A.dim
  obtain ⟨M, h_step_20107⟩ : ∃ M, 8 * M₁ A.dim n * M₂ A.dim = M := ⟨_, rfl⟩
  have hM : 0 < M := by rw [← h_step_20107]; positivity
  have h_step_21241 : 8 ∣ M := ⟨M₁ A.dim n * M₂ A.dim, by rw [← h_step_20107, mul_assoc]⟩
  have h1 : M₁ A.dim n ∣ M := ⟨8 * M₂ A.dim, by rw [← h_step_20107]; ring⟩
  have h2 : M₂ A.dim ∣ M := ⟨8 * M₁ A.dim n, by rw [← h_step_20107]; ring⟩
  obtain ⟨_, h_step_21305⟩ := h_step_29544 M hM h_step_21241 A.dim (finrank ℚ K)
  obtain ⟨σ, Ω, h_step_54887, h_step_44887⟩ := id aux_sym_10215
  obtain ⟨L, _, _, _, j, i, y, h_step_43967, aux_sym_8921, hi, hy, hζ, h_step_30331, hunr⟩ :=
    h_step_21305 K A σ Ω S rfl rfl h_step_54887 h_step_44887 hS
  haveI := h_step_43967
  obtain ⟨F, _, _, ρ, ψ, hρ, hψ⟩ := h_step_16375 M hM h_step_21241 K A σ Ω h_step_54887 h_step_44887 L j i y hi hy h_step_30331
  obtain ⟨m', h_step_40667, hcoeff, h_step_4221⟩ :=
    h_step_6774 A.dim K L A.auxDef_212 (intermediateFieldMvpolyAlgHomDef_5 hM ρ) ψ hψ m
  have hm' : m'.AuxNs315 := fun s => by rw [h_step_4221]; exact hm _
  have hc : auxDef_10208 m := h_step_5457 n K A aux_sym_10215 S hS m hm
  obtain ⟨hmul, hdn⟩ :=
    h_step_7145 A.dim K L A.auxDef_212 (intermediateFieldMvpolyAlgHomDef_5 hM ρ) ψ m m' hψ h_step_40667 hcoeff h_step_4221
  obtain ⟨U, t, u, N, h_step_19676⟩ := id h_step_44887
  have hr := hrel M hM h_step_21241 K A σ Ω U t u N h_step_54887 h_step_19676 L j i y hi hy h_step_30331
  have hst := h_step_27032 M hM h2 Ω h_step_54887 L i y hy hζ hr F ρ hρ m' hm' (hmul.2 hc)
  have hh := h_step_23956 M hM h1 Ω h_step_54887 L i y hy
  obtain ⟨D, h_step_7547⟩ : ∃ D, auxDef_11521 M A.dim (finrank ℚ K) = D := ⟨_, rfl⟩
  rw [h_step_7547] at aux_sym_8921 hunr
  have hΔ := hdisc D (finrank ℚ K) K L rfl aux_sym_8921 S hunr
  have hrank : finrank ℚ K * finrank K L = finrank ℚ L := Module.finrank_mul_finrank ℚ K L
  have h_step_27044 : 0 < finrank ℚ L := Module.finrank_pos
  have h_step_17142 : 0 < finrank K L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hrank; omega
  have h_step_21006 : 0 < finrank ℚ K := Module.finrank_pos
  have h_step_6363 : finrank ℚ L ≤ D * finrank ℚ K := by
    rw [← hrank, mul_comm]; exact Nat.mul_le_mul_right _ aux_sym_8921
  have h_step_14040 : (C₁ A.dim n M (finrank ℚ L) : ℝ) ≤
      ∑ d' ∈ Finset.range (D * finrank ℚ K + 1), (C₁ A.dim n M d' : ℝ) :=
    Finset.single_le_sum (f := fun d' => (C₁ A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h_step_6363))
  have hBg : (A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ) ≤ A.dim + 1 := by
    have : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [(A.dim.cast_nonneg : (0 : ℝ) ≤ A.dim)]
  obtain ⟨hCD, hCE⟩ := aux_le_lem_178 D (finrank ℚ K)
  refine of_number_field_lem_33 (hdn _ hst) ?_
  simp only [aux_sym_9884, h_step_20107, h_step_7547]
  push_cast
  exact aux_lem_1077 hh hΔ (by exact_mod_cast hrank.symm) (by exact_mod_cast h_step_21006)
    (by exact_mod_cast h_step_17142) (by positivity) hBg hCD hCE (Nat.cast_nonneg _) h_step_14040

end aux_sym_5167.aux_sym_6953.AuxNs4886
