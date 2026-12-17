import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

variable {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n}

private theorem aux_sym_8324 (h : L.AuxNs220) : (2 : ℝ) ≤ L.U := by
  have h_step_40367 : (100 : ℝ) ≤ L.U := by exact_mod_cast h.aux_sym_9825.1
  linarith

private theorem aux_le_lem_9799 (h : L.AuxNs220) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (aux_sym_8324 h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (aux_sym_8324 h)) hk.ne')

private theorem aux_le_lem_73 (h : L.AuxNs220) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (aux_sym_8324 h))

private theorem aux_le_lem_6335 (h : L.AuxNs220) : (1 : ℝ) ≤ L.S.lam := (aux_le_lem_73 h 30).trans h.lam.1

private theorem aux_le_lem_254 (h : L.AuxNs220) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1

private theorem aux_sym_3746 (h : L.AuxNs220) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (aux_le_lem_254 h)) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem aux_le_lem_756 (h : L.AuxNs220) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (aux_le_lem_254 h)

private theorem aux_le_lem_7987 (h : L.AuxNs220) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (aux_le_lem_254 h)) (aux_le_lem_73 h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (aux_sym_3746 h) (Nat.cast_nonneg _)
    _ = L.top := by rw [aux_sym_1884.top]; ring

private theorem aux_lem_14500 (h : L.AuxNs220) {y : A.M.F} {E : ℝ} (hy : A.AuxNs12 L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.AuxNs1402 y := by
  obtain ⟨fin, aux_sym_5829, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.aux_sym_4644 :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.aux_sym_9825.1]) 15)).trans h.low.1
  have h_step_48837 : 2 * L.top ≤ L.S.aux_sym_9049 :=
    (mul_le_mul_of_nonneg_right (aux_le_lem_9799 h (by norm_num : 0 < 16)) (aux_le_lem_756 h)).trans
      h.low.2.1
  exact ⟨fin, aux_sym_10033.AuxNs2652.mono aux_sym_5829 hρ, hD.trans (hE.trans h_step_48837)⟩

private theorem aux_le_lem_7303 (h : L.AuxNs220) : L.S.aux_sym_9945 ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (aux_sym_3746 h)
  have hR : (1 : ℝ) ≤ L.S.aux_sym_4644 := by exact_mod_cast L.S.one_le
  have h_step_832 : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [aux_sym_8324 h]) 3
  have hsq : (L.S.aux_sym_4644 : ℝ) ^ 2 ≤ (L.S.aux_sym_4644 : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h_step_28065 : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := aux_le_lem_9799 h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this h_step_832.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3 := by positivity
  have aux_sym_5952 : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (aux_le_lem_254 h) (one_le_pow₀ (aux_le_lem_6335 h))
  rw [aux_sym_1884.h, le_div_iff₀ h_step_832, AuxNs218.aux_sym_9945]
  calc 2 * L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h_step_28065 hc₀
    _ ≤ L.J := h.aux_sym_2476
    _ ≤ _ := aux_sym_5952

private theorem aux_lem_12023 (h : L.AuxNs220) : L.S.aux_sym_79 ≤ L.ε / 2 := by
  have h_step_4066 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [aux_sym_8324 h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [aux_sym_1884.ε, le_div_iff₀ h_step_4066]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (aux_le_lem_9799 h (by norm_num)) h_step_4066.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]

private theorem aux_le_lem_9341 (h : L.AuxNs220) (h0 : 0 ≤ L.S.aux_sym_5341) : L.S.aux_sym_5341 ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (aux_le_lem_73 h 15)).trans h.aux_sym_5341.1

private theorem aux_le_lem_6490 (h : L.AuxNs220) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.aux_sym_8911 - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.aux_sym_8911 - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.aux_sym_8911 - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (aux_le_lem_9799 h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.aux_sym_10912.2.2.1

private theorem aux_le_lem_2524 (h : L.AuxNs220) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (aux_le_lem_6490 h hk)
  have : 0 ≤ (n : ℝ) * L.S.aux_sym_8911 := mul_nonneg (Nat.cast_nonneg _) h.aux_sym_10912.2.2.2.1
  linarith

theorem aux_lem_29862 : auxDef_13175 := by
  intro aux_sym_4862 transfer aux_sym_5561 aux_sym_5813 finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z aux_sym_5944
  have K := aux_sym_4862 L.S
  have h_step_44348 : AuxNs6477 (Z ∘ Sum.inl) z 0 := aux_sym_5167.E.aux_lem_24737.1 Z _ 0 aux_sym_5944 .inl
  have h_step_35911 : AuxNs6477 (Z ∘ Sum.inr) z' 0 := aux_sym_5167.E.aux_lem_24737.1 Z _ 0 aux_sym_5944 .inr
  obtain ⟨y₁, obj₁, h_step_55236⟩ := lift _ h_step_44348
  obtain ⟨y₂, obj₂, h_step_43845⟩ := lift' _ h_step_35911
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.aux_sym_4293
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.aux_sym_4293
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.aux_sym_4293
  have ht := ok.ht
  have h_step_25962 : L.S.AuxNs1402 y₁ := aux_lem_14500 hL obj₁ (by linarith [aux_le_lem_7987 hL hc₁])
  have h_step_41664 : L.S.AuxNs1402 y₂ := aux_lem_14500 hL obj₂ (by linarith [aux_le_lem_7987 hL hc₂])
  obtain ⟨h_step_18814, h_step_41391, h_step_34946⟩ := transfer L.S y₁ y₂ h_step_25962 h_step_41664
  have rep : L.S.AuxNs5071 Z (aux_sym_3491 w w') (aux_sym_3343 a a') (y₁ ⊞₂ y₂)
      (c * L.ε + c' * L.ε + L.S.aux_sym_79) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.aux_sym_5341) := by
    refine K.mono (K.and (K.and h_step_55236 h_step_43845) h_step_34946) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := aux_sym_5813 L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => aux_sym_5944.1 _) (fun α => aux_sym_5944.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, aux_sym_3679⟩ := r
    refine ⟨fr, fun E hE => aux_sym_3679 E ?_⟩
    obtain ⟨u, aux_sym_9551⟩ := hE
    exact ⟨u, aux_sym_9551.trans (by linarith [hL.aux_sym_10912.1])⟩
  have aux_sym_425 : L.S.AuxStruct302 Z L.π := by
    intro P hP
    obtain ⟨E, u, aux_sym_9551⟩ := (aux_sym_5561 Z _ L.x aux_sym_5944).1 L.S ok.aux_sym_7269 P hP
    exact ⟨E, u, aux_sym_9551.trans (aux_le_lem_6490 hL ok.card)⟩
  obtain ⟨g, hg⟩ := (aux_sym_5561 Z _ L.x aux_sym_5944).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : aux_sym_387 (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [aux_sym_387]
  rw [e] at hg
  have off : aux_sym_10349 (auxDef_1178 g (aux_sym_387 id Z)) Z L.π := le_trans hg (aux_le_lem_2524 hL ok.card)
  have h_step_19628 : A.D (y₁ ⊞₂ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [aux_le_lem_7303 hL]
  obtain ⟨aux_sym_4056, -, -⟩ := obj₁
  obtain ⟨aux_sym_2722, -, -⟩ := obj₂
  obtain ⟨y, h_step_52161, h_step_5529⟩ := finish L hL Z Z id (aux_sym_3491 w w') (aux_sym_3491 w w')
    (aux_sym_3343 a a') (y₁ ⊞₂ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.aux_sym_79) (c * L.μ₁ + c' * L.μ₁ + L.S.aux_sym_5341)
    one_pos (aux_sym_4056.box aux_sym_2722) h_step_19628 (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) aux_sym_425 aux_sym_5944.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, h_step_52161, K.mono h_step_5529 (by push_cast; linarith [aux_le_lem_9341 hL h_step_41391]) fun P _ hq => ?_⟩
  obtain ⟨fr, aux_sym_3679⟩ := hq
  exact ⟨fr, fun E hE => (aux_sym_3679 E hE).trans (by push_cast; linarith [aux_lem_12023 hL])⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
