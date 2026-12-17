import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.General.AuxLemmas511

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 AuxNs1531)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs1976

variable {𝒜 : Type}

def auxDef_1218 (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem aux_lem_3396 (u : ℕ) : AuxNs3403 (auxDef_1218 (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [auxDef_1218, Pi.add_apply]
    ring
  · funext α
    simp [auxDef_1218]

theorem aux_lem_10609 [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    aux_sym_7624 (auxDef_1218 u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨aux_lem_3396 u, fun _ v => ?_⟩
  simp only [aux_sym_198, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, auxDef_1218,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem aux_sym_5486 {β : Type} [Fintype β] {V : β → auxDef_263} {w : β → ℝ} {I : Finset aux_sym_247}
    (h : AuxNs1531 V w I) : AuxNs6477 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, eq_zero_of_measure_lem_2])⟩

end AuxNs1976

open AuxNs1976 in
theorem aux_lem_24783 : auxDef_1081 := by
  intro aux_sym_4862 aux_sym_10305 aux_sym_5561 aux_sym_7547 finish A n L hL 𝒜 _ _ z z₁ w a u D c h_step_6258 hu hz hlift
    Z aux_sym_5944
  obtain ⟨-, -, -, -, -, -, -, aux_sym_1449, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    aux_sym_9749, -, -, -, aux_sym_1163⟩ := aux_sym_5167.E.aux_lem_24737
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have aux_sym_5406 : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast h_step_6258.card
  have aux_sym_4200 : Real.exp (-L.x) ≤ Real.exp (n * L.S.aux_sym_8911 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.aux_sym_10912.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h_step_16837 := hL.aux_sym_10912.2.2.1
  have h_step_7409 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have aux_sym_6804 : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.aux_sym_8911 - L.x)).le
  have h_step_41736 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.aux_sym_8911 - L.x) :=
          mul_le_mul h1 aux_sym_4200 (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := h_step_16837
  have h_step_53409 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π := by
    refine le_trans ?_ h_step_16837
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have aux_sym_5952 : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold aux_sym_1884.h; positivity
  have hε : 0 ≤ L.ε := by unfold aux_sym_1884.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.aux_sym_5341.2.2.1
  obtain ⟨V, I, -, hV⟩ := aux_sym_1449 (∅ : Finset aux_sym_247) z₂
  have hVc : AuxNs6477 V z₂ 0 := aux_sym_5486 hV
  obtain ⟨y, hy, h_step_9918⟩ := hlift V hVc
  have aux_sym_903 := aux_sym_7547 V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : aux_sym_387 (fun v α => v (.inl α) + u * v (.inr α)) V = aux_sym_387 (auxDef_1218 u) V := rfl
  rw [happ] at aux_sym_903
  obtain ⟨g, hg⟩ := aux_sym_1163 _ Z z _ 0 aux_sym_903 aux_sym_5944
  have hoff : aux_sym_10349 (auxDef_1178 g (aux_sym_387 (auxDef_1218 u) V)) Z L.π := by
    unfold aux_sym_10349 at hg ⊢
    linarith
  have aux_sym_9871 : L.S.AuxStruct302 V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (aux_sym_5561 V z₂ L.x hVc).1 L.S h_step_6258.aux_sym_7269 P hP
    exact ⟨E, aux_sym_9749 _ V E _ _ hE h_step_53409⟩
  have hrep : L.S.AuxNs5071 V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (aux_sym_4862 L.S).mono h_step_9918 le_rfl fun P hP hq => ?_
    exact (aux_sym_10305 L.S P V _ a y _ _ hP hq).aux_sym_3679 y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.aux_sym_10912.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', h_step_11604⟩ :=
    finish L hL V Z (auxDef_1218 u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep aux_sym_9871 (fun α => hVc.1 α) hoff (aux_lem_10609 u w)
    (by have := h_step_6258.card; rw [Fintype.card_sum] at this; omega) h_step_6258.sum
  refine ⟨y', hy', (aux_sym_4862 L.S).mono h_step_11604 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (aux_sym_10305 L.S P Z _ a y' _ _ hP hq).aux_sym_3679 y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open NumberField Module aux_sym_5167.aux_sym_349

variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_5758 : 0 ≤ numberFieldFinrankLogDef_102 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem finrank_log_le_lem_23 : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ aux_sym_9469 F := by
  have := aux_le_lem_5758 (F := F)
  unfold aux_sym_9469
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem aux_le_lem_2429 : 0 ≤ aux_sym_9469 F :=
  le_trans (by positivity) (finrank_log_le_lem_23 (F := F))

private theorem log_le_lem_329 (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem finset_option_eq_lem_2 {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem aux_eq_zero_lem_103 : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [aux_sym_2211, h]

private theorem aux_eq_zero_lem_1206 : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [aux_sym_2211, h]

private theorem exp_le_lem_274 (x : 𝓞 F) : house (x : F) ≤ Real.exp (aux_sym_2211 x) := by
  rw [aux_sym_2211, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem le_of_finrank_lem_2 {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : FinrankExpStruct F ω)
    (j : Fin (finrank ℚ F)) : aux_sym_2211 (ω j) ≤ aux_sym_9469 F := by
  have hS : 1 ≤ finrankExpLogDef F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp aux_le_lem_5758
  calc aux_sym_2211 (ω j) ≤ Real.log (finrankExpLogDef F * Real.exp (numberFieldFinrankLogDef_102 F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.aux_sym_7599 j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + numberFieldFinrankLogDef_102 F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, finrankExpLogDef, Real.log_exp]
    _ ≤ aux_sym_9469 F := by
        unfold aux_sym_9469
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem aux_lem_13107 : auxDef_12688 := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have aux_sym_6653 : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := finset_option_eq_lem_2 (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), log_le_lem_329 _ aux_sym_6653, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact aux_eq_zero_lem_103.trans_le aux_le_lem_2429
      | some j => exact le_of_finrank_lem_2 hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, aux_eq_zero_lem_1206]
      exact aux_le_lem_2429
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (aux_sym_9469 F + aux_sym_2211 x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : finrankExpLogDef F ≤ Real.exp (aux_sym_9469 F) :=
            Real.exp_le_exp.2 finrank_log_le_lem_23
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ finrankExpLogDef F * house (x : F) := hω.fld_2188 x j
            _ ≤ Real.exp (aux_sym_9469 F) * Real.exp (aux_sym_2211 x) :=
              mul_le_mul hS (exp_le_lem_274 x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (aux_sym_9469 F + aux_sym_2211 x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end
