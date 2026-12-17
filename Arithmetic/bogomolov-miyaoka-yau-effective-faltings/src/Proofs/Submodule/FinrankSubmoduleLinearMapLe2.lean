import Proofs.Submodule.FinrankSubmoduleSum

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_25

open Module

namespace AuxNs225

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

lemma aux_lem_12 {X M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ η : ℝ, 0 < η → X ≤ M * (δ + η) ^ 2) : X ≤ 4 * M * δ ^ 2 := by
  rcases hδ.lt_or_eq with hδ | hδ
  · have := h δ hδ
    nlinarith
  · subst hδ
    by_contra hX
    push Not at hX
    have h_step_54353 : 0 < X := by nlinarith
    have h_step_25833 : 0 < min 1 (X / (M + 1)) := lt_min one_pos (div_pos h_step_54353 (by linarith))
    have h_step_21851 : min 1 (X / (M + 1)) ≤ 1 := min_le_left _ _
    have h_step_29774 : min 1 (X / (M + 1)) ≤ X / (M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h_step_29774
    have := h _ h_step_25833
    nlinarith [mul_le_mul_of_nonneg_left h_step_21851 (mul_nonneg hM h_step_25833.le)]

lemma aux_le_lem_4788 {ρ r1 t g d d1 δ η : ℝ} (hρ : 0 < ρ) (aux_sym_9449 : 0 ≤ t) (aux_sym_799 : t ≤ r1)
    (hr1 : r1 ≤ ρ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hB : ρ * g - t * d ≤ δ)
    (h1 : δ - η ≤ ρ * d1 - r1 * d) : r1 * g ≤ t * d1 + (δ + η) := by
  have h_step_30219 : 0 ≤ r1 := aux_sym_9449.trans aux_sym_799
  have k : ρ * (r1 * g) ≤ ρ * (t * d1 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB h_step_30219, mul_le_mul_of_nonneg_left h1 aux_sym_9449,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - r1 + t) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - t) hη]
  exact le_of_mul_le_mul_left k hρ

lemma aux_le_lem_3346 {r1 r2 u g d1 d2 δ η : ℝ} (hr1 : 0 ≤ r1) (aux_sym_4352 : 0 < r2) (hu0 : 0 ≤ u)
    (hu1 : u ≤ r2) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hB : (r1 + r2) * (d1 + g) - (r1 + u) * (d1 + d2) ≤ δ)
    (h1 : δ - η ≤ (r1 + r2) * d1 - r1 * (d1 + d2)) : r2 * g ≤ u * d2 + (δ + η) := by
  have hρ : 0 < r1 + r2 := by linarith
  have k : (r1 + r2) * (r2 * g) ≤ (r1 + r2) * (u * d2 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB aux_sym_4352.le,
      mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ r2 - u),
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + r2 - u) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + u) hη]
  exact le_of_mul_le_mul_left k hρ

lemma aux_lem_324 {P P0 r1 r2 R C X d1 d2 aux_sym_6141 E : ℝ} (hP0 : 0 < P0) (h_step_40482 : P0 ≤ P) (hr1 : 1 ≤ r1)
    (aux_sym_4352 : 1 ≤ r2) (hR : r1 + r2 ≤ R) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (aux_sym_8526 : r1 * r2 * X = (r1 + r2) * r2 * d1 + (r1 + r2) * r1 * d2 + aux_sym_6141)
    (h1 : P * d1 ≤ C * E) (h2 : P * d2 ≤ C * E) (h3 : P * aux_sym_6141 ≤ E) :
    P0 * X ≤ (2 * R ^ 2 * C + 1) * E := by
  have h_step_12408 : 0 ≤ R := by linarith
  have hCE : 0 ≤ C * E := mul_nonneg hC hE
  have h_step_46681 : 0 ≤ R ^ 2 * (C * E) := mul_nonneg (sq_nonneg R) hCE
  rcases le_or_gt X 0 with hX | hX
  · nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0.le, hX⟩)]
  · have hP : 0 < P := hP0.trans_le h_step_40482
    have a1 : P0 * X ≤ P * X := mul_le_mul_of_nonneg_right h_step_40482 hX.le
    have a2 : P * X ≤ P * (r1 * r2 * X) := by
      have h12 : 1 ≤ r1 * r2 := by nlinarith
      have : X ≤ r1 * r2 * X := by nlinarith
      exact mul_le_mul_of_nonneg_left this hP.le
    have a3 : P * (r1 * r2 * X) =
        (r1 + r2) * r2 * (P * d1) + (r1 + r2) * r1 * (P * d2) + P * aux_sym_6141 := by
      rw [aux_sym_8526]; ring
    have aux_sym_8407 : (r1 + r2) * r2 ≤ R ^ 2 := by nlinarith
    have aux_sym_6691 : (r1 + r2) * r1 ≤ R ^ 2 := by nlinarith
    have c1 : (r1 + r2) * r2 * (P * d1) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right aux_sym_8407 hCE)
    have c2 : (r1 + r2) * r1 * (P * d2) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h2 (by nlinarith)).trans (mul_le_mul_of_nonneg_right aux_sym_6691 hCE)
    nlinarith

lemma aux_sym_8621 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    (finrank K A : ℝ) ≤ finrank K B := by
  have := hf
  exact_mod_cast Submodule.finrank_mono h

lemma aux_le_lem_4858 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) : 0 ≤ aux_sym_332 A B := by
  unfold aux_sym_332; linarith [aux_sym_8621 hf h]

lemma aux_le_lem_3545 (hf : Module.Finite K W) {A B C : Submodule K W} (h : B ≤ C) :
    aux_sym_332 A B ≤ aux_sym_332 A C := by
  unfold aux_sym_332; linarith [aux_sym_8621 hf h]

lemma eq_of_submodule_lem_46 (A B C : Submodule K W) : aux_sym_332 A C = aux_sym_332 A B + aux_sym_332 B C := by
  unfold aux_sym_332; ring

lemma eq_zero_of_submodule_lem_6 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    ∃ n : ℕ, aux_sym_332 A B = n ∧ (n = 0 → A = B) := by
  have := hf
  have hm : finrank K A ≤ finrank K B := Submodule.finrank_mono h
  refine ⟨finrank K B - finrank K A, ?_, fun h0 => Submodule.eq_of_le_of_finrank_eq h (by omega)⟩
  unfold aux_sym_332; push_cast [hm]; ring

lemma eq_of_submodule_lem_34 (Z : AuxNs4519 K W N) (s : ℝ) (A B C : Submodule K W) :
    aux_sym_92 Z s A C = aux_sym_92 Z s A B + aux_sym_92 Z s B C := by
  simp only [aux_sym_92, map_sub]; ring

lemma aux_lem_9282 {Z : AuxNs4519 K W N} (aux_sym_5944 : Z.AuxNs263) (a b : ℚ) (x y : N) :
    Z.B (a • x - b • y) (a • x - b • y) =
      (a : ℝ) ^ 2 * Z.B x x - 2 * a * b * Z.B x y + (b : ℝ) ^ 2 * Z.B y y := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  rw [aux_sym_5944.symm y x]; ring

lemma aux_lem_22335 (Z : AuxNs4519 K W N) (A B C : Submodule K W) (s : ℝ) (a b : ℚ) :
    Z.B Z.H (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) +
      s * Z.B Z.f (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) =
      a * aux_sym_92 Z s A B - b * aux_sym_92 Z s B C := by
  simp only [aux_sym_92, map_sub, map_smul, Rat.smul_def]; ring

lemma eq_of_submodule_lem_38 {Z : AuxNs4519 K W N} (aux_sym_5944 : Z.AuxNs263) (A B C : Submodule K W) (a b : ℚ)
    (ha : (a : ℝ) = aux_sym_332 B C) (hb : (b : ℝ) = aux_sym_332 A B) :
    aux_sym_332 A B * aux_sym_332 B C * aux_sym_8326 Z A C = (aux_sym_332 A B + aux_sym_332 B C) * aux_sym_332 B C * aux_sym_8326 Z A B +
      (aux_sym_332 A B + aux_sym_332 B C) * aux_sym_332 A B * aux_sym_8326 Z B C +
      Z.B (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B))
        (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) := by
  rw [aux_lem_9282 aux_sym_5944, ha, hb]
  have hc : Z.c C - Z.c A = (Z.c B - Z.c A) + (Z.c C - Z.c B) := by abel
  have hr : aux_sym_332 A C = aux_sym_332 A B + aux_sym_332 B C := eq_of_submodule_lem_46 A B C
  simp only [aux_sym_8326, hc, hr, map_add, LinearMap.add_apply]
  rw [aux_sym_5944.symm (Z.c C - Z.c B) (Z.c B - Z.c A)]
  ring


lemma le_of_submodule_lem_66 (Z : AuxNs4519 K W N) (aux_sym_5944 : Z.AuxNs263) {s : ℝ} (hs : 0 ≤ s) {A A' : Submodule K W}
    (h_step_41257 : A ≤ A') (aux_sym_3246 : ∀ A'', A ≤ A'' → A'' ≤ A' →
      aux_sym_332 A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ aux_sym_332 A A'' * Z.B Z.f (Z.c A' - Z.c A)) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * aux_sym_8326 Z A A' ≤ 0 := by
  have hb := aux_sym_5944.fld_2291 A A' h_step_41257 aux_sym_3246
  have hd : aux_sym_8326 Z A A' ≤ 0 := by unfold aux_sym_8326; linarith
  have hP0 : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [aux_sym_5944.aux_sym_5331.1, aux_sym_5944.aux_sym_5331.2]
  nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0, hd⟩)]

lemma aux_sym_302 (Z : AuxNs4519 K W N) (aux_sym_5944 : Z.AuxNs263) (he : 0 < Z.B Z.f Z.H)
    (hidx : ∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤
      (Z.B Z.H D + s * Z.B Z.f D) ^ 2)
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ih : ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' → aux_sym_332 A A' ≤ (r : ℝ) →
      (∀ A'', A ≤ A'' → A'' ≤ A' → aux_sym_332 A A' * aux_sym_92 Z s A A'' ≤ aux_sym_332 A A'' * aux_sym_92 Z s A A' + δ) →
      (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * aux_sym_8326 Z A A' ≤ C * δ ^ 2)
    (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (A A' : Submodule K W) (h_step_41257 : A ≤ A')
    (hr : aux_sym_332 A A' ≤ ((r + 1 : ℕ) : ℝ))
    (hyp : ∀ A'', A ≤ A'' → A'' ≤ A' → aux_sym_332 A A' * aux_sym_92 Z s A A'' ≤ aux_sym_332 A A'' * aux_sym_92 Z s A A' + δ) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * aux_sym_8326 Z A A' ≤
      4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1) * δ ^ 2 := by
  have hf := aux_sym_5944.fin
  push_cast at hr
  have hM : 0 ≤ 2 * ((r : ℝ) + 1) ^ 2 * C + 1 := by
    linarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]
  have h_step_22640 : 0 ≤ aux_sym_332 A A' := aux_le_lem_4858 hf h_step_41257
  by_cases aux_sym_3246 : ∀ A'', A ≤ A'' → A'' ≤ A' →
      aux_sym_332 A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ aux_sym_332 A A'' * Z.B Z.f (Z.c A' - Z.c A)
  · have := le_of_submodule_lem_66 Z aux_sym_5944 hs h_step_41257 aux_sym_3246
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hM) (sq_nonneg δ)]
  push Not at aux_sym_3246
  obtain ⟨aux_sym_2105, h_step_25672, h_step_1978, h_step_19109⟩ := aux_sym_3246
  obtain ⟨e1, he1⟩ : ∃ e1 : Submodule K W → ℝ, ∀ B, e1 B =
      aux_sym_332 A A' * Z.B Z.f (Z.c B - Z.c A) - aux_sym_332 A B * Z.B Z.f (Z.c A' - Z.c A) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Submodule K W → ℝ, ∀ t B, x t B =
      aux_sym_332 A A' * aux_sym_92 Z t A B - aux_sym_332 A B * aux_sym_92 Z t A A' := ⟨_, fun _ _ => rfl⟩
  have aux_sym_8385 : ∀ t B, x t B = x 0 B + t * e1 B := by
    intro t B; rw [hx, hx, he1]; simp only [aux_sym_92]; ring
  have h_step_28178 : 0 < e1 aux_sym_2105 := by rw [he1]; linarith
  obtain ⟨C0, aux_sym_9176⟩ := aux_sym_5944.bound
  obtain ⟨aux_sym_7783, h_step_14921, h_step_12434⟩ : ∃ aux_sym_7783 : ℝ, 0 ≤ aux_sym_7783 ∧ ∀ B, A ≤ B → B ≤ A' → e1 B ≤ aux_sym_7783 := by
    refine ⟨max (aux_sym_332 A A' * (C0 - Z.B Z.f (Z.c A)) + aux_sym_332 A A' * |Z.B Z.f (Z.c A' - Z.c A)|) 0,
      le_max_right _ _, fun B h1 h2 => ?_⟩
    refine le_trans ?_ (le_max_left _ _)
    have hsub : Z.B Z.f (Z.c B - Z.c A) = Z.B Z.f (Z.c B) - Z.B Z.f (Z.c A) := map_sub _ _ _
    have hr0 := aux_le_lem_4858 hf h1
    have hr1 : aux_sym_332 A B ≤ aux_sym_332 A A' := aux_le_lem_3545 hf h2
    rw [he1, hsub]
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right (aux_sym_9176 B) (Z.B Z.f (Z.c A))) h_step_22640,
      mul_le_mul_of_nonneg_left (neg_abs_le (Z.B Z.f (Z.c A' - Z.c A))) hr0,
      mul_le_mul_of_nonneg_right hr1 (abs_nonneg (Z.B Z.f (Z.c A' - Z.c A)))]
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ :=
    ⟨{t | s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ}, fun _ => Iff.rfl⟩
  have hsS : s ∈ S := (hS s).2 ⟨le_rfl, fun B h1 h2 => by rw [hx]; linarith [hyp B h1 h2]⟩
  have hbdd : BddAbove S := by
    refine ⟨(δ - x 0 aux_sym_2105) / e1 aux_sym_2105, fun t ht => ?_⟩
    have := ((hS t).1 ht).2 aux_sym_2105 h_step_25672 h_step_1978
    rw [aux_sym_8385 t aux_sym_2105] at this
    rw [le_div_iff₀ h_step_28178]; linarith
  have hs1 : s ≤ sSup S := le_csSup hbdd hsS
  have h_step_25115 : ∀ B, A ≤ B → B ≤ A' → x (sSup S) B ≤ δ := by
    intro B h1 h2
    rcases le_or_gt (e1 B) 0 with hb | hb
    · have := ((hS s).1 hsS).2 B h1 h2
      rw [aux_sym_8385 s B] at this; rw [aux_sym_8385 (sSup S) B]
      linarith [mul_le_mul_of_nonpos_right hs1 hb]
    · have : sSup S ≤ (δ - x 0 B) / e1 B := by
        refine csSup_le ⟨s, hsS⟩ fun t ht => ?_
        have := ((hS t).1 ht).2 B h1 h2
        rw [aux_sym_8385 t B] at this
        rw [le_div_iff₀ hb]; linarith
      rw [le_div_iff₀ hb] at this; rw [aux_sym_8385 (sSup S) B]; linarith
  have h_step_28023 : 0 ≤ sSup S := hs.trans hs1
  refine aux_lem_12 hM hδ fun η hη => ?_
  have ht : 0 < η / (aux_sym_7783 + 1) := div_pos hη (by linarith)
  have h_step_43123 : η / (aux_sym_7783 + 1) * aux_sym_7783 ≤ η := by
    have : η / (aux_sym_7783 + 1) * (aux_sym_7783 + 1) = η := div_mul_cancel₀ _ (by linarith)
    linarith
  have hnot : sSup S + η / (aux_sym_7783 + 1) ∉ S := fun h => by
    have := le_csSup hbdd h; linarith
  rw [hS] at hnot
  push Not at hnot
  obtain ⟨B, hB1, aux_sym_4104, h_step_24503⟩ := hnot (by linarith)
  have hlo : δ - η ≤ x (sSup S) B := by
    rw [aux_sym_8385 (sSup S) B]; rw [aux_sym_8385 _ B] at h_step_24503
    linarith [mul_le_mul_of_nonneg_left (h_step_12434 B hB1 aux_sym_4104) ht.le]
  have hhi : x (sSup S) B ≤ δ := h_step_25115 B hB1 aux_sym_4104
  obtain ⟨n1, hn1, h_step_44242⟩ := eq_zero_of_submodule_lem_6 hf hB1
  obtain ⟨aux_sym_6544, hn2, h_step_50684⟩ := eq_zero_of_submodule_lem_6 hf aux_sym_4104
  have hr1 : 1 ≤ aux_sym_332 A B := by
    rcases Nat.eq_zero_or_pos n1 with h0 | h0
    · exfalso
      have hAB := h_step_44242 h0
      subst hAB
      rw [hx] at h_step_24503
      simp [aux_sym_92, aux_sym_332] at h_step_24503
      linarith
    · rw [hn1]; exact_mod_cast h0
  have aux_sym_4352 : 1 ≤ aux_sym_332 B A' := by
    rcases Nat.eq_zero_or_pos aux_sym_6544 with h0 | h0
    · exfalso
      have hAB := h_step_50684 h0
      subst hAB
      rw [hx, sub_self] at h_step_24503
      linarith
    · rw [hn2]; exact_mod_cast h0
  have hsplit : aux_sym_332 A A' = aux_sym_332 A B + aux_sym_332 B A' := eq_of_submodule_lem_46 A B A'
  have h_step_26675 : aux_sym_92 Z (sSup S) A A' = aux_sym_92 Z (sSup S) A B + aux_sym_92 Z (sSup S) B A' :=
    eq_of_submodule_lem_34 Z _ A B A'
  have h_step_50089 := hlo
  rw [hx, hsplit, h_step_26675] at h_step_50089
  have h_step_9441 := hhi
  rw [hx, hsplit, h_step_26675] at h_step_9441
  have ih1 := ih (sSup S) (δ + η) h_step_28023 (by linarith) A B hB1 (by linarith)
    (fun B' h1 h2 => by
      have := h_step_25115 B' h1 (h2.trans aux_sym_4104)
      rw [hx] at this
      have hl := hlo
      rw [hx] at hl
      exact aux_le_lem_4788 (by linarith) (aux_le_lem_4858 hf h1) (aux_le_lem_3545 hf h2) (by linarith) hδ hη.le
        this hl)
  have ih2 := ih (sSup S) (δ + η) h_step_28023 (by linarith) B A' aux_sym_4104 (by linarith)
    (fun B' h1 h2 => by
      have := h_step_25115 B' (hB1.trans h1) h2
      rw [hx, hsplit, h_step_26675, eq_of_submodule_lem_34 Z _ A B B', eq_of_submodule_lem_46 A B B'] at this
      have hu1 : aux_sym_332 B B' ≤ aux_sym_332 B A' := aux_le_lem_3545 hf h2
      exact aux_le_lem_3346 (by linarith) (by linarith) (aux_le_lem_4858 hf h1) hu1 hδ hη.le this h_step_50089)
  have ha : ((aux_sym_6544 : ℚ) : ℝ) = aux_sym_332 B A' := by rw [hn2]; push_cast; rfl
  have hb : ((n1 : ℚ) : ℝ) = aux_sym_332 A B := by rw [hn1]; push_cast; rfl
  have aux_sym_8526 := eq_of_submodule_lem_38 aux_sym_5944 A B A' (aux_sym_6544 : ℚ) (n1 : ℚ) ha hb
  have hxi := hidx (sSup S) h_step_28023 ((aux_sym_6544 : ℚ) • (Z.c B - Z.c A) - (n1 : ℚ) • (Z.c A' - Z.c B))
  rw [aux_lem_22335 Z A B A' (sSup S) (aux_sym_6544 : ℚ) (n1 : ℚ), ha, hb] at hxi
  have hsq : (aux_sym_332 B A' * aux_sym_92 Z (sSup S) A B - aux_sym_332 A B * aux_sym_92 Z (sSup S) B A') ^ 2 ≤ (δ + η) ^ 2 := by
    apply sq_le_sq' <;> linarith
  refine aux_lem_324 (P := Z.B Z.H Z.H + 2 * sSup S * Z.B Z.f Z.H)
    (by linarith [aux_sym_5944.aux_sym_5331.1, mul_nonneg hs he.le])
    (by linarith [mul_le_mul_of_nonneg_right hs1 he.le]) hr1 aux_sym_4352 (by linarith) hC (sq_nonneg _)
    ?_ ih1 ih2 (hxi.trans hsq)
  exact aux_sym_8526

end AuxNs225

theorem AuxNs225 : auxDef_1225 := by
  intro hI K W N _ _ _ _ _ Z aux_sym_5944
  obtain ⟨he, hidx, -, -⟩ := hI K W N Z aux_sym_5944
  intro r
  induction r with
  | zero =>
    refine ⟨0, le_refl _, fun s δ hs hδ A A' h_step_41257 hr _ => ?_⟩
    have hr0 : aux_sym_332 A A' = 0 :=
      le_antisymm (by exact_mod_cast hr) (AuxNs225.aux_le_lem_4858 aux_sym_5944.fin h_step_41257)
    have := AuxNs225.le_of_submodule_lem_66 Z aux_sym_5944 hs h_step_41257 (fun B h1 h2 => by
      have hB : aux_sym_332 A B = 0 :=
        le_antisymm (hr0 ▸ AuxNs225.aux_le_lem_3545 aux_sym_5944.fin h2) (AuxNs225.aux_le_lem_4858 aux_sym_5944.fin h1)
      rw [hr0, hB]; simp)
    simpa using this
  | succ r ih =>
    obtain ⟨C, hC, h_step_2826⟩ := ih
    refine ⟨4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1), ?_, fun s δ hs hδ A A' h_step_41257 hr hyp =>
      AuxNs225.aux_sym_302 Z aux_sym_5944 he hidx r C hC h_step_2826 s δ hs hδ A A' h_step_41257 hr hyp⟩
    nlinarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]

end aux_sym_5167.AuxNs6225.aux_sym_25
