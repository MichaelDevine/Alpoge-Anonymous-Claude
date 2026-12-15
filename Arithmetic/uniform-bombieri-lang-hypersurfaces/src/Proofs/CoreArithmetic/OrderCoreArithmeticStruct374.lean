import Proofs.CoreArithmetic.OrderCoreArithmeticEq

namespace Arithmetic2.MilnorWood.Order

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private abbrev CoreArithmeticStruct374 (δ : Γ) : Type := {g : Γ // g ∉ Subgroup.zpowers δ}

private theorem core_arithmetic_eq_zero_lem_226 (hC : CoreArithmeticStruct516 W δ) : W 1 = 0 := by
  have h := hC.inv 1
  rw [inv_one] at h
  omega

private theorem core_arithmetic_eq_lem_9538 (hC : CoreArithmeticStruct516 W δ) (g h : Γ) : coreArithmeticDef_2784 W h g = -coreArithmeticDef_2784 W g h := by
  have h1 := hC.inv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold coreArithmeticDef_2784
  omega

private theorem core_arithmetic_eq_zero_lem_124 (hC : CoreArithmeticStruct516 W δ) (g : Γ) : coreArithmeticDef_2784 W g g = 0 := by
  unfold coreArithmeticDef_2784
  rw [inv_mul_cancel, core_arithmetic_eq_zero_lem_226 hC]
  ring

private theorem core_arithmetic_eq_lem_17116 (g h k : Γ) :
    coreArithmeticDef_2784 W g h + coreArithmeticDef_2784 W h k - coreArithmeticDef_2784 W g k = coreArithmeticDef_2784 W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold coreArithmeticDef_2784
  rw [e]
  ring

private theorem core_arithmetic_ne_lem_238 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ 1 :=
  fun h => hg (h ▸ one_mem _)

private theorem core_arithmetic_ne_lem_208 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ δ⁻¹ :=
  fun h => hg (h ▸ inv_mem (Subgroup.mem_zpowers δ))

private theorem core_arithmetic_eq_lem_8618 (hC : CoreArithmeticStruct516 W δ) (g : Γ) : W (δ⁻¹ * g * δ) = W g := by
  by_cases h1 : g = 1
  · subst h1; simp
  by_cases h2 : g = δ⁻¹
  · subst h2; simp
  have ha := hC.least (g * δ) (fun h => h2 (eq_inv_of_mul_eq_one_left h))
    (fun h => h1 (by simpa using h))
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold coreArithmeticDef_2784 at ha hb
  rw [← mul_assoc] at ha
  omega

private theorem core_arithmetic_eq_lem_8816 (hC : CoreArithmeticStruct516 W δ) (g h : Γ) :
    coreArithmeticDef_2784 W (δ⁻¹ * g * δ) (δ⁻¹ * h * δ) = coreArithmeticDef_2784 W g h := by
  have e : (δ⁻¹ * g * δ)⁻¹ * (δ⁻¹ * h * δ) = δ⁻¹ * (g⁻¹ * h) * δ := by group
  unfold coreArithmeticDef_2784
  rw [e, core_arithmetic_eq_lem_8618 hC, core_arithmetic_eq_lem_8618 hC, core_arithmetic_eq_lem_8618 hC]

private theorem core_arithmetic_eq_lem_22592 (hC : CoreArithmeticStruct516 W δ) {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    coreArithmeticDef_2784 W g (g * δ) = 1 := by
  have h1 := core_arithmetic_ne_lem_238 hg
  have h2 := core_arithmetic_ne_lem_208 hg
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold coreArithmeticDef_2784 at hb ⊢
  rw [← mul_assoc, inv_mul_cancel, one_mul]
  omega

private theorem core_arithmetic_prop_lem_1894 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ⁻¹ * g * δ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (inv_mem (Subgroup.mem_zpowers δ))).mp
    ((mul_mem_cancel_right (Subgroup.mem_zpowers δ)).mp h))

private theorem core_arithmetic_prop_lem_3578 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ * g * δ⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.mem_zpowers δ)).mp
    ((mul_mem_cancel_right (inv_mem (Subgroup.mem_zpowers δ))).mp h))

private theorem core_arithmetic_prop_lem_3082 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    δ ^ n * g ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n)).mp h)

private theorem core_arithmetic_prop_lem_1192 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    g * (δ ^ n)⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_right
    (inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n))).mp h)

private theorem core_arithmetic_eq_lem_6848 (hC : CoreArithmeticStruct516 W δ) :
    IsStrictTotalOrder (CoreArithmeticStruct374 δ) (fun a b => coreArithmeticDef_2784 W a.1 b.1 = 1) where
  trichotomous a b hab hba := by
    by_contra coeff_ne_zero_of_val_lem
    rcases hC.unit a.1 b.1 (core_arithmetic_ne_lem_238 a.2) (core_arithmetic_ne_lem_238 b.2)
      (fun h => coeff_ne_zero_of_val_lem (Subtype.ext h)) with h | h
    · exact hab h
    · exact hba (by rw [core_arithmetic_eq_lem_9538 hC, h]; rfl)
  irrefl a := by
    simp [core_arithmetic_eq_zero_lem_124 hC]
  trans a b e hab hbe := by
    have hcyc := core_arithmetic_eq_lem_17116 (W := W) a.1 b.1 e.1
    have hae : a.1 ≠ e.1 := by
      intro h
      rw [← h, core_arithmetic_eq_lem_9538 hC] at hbe
      omega
    have hab' : a.1 ≠ b.1 := by
      intro h
      rw [← h, core_arithmetic_eq_zero_lem_124 hC] at hab
      omega
    have h_step_hyp_46502 : b.1 ≠ e.1 := by
      intro h
      rw [← h, core_arithmetic_eq_zero_lem_124 hC] at hbe
      omega
    have hu := hC.unit (a.1⁻¹ * b.1) (a.1⁻¹ * e.1)
      (fun h => hab' (inv_mul_eq_one.mp h)) (fun h => hae (inv_mul_eq_one.mp h))
      (fun h => h_step_hyp_46502 (mul_left_cancel h))
    have core_arithmetic_eq_lem_15176 := hC.unit a.1 e.1 (core_arithmetic_ne_lem_238 a.2) (core_arithmetic_ne_lem_238 e.2) hae
    omega

theorem core_arithmetic_eq_lem_20142 : IsCoreArithmeticEqPred850 := by
  intro h_eq_hyp_2228 Γ _ W δ hC
  classical
  have := core_arithmetic_eq_lem_6848 hC
  let _ : LinearOrder (CoreArithmeticStruct374 δ) := linearOrderOfSTO (fun a b => coreArithmeticDef_2784 W a.1 b.1 = 1)
  have hlt : ∀ a b : CoreArithmeticStruct374 δ, a < b ↔ coreArithmeticDef_2784 W a.1 b.1 = 1 := fun _ _ => Iff.rfl
  let z₀ : CoreArithmeticStruct374 δ → CoreArithmeticStruct374 δ := fun t => ⟨δ⁻¹ * t.1 * δ, core_arithmetic_prop_lem_1894 t.2⟩
  have hz₀ : StrictMono z₀ := fun a b h => by
    rw [hlt] at h ⊢
    exact (core_arithmetic_eq_lem_8816 hC a.1 b.1).trans h
  have hsurj : Function.Surjective z₀ := fun t =>
    ⟨⟨δ * t.1 * δ⁻¹, core_arithmetic_prop_lem_3578 t.2⟩, Subtype.ext (by simp only [z₀]; group)⟩
  let z : CoreArithmeticStruct374 δ ≃o CoreArithmeticStruct374 δ := StrictMono.orderIsoOfSurjective z₀ hz₀ hsurj
  have h_step_hyp_56818 : ∀ t, (z t).1 = δ⁻¹ * t.1 * δ := fun _ => rfl
  have h_step_hyp_28920 : ∀ (n : ℕ) (t : CoreArithmeticStruct374 δ), ((⇑z)^[n] t).1 = (δ ^ n)⁻¹ * t.1 * δ ^ n := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', h_step_hyp_56818, ih, pow_succ]
      group
  have h_step_hyp_8128 : ∀ (x : CoreArithmeticStruct374 δ) (n : ℕ),
      (⟨x.1 * (δ ^ n)⁻¹, core_arithmetic_prop_lem_1192 x.2 n⟩ : CoreArithmeticStruct374 δ) ≤ x := by
    intro x n
    induction n with
    | zero => exact le_of_eq (Subtype.ext (by simp))
    | succ n ih =>
      refine le_trans (le_of_lt ?_) ih
      rw [hlt]
      have e : x.1 * (δ ^ n)⁻¹ = x.1 * (δ ^ (n + 1))⁻¹ * δ := by rw [pow_succ]; group
      show coreArithmeticDef_2784 W (x.1 * (δ ^ (n + 1))⁻¹) (x.1 * (δ ^ n)⁻¹) = 1
      rw [e]
      exact core_arithmetic_eq_lem_22592 hC (core_arithmetic_prop_lem_1192 x.2 (n + 1))
  have h_eq_hyp_4600 : ∀ s t : CoreArithmeticStruct374 δ, ∃ n : ℕ, t < (⇑z)^[n] s := by
    intro s t
    obtain ⟨n, hn⟩ := hC.ideal_prop_of_prime_spectrum_val_lem_2 t.1 t.2 s.1 s.2
    refine ⟨n, ?_⟩
    let v : CoreArithmeticStruct374 δ := ⟨δ ^ n * t.1, core_arithmetic_prop_lem_3082 t.2 n⟩
    let u : CoreArithmeticStruct374 δ := ⟨v.1 * (δ ^ n)⁻¹, core_arithmetic_prop_lem_1192 v.2 n⟩
    have hus : u < s := lt_of_le_of_lt (h_step_hyp_8128 v n) ((hlt v s).mpr hn)
    have hu : (⇑z)^[n] u = t := Subtype.ext (by rw [h_step_hyp_28920]; simp only [u, v]; group)
    rw [← hu]
    exact z.strictMono.iterate n hus
  obtain ⟨c, hc, hcz, hcg⟩ := h_eq_hyp_2228 (CoreArithmeticStruct374 δ) z h_eq_hyp_4600
  refine ⟨c, hc, ?_, ?_⟩
  · intro s t t' ht
    have e : t' = z t := Subtype.ext (by rw [h_step_hyp_56818, ht])
    rw [e, hcz]
  · intro φ h_step_hyp_50470 h_mem_hyp_2224 s t s' t' hs ht
    have hmem : ∀ u : CoreArithmeticStruct374 δ, φ u.1 ∉ Subgroup.zpowers δ := by
      intro u h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      exact u.2 (Subgroup.mem_zpowers_iff.mpr ⟨k, φ.injective (by rw [map_zpow, h_step_hyp_50470, hk])⟩)
    let f : CoreArithmeticStruct374 δ → CoreArithmeticStruct374 δ := fun u => ⟨φ u.1, hmem u⟩
    have hf : StrictMono f := by
      intro a b h
      rw [hlt] at h ⊢
      show coreArithmeticDef_2784 W (φ a.1) (φ b.1) = 1
      unfold coreArithmeticDef_2784 at h ⊢
      rw [← map_inv, ← map_mul, h_mem_hyp_2224, h_mem_hyp_2224, h_mem_hyp_2224]
      exact h
    have hfz : ∀ u, f (z u) = z (f u) := by
      intro u
      apply Subtype.ext
      show φ (δ⁻¹ * u.1 * δ) = δ⁻¹ * φ u.1 * δ
      rw [map_mul, map_mul, map_inv, h_step_hyp_50470]
    rw [show s' = f s from Subtype.ext hs, show t' = f t from Subtype.ext ht]
    exact hcg f hf hfz s t

end Arithmetic2.MilnorWood.Order
