import Proofs.General.AuxLemmas772

namespace aux_sym_5167.aux_sym_7962.Order

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private abbrev subgroupDef_47 (δ : Γ) : Type := {g : Γ // g ∉ Subgroup.zpowers δ}

private theorem aux_eq_zero_lem_453 (hC : SubgroupStruct W δ) : W 1 = 0 := by
  have h := hC.inv 1
  rw [inv_one] at h
  omega

private theorem aux_eq_lem_6138 (hC : SubgroupStruct W δ) (g h : Γ) : aux_decl_989 W h g = -aux_decl_989 W g h := by
  have h1 := hC.inv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold aux_decl_989
  omega

private theorem aux_eq_zero_lem_248 (hC : SubgroupStruct W δ) (g : Γ) : aux_decl_989 W g g = 0 := by
  unfold aux_decl_989
  rw [inv_mul_cancel, aux_eq_zero_lem_453 hC]
  ring

private theorem aux_eq_lem_11054 (g h k : Γ) :
    aux_decl_989 W g h + aux_decl_989 W h k - aux_decl_989 W g k = aux_decl_989 W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold aux_decl_989
  rw [e]
  ring

private theorem aux_sym_10979 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ 1 :=
  fun h => hg (h ▸ one_mem _)

private theorem ne_of_subgroup_lem {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ δ⁻¹ :=
  fun h => hg (h ▸ inv_mem (Subgroup.mem_zpowers δ))

private theorem aux_eq_lem_5522 (hC : SubgroupStruct W δ) (g : Γ) : W (δ⁻¹ * g * δ) = W g := by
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
  unfold aux_decl_989 at ha hb
  rw [← mul_assoc] at ha
  omega

private theorem aux_eq_lem_5665 (hC : SubgroupStruct W δ) (g h : Γ) :
    aux_decl_989 W (δ⁻¹ * g * δ) (δ⁻¹ * h * δ) = aux_decl_989 W g h := by
  have e : (δ⁻¹ * g * δ)⁻¹ * (δ⁻¹ * h * δ) = δ⁻¹ * (g⁻¹ * h) * δ := by group
  unfold aux_decl_989
  rw [e, aux_eq_lem_5522 hC, aux_eq_lem_5522 hC, aux_eq_lem_5522 hC]

private theorem eq_of_subgroup_lem_38 (hC : SubgroupStruct W δ) {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    aux_decl_989 W g (g * δ) = 1 := by
  have h1 := aux_sym_10979 hg
  have h2 := ne_of_subgroup_lem hg
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold aux_decl_989 at hb ⊢
  rw [← mul_assoc, inv_mul_cancel, one_mul]
  omega

private theorem subgroup_lem_2 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ⁻¹ * g * δ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (inv_mem (Subgroup.mem_zpowers δ))).mp
    ((mul_mem_cancel_right (Subgroup.mem_zpowers δ)).mp h))

private theorem subgroup_lem_6 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ * g * δ⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.mem_zpowers δ)).mp
    ((mul_mem_cancel_right (inv_mem (Subgroup.mem_zpowers δ))).mp h))

private theorem subgroup_lem_5 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    δ ^ n * g ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n)).mp h)

private theorem subgroup_lem {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    g * (δ ^ n)⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_right
    (inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n))).mp h)

private theorem aux_eq_lem_4467 (hC : SubgroupStruct W δ) :
    IsStrictTotalOrder (subgroupDef_47 δ) (fun a b => aux_decl_989 W a.1 b.1 = 1) where
  trichotomous a b hab hba := by
    by_contra aux_sym_8036
    rcases hC.unit a.1 b.1 (aux_sym_10979 a.2) (aux_sym_10979 b.2)
      (fun h => aux_sym_8036 (Subtype.ext h)) with h | h
    · exact hab h
    · exact hba (by rw [aux_eq_lem_6138 hC, h]; rfl)
  irrefl a := by
    simp [aux_eq_zero_lem_248 hC]
  trans a b e hab hbe := by
    have hcyc := aux_eq_lem_11054 (W := W) a.1 b.1 e.1
    have hae : a.1 ≠ e.1 := by
      intro h
      rw [← h, aux_eq_lem_6138 hC] at hbe
      omega
    have hab' : a.1 ≠ b.1 := by
      intro h
      rw [← h, aux_eq_zero_lem_248 hC] at hab
      omega
    have h_step_41068 : b.1 ≠ e.1 := by
      intro h
      rw [← h, aux_eq_zero_lem_248 hC] at hbe
      omega
    have hu := hC.unit (a.1⁻¹ * b.1) (a.1⁻¹ * e.1)
      (fun h => hab' (inv_mul_eq_one.mp h)) (fun h => hae (inv_mul_eq_one.mp h))
      (fun h => h_step_41068 (mul_left_cancel h))
    have aux_sym_6589 := hC.unit a.1 e.1 (aux_sym_10979 a.2) (aux_sym_10979 e.2) hae
    omega

theorem aux_lem_26129 : auxDef_4020 := by
  intro h_step_12883 Γ _ W δ hC
  classical
  have := aux_eq_lem_4467 hC
  let _ : LinearOrder (subgroupDef_47 δ) := linearOrderOfSTO (fun a b => aux_decl_989 W a.1 b.1 = 1)
  have hlt : ∀ a b : subgroupDef_47 δ, a < b ↔ aux_decl_989 W a.1 b.1 = 1 := fun _ _ => Iff.rfl
  let z₀ : subgroupDef_47 δ → subgroupDef_47 δ := fun t => ⟨δ⁻¹ * t.1 * δ, subgroup_lem_2 t.2⟩
  have hz₀ : StrictMono z₀ := fun a b h => by
    rw [hlt] at h ⊢
    exact (aux_eq_lem_5665 hC a.1 b.1).trans h
  have hsurj : Function.Surjective z₀ := fun t =>
    ⟨⟨δ * t.1 * δ⁻¹, subgroup_lem_6 t.2⟩, Subtype.ext (by simp only [z₀]; group)⟩
  let z : subgroupDef_47 δ ≃o subgroupDef_47 δ := StrictMono.orderIsoOfSurjective z₀ hz₀ hsurj
  have h_step_50295 : ∀ t, (z t).1 = δ⁻¹ * t.1 * δ := fun _ => rfl
  have h_step_25556 : ∀ (n : ℕ) (t : subgroupDef_47 δ), ((⇑z)^[n] t).1 = (δ ^ n)⁻¹ * t.1 * δ ^ n := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', h_step_50295, ih, pow_succ]
      group
  have h_step_7145 : ∀ (x : subgroupDef_47 δ) (n : ℕ),
      (⟨x.1 * (δ ^ n)⁻¹, subgroup_lem x.2 n⟩ : subgroupDef_47 δ) ≤ x := by
    intro x n
    induction n with
    | zero => exact le_of_eq (Subtype.ext (by simp))
    | succ n ih =>
      refine le_trans (le_of_lt ?_) ih
      rw [hlt]
      have e : x.1 * (δ ^ n)⁻¹ = x.1 * (δ ^ (n + 1))⁻¹ * δ := by rw [pow_succ]; group
      show aux_decl_989 W (x.1 * (δ ^ (n + 1))⁻¹) (x.1 * (δ ^ n)⁻¹) = 1
      rw [e]
      exact eq_of_subgroup_lem_38 hC (subgroup_lem x.2 (n + 1))
  have h_step_26664 : ∀ s t : subgroupDef_47 δ, ∃ n : ℕ, t < (⇑z)^[n] s := by
    intro s t
    obtain ⟨n, hn⟩ := hC.aux_sym_9499 t.1 t.2 s.1 s.2
    refine ⟨n, ?_⟩
    let v : subgroupDef_47 δ := ⟨δ ^ n * t.1, subgroup_lem_5 t.2 n⟩
    let u : subgroupDef_47 δ := ⟨v.1 * (δ ^ n)⁻¹, subgroup_lem v.2 n⟩
    have hus : u < s := lt_of_le_of_lt (h_step_7145 v n) ((hlt v s).mpr hn)
    have hu : (⇑z)^[n] u = t := Subtype.ext (by rw [h_step_25556]; simp only [u, v]; group)
    rw [← hu]
    exact z.strictMono.iterate n hus
  obtain ⟨c, hc, hcz, hcg⟩ := h_step_12883 (subgroupDef_47 δ) z h_step_26664
  refine ⟨c, hc, ?_, ?_⟩
  · intro s t t' ht
    have e : t' = z t := Subtype.ext (by rw [h_step_50295, ht])
    rw [e, hcz]
  · intro φ h_step_44662 h_step_28984 s t s' t' hs ht
    have hmem : ∀ u : subgroupDef_47 δ, φ u.1 ∉ Subgroup.zpowers δ := by
      intro u h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      exact u.2 (Subgroup.mem_zpowers_iff.mpr ⟨k, φ.injective (by rw [map_zpow, h_step_44662, hk])⟩)
    let f : subgroupDef_47 δ → subgroupDef_47 δ := fun u => ⟨φ u.1, hmem u⟩
    have hf : StrictMono f := by
      intro a b h
      rw [hlt] at h ⊢
      show aux_decl_989 W (φ a.1) (φ b.1) = 1
      unfold aux_decl_989 at h ⊢
      rw [← map_inv, ← map_mul, h_step_28984, h_step_28984, h_step_28984]
      exact h
    have hfz : ∀ u, f (z u) = z (f u) := by
      intro u
      apply Subtype.ext
      show φ (δ⁻¹ * u.1 * δ) = δ⁻¹ * φ u.1 * δ
      rw [map_mul, map_mul, map_inv, h_step_44662]
    rw [show s' = f s from Subtype.ext hs, show t' = f t from Subtype.ext ht]
    exact hcg f hf hfz s t

end aux_sym_5167.aux_sym_7962.Order
