import Proofs.General.AuxLemmas866

open Filter

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open aux_sym_5167.aux_sym_7962.Order

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma aux_sym_2798 (hW : SubgroupStruct W δ) (g : Γ) : aux_decl_989 W g g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [aux_decl_989, inv_mul_cancel]
  omega

private lemma aux_sym_9872 (hW : SubgroupStruct W δ) (g : Γ) : aux_decl_989 W 1 g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [aux_decl_989, inv_one, one_mul]
  omega

private lemma aux_sym_4227 (hW : SubgroupStruct W δ) (g : Γ) : aux_decl_989 W g 1 = 0 := by
  have h1 := hW.inv 1
  have h2 := hW.inv g
  simp only [inv_one] at h1
  simp only [aux_decl_989, mul_one]
  omega

private lemma aux_eq_lem_6138 (hW : SubgroupStruct W δ) (g h : Γ) : aux_decl_989 W h g = -aux_decl_989 W g h := by
  have h1 := hW.inv (g⁻¹ * h)
  simp only [mul_inv_rev, inv_inv] at h1
  simp only [aux_decl_989]
  omega

private lemma aux_eq_lem_8201 (hW : SubgroupStruct W δ) {a b c : Γ} (hab : aux_decl_989 W a b = 1)
    (hbc : aux_decl_989 W b c = 1) : aux_decl_989 W a c = 1 := by
  have ha : a ≠ 1 := by rintro rfl; rw [aux_sym_9872 hW] at hab; omega
  have hc : c ≠ 1 := by rintro rfl; rw [aux_sym_4227 hW] at hbc; omega
  have hab' : a ≠ b := by rintro rfl; rw [aux_sym_2798 hW] at hab; omega
  have hbc' : b ≠ c := by rintro rfl; rw [aux_sym_2798 hW] at hbc; omega
  have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
  have key : aux_decl_989 W a c = aux_decl_989 W a b + aux_decl_989 W b c - aux_decl_989 W (a⁻¹ * b) (a⁻¹ * c) := by
    simp only [aux_decl_989, e]
    ring
  by_cases hac : a = c
  · subst hac
    rw [aux_sym_2798 hW, inv_mul_cancel, aux_sym_4227 hW] at key
    omega
  · have hne1 : a⁻¹ * b ≠ 1 := fun h => hab' (inv_mul_eq_one.mp h)
    have hne2 : a⁻¹ * c ≠ 1 := fun h => hac (inv_mul_eq_one.mp h)
    have h_step_19760 : a⁻¹ * b ≠ a⁻¹ * c := fun h => hbc' (mul_left_cancel h)
    rcases hW.unit a c ha hc hac with h | h
    · exact h
    · rcases hW.unit _ _ hne1 hne2 h_step_19760 with h' | h' <;> omega

end Orientation

private lemma aux_sym_5626 {d : ℕ} (S : Finset (Fin d)) : aux_sym_160 S ∈ aux_sym_60 S := by
  unfold aux_sym_160 aux_sym_133 aux_sym_60
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem aux_lem_11637 : auxDef_11841 := by
  intro h_step_36366 h_step_18992 hchain d V _ _ ε S v h hS hoff r r' hr h_step_29316
  have hW := h_step_36366 d
  obtain ⟨-, aux_sym_1538, h_step_20454, -, hmul⟩ := h_step_18992 d V ε v
  have h_step_13127 := aux_sym_5626 S
  obtain ⟨-, hch⟩ := hchain d V ε S v
  obtain ⟨hnc, -, h_step_3314, aux_sym_398, -⟩ := hch h hS hoff
  have hD : ∀ g, aux_sym_310 ε v (aux_sym_160 S ^ r * g) = aux_sym_310 ε v (aux_sym_160 S ^ r) * aux_sym_310 ε v g := by
    intro g
    rw [(hmul _).1 g |>.2, h_step_29316]
  have h_step_52925 : ∀ k : ℕ, auxDef_106 ε v (aux_sym_160 S ^ (r * k)) = v := by
    intro k
    induction k with
    | zero => simpa using aux_sym_1538
    | succ k ih => rw [Nat.mul_succ, pow_add, ((hmul _).1 _).1, ih, h_step_29316]
  have hS' : aux_sym_160 S ^ r * h ∈ aux_sym_60 S := mul_mem (pow_mem h_step_13127 r) hS
  have h_step_18213 : aux_sym_10349 ε S v (aux_sym_160 S ^ r * h) := by
    intro n heq
    have e : aux_sym_160 S ^ n = aux_sym_160 S ^ r * aux_sym_160 S ^ (n - r) := by
      rw [← zpow_natCast, ← zpow_add]
      congr 1
      ring
    rw [e, hD, hD] at heq
    exact hoff (n - r) (mul_left_cancel heq)
  obtain ⟨-, -, -, -, aux_sym_6778⟩ := hch _ hS' h_step_18213
  have hx0 : aux_sym_310 ε v h ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, h_step_20454] at this
  have hx1 : aux_sym_310 ε v (aux_sym_160 S ^ r * h) ≠ 1 := by
    have := h_step_18213 0
    rwa [zpow_zero, h_step_20454] at this
  have h_step_40697 : aux_sym_310 ε v (aux_sym_160 S ^ r * h) ≠ aux_sym_310 ε v h := by
    intro heq
    rw [hD] at heq
    exact hnc ⟨r, hr, by simpa using heq⟩
  have step : ∀ k : ℕ, aux_decl_989 aux_decl_501 (aux_sym_310 ε v (aux_sym_160 S ^ (r * k) * h))
      (aux_sym_310 ε v (aux_sym_160 S ^ (r * (k + 1)) * h)) = aux_decl_989 aux_decl_501 (aux_sym_310 ε v h) (aux_sym_310 ε v (aux_sym_160 S ^ r * h)) := by
    intro k
    have := aux_sym_6778 h hS hoff ((r * k : ℕ) : ℤ) v (by rw [zpow_natCast]; exact h_step_52925 k)
    rwa [zpow_natCast, ← mul_assoc, ← pow_add, ← Nat.mul_succ] at this
  have h_step_33382 : aux_decl_989 aux_decl_501 (aux_sym_310 ε v (aux_sym_160 S ^ r * h)) (aux_sym_310 ε v h) = 1 := by
    rcases hW.unit _ _ hx1 hx0 h_step_40697 with h1 | h1
    · exact h1
    · exfalso
      have hlt : aux_decl_989 aux_decl_501 (aux_sym_310 ε v h) (aux_sym_310 ε v (aux_sym_160 S ^ r * h)) = 1 := by
        rw [aux_eq_lem_6138 hW] at h1; omega
      have aux_sym_3246 : ∀ k : ℕ, aux_decl_989 aux_decl_501 (aux_sym_310 ε v h) (aux_sym_310 ε v (aux_sym_160 S ^ (r * (k + 1)) * h)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hlt
        | succ k ih => exact aux_eq_lem_8201 hW ih ((step (k + 1)).trans hlt)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (aux_sym_398 h)
      have h2 := hN (r * (N + 1)) (by nlinarith)
      have h3 := aux_sym_3246 N
      rw [aux_eq_lem_6138 hW] at h2
      omega
  intro heq
  rcases Nat.eq_zero_or_pos r' with rfl | hr'
  · rw [pow_zero, mul_one] at heq
    rw [heq, aux_sym_2798 hW] at h_step_33382
    omega
  · have h2 := (h_step_3314 r' hr').2
    rw [← heq, aux_eq_lem_6138 hW] at h2
    omega

end aux_sym_5167.aux_sym_7962.AuxNs102
