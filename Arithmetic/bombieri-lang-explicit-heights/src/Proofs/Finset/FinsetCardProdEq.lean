import Proofs.NumberField.NumberFieldPlaceMvpoly109

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs1001
open V.AuxNs417 Finset

variable {S : System} {Λ : Set (S.σ ⊕ S.ν)} {F : Type} [Field F] {abv : AbsoluteValue F ℝ}
  {x : S.σ ⊕ S.ν → F} {b : S.B → S.σ ⊕ S.ν}

private theorem aux_eq_lem_8913 (hb : ∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) (s : S.σ) :
    aux_sym_257 S Λ abv x b (b (S.β (.inl s))) = abv (x (b (S.β (.inl s)))) := by
  unfold aux_sym_257
  split_ifs
  · rfl
  · rw [hb s]

private theorem aux_le_lem_3421 (hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s)))))
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : abv (x l) ≤ aux_sym_257 S Λ abv x b l := by
  unfold aux_sym_257
  split_ifs
  · exact le_rfl
  · rw [hl]
    exact hmax t l hl

private theorem aux_lt_lem_10 (hΛ : ∀ l ∈ Λ, x l ≠ 0) (hxb : ∀ s, x (b (S.β (.inl s))) ≠ 0)
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : 0 < aux_sym_257 S Λ abv x b l := by
  unfold aux_sym_257
  split_ifs with h
  · exact abv.pos (hΛ l h)
  · rw [hl]
    exact abv.pos (hxb t)

private theorem prod_lem_63 (J : S.σ → S.σ ⊕ S.ν) (t : S.σ) (c : S.σ ⊕ S.ν) :
    (∏ r, aux_sym_257 S Λ abv x b (J r)) * aux_sym_257 S Λ abv x b c =
      (∏ r, aux_sym_257 S Λ abv x b (Function.update J t c r)) * aux_sym_257 S Λ abv x b (J t) := by
  rw [← Finset.mul_prod_erase univ (fun r => aux_sym_257 S Λ abv x b (J r)) (mem_univ t),
    ← Finset.mul_prod_erase univ (fun r => aux_sym_257 S Λ abv x b (Function.update J t c r)) (mem_univ t)]
  have h_step_12352 : ∏ r ∈ univ.erase t, aux_sym_257 S Λ abv x b (Function.update J t c r) =
      ∏ r ∈ univ.erase t, aux_sym_257 S Λ abv x b (J r) :=
    Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  simp only [Function.update_self, h_step_12352]
  ring

theorem aux_lem_7925 : auxDef_486 := by
  intro hex S Λ F _ x v h hΛ lead abv κ h_step_9480 hκ b hb hmax hxb
  classical
  set W : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => ∏ t, aux_sym_257 S Λ abv x b (J t) with hW
  set Q : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => abv (MvpolyMatrixNs3.aux_sym_14 S v J) / W J with hQ
  have h_step_30767 : ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) → 0 < W J :=
    fun J aux_sym_5952 => Finset.prod_pos fun t _ => aux_lt_lem_10 hΛ hxb (aux_sym_5952 t)
  set good : Finset (S.σ → S.σ ⊕ S.ν) := univ.filter fun I => (∀ t, S.β (I t) = S.β (.inl t)) ∧
    ∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s)) with h_step_52168
  have aux_sym_8036 : good.Nonempty := by
    refine ⟨fun t => if lead (S.β (.inl t)) = t then b (S.β (.inl t)) else .inl t, ?_⟩
    simp only [h_step_52168, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t => ?_, fun s hs => by simp [hs]⟩
    split_ifs
    · exact hb t
    · rfl
  obtain ⟨I, h_step_48458, h_step_36687⟩ := Finset.exists_max_image good Q aux_sym_8036
  have h_step_51466 := h_step_48458
  simp only [h_step_52168, Finset.mem_filter, Finset.mem_univ, true_and] at h_step_51466
  refine ⟨I, h_step_51466.1, h_step_51466.2, ?_⟩
  set aux_sym_8494 : (S.σ → S.σ ⊕ S.ν) → Finset S.σ := fun J =>
    univ.filter fun r => lead (S.β (.inl r)) = r ∧ J r ≠ b (S.β (.inl r)) with h_step_21078
  have h_step_17208 : 0 ≤ Q I := div_nonneg (abv.nonneg _) (h_step_30767 I h_step_51466.1).le
  have aux_sym_6136 : ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → aux_sym_8494 J = ∅ → Q J ≤ Q I := by
    intro J aux_sym_5952 h_step_29992
    apply h_step_36687
    simp only [h_step_52168, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨aux_sym_5952, fun s hs => ?_⟩
    by_contra aux_sym_8036
    have hmem : s ∈ aux_sym_8494 J := by simp [h_step_21078, hs, aux_sym_8036]
    rw [h_step_29992] at hmem
    simp at hmem
  have step : ∀ n : ℕ, ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → (aux_sym_8494 J).card ≤ n → Q J ≤ κ ^ n * Q I := by
    intro n
    induction n with
    | zero =>
      intro J aux_sym_5952 hc
      simpa using aux_sym_6136 J aux_sym_5952 (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))
    | succ n ih =>
      intro J aux_sym_5952 hc
      by_cases h_step_29992 : aux_sym_8494 J = ∅
      · calc Q J ≤ Q I := aux_sym_6136 J aux_sym_5952 h_step_29992
          _ ≤ κ ^ (n + 1) * Q I := le_mul_of_one_le_left h_step_17208 (one_le_pow₀ h_step_9480)
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr h_step_29992
      have hs' : lead (S.β (.inl s)) = s ∧ J s ≠ b (S.β (.inl s)) := by simpa [h_step_21078] using hs
      obtain ⟨t, ht, hle⟩ := hex S F x v h abv κ hκ J aux_sym_5952 s (b (S.β (.inl s))) (hb s)
      set U : S.σ → S.σ ⊕ S.ν := Function.update J t (b (S.β (.inl s))) with hU
      set J' : S.σ → S.σ ⊕ S.ν := U ∘ Equiv.swap s t with hJ'
      have aux_sym_8118 : ∀ r, S.β (U r) = S.β (.inl r) := by
        intro r
        by_cases aux_sym_1417 : r = t
        · rw [aux_sym_1417, hU, Function.update_self, hb s, ht]
        · rw [hU, Function.update_of_ne aux_sym_1417, aux_sym_5952 r]
      have h_step_32607 : ∀ r, S.β (J' r) = S.β (.inl r) := by
        intro r
        simp only [hJ', Function.comp_apply]
        by_cases hrs : r = s
        · rw [hrs, Equiv.swap_apply_left, hU, Function.update_self, hb s]
        by_cases aux_sym_1417 : r = t
        · have hst : s ≠ t := fun hh => hrs (aux_sym_1417.trans hh.symm)
          rw [aux_sym_1417, Equiv.swap_apply_right, hU, Function.update_of_ne hst, aux_sym_5952 s, ← ht]
        · rw [Equiv.swap_apply_of_ne_of_ne hrs aux_sym_1417, hU, Function.update_of_ne aux_sym_1417, aux_sym_5952 r]
      have hsub : aux_sym_8494 J' ⊆ (aux_sym_8494 J).erase s := by
        intro r hr
        have hr' : lead (S.β (.inl r)) = r ∧ J' r ≠ b (S.β (.inl r)) := by simpa [h_step_21078] using hr
        have hrs : r ≠ s := by
          intro hh
          apply hr'.2
          rw [hh, hJ', Function.comp_apply, Equiv.swap_apply_left, hU, Function.update_self]
        have aux_sym_1417 : r ≠ t := by
          intro hh
          apply hrs
          rw [← hr'.1, hh, ht, hs'.1]
        have h_step_27904 : J' r = J r := by
          rw [hJ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrs aux_sym_1417, hU, Function.update_of_ne aux_sym_1417]
        rw [Finset.mem_erase]
        refine ⟨hrs, ?_⟩
        simp only [h_step_21078, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr'.1, h_step_27904 ▸ hr'.2⟩
      have hc' : (aux_sym_8494 J').card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs] at h1
        omega
      have aux_sym_3155 : Q J' = Q U := by
        simp only [hQ, hW, hJ', MvpolyMatrixNs3.aux_eq_lem_1685 S]
        congr 1
        exact Equiv.prod_comp (Equiv.swap s t) fun r => aux_sym_257 S Λ abv x b (U r)
      have hwb : 0 < aux_sym_257 S Λ abv x b (b (S.β (.inl s))) := by
        rw [aux_eq_lem_8913 hb s]
        exact abv.pos (hxb s)
      have hWU := h_step_30767 U aux_sym_8118
      have h_step_31047 := h_step_30767 J aux_sym_5952
      have h_step_55464 : Q J ≤ κ * Q U := by
        have aux_sym_8200 := prod_lem_63 (Λ := Λ) (abv := abv) (x := x) (b := b) J t (b (S.β (.inl s)))
        have hJt := aux_le_lem_3421 (Λ := Λ) hmax (aux_sym_5952 t)
        rw [aux_eq_lem_8913 hb s] at aux_sym_8200 hwb
        rw [hQ]
        simp only
        rw [div_le_iff₀ h_step_31047]
        apply le_of_mul_le_mul_right _ hwb
        calc abv (MvpolyMatrixNs3.aux_sym_14 S v J) * abv (x (b (S.β (.inl s))))
            = abv (x (b (S.β (.inl s)))) * abv (MvpolyMatrixNs3.aux_sym_14 S v J) := by ring
          _ ≤ κ * abv (x (J t)) * abv (MvpolyMatrixNs3.aux_sym_14 S v U) := hle
          _ ≤ κ * aux_sym_257 S Λ abv x b (J t) * abv (MvpolyMatrixNs3.aux_sym_14 S v U) := by
            gcongr
          _ = κ * (abv (MvpolyMatrixNs3.aux_sym_14 S v U) / W U) * (W U * aux_sym_257 S Λ abv x b (J t)) := by
            field_simp
          _ = κ * (abv (MvpolyMatrixNs3.aux_sym_14 S v U) / W U) * W J * abv (x (b (S.β (.inl s)))) := by
            have h_step_38865 : W J * abv (x (b (S.β (.inl s)))) = W U * aux_sym_257 S Λ abv x b (J t) := aux_sym_8200
            rw [mul_assoc _ (W J), h_step_38865]
      calc Q J ≤ κ * Q U := h_step_55464
        _ = κ * Q J' := by rw [aux_sym_3155]
        _ ≤ κ * (κ ^ n * Q I) := mul_le_mul_of_nonneg_left (ih J' h_step_32607 hc') (by linarith)
        _ = κ ^ (n + 1) * Q I := by ring
  intro J aux_sym_5952
  have h_step_38694 := step _ J aux_sym_5952 (Finset.card_le_univ _)
  have h_step_31047 := h_step_30767 J aux_sym_5952
  have h_step_39144 := h_step_30767 I h_step_51466.1
  change abv (MvpolyMatrixNs3.aux_sym_14 S v J) * W I ≤
    κ ^ Fintype.card S.σ * abv (MvpolyMatrixNs3.aux_sym_14 S v I) * W J
  simp only [hQ] at h_step_38694
  rw [div_le_iff₀ h_step_31047] at h_step_38694
  calc abv (MvpolyMatrixNs3.aux_sym_14 S v J) * W I
      ≤ κ ^ Fintype.card S.σ * (abv (MvpolyMatrixNs3.aux_sym_14 S v I) / W I) * W J * W I :=
        mul_le_mul_of_nonneg_right h_step_38694 h_step_39144.le
    _ = κ ^ Fintype.card S.σ * abv (MvpolyMatrixNs3.aux_sym_14 S v I) * W J := by
      field_simp

end aux_sym_5167.AuxNs409.AuxNs1001
