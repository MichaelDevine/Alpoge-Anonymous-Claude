import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace aux_sym_10009

theorem aux_sym_896 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ aux_sym_4 w u := by
  unfold aux_sym_4
  exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem eq_of_valuation_lem_94 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = aux_sym_4 w u := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, by unfold aux_sym_4; exact h.symm⟩

theorem aux_sym_7268 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  apply le_antisymm
  · unfold aux_sym_4
    exact Finset.sup_le fun i _ => aux_sym_896 w u (σ i)
  · conv_lhs => unfold aux_sym_4
    refine Finset.sup_le fun i _ => ?_
    have := aux_sym_896 w (u ∘ σ) (σ.symm i)
    simpa using this

theorem of_sum_lem_33 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (k : Fin 4)
    (hk : w (u k) < aux_sym_4 w u) :
    ∃ a b, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ w (u a) = aux_sym_4 w u ∧ w (u b) = aux_sym_4 w u := by
  obtain ⟨a, ha⟩ := eq_of_valuation_lem_94 w u
  have hak : a ≠ k := by rintro rfl; exact absurd ha (ne_of_lt hk)
  by_contra hno
  have hlt : ∀ b ∈ Finset.univ.erase a, w (u b) < aux_sym_4 w u := by
    intro b hb
    refine lt_of_le_of_ne (aux_sym_896 w u b) fun hb' => hno ⟨a, b, (Finset.ne_of_mem_erase hb).symm,
      hak, fun h_step_2843 => ?_, ha, hb'⟩
    subst h_step_2843
    exact absurd hb' (ne_of_lt hk)
  have aux_sym_8036 : aux_sym_4 w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hk)
  have hs := Valuation.map_sum_lt w aux_sym_8036 hlt
  have heq : u a = -∑ b ∈ Finset.univ.erase a, u b := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
  have h' := ha
  rw [heq, Valuation.map_neg] at h'
  rw [h'] at hs
  exact lt_irrefl _ hs

theorem aux_ne_lem_154 : ∀ k a b : Fin 4, a ≠ b → a ≠ k → b ≠ k →
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ σ 2 = a ∧ σ 3 = b := by
  decide

theorem eq_of_valuation_derivation_lem_228 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k : Fin 4) :
    ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ auxDef_4460 D w δ q (u ∘ σ) E := by
  by_cases hN : ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ aux_sym_7087 D w (u ∘ σ)
  · obtain ⟨σ, hσ, hn⟩ := hN
    exact ⟨σ, _, hσ, Or.inl ⟨hn, rfl⟩⟩
  push Not at hN
  have h_step_28093 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → ∀ i, ¬ aux_sym_7087 D w (aux_sym_7863 i (u ∘ σ)) := by
    intro σ hσ i
    have h0 : ((Equiv.swap 1 i.succ).trans σ) 0 = k := by
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
    exact hN _ h0
  by_cases hk : w (u k) = aux_sym_4 w u
  · refine ⟨Equiv.swap 0 k, _, by simp, Or.inr ⟨h_step_28093 _ (by simp), Or.inl ⟨?_, rfl⟩⟩⟩
    simp [aux_sym_7268, hk]
  · have hlt : w (u k) < aux_sym_4 w u := lt_of_le_of_ne (aux_sym_896 w u k) hk
    obtain ⟨a, b, hab, hak, h_step_2843, ha, hb⟩ := of_sum_lem_33 w u hsum k hlt
    obtain ⟨σ, h0, h2, h3⟩ := aux_ne_lem_154 k a b hab hak h_step_2843
    refine ⟨σ, _, h0, Or.inr ⟨h_step_28093 σ h0, Or.inr ⟨?_, ?_, ?_, rfl⟩⟩⟩ <;>
      simp [aux_sym_7268, h0, h2, h3, ha, hb, hlt]

theorem aux_lem_15581 (h : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => ∀ E, auxDef_4460 D w δ q u E →
    aux_sym_344 w u E ≤ aux_sym_5734 D w δ u ∧ ∀ (σ : Equiv.Perm (Fin 4)) E', σ 0 = 0 → auxDef_4460 D w δ q (u ∘ σ) E' →
      aux_sym_344 w u (E - E') ≤ w 2 ^ 49 * aux_sym_5734 D w δ u) : auxDef_6213 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr
  exact ⟨fun k => eq_of_valuation_derivation_lem_228 D w δ q u hu.eq k, h hA hS K F D u hu w δ q h2 hap hfr⟩

theorem aux_lem_9629 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_9970 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem aux_eq_lem_15778 {F : Type} (u : Fin 4 → F) : aux_sym_7863 0 u = u := by
  unfold aux_sym_7863
  simp

theorem eq_of_valuation_derivation_lem_78 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [aux_sym_7268]
  rfl

theorem eq_of_valuation_derivation_lem_301 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  apply le_antisymm
  · unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_78]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    refine Finset.sup_le fun c _ => ?_
    have e : pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
      rw [eq_of_valuation_derivation_lem_78]
      simp only [Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem of_valuation_derivation_lem_78 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (h : aux_sym_7087 D w u) : auxDef_5698 D w u :=
  ⟨0, by rw [aux_eq_lem_15778]; exact h.1⟩

theorem aux_lem_1131 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) : aux_sym_344 w u 0 = 0 := by
  simp [aux_sym_344]

theorem eq_of_valuation_derivation_lem_240 (hS : auxDef_180) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (i : Fin 3)
    (hi : aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_2 D w u) : aux_sym_5734 D w δ u = aux_sym_5278 D w δ (aux_sym_7863 i u) := by
  have aux_sym_6589 : aux_sym_9970 D (aux_sym_7863 i u) := aux_lem_9629 D u hu (Equiv.swap 1 i.succ)
  obtain ⟨-, h_step_3546, -⟩ := hS K F D u hu w δ q h2 hap hfr
  obtain ⟨-, -, hz⟩ := hS K F D (aux_sym_7863 i u) aux_sym_6589 w δ q h2 hap hfr
  rw [← h_step_3546 (Equiv.swap 1 i.succ)]
  exact hz (lt_of_lt_of_eq hi (eq_of_valuation_derivation_lem_301 D w u (Equiv.swap 1 i.succ)).symm)

theorem aux_le_lem_5691 (a b c : Γ) (h : a ≤ c * b) : a / b ≤ c := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact (div_le_iff₀ (zero_lt_iff.mpr hb)).mpr h

theorem eq_of_derivation_lem_632 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_79 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) :
    aux_sym_4775 D δ (-x) (-y) = aux_sym_4775 D δ x y + (δ y + δ (-y)) / y / 2 * aux_sym_165 D x -
      (δ x + δ (-x)) / x / 2 * aux_sym_165 D y := by
  unfold aux_sym_4775 symbol aux_sym_165
  rw [map_neg, map_neg]
  ring

theorem le_of_valuation_lem_434 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (x : F) : w ((δ x + δ (-x)) / x / 2) ≤ 1 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have he : w (δ x + δ (-x)) ≤ w 2 * w x := by
    have := hap.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    have e : (0 : F) - δ x - δ (-x) = -(δ x + δ (-x)) := by ring
    rwa [e, Valuation.map_neg] at this
  rw [map_div₀, map_div₀]
  refine aux_le_lem_5691 _ _ _ (aux_le_lem_5691 _ _ _ ?_)
  rw [one_mul]
  exact he

theorem le_of_valuation_derivation_lem_112 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (x y : F) :
    w (aux_sym_4775 D δ (-x) (-y)) ≤ size D w δ x y := by
  have aux_sym_5952 : w (aux_sym_4775 D δ x y) ≤ size D w δ x y := le_max_left _ _
  have hx : w (aux_sym_165 D x) ≤ size D w δ x y := le_max_of_le_right (le_max_left _ _)
  have hy : w (aux_sym_165 D y) ≤ size D w δ x y := le_max_of_le_right (le_max_right _ _)
  rw [eq_of_derivation_lem_79]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ aux_sym_5952 ?_) ?_
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (le_of_valuation_lem_434 w δ hap y) hx
      _ = _ := one_mul _
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (le_of_valuation_lem_434 w δ hap x) hy
      _ = _ := one_mul _

theorem le_of_valuation_derivation_lem_95 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : aux_sym_49 2 w δ)
    (hfr : AuxStruct248 w δ q) (u : Fin 4 → F) :
    w (aux_sym_260 D δ q u) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 := by
  have aux_sym_5952 := le_of_valuation_derivation_lem_112 D w δ hap (u 1 / u 3) (u 2 / u 3)
  have hx : w (aux_sym_165 D (u 1 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_left _ _)
  have hy : w (aux_sym_165 D (u 2 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_right _ _)
  have hq : ∀ g, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]
    exact aux_le_lem_5691 _ _ _ (by rw [one_mul]; exact hfr.bound g)
  unfold aux_sym_260 aux_sym_198
  rw [neg_div, neg_div, eq_of_derivation_lem_632, eq_of_derivation_lem_632]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' aux_sym_5952 2
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hy 2)
      _ = _ := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hx 2)
      _ = _ := one_mul _
  · rw [map_mul, sq]
    exact mul_le_mul' hx hy

theorem prod_le_of_valuation_derivation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u k * u l * (u i * u j)) (hN : aux_sym_4 w u ≠ 0) :
    w (∏ m, u m) * w (aux_sym_165 D (u i / u j)) ^ 7 ≤ aux_sym_2 D w u * aux_sym_4 w u ^ 4 := by
  have e : pp D w u i j * aux_sym_4 w u ^ 2 = w (u i) * w (u j) * w (aux_sym_165 D (u i / u j)) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), map_mul, map_mul, map_pow]
  have hpp : pp D w u i j ≤ aux_sym_2 D w u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  calc w (∏ m, u m) * w (aux_sym_165 D (u i / u j)) ^ 7
        = (w (u k) * w (u l)) * (w (u i) * w (u j) * w (aux_sym_165 D (u i / u j)) ^ 7) := by
          rw [hP, map_mul, map_mul, map_mul]; ac_rfl
    _ ≤ aux_sym_4 w u ^ 2 * (pp D w u i j * aux_sym_4 w u ^ 2) := by
          rw [e, sq]
          exact mul_le_mul' (mul_le_mul' (aux_sym_896 w u k) (aux_sym_896 w u l)) le_rfl
    _ ≤ aux_sym_4 w u ^ 2 * (aux_sym_2 D w u * aux_sym_4 w u ^ 2) := mul_le_mul' le_rfl (mul_le_mul' hpp le_rfl)
    _ = aux_sym_2 D w u * aux_sym_4 w u ^ 4 := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; ac_rfl

theorem prod_le_of_valuation_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : aux_sym_4 w u ≠ 0) :
    w (∏ m, u m) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7 ≤
      max (aux_sym_2 D w u) (aux_sym_7353 D w δ u) * aux_sym_4 w u ^ 4 := by
  have aux_sym_5952 : w (∏ m, u m) * w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤
      max (aux_sym_2 D w u) (aux_sym_7353 D w δ u) * aux_sym_4 w u ^ 4 := by
    have e : aux_sym_7353 D w δ u * aux_sym_4 w u ^ 4 =
        w (∏ m, u m) * w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_7353
      rw [div_mul_cancel₀ _ (pow_ne_zero 4 hN), map_mul, map_pow]
    rw [← e]
    exact mul_le_mul' (le_max_right _ _) le_rfl
  have hx := (prod_le_of_valuation_derivation_lem_12 D w u 1 3 0 2 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (aux_sym_2 D w u) (aux_sym_7353 D w δ u)) le_rfl)
  have hy := (prod_le_of_valuation_derivation_lem_12 D w u 2 3 0 1 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (aux_sym_2 D w u) (aux_sym_7353 D w δ u)) le_rfl)
  unfold aux_sym_5167.aux_sym_6426.size
  rcases max_choice (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact aux_sym_5952
  · rcases max_choice (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact hx
    · exact hy

theorem aux_le_lem_680 : Val fun D u w δ q => w (u 0) = aux_sym_4 w u →
    aux_sym_344 w u (aux_sym_260 D δ q u / u 0) ≤ max (aux_sym_2 D w u) (aux_sym_7353 D w δ u) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h0
  have hN : aux_sym_4 w u ≠ 0 := h0 ▸ (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hS := prod_le_of_valuation_derivation_lem_11 D w δ u hN
  have hH := le_of_valuation_derivation_lem_95 D w δ q hap hfr u
  have inner : w ((∏ i, u i) ^ 2 * (aux_sym_260 D δ q u / u 0) ^ 7 / u 0) ≤
      max (aux_sym_2 D w u) (aux_sym_7353 D w δ u) ^ 2 := by
    rw [show (∏ i, u i) ^ 2 * (aux_sym_260 D δ q u / u 0) ^ 7 / u 0 =
        (∏ i, u i) ^ 2 * aux_sym_260 D δ q u ^ 7 / u 0 ^ 8 by ring]
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, h0]
    refine aux_le_lem_5691 _ _ _ ?_
    calc w (∏ i, u i) ^ 2 * w (aux_sym_260 D δ q u) ^ 7
          ≤ w (∏ i, u i) ^ 2 * (size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hH 7)
      _ = (w (∏ i, u i) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (max (aux_sym_2 D w u) (aux_sym_7353 D w δ u) * aux_sym_4 w u ^ 4) ^ 2 := pow_le_pow_left' hS 2
      _ = max (aux_sym_2 D w u) (aux_sym_7353 D w δ u) ^ 2 * aux_sym_4 w u ^ 8 := by
            rw [mul_pow, ← pow_mul]
  unfold aux_sym_5167.aux_sym_6426.aux_sym_344
  calc _ ≤ (max (aux_sym_2 D w u) (aux_sym_7353 D w δ u) ^ 2) ^ 7 := pow_le_pow_left' inner 7
    _ = _ := by rw [← pow_mul]

theorem le_of_valuation_lem_276 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w (2 : F) * w g := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h := hap.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rw [e, Valuation.map_neg]
  simpa using h

theorem le_of_valuation_derivation_lem_396 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (aux_sym_4775 D δ (-x) (-y)) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) := by
  have e : aux_sym_4775 D δ (-x) (-y) = aux_sym_4775 D δ x y + (-((δ (-x) + δ x) / (2 * x)) * aux_sym_165 D y +
      (δ (-y) + δ y) / (2 * y) * aux_sym_165 D x) := by
    simp only [aux_sym_4775, symbol, aux_sym_165, map_neg]
    field_simp
    ring
  have aux_sym_5848 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have k : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul,
      div_le_one₀ (zero_lt_iff.2 (mul_ne_zero aux_sym_5848 ((Valuation.ne_zero_iff w).2 hz)))]
    exact le_of_valuation_lem_276 w δ hap z
  have hR : w (-((δ (-x) + δ x) / (2 * x)) * aux_sym_165 D y + (δ (-y) + δ y) / (2 * y) * aux_sym_165 D x) ≤
      max (w (aux_sym_165 D x)) (w (aux_sym_165 D y)) := by
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (k x hx)).trans (le_max_right _ _)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (k y hy)).trans (le_max_left _ _)
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl hR)

theorem le_of_valuation_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : AuxStruct248 w δ q)
    (g h : F) (hg : g ≠ 0) (aux_sym_8602 : h ≠ 0) :
    w (aux_sym_198 D δ q g h) ≤ max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h))) ^ 2 := by
  have hq : ∀ f : F, f ≠ 0 → w (q f / f ^ 2) ≤ 1 := by
    intro f hf
    rw [Valuation.map_div, Valuation.map_pow,
      div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hf)))]
    exact hfr.bound f
  have hj : w (aux_sym_4775 D δ g h) ≤ max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h))) :=
    le_max_left _ _
  have h_step_41157 : w (aux_sym_165 D g) ≤ max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h_step_35954 : w (aux_sym_165 D h) ≤ max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold aux_sym_198
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [Valuation.map_pow]
    exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (pow_le_pow_left' h_step_35954 2)
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq h aux_sym_8602)).trans (pow_le_pow_left' h_step_41157 2)
  · rw [Valuation.map_mul, sq]
    exact mul_le_mul' h_step_41157 h_step_35954

theorem le_of_valuation_lem_53 {F : Type} [Field F] (w : Valuation F Γ) {X Y : F} (Z : F)
    (e : X = Y * Z) (aux_sym_5944 : w Z ≤ 1) : w X ≤ w Y := by
  rw [e, Valuation.map_mul]
  exact mul_le_of_le_one_right' aux_sym_5944

theorem le_of_valuation_lem_212 {F : Type} [Field F] (w : Valuation F Γ) (c T1 aux_sym_1183 : F) (M : Γ)
    (h1 : w (c * T1 ^ 7) ≤ M) (h2 : w (c * aux_sym_1183 ^ 7) ≤ M) : w (c * (T1 + aux_sym_1183) ^ 7) ≤ M := by
  rcases le_total (w T1) (w aux_sym_1183) with h | h
  · have hs : w (T1 + aux_sym_1183) ≤ w aux_sym_1183 := Valuation.map_add_le w h le_rfl
    refine le_trans ?_ h2
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)
  · have hs : w (T1 + aux_sym_1183) ≤ w T1 := Valuation.map_add_le w le_rfl h
    refine le_trans ?_ h1
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)


theorem aux_le_lem_5489 : Val fun D u w δ q => w (u 2) = aux_sym_4 w u → w (u 3) = aux_sym_4 w u →
    aux_sym_344 w u (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) ≤
      max (aux_sym_2 D w u) (aux_sym_7353 D w δ (u ∘ Equiv.swap 0 2)) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h2' h_step_54981
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hN2 : w (u 2) ≠ 0 := (Valuation.ne_zero_iff w).2 hu2
  have aux_sym_4271 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have h_step_12017 : w (u 0 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 aux_sym_4271), h_step_54981]
    exact aux_sym_896 w u 0
  have h13 : w (u 1 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 aux_sym_4271), h_step_54981]
    exact aux_sym_896 w u 1
  have h32 : w (u 3 / u 2) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hN2), h2', h_step_54981]
  have hpp : ∀ i j, pp D w u i j = w (u i * u j * aux_sym_165 D (u i / u j) ^ 7 / u 3 ^ 2) := by
    intro i j
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [Valuation.map_div, Valuation.map_pow, h_step_54981]
  have hep : ∀ i j, w (u i * u j * aux_sym_165 D (u i / u j) ^ 7 / u 3 ^ 2) ≤ aux_sym_2 D w u := fun i j => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hs0 : (Equiv.swap (0 : Fin 4) 2) 0 = 2 := by decide
  have hs1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have aux_sym_4074 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have h_step_49251 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hjk : aux_sym_7353 D w δ (u ∘ Equiv.swap 0 2) =
      w (u 0 * u 1 * u 2 * u 3 * aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3) ^ 7 / u 3 ^ 4) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_7353
    rw [aux_sym_7268, Valuation.map_div (x := u 0 * u 1 * u 2 * u 3 * _), Valuation.map_pow, h_step_54981]
    simp only [Fin.prod_univ_four, Function.comp_apply, hs0, hs1, aux_sym_4074, h_step_49251]
    ring_nf
  have h_step_28323 : aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) = aux_sym_198 D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp only [aux_sym_260, Function.comp_apply, hs1, aux_sym_4074, h_step_49251]
  have aux_sym_5086 : ∀ x : F, aux_sym_165 D (-x) = aux_sym_165 D x := by
    intro x
    simp only [aux_sym_165, map_neg, neg_div_neg_eq]
  have hH : w (aux_sym_260 D δ q (u ∘ Equiv.swap 0 2)) ≤ max (w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 0 / u 3)))) ^ 2 := by
    rw [h_step_28323]
    refine (le_of_valuation_derivation_lem_6 D w δ q hfr _ _ (div_ne_zero (neg_ne_zero.2 hu1) hu3)
      (div_ne_zero (neg_ne_zero.2 hu0) hu3)).trans (pow_le_pow_left' ?_ 2)
    rw [neg_div, neg_div, aux_sym_5086, aux_sym_5086]
    exact max_le (le_of_valuation_derivation_lem_396 D w δ hap h_step_15702 _ _ (div_ne_zero hu1 hu3)
      (div_ne_zero hu0 hu3)) (le_max_right _ _)
  unfold aux_sym_344
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  refine pow_le_pow_left' ?_ 7
  have aux_sym_4538 : ∀ E : F, (∏ i, u i) ^ 2 * E ^ 7 / u 0 =
      u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * E ^ 7 := by
    intro E
    rw [Fin.prod_univ_four]
    field_simp
  rw [aux_sym_4538]
  apply le_of_valuation_lem_212
  ·
    have e1 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ^ 7 =
        u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 *
        aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) ^ 7 := by
      field_simp
    rw [e1, Valuation.map_mul, Valuation.map_pow]
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hH 7)) ?_
    have t1 : ∀ Z : F, w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 * Z ^ 14) ≤
        max (aux_sym_2 D w u) (aux_sym_7353 D w δ (u ∘ Equiv.swap 0 2)) ^ 2 →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14) * (w Z ^ 2) ^ 7 ≤
        max (aux_sym_2 D w u) (aux_sym_7353 D w δ (u ∘ Equiv.swap 0 2)) ^ 2 := by
      intro Z h
      rw [← pow_mul, ← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    rcases max_choice (w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 0 / u 3)))) with hm | hm <;> rw [hm]
    · apply t1
      refine le_trans ?_ (pow_le_pow_left' (le_max_right _ _) 2)
      rw [hjk, ← Valuation.map_pow]
      refine le_of_valuation_lem_53 w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 14) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        exact mul_le_one' (pow_le_one' h_step_12017 6) (pow_le_one' h32 14)
    · rcases max_choice (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 0 / u 3))) with hm' | hm' <;>
        rw [hm']
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 1 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine le_of_valuation_lem_53 w ((u 0 / u 3) ^ 8 * (u 3 / u 2) ^ 12) ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' h_step_12017 8) (pow_le_one' h32 12)
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 0 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine le_of_valuation_lem_53 w ((u 0 / u 3) ^ 6 * (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 12)
          ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
            Valuation.map_pow]
          exact mul_le_one' (mul_le_one' (pow_le_one' h_step_12017 6) (pow_le_one' h13 2))
            (pow_le_one' h32 12)
  ·
    have e2 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * (aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) ^ 7
        = u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 2 ^ 7 * aux_sym_9676 D u ^ 7 := by
      field_simp
    rw [e2, Valuation.map_mul, Valuation.map_pow]
    have hG : w (aux_sym_9676 D u) ≤ max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 2 / u 3))) := by
      unfold aux_sym_9676
      exact Valuation.map_add w _ _
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hG 7)) ?_
    have t2 : ∀ (Z : F) (T : Γ), w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        aux_sym_165 D (u 1 / u 3) ^ 7 / u 2 ^ 7 * Z ^ 7) ≤ T →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 2 ^ 7) * w Z ^ 7 ≤ T := by
      intro Z T h
      rw [← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    refine le_trans ?_ ((pow_le_pow_left' (le_max_left _ _) 2).trans_eq' (sq _))
    rcases max_choice (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 2 / u 3))) with hm | hm <;> rw [hm] <;>
      apply t2
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 0 1))
      rw [← Valuation.map_mul]
      refine le_of_valuation_lem_53 w ((u 3 / u 2) ^ 5) ?_ ?_
      · field_simp
      · rw [Valuation.map_pow]
        exact pow_le_one' h32 5
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 2 3))
      rw [← Valuation.map_mul]
      refine le_of_valuation_lem_53 w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
        exact mul_le_one' (mul_le_one' h_step_12017 h13) (pow_le_one' h32 6)

theorem aux_eq_lem_1510 : aux_sym_8690 fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    aux_sym_1012 D δ q u = (((u 0 + u 1) / u 3 * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * aux_sym_165 D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * aux_sym_165 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * aux_sym_165 D (-u 1 / u 3) * aux_sym_165 D (u 0 / u 1)) / (u 2 / u 3) ^ 2 := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have aux_sym_3145 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hb : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hs
  unfold aux_sym_1012
  dsimp only
  rw [hb, neg_sq]
  congr 1
  unfold aux_sym_198 aux_sym_165
  simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
  field_simp
  ring

theorem aux_le_lem_7503 {a b c d : Γ} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_left h1 c).trans (mul_le_mul_right h2 b)

theorem aux_le_lem_1260 {x y k : Γ} (hk : k ≠ 0) (h : x * k ≤ y * k) : x ≤ y :=
  (mul_le_mul_iff_left₀ (zero_lt_iff.2 hk)).1 h

theorem aux_le_lem_5627 {a c M s t : Γ} (hst : s ≤ t) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * s ^ 7 ≤ M * a ^ 4 :=
  le_trans (mul_le_mul_right (pow_le_pow_left' hst 7) _) h

theorem aux_le_lem_326 {a b c : Γ} (hba : b ≤ a) (hbc : b ≤ c) (i : ℕ) (hi : i ≤ 7) :
    b ^ 7 ≤ a ^ i * c ^ (7 - i) := by
  have e : b ^ 7 = b ^ i * b ^ (7 - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [e]
  exact aux_le_lem_7503 (pow_le_pow_left' hba i) (pow_le_pow_left' hbc _)

theorem aux_le_lem_8246 {a c N b e aux_sym_10586 s Z : Γ} (hN : N = max a c) (hs : s * N = min a c)
    (hba : b ≤ a) (hbc : b ≤ c) (aux_sym_9532 : a * c * aux_sym_10586 ^ 7 ≤ e * N ^ 2)
    (aux_sym_5944 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) :
    (a * c * aux_sym_10586 ^ 7) ^ 2 * b ^ 14 ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    calc (a * c * aux_sym_10586 ^ 7) ^ 2 * b ^ 14 ≤ (e * a ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' aux_sym_9532 2) _
      _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * b ^ 7) := by
          rw [aux_sym_5944]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * b ^ 7)) := by rw [hs]
      _ ≤ Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 7)) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hbc 7) _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
  · rw [max_eq_right hac] at hN
    rw [min_eq_left hac] at hs
    subst N
    have h_step_34718 := aux_le_lem_326 hba hbc 1 (by norm_num)
    calc (a * c * aux_sym_10586 ^ 7) ^ 2 * b ^ 14 ≤ (e * c ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' aux_sym_9532 2) _
      _ = Z * s ^ 5 * c ^ 7 * (c ^ 4 * b ^ 7) := by
          rw [aux_sym_5944]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * ((s * c) ^ 5 * (c ^ 6 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * (a ^ 5 * (c ^ 6 * b ^ 7)) := by rw [hs]
      _ ≤ Z * (a ^ 5 * (c ^ 6 * (a ^ 1 * c ^ (7 - 1)))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right h_step_34718 _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem aux_le_lem_5773 {a c N b e aux_sym_10586 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0) (hN : N = max a c)
    (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (aux_sym_9532 : a * c * aux_sym_10586 ^ 7 ≤ e * N ^ 2)
    (aux_sym_5944 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (h_step_26855 : Z ≤ M) (ht : c ^ 2 * t ≤ b ^ 2 * aux_sym_10586 ^ 2) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply aux_le_lem_1260 (k := a ^ 2 * c ^ 12) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
  calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 12) = (c ^ 2 * t) ^ 7 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ (b ^ 2 * aux_sym_10586 ^ 2) ^ 7 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' ht 7) _
    _ = (a * c * aux_sym_10586 ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := aux_le_lem_8246 hN hs hba hbc aux_sym_9532 aux_sym_5944
    _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left h_step_26855 _) _

theorem aux_le_lem_3187 {a c N b e n h_step_10718 aux_sym_10586 h_step_23632 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (aux_sym_8036 : n ≤ e)
    (h_step_40709 : a ^ 2 * h_step_10718 ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * h_step_23632 ^ 7 ≤ n * N ^ 2)
    (aux_sym_9532 : a * c * aux_sym_10586 ^ 7 ≤ e * N ^ 2) (aux_sym_10340 : c * h_step_23632 ≤ max (b * aux_sym_10586) (a * h_step_10718))
    (aux_sym_5944 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hM1 : e * n ≤ M) (h_step_26855 : Z ≤ M)
    (ht : t ≤ h_step_23632 ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  refine aux_le_lem_5627 ht ?_
  have hT := aux_le_lem_8246 hN hs hba hbc aux_sym_9532 aux_sym_5944
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    calc c ^ 4 * (h_step_23632 ^ 2) ^ 7 = (c ^ 2 * h_step_23632 ^ 7) ^ 2 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (n * a ^ 2) ^ 2 := pow_le_pow_left' H23 2
      _ = n * n * a ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 := mul_le_mul_left ((mul_le_mul_left aux_sym_8036 _).trans hM1) _
  · rw [max_eq_right hac] at hN
    subst N
    rcases le_max_iff.1 aux_sym_10340 with h | h
    · apply aux_le_lem_1260 (k := a ^ 2 * c ^ 12)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * (h_step_23632 ^ 2) ^ 7 * (a ^ 2 * c ^ 12) = (c * h_step_23632) ^ 14 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * aux_sym_10586) ^ 14 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' h 14) _
        _ = (a * c * aux_sym_10586 ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := hT
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left h_step_26855 _) _
    · apply aux_le_lem_1260 (k := c ^ 10) (pow_ne_zero _ hc)
      calc c ^ 4 * (h_step_23632 ^ 2) ^ 7 * c ^ 10 = (c * h_step_23632) ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * h_step_10718) ^ 14 := pow_le_pow_left' h 14
        _ = (a ^ 2 * h_step_10718 ^ 7) ^ 2 * a ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (n * c ^ 2) ^ 2 * a ^ 10 := mul_le_mul_left (pow_le_pow_left' h_step_40709 2) _
        _ = n * (a ^ 6 * c ^ 4) * (n * a ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * (c ^ 6 * c ^ 4) * (n * a ^ 4) :=
          mul_le_mul_left (aux_le_lem_7503 aux_sym_8036 (mul_le_mul_left (pow_le_pow_left' hac 6) _)) _
        _ = e * n * a ^ 4 * c ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * c ^ 10 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem aux_le_lem_4801 {a c N b e n aux_sym_10586 h_step_23632 M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hba : b ≤ a) (hbc : b ≤ c)
    (H23 : c ^ 2 * h_step_23632 ^ 7 ≤ n * N ^ 2) (aux_sym_9532 : a * c * aux_sym_10586 ^ 7 ≤ e * N ^ 2) (hM1 : e * n ≤ M)
    (ht : c * t ≤ b * aux_sym_10586 * h_step_23632) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply aux_le_lem_1260 (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
  have key : c ^ 4 * t ^ 7 * (a * c ^ 10) ≤ a * c * aux_sym_10586 ^ 7 * (c ^ 2 * h_step_23632 ^ 7) * (b ^ 7 * c ^ 4) :=
    calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (b * aux_sym_10586 * h_step_23632) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * aux_sym_10586 ^ 7 * (c ^ 2 * h_step_23632 ^ 7) * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
  refine key.trans ?_
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left hM1 _) _)
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    have h_step_34718 := aux_le_lem_326 hba hbc 1 (by norm_num)
    calc a * c * aux_sym_10586 ^ 7 * (c ^ 2 * h_step_23632 ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * a ^ 2 * (n * a ^ 2) * (a ^ 1 * c ^ (7 - 1) * c ^ 4) :=
          aux_le_lem_7503 (aux_le_lem_7503 aux_sym_9532 H23) (mul_le_mul_left h_step_34718 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel
  · rw [max_eq_right hac] at hN
    subst N
    have h_step_34718 := aux_le_lem_326 hba hbc 5 (by norm_num)
    calc a * c * aux_sym_10586 ^ 7 * (c ^ 2 * h_step_23632 ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 5 * c ^ (7 - 5) * c ^ 4) :=
          aux_le_lem_7503 (aux_le_lem_7503 aux_sym_9532 H23) (mul_le_mul_left h_step_34718 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem aux_le_lem_9481 {a c N b e n h_step_10718 aux_sym_10586 h_step_23632 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (h_step_40709 : a ^ 2 * h_step_10718 ^ 7 ≤ n * N ^ 2)
    (H23 : c ^ 2 * h_step_23632 ^ 7 ≤ n * N ^ 2) (aux_sym_9532 : a * c * aux_sym_10586 ^ 7 ≤ e * N ^ 2)
    (aux_sym_8671 : a * h_step_10718 ≤ max (b * aux_sym_10586) (c * h_step_23632)) (aux_sym_5944 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2)
    (hM1 : e * n ≤ M) (h_step_26855 : Z ≤ M) (ht : c * t ≤ a * aux_sym_10586 * h_step_10718) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    rcases le_max_iff.1 aux_sym_8671 with h | h
    · apply aux_le_lem_1260 (k := a ^ 2 * c ^ 9)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 9) = (c * t) ^ 7 * (a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * aux_sym_10586 * h_step_10718) ^ 7 * (a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * h_step_10718) ^ 7 * (aux_sym_10586 ^ 7 * a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * aux_sym_10586) ^ 7 * (aux_sym_10586 ^ 7 * a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = (a * c * aux_sym_10586 ^ 7) ^ 2 * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (e * a ^ 2) ^ 2 * (b ^ 7 * c ^ 4) := mul_le_mul_left (pow_le_pow_left' aux_sym_9532 2) _
        _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * c ^ 4) := by
          rw [aux_sym_5944]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
        _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * c ^ 4)) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 4)) := by rw [hs]
        _ = Z * a ^ 4 * (a ^ 2 * c ^ 9) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 9) := mul_le_mul_left (mul_le_mul_left h_step_26855 _) _
    · apply aux_le_lem_1260 (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * aux_sym_10586 * h_step_10718) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * h_step_10718) ^ 7 * (aux_sym_10586 ^ 7 * a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (c * h_step_23632) ^ 7 * (aux_sym_10586 ^ 7 * a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = a * c * aux_sym_10586 ^ 7 * (c ^ 2 * h_step_23632 ^ 7) * (c * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * a ^ 2 * (n * a ^ 2) * (a * c ^ 10) :=
          aux_le_lem_7503 (aux_le_lem_7503 aux_sym_9532 H23) (mul_le_mul_left hca _)
        _ = e * n * a ^ 4 * (a * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a * c ^ 10) := mul_le_mul_left (mul_le_mul_left hM1 _) _
  · rw [max_eq_right hac] at hN
    subst N
    apply aux_le_lem_1260 (k := c ^ 7) (pow_ne_zero _ hc)
    calc c ^ 4 * t ^ 7 * c ^ 7 = (c * t) ^ 7 * c ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (a * aux_sym_10586 * h_step_10718) ^ 7 * c ^ 4 := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * aux_sym_10586 ^ 7 * (a ^ 2 * h_step_10718 ^ 7) * (a ^ 4 * c ^ 3) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 4 * c ^ 3) :=
          mul_le_mul_left (aux_le_lem_7503 aux_sym_9532 h_step_40709) _
      _ = e * n * a ^ 4 * c ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 * c ^ 7 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem aux_le_lem_10300 {a c N b e n h_step_10718 aux_sym_10586 h_step_23632 s Z M t j aux_sym_6248 : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (aux_sym_8036 : n ≤ e)
    (h_step_40709 : a ^ 2 * h_step_10718 ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * h_step_23632 ^ 7 ≤ n * N ^ 2)
    (aux_sym_9532 : a * c * aux_sym_10586 ^ 7 ≤ e * N ^ 2) (aux_sym_10340 : c * h_step_23632 ≤ max (b * aux_sym_10586) (a * h_step_10718))
    (aux_sym_5944 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hjs : aux_sym_6248 = a ^ 2 * c ^ 2 * j ^ 7 * N ^ 3)
    (hM1 : e * n ≤ M) (h_step_26855 : Z ≤ M) (h_step_38990 : aux_sym_6248 ^ 2 ≤ M)
    (ht : t ≤ max (j * a) h_step_23632 ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases max_choice (j * a) h_step_23632 with h | h <;> rw [h] at ht
  · have haN : a ≤ N := hN ▸ le_max_left a c
    calc c ^ 4 * t ^ 7 ≤ c ^ 4 * ((j * a) ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' ht 7) _
      _ = c ^ 4 * j ^ 14 * a ^ 8 * a ^ 6 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ c ^ 4 * j ^ 14 * a ^ 8 * N ^ 6 := mul_le_mul_right (pow_le_pow_left' haN 6) _
      _ = aux_sym_6248 ^ 2 * a ^ 4 := by
          rw [hjs]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ ≤ M * a ^ 4 := mul_le_mul_left h_step_38990 _
  · exact aux_le_lem_3187 ha hc hN hs hba hbc aux_sym_8036 h_step_40709 H23 aux_sym_9532 aux_sym_10340 aux_sym_5944 hM1 h_step_26855 ht

theorem aux_le_lem_594 {a c t M : Γ} (ha : a ≠ 0) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    (a * a * c * c) ^ 2 * (t / a) ^ 7 / a ≤ M := by
  rw [div_le_iff₀ (zero_lt_iff.2 ha), div_pow, mul_div_assoc',
    div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 7 ha))]
  calc (a * a * c * c) ^ 2 * t ^ 7 = a ^ 4 * (c ^ 4 * t ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ a ^ 4 * (M * a ^ 4) := mul_le_mul_right h _
    _ = M * a * a ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel

theorem le_of_valuation_lem_408 {F : Type} [Field F] (w : Valuation F Γ) {a c M : Γ} {x y : F}
    (hx : c ^ 4 * w x ^ 7 ≤ M * a ^ 4) (hy : c ^ 4 * w y ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * w (x + y) ^ 7 ≤ M * a ^ 4 := by
  rcases le_total (w x) (w y) with h | h
  · exact aux_le_lem_5627 ((w.map_add x y).trans (max_le h le_rfl)) hy
  · exact aux_le_lem_5627 ((w.map_add x y).trans (max_le le_rfl h)) hx

theorem eq_of_derivation_lem_288 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : aux_sym_165 D (g / h) = D g / g - D h / h := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_526 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_739 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g : F} (hg : g ≠ 0) : D g = g * aux_sym_165 D g := by
  unfold aux_sym_165
  rw [mul_div_cancel₀ _ hg]

theorem eq_of_derivation_lem_226 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {x b : F} (hx : x ≠ 0) (hb : b ≠ 0) (h2 : (2 : F) ≠ 0) :
    aux_sym_4775 D δ (-x) b = aux_sym_4775 D δ x b - (δ (-x) + δ x) / 2 * D b / x / b := by
  unfold aux_sym_4775 symbol
  rw [map_neg]
  generalize δ (-x) = A
  generalize δ x = B
  generalize δ b = C
  generalize D b = E
  generalize D x = G
  field_simp
  ring

theorem aux_le_lem_1610 : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => aux_sym_7087 D w u →
    aux_sym_344 w u ((((u 0 + u 1) / u 3 * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * aux_sym_165 D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * aux_sym_165 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * aux_sym_165 D (-u 1 / u 3) * aux_sym_165 D (u 0 / u 1)) / (u 2 / u 3) ^ 2 / u 0) ≤ aux_sym_5278 D w δ u := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr h_step_55853
  obtain ⟨-, hb1, h_step_52102⟩ := id h_step_55853
  have aux_sym_8036 := hu.ne
  have h_step_6837 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hw1 : w (u 1) = w (u 0) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    have h := Valuation.map_add_eq_of_lt_right w (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h.symm
  have aux_sym_5848 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination h_step_6837
    have h := Valuation.map_add_eq_of_lt_right w (x := -(u 0 + u 1)) (y := -u 3)
      (by rwa [Valuation.map_neg, Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_8036 0)
  have hc0 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_8036 3)
  have h_step_35558 : aux_sym_4 w u = max (w (u 0)) (w (u 3)) := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := eq_of_valuation_lem_94 w u
      rw [← hi]
      fin_cases i <;> simp [hw1, aux_sym_5848]
    · exact max_le (aux_sym_896 w u 0) (aux_sym_896 w u 3)
  have aux_sym_6804 : aux_sym_4 w u ≠ 0 := by
    rw [h_step_35558]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hpp : ∀ i j, w (u i * u j * aux_sym_165 D (u i / u j) ^ 7) = aux_sym_5167.aux_sym_6426.pp D w u i j * aux_sym_4 w u ^ 2 :=
    fun i j => by
      unfold aux_sym_5167.aux_sym_6426.pp
      exact (div_mul_cancel₀ _ (pow_ne_zero _ aux_sym_6804)).symm
  have hep : ∀ i j, aux_sym_5167.aux_sym_6426.pp D w u i j ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := fun i j => by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have h_step_14828 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    exact max_le (hep 0 1) (hep 2 3)
  have h_step_40709 : w (u 0) ^ 2 * w (aux_sym_165 D (u 0 / u 1)) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u * aux_sym_4 w u ^ 2 := by
    have h := hpp 0 1
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold aux_sym_5167.aux_sym_6426.aux_sym_6; exact le_max_left _ _) _
  have H23 : w (u 3) ^ 2 * w (aux_sym_165 D (u 2 / u 3)) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u * aux_sym_4 w u ^ 2 := by
    have h := hpp 2 3
    rw [map_mul, map_mul, map_pow, aux_sym_5848] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold aux_sym_5167.aux_sym_6426.aux_sym_6; exact le_max_right _ _) _
  have aux_sym_9532 : w (u 0) * w (u 3) * w (aux_sym_165 D (u 1 / u 3)) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_4 w u ^ 2 := by
    have h := hpp 1 3
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [h]
    exact mul_le_mul_left (hep 1 3) _
  have aux_sym_9897 : aux_sym_43 w u * aux_sym_4 w u = min (w (u 0)) (w (u 3)) := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [hw1, aux_sym_5848, max_self, max_self]
    exact div_mul_cancel₀ _ aux_sym_6804
  have h_step_48665 : aux_sym_43 w u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at aux_sym_9897
    rcases min_choice (w (u 0)) (w (u 3)) with h | h <;> rw [h] at aux_sym_9897
    · exact ha0 aux_sym_9897.symm
    · exact hc0 aux_sym_9897.symm
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h_step_6837, map_zero]
  have aux_sym_8526 : (u 0 + u 1) * aux_sym_165 D (u 1 / u 3) + u 0 * aux_sym_165 D (u 0 / u 1) +
      u 2 * aux_sym_165 D (u 2 / u 3) = 0 := by
    have h0 := aux_sym_8036 0
    have h1 := aux_sym_8036 1
    have h2' := aux_sym_8036 2
    have h3 := aux_sym_8036 3
    rw [eq_of_derivation_lem_288 D h1 h3, eq_of_derivation_lem_288 D h0 h1, eq_of_derivation_lem_288 D h2' h3]
    calc (u 0 + u 1) * (D (u 1) / u 1 - D (u 3) / u 3) + u 0 * (D (u 0) / u 0 - D (u 1) / u 1) +
          u 2 * (D (u 2) / u 2 - D (u 3) / u 3)
        = D (u 0) + D (u 1) + D (u 2) - (u 0 + u 1 + u 2) * (D (u 3) / u 3) := by
          field_simp
          ring
      _ = D (u 0) + D (u 1) + D (u 2) + u 3 * (D (u 3) / u 3) := by
          rw [show u 0 + u 1 + u 2 = -u 3 by linear_combination h_step_6837]
          ring
      _ = 0 := by rw [mul_div_cancel₀ _ h3, hD]
  have aux_sym_8671 : w (u 0) * w (aux_sym_165 D (u 0 / u 1)) ≤
      max (w (u 0 + u 1) * w (aux_sym_165 D (u 1 / u 3))) (w (u 3) * w (aux_sym_165 D (u 2 / u 3))) := by
    have e : u 0 * aux_sym_165 D (u 0 / u 1) =
        -((u 0 + u 1) * aux_sym_165 D (u 1 / u 3) + u 2 * aux_sym_165 D (u 2 / u 3)) := by linear_combination aux_sym_8526
    rw [← aux_sym_5848, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have aux_sym_10340 : w (u 3) * w (aux_sym_165 D (u 2 / u 3)) ≤
      max (w (u 0 + u 1) * w (aux_sym_165 D (u 1 / u 3))) (w (u 0) * w (aux_sym_165 D (u 0 / u 1))) := by
    have e : u 2 * aux_sym_165 D (u 2 / u 3) =
        -((u 0 + u 1) * aux_sym_165 D (u 1 / u 3) + u 0 * aux_sym_165 D (u 0 / u 1)) := by linear_combination aux_sym_8526
    rw [← aux_sym_5848, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u =
      w (u 0) ^ 2 * w (u 3) ^ 2 * w (aux_sym_8883 D δ u) ^ 7 * aux_sym_4 w u ^ 3 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    simp only [h_step_55853, ↓reduceIte]
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw1, aux_sym_5848]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow]
    abel
  have aux_sym_5944 : (w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5 * aux_sym_43 w u ^ 5 *
      aux_sym_4 w u ^ 7 = w (u 0 + u 1) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 5 h_step_48665), div_pow, mul_right_comm,
      div_mul_cancel₀ _ (pow_ne_zero 7 aux_sym_6804)]
  have aux_sym_6035 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_55777 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hbe (aux_sym_8036 3)
  have h_step_45294 : w (u 2 / u 3) = 1 := by rw [map_div₀, aux_sym_5848, div_self hc0]
  have h_step_46571 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
      field_simp [aux_sym_8036 3]
      linear_combination h_step_6837
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_step_19562 : w (D ((u 0 + u 1) / u 3)) = w (aux_sym_165 D (u 2 / u 3)) := by
    rw [h_step_46571, Valuation.map_neg, eq_of_derivation_lem_739 D (div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3)), map_mul, h_step_45294,
      one_mul]
  have hom : aux_sym_165 D (-u 1 / u 3) = aux_sym_165 D (u 1 / u 3) := by rw [neg_div, eq_of_derivation_lem_526]
  have hwb : w ((u 0 + u 1) / u 3) = w (u 0 + u 1) / w (u 3) := map_div₀ _ _ _
  have h_step_3571 : 0 < w (2 : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_step_15702)
  have aux_sym_799 : w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w (aux_sym_8883 D δ u) * w (u 0)) (w (aux_sym_165 D (u 2 / u 3))) := by
    have e : (u 0 + u 1) / u 3 * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = aux_sym_8883 D δ u * u 1 -
        (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3) := by
      rw [neg_div, eq_of_derivation_lem_226 D δ hx0 h_step_55777 h_step_15702, mul_sub]
      unfold aux_sym_8883
      congr 1
      · field_simp [aux_sym_8036 1, aux_sym_8036 3]
      · field_simp [aux_sym_8036 1, aux_sym_8036 3, hbe]
    have hs : w (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) ≤ w 2 * w (u 1 / u 3) := by
      have h := hap.add (u 1 / u 3) (-(u 1 / u 3))
      rw [add_neg_cancel, aux_sym_6035, Valuation.map_neg, max_self] at h
      have e' : (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) =
          -(δ (-(u 1 / u 3)) + δ (u 1 / u 3)) := by ring
      rwa [e', Valuation.map_neg] at h
    have h_step_1806 : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3)) ≤
        w (aux_sym_165 D (u 2 / u 3)) := by
      have hx : w (u 1 / u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
      have hh : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2) ≤ w (u 1 / u 3) := by
        rw [map_div₀, div_le_iff₀ h_step_3571, mul_comm]
        exact hs
      rw [map_div₀, map_mul, h_step_19562, div_le_iff₀ (zero_lt_iff.2 hx), mul_comm _ (w (u 1 / u 3))]
      exact mul_le_mul_left hh _
    rw [e, ← hw1, ← map_mul]
    exact (w.map_sub _ _).trans (max_le_max le_rfl h_step_1806)
  have h1 : w (u 3) ^ 4 *
      w (((u 0 + u 1) / u 3 * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤
      max (max (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u)
        ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5))
        (aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u ^ 2) * w (u 0) ^ 4 := by
    rw [map_pow]
    exact aux_le_lem_10300 ha0 hc0 h_step_35558 aux_sym_9897 (le_of_lt (hw1 ▸ hb1)) (le_of_lt h_step_52102) h_step_14828 h_step_40709 H23 aux_sym_9532 aux_sym_10340
      aux_sym_5944 hjs (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_right _ _) (pow_le_pow_left' aux_sym_799 2)
  set M := max (max (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u)
        ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5))
        (aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u ^ 2) with hM
  have hM1 : aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u ≤ M := le_max_of_le_left (le_max_left _ _)
  have h_step_26855 : (w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5 ≤ M :=
    le_max_of_le_left (le_max_right _ _)
  have hba : w (u 0 + u 1) ≤ w (u 0) := le_of_lt (hw1 ▸ hb1)
  have hbc : w (u 0 + u 1) ≤ w (u 3) := le_of_lt h_step_52102
  have h2' : w (u 3) ^ 4 * w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    have h_step_23455 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (aux_sym_8036 1)) (aux_sym_8036 3)
    have hq : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2
        ((Valuation.ne_zero_iff w).2 h_step_23455)))]
      exact hfr.bound _
    refine aux_le_lem_3187 ha0 hc0 h_step_35558 aux_sym_9897 hba hbc h_step_14828 h_step_40709 H23 aux_sym_9532 aux_sym_10340 aux_sym_5944 hM1 h_step_26855 ?_
    rw [map_mul, map_pow, h_step_19562]
    exact (mul_le_mul_left hq _).trans (one_mul _).le
  have h3 : w (u 3) ^ 4 * w (q ((u 0 + u 1) / u 3) * aux_sym_165 D (-u 1 / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine aux_le_lem_5773 ha0 hc0 h_step_35558 aux_sym_9897 hba hbc aux_sym_9532 aux_sym_5944 h_step_26855 ?_
    rw [map_mul, map_pow, hom, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    calc w (u 3) ^ 2 * w (q ((u 0 + u 1) / u 3)) ≤ w (u 3) ^ 2 * w ((u 0 + u 1) / u 3) ^ 2 :=
          mul_le_mul_right (hfr.bound _) _
      _ = w (u 0 + u 1) ^ 2 := by rw [hwb, ← mul_pow, mul_div_cancel₀ _ hc0]
  have h4 : w (u 3) ^ 4 * w ((u 0 + u 1) / u 3 * aux_sym_165 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine aux_le_lem_4801 ha0 hc0 h_step_35558 hba hbc H23 aux_sym_9532 hM1 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, h_step_19562, hwb, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have h5 : w (u 3) ^ 4 * w (u 0 / u 3 * aux_sym_165 D (-u 1 / u 3) * aux_sym_165 D (u 0 / u 1)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine aux_le_lem_9481 ha0 hc0 h_step_35558 aux_sym_9897 h_step_40709 H23 aux_sym_9532 aux_sym_8671 aux_sym_5944 hM1 h_step_26855 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, map_div₀, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have hX :=
    le_of_valuation_lem_408 w (le_of_valuation_lem_408 w (le_of_valuation_lem_408 w (le_of_valuation_lem_408 w h1 h2') h3) h4) h5
  have h_step_39427 : M ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    rcases max_choice (max (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u)
        ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5))
        (aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u ^ 2) with h | h <;> rw [hM, h]
    · rcases max_choice (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u)
        ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) with h' | h' <;>
        rw [h']
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)
  unfold aux_sym_344
  simp only [map_div₀, map_mul, map_pow, Fin.prod_univ_four, hw1, aux_sym_5848, div_self hc0, one_pow,
    div_one]
  exact le_trans (pow_le_pow_left' (aux_le_lem_594 ha0 hX) 7) h_step_39427

theorem eq_zero_of_valuation_lem_40 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [zero_mul, mul_zero, map_zero, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem le_of_valuation_lem_178 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [one_mul, mul_one, map_one, Nat.cast_ofNat] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem le_of_valuation_lem_118 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, eq_zero_of_valuation_lem_40 w δ hap] at h
  simp only [Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (le_of_valuation_lem_178 w δ hap)

theorem le_of_valuation_derivation_lem_121 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) (c z : F)
    (hc : c ≠ 0) (hz : z ≠ 0) (h_step_3241 : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (aux_sym_4775 D δ c z) ≤ w (aux_sym_165 D z) := by
  have e : aux_sym_4775 D δ c z = δ c / (2 * c) * aux_sym_165 D z := by
    unfold aux_sym_4775 aux_sym_5167.AuxNs3564.symbol aux_sym_165
    rw [h_step_3241]
    field_simp
    ring
  rw [e, map_mul, map_div₀, map_mul, hwc, mul_one]
  have hpos : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  calc w (δ c) / w 2 * w (aux_sym_165 D z) ≤ 1 * w (aux_sym_165 D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 hδ) le_rfl
    _ = w (aux_sym_165 D z) := one_mul _

theorem le_of_valuation_derivation_lem_128 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y z : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (aux_sym_4775 D δ (x * y) z - aux_sym_4775 D δ x z - aux_sym_4775 D δ y z) ≤ w (aux_sym_165 D z) := by
  have e : aux_sym_4775 D δ (x * y) z - aux_sym_4775 D δ x z - aux_sym_4775 D δ y z =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) * aux_sym_165 D z := by
    unfold aux_sym_4775 aux_sym_5167.AuxNs3564.symbol aux_sym_165
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hb := hap.mul x y
  rw [Nat.cast_ofNat] at hb
  have hpos : 0 < w (2 * (x * y)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero h2 (mul_ne_zero hx hy)))
  rw [e, map_mul, map_div₀]
  calc _ ≤ 1 * w (aux_sym_165 D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 (by rw [map_mul, map_mul]; exact hb)) le_rfl
    _ = w (aux_sym_165 D z) := one_mul _

theorem eq_of_derivation_lem_435 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) : aux_sym_4775 D δ x y = -aux_sym_4775 D δ y x := by
  unfold aux_sym_4775 aux_sym_5167.AuxNs3564.symbol
  rw [mul_comm y x]
  ring

theorem eq_zero_of_derivation_lem_97 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : F) : aux_sym_4775 D δ x x = 0 := by
  unfold aux_sym_4775 aux_sym_5167.AuxNs3564.symbol
  simp

theorem eq_of_derivation_lem_236 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_85 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x * y) = aux_sym_165 D x + aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem le_of_valuation_lem_4 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (m : Γ)
    (h : w (x - y) ≤ m) : w x ≤ max (w y) m := by
  have e : x = y + (x - y) := by ring
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl h)

theorem le_of_valuation_derivation_lem_216 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ (-1 * g) (-1 * h) - aux_sym_4775 D δ g h) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hY : -1 * h ≠ 0 := mul_ne_zero hn1 hh
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have hδ1 := le_of_valuation_lem_118 w δ hap
  have ho : w (aux_sym_165 D (-1 * h)) = w (aux_sym_165 D h) := by rw [neg_one_mul, eq_of_derivation_lem_236]
  have d1 := le_of_valuation_derivation_lem_128 D w δ hap h2 (-1) g (-1 * h) hn1 hg hY
  have c1 := le_of_valuation_derivation_lem_121 D w δ h2 (-1) (-1 * h) hn1 hY hD1 hw1 hδ1
  have d2 := le_of_valuation_derivation_lem_128 D w δ hap h2 (-1) h g hn1 hh hg
  have c2 := le_of_valuation_derivation_lem_121 D w δ h2 (-1) g hn1 hg hD1 hw1 hδ1
  have a1 := eq_of_derivation_lem_435 D δ g (-1 * h)
  have a2 := eq_of_derivation_lem_435 D δ h g
  rw [ho] at d1 c1
  have e : aux_sym_4775 D δ (-1 * g) (-1 * h) - aux_sym_4775 D δ g h =
      (aux_sym_4775 D δ (-1 * g) (-1 * h) - aux_sym_4775 D δ (-1) (-1 * h) - aux_sym_4775 D δ g (-1 * h)) +
        aux_sym_4775 D δ (-1) (-1 * h) - (aux_sym_4775 D δ (-1 * h) g - aux_sym_4775 D δ (-1) g - aux_sym_4775 D δ h g) -
        aux_sym_4775 D δ (-1) g := by
    linear_combination a1 - a2
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact d1.trans (le_max_right _ _)
  · exact c1.trans (le_max_right _ _)
  · exact d2.trans (le_max_left _ _)
  · exact c2.trans (le_max_left _ _)

theorem le_of_valuation_derivation_lem_161 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ (-1 * g⁻¹) (h * g⁻¹) + aux_sym_4775 D δ g h) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hgi : g⁻¹ ≠ 0 := inv_ne_zero hg
  have hW : h * g⁻¹ ≠ 0 := mul_ne_zero hh hgi
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have h_step_6783 : w (1 : F) = 1 := map_one w
  have h_step_41157 : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
    have := eq_of_derivation_lem_85 D g g⁻¹ hg hgi
    rw [mul_inv_cancel₀ hg] at this
    have h0 : aux_sym_165 D (1 : F) = 0 := by unfold aux_sym_165; simp
    linear_combination -this + h0
  have h_step_53327 : w (aux_sym_165 D g⁻¹) = w (aux_sym_165 D g) := by rw [h_step_41157, Valuation.map_neg]
  have h_step_6447 : w (aux_sym_165 D (h * g⁻¹)) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)) := by
    rw [eq_of_derivation_lem_85 D h g⁻¹ hh hgi, h_step_41157, ← sub_eq_add_neg, max_comm]
    exact Valuation.map_sub w _ _
  have A1 := le_of_valuation_derivation_lem_128 D w δ hap h2 (-1) g⁻¹ (h * g⁻¹) hn1 hgi hW
  have aux_sym_10729 := le_of_valuation_derivation_lem_121 D w δ h2 (-1) (h * g⁻¹) hn1 hW hD1 hw1
    (le_of_valuation_lem_118 w δ hap)
  have A2 := le_of_valuation_derivation_lem_128 D w δ hap h2 h g⁻¹ g⁻¹ hh hgi hgi
  have aux_sym_8971 := le_of_valuation_derivation_lem_128 D w δ hap h2 g⁻¹ g h hgi hg hh
  have aux_sym_1455 := le_of_valuation_derivation_lem_121 D w δ h2 1 h one_ne_zero hh (Derivation.map_one_eq_zero D) h_step_6783
    (le_of_valuation_lem_178 w δ hap)
  have s1 := eq_of_derivation_lem_435 D δ g⁻¹ (h * g⁻¹)
  have s2 := eq_of_derivation_lem_435 D δ h g⁻¹
  have aux_sym_7098 := eq_zero_of_derivation_lem_97 D δ g⁻¹
  have aux_sym_9858 : aux_sym_4775 D δ (g⁻¹ * g) h = aux_sym_4775 D δ 1 h := by rw [inv_mul_cancel₀ hg]
  rw [h_step_53327] at A2
  have e : aux_sym_4775 D δ (-1 * g⁻¹) (h * g⁻¹) + aux_sym_4775 D δ g h =
      (aux_sym_4775 D δ (-1 * g⁻¹) (h * g⁻¹) - aux_sym_4775 D δ (-1) (h * g⁻¹) - aux_sym_4775 D δ g⁻¹ (h * g⁻¹)) +
        aux_sym_4775 D δ (-1) (h * g⁻¹) - (aux_sym_4775 D δ (h * g⁻¹) g⁻¹ - aux_sym_4775 D δ h g⁻¹ - aux_sym_4775 D δ g⁻¹ g⁻¹) +
        aux_sym_4775 D δ 1 h - (aux_sym_4775 D δ (g⁻¹ * g) h - aux_sym_4775 D δ g⁻¹ h - aux_sym_4775 D δ g h) := by
    linear_combination s1 - s2 - aux_sym_7098 + aux_sym_9858
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_
  · exact A1.trans h_step_6447
  · exact aux_sym_10729.trans h_step_6447
  · exact A2.trans (le_max_left _ _)
  · exact aux_sym_1455.trans (le_max_right _ _)
  · exact aux_sym_8971.trans (le_max_right _ _)

theorem le_of_valuation_derivation_lem_420 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : AuxStruct248 w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (m : Γ) (hj : w (aux_sym_4775 D δ g h) ≤ m) (hgm : w (aux_sym_165 D g) ≤ m)
    (h_step_47644 : w (aux_sym_165 D h) ≤ m) : w (aux_sym_198 D δ q g h) ≤ m ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx)))).2
      (hfr.bound x)
  have hsq : ∀ x : F, w x ≤ m → w (x ^ 2) ≤ m ^ 2 := fun x hx => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 2
  unfold aux_sym_198
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact hsq _ hj
  · rw [map_mul]
    exact (mul_le_mul' (hq g hg) (hsq _ h_step_47644)).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' (hq h hh) (hsq _ hgm)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hgm h_step_47644

theorem le_of_valuation_sum_lem_2 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : ∑ i, v i = 0) (h0 : w (v 0) = aux_sym_4 w v)
    (hn : ¬ (w (v 0 + v 1) < w (v 1) ∧ w (v 0 + v 1) < w (v 3))) :
    max (w (v 2)) (w (v 3)) ≤ w (v 0 + v 1) := by
  have hle : ∀ k, w (v k) ≤ w (v 0) := fun k => h0 ▸ aux_sym_896 w v k
  have e : v 0 + v 1 = -(v 2 + v 3) := by
    rw [Fin.sum_univ_four] at hsum
    linear_combination hsum
  rcases lt_or_eq_of_le (hle 1) with h1 | h1
  · rw [Valuation.map_add_eq_of_lt_left w h1]
    exact max_le (hle 2) (hle 3)
  · by_cases hb : w (v 0 + v 1) < w (v 1)
    · have h3 : w (v 3) ≤ w (v 0 + v 1) := le_of_not_gt fun h => hn ⟨hb, h⟩
      rcases le_or_gt (w (v 2)) (w (v 3)) with h23 | h23
      · exact max_le (h23.trans h3) h3
      · rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w h23]
        exact max_le le_rfl h23.le
    · have hb' : w (v 1) ≤ w (v 0 + v 1) := le_of_not_gt hb
      exact max_le ((hle 2).trans (h1.symm.le.trans hb')) ((hle 3).trans (h1.symm.le.trans hb'))

theorem aux_le_lem_4400 (p c e n : Γ) (hpe : p ≤ e) (hpn : p ≤ n) (hc : c ≤ 1) :
    p ^ 2 * c ^ 2 ≤ e * n := by
  calc p ^ 2 * c ^ 2 ≤ p ^ 2 * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hc)
    _ = p * p := by rw [mul_one, sq]
    _ ≤ e * n := mul_le_mul' hpe hpn

theorem aux_le_lem_1930 (p c e s b : Γ) (hs : s ≠ 0) (hp : p ≤ e) (hc : c ≤ s) (hb : s ≤ b) :
    p ^ 2 * c ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
  rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hs))]
  calc p ^ 2 * c ^ 2 * s ^ 5 ≤ e ^ 2 * s ^ 2 * s ^ 5 :=
        mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le hp 2)
          (pow_le_pow_left₀ zero_le hc 2)) le_rfl
    _ = s ^ 7 * e ^ 2 := by rw [mul_assoc, ← pow_add, mul_comm]
    _ ≤ b ^ 7 * e ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le hb 7) le_rfl

theorem aux_le_lem_10114 (X A B C J : Γ) (h : X ≤ max (max A B) (J ^ 2)) :
    X ^ 7 ≤ max (max (A ^ 7) (B ^ 7)) (max C (J ^ 14)) := by
  rcases le_max_iff.1 h with h | h
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left₀ zero_le h 7))
    · exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left₀ zero_le h 7))
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
    exact pow_le_pow_left₀ zero_le h 7


theorem aux_le_lem_8193 : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => ∀ i, aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_2 D w u →
    (∀ j, ¬ aux_sym_7087 D w (aux_sym_7863 j u)) → w (u 0) = aux_sym_4 w u →
    aux_sym_344 w u (aux_sym_260 D δ q u / u 0) ≤ aux_sym_5278 D w δ (aux_sym_7863 i u) := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q _ hap hfr i hi hnn h0
  have h_step_15702 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e, _root_.map_ne_zero]
    exact two_ne_zero
  have aux_sym_8036 := hu.ne
  have h_step_44196 : u 0 ≠ 0 := aux_sym_8036 0
  have aux_sym_3145 : u 1 ≠ 0 := aux_sym_8036 1
  have h_step_12017 : u 3 ≠ 0 := aux_sym_8036 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (aux_sym_8036 1)) (aux_sym_8036 3)
  have h_step_269 : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (aux_sym_8036 2)) (aux_sym_8036 3)
  have hom1 : aux_sym_165 D (-u 1 / u 3) = aux_sym_165 D (u 1 / u 3) := by rw [neg_div, eq_of_derivation_lem_236]
  have hom2 : aux_sym_165 D (-u 2 / u 3) = aux_sym_165 D (u 2 / u 3) := by rw [neg_div, eq_of_derivation_lem_236]
  have hpp : ∀ a b, pp D w u a b = w (u a * u b * aux_sym_165 D (u a / u b) ^ 7 / u 0 ^ 2) := by
    intro a b
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [← h0, map_div₀, map_pow]
  have h_step_21028 : ∀ a b, pp D w u a b ≤ aux_sym_2 D w u := by
    intro a b
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((a, b) : Fin 4 × Fin 4))
  have h_step_38320 : ∏ k, u k = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have hsplit : ∀ (x : F) (a b c : Fin 4), ∏ k, u k = u 0 * u a * u b * u c →
      w ((∏ k, u k) ^ 2 * (x ^ 2 / u 0) ^ 7 / u 0) =
        w (u a * u b * x ^ 7 / u 0 ^ 2) ^ 2 * w (u c / u 0) ^ 2 := by
    intro x a b c hp
    rw [hp, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have hc1 : ∀ c, w (u c / u 0) ≤ 1 := by
    intro c
    rw [map_div₀, h0]
    exact (div_le_one₀ (zero_lt_iff.2 (h0 ▸ (Valuation.ne_zero_iff w).2 h_step_44196))).2 (aux_sym_896 w u c)
  have hX : ∀ y : F, w (aux_sym_260 D δ q u) ≤ w y →
      w ((∏ k, u k) ^ 2 * (aux_sym_260 D δ q u / u 0) ^ 7 / u 0) ≤
        w ((∏ k, u k) ^ 2 * (y / u 0) ^ 7 / u 0) := by
    intro y hy
    simp only [map_mul, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (div_le_div_of_nonneg_right hy zero_le) 7)) zero_le
  have aux_sym_10642 : aux_sym_7863 i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have aux_sym_4750 : aux_sym_9970 D (aux_sym_7863 i u) := aux_lem_9629 D u hu (Equiv.swap 1 i.succ)
  have h_step_33297 : aux_sym_4 w (aux_sym_7863 i u) = aux_sym_4 w u := aux_sym_7268 w u (Equiv.swap 1 i.succ)
  have h_step_46342 : aux_sym_2 D w (aux_sym_7863 i u) = aux_sym_2 D w u := eq_of_valuation_derivation_lem_301 D w u (Equiv.swap 1 i.succ)
  have h_step_6576 : ∏ k, aux_sym_7863 i u k = ∏ k, u k := by
    simp only [aux_sym_7863, Function.comp_apply]
    exact Equiv.prod_comp _ u
  have hjs : aux_sym_6248 D w δ (aux_sym_7863 i u) = aux_sym_7353 D w δ (aux_sym_7863 i u) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    rw [if_neg (hnn i), if_pos (by rw [aux_sym_10642, h_step_33297, h0])]
  have hbe := le_of_valuation_sum_lem_2 w (aux_sym_7863 i u) aux_sym_4750.eq (by rw [aux_sym_10642, h_step_33297, h0])
    (fun hb => hnn i ⟨hi.trans_eq h_step_46342.symm, hb⟩)
  have hsne : aux_sym_43 w (aux_sym_7863 i u) ≠ 0 := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    refine div_ne_zero (ne_of_gt (lt_min ?_ ?_)) ?_
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (aux_sym_4750.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (aux_sym_4750.ne 2)))
    · rw [h_step_33297, ← h0]
      exact (Valuation.ne_zero_iff w).2 h_step_44196
  have aux_sym_8090 : aux_sym_43 w (aux_sym_7863 i u) ≤ w (aux_sym_7863 i u 0 + aux_sym_7863 i u 1) / aux_sym_4 w (aux_sym_7863 i u) := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans hbe) zero_le
  have hcs : ∀ c : Fin 4, w (u c) ≤ max (w (aux_sym_7863 i u 2)) (w (aux_sym_7863 i u 3)) →
      w (u c / u 0) ≤ aux_sym_43 w (aux_sym_7863 i u) := by
    intro c hc
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [map_div₀, h0, ← h_step_33297]
    refine div_le_div_of_nonneg_right (le_min ?_ hc) zero_le
    rw [aux_sym_10642]
    exact le_max_of_le_left ((aux_sym_896 w u c).trans h0.symm.le)
  have hjk : aux_sym_7353 D w δ (aux_sym_7863 i u) ^ 2 = w ((∏ k, u k) ^ 2 *
      (aux_sym_4775 D δ (aux_sym_7863 i u 1 / aux_sym_7863 i u 3) (aux_sym_7863 i u 2 / aux_sym_7863 i u 3) ^ 2 / u 0) ^ 7 / u 0) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_7353
    rw [h_step_6576, h_step_33297, ← h0, ← map_pow, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have h_step_49023 : w (aux_sym_4775 D δ (-u 1 / u 3) (-u 2 / u 3)) ≤
        max (w (aux_sym_4775 D δ (aux_sym_7863 i u 1 / aux_sym_7863 i u 3) (aux_sym_7863 i u 2 / aux_sym_7863 i u 3)))
          (max (w (aux_sym_165 D (-u 1 / u 3))) (w (aux_sym_165 D (-u 2 / u 3)))) ∧
      w ((∏ k, u k) ^ 2 * (aux_sym_165 D (-u 1 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (aux_sym_2 D w u * aux_sym_6 D w (aux_sym_7863 i u))
          ((w (aux_sym_7863 i u 0 + aux_sym_7863 i u 1) / aux_sym_4 w (aux_sym_7863 i u)) ^ 7 * aux_sym_2 D w u ^ 2 /
            aux_sym_43 w (aux_sym_7863 i u) ^ 5) ∧
      w ((∏ k, u k) ^ 2 * (aux_sym_165 D (-u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (aux_sym_2 D w u * aux_sym_6 D w (aux_sym_7863 i u))
          ((w (aux_sym_7863 i u 0 + aux_sym_7863 i u 1) / aux_sym_4 w (aux_sym_7863 i u)) ^ 7 * aux_sym_2 D w u ^ 2 /
            aux_sym_43 w (aux_sym_7863 i u) ^ 5) := by
    have aux_sym_9572 := hsplit (aux_sym_165 D (-u 1 / u 3)) 1 3 2 (by rw [h_step_38320]; ring)
    have aux_sym_10464 := hsplit (aux_sym_165 D (-u 2 / u 3)) 2 3 1 (by rw [h_step_38320]; ring)
    have aux_sym_1386 : w (u 1 * u 3 * aux_sym_165 D (-u 1 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 1 3 := by
      rw [hom1, hpp]
    have aux_sym_5010 : w (u 2 * u 3 * aux_sym_165 D (-u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      rw [hom2, hpp]
    rw [aux_sym_1386] at aux_sym_9572
    rw [aux_sym_5010] at aux_sym_10464
    rw [aux_sym_9572, aux_sym_10464]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have c1 : aux_sym_7863 0 u 1 = u 1 := rfl
      have c2 : aux_sym_7863 0 u 2 = u 2 := rfl
      have aux_sym_10146 : aux_sym_7863 0 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, aux_sym_10146, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring]
        apply le_of_valuation_lem_4
        rw [Valuation.map_sub_swap]
        exact le_of_valuation_derivation_lem_216 D w δ hap h_step_15702 _ _ hg h_step_269
      · refine le_max_of_le_right (aux_le_lem_1930 _ _ _ _ _ hsne (h_step_21028 1 3) (hcs 2 ?_) aux_sym_8090)
        rw [c2, aux_sym_10146]
        exact le_max_left _ _
      · refine le_max_of_le_left (aux_le_lem_4400 _ _ _ _ (h_step_21028 2 3) ?_ (hc1 1))
        unfold aux_sym_5167.aux_sym_6426.aux_sym_6
        rw [aux_eq_lem_15778]
        exact le_max_right _ _
    · have c1 : aux_sym_7863 1 u 1 = u 2 := rfl
      have c2 : aux_sym_7863 1 u 2 = u 1 := rfl
      have aux_sym_10146 : aux_sym_7863 1 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, aux_sym_10146, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring,
          eq_of_derivation_lem_435 D δ (-1 * (-u 2 / u 3)), Valuation.map_neg]
        apply le_of_valuation_lem_4
        rw [Valuation.map_sub_swap]
        exact le_of_valuation_derivation_lem_216 D w δ hap h_step_15702 _ _ hg h_step_269
      · refine le_max_of_le_left (aux_le_lem_4400 _ _ _ _ (h_step_21028 1 3) ?_ (hc1 2))
        unfold aux_sym_5167.aux_sym_6426.aux_sym_6
        exact le_max_of_le_right (le_of_eq (eq_of_valuation_derivation_lem_78 D w u (Equiv.swap 1 (Fin.succ 1)) 2 3).symm)
      · refine le_max_of_le_right (aux_le_lem_1930 _ _ _ _ _ hsne (h_step_21028 2 3) (hcs 1 ?_) aux_sym_8090)
        rw [c2, aux_sym_10146]
        exact le_max_left _ _
    · have c1 : aux_sym_7863 2 u 1 = u 3 := rfl
      have c2 : aux_sym_7863 2 u 2 = u 2 := rfl
      have aux_sym_10146 : aux_sym_7863 2 u 3 = u 1 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, aux_sym_10146, show u 3 / u 1 = -1 * (-u 1 / u 3)⁻¹ by field_simp,
          show u 2 / u 1 = (-u 2 / u 3) * (-u 1 / u 3)⁻¹ by field_simp,
          ← Valuation.map_neg w (aux_sym_4775 D δ (-1 * (-u 1 / u 3)⁻¹) _)]
        apply le_of_valuation_lem_4
        rw [sub_neg_eq_add, add_comm]
        exact le_of_valuation_derivation_lem_161 D w δ hap h_step_15702 _ _ hg h_step_269
      · refine le_max_of_le_right (aux_le_lem_1930 _ _ _ _ _ hsne (h_step_21028 1 3) (hcs 2 ?_) aux_sym_8090)
        rw [c2, aux_sym_10146]
        exact le_max_left _ _
      · refine le_max_of_le_right (aux_le_lem_1930 _ _ _ _ _ hsne (h_step_21028 2 3) (hcs 1 ?_) aux_sym_8090)
        rw [c2, aux_sym_10146]
        exact le_max_right _ _
  obtain ⟨h_step_34372, aux_sym_9572, aux_sym_10464⟩ := h_step_49023
  have hm := le_of_valuation_derivation_lem_420 D w δ q hfr _ _ hg h_step_269 _ h_step_34372
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  have h_step_28323 : aux_sym_260 D δ q u = aux_sym_198 D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  rw [← h_step_28323] at hm
  have h_step_42629 : w ((∏ k, u k) ^ 2 * (aux_sym_260 D δ q u / u 0) ^ 7 / u 0) ≤
      max (max (aux_sym_2 D w u * aux_sym_6 D w (aux_sym_7863 i u))
        ((w (aux_sym_7863 i u 0 + aux_sym_7863 i u 1) / aux_sym_4 w (aux_sym_7863 i u)) ^ 7 * aux_sym_2 D w u ^ 2 /
          aux_sym_43 w (aux_sym_7863 i u) ^ 5)) (aux_sym_7353 D w δ (aux_sym_7863 i u) ^ 2) := by
    rcases max_choice (w (aux_sym_4775 D δ (aux_sym_7863 i u 1 / aux_sym_7863 i u 3) (aux_sym_7863 i u 2 / aux_sym_7863 i u 3)))
      (max (w (aux_sym_165 D (-u 1 / u 3))) (w (aux_sym_165 D (-u 2 / u 3)))) with hc | hc
    · rw [hc, ← map_pow] at hm
      exact le_max_of_le_right ((hX _ hm).trans hjk.symm.le)
    · rw [hc] at hm
      rcases max_choice (w (aux_sym_165 D (-u 1 / u 3))) (w (aux_sym_165 D (-u 2 / u 3))) with hc' | hc'
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans aux_sym_9572)
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans aux_sym_10464)
  unfold aux_sym_5167.aux_sym_6426.aux_sym_344 aux_sym_5167.aux_sym_6426.aux_sym_5278
  rw [h_step_46342, hjs]
  exact aux_le_lem_10114 _ _ _ _ _ h_step_42629

theorem eq_of_derivation_lem_664 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g * h) = aux_sym_165 D g + aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_751 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_zero_of_derivation_sum_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (aux_sym_8036 : ∀ i, u i ≠ 0) :
    u 0 * aux_sym_165 D (u 0 / u 3) + u 1 * aux_sym_165 D (u 1 / u 3) + u 2 * aux_sym_165 D (u 2 / u 3) = 0 := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have h3 := aux_sym_8036 3
  have e : ∀ k, u k * aux_sym_165 D (u k / u 3) = D (u k) - u k * D (u 3) / u 3 := by
    intro k
    have hk := aux_sym_8036 k
    unfold aux_sym_165
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [e, e, e]
  field_simp
  linear_combination u 3 * hD - D (u 3) * h4

theorem eq_of_derivation_lem_94 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_4775 D δ g h = δ g / (2 * g) * aux_sym_165 D h - δ h / (2 * h) * aux_sym_165 D g := by
  unfold aux_sym_4775 symbol aux_sym_165
  field_simp

theorem eq_zero_of_valuation_lem_20 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  rw [Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem le_of_valuation_lem_123 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h)) ≤ 1 := by
  have e : δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h) =
      (δ (g * h) - g * δ h - h * δ g) / (2 * g * h) := by
    field_simp
    ring
  have hp : 0 < w (2 * g * h) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, hh, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul, map_mul, mul_assoc]
  simpa using hap.mul g h

theorem le_of_valuation_lem_448 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ (-g) / (2 * -g) - δ g / (2 * g)) ≤ 1 := by
  have e : δ (-g) / (2 * -g) - δ g / (2 * g) = (δ (g + -g) - δ g - δ (-g)) / (2 * g) := by
    rw [add_neg_cancel, eq_zero_of_valuation_lem_20 w δ hap]
    field_simp
    ring
  have hp : 0 < w (2 * g) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul]
  simpa using hap.add g (-g)

theorem le_of_valuation_lem_338 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) : w (δ 1 / (2 * 1)) ≤ 1 := by
  have e : δ 1 / (2 * 1) = -(δ (1 * 1) - 1 * δ 1 - 1 * δ 1) / 2 := by
    field_simp
    ring
  have hp : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [e, map_div₀, div_le_one₀ hp, Valuation.map_neg]
  simpa using hap.mul 1 1

theorem le_of_valuation_lem_416 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) ≤ 1 := by
  have h1 := le_of_valuation_lem_123 w δ hap h2 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h1
  have e : δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g) =
      δ 1 / (2 * 1) - (δ 1 / (2 * 1) - δ g / (2 * g) - δ g⁻¹ / (2 * g⁻¹)) := by ring
  rw [e]
  exact Valuation.map_sub_le w (le_of_valuation_lem_338 w δ hap h2) h1

theorem le_of_valuation_lem_462 {F : Type} [Field F] (w : Valuation F Γ) {e x : F} (he : w e ≤ 1) :
    w (e * x) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_left' he

theorem le_of_valuation_derivation_lem_196 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ (-g) (-h) - aux_sym_4775 D δ g h) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)) := by
  rw [eq_of_derivation_lem_94 D δ (neg_ne_zero.2 hg) (neg_ne_zero.2 hh), eq_of_derivation_lem_94 D δ hg hh,
    eq_of_derivation_lem_751, eq_of_derivation_lem_751]
  have e : δ (-g) / (2 * -g) * aux_sym_165 D h - δ (-h) / (2 * -h) * aux_sym_165 D g -
      (δ g / (2 * g) * aux_sym_165 D h - δ h / (2 * h) * aux_sym_165 D g) =
      (δ (-g) / (2 * -g) - δ g / (2 * g)) * aux_sym_165 D h -
        (δ (-h) / (2 * -h) - δ h / (2 * h)) * aux_sym_165 D g := by ring
  rw [e, max_comm]
  exact Valuation.map_sub_le w
    ((le_of_valuation_lem_462 w (le_of_valuation_lem_448 w δ hap h2 hg)).trans (le_max_left _ _))
    ((le_of_valuation_lem_462 w (le_of_valuation_lem_448 w δ hap h2 hh)).trans (le_max_right _ _))

theorem le_of_valuation_derivation_lem_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ g⁻¹ (h / g) + aux_sym_4775 D δ g h) ≤ max (w (aux_sym_165 D (h / g))) (w (aux_sym_165 D g)) := by
  have h_step_6791 : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
    unfold aux_sym_165
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have h_step_38745 : aux_sym_165 D (h / g) = aux_sym_165 D h - aux_sym_165 D g := by
    rw [div_eq_mul_inv, eq_of_derivation_lem_664 D hh (inv_ne_zero hg), h_step_6791]
    ring
  have key : aux_sym_4775 D δ g⁻¹ (h / g) + aux_sym_4775 D δ g h =
      (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) * aux_sym_165 D (h / g) +
        ((δ (h * g⁻¹) / (2 * (h * g⁻¹)) - δ h / (2 * h) - δ g⁻¹ / (2 * g⁻¹)) +
          (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g))) * aux_sym_165 D g := by
    rw [eq_of_derivation_lem_94 D δ (inv_ne_zero hg) (div_ne_zero hh hg), eq_of_derivation_lem_94 D δ hg hh,
      h_step_6791, h_step_38745, ← div_eq_mul_inv]
    ring_nf
  rw [key]
  have hi := le_of_valuation_lem_416 w δ hap h2 hg
  exact Valuation.map_add_le w
    ((le_of_valuation_lem_462 w hi).trans (le_max_left _ _))
    ((le_of_valuation_lem_462 w (Valuation.map_add_le w
      (le_of_valuation_lem_123 w δ hap h2 hh (inv_ne_zero hg)) hi)).trans (le_max_right _ _))

theorem eq_of_valuation_derivation_lem_120 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = aux_sym_4 w u) (i j : Fin 4) :
    pp D w u i j = w (u i / u 3 * (u j / u 3) * aux_sym_165 D (u i / u j) ^ 7) := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [← h3, ← map_pow, ← map_div₀]
  congr 1
  have := aux_sym_8036 3
  field_simp

theorem le_of_valuation_derivation_lem_75 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j ≤ aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem le_of_valuation_lem_333 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (hx : w (c * x ^ 7) ≤ M) (hy : w (c * y ^ 7) ≤ M) : w (c * (x + y) ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hx hy ⊢
  rcases le_total (w x) (w y) with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le h le_rfl)) 7)).trans hy
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le le_rfl h)) 7)).trans hx

theorem le_of_valuation_lem_221 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (h : w x ≤ w y) (hy : w (c * y ^ 7) ≤ M) : w (c * x ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hy ⊢
  exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hy

theorem le_of_valuation_lem_104 {F : Type} [Field F] (w : Valuation F Γ) (k a b x y : F) (s e M : Γ)
    (hk : w k ≤ 1) (ha : w a ≤ s) (hb : w b ≤ s) (hx : w x ≤ e) (hy : w y ≤ e)
    (hM : (s * e) ^ 2 ≤ M) : w (k * (a * x) * (b * y)) ≤ M := by
  rw [map_mul, map_mul, map_mul, map_mul]
  refine le_trans ?_ hM
  rw [sq]
  calc w k * (w a * w x) * (w b * w y) ≤ 1 * (s * e) * (s * e) :=
        mul_le_mul' (mul_le_mul' hk (mul_le_mul' ha hx)) (mul_le_mul' hb hy)
    _ = s * e * (s * e) := by rw [one_mul]

theorem le_of_valuation_derivation_lem_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (hfr : AuxStruct248 w δ q) (h2 : w (u 2) = aux_sym_4 w u) (h3 : w (u 3) = aux_sym_4 w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * aux_sym_2 D w u) ^ 2 ≤ M)
    (h5 : pp D w u 1 3 * pp D w u 0 1 ≤ M) (aux_sym_10106 : pp D w u 1 3 * pp D w u 2 3 ≤ M)
    (aux_sym_5952 : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * aux_sym_4775 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ^ 7) ≤ M) :
    aux_sym_344 w u (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) ≤
      M ^ 7 := by
  have aux_sym_8036 := hu.ne
  have n0 := aux_sym_8036 0
  have n1 := aux_sym_8036 1
  have aux_sym_6544 := aux_sym_8036 2
  have aux_sym_1186 := aux_sym_8036 3
  have hN : aux_sym_4 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 aux_sym_1186
  have hY : w (u 3 / u 2) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 aux_sym_1186)), h3]
    exact aux_sym_896 w u k
  have hpp := eq_of_valuation_derivation_lem_120 D w u aux_sym_8036 h3
  have hep := le_of_valuation_derivation_lem_75 D w u
  have h_step_28323 : aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) = aux_sym_198 D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    unfold aux_sym_260
    simp [Equiv.swap_apply_of_ne_of_ne]
  have h_step_6791 : aux_sym_165 D (-u 1 / u 3) = aux_sym_165 D (u 1 / u 3) := by rw [neg_div, eq_of_derivation_lem_751]
  have h_step_6475 : aux_sym_165 D (-u 0 / u 3) = aux_sym_165 D (u 0 / u 3) := by rw [neg_div, eq_of_derivation_lem_751]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (pow_ne_zero 2 hg))),
      map_pow]
    exact hfr.bound g
  have hg1 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) aux_sym_1186
  have hg0 : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) aux_sym_1186
  have hE : u 3 * (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) =
      u 0 / u 3 * aux_sym_4775 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * aux_sym_165 D (u 0 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 3)) * (u 3 / u 2) ^ 2 +
      aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) * (u 3 / u 2) +
      aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3) * (u 3 / u 2) := by
    rw [h_step_28323]
    unfold aux_sym_198 aux_sym_9676
    rw [h_step_6791, h_step_6475]
    field_simp
    ring
  have hc : (∏ i, u i) ^ 2 * (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 3 * (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) /
        u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2)) ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  unfold aux_sym_344
  refine pow_le_pow_left' ?_ 7
  rw [hc, hE]
  have h_step_30106 : w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le (hle 0)
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * aux_sym_165 D (u i / u j) ^ 7) ≤ aux_sym_2 D w u := by
    intro i j
    rw [← hpp]
    exact hep i j
  refine le_of_valuation_lem_333 w _ _ _ M (le_of_valuation_lem_333 w _ _ _ M
    (le_of_valuation_lem_333 w _ _ _ M (le_of_valuation_lem_333 w _ _ _ M
    (le_of_valuation_lem_333 w _ _ _ M ?_ ?_) ?_) ?_) ?_) ?_
  · refine le_of_valuation_lem_221 w _ _ _ M (le_of_eq ?_) aux_sym_5952
    rw [Valuation.map_mul w (u 0 / u 3 * aux_sym_4775 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ((u 3 / u 2) ^ 2),
      map_pow, hY, one_pow, mul_one]
  · have e1 : u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * aux_sym_165 D (u 0 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
          (u 0 / u 3 * aux_sym_165 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine le_of_valuation_lem_221 w _ _ (u 0 / u 3 * aux_sym_165 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact le_of_valuation_lem_462 w (hq _ hg1)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * aux_sym_165 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact le_of_valuation_lem_104 w _ _ _ _ _ s _ M h_step_30106 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e1 : u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 *
          (u 0 / u 3 * aux_sym_165 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine le_of_valuation_lem_221 w _ _ (u 0 / u 3 * aux_sym_165 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact le_of_valuation_lem_462 w (hq _ hg0)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * aux_sym_165 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact le_of_valuation_lem_104 w _ _ _ _ _ s _ M h_step_30106 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 3)) * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 0 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact le_of_valuation_lem_104 w _ _ _ _ _ s _ M h_step_30106 hs1 hs0 (hp 0 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) * (u 3 / u 2)) ^ 7 =
        (u 3 / u 2) ^ 5 * (u 1 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 1 / u 3) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) ^ 7) := by
      field_simp
    rw [e2, map_mul, map_mul, map_pow, hY, one_pow, one_mul, ← hpp, ← hpp]
    exact h5
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3) * (u 3 / u 2)) ^ 7 =
        u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6 *
          ((u 1 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 1 / u 3) ^ 7) *
          (u 2 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 2 / u 3) ^ 7)) := by
      field_simp
    have hk : w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ≤ 1 := by
      rw [map_mul, map_mul, map_pow, hY, one_pow, mul_one]
      exact mul_le_one' (hle 0) (hle 1)
    rw [e2]
    refine (le_of_valuation_lem_462 w hk).trans ?_
    rw [map_mul, ← hpp, ← hpp]
    exact aux_sym_10106

theorem eq_of_derivation_lem_173 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  by_cases hg : g = 0
  · simp [hg, aux_sym_165]
  unfold aux_sym_165
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem eq_of_valuation_derivation_lem_165 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = aux_sym_4 w u) (h3 : w (u 3) = aux_sym_4 w u) :
    pp D w u 0 1 = w (u 0 / u 3) * w (u 1 / u 3) * w (aux_sym_165 D (u 0 / u 1)) ^ 7 ∧
    pp D w u 0 2 = w (u 0 / u 3) * w (aux_sym_165 D (u 0 / u 2)) ^ 7 ∧
    pp D w u 0 3 = w (u 0 / u 3) * w (aux_sym_165 D (u 0 / u 3)) ^ 7 ∧
    pp D w u 1 2 = w (u 1 / u 3) * w (aux_sym_165 D (u 1 / u 2)) ^ 7 ∧
    pp D w u 1 3 = w (u 1 / u 3) * w (aux_sym_165 D (u 1 / u 3)) ^ 7 ∧
    pp D w u 2 3 = w (aux_sym_165 D (u 2 / u 3)) ^ 7 := by
  have hpp := eq_of_valuation_derivation_lem_120 D w u aux_sym_8036 h3
  have hN : aux_sym_4 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (aux_sym_8036 3)
  have h_step_11716 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have h_step_32283 : w (u 3 / u 3) = 1 := by rw [div_self (aux_sym_8036 3), map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hpp, map_mul, map_mul, map_pow] <;>
    simp only [h_step_11716, h_step_32283, mul_one, one_mul]

theorem eq_of_valuation_derivation_lem_122 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], eq_of_derivation_lem_173,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem eq_zero_of_valuation_derivation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [div_self (aux_sym_8036 i)]
  simp [aux_sym_165]

theorem eq_of_valuation_derivation_lem_234 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_6 D w (aux_sym_7863 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 aux_sym_7863
  rw [eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78]
  simp [Equiv.swap_apply_of_ne_of_ne]

theorem eq_of_valuation_derivation_lem_191 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (h2 : w (u 2) = aux_sym_4 w u) (h3 : w (u 3) = aux_sym_4 w u) (h0 : w (u 0) < aux_sym_4 w u)
    (hi : aux_sym_6 D w (aux_sym_7863 1 u) < aux_sym_2 D w u) : w (u 1) = aux_sym_4 w u := by
  have aux_sym_8036 := hu.ne
  have aux_sym_1186 := aux_sym_8036 3
  have aux_sym_6544 := aux_sym_8036 2
  have hN : aux_sym_4 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 aux_sym_1186
  have h_step_25092 : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 aux_sym_1186)
  have hα : w (u 0 / u 3) < 1 := by rw [map_div₀, div_lt_one₀ h_step_25092, h3]; exact h0
  by_contra hb
  have hβ : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ h_step_25092, h3]
    exact lt_of_le_of_ne (aux_sym_896 w u 1) hb
  have h_step_20981 : 0 < aux_sym_2 D w u := lt_of_le_of_lt zero_le hi
  obtain ⟨aux_sym_3078, h_step_17267, aux_sym_1061, aux_sym_10698, h_step_11777, h_step_53994⟩ := eq_of_valuation_derivation_lem_165 D w u aux_sym_8036 h2 h3
  have hep := le_of_valuation_derivation_lem_75 D w u
  rw [eq_of_valuation_derivation_lem_234] at hi
  have h_step_32407 : pp D w u 0 2 < aux_sym_2 D w u := lt_of_le_of_lt (le_max_left _ _) hi
  have h13 : pp D w u 1 3 < aux_sym_2 D w u := lt_of_le_of_lt (le_max_right _ _) hi
  have hm : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
    intro x y hx hy
    rw [div_eq_mul_inv, eq_of_derivation_lem_664 D hx (inv_ne_zero hy), eq_of_derivation_lem_173]
    ring
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (aux_sym_8036 k) aux_sym_1186
  have aux_sym_3145 : pp D w u 0 1 < aux_sym_2 D w u := by
    have e : u 0 / u 1 = (u 0 / u 3) / (u 1 / u 3) := by field_simp
    have ho : w (aux_sym_165 D (u 0 / u 1)) ≤ max (w (aux_sym_165 D (u 0 / u 3))) (w (aux_sym_165 D (u 1 / u 3))) := by
      rw [e, hm (hX 0) (hX 1)]
      exact Valuation.map_sub w _ _
    rw [aux_sym_3078]
    rcases le_max_iff.1 ho with h | h
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (aux_sym_165 D (u 0 / u 1)) ^ 7
          ≤ w (u 1 / u 3) * (w (u 0 / u 3) * w (aux_sym_165 D (u 0 / u 3)) ^ 7) := by
            rw [mul_comm (w (u 0 / u 3)), mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 1 / u 3) * aux_sym_2 D w u := by rw [← aux_sym_1061]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < aux_sym_2 D w u := mul_lt_of_lt_one_left h_step_20981 hβ
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (aux_sym_165 D (u 0 / u 1)) ^ 7
          ≤ w (u 0 / u 3) * (w (u 1 / u 3) * w (aux_sym_165 D (u 1 / u 3)) ^ 7) := by
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 0 / u 3) * aux_sym_2 D w u := by rw [← h_step_11777]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < aux_sym_2 D w u := mul_lt_of_lt_one_left h_step_20981 hα
  have h23 : pp D w u 2 3 < aux_sym_2 D w u := by
    have hs := eq_zero_of_derivation_sum_lem_3 D u hu.eq aux_sym_8036
    have h_step_11716 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
    have e : u 2 / u 3 * aux_sym_165 D (u 2 / u 3) =
        -(u 0 / u 3 * aux_sym_165 D (u 0 / u 3) + u 1 / u 3 * aux_sym_165 D (u 1 / u 3)) := by
      field_simp
      linear_combination hs
    have ho : w (aux_sym_165 D (u 2 / u 3)) ≤
        max (w (u 0 / u 3 * aux_sym_165 D (u 0 / u 3))) (w (u 1 / u 3 * aux_sym_165 D (u 1 / u 3))) := by
      have := congrArg w e
      rw [map_mul, h_step_11716, one_mul, Valuation.map_neg] at this
      rw [this]
      exact Valuation.map_add w _ _
    rw [h_step_53994]
    rcases le_max_iff.1 ho with h | h
    · calc w (aux_sym_165 D (u 2 / u 3)) ^ 7
          ≤ w (u 0 / u 3) ^ 6 * (w (u 0 / u 3) * w (aux_sym_165 D (u 0 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 0 / u 3) ^ 6 * aux_sym_2 D w u := by rw [← aux_sym_1061]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < aux_sym_2 D w u := mul_lt_of_lt_one_left h_step_20981 (pow_lt_one₀ zero_le hα (by norm_num))
    · calc w (aux_sym_165 D (u 2 / u 3)) ^ 7
          ≤ w (u 1 / u 3) ^ 6 * (w (u 1 / u 3) * w (aux_sym_165 D (u 1 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 1 / u 3) ^ 6 * aux_sym_2 D w u := by rw [← h_step_11777]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < aux_sym_2 D w u := mul_lt_of_lt_one_left h_step_20981 (pow_lt_one₀ zero_le hβ (by norm_num))
  have h_step_12017 : pp D w u 0 3 < aux_sym_2 D w u := by
    have e : u 0 / u 3 = u 0 / u 2 * (u 2 / u 3) := by field_simp
    have ho : w (aux_sym_165 D (u 0 / u 3)) ≤ max (w (aux_sym_165 D (u 0 / u 2))) (w (aux_sym_165 D (u 2 / u 3))) := by
      rw [e, eq_of_derivation_lem_664 D (div_ne_zero (aux_sym_8036 0) (aux_sym_8036 2)) (hX 2)]
      exact Valuation.map_add w _ _
    rw [aux_sym_1061]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [h_step_17267]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h_step_32407
    · refine lt_of_le_of_lt ?_ h23
      rw [h_step_53994]
      exact (mul_le_mul' (le_of_lt hα) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have h12 : pp D w u 1 2 < aux_sym_2 D w u := by
    have e : u 1 / u 2 = u 1 / u 3 * (u 2 / u 3)⁻¹ := by field_simp
    have ho : w (aux_sym_165 D (u 1 / u 2)) ≤ max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))) := by
      rw [e, eq_of_derivation_lem_664 D (hX 1) (inv_ne_zero (hX 2)), eq_of_derivation_lem_173, ← sub_eq_add_neg]
      exact Valuation.map_sub w _ _
    rw [aux_sym_10698]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [h_step_11777]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h13
    · refine lt_of_le_of_lt ?_ h23
      rw [h_step_53994]
      exact (mul_le_mul' (le_of_lt hβ) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have aux_sym_3246 : ∀ a b, pp D w u a b < aux_sym_2 D w u := by
    have hs := eq_of_valuation_derivation_lem_122 D w u
    have hd := eq_zero_of_valuation_derivation_lem_13 D w u aux_sym_8036
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | (rw [hd]; exact h_step_20981)
      | exact aux_sym_3145 | exact h_step_32407 | exact h_step_12017 | exact h12 | exact h13 | exact h23
      | (rw [hs]; first | exact aux_sym_3145 | exact h_step_32407 | exact h_step_12017 | exact h12 | exact h13 | exact h23)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have := aux_sym_3246 c.1 c.2
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2 at this
  rw [hc] at this
  exact lt_irrefl _ this

theorem le_of_valuation_derivation_lem_279 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = aux_sym_4 w u) (h3 : w (u 3) = aux_sym_4 w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * aux_sym_2 D w u) ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * aux_sym_165 D (u 0 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * aux_sym_165 D (u 1 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * aux_sym_165 D (u 0 / u 2) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * aux_sym_165 D (u 2 / u 3) ^ 2) ^ 7)
      ≤ M := by
  have aux_sym_6544 := aux_sym_8036 2
  have aux_sym_1186 := aux_sym_8036 3
  have hN : aux_sym_4 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 aux_sym_1186
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : w (u 0 / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 aux_sym_1186)), h3]
    exact aux_sym_896 w u 0
  have hpp := eq_of_valuation_derivation_lem_120 D w u aux_sym_8036 h3
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * aux_sym_165 D (u i / u j) ^ 7) ≤ aux_sym_2 D w u := by
    intro i j
    rw [← hpp]
    exact le_of_valuation_derivation_lem_75 D w u i j
  have h_step_30106 : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * aux_sym_165 D (u 0 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact le_of_valuation_lem_104 w _ _ _ _ _ s _ M h_step_30106 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * aux_sym_165 D (u 1 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact le_of_valuation_lem_104 w _ _ _ _ _ s _ M h_step_30106 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * aux_sym_165 D (u 0 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * aux_sym_165 D (u 0 / u 2) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * aux_sym_165 D (u 0 / u 2) ^ 7)) := by
      field_simp
    rw [e]
    exact le_of_valuation_lem_104 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 0 2) (hp 0 2) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * aux_sym_165 D (u 2 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 8 *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 2 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * aux_sym_165 D (u 2 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact le_of_valuation_lem_104 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 2 3) (hp 2 3) hM

theorem le_of_valuation_lem_154 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (z : F) (j M : Γ) (hle : w (u 0 / u 3) ≤ 1)
    (hz : w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ≤ j) (hM : j ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7) ≤ M := by
  have aux_sym_1186 := aux_sym_8036 3
  have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7 =
      (u 0 / u 3) ^ 6 * (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2 := by
    field_simp
  rw [e, map_mul, map_pow, map_pow]
  calc w (u 0 / u 3) ^ 6 * w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2
      ≤ 1 * j ^ 2 := mul_le_mul' (pow_le_one₀ zero_le hle) (pow_le_pow_left' hz 2)
    _ ≤ M := by rw [one_mul]; exact hM

theorem le_of_valuation_lem_82 {F : Type} [Field F] (w : Valuation F Γ) (c a z aux_sym_7014 aux_sym_619 : F) (M : Γ)
    (h : w z ≤ max (w aux_sym_7014) (w aux_sym_619)) (h1 : w (c * (a * aux_sym_7014 ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * aux_sym_619 ^ 2) ^ 7) ≤ M) : w (c * (a * z ^ 2) ^ 7) ≤ M := by
  have hm : ∀ y, w z ≤ w y → w (c * (a * y ^ 2) ^ 7) ≤ M → w (c * (a * z ^ 2) ^ 7) ≤ M := by
    intro y hy hy'
    refine le_of_valuation_lem_221 w c _ _ M ?_ hy'
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hy 2)
  rcases le_max_iff.1 h with h' | h'
  · exact hm aux_sym_7014 h' h1
  · exact hm aux_sym_619 h' h2

theorem eq_of_valuation_derivation_lem_36 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = aux_sym_4 w u) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_7353 D w δ (u ∘ σ) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      aux_sym_4775 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ^ 7) := by
  have aux_sym_1186 := aux_sym_8036 3
  unfold aux_sym_5167.aux_sym_6426.aux_sym_7353
  rw [aux_sym_7268, ← h3, ← map_pow, ← map_div₀]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u, Fin.prod_univ_four]
  field_simp

theorem le_of_valuation_derivation_lem_223 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (x : Γ)
    (hx : x ≤ max (max (aux_sym_2 D w v * aux_sym_6 D w v)
      ((w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5)) (aux_sym_6248 D w δ v ^ 2)) :
    x ^ 7 ≤ aux_sym_5278 D w δ v := by
  refine (pow_le_pow_left' hx 7).trans ?_
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
  rcases le_total (max (aux_sym_2 D w v * aux_sym_6 D w v)
      ((w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5)) (aux_sym_6248 D w δ v ^ 2) with h | h
  · rw [max_eq_right h, ← pow_mul]
    exact le_max_of_le_right (le_max_right _ _)
  · rw [max_eq_left h]
    rcases le_total (aux_sym_2 D w v * aux_sym_6 D w v)
        ((w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5) with h' | h'
    · rw [max_eq_right h']
      exact le_max_of_le_left (le_max_right _ _)
    · rw [max_eq_left h']
      exact le_max_of_le_left (le_max_left _ _)

theorem aux_eq_lem_4482 {s e : Γ} (hs : s ≠ 0) : s ^ 7 * e ^ 2 / s ^ 5 = (s * e) ^ 2 := by
  rw [div_eq_iff (pow_ne_zero 5 hs), mul_pow, mul_right_comm (s ^ 2), ← pow_add]

theorem le_of_valuation_lem_431 {F : Type} [Field F] (w : Valuation F Γ) (c a z aux_sym_7014 aux_sym_619 aux_sym_2634 : F) (M : Γ)
    (h : w z ≤ max (w aux_sym_7014) (max (w aux_sym_619) (w aux_sym_2634))) (h1 : w (c * (a * aux_sym_7014 ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * aux_sym_619 ^ 2) ^ 7) ≤ M) (h3 : w (c * (a * aux_sym_2634 ^ 2) ^ 7) ≤ M) :
    w (c * (a * z ^ 2) ^ 7) ≤ M := by
  rcases le_max_iff.1 h with h' | h'
  · exact le_of_valuation_lem_82 w c a z aux_sym_7014 aux_sym_7014 M (le_max_of_le_left h') h1 h1
  · exact le_of_valuation_lem_82 w c a z aux_sym_619 aux_sym_2634 M h' h2 h3

theorem le_of_valuation_derivation_lem_427 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) :
    w (aux_sym_4775 D δ (-u 1 / u 3) (-u 0 / u 3)) ≤ max (w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 0 / u 3)))) := by
  have hn := le_of_valuation_derivation_lem_196 D w δ hap h2 (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
    (div_ne_zero (aux_sym_8036 0) (aux_sym_8036 3))
  rw [← neg_div, ← neg_div] at hn
  rw [← sub_add_cancel (aux_sym_4775 D δ (-u 1 / u 3) (-u 0 / u 3)) (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)),
    max_comm]
  exact Valuation.map_add w _ _ |>.trans (max_le_max hn le_rfl)

theorem le_of_valuation_derivation_lem_306 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (h_step_15702 : (2 : F) ≠ 0)
    (hi : aux_sym_6 D w u < aux_sym_2 D w u) (hnn : ¬ aux_sym_7087 D w u) (h0 : w (u 0) < aux_sym_4 w u)
    (h2 : w (u 2) = aux_sym_4 w u) (h3 : w (u 3) = aux_sym_4 w u) :
    aux_sym_344 w u (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) ≤
      aux_sym_5278 D w δ u := by
  have aux_sym_8036 := hu.ne
  have n0 := aux_sym_8036 0
  have n1 := aux_sym_8036 1
  have aux_sym_1186 := aux_sym_8036 3
  have hN : aux_sym_4 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 aux_sym_1186
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 aux_sym_1186)), h3]
    exact aux_sym_896 w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (aux_sym_8036 k) aux_sym_1186
  have hep := le_of_valuation_derivation_lem_75 D w u
  have hpp := eq_of_valuation_derivation_lem_120 D w u aux_sym_8036 h3
  have h_step_54988 : max (w (u 0)) (w (u 1)) ≤ aux_sym_4 w u := max_le (aux_sym_896 w u 0) (aux_sym_896 w u 1)
  have hbe : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle' : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    unfold aux_sym_7087 at hnn
    push Not at hnn
    by_cases h31 : w (u 0 + u 1) < w (u 1)
    · exact le_antisymm hle' (h_step_54988.trans (h3 ▸ hnn hi h31))
    · push Not at h31
      rcases lt_or_ge (w (u 1)) (w (u 0)) with h | h
      · rw [Valuation.map_add_eq_of_lt_left w h, max_eq_left h.le]
      · rw [max_eq_right h]
        exact le_antisymm (hle'.trans (max_eq_right h).le) h31
  have h_step_38454 : aux_sym_43 w u = max (w (u 0)) (w (u 1)) / aux_sym_4 w u := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [h2, h3, max_self, min_eq_left h_step_54988]
  have aux_sym_9897 : w (u 0 + u 1) / aux_sym_4 w u = aux_sym_43 w u := by rw [h_step_38454, hbe]
  have h_step_48665 : aux_sym_43 w u ≠ 0 := by
    rw [← aux_sym_9897]
    exact div_ne_zero ((Valuation.ne_zero_iff w).2 (hu.off 0 1 (by decide))) hN
  have hs : ∀ k, k = 0 ∨ k = 1 → w (u k / u 3) ≤ aux_sym_43 w u := by
    intro k hk
    rw [map_div₀, h3, h_step_38454]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hjs : aux_sym_6248 D w δ u = aux_sym_7353 D w δ (aux_sym_648 u) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    rw [if_neg hnn, if_neg (ne_of_lt h0)]
  have h_step_30052 : aux_sym_648 u = u ∘ ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)) := by
    funext k
    fin_cases k <;> simp [aux_sym_648, Equiv.swap_apply_of_ne_of_ne]
  have hjk : aux_sym_6248 D w δ u = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1) ^ 7) := by
    rw [hjs, h_step_30052, eq_of_valuation_derivation_lem_36 D w δ u aux_sym_8036 h3]
    rfl
  set M := max (max (aux_sym_2 D w u * aux_sym_6 D w u)
    ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5)) (aux_sym_6248 D w δ u ^ 2) with h_step_20107
  have hM : (aux_sym_43 w u * aux_sym_2 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [aux_sym_9897, aux_eq_lem_4482 h_step_48665]
  have h_step_19697 : ∀ a b, a ≤ aux_sym_2 D w u → b ≤ aux_sym_6 D w u → a * b ≤ M := fun a b ha hb =>
    (mul_le_mul' ha hb).trans (le_max_of_le_left (le_max_left _ _))
  have h_step_1098 : pp D w u 0 1 ≤ aux_sym_6 D w u := by unfold aux_sym_5167.aux_sym_6426.aux_sym_6; exact le_max_left _ _
  have h_step_13841 : pp D w u 2 3 ≤ aux_sym_6 D w u := by unfold aux_sym_5167.aux_sym_6426.aux_sym_6; exact le_max_right _ _
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  obtain ⟨h_step_34605, aux_sym_10082, -, -⟩ := le_of_valuation_derivation_lem_279 D w u aux_sym_8036 h2 h3 (aux_sym_43 w u) M (hs 0 (Or.inl rfl))
    (hs 1 (Or.inr rfl)) hM
  have gj := le_of_valuation_lem_154 w u aux_sym_8036 (aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1)) (aux_sym_6248 D w δ u) M (hle 0)
    hjk.symm.le (le_max_right _ _)
  have aux_sym_4026 : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * aux_sym_165 D (u 0 / u 1) ^ 2) ^ 7) ≤ M := by
    have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * aux_sym_165 D (u 0 / u 1) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) ^ 7) := by
      field_simp
    have hk : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
      rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
      exact pow_le_one₀ zero_le (hle 0)
    rw [e, map_mul, map_mul, ← hpp 0 1]
    calc w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) * pp D w u 0 1 * pp D w u 0 1
        ≤ 1 * pp D w u 0 1 * pp D w u 0 1 := mul_le_mul' (mul_le_mul' hk le_rfl) le_rfl
      _ ≤ M := by rw [one_mul]; exact h_step_19697 _ _ (hep 0 1) h_step_1098
  have hinv := le_of_valuation_derivation_lem_136 D w δ hap h_step_15702 (hX 1) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ aux_sym_1186] at hinv
  have hJ2 : w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 1 / u 3)))) := by
    rw [← add_sub_cancel_left (aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1)) (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have aux_sym_3776 := le_of_valuation_lem_431 w _ _ _ _ _ _ M hJ2 gj aux_sym_4026 aux_sym_10082
  have aux_sym_5761 := le_of_valuation_lem_431 w _ _ _ _ _ _ M (le_of_valuation_derivation_lem_427 D w δ hap h_step_15702 u aux_sym_8036)
    aux_sym_3776 aux_sym_10082 h_step_34605
  exact (le_of_valuation_derivation_lem_47 D u hu w δ q hfr h2 h3 (aux_sym_43 w u) M (hs 0 (Or.inl rfl)) (hs 1 (Or.inr rfl))
    hM (h_step_19697 _ _ (hep 1 3) h_step_1098) (h_step_19697 _ _ (hep 1 3) h_step_13841) aux_sym_5761).trans
    (le_of_valuation_derivation_lem_223 D w δ u M le_rfl)

theorem le_of_valuation_derivation_lem_203 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (h_step_15702 : (2 : F) ≠ 0)
    (hnn : ¬ aux_sym_7087 D w (aux_sym_7863 2 u)) (h0 : w (u 0) < aux_sym_4 w u)
    (h2 : w (u 2) = aux_sym_4 w u) (h3 : w (u 3) = aux_sym_4 w u) :
    aux_sym_344 w u (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) ≤
      aux_sym_5278 D w δ (aux_sym_7863 2 u) := by
  have aux_sym_8036 := hu.ne
  have aux_sym_1186 := aux_sym_8036 3
  have hN : aux_sym_4 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 aux_sym_1186
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 aux_sym_1186)), h3]
    exact aux_sym_896 w u k
  have hep := le_of_valuation_derivation_lem_75 D w u
  have aux_sym_6589 : aux_sym_7863 2 u = u ∘ Equiv.swap 1 3 := rfl
  have h_step_33297 : aux_sym_4 w (aux_sym_7863 2 u) = aux_sym_4 w u := by rw [aux_sym_6589, aux_sym_7268]
  have h_step_46342 : aux_sym_2 D w (aux_sym_7863 2 u) = aux_sym_2 D w u := by rw [aux_sym_6589, eq_of_valuation_derivation_lem_301]
  have aux_sym_10642 : aux_sym_7863 2 u 0 = u 0 := rfl
  have hv1 : aux_sym_7863 2 u 1 = u 3 := rfl
  have aux_sym_3543 : aux_sym_7863 2 u 2 = u 2 := rfl
  have h_step_38136 : aux_sym_7863 2 u 3 = u 1 := rfl
  have hsum : w (aux_sym_7863 2 u 0 + aux_sym_7863 2 u 1) = aux_sym_4 w u := by
    rw [aux_sym_10642, hv1, Valuation.map_add_eq_of_lt_right w (h3 ▸ h0), h3]
  have hscv : aux_sym_43 w (aux_sym_7863 2 u) = 1 := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [h_step_33297, aux_sym_10642, hv1, aux_sym_3543, h_step_38136, h3, h2, max_eq_right h0.le, max_eq_left (aux_sym_896 w u 1),
      min_self, div_self hN]
  have aux_sym_9897 : w (aux_sym_7863 2 u 0 + aux_sym_7863 2 u 1) / aux_sym_4 w (aux_sym_7863 2 u) = aux_sym_43 w (aux_sym_7863 2 u) := by
    rw [hscv, hsum, h_step_33297, div_self hN]
  have h_step_48665 : aux_sym_43 w (aux_sym_7863 2 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : aux_sym_6248 D w δ (aux_sym_7863 2 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3) ^ 7) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    rw [if_neg hnn, if_neg (by rw [aux_sym_10642, h_step_33297]; exact ne_of_lt h0)]
    have h_step_30052 : aux_sym_648 (aux_sym_7863 2 u) = u ∘ Equiv.swap (0 : Fin 4) 2 := by
      funext k
      fin_cases k <;> rfl
    rw [h_step_30052, eq_of_valuation_derivation_lem_36 D w δ u aux_sym_8036 h3]
    rfl
  set M := max (max (aux_sym_2 D w (aux_sym_7863 2 u) * aux_sym_6 D w (aux_sym_7863 2 u))
    ((w (aux_sym_7863 2 u 0 + aux_sym_7863 2 u 1) / aux_sym_4 w (aux_sym_7863 2 u)) ^ 7 * aux_sym_2 D w (aux_sym_7863 2 u) ^ 2 /
      aux_sym_43 w (aux_sym_7863 2 u) ^ 5)) (aux_sym_6248 D w δ (aux_sym_7863 2 u) ^ 2) with h_step_20107
  have hM : (1 * aux_sym_2 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [aux_sym_9897, aux_eq_lem_4482 h_step_48665, hscv, h_step_46342]
  have h_step_41104 : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨h_step_34605, aux_sym_10082, -, -⟩ := le_of_valuation_derivation_lem_279 D w u aux_sym_8036 h2 h3 1 M (hle 0) (hle 1) hM
  have gj := le_of_valuation_lem_154 w u aux_sym_8036 (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) (aux_sym_6248 D w δ (aux_sym_7863 2 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have aux_sym_5761 := le_of_valuation_lem_431 w _ _ _ _ _ _ M (le_of_valuation_derivation_lem_427 D w δ hap h_step_15702 u aux_sym_8036)
    gj aux_sym_10082 h_step_34605
  exact (le_of_valuation_derivation_lem_47 D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (h_step_41104 _ _ _ _) (h_step_41104 _ _ _ _)
    aux_sym_5761).trans (le_of_valuation_derivation_lem_223 D w δ (aux_sym_7863 2 u) M le_rfl)

theorem le_of_valuation_derivation_lem_214 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (h_step_15702 : (2 : F) ≠ 0)
    (hi : aux_sym_6 D w (aux_sym_7863 1 u) < aux_sym_2 D w u) (hnn : ¬ aux_sym_7087 D w (aux_sym_7863 1 u)) (h0 : w (u 0) < aux_sym_4 w u)
    (h2 : w (u 2) = aux_sym_4 w u) (h3 : w (u 3) = aux_sym_4 w u)
    (hK : w (u 1 * aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * aux_sym_4775 D δ (u 2 / u 3) (u 0 / u 3)) ≤
      w (u 3 * aux_sym_165 D (u 0 / u 3))) :
    aux_sym_344 w u (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) ≤
      aux_sym_5278 D w δ (aux_sym_7863 1 u) := by
  have aux_sym_8036 := hu.ne
  have n1 := aux_sym_8036 1
  have aux_sym_6544 := aux_sym_8036 2
  have aux_sym_1186 := aux_sym_8036 3
  have hN : aux_sym_4 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 aux_sym_1186
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 aux_sym_1186)), h3]
    exact aux_sym_896 w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (aux_sym_8036 k) aux_sym_1186
  have hep := le_of_valuation_derivation_lem_75 D w u
  have hb := eq_of_valuation_derivation_lem_191 D u hu w h2 h3 h0 hi
  have aux_sym_6589 : aux_sym_7863 1 u = u ∘ Equiv.swap 1 2 := rfl
  have h_step_33297 : aux_sym_4 w (aux_sym_7863 1 u) = aux_sym_4 w u := by rw [aux_sym_6589, aux_sym_7268]
  have h_step_46342 : aux_sym_2 D w (aux_sym_7863 1 u) = aux_sym_2 D w u := by rw [aux_sym_6589, eq_of_valuation_derivation_lem_301]
  have aux_sym_10642 : aux_sym_7863 1 u 0 = u 0 := rfl
  have hv1 : aux_sym_7863 1 u 1 = u 2 := rfl
  have aux_sym_3543 : aux_sym_7863 1 u 2 = u 1 := rfl
  have h_step_38136 : aux_sym_7863 1 u 3 = u 3 := rfl
  have hsum : w (aux_sym_7863 1 u 0 + aux_sym_7863 1 u 1) = aux_sym_4 w u := by
    rw [aux_sym_10642, hv1, Valuation.map_add_eq_of_lt_right w (h2 ▸ h0), h2]
  have hscv : aux_sym_43 w (aux_sym_7863 1 u) = 1 := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [h_step_33297, aux_sym_10642, hv1, aux_sym_3543, h_step_38136, h3, h2, hb, max_eq_right h0.le, max_self, min_self,
      div_self hN]
  have aux_sym_9897 : w (aux_sym_7863 1 u 0 + aux_sym_7863 1 u 1) / aux_sym_4 w (aux_sym_7863 1 u) = aux_sym_43 w (aux_sym_7863 1 u) := by
    rw [hscv, hsum, h_step_33297, div_self hN]
  have h_step_48665 : aux_sym_43 w (aux_sym_7863 1 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : aux_sym_6248 D w δ (aux_sym_7863 1 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      aux_sym_4775 D δ (u 3 / u 2) (u 0 / u 2) ^ 7) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    rw [if_neg hnn, if_neg (by rw [aux_sym_10642, h_step_33297]; exact ne_of_lt h0)]
    have h_step_30052 : aux_sym_648 (aux_sym_7863 1 u) = u ∘ ((Equiv.swap (2 : Fin 4) 3).trans
        ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap (0 : Fin 4) 1))) := by
      funext k
      fin_cases k <;> rfl
    rw [h_step_30052, eq_of_valuation_derivation_lem_36 D w δ u aux_sym_8036 h3]
    rfl
  set M := max (max (aux_sym_2 D w (aux_sym_7863 1 u) * aux_sym_6 D w (aux_sym_7863 1 u))
    ((w (aux_sym_7863 1 u 0 + aux_sym_7863 1 u 1) / aux_sym_4 w (aux_sym_7863 1 u)) ^ 7 * aux_sym_2 D w (aux_sym_7863 1 u) ^ 2 /
      aux_sym_43 w (aux_sym_7863 1 u) ^ 5)) (aux_sym_6248 D w δ (aux_sym_7863 1 u) ^ 2) with h_step_20107
  have hM : (1 * aux_sym_2 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [aux_sym_9897, aux_eq_lem_4482 h_step_48665, hscv, h_step_46342]
  have h_step_41104 : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨h_step_34605, aux_sym_10082, h_step_1225, aux_sym_5159⟩ := le_of_valuation_derivation_lem_279 D w u aux_sym_8036 h2 h3 1 M (hle 0) (hle 1) hM
  have gj := le_of_valuation_lem_154 w u aux_sym_8036 (aux_sym_4775 D δ (u 3 / u 2) (u 0 / u 2)) (aux_sym_6248 D w δ (aux_sym_7863 1 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have hinv := le_of_valuation_derivation_lem_136 D w δ hap h_step_15702 (hX 2) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ aux_sym_1186] at hinv
  have hJ2 : w (aux_sym_4775 D δ (u 2 / u 3) (u 0 / u 3)) ≤ max (w (aux_sym_4775 D δ (u 3 / u 2) (u 0 / u 2)))
      (max (w (aux_sym_165 D (u 0 / u 2))) (w (aux_sym_165 D (u 2 / u 3)))) := by
    rw [← add_sub_cancel_left (aux_sym_4775 D δ (u 3 / u 2) (u 0 / u 2)) (aux_sym_4775 D δ (u 2 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have h_step_13074 := le_of_valuation_lem_431 w _ _ _ _ _ _ M hJ2 gj h_step_1225 aux_sym_5159
  have hJ1 : w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (aux_sym_4775 D δ (u 2 / u 3) (u 0 / u 3)))
      (w (aux_sym_165 D (u 0 / u 3))) := by
    have e : aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3) =
        (u 1 * aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * aux_sym_4775 D δ (u 2 / u 3) (u 0 / u 3)) / u 1 -
          u 2 / u 1 * aux_sym_4775 D δ (u 2 / u 3) (u 0 / u 3) := by
      field_simp
      ring
    have h1 : w ((u 1 * aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * aux_sym_4775 D δ (u 2 / u 3) (u 0 / u 3)) /
        u 1) ≤ w (aux_sym_165 D (u 0 / u 3)) := by
      rw [map_div₀]
      refine (div_le_div_of_nonneg_right hK zero_le).trans (le_of_eq ?_)
      rw [map_mul, h3, hb, mul_div_cancel_left₀ _ hN]
    have h2' : w (u 2 / u 1 * aux_sym_4775 D δ (u 2 / u 3) (u 0 / u 3)) =
        w (aux_sym_4775 D δ (u 2 / u 3) (u 0 / u 3)) := by
      rw [map_mul, map_div₀, h2, hb, div_self hN, one_mul]
    rw [e, max_comm]
    exact (Valuation.map_sub w _ _).trans (max_le_max h1 h2'.le)
  have aux_sym_3776 := le_of_valuation_lem_82 w _ _ _ _ _ M hJ1 h_step_13074 h_step_34605
  have aux_sym_5761 := le_of_valuation_lem_431 w _ _ _ _ _ _ M (le_of_valuation_derivation_lem_427 D w δ hap h_step_15702 u aux_sym_8036)
    aux_sym_3776 aux_sym_10082 h_step_34605
  exact (le_of_valuation_derivation_lem_47 D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (h_step_41104 _ _ _ _) (h_step_41104 _ _ _ _)
    aux_sym_5761).trans (le_of_valuation_derivation_lem_223 D w δ (aux_sym_7863 1 u) M le_rfl)

theorem aux_le_lem_2488 : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => ∀ i, aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_2 D w u →
    (∀ j, ¬ aux_sym_7087 D w (aux_sym_7863 j u)) → w (u 0) < aux_sym_4 w u → w (u 2) = aux_sym_4 w u → w (u 3) = aux_sym_4 w u →
    aux_sym_344 w u (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) ≤ aux_sym_5278 D w δ (aux_sym_7863 i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 h2' h_step_54981
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_15702 : (2 : F) ≠ 0 := two_ne_zero
  have h_step_49003 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases h_step_49003 with rfl | rfl | rfl
  · have e : aux_sym_7863 0 u = u := aux_eq_lem_15778 u
    rw [e] at hi ⊢
    exact le_of_valuation_derivation_lem_306 D u hu w δ q hap hfr h_step_15702 hi (e ▸ hnn 0) h0 h2' h_step_54981
  · have hK := (hA.2.2.1 K F D (u ∘ Equiv.swap 0 2) (aux_lem_9629 D u hu _) w δ q h2 hap hfr
      (by rw [aux_sym_7268]; exact h_step_54981)).1
    exact le_of_valuation_derivation_lem_214 D u hu w δ q hap hfr h_step_15702 hi (hnn 1) h0 h2' h_step_54981 hK
  · exact le_of_valuation_derivation_lem_203 D u hu w δ q hap hfr h_step_15702 (hnn 2) h0 h2' h_step_54981

theorem eq_of_valuation_lem_436 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x + y) < w y) : w x = w y := by
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact lt_irrefl _ h
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_asymm h h'

theorem eq_of_derivation_lem_50 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_165 D (a * b) = aux_sym_165 D a + aux_sym_165 D b := by
  simp only [aux_sym_165, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_659 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    aux_sym_165 D (a / b) = aux_sym_165 D (a / c) + aux_sym_165 D (c / b) := by
  rw [← eq_of_derivation_lem_50 D (div_ne_zero ha hc) (div_ne_zero hc hb)]
  congr 1
  field_simp

theorem eq_of_derivation_lem_571 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_165 D (b / a) = -aux_sym_165 D (a / b) := by
  have h := eq_of_derivation_lem_659 D ha ha hb
  rw [div_self ha] at h
  have h1 : aux_sym_165 D (1 : F) = 0 := by simp [aux_sym_165]
  rw [h1] at h
  linear_combination -h

theorem eq_of_valuation_derivation_lem_308 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [eq_of_derivation_lem_571 D (hu i) (hu j)]
  congr 1
  rw [show u j * u i * (-aux_sym_165 D (u i / u j)) ^ 7 = -(u i * u j * aux_sym_165 D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem le_of_valuation_derivation_lem_211 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j k : Fin 4) : w (aux_sym_165 D (u i / u j)) ^ 7 ≤
      max (w (aux_sym_165 D (u i / u k)) ^ 7) (w (aux_sym_165 D (u k / u j)) ^ 7) := by
  rw [eq_of_derivation_lem_659 D (hu i) (hu j) (hu k)]
  have h := pow_le_pow_left' (Valuation.map_add w (aux_sym_165 D (u i / u k)) (aux_sym_165 D (u k / u j))) 7
  refine le_trans h ?_
  rcases le_total (w (aux_sym_165 D (u i / u k))) (w (aux_sym_165 D (u k / u j))) with h' | h'
  · rw [max_eq_right h']
    exact le_max_right _ _
  · rw [max_eq_left h']
    exact le_max_left _ _

theorem aux_lt_lem_1234 {f : Fin 4 → Fin 4 → Γ} {M : Γ} (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j k, f i j ≤ max (f i k) (f k j)) (aux_sym_3145 : f 0 1 < M) (h23 : f 2 3 < M)
    (hp : (f 0 2 < M ∧ f 1 3 < M) ∨ (f 0 3 < M ∧ f 1 2 < M)) : ∀ i j, f i j < M := by
  have aux_sym_8119 : ∀ i j, f i j < M → f j i < M := fun i j h => by rw [hs]; exact h
  have tr : ∀ i j k, f i k < M → f k j < M → f i j < M := fun i j k h h' =>
    lt_of_le_of_lt (ht i j k) (max_lt h h')
  have h_step_42554 := aux_sym_8119 0 1 aux_sym_3145
  have aux_sym_3246 : f 0 2 < M ∧ f 1 3 < M ∧ f 0 3 < M ∧ f 1 2 < M := by
    rcases hp with ⟨h_step_32407, h13⟩ | ⟨h_step_12017, h12⟩
    · exact ⟨h_step_32407, h13, tr 0 3 1 aux_sym_3145 h13, tr 1 2 0 h_step_42554 h_step_32407⟩
    · exact ⟨tr 0 2 1 aux_sym_3145 h12, tr 1 3 0 h_step_42554 h_step_12017, h_step_12017, h12⟩
  obtain ⟨h_step_32407, h13, h_step_12017, h12⟩ := aux_sym_3246
  have hd : ∀ i k, f i k < M → f i i < M := fun i k h => tr i i k h (aux_sym_8119 i k h)
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | assumption
    | exact aux_sym_8119 _ _ (by assumption)
    | exact hd _ 1 (by assumption)
    | exact hd _ 0 (by assumption)
    | exact hd _ 0 (aux_sym_8119 _ _ (by assumption))

theorem aux_eq_zero_lem_998 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 = 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem aux_eq_zero_lem_2021 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 ≠ 1 →
    (σ 1 = 2 ∧ ((σ 2 = 1 ∧ σ 3 = 3) ∨ (σ 2 = 3 ∧ σ 3 = 1))) ∨
      (σ 1 = 3 ∧ ((σ 2 = 1 ∧ σ 3 = 2) ∨ (σ 2 = 2 ∧ σ 3 = 1))) := by
  decide

theorem aux_eq_zero_lem_1511 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ j : Fin 3,
    σ * Equiv.swap 1 j.succ = 1 ∨ σ * Equiv.swap 1 j.succ = Equiv.swap 2 3 := by
  decide

theorem aux_eq_zero_lem_748 : Val fun D u w _ _ => aux_sym_7087 D w u → ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    (aux_sym_7087 D w (u ∘ σ) → σ = 1 ∨ σ = Equiv.swap 2 3) ∧ ∃ j, aux_sym_7087 D w (aux_sym_7863 j (u ∘ σ)) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN σ h_step_41279
  have aux_sym_8036 := hu.ne
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  have hw01 : w (u 0) = w (u 1) := eq_of_valuation_lem_436 w hN.2.1
  have h_step_45294 : w (u 2) = w (u 3) := by
    apply eq_of_valuation_lem_436 w
    rw [hsum, Valuation.map_neg]
    exact hN.2.2
  have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have s2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have aux_sym_7098 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  have h_step_14646 : aux_sym_7087 D w (u ∘ Equiv.swap 2 3) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [eq_of_valuation_derivation_lem_301]
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      rw [eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78, s0, s1, s2, aux_sym_7098, eq_of_valuation_derivation_lem_308 D w u aux_sym_8036 3 2]
      exact hN.1
    · simp only [Function.comp_apply, s0, s1]
      exact hN.2.1
    · simp only [Function.comp_apply, s0, s1, aux_sym_7098]
      rw [h_step_45294]
      exact hN.2.2
  refine ⟨fun h_step_6970 => ?_, ?_⟩
  · by_cases h1 : σ 1 = 1
    · exact aux_eq_zero_lem_998 σ h_step_41279 h1
    · exfalso
      have hc := aux_eq_zero_lem_2021 σ h_step_41279 h1
      have hs1 : w (u 0) = w (u (σ 1)) := by
        have h := h_step_6970.2.1
        simp only [Function.comp_apply, h_step_41279] at h
        exact eq_of_valuation_lem_436 w h
      have h_step_23470 : w (u 0) = w (u 2) := by
        rcases hc with ⟨h', -⟩ | ⟨h', -⟩
        · rwa [h'] at hs1
        · rw [hs1, h', h_step_45294]
      have h_step_49509 : ∀ i, w (u i) = w (u 0) := by
        intro i
        fin_cases i
        · rfl
        · exact hw01.symm
        · exact h_step_23470.symm
        · exact h_step_45294.symm.trans h_step_23470.symm
      have hA : aux_sym_4 w u = w (u 0) := by
        refine le_antisymm ?_ (aux_sym_896 w u 0)
        unfold aux_sym_4
        exact Finset.sup_le fun i _ => (h_step_49509 i).le
      have h_step_37854 : aux_sym_4 w u ≠ 0 := by
        rw [hA]
        exact (Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)
      have hpp : ∀ i j, pp D w u i j = w (aux_sym_165 D (u i / u j)) ^ 7 := by
        intro i j
        unfold aux_sym_5167.aux_sym_6426.pp
        rw [map_mul, map_mul, map_pow, h_step_49509 i, h_step_49509 j, ← hA, ← pow_two]
        exact mul_div_cancel_left₀ _ (pow_ne_zero 2 h_step_37854)
      have aux_sym_6822 : ∀ i j, w (aux_sym_165 D (u i / u j)) ^ 7 = w (aux_sym_165 D (u j / u i)) ^ 7 := by
        intro i j
        rw [← hpp, ← hpp, eq_of_valuation_derivation_lem_308 D w u aux_sym_8036]
      have hN1 := hN.1
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6 at hN1
      rw [max_lt_iff, hpp, hpp] at hN1
      have hσ1 := h_step_6970.1
      rw [eq_of_valuation_derivation_lem_301] at hσ1
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6 at hσ1
      rw [eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78, h_step_41279, max_lt_iff] at hσ1
      have hp : (w (aux_sym_165 D (u 0 / u 2)) ^ 7 < aux_sym_2 D w u ∧ w (aux_sym_165 D (u 1 / u 3)) ^ 7 < aux_sym_2 D w u) ∨
          (w (aux_sym_165 D (u 0 / u 3)) ^ 7 < aux_sym_2 D w u ∧ w (aux_sym_165 D (u 1 / u 2)) ^ 7 < aux_sym_2 D w u) := by
        rcases hc with ⟨e1, ⟨e2, aux_sym_7858⟩ | ⟨e2, aux_sym_7858⟩⟩ | ⟨e1, ⟨e2, aux_sym_7858⟩ | ⟨e2, aux_sym_7858⟩⟩ <;>
          rw [e1, e2, aux_sym_7858, hpp, hpp] at hσ1
        · exact Or.inl hσ1
        · exact Or.inl ⟨hσ1.1, by rw [aux_sym_6822]; exact hσ1.2⟩
        · exact Or.inr hσ1
        · exact Or.inr ⟨hσ1.1, by rw [aux_sym_6822]; exact hσ1.2⟩
      have key := aux_lt_lem_1234 (f := fun i j => w (aux_sym_165 D (u i / u j)) ^ 7) (M := aux_sym_2 D w u)
        aux_sym_6822 (fun i j k => le_of_valuation_derivation_lem_211 D w u aux_sym_8036 i j k) hN1.1 hN1.2 hp
      obtain ⟨c, -, hc'⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hep : aux_sym_2 D w u = pp D w u c.1 c.2 := by
        unfold aux_sym_5167.aux_sym_6426.aux_sym_2
        exact hc'
      have hk : w (aux_sym_165 D (u c.1 / u c.2)) ^ 7 < aux_sym_2 D w u := key c.1 c.2
      rw [← hpp, ← hep] at hk
      exact lt_irrefl _ hk
  · obtain ⟨j, hj⟩ := aux_eq_zero_lem_1511 σ h_step_41279
    refine ⟨j, ?_⟩
    have e : aux_sym_7863 j (u ∘ σ) = u ∘ ⇑(σ * Equiv.swap 1 j.succ) := by
      unfold aux_sym_7863
      rw [Equiv.Perm.coe_mul]
      rfl
    rw [e]
    rcases hj with h | h
    · rw [h, Equiv.Perm.coe_one]
      exact hN
    · rw [h]
      exact h_step_14646

theorem le_of_valuation_lem_332 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (Δ m : F)
    (h : w Δ ≤ w 2 * w m) : aux_sym_344 w u (Δ / u 0) ≤ w 2 ^ 49 * aux_sym_344 w u (m / u 0) := by
  unfold aux_sym_344
  have e1 : (∏ i, u i) ^ 2 * (Δ / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * Δ ^ 7 := by ring
  have e2 : (∏ i, u i) ^ 2 * (m / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * m ^ 7 := by ring
  rw [e1, e2, map_mul, map_mul, map_pow, map_pow]
  have h7 : w Δ ^ 7 ≤ (w 2 * w m) ^ 7 := pow_le_pow_left' h 7
  calc (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Δ ^ 7) ^ 7
      ≤ (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * w m) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right h7 _) 7
    _ = w 2 ^ 49 * (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w m ^ 7) ^ 7 := by
        simp only [mul_pow, ← pow_mul]
        exact mul_left_comm _ _ _

namespace AuxNs1825

theorem le_of_valuation_lem_50 {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem ne_zero_of_valuation_derivation_lem_35 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, aux_sym_4775 D δ h g = -aux_sym_4775 D δ g h) ∧ (∀ g, aux_sym_4775 D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) ≤ w (aux_sym_165 D h)) ∧
    (∀ h, h ≠ 0 → w (aux_sym_4775 D δ (-1) h) ≤ w (aux_sym_165 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * aux_sym_4775 D δ (1 + g) h - g * aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D h)) := by
  obtain ⟨aux_sym_1264, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at aux_sym_1264 hmul
  have h0 : δ 0 = 0 := by
    have := aux_sym_1264 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (aux_sym_1264 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (aux_sym_4775 D δ (-1) h) ≤ w (aux_sym_165 D h) := by
    intro h hh
    refine le_of_valuation_lem_50 w _ _ 2 h2 ?_
    have e : aux_sym_4775 D δ (-1) h * 2 = -δ (-1) * aux_sym_165 D h := by
      simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (aux_sym_165 D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [aux_sym_4775, symbol]
    ring
  · simp [aux_sym_4775, symbol]
  · refine le_of_valuation_lem_50 w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) * (2 * (g * g')) =
        aux_sym_165 D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine le_of_valuation_lem_50 w _ _ 2 h2 ?_
      have e : ((1 + g) * aux_sym_4775 D δ (1 + g) h - g * aux_sym_4775 D δ g h) * 2 =
          (δ (1 + g) - δ g) * aux_sym_165 D h := by
        simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (aux_sym_165 D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (aux_sym_1264 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem le_of_valuation_derivation_lem_73 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) (b V X : F) (M : Γ) (aux_sym_989 : b ≠ 0) (hV : V ≠ 0) (hX : 1 + b = -X)
    (hb : w b < 1) (hM1 : w (b * aux_sym_4775 D δ V b) ≤ M) (hM2 : w (b * aux_sym_165 D V) ≤ M)
    (hM3 : w (aux_sym_165 D X) ≤ M) :
    w (b * aux_sym_165 D (-V)) ≤ M ∧ w (b * aux_sym_165 D b) ≤ M ∧ w (b * aux_sym_165 D (1 + b)) ≤ M ∧
    w (b * aux_sym_4775 D δ (-V) b) ≤ M ∧ w (b * aux_sym_4775 D δ b (-V)) ≤ M ∧
    w (b * aux_sym_4775 D δ (1 + b) (-V)) ≤ M ∧ w (b * aux_sym_4775 D δ (-V) (1 + b)) ≤ M ∧
    w (b * aux_sym_4775 D δ (1 + b) b) ≤ M ∧ w (b * aux_sym_4775 D δ b (1 + b)) ≤ M := by
  obtain ⟨hanti, aux_sym_6294, aux_sym_1264, hneg, hshift⟩ := ne_zero_of_valuation_derivation_lem_35 D w δ hap h2
  have h1b : w (1 + b) = 1 := w.map_one_add_of_lt hb
  have h_step_25127 : w b ≤ 1 := hb.le
  have h_step_35433 : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at h1b
    exact zero_ne_one h1b
  have h_step_54353 : X ≠ 0 := by
    intro h
    rw [h, neg_zero] at hX
    exact h_step_35433 hX
  have h_step_9326 : w X = 1 := by
    rw [show X = -(1 + b) by rw [hX, neg_neg], w.map_neg, h1b]
  have h_step_27252 : ∀ g : F, aux_sym_165 D (-g) = aux_sym_165 D g := by
    intro g
    unfold aux_sym_165
    rw [map_neg, neg_div_neg_eq]
  have h_step_46571 : D b = -D X := by
    rw [show b = -X - 1 by linear_combination hX, map_sub, map_neg,
      Derivation.map_one_eq_zero, sub_zero]
  have h_step_31722 : b * aux_sym_165 D b = D b := by
    unfold aux_sym_165
    field_simp
  have hDX : D X = X * aux_sym_165 D X := by
    unfold aux_sym_165
    field_simp
  have e2 : w (b * aux_sym_165 D b) ≤ M := by
    rw [h_step_31722, h_step_46571, w.map_neg, hDX, map_mul, h_step_9326, one_mul]
    exact hM3
  have e1 : w (b * aux_sym_165 D (-V)) ≤ M := by
    rw [h_step_27252]
    exact hM2
  have h_step_46532 : aux_sym_165 D (1 + b) = D b / (1 + b) := by
    unfold aux_sym_165
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
  have aux_sym_7858 : w (b * aux_sym_165 D (1 + b)) ≤ M := by
    calc w (b * aux_sym_165 D (1 + b)) = w b * w (b * aux_sym_165 D b) := by
          rw [h_step_46532, h_step_31722, map_mul, map_div₀, h1b, div_one]
      _ ≤ w (b * aux_sym_165 D b) := mul_le_of_le_one_left' h_step_25127
      _ ≤ M := e2
  have hdiff : w (aux_sym_4775 D δ (-V) b - aux_sym_4775 D δ V b) ≤ w (aux_sym_165 D b) := by
    have hA := aux_sym_1264 (-1) V b (neg_ne_zero.mpr one_ne_zero) hV aux_sym_989
    have hB := hneg b aux_sym_989
    rw [show aux_sym_4775 D δ (-V) b - aux_sym_4775 D δ V b =
      (aux_sym_4775 D δ ((-1) * V) b - aux_sym_4775 D δ (-1) b - aux_sym_4775 D δ V b) + aux_sym_4775 D δ (-1) b by
        rw [neg_one_mul]; ring]
    exact w.map_add_le hA hB
  have aux_sym_755 : w (b * aux_sym_4775 D δ (-V) b) ≤ M := by
    rw [show b * aux_sym_4775 D δ (-V) b = b * (aux_sym_4775 D δ (-V) b - aux_sym_4775 D δ V b) + b * aux_sym_4775 D δ V b by ring]
    refine w.map_add_le ?_ hM1
    calc w (b * (aux_sym_4775 D δ (-V) b - aux_sym_4775 D δ V b)) ≤ w b * w (aux_sym_165 D b) := by
          rw [map_mul]; exact mul_le_mul_right hdiff _
      _ = w (b * aux_sym_165 D b) := (map_mul w b _).symm
      _ ≤ M := e2
  have aux_sym_6595 : w (b * aux_sym_4775 D δ b (-V)) ≤ M := by
    rw [hanti (-V) b, mul_neg, w.map_neg]
    exact aux_sym_755
  have key : ∀ h : F, h ≠ 0 → w (b * aux_sym_165 D h) ≤ M → w (b * aux_sym_4775 D δ b h) ≤ M →
      w (b * aux_sym_4775 D δ (1 + b) h) ≤ M := by
    intro h hh hom h_step_34372
    have hS := hshift b h aux_sym_989 hh h_step_25127
    have hw : w (b * aux_sym_4775 D δ (1 + b) h) = w (b * ((1 + b) * aux_sym_4775 D δ (1 + b) h)) := by
      simp only [map_mul, h1b, one_mul]
    rw [hw, show b * ((1 + b) * aux_sym_4775 D δ (1 + b) h) =
      b * ((1 + b) * aux_sym_4775 D δ (1 + b) h - b * aux_sym_4775 D δ b h) + b * (b * aux_sym_4775 D δ b h) by ring]
    refine w.map_add_le ?_ ?_
    · calc w (b * ((1 + b) * aux_sym_4775 D δ (1 + b) h - b * aux_sym_4775 D δ b h)) ≤ w b * w (aux_sym_165 D h) := by
            rw [map_mul]; exact mul_le_mul_right hS _
        _ = w (b * aux_sym_165 D h) := (map_mul w b _).symm
        _ ≤ M := hom
    · rw [map_mul]
      exact (mul_le_of_le_one_left' h_step_25127).trans h_step_34372
  have aux_sym_8197 := key (-V) (neg_ne_zero.mpr hV) e1 aux_sym_6595
  have aux_sym_8291 := key b aux_sym_989 e2 (by rw [aux_sym_6294, mul_zero, map_zero]; exact zero_le)
  have h_step_33036 : w (b * aux_sym_4775 D δ (-V) (1 + b)) ≤ M := by
    rw [hanti (1 + b) (-V), mul_neg, w.map_neg]
    exact aux_sym_8197
  have aux_sym_1340 : w (b * aux_sym_4775 D δ b (1 + b)) ≤ M := by
    rw [hanti (1 + b) b, mul_neg, w.map_neg]
    exact aux_sym_8291
  exact ⟨e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197, h_step_33036, aux_sym_8291, aux_sym_1340⟩


theorem aux_le_lem_984 : Val fun D u w δ _ => aux_sym_7087 D w u →
    w ((u 0 + u 1) / u 3) < 1 ∧ w (1 + ((u 0 + u 1) / u 3)) = 1 ∧
    w (((u 0 + u 1) / u 3) * aux_sym_165 D (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_165 D ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_165 D (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ ((u 0 + u 1) / u 3) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have aux_sym_4641 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := by rw [map_ofNat]
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have aux_sym_989 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) hu3
  have hV : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) hu3
  have hX : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hsum
  have hb : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (w.pos_iff.mpr hu3)).mpr hN.2.2
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := w.map_one_add_of_lt hb
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197, h_step_33036, aux_sym_8291, aux_sym_1340⟩ := le_of_valuation_derivation_lem_73 D w δ hap aux_sym_4641
    ((u 0 + u 1) / u 3) (u 1 / u 3) (u 2 / u 3)
    (max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))))) aux_sym_989 hV hX hb (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  simp only [neg_div] at *
  exact ⟨hb, h1b, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197, h_step_33036, aux_sym_8291, aux_sym_1340⟩

theorem eq_of_derivation_lem_370 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = -aux_sym_165 D (y / x) := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_396 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g * h) = aux_sym_165 D g + aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem aux_le_lem_4702 : Val fun D u w δ _ => aux_sym_7087 D w u →
    w (((u 0 + u 1) / u 3) * aux_sym_165 D (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_165 D (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ (u 3 / u 2) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ (u 3 / u 2) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ ((u 0 + u 1) / u 3) (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * aux_sym_4775 D δ (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, h_step_24876, hU, h_step_51704, -, -, h_step_2652, h_step_43858, -, h_step_20150, -⟩ :=
    aux_le_lem_984 K F D u hu w δ q h2 hap hfr hN
  have h_step_21213 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  obtain ⟨hanti, aux_sym_6294, aux_sym_1264, hneg, -⟩ := ne_zero_of_valuation_derivation_lem_35 D w δ hap h_step_21213
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have h_step_8747 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have hUne : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have h_step_19053 : u 3 / u 2 ≠ 0 := div_ne_zero (hu.ne 3) (hu.ne 2)
  have h_step_24682 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_24876
    exact zero_ne_one h_step_24876
  have h_step_55926 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    have e : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
      field_simp [hu.ne 3]
      linear_combination hs
    rw [e]
    field_simp [hu.ne 3, hu.ne 2]
  have h_step_3360 : aux_sym_165 D (u 3 / u 2) = -aux_sym_165 D (u 2 / u 3) :=
    eq_of_derivation_lem_370 D _ _ (hu.ne 3) (hu.ne 2)
  set b := (u 0 + u 1) / u 3 with h_step_48490
  set U := -u 1 / u 3 with h_step_6651
  set W := u 3 / u 2 with h_step_33335
  set M := max (w (b * aux_sym_4775 D δ (u 1 / u 3) b))
    (max (w (b * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) with hM
  have hC : w (aux_sym_165 D (u 2 / u 3)) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmul : ∀ x y : F, w x ≤ w y → w (b * x) ≤ w (b * y) := fun x y h => by
    rw [map_mul, map_mul]
    gcongr
  have h_step_15692 : w (b * aux_sym_4775 D δ (-1) U) ≤ M := (hmul _ _ (hneg U hUne)).trans hU
  have h_step_24075 : w (b * aux_sym_4775 D δ (-1) b) ≤ M := (hmul _ _ (hneg b h_step_8747)).trans h_step_51704
  have g1 : w (b * aux_sym_165 D W) ≤ M := by
    rw [h_step_3360, mul_neg, Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_left' hb1.le).trans hC
  have g2 : w (b * aux_sym_165 D (b * W)) ≤ M := by
    rw [eq_of_derivation_lem_396 D b W h_step_8747 h_step_19053, mul_add]
    exact Valuation.map_add_le _ h_step_51704 g1
  have aux_sym_8244 : w (b * aux_sym_4775 D δ W U) ≤ M := by
    have e : b * aux_sym_4775 D δ W U = b * aux_sym_4775 D δ (-1) U - b * aux_sym_4775 D δ (1 + b) U -
        b * (aux_sym_4775 D δ ((1 + b) * W) U - aux_sym_4775 D δ (1 + b) U - aux_sym_4775 D δ W U) := by
      rw [h_step_55926]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_step_15692 h_step_43858)
      ((hmul _ _ (aux_sym_1264 _ _ _ h_step_24682 h_step_19053 hUne)).trans hU)
  have aux_sym_10718 : w (b * aux_sym_4775 D δ W b) ≤ M := by
    have e : b * aux_sym_4775 D δ W b = b * aux_sym_4775 D δ (-1) b - b * aux_sym_4775 D δ (1 + b) b -
        b * (aux_sym_4775 D δ ((1 + b) * W) b - aux_sym_4775 D δ (1 + b) b - aux_sym_4775 D δ W b) := by
      rw [h_step_55926]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_step_24075 h_step_20150)
      ((hmul _ _ (aux_sym_1264 _ _ _ h_step_24682 h_step_19053 h_step_8747)).trans h_step_51704)
  have aux_sym_1654 : w (b * aux_sym_4775 D δ b W) ≤ M := by
    rw [hanti W b, mul_neg, Valuation.map_neg]
    exact aux_sym_10718
  have aux_sym_4651 : w (b * aux_sym_4775 D δ U (b * W)) ≤ M := by
    have e : b * aux_sym_4775 D δ U (b * W) = -(b * aux_sym_4775 D δ b U + b * aux_sym_4775 D δ W U +
        b * (aux_sym_4775 D δ (b * W) U - aux_sym_4775 D δ b U - aux_sym_4775 D δ W U)) := by
      rw [hanti (b * W) U]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ h_step_2652 aux_sym_8244)
      ((hmul _ _ (aux_sym_1264 _ _ _ h_step_8747 h_step_19053 hUne)).trans hU)
  have aux_sym_421 : w (b * aux_sym_4775 D δ W (b * W)) ≤ M := by
    have e : b * aux_sym_4775 D δ W (b * W) = -(b * aux_sym_4775 D δ b W +
        b * (aux_sym_4775 D δ (b * W) W - aux_sym_4775 D δ b W - aux_sym_4775 D δ W W)) := by
      rw [hanti (b * W) W, aux_sym_6294 W]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ aux_sym_1654 ((hmul _ _ (aux_sym_1264 _ _ _ h_step_8747 h_step_19053 h_step_19053)).trans g1)
  exact ⟨g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421⟩

theorem eq_of_derivation_lem_505 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x * y) = aux_sym_165 D x + aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_315 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : aux_sym_198 D δ q x y = aux_sym_198 D δ q y x := by
  unfold aux_sym_198 aux_sym_4775 symbol
  ring

theorem aux_eq_lem_13911 : aux_sym_8690 fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    aux_sym_1012 D δ q u - aux_sym_1012 D δ q (u ∘ Equiv.swap 2 3) = -(((u 0 + u 1) / u 3) ^ 2 * ((aux_sym_198 D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - aux_sym_198 D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - aux_sym_198 D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (aux_sym_198 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - aux_sym_198 D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - aux_sym_198 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (aux_sym_198 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - aux_sym_198 D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - aux_sym_198 D δ q (u 3 / u 2) (u 3 / u 2)) +
      (aux_sym_198 D δ q (u 3 / u 2) (u 3 / u 2) - aux_sym_165 D (u 3 / u 2) ^ 2) -
      (aux_sym_198 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - aux_sym_198 D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - aux_sym_198 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (aux_sym_198 D δ q (-1) (-u 1 / u 3) - aux_sym_165 D (-u 1 / u 3) ^ 2) -
      (aux_sym_198 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - aux_sym_198 D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - aux_sym_198 D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (aux_sym_198 D δ q (-1) ((u 0 + u 1) / u 3) - aux_sym_165 D ((u 0 + u 1) / u 3) ^ 2))) +
      ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * aux_sym_198 D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * aux_sym_198 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * aux_sym_165 D (-u 1 / u 3) * (aux_sym_165 D ((u 0 + u 1) / u 3) - aux_sym_165 D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * aux_sym_198 D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * aux_sym_198 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * aux_sym_165 D ((u 0 + u 1) / u 3) * (aux_sym_165 D ((u 0 + u 1) / u 3) - aux_sym_165 D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (aux_sym_198 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - aux_sym_165 D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) +
      (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * aux_sym_165 D (-u 1 / u 3) * (aux_sym_165 D (-u 1 / u 3) - aux_sym_165 D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * aux_sym_165 D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * aux_sym_198 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have aux_sym_3145 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hswap : aux_sym_1012 D δ q (u ∘ Equiv.swap 2 3) =
      (((u 0 + u 1) / u 2) ^ 2 * aux_sym_198 D δ q (-u 1 / u 2) ((u 0 + u 1) / u 2) +
        (u 0 + u 1) / u 2 * aux_sym_165 D (-u 1 / u 2) *
          (aux_sym_165 D ((u 0 + u 1) / u 2) - aux_sym_165 D (-u 1 / u 2))) / (1 + (u 0 + u 1) / u 2) ^ 2 := by
    unfold aux_sym_1012
    simp only [Function.comp_apply]
    rw [show Equiv.swap (2 : Fin 4) 3 0 = 0 from by decide,
      show Equiv.swap (2 : Fin 4) 3 1 = 1 from by decide,
      show Equiv.swap (2 : Fin 4) 3 3 = 2 from by decide]
  have h_step_55926 : (u 0 + u 1) / u 2 = (u 0 + u 1) / u 3 * (u 3 / u 2) := by
    field_simp
  have hUW : -u 1 / u 2 = -u 1 / u 3 * (u 3 / u 2) := by
    field_simp
  have hm1 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    field_simp
    linear_combination hs
  rw [hswap, h_step_55926, hUW, hm1]
  dsimp only [aux_sym_1012]
  set b := (u 0 + u 1) / u 3 with h_step_48490
  set U := -u 1 / u 3 with h_step_6651
  set W := u 3 / u 2 with h_step_33335
  have aux_sym_989 : b ≠ 0 := div_ne_zero aux_sym_3145 h3
  have h_step_23455 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have h_step_30850 : W ≠ 0 := div_ne_zero h3 h2
  have hb1 : 1 + b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm1
    exact one_ne_zero (neg_eq_zero.mp hm1.symm)
  have hD : D ((1 + b) * W) = 0 := by
    rw [hm1, map_neg, Derivation.map_one_eq_zero, neg_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
    zero_add] at hD
  have h_step_5674 : D W = -(W * D b) / (1 + b) := by
    field_simp
    linear_combination hD
  have h_step_3360 : aux_sym_165 D W = -(b * aux_sym_165 D b) / (1 + b) := by
    unfold aux_sym_165
    rw [h_step_5674]
    field_simp
  have hW : W = -1 / (1 + b) := by
    field_simp
    linear_combination hm1
  rw [eq_of_derivation_lem_505 D U W h_step_23455 h_step_30850, eq_of_derivation_lem_505 D b W aux_sym_989 h_step_30850, h_step_3360,
    eq_of_derivation_lem_315 D δ q (b * W) U, eq_of_derivation_lem_315 D δ q (b * W) W,
    eq_of_derivation_lem_315 D δ q b U, eq_of_derivation_lem_315 D δ q W b,
    eq_of_derivation_lem_315 D δ q (1 + b) U, eq_of_derivation_lem_315 D δ q (1 + b) b]
  clear_value b U W
  generalize aux_sym_198 D δ q (U * W) (b * W) = f1
  generalize aux_sym_198 D δ q U (b * W) = f2
  generalize aux_sym_198 D δ q W (b * W) = aux_sym_2616
  generalize aux_sym_198 D δ q U b = aux_sym_9157
  generalize aux_sym_198 D δ q W U = aux_sym_3991
  generalize aux_sym_198 D δ q b W = aux_sym_2362
  generalize aux_sym_198 D δ q W W = aux_sym_6272
  generalize aux_sym_198 D δ q U (1 + b) = aux_sym_1203
  generalize aux_sym_198 D δ q (-1) U = aux_sym_8625
  generalize aux_sym_198 D δ q b (1 + b) = aux_sym_3508
  generalize aux_sym_198 D δ q (-1) b = h_step_31304
  generalize aux_sym_198 D δ q b b = h_step_49911
  generalize aux_sym_165 D U = aux_sym_1670
  generalize aux_sym_165 D b = aux_sym_6407
  subst hW
  field_simp
  ring

theorem le_of_valuation_lem_298 {F : Type} [Field F] (w : Valuation F Γ) (b E : F) (s M : Γ)
    (hE : w E ≤ w 2 * s ^ 2) (hs : w b * s ≤ M) : w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  rw [map_mul, map_pow]
  calc w b ^ 2 * w E ≤ w b ^ 2 * (w 2 * s ^ 2) := mul_le_mul_right hE _
    _ = w 2 * (w b * s) ^ 2 := by rw [mul_pow]; exact mul_left_comm _ _ _
    _ ≤ w 2 * M ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _

theorem aux_le_lem_9753 (a x y M : Γ) (hx : a * x ≤ M) (hy : a * y ≤ M) :
    a * max x y ≤ M := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem le_of_valuation_derivation_lem_143 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b g h : F) (M : Γ)
    (h1 : w (b * aux_sym_4775 D δ g h) ≤ M) (h2 : w (b * aux_sym_165 D g) ≤ M) (h3 : w (b * aux_sym_165 D h) ≤ M) :
    w b * size D w δ g h ≤ M := by
  unfold size
  rw [map_mul] at h1 h2 h3
  exact aux_le_lem_9753 _ _ _ _ h1 (aux_le_lem_9753 _ _ _ _ h2 h3)

theorem le_of_valuation_lem_197 {F : Type} [Field F] (w : Valuation F Γ)
    (b e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197 h_step_33036 aux_sym_8291 : F) (T : Γ)
    (h1 : w (b ^ 2 * e1) ≤ T) (h2 : w (b ^ 2 * e2) ≤ T) (h3 : w (b ^ 2 * aux_sym_7858) ≤ T)
    (h4 : w (b ^ 2 * aux_sym_755) ≤ T) (h5 : w (b ^ 2 * aux_sym_6595) ≤ T) (aux_sym_10106 : w (b ^ 2 * aux_sym_8197) ≤ T)
    (h7 : w (b ^ 2 * h_step_33036) ≤ T) (h_step_21241 : w (b ^ 2 * aux_sym_8291) ≤ T) :
    w (b ^ 2 * (e1 + e2 + aux_sym_7858 + aux_sym_755 - aux_sym_6595 + aux_sym_8197 - h_step_33036 + aux_sym_8291)) ≤ T := by
  rw [show b ^ 2 * (e1 + e2 + aux_sym_7858 + aux_sym_755 - aux_sym_6595 + aux_sym_8197 - h_step_33036 + aux_sym_8291) = b ^ 2 * e1 + b ^ 2 * e2
      + b ^ 2 * aux_sym_7858 + b ^ 2 * aux_sym_755 - b ^ 2 * aux_sym_6595 + b ^ 2 * aux_sym_8197 - b ^ 2 * h_step_33036 + b ^ 2 * aux_sym_8291 by ring]
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le
    (w.map_add_le (w.map_add_le h1 h2) h3) h4) h5) aux_sym_10106) h7) h_step_21241

theorem aux_le_lem_4856 : aux_sym_9507 → Val fun D u w δ q => aux_sym_7087 D w u →
    w (((u 0 + u 1) / u 3) ^ 2 * ((aux_sym_198 D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - aux_sym_198 D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - aux_sym_198 D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (aux_sym_198 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - aux_sym_198 D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - aux_sym_198 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (aux_sym_198 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - aux_sym_198 D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - aux_sym_198 D δ q (u 3 / u 2) (u 3 / u 2)) +
      (aux_sym_198 D δ q (u 3 / u 2) (u 3 / u 2) - aux_sym_165 D (u 3 / u 2) ^ 2) -
      (aux_sym_198 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - aux_sym_198 D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - aux_sym_198 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (aux_sym_198 D δ q (-1) (-u 1 / u 3) - aux_sym_165 D (-u 1 / u 3) ^ 2) -
      (aux_sym_198 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - aux_sym_198 D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - aux_sym_198 D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (aux_sym_198 D δ q (-1) ((u 0 + u 1) / u 3) - aux_sym_165 D ((u 0 + u 1) / u 3) ^ 2))) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))))) ^ 2 := by
  intro hAlg K F _ _ _ _ _ D u h_step_2799 w δ q aux_sym_5848 hap h_step_34589 h_step_42453
  obtain ⟨-, aux_sym_4104, aux_sym_8842, aux_sym_5852, aux_sym_4132, -, h_step_6836, h_step_48128, -, h_step_7111, -⟩ :=
    aux_le_lem_984 K F D u h_step_2799 w δ q aux_sym_5848 hap h_step_34589 h_step_42453
  obtain ⟨aux_sym_9197, aux_sym_2752, aux_sym_2909, aux_sym_8179, aux_sym_6041, h_step_17493, h_step_48365⟩ :=
    aux_le_lem_4702 K F D u h_step_2799 w δ q aux_sym_5848 hap h_step_34589 h_step_42453
  have hL := hAlg.2.1 K F D u h_step_2799 w δ q aux_sym_5848 hap h_step_34589
  have h3 : u 3 ≠ 0 := h_step_2799.ne 3
  have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (h_step_2799.off 0 1 (by decide)) h3
  have hb1 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h; rw [h, map_zero] at aux_sym_4104; exact zero_ne_one aux_sym_4104
  have hU : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (h_step_2799.ne 1)) h3
  have hW : u 3 / u 2 ≠ 0 := div_ne_zero h3 (h_step_2799.ne 2)
  have h_step_55926 := mul_ne_zero hb hW
  set M := max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
    (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) with hM
  have h_step_24634 : w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 3 / u 2) (u 3 / u 2)) ≤ M := by
    simp [aux_sym_4775, symbol]
  have hS := le_of_valuation_derivation_lem_143 D w δ ((u 0 + u 1) / u 3)
  have hX := aux_le_lem_9753 (w ((u 0 + u 1) / u 3))
  have hT := le_of_valuation_lem_298 w ((u 0 + u 1) / u 3)
  apply le_of_valuation_lem_197
  · exact hT _ _ _ (hL _ _ _ hU h_step_55926 hW).1
      (hX _ _ _ (hS _ _ _ h_step_17493 aux_sym_8842 aux_sym_2752) (hS _ _ _ h_step_48365 aux_sym_9197 aux_sym_2752))
  · exact hT _ _ _ (hL _ _ _ hb hU hW).1
      (hX _ _ _ (hS _ _ _ h_step_6836 aux_sym_5852 aux_sym_8842) (hS _ _ _ aux_sym_2909 aux_sym_9197 aux_sym_8842))
  · exact hT _ _ _ (hL _ _ _ hb hW hW).1
      (hX _ _ _ (hS _ _ _ aux_sym_6041 aux_sym_5852 aux_sym_9197) (hS _ _ _ h_step_24634 aux_sym_9197 aux_sym_9197))
  · exact hT _ _ _ (hL _ _ _ hW hW hW).2.2.1 (by rw [← map_mul]; exact aux_sym_9197)
  · exact hT _ _ _ (hL _ _ _ hb1 hU hW).1
      (hX _ _ _ (hS _ _ _ h_step_48128 aux_sym_4132 aux_sym_8842) (hS _ _ _ aux_sym_2909 aux_sym_9197 aux_sym_8842))
  · exact hT _ _ _ (hL _ _ _ hU hU hU).2.1 (by rw [← map_mul]; exact aux_sym_8842)
  · exact hT _ _ _ (hL _ _ _ hb1 hb hW).1
      (hX _ _ _ (hS _ _ _ h_step_7111 aux_sym_4132 aux_sym_5852) (hS _ _ _ aux_sym_8179 aux_sym_9197 aux_sym_5852))
  · exact hT _ _ _ (hL _ _ _ hb hb hb).2.1 (by rw [← map_mul]; exact aux_sym_5852)

theorem le_of_valuation_lem_295 {F : Type} [Field F] (w : Valuation F Γ) (b E j o : F) (M : Γ)
    (hE : w E ≤ w 2 * max (w j) (w o) * w o) (hj : w (b * j) ≤ M) (ho : w (b * o) ≤ M) :
    w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  have hm : w b * max (w j) (w o) ≤ M := by
    rcases max_choice (w j) (w o) with h | h <;> rw [h, ← map_mul] <;> assumption
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 2 * E) = w b ^ 2 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 2 * (w 2 * max (w j) (w o) * w o) := mul_le_mul_right hE _
    _ = w 2 * ((w b * max (w j) (w o)) * (w b * w o)) := by simp only [sq]; ac_rfl
    _ ≤ w 2 * (M * M) := mul_le_mul_right (mul_le_mul' hm ho') _
    _ = w 2 * M ^ 2 := by rw [sq]

theorem le_of_valuation_lem_289 {F : Type} [Field F] (w : Valuation F Γ) (b E o : F) (M : Γ)
    (hb : w b ≤ 1) (hE : w E ≤ w 2 * w o ^ 2) (ho : w (b * o) ≤ M) :
    w (b ^ 4 * E) ≤ w 2 * M ^ 2 := by
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 4 * E) = w b ^ 4 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 4 * (w 2 * w o ^ 2) := mul_le_mul_right hE _
    _ = w b ^ 2 * (w 2 * (w b * w o) ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ 1 * (w 2 * M ^ 2) :=
        mul_le_mul' (pow_le_one' hb 2) (mul_le_mul_right (pow_le_pow_left' ho' 2) _)
    _ = w 2 * M ^ 2 := one_mul _

theorem aux_le_lem_3841 : aux_sym_9507 → Val fun D u w δ q => aux_sym_7087 D w u →
    w ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * aux_sym_198 D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * aux_sym_198 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * aux_sym_165 D (-u 1 / u 3) * (aux_sym_165 D ((u 0 + u 1) / u 3) - aux_sym_165 D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * aux_sym_198 D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * aux_sym_198 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * aux_sym_165 D ((u 0 + u 1) / u 3) * (aux_sym_165 D ((u 0 + u 1) / u 3) - aux_sym_165 D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (aux_sym_198 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - aux_sym_165 D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))))) ^ 2 := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hL, -, -⟩ := hA
  have h_step_4500 := hL K F D u hu w δ q h2 hap hfr
  obtain ⟨hb1, hb2, hU, h_step_51704, -, -, -, -, h_step_18426, -, h_step_13812⟩ :=
    aux_le_lem_984 K F D u hu w δ q h2 hap hfr hN
  set b := (u 0 + u 1) / u 3 with h_step_48490
  set U := -u 1 / u 3 with h_step_6651
  set M := max (w (b * aux_sym_4775 D δ (u 1 / u 3) b)) (max (w (b * aux_sym_165 D (u 1 / u 3)))
    (w (aux_sym_165 D (u 2 / u 3)))) with h_step_20107
  by_cases aux_sym_989 : b = 0
  · rw [aux_sym_989]; simp
  have h_step_23455 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have h_step_25127 : w b ≤ 1 := le_of_lt hb1
  have hi := (h_step_4500 U b U h_step_23455 aux_sym_989 h_step_23455).2.2.2 h_step_25127 hb2
  have hj := (h_step_4500 b b b aux_sym_989 aux_sym_989 aux_sym_989).2.2.2 h_step_25127 hb2
  have hk := (h_step_4500 b b b aux_sym_989 aux_sym_989 aux_sym_989).2.2.1
  have e1 := le_of_valuation_lem_295 w b _ _ _ M hi h_step_18426 hU
  have e2 := le_of_valuation_lem_295 w b _ _ _ M hj h_step_13812 h_step_51704
  have aux_sym_7858 := le_of_valuation_lem_289 w b _ _ M h_step_25127 hk h_step_51704
  rw [map_div₀, map_pow, hb2, one_pow, div_one]
  exact Valuation.map_add_le w (Valuation.map_add_le w e1 e2) aux_sym_7858

theorem le_of_valuation_lem_318 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (hx : w x ≤ 1) :
    w (1 + 2 * x + 3 * x ^ 2 + x ^ 3) ≤ 1 := by
  have e : (1 + 2 * x + 3 * x ^ 2 + x ^ 3 : F) =
      1 + (x + x) + (x ^ 2 + x ^ 2 + x ^ 2) + x ^ 3 := by ring
  have h2 : w (x ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 2
  have h3 : w (x ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 3
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (le_of_eq w.map_one) ?_) ?_) h3
  · exact w.map_add_le hx hx
  · exact w.map_add_le (w.map_add_le h2 h2) h2

theorem le_of_valuation_lem_285 {F : Type} [Field F] (w : Valuation F Γ) (q : F → F) (g : F)
    (hb : ∀ g, w (q g) ≤ w g ^ 2) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have hpos : 0 < w g ^ 2 := pow_pos ((Valuation.pos_iff w).mpr hg) 2
  rw [map_div₀, map_pow, div_le_iff₀ hpos, one_mul]
  exact hb g

theorem le_of_valuation_lem_300 {F : Type} [Field F] (w : Valuation F Γ)
    (b aux_sym_1670 aux_sym_6407 j h_step_4302 aux_sym_4014 P A : F) (M : Γ) (hb : w b ≤ 1) (h1b : w (1 + b) = 1)
    (hU : w (b * aux_sym_1670) ≤ M) (h_step_55938 : w (b * aux_sym_6407) ≤ M) (hj : w (b * j) ≤ M)
    (h_step_7095 : w h_step_4302 ≤ 1) (hQb : w aux_sym_4014 ≤ 1) (hP : b * (aux_sym_1670 - aux_sym_6407) = -P) (hA : w (P * aux_sym_1670) = w A) :
    w (-2 * (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * aux_sym_1670 * (aux_sym_1670 - aux_sym_6407) +
      b ^ 2 * (1 + b) ^ 2 * aux_sym_6407 ^ 2 + b ^ 3 * (j ^ 2 + h_step_4302 * aux_sym_6407 ^ 2 + aux_sym_4014 * aux_sym_1670 ^ 2 + aux_sym_1670 * aux_sym_6407)) /
      (1 + b) ^ 2) ≤ w 2 * max (w A) (M ^ 2) := by
  have e : b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * aux_sym_1670 * (aux_sym_1670 - aux_sym_6407) +
      b ^ 2 * (1 + b) ^ 2 * aux_sym_6407 ^ 2 + b ^ 3 * (j ^ 2 + h_step_4302 * aux_sym_6407 ^ 2 + aux_sym_4014 * aux_sym_1670 ^ 2 + aux_sym_1670 * aux_sym_6407) =
      -((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * (P * aux_sym_1670)) + ((1 + b) ^ 2 * (b * aux_sym_6407) ^ 2 +
        (b * (b * j) ^ 2 + b * h_step_4302 * (b * aux_sym_6407) ^ 2 + b * aux_sym_4014 * (b * aux_sym_1670) ^ 2 +
          b * (b * aux_sym_1670) * (b * aux_sym_6407))) := by
    linear_combination ((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * aux_sym_1670) * hP
  have hM2 : ∀ x y : F, w x ≤ M → w y ≤ M → w (x * y) ≤ M ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]; exact mul_le_mul' hx hy
  have hsq : ∀ c : F, w c ≤ M → w (c ^ 2) ≤ M ^ 2 := fun c hc => by
    rw [map_pow]; exact pow_le_pow_left' hc 2
  have h_step_43635 : ∀ c : F, w c ≤ M ^ 2 → w (b * c) ≤ M ^ 2 := fun c hc => by
    rw [map_mul]; exact (mul_le_mul' hb hc).trans (by rw [one_mul])
  have h_step_10494 : ∀ Q c : F, w Q ≤ 1 → w c ≤ M → w (b * Q * c ^ 2) ≤ M ^ 2 := fun Q c hQ hc => by
    rw [mul_assoc]; refine h_step_43635 _ ?_
    rw [map_mul]; refine (mul_le_mul' hQ (hsq c hc)).trans ?_
    rw [one_mul]
  have hX : w (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * aux_sym_1670 * (aux_sym_1670 - aux_sym_6407) +
      b ^ 2 * (1 + b) ^ 2 * aux_sym_6407 ^ 2 + b ^ 3 * (j ^ 2 + h_step_4302 * aux_sym_6407 ^ 2 + aux_sym_4014 * aux_sym_1670 ^ 2 + aux_sym_1670 * aux_sym_6407)) ≤
      max (w A) (M ^ 2) := by
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [Valuation.map_neg, map_mul, ← hA]
      exact ((mul_le_mul' (le_of_valuation_lem_318 w b hb) le_rfl).trans (by rw [one_mul])).trans
        (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine w.map_add_le ?_ ?_
      · rw [map_mul, map_pow, h1b, one_pow, one_mul]
        exact hsq _ h_step_55938
      · refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
        · exact h_step_43635 _ (hsq _ hj)
        · exact h_step_10494 h_step_4302 _ h_step_7095 h_step_55938
        · exact h_step_10494 aux_sym_4014 _ hQb hU
        · rw [mul_assoc]; exact h_step_43635 _ (hM2 _ _ hU h_step_55938)
  rw [map_div₀, map_pow, h1b, one_pow, div_one, map_mul, Valuation.map_neg]
  exact mul_le_mul' le_rfl hX

theorem aux_le_lem_1884 : Val fun D u w δ q => aux_sym_7087 D w u →
    w (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * aux_sym_165 D (-u 1 / u 3) * (aux_sym_165 D (-u 1 / u 3) - aux_sym_165 D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * aux_sym_165 D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * aux_sym_198 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * max (w (u 0 / u 3 * aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1)))
        ((max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))))) ^ 2) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, h_step_24876, h_step_5851, h_step_51704, -, h_step_18426, -⟩ := aux_le_lem_984 K F D u hu w δ q h2 hap hfr hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have aux_sym_3145 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_23455 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have aux_sym_989 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero aux_sym_3145 h3
  have hP : (u 0 + u 1) / u 3 * (aux_sym_165 D (-u 1 / u 3) - aux_sym_165 D ((u 0 + u 1) / u 3)) =
      -(u 0 / u 3 * aux_sym_165 D (u 0 / u 1)) := by
    unfold aux_sym_165
    simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
    field_simp
    ring
  have hA : w (u 0 / u 3 * aux_sym_165 D (u 0 / u 1) * aux_sym_165 D (-u 1 / u 3)) =
      w (u 0 / u 3 * aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1)) := by
    have h_step_30176 : aux_sym_165 D (-u 1 / u 3) = aux_sym_165 D (u 1 / u 3) := by
      unfold aux_sym_165; rw [neg_div, map_neg, neg_div_neg_eq]
    rw [h_step_30176, mul_right_comm]
  unfold aux_sym_198
  exact le_of_valuation_lem_300 w _ _ _ _ _ _ _ _ _ hb1.le h_step_24876 h_step_5851 h_step_51704 h_step_18426
    (le_of_valuation_lem_285 w q _ hfr.bound h_step_23455) (le_of_valuation_lem_285 w q _ hfr.bound aux_sym_989) hP hA

theorem eq_of_derivation_lem_277 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_9970 D u) :
    (u 0 + u 1) * aux_sym_165 D (u 1 / u 3) = -(u 0 * aux_sym_165 D (u 0 / u 1) + u 2 * aux_sym_165 D (u 2 / u 3)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    field_simp
    linear_combination e
  have hD : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    have e := congrArg D hs
    rwa [D.map_add, D.map_add, D.map_neg, D.map_one_eq_zero, neg_zero] at e
  have hl := D.leibniz (u 0 / u 1) (u 1 / u 3)
  rw [show u 0 / u 1 * (u 1 / u 3) = u 0 / u 3 by field_simp, smul_eq_mul, smul_eq_mul] at hl
  have he : D (u 0 / u 1) = (D (u 0 / u 3) - u 0 / u 1 * D (u 1 / u 3)) * (u 3 / u 1) := by
    rw [hl]
    field_simp
    ring
  have key : (u 0 + u 1) * aux_sym_165 D (u 1 / u 3) + (u 0 * aux_sym_165 D (u 0 / u 1) + u 2 * aux_sym_165 D (u 2 / u 3)) =
      u 3 * (D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3)) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_165
    rw [he]
    field_simp
    ring
  rw [hD, mul_zero] at key
  linear_combination key

theorem eq_of_valuation_lem_405 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (hb : w b = 1) :
    w (a * b) = w a := by
  rw [map_mul, hb, mul_one]

theorem eq_of_valuation_derivation_lem_163 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k : Fin 4) (hk : aux_sym_4 w u = w (u k)) :
    pp D w u i j = w (u i * u j * aux_sym_165 D (u i / u j) ^ 7 / u k ^ 2) := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [hk, map_div₀, map_pow]

theorem aux_le_lem_8019 : Val fun D u w δ _ => aux_sym_7087 D w u →
    aux_sym_344 w u (u 0 / u 3 * aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) / u 0) ≤ aux_sym_5278 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ hN
  obtain ⟨-, hb1, h_step_52102⟩ := hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have aux_sym_8036 : ∀ i, w (u i) ≠ 0 := fun i h => hu.ne i ((Valuation.zero_iff w).1 h)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have aux_sym_3145 : w (u 0) = w (u 1) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 1) (y := u 0 + u 1)
      (by rwa [Valuation.map_neg])
    rwa [show -u 1 + (u 0 + u 1) = u 0 by ring, Valuation.map_neg] at e
  have h_step_46026 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have h23 : w (u 2) = w (u 3) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 3) (y := u 2 + u 3)
      (by rwa [Valuation.map_neg, h_step_46026, Valuation.map_neg])
    rwa [show -u 3 + (u 2 + u 3) = u 2 by ring, Valuation.map_neg] at e
  have h_step_28835 : w (u 1 / u 0) = 1 := by rw [map_div₀, aux_sym_3145, div_self (aux_sym_8036 1)]
  have h_step_3050 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self (aux_sym_8036 3)]
  have hnA : aux_sym_4 w u = max (w (u 1)) (w (u 3)) := by
    apply le_antisymm
    · unfold aux_sym_5167.AuxNs3564.aux_sym_4
      refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [aux_sym_3145, h23]
    · exact max_le (aux_sym_896 w u 1) (aux_sym_896 w u 3)
  have hep : ∀ i j, pp D w u i j ≤ aux_sym_2 D w u := fun i j => by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have aux_sym_10234 : (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 ≤ aux_sym_5278 D w δ u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7 ≤
      aux_sym_5278 D w δ u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hX : aux_sym_344 w u (u 0 / u 3 * aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) / u 0) =
      w ((u 0 * aux_sym_165 D (u 0 / u 1)) ^ 7 *
        (u 1 ^ 2 * u 2 ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_344
    rw [Fin.prod_univ_four]
    congr 2
    field_simp
  rw [hX]
  rcases le_or_gt (w (u 1)) (w (u 3)) with h_step_30175 | hga
  · have hk : aux_sym_4 w u = w (u 3) := by rw [hnA, max_eq_right h_step_30175]
    refine le_trans (pow_le_pow_left'      ?_ 7) aux_sym_10234
    calc w ((u 0 * aux_sym_165 D (u 0 / u 1)) ^ 7 *
          (u 1 ^ 2 * u 2 ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
        = w (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 3 ^ 2 *
          (u 0 * u 1 * aux_sym_165 D (u 0 / u 1) ^ 7 / u 3 ^ 2) * (u 2 / u 3) ^ 2) := by
          congr 1
          field_simp
      _ = pp D w u 1 3 * pp D w u 0 1      := by
          rw [eq_of_valuation_lem_405 w _ ((u              2 / u 3) ^ 2) (by rw [map_pow, h_step_3050, one_pow]),
            eq_of_valuation_derivation_lem_163 D w u 1                3 3 hk, eq_of_valuation_derivation_lem_163 D w u 0 1 3 hk, ← map_mul]
      _ ≤ aux_sym_2 D w u * aux_sym_6 D w u := mul_le_mul' (hep 1 3) (le_max_left _ _)
  · have hk : aux_sym_4 w u = w (u 1) := by rw [hnA, max_eq_left hga.le]
    have aux_sym_9897 : aux_sym_43 w u = w (u 3 / u 1) := by
      unfold aux_sym_5167.AuxNs3564.aux_sym_43
      rw [aux_sym_3145, h23, max_self, max_self, min_eq_right hga.le, hk, map_div₀]
    have aux_sym_8526 := eq_of_derivation_lem_277 D u            hu
    rcases le_or_gt (w (u 0 * aux_sym_165 D (u 0 / u 1))) (w (u 2 * aux_sym_165 D (u 2 / u 3))) with hle | hlt
    · refine le_trans (pow_le_pow_left'    ?_ 7) aux_sym_10234
      have h_step_41736 : w (u 3 / u 1) ≤ 1     := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2  (aux_sym_8036 1))).2 hga.le
      calc w ((u 0 * aux_sym_165 D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w ((u 0 * aux_sym_165 D (u 0 / u 1)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := map_mul _ _ _
        _ ≤ w ((u 2 * aux_sym_165 D (u 2 / u 3)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := by
            refine mul_le_mul' ?_ le_rfl
            rw [map_pow, map_pow]
            exact pow_le_pow_left' hle     7
        _ = w ((u 2 * aux_sym_165 D (u 2 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) :=
            (map_mul _ _ _).symm
        _ = w (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
            ((u 1 / u 0) ^ 6 * (u 2 /      u 3) ^ 8) * (u 3 / u 1)) := by
            congr 1
            field_simp
        _ = w (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 1 ^ 2)) * w (u 3 / u 1) := by
            rw [map_mul w (u 1 * u 3 *     aux_sym_165 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
              (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
              ((u 1 / u 0) ^ 6 * (u 2      / u 3) ^ 8)) (u 3 / u 1)]
            rw [eq_of_valuation_lem_405 w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 8)
              (by rw [map_mul, map_pow,    map_pow, h_step_28835, h_step_3050, one_pow, one_pow, one_mul])]
        _ ≤ w (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 1 ^ 2)) := mul_le_of_le_one_right' h_step_41736
        _ = pp D w u 1 3 * pp D w u 2      3 := by
            rw [eq_of_valuation_derivation_lem_163 D w                u 1 3 1 hk, eq_of_valuation_derivation_lem_163 D w u 2 3 1 hk, ← map_mul]
        _ ≤ aux_sym_2 D w u * aux_sym_6 D w u := mul_le_mul' (hep 1 3) (le_max_right _ _)
    · have h_step_43160 : w ((u 0 + u 1) * aux_sym_165 D (u 1 / u 3)) = w (u 0 * aux_sym_165 D (u 0 / u 1)) := by
        rw [aux_sym_8526, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w hlt]
      refine le_trans (pow_le_pow_left'    ?_ 7) hz2
      calc w ((u 0 * aux_sym_165 D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w (((u 0 + u 1) * aux_sym_165 D (u 1 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) := by
            rw [map_mul, map_mul, map_pow, map_pow, h_step_43160]
        _ = w (((u 0 + u 1) / u 1) ^ 7     * (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 1 ^ 2) ^ 2 /
            (u 3 / u 1) ^ 5 * ((u 1 /      u 0) ^ 6 * (u 2 / u 3) ^ 2)) := by
            congr 1
            field_simp
        _ = (w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * pp D w u 1 3 ^ 2 / aux_sym_43 w u ^ 5 := by
            rw [eq_of_valuation_lem_405 w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 2)
              (by rw [map_mul, map_pow,    map_pow, h_step_28835, h_step_3050, one_pow, one_pow, one_mul]),
              eq_of_valuation_derivation_lem_163 D w u                1 3 1 hk, aux_sym_9897, hk]
            simp only [map_div₀, map_mul,  map_pow]
        _ ≤ (w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5 := by
            simp only [div_eq_mul_inv]
            exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (hep 1 3) 2)) le_rfl

theorem aux_le_lem_9786 : Val fun D u w δ _ => aux_sym_7087 D w u →
    aux_sym_344 w u (((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 / u 0) ≤
      aux_sym_5278 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have aux_sym_3145 : w (u 0) = w (u 1) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    calc w (u 0) = w ((u 0 + u 1) + -u 1) := congrArg w e
      _ = w (-u 1) := Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg]; exact hN.2.1)
      _ = w (u 1) := Valuation.map_neg _ _
  have hz : aux_sym_6248 D w δ u ^ 14 ≤ aux_sym_5278 D w δ u := by
    unfold aux_sym_5278
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine le_trans ?_ hz
  simp only [aux_sym_6248, hN, ↓reduceIte]
  have hE : (∏ i, u i) ^ 2 * (((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 /
      u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * aux_sym_8883 D δ u ^ 14 * (u 1 ^ 14 / u 0 ^ 8) := by
    unfold aux_sym_8883
    field_simp
  have ha : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr hu0
  have aux_sym_10106 : w (u 1) ^ 14 / w (u 0) ^ 8 = w (u 0) ^ 6 := by
    rw [← aux_sym_3145, show (14 : ℕ) = 6 + 8 from rfl, pow_add, mul_div_assoc,
      div_self (pow_ne_zero _ ha), mul_one]
  unfold aux_sym_344
  rw [hE, map_mul, map_mul, map_div₀, map_pow, map_pow, map_pow, map_pow, aux_sym_10106, map_mul, map_pow]
  have hle : w (u 0) ^ 6 ≤ aux_sym_4 w u ^ 6 := pow_le_pow_left' (aux_sym_896 w u 0) 6
  calc (w (∏ i, u i) ^ 2 * w (aux_sym_8883 D δ u) ^ 14 * w (u 0) ^ 6) ^ 7
      ≤ (w (∏ i, u i) ^ 2 * w (aux_sym_8883 D δ u) ^ 14 * aux_sym_4 w u ^ 6) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right hle _) 7
    _ = (w (∏ i, u i) * w (aux_sym_8883 D δ u) ^ 7 * aux_sym_4 w u ^ 3) ^ 14 := by
        simp only [mul_pow, ← pow_mul]

theorem aux_le_lem_7206 (a c e : Γ) (h_step_15935 : e ≤ a) (aux_sym_7728 : e ≤ c) :
    e ^ 7 * max a c ^ 6 * min a c ^ 5 ≤ a ^ 6 * c ^ 12 := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, min_eq_left h]
    have h7 : e ^ 7 ≤ a * c ^ 6 := by
      rw [pow_succ']
      exact (mul_le_mul_left h_step_15935 _).trans (mul_le_mul_right (pow_le_pow_left' aux_sym_7728 6) _)
    calc e ^ 7 * c ^ 6 * a ^ 5 ≤ a * c ^ 6 * c ^ 6 * a ^ 5 :=
          mul_le_mul_left (mul_le_mul_left h7 _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · rw [max_eq_left h, min_eq_right h]
    calc e ^ 7 * a ^ 6 * c ^ 5 ≤ c ^ 7 * a ^ 6 * c ^ 5 :=
          mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' aux_sym_7728 7) _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem aux_le_lem_4628 (a c e l : Γ) (ha : a ≠ 0) (hc : c ≠ 0) (h_step_15935 : e ≤ a)
    (aux_sym_7728 : e ≤ c) :
    (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a ≤
      (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 := by
  rcases eq_or_ne l 0 with hl | hl
  · simp [hl]
  rcases eq_or_ne e 0 with he | he
  · simp [he]
  have hN : max a c ≠ 0 := by rcases max_choice a c with h | h <;> rw [h] <;> assumption
  have hm : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have e1 : (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a =
      e ^ 14 * l ^ 14 / (a ^ 4 * c ^ 10) := by
    field_simp
  have e2 : (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 =
      e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 / (max a c ^ 6 * min a c ^ 5) := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (zero_lt_iff.2 (by simp [ha, hc]))
    (zero_lt_iff.2 (by simp [hN, hm]))]
  calc e ^ 14 * l ^ 14 * (max a c ^ 6 * min a c ^ 5)
      = e ^ 7 * l ^ 14 * (e ^ 7 * max a c ^ 6 * min a c ^ 5) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ e ^ 7 * l ^ 14 * (a ^ 6 * c ^ 12) := mul_le_mul_right (aux_le_lem_7206 a c e h_step_15935 aux_sym_7728) _
    _ = e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 * (a ^ 4 * c ^ 10) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem aux_le_lem_6674 : Val fun D u w δ _ => aux_sym_7087 D w u →
    aux_sym_344 w u (((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3)) ^ 2 / u 0) ≤ aux_sym_5278 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, aux_sym_3145, h_step_12017⟩ := hN
  have aux_sym_4074 : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h_step_39727 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w aux_sym_3145]
  have h_step_23490 : w (u 2) = w (u 3) := by
    have : u 2 = (u 2 + u 3) - u 3 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w (by rw [aux_sym_4074, Valuation.map_neg]; exact h_step_12017)]
  have hnA : aux_sym_5167.AuxNs3564.aux_sym_4 w u = max (w (u 1)) (w (u 3)) := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_4
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [h_step_39727, h_step_23490]
    · exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have aux_sym_9897 : aux_sym_5167.AuxNs3564.aux_sym_43 w u = min (w (u 1)) (w (u 3)) / aux_sym_5167.AuxNs3564.aux_sym_4 w u := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [h_step_39727, h_step_23490, max_self, max_self]
  have hep : aux_sym_5167.aux_sym_6426.pp D w u 1 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  unfold aux_sym_5167.aux_sym_6426.pp at hep
  unfold aux_sym_344 aux_sym_5167.aux_sym_6426.aux_sym_5278
  refine le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' ?_ 7))
  have h_step_20194 : w (u 1) * w (u 3) * w (aux_sym_165 D (u 1 / u 3)) ^ 7 / max (w (u 1)) (w (u 3)) ^ 2 ≤
      aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
    rw [← hnA]
    simpa only [map_mul, map_pow] using hep
  rw [aux_sym_9897, hnA]
  calc _ = (w (u 1) * w (u 1) * w (u 3) * w (u 3)) ^ 2 *
        ((w (u 0 + u 1) / w (u 3) * w (aux_sym_165 D (u 1 / u 3))) ^ 2 / w (u 1)) ^ 7 / w (u 1) := by
        simp only [Fin.prod_univ_four, map_mul, map_div₀, map_pow, h_step_39727, h_step_23490]
    _ ≤ _ := aux_le_lem_4628 _ _ _ _ ((map_ne_zero w).2 (hu.ne 1))
        ((map_ne_zero w).2 (hu.ne 3))
        aux_sym_3145.le h_step_12017.le
    _ ≤ _ := by
        simp only [div_eq_mul_inv]
        have h2 := pow_le_pow_left' (by simpa only [div_eq_mul_inv] using h_step_20194) 2
        exact mul_le_mul_left (mul_le_mul_right h2 _) _

theorem eq_of_valuation_lem_248 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h_step_42554 : w (u 1) = w (u 0)) (h23 : w (u 2) = w (u 3)) :
    aux_sym_4 w u = max (w (u 0)) (w (u 3)) := by
  apply le_antisymm
  · unfold aux_sym_4
    refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [h_step_42554, h23]
  · unfold aux_sym_4
    exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))

theorem eq_of_derivation_lem_528 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (h0 : u 0 ≠ 0)
    (h1 : u 1 ≠ 0) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0) :
    -u 2 * aux_sym_165 D (u 2 / u 3) = (u 0 + u 1) * aux_sym_165 D (u 1 / u 3) + u 0 * aux_sym_165 D (u 0 / u 1) := by
  have e : u 2 / u 3 = -1 - u 1 / u 3 - u 0 / u 1 * (u 1 / u 3) := by
    field_simp
    linear_combination hs
  have hD : D (u 2 / u 3) =
      -D (u 1 / u 3) - (u 0 / u 1 * D (u 1 / u 3) + u 1 / u 3 * D (u 0 / u 1)) := by
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    ring
  unfold aux_sym_165
  rw [hD]
  field_simp
  ring

theorem aux_le_lem_1705 : Val fun D u w δ _ => aux_sym_7087 D w u →
    aux_sym_344 w u (aux_sym_165 D (u 2 / u 3) ^ 2 / u 0) ≤ aux_sym_5278 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hb1, h_step_52102⟩ := hN
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have aux_sym_8036 := hu.ne
  have h_step_42554 : w (u 1) = w (u 0) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rw [add_sub_cancel_right] at this
    exact this.symm
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = -(u 0 + u 1) - u 3 by linear_combination hs]
    exact Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])
  have h_step_15790 : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (aux_sym_8036 i)
  have hA := eq_of_valuation_lem_248 w u h_step_42554 h23
  have aux_sym_10234 : (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 ≤ aux_sym_5278 D w δ u := by
    unfold aux_sym_5278
    exact le_max_of_le_left (le_max_left _ _)
  have hep : ∀ i j, pp D w u i j ≤ aux_sym_2 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  unfold aux_sym_344
  rw [Fin.prod_univ_four]
  rcases le_or_gt (w (u 3)) (w (u 0)) with hle | hlt
  · have hA' : aux_sym_4 w u = w (u 0) := by rw [hA, max_eq_left hle]
    have e : (u 0 * u 1 * u 2 * u 3) ^      2 * (aux_sym_165 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
        (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 * (u 1 / u 0) ^ 2 := by
      field_simp [aux_sym_8036 0]
    have hp : w (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      unfold pp
      rw [hA', Valuation.map_div, Valuation.map_pow]
    have h1 : w (u 1 / u 0) = 1 := by rw    [Valuation.map_div, h_step_42554, div_self (h_step_15790 0)]
    rw [e, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hp, h1, one_pow, mul_one]
    refine le_trans (pow_le_pow_left' ?_    7) aux_sym_10234
    rw [sq]
    exact mul_le_mul' (hep 2 3) (le_max_right _ _)
  · have hA' : aux_sym_4 w u = w (u 3) := by rw [hA, max_eq_right hlt.le]
    by_cases ho : aux_sym_165 D (u 2 / u 3) = 0
    · rw [ho]
      simp
    have aux_sym_8526 := eq_of_derivation_lem_528 D u hs          (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 2) (aux_sym_8036 3)
    have aux_sym_7917 : w (u 2 * aux_sym_165 D (u 2 / u 3)) ≤
        max (w ((u 0 + u 1) * aux_sym_165 D (u 1 / u 3))) (w (u 0 * aux_sym_165 D (u 0 / u 1))) := by
      rw [← Valuation.map_neg, ← neg_mul,   aux_sym_8526]
      exact Valuation.map_add w _ _
    have hpos : w (u 2 * aux_sym_165 D (u 2 / u 3)) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (mul_ne_zero (aux_sym_8036 2) ho)
    have h_step_47541 : 0 < w (u 2 * aux_sym_165 D (u 2 / u 3)) := lt_of_le_of_ne zero_le (Ne.symm hpos)
    have h32 : w (u 3 / u 2) = 1 := by      rw [Valuation.map_div, h23, div_self (h_step_15790 3)]
    have h_step_26305 : 0 < w (u 3) := lt_of_le_of_ne zero_le (Ne.symm (h_step_15790 3))
    rcases le_max_iff.1 aux_sym_7917 with hc | hc
    · have hL : aux_sym_165 D (u 1 / u 3) ≠ 0 := by
        rintro hL
        rw [hL, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have aux_sym_3145 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (aux_sym_165 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          ((u 0 + u 1) / u 3) ^ 7 * (u      1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5 *
          (u 2 * aux_sym_165 D (u 2 / u 3) / ((u 0 + u 1) * aux_sym_165 D (u 1 / u 3))) ^ 14 *
          ((u 0 + u 1) / u 3) ^ 6 * ((u     0 + u 1) / u 0) * (u 3 / u 2) ^ 12 := by
        field_simp [aux_sym_8036 0, aux_sym_8036 1, aux_sym_8036 2, aux_sym_8036 3]
      have aux_sym_1733 : w (u 2 * aux_sym_165 D (u 2 / u 3) / ((u 0 + u 1) * aux_sym_165 D (u 1 / u 3))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  h_step_47541 hc)).2 hc
      have aux_sym_9191 : w ((u 0 + u 1) / u 3) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ h_step_26305).2 h_step_52102.le
      have aux_sym_6602 : w ((u 0 + u 1) / u 0) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_le_of_ne  zero_le (Ne.symm (h_step_15790 0)))).2
          ((Valuation.map_add w _ _).trans  (by rw [h_step_42554, max_self]))
      have hY : w (((u 0 + u 1) / u 3)      ^ 7 * (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5) =
          (w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * pp D w u 1 3 ^ 2 / (w (u 0) / w (u 3)) ^ 5 := by
        unfold pp
        rw [hA']
        simp only [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
      have aux_sym_9897 : aux_sym_43 w u = w (u 0) / w (u 3) := by
        unfold aux_sym_43
        rw [h_step_42554, h23, max_self, max_self, min_eq_left hlt.le, hA']
      have aux_sym_799 : ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7 ≤
          aux_sym_5278 D w δ u := by
        unfold aux_sym_5278
        exact le_max_of_le_left (le_max_right _ _)
      refine le_trans (pow_le_pow_left'     ?_ 7) aux_sym_799
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, hY, aux_sym_9897]
      refine le_trans (mul_le_one' (mul_le_one' (mul_le_one' le_rfl (pow_le_one' aux_sym_1733 14))
        (pow_le_one' aux_sym_9191 6)) aux_sym_6602) ?_
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hep 1 3) 2) _) _
    · have hO : aux_sym_165 D (u 0 / u 1) ≠ 0 := by
        rintro hO
        rw [hO, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (aux_sym_165 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 3 ^ 2 *
            (u 0 * u 1 * aux_sym_165 D (u 0 / u 1) ^ 7 / u 3 ^ 2) *
          (u 2 * aux_sym_165 D (u 2 / u 3) / (u 0 * aux_sym_165 D (u 0 / u 1))) ^ 7 *
          (u 1 / u 3) * (u 3 / u 2) ^ 6     := by
        field_simp [aux_sym_8036 0, aux_sym_8036 1, aux_sym_8036 2, aux_sym_8036 3]
      have aux_sym_1733 : w (u 2 * aux_sym_165 D (u 2 / u 3) / (u 0 * aux_sym_165 D (u 0 / u 1))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  h_step_47541 hc)).2 hc
      have h_step_50178 : w (u 1 / u 3) ≤ 1 := by
        rw [Valuation.map_div, h_step_42554]
        exact (div_le_one₀ h_step_26305).2 hlt.le
      have h_step_13305 : w (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 3 ^ 2) = pp D w u 2 3 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      have h_step_16741 : w (u 0 * u 1 * aux_sym_165 D (u 0 / u 1) ^ 7 / u 3 ^ 2) = pp D w u 0 1 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      refine le_trans (pow_le_pow_left'     ?_ 7) aux_sym_10234
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, h_step_13305, h_step_16741]
      refine le_trans (mul_le_one' (mul_le_one' le_rfl (pow_le_one' aux_sym_1733 7)) h_step_50178) ?_
      exact mul_le_mul' (hep 2 3) (le_max_left _ _)

end AuxNs1825

theorem aux_le_lem_2265 : aux_sym_9507 → Val fun D u w δ q => aux_sym_7087 D w u →
    w (aux_sym_1012 D δ q u - aux_sym_1012 D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * max
      (w (u 0 / u 3 * aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1)))
      (max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ^ 2) := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  rw [AuxNs1825.aux_eq_lem_13911 K F D u hu δ q]
  have hE := AuxNs1825.aux_le_lem_4856 hA K F D u hu w δ q h2 hap hfr hN
  have hF := AuxNs1825.aux_le_lem_3841 hA K F D u hu w δ q h2 hap hfr hN
  have hG := AuxNs1825.aux_le_lem_1884 K F D u hu w δ q h2 hap hfr hN
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) hG)
  · rw [Valuation.map_neg]
    exact hE.trans (mul_le_mul_right (le_max_right _ _) _)
  · exact hF.trans (mul_le_mul_right (le_max_right _ _) _)


theorem AuxNs1825 : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => aux_sym_7087 D w u →
    aux_sym_344 w u (aux_sym_1012 D δ q u / u 0 - aux_sym_1012 D δ q (u ∘ Equiv.swap 2 3) / u 0) ≤ w 2 ^ 49 * aux_sym_5278 D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hΔ := aux_le_lem_2265 hA K F D u hu w δ q h2 hap hfr hN
  rw [← sub_div]
  have key : ∀ m : F, w (aux_sym_1012 D δ q u - aux_sym_1012 D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * w m →
      aux_sym_344 w u (m / u 0) ≤ aux_sym_5278 D w δ u →
      aux_sym_344 w u ((aux_sym_1012 D δ q u - aux_sym_1012 D δ q (u ∘ Equiv.swap 2 3)) / u 0) ≤ w 2 ^ 49 * aux_sym_5278 D w δ u :=
    fun m h1 h3 => (le_of_valuation_lem_332 w u _ m h1).trans (mul_le_mul_right h3 _)
  rcases le_total (max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ^ 2)
      (w (u 0 / u 3 * aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1))) with hx | hx
  · rw [max_eq_left hx] at hΔ
    exact key _ hΔ (AuxNs1825.aux_le_lem_8019 K F D u hu w δ q h2 hap hfr hN)
  · rw [max_eq_right hx] at hΔ
    rcases max_choice (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) with hj | hj
    · rw [hj, ← map_pow] at hΔ
      exact key _ hΔ (AuxNs1825.aux_le_lem_9786 K F D u hu w δ q h2 hap hfr hN)
    · rw [hj] at hΔ
      rcases max_choice (w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))
        with hc | hc
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (AuxNs1825.aux_le_lem_6674 K F D u hu w δ q h2 hap hfr hN)
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (AuxNs1825.aux_le_lem_1705 K F D u hu w δ q h2 hap hfr hN)

theorem eq_zero_of_valuation_lem_21 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (map_eq_zero w).1 (le_antisymm h zero_le)

theorem le_of_valuation_lem_437 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at h
    rwa [sub_self, zero_sub, Valuation.map_neg] at h
  refine ⟨h1, ?_⟩
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, map_one, max_self, mul_one] at h
  rw [show δ (-1) = -(δ 0 - δ 1 - δ (-1)) - δ 1 by rw [eq_zero_of_valuation_lem_21 hap]; ring]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem aux_ne_zero_lem_533 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (show (2 : K) ≠ 0 from two_ne_zero)
  rwa [map_ofNat, map_zero] at h

theorem eq_of_derivation_lem_192 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_zero_of_derivation_lem_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) : aux_sym_165 D 1 = 0 := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_165
  rw [Derivation.map_one_eq_zero, zero_div]

theorem eq_of_derivation_lem_708 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : aux_sym_165 D (1 / g) = -aux_sym_165 D g := by
  have h := D.leibniz g (1 / g)
  rw [mul_one_div_cancel hg, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold aux_sym_5167.aux_sym_6426.aux_sym_165
  rw [div_div_eq_mul_div, div_one]
  linear_combination (-1 : F) * h

theorem eq_of_derivation_lem_87 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : aux_sym_4775 D δ h g = -aux_sym_4775 D δ g h := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_4775 aux_sym_5167.AuxNs3564.symbol
  ring

theorem eq_zero_of_derivation_lem_42 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : aux_sym_4775 D δ g g = 0 := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_4775 aux_sym_5167.AuxNs3564.symbol
  simp

theorem eq_of_derivation_lem_513 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_198
  rw [eq_of_derivation_lem_87 D δ g h]
  ring

theorem aux_le_lem_847 {x y c d : Γ} (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≤ d * c) :
    x * y / c / d ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.2 hd), div_le_iff₀ (zero_lt_iff.2 hc)]
  calc x * y ≤ d * c * y := mul_le_mul_left hx y
    _ = y * d * c := by rw [mul_comm, ← mul_assoc]

theorem le_of_valuation_derivation_lem_366 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h_step_15702 : (2 : F) ≠ 0) (c h : F)
    (hc : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (aux_sym_4775 D δ c h) ≤ w (aux_sym_165 D h) := by
  have e : aux_sym_4775 D δ c h = δ c * aux_sym_165 D h / c / 2 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_4775 aux_sym_5167.AuxNs3564.symbol aux_sym_5167.aux_sym_6426.aux_sym_165
    simp only [hc, mul_zero, sub_zero]
    ring
  rw [e, map_div₀, map_div₀, map_mul, hwc]
  exact aux_le_lem_847 one_ne_zero ((Valuation.ne_zero_iff w).2 h_step_15702) (by rwa [mul_one])

theorem le_of_valuation_derivation_lem_61 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h_step_15702 : (2 : F) ≠ 0) (g g' h : F) (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) ≤ w (aux_sym_165 D h) := by
  have e : aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) * aux_sym_165 D h / (g * g') / 2 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_4775 aux_sym_5167.AuxNs3564.symbol aux_sym_5167.aux_sym_6426.aux_sym_165
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_div₀, map_mul]
  exact aux_le_lem_847 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    ((Valuation.ne_zero_iff w).2 h_step_15702) (by rw [map_mul]; exact hap.mul g g')

theorem le_of_valuation_lem_161 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hy : w y ≤ T) (hz : w z ≤ T) : w x ≤ T := by
  rw [show x = x - y - z + y + z by ring]
  exact Valuation.map_add_le w (Valuation.map_add_le w h hy) hz

theorem le_of_valuation_lem_384 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hx : w x ≤ T) (hy : w y ≤ T) : w z ≤ T := by
  rw [show z = x - y - (x - y - z) by ring]
  exact Valuation.map_sub_le w (Valuation.map_sub_le w hx hy) h

theorem le_of_valuation_derivation_lem_398 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : AuxStruct248 w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) : w (aux_sym_198 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hj : w (aux_sym_4775 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hg' : w (aux_sym_165 D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (aux_sym_165 D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow,
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx))), one_mul]
    exact hfr.bound x
  unfold aux_sym_5167.aux_sym_6426.aux_sym_198
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq g hg)) (pow_le_pow_left' hh' 2)
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq h hh)) (pow_le_pow_left' hg' 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hg' hh'

theorem le_of_valuation_derivation_lem_186 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {g h : F} {T : Γ}
    (hj : w (aux_sym_4775 D δ g h) ≤ T) (hg : w (aux_sym_165 D g) ≤ T) (hh : w (aux_sym_165 D h) ≤ T) :
    size D w δ g h ≤ T :=
  max_le hj (max_le hg hh)

theorem le_of_valuation_derivation_lem_163 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (hL : AuxNs263)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    w (aux_sym_198 D δ q (-a / b) (-1 / b) - aux_sym_198 D δ q (-a) (-b)) ≤
      w 2 * max (w (aux_sym_4775 D δ a b)) (max (w (aux_sym_165 D a)) (w (aux_sym_165 D b))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hap hfr
  have h_step_15702 : (2 : F) ≠ 0 := aux_ne_zero_lem_533 (K := K)
  have h_step_1243 : w (aux_sym_4775 D δ a b) ≤ max (w (aux_sym_4775 D δ a b)) (max (w (aux_sym_165 D a)) (w (aux_sym_165 D b))) :=
    le_max_left _ _
  have h_step_31216 : w (aux_sym_165 D a) ≤ max (w (aux_sym_4775 D δ a b)) (max (w (aux_sym_165 D a)) (w (aux_sym_165 D b))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_44532 : w (aux_sym_165 D b) ≤ max (w (aux_sym_4775 D δ a b)) (max (w (aux_sym_165 D a)) (w (aux_sym_165 D b))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  generalize max (w (aux_sym_4775 D δ a b)) (max (w (aux_sym_165 D a)) (w (aux_sym_165 D b))) = T at h_step_1243 h_step_31216 h_step_44532 ⊢
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have hm : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hA : -a ≠ 0 := neg_ne_zero.2 ha
  have hB : -b ≠ 0 := neg_ne_zero.2 hb
  have aux_sym_5944 : -1 / b ≠ 0 := div_ne_zero hm hb
  have h_step_13948 : -(-1 / b) ≠ 0 := neg_ne_zero.2 aux_sym_5944
  have hz : ∀ x : F, aux_sym_165 D x = 0 → w (aux_sym_165 D x) ≤ T := fun x hx => by
    rw [hx, map_zero]
    exact zero_le
  have h_step_37086 : w (aux_sym_165 D (-a)) ≤ T := by rw [eq_of_derivation_lem_192]; exact h_step_31216
  have h_step_25589 : w (aux_sym_165 D (-b)) ≤ T := by rw [eq_of_derivation_lem_192]; exact h_step_44532
  have h_step_3653 : w (aux_sym_165 D (-1 / b)) ≤ T := by
    rw [neg_div, eq_of_derivation_lem_192, eq_of_derivation_lem_708 D b hb, Valuation.map_neg]
    exact h_step_44532
  have h_step_41206 : w (aux_sym_165 D (-(-1 / b))) ≤ T := by rw [eq_of_derivation_lem_192]; exact h_step_3653
  have aux_sym_9003 : aux_sym_165 D 1 = 0 := eq_zero_of_derivation_lem_22 D
  have aux_sym_5643 : aux_sym_165 D (-1) = 0 := by rw [eq_of_derivation_lem_192]; exact aux_sym_9003
  obtain ⟨d1, aux_sym_10179⟩ := le_of_valuation_lem_437 hap
  have aux_sym_5020 : ∀ x, w (aux_sym_4775 D δ 1 x) ≤ w (aux_sym_165 D x) := fun x =>
    le_of_valuation_derivation_lem_366 D w δ h_step_15702 1 x (Derivation.map_one_eq_zero D) (map_one w) d1
  have h_step_53693 : ∀ x, w (aux_sym_4775 D δ (-1) x) ≤ w (aux_sym_165 D x) := fun x =>
    le_of_valuation_derivation_lem_366 D w δ h_step_15702 (-1) x (by rw [map_neg, Derivation.map_one_eq_zero, neg_zero])
      (by rw [Valuation.map_neg, map_one]) aux_sym_10179
  have h_step_40340 : w (aux_sym_4775 D δ (-b) a) ≤ T := by
    have e := le_of_valuation_derivation_lem_61 D w δ hap h_step_15702 (-1) b a hm hb ha
    rw [neg_one_mul] at e
    refine le_of_valuation_lem_161 w (le_trans e h_step_31216) (le_trans (h_step_53693 a) h_step_31216) ?_
    rw [eq_of_derivation_lem_87, Valuation.map_neg]
    exact h_step_1243
  have h_step_47059 : w (aux_sym_4775 D δ (-a) (-b)) ≤ T := by
    have e := le_of_valuation_derivation_lem_61 D w δ hap h_step_15702 (-1) a (-b) hm ha hB
    rw [neg_one_mul] at e
    refine le_of_valuation_lem_161 w (le_trans e h_step_25589) (le_trans (h_step_53693 (-b)) h_step_25589) ?_
    rw [eq_of_derivation_lem_87, Valuation.map_neg]
    exact h_step_40340
  have h_step_44384 : w (aux_sym_4775 D δ (-b) (-a)) ≤ T := by
    rw [eq_of_derivation_lem_87, Valuation.map_neg]
    exact h_step_47059
  have h_step_47156 : w (aux_sym_4775 D δ (-1 / b) (-a)) ≤ T := by
    have e := le_of_valuation_derivation_lem_61 D w δ hap h_step_15702 (-b) (-1 / b) (-a) hB aux_sym_5944 hA
    rw [show -b * (-1 / b) = 1 by field_simp] at e
    exact le_of_valuation_lem_384 w (le_trans e h_step_37086) (le_trans (aux_sym_5020 (-a)) h_step_37086) h_step_44384
  have h_step_25226 : w (aux_sym_4775 D δ (-a) (-1 / b)) ≤ T := by
    rw [eq_of_derivation_lem_87, Valuation.map_neg]
    exact h_step_47156
  have h_step_8118 : w (aux_sym_4775 D δ (-1 / b) (-1 / b)) ≤ T := by
    rw [eq_zero_of_derivation_lem_42, map_zero]
    exact zero_le
  have h_step_24252 : w (aux_sym_4775 D δ (-(-1 / b)) (-1 / b)) ≤ T := by
    have e := le_of_valuation_derivation_lem_61 D w δ hap h_step_15702 (-1) (-1 / b) (-1 / b) hm aux_sym_5944 aux_sym_5944
    rw [neg_one_mul] at e
    exact le_of_valuation_lem_161 w (le_trans e h_step_3653) (le_trans (h_step_53693 _) h_step_3653) h_step_8118
  have s1 := le_of_valuation_derivation_lem_186 D w δ h_step_25226 h_step_37086 h_step_3653
  have s2 := le_of_valuation_derivation_lem_186 D w δ h_step_24252 h_step_41206 h_step_3653
  have aux_sym_7098 := le_of_valuation_derivation_lem_186 D w δ (le_trans (h_step_53693 _) h_step_3653) (hz _ aux_sym_5643) h_step_3653
  have aux_sym_9858 := le_of_valuation_derivation_lem_186 D w δ h_step_8118 h_step_3653 h_step_3653
  have aux_sym_4813 := le_of_valuation_derivation_lem_186 D w δ h_step_44384 h_step_25589 h_step_37086
  have aux_sym_2697 := le_of_valuation_derivation_lem_186 D w δ h_step_47156 h_step_3653 h_step_37086
  have aux_sym_6329 := le_of_valuation_derivation_lem_186 D w δ (le_trans (aux_sym_5020 _) h_step_37086) (hz _ aux_sym_9003) h_step_37086
  have h_step_12797 := le_of_valuation_derivation_lem_186 D w δ h_step_47059 h_step_37086 h_step_25589
  have hR : ∀ {x y : Γ}, x ≤ T → y ≤ T → w 2 * max x y ^ 2 ≤ w 2 * T ^ 2 := fun hx hy =>
    mul_le_mul_right (pow_le_pow_left' (max_le hx hy) 2) _
  have hO : w 2 * w (aux_sym_165 D (-1 / b)) ^ 2 ≤ w 2 * T ^ 2 :=
    mul_le_mul_right (pow_le_pow_left' h_step_3653 2) _
  have e1 := (hL' (-a) (-1 / b) (-(-1 / b)) hA aux_sym_5944 h_step_13948).1
  rw [show -a * -(-1 / b) = -a / b by ring] at e1
  have e2 := (hL' (-1) (-1 / b) (-1 / b) hm aux_sym_5944 aux_sym_5944).1
  rw [show (-1 : F) * (-1 / b) = -(-1 / b) by ring] at e2
  have h_step_9980 := (hL' 1 (-1 / b) 1 h1 aux_sym_5944 h1).2
  have aux_sym_6595 := (hL' (-b) (-a) (-1 / b) hB hA aux_sym_5944).1
  rw [show -b * (-1 / b) = 1 by field_simp] at aux_sym_6595
  have aux_sym_8197 := (hL' 1 (-a) 1 h1 hA h1).1
  rw [mul_one] at aux_sym_8197
  have key : aux_sym_198 D δ q (-a / b) (-1 / b) - aux_sym_198 D δ q (-a) (-b) =
      (aux_sym_198 D δ q (-a / b) (-1 / b) - aux_sym_198 D δ q (-a) (-1 / b) -
        aux_sym_198 D δ q (-(-1 / b)) (-1 / b)) +
      (aux_sym_198 D δ q (-(-1 / b)) (-1 / b) - aux_sym_198 D δ q (-1) (-1 / b) -
        aux_sym_198 D δ q (-1 / b) (-1 / b)) +
      (aux_sym_198 D δ q (-1) (-1 / b) - aux_sym_165 D (-1 / b) ^ 2) +
      (aux_sym_198 D δ q (-1 / b) (-1 / b) - aux_sym_165 D (-1 / b) ^ 2) + 2 * aux_sym_165 D (-1 / b) ^ 2 -
      (aux_sym_198 D δ q 1 (-a) - aux_sym_198 D δ q (-b) (-a) - aux_sym_198 D δ q (-1 / b) (-a)) -
      (aux_sym_198 D δ q 1 (-a) - aux_sym_198 D δ q 1 (-a) - aux_sym_198 D δ q 1 (-a)) -
      2 * aux_sym_198 D δ q (-a) (-b) := by
    rw [eq_of_derivation_lem_513 D δ q (-b) (-a), eq_of_derivation_lem_513 D δ q (-1 / b) (-a)]
    ring
  rw [key]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact le_trans e1 (hR s1 s2)
  · exact le_trans e2 (hR aux_sym_7098 aux_sym_9858)
  · exact le_trans h_step_9980.1 hO
  · exact le_trans h_step_9980.2.1 hO
  · rw [map_mul, map_pow]
    exact hO
  · exact le_trans aux_sym_6595 (hR aux_sym_4813 aux_sym_2697)
  · exact le_trans aux_sym_8197 (hR aux_sym_6329 aux_sym_6329)
  · rw [map_mul]
    exact mul_le_mul_right (le_trans (le_of_valuation_derivation_lem_398 D w δ q hfr _ _ hA hB)
      (pow_le_pow_left' h_step_12797 2)) _

theorem aux_sym_2894 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = swap 1 2 ∨
    σ = swap 2 3 ∨ σ = swap 1 3 ∨ σ = swap 1 2 * swap 2 3 ∨ σ = swap 2 3 * swap 1 2 := by
  decide

theorem le_of_valuation_derivation_lem_170 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (hL : AuxNs263)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    w (aux_sym_260 D δ q u - aux_sym_260 D δ q (u ∘ σ)) ≤ w 2 * max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ^ 2 := by
  have n1 := hu.ne 1
  have aux_sym_6544 := hu.ne 2
  have aux_sym_1186 := hu.ne 3
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero n1 aux_sym_1186
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero aux_sym_6544 aux_sym_1186
  have aux_sym_10825 := le_of_valuation_derivation_lem_163 D u hu w δ q h2 hap hfr hL _ _ ha hb
  have G2 := le_of_valuation_derivation_lem_163 D u hu w δ q h2 hap hfr hL _ _ hb ha
  rw [eq_of_derivation_lem_87, Valuation.map_neg, max_comm (w (aux_sym_165 D (u 2 / u 3))),
    eq_of_derivation_lem_513 D δ q (-(u 2 / u 3))] at G2
  have h0 : aux_sym_260 D δ q u = aux_sym_198 D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by
    show aux_sym_198 D δ q (-u 1 / u 3) (-u 2 / u 3) = _
    rw [neg_div, neg_div]
  have hc : aux_sym_260 D δ q (u ∘ σ) = aux_sym_198 D δ q (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) := rfl
  have A1 : aux_sym_198 D δ q (-u 1 / u 2) (-u 3 / u 2) =
      aux_sym_198 D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-1 / (u 2 / u 3)) := by
    congr 1 <;> field_simp
  have A2 : aux_sym_198 D δ q (-u 2 / u 1) (-u 3 / u 1) =
      aux_sym_198 D δ q (-(u 2 / u 3) / (u 1 / u 3)) (-1 / (u 1 / u 3)) := by
    congr 1 <;> field_simp
  rw [hc, h0]
  rcases aux_sym_2894 σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (1 : Equiv.Perm (Fin 4)) 1 = 1 from rfl, show (1 : Equiv.Perm (Fin 4)) 2 = 2 from rfl,
      show (1 : Equiv.Perm (Fin 4)) 3 = 3 from rfl, ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide, eq_of_derivation_lem_513 D δ q (-u 2 / u 3),
      ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide, A1, ← neg_sub, Valuation.map_neg]
    exact aux_sym_10825
  · rw [show (swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide, eq_of_derivation_lem_513 D δ q (-u 3 / u 1),
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
      eq_of_derivation_lem_513 D δ q (-u 3 / u 2), A1, ← neg_sub, Valuation.map_neg]
    exact aux_sym_10825

theorem aux_eq_zero_lem_129 : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∃ j : Fin 3,
    τ 1 = swap 1 j.succ 1 ∧ ((τ 2 = swap 1 j.succ 2 ∧ τ 3 = swap 1 j.succ 3) ∨
      (τ 2 = swap 1 j.succ 3 ∧ τ 3 = swap 1 j.succ 2)) := by
  decide

theorem eq_of_valuation_derivation_lem_195 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [show u j / u i = 1 / (u i / u j) by rw [one_div_div],
    eq_of_derivation_lem_708 D _ (div_ne_zero (hu i) (hu j)), Odd.neg_pow (show Odd 7 from ⟨3, rfl⟩),
    mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem eq_of_valuation_derivation_lem_200 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0) : ∃ j, aux_sym_6 D w (u ∘ τ) = aux_sym_6 D w (aux_sym_7863 j u) := by
  obtain ⟨j, h1, h23⟩ := aux_eq_zero_lem_129 τ hτ
  refine ⟨j, ?_⟩
  have h0 : (swap 1 j.succ : Equiv.Perm (Fin 4)) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm
  show aux_sym_6 D w (u ∘ τ) = aux_sym_6 D w (u ∘ (swap 1 j.succ : Equiv.Perm (Fin 4)))
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6
  rw [eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78, hτ, h0, h1]
  rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3]
  · rw [h2, h3, eq_of_valuation_derivation_lem_195 D w u hu (swap 1 j.succ 3)]

theorem of_valuation_derivation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hz : ¬ auxDef_5698 D w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ aux_sym_7087 D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, hi⟩ := of_valuation_derivation_lem_78 D w (u ∘ σ) hN
  apply hz
  have hτ : (σ * swap 1 i.succ) 0 = 0 := by
    rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
  obtain ⟨j, hj⟩ := eq_of_valuation_derivation_lem_200 D w u hu _ hτ
  refine ⟨j, ?_⟩
  rw [← hj, ← eq_of_valuation_derivation_lem_301 D w u σ]
  exact hi

theorem aux_le_lem_451 {x y z v t M N : Γ} (hp : x * y * t ^ 7 ≤ M * N ^ 2) (hz : z ≤ N)
    (aux_sym_6589 : v ≤ N) : t ^ 7 * (x * y * (z * v)) ≤ M * N ^ 4 := by
  calc t ^ 7 * (x * y * (z * v)) = x * y * t ^ 7 * (z * v) := by ac_rfl
    _ ≤ M * N ^ 2 * (N * N) := mul_le_mul' hp (mul_le_mul' hz aux_sym_6589)
    _ = M * N ^ 4 := by rw [mul_assoc, ← sq, ← pow_add]

theorem finset_prod_le_of_valuation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : aux_sym_4 w u ≠ 0) :
    max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3))) (max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))))
      ^ 7 * w (∏ i, u i) ≤ max (aux_sym_2 D w u)
        (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) * aux_sym_4 w u ^ 4 := by
  have aux_sym_6804 : 0 < aux_sym_4 w u := zero_lt_iff.2 hN
  generalize hM : max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) = M
  have hjk : aux_sym_7353 D w δ u ≤ M := by
    rw [← hM]
    refine le_trans ?_ (le_max_right _ _)
    simpa using Finset.le_sup (f := fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  have hpp : ∀ i j, pp D w u i j ≤ M := fun i j => by
    rw [← hM]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  have hP : w (∏ i, u i) = w (u 0) * w (u 1) * w (u 2) * w (u 3) := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul]
  have aux_sym_8598 : w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * aux_sym_4 w u ^ 4 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_7353 at hjk
    rw [div_le_iff₀ (pow_pos aux_sym_6804 4), map_mul, map_pow, mul_comm] at hjk
    exact hjk
  have h_step_38335 : w (aux_sym_165 D (u 1 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * aux_sym_4 w u ^ 4 := by
    have h := hpp 1 3
    unfold aux_sym_5167.aux_sym_6426.pp at h
    rw [div_le_iff₀ (pow_pos aux_sym_6804 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 1) * w (u 3) * (w (u 0) * w (u 2)) by ac_rfl]
    exact aux_le_lem_451 h (aux_sym_896 w u 0) (aux_sym_896 w u 2)
  have h_step_31089 : w (aux_sym_165 D (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * aux_sym_4 w u ^ 4 := by
    have h := hpp 2 3
    unfold aux_sym_5167.aux_sym_6426.pp at h
    rw [div_le_iff₀ (pow_pos aux_sym_6804 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 2) * w (u 3) * (w (u 0) * w (u 1)) by ac_rfl]
    exact aux_le_lem_451 h (aux_sym_896 w u 0) (aux_sym_896 w u 1)
  rcases max_choice (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)))
    (max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact aux_sym_8598
  · rcases max_choice (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact h_step_38335
    · exact h_step_31089

theorem aux_le_lem_1481 {P N d T M t : Γ} (hN : N ≠ 0) (hd : d ≤ t * T ^ 2)
    (hk : T ^ 7 * P ≤ M * N ^ 4) : (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ t ^ 49 * M ^ 14 := by
  have aux_sym_6804 : 0 < N := zero_lt_iff.2 hN
  calc (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ (t ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' ?_ 7
    _ = t ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [div_le_iff₀ aux_sym_6804, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos aux_sym_6804 7)]
  calc P ^ 2 * d ^ 7 ≤ P ^ 2 * (t * T ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) _
    _ = t ^ 7 * (T ^ 7 * P) ^ 2 := by
      have e : (T ^ 2) ^ 7 = (T ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      rw [mul_pow, e, mul_pow, mul_left_comm, mul_comm (P ^ 2)]
    _ ≤ t ^ 7 * (M * N ^ 4) ^ 2 := mul_le_mul_right (pow_le_pow_left' hk 2) _
    _ = t ^ 7 * M ^ 2 * N * N ^ 7 := by
      have e : (N ^ 4) ^ 2 = N * N ^ 7 := by rw [← pow_mul, ← pow_succ']
      rw [mul_pow, e, ← mul_assoc, ← mul_assoc]

theorem finset_eq_zero_lem_9 : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => ¬ auxDef_5698 D w u → w (u 0) = aux_sym_4 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → auxDef_4460 D w δ q u E → auxDef_4460 D w δ q (u ∘ σ) E' →
      aux_sym_344 w u (E - E') ≤ w 2 ^ 49 * max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_step_42058
  have h_step_4308 : E = aux_sym_260 D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd (of_valuation_derivation_lem_78 D w u hN) hz
    · exact h
    · exact absurd h0 (ne_of_lt hlt)
  have e0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have h_step_44856 : E' = aux_sym_260 D δ q (u ∘ σ) / u 0 := by
    rcases h_step_42058 with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd hN (of_valuation_derivation_lem_12 D w u hu.ne hz σ hσ)
    · rw [h, e0]
    · rw [e0, aux_sym_7268, h0] at hlt
      exact absurd hlt (lt_irrefl _)
  subst h_step_4308 h_step_44856
  rw [← sub_div]
  have hN : aux_sym_4 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  have hd := le_of_valuation_derivation_lem_170 D u hu w δ q h2 hap hfr hA.2.1 σ hσ
  have hk := finset_prod_le_of_valuation_lem D w δ u hN
  unfold aux_sym_5167.aux_sym_6426.aux_sym_344
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, h0]
  exact aux_le_lem_1481 hN hd hk

theorem aux_eq_zero_lem_201 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ i : Fin 3,
    σ 1 = Equiv.swap (1 : Fin 4) i.succ 1 ∧
    ((σ 2 = Equiv.swap (1 : Fin 4) i.succ 2 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 3) ∨
      (σ 2 = Equiv.swap (1 : Fin 4) i.succ 3 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 2)) := by
  decide

theorem aux_sym_2111 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 2 ≠ 1 → σ 3 ≠ 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem eq_of_derivation_lem_696 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D g⁻¹ = - aux_sym_165 D g := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_165
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem eq_of_valuation_derivation_lem_304 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    aux_sym_5167.aux_sym_6426.pp D w u i j = aux_sym_5167.aux_sym_6426.pp D w u j i := by
  unfold aux_sym_5167.aux_sym_6426.pp
  have h : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [h, eq_of_derivation_lem_696, mul_comm (u j) (u i)]
  congr 1
  rw [show (-aux_sym_165 D (u i / u j)) ^ 7 = -(aux_sym_165 D (u i / u j) ^ 7) by ring, mul_neg, Valuation.map_neg]

theorem of_valuation_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) =
      max (aux_sym_5167.aux_sym_6426.pp D w u (σ 0) (σ 1)) (aux_sym_5167.aux_sym_6426.pp D w u (σ 2) (σ 3)) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6
  rw [eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78]

theorem of_valuation_derivation_lem_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ auxDef_5698 D w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ aux_sym_7087 D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, h1, h23⟩ := aux_eq_zero_lem_201 σ hσ
  apply hz
  refine ⟨i, ?_⟩
  have hl := hN.1
  rw [eq_of_valuation_derivation_lem_301, of_valuation_derivation_lem_7] at hl
  have e : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 i u) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ σ) := by
    unfold aux_sym_7863
    rw [of_valuation_derivation_lem_7, of_valuation_derivation_lem_7]
    have s0 : Equiv.swap (1 : Fin 4) i.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm
    rw [s0, hσ, h1]
    rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
    · rw [h2, h3, eq_of_valuation_derivation_lem_304 D w u (Equiv.swap (1 : Fin 4) i.succ 3)]
  rw [e, of_valuation_derivation_lem_7]
  exact hl

theorem eq_of_valuation_derivation_lem_310 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ auxDef_5698 D w u) (h0 : w (u 0) < aux_sym_4 w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) (hE : auxDef_4460 D w δ q (u ∘ σ) E) :
    w (u (σ 2)) = aux_sym_4 w u ∧ w (u (σ 3)) = aux_sym_4 w u ∧
      E = (u ∘ σ) 0 * aux_sym_260 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3) * aux_sym_9676 D (u ∘ σ) / (u ∘ σ) 2 := by
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h2, h3, rfl⟩⟩
  · exact absurd hN (of_valuation_derivation_lem_34 D w u hz σ hσ)
  · rw [aux_sym_7268] at h
    simp only [Function.comp_apply, hσ] at h
    exact absurd h (ne_of_lt h0)
  · rw [aux_sym_7268] at h2 h3
    exact ⟨h2, h3, rfl⟩

theorem eq_of_valuation_derivation_lem_160 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ auxDef_5698 D w u) (h0 : w (u 0) < aux_sym_4 w u) (E : F) (hE : auxDef_4460 D w δ q u E) :
    w (u 2) = aux_sym_4 w u ∧ w (u 3) = aux_sym_4 w u ∧
      E = u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2 :=
  eq_of_valuation_derivation_lem_310 D w δ q u hz h0 1 rfl E hE

theorem finset_eq_zero_lem_2
    (ha : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => ¬ auxDef_5698 D w u → w (u 0) < aux_sym_4 w u →
      w (u 2) = aux_sym_4 w u → w (u 3) = aux_sym_4 w u →
      aux_sym_344 w u ((u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) -
        ((u ∘ Equiv.swap 2 3) 0 * aux_sym_260 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
          (u ∘ Equiv.swap 2 3) 2 ^ 2 + aux_sym_165 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
            aux_sym_9676 D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
        w 2 ^ 49 * max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14)
    (hb : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => ¬ auxDef_5698 D w u → w (u 0) < aux_sym_4 w u →
      w (u 1) = aux_sym_4 w u → w (u 2) = aux_sym_4 w u → w (u 3) = aux_sym_4 w u →
      ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
      aux_sym_344 w u ((u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) -
        ((u ∘ σ) 0 * aux_sym_260 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
          aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3) * aux_sym_9676 D (u ∘ σ) / (u ∘ σ) 2)) ≤
        w 2 ^ 49 * max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14) :
    aux_sym_9507 → auxDef_180 → Val fun D u w δ q => ¬ auxDef_5698 D w u → w (u 0) < aux_sym_4 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → auxDef_4460 D w δ q u E → auxDef_4460 D w δ q (u ∘ σ) E' →
      aux_sym_344 w u (E - E') ≤ w 2 ^ 49 *
        max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_step_42058
  obtain ⟨h2u, h_step_34867, rfl⟩ := eq_of_valuation_derivation_lem_160 D w δ q u hz h0 E hE
  obtain ⟨h2s, h3s, rfl⟩ := eq_of_valuation_derivation_lem_310 D w δ q u hz h0 σ hσ E' h_step_42058
  by_cases h1 : w (u 1) = aux_sym_4 w u
  · exact hb hA hS K F D u hu w δ q h2 hap hfr hz h0 h1 h2u h_step_34867 σ hσ
  · have aux_sym_6544 : σ 2 ≠ 1 := fun e => h1 (by rw [← e]; exact h2s)
    have aux_sym_1186 : σ 3 ≠ 1 := fun e => h1 (by rw [← e]; exact h3s)
    rcases aux_sym_2111 σ hσ aux_sym_6544 aux_sym_1186 with rfl | rfl
    · have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
      rw [e1, sub_self, aux_lem_1131]
      exact zero_le
    · exact ha hA hS K F D u hu w δ q h2 hap hfr hz h0 h2u h_step_34867

def derivationDef_62 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2

def valuationDerivationFinsetDef {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2)))
    (max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (aux_sym_4775 D δ (u 0 / u 3) (u 2 / u 3))) (w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)))))

namespace AuxNs4831

theorem le_of_valuation_derivation_lem_131 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (E c k : F) (hc : c ≠ 0) (hk : k ≠ 0)
    (h2 : (2 : F) ≠ 0) (hE : w E ≤ w 2 * w c) : w (E * D k / (c * k * 2)) ≤ w (aux_sym_165 D k) := by
  have heq : E * D k / (c * k * 2) * (c * 2) = E * aux_sym_165 D k := by
    unfold aux_sym_165; field_simp
  have hw := congrArg w heq
  simp only [map_mul] at hw
  have hpos : (0 : Γ) < w c * w 2 :=
    zero_lt_iff.2 (mul_ne_zero ((Valuation.ne_zero_iff w).2 hc) ((Valuation.ne_zero_iff w).2 h2))
  refine (mul_le_mul_iff_left₀ hpos).1 ?_
  rw [hw]
  calc w E * w (aux_sym_165 D k) ≤ w 2 * w c * w (aux_sym_165 D k) := mul_le_mul_left hE _
    _ = w (aux_sym_165 D k) * (w c * w 2) := by rw [mul_comm (w 2) (w c)]; exact mul_comm _ _

theorem le_of_valuation_derivation_lem_171 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (g g' k : F) (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hk : k ≠ 0) :
    w (aux_sym_4775 D δ (g * g') k - aux_sym_4775 D δ g k - aux_sym_4775 D δ g' k) ≤ w (aux_sym_165 D k) ∧
      w (aux_sym_4775 D δ (-1) k) ≤ w (aux_sym_165 D k) ∧ w (aux_sym_4775 D δ 1 k) ≤ w (aux_sym_165 D k) ∧
      aux_sym_4775 D δ g k = -aux_sym_4775 D δ k g := by
  by_cases h2 : (2 : F) = 0
  · have hz : ∀ a b, aux_sym_4775 D δ a b = 0 := fun a b => by simp [aux_sym_4775, h2]
    simp [hz]
  have hp : w ((2 : ℕ) : F) = w 2 := by norm_num
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, sub_self, zero_sub, Valuation.map_neg, map_zero, max_self,
      mul_zero, le_zero_iff, Valuation.zero_iff] at h
    exact h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, hp] at h
    exact h
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    simp only [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, hp] at h
    have he : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [he]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h) h1
  have hD1 : D (-1) = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : aux_sym_4775 D δ (g * g') k - aux_sym_4775 D δ g k - aux_sym_4775 D δ g' k =
        (δ (g * g') - g * δ g' - g' * δ g) * D k / (g * g' * k * 2) := by
      unfold aux_sym_4775 symbol
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [he]
    refine le_of_valuation_derivation_lem_131 D w _ _ k (mul_ne_zero hg hg') hk h2 ?_
    have h := hap.mul g g'
    rw [hp] at h
    rw [map_mul]
    exact h
  · have he : aux_sym_4775 D δ (-1) k = δ (-1) * D k / (-1 * k * 2) := by
      unfold aux_sym_4775 symbol
      rw [hD1, mul_zero, sub_zero]
      field_simp
    rw [he]
    refine le_of_valuation_derivation_lem_131 D w _ _ k (by norm_num) hk h2 ?_
    simpa using hm1
  · have he : aux_sym_4775 D δ 1 k = δ 1 * D k / (1 * k * 2) := by
      unfold aux_sym_4775 symbol
      rw [Derivation.map_one_eq_zero]
      ring
    rw [he]
    refine le_of_valuation_derivation_lem_131 D w _ _ k one_ne_zero hk h2 ?_
    simpa using h1
  · unfold aux_sym_4775 symbol
    ring

theorem aux_le_lem_7623 {a b B : Γ} (ha : a ≤ B) (hb : b ≤ B) : a * b ≤ B ^ 2 := by
  rw [sq]; exact mul_le_mul' ha hb

theorem aux_le_lem_3491 {a B : Γ} (ha : a ≤ B) : a ^ 2 ≤ B ^ 2 := by
  rw [sq]; exact aux_le_lem_7623 ha ha

theorem le_of_valuation_derivation_lem_270 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : AuxStruct248 w δ q) (x k : F)
    (B : Γ) (hx : x ≠ 0) (hk : k ≠ 0) (hj : w (aux_sym_4775 D δ x k) ≤ B) (h_step_12583 : w (aux_sym_165 D x) ≤ B)
    (h_step_6258 : w (aux_sym_165 D k) ≤ B) : w (aux_sym_198 D δ q x k) ≤ B ^ 2 := by
  have hq : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := by
    intro y hy
    calc w (q y / y ^ 2) = w (q y) * (w y ^ 2)⁻¹ := by rw [map_div₀, map_pow, div_eq_mul_inv]
      _ ≤ w y ^ 2 * (w y ^ 2)⁻¹ := mul_le_mul_left (hfr.bound y) _
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hy))
  unfold aux_sym_5167.aux_sym_6426.aux_sym_198
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact aux_le_lem_3491 hj
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq x hx) (aux_le_lem_3491 h_step_6258)
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq k hk) (aux_le_lem_3491 h_step_12583)
  · rw [map_mul]; exact aux_le_lem_7623 h_step_12583 h_step_6258

theorem aux_ne_zero_lem_679 : AuxNs263 → Val fun {_ F} _ _ _ D _ w δ q => ∀ (g k : F) (B : Γ), g ≠ 0 →
    k ≠ 0 → w (aux_sym_165 D g) ≤ B → w (aux_sym_165 D k) ≤ B → w (aux_sym_4775 D δ g k) ≤ B → w (aux_sym_4775 D δ g⁻¹ k) ≤ B →
    w (aux_sym_4775 D δ 1 k) ≤ B → w (aux_sym_4775 D δ (-1) k) ≤ B →
    aux_sym_198 D δ q g k = aux_sym_198 D δ q k g ∧ w (aux_sym_198 D δ q g k) ≤ B ^ 2 ∧
      w (aux_sym_198 D δ q g⁻¹ k - aux_sym_198 D δ q g k) ≤ w 2 * B ^ 2 ∧
      w (aux_sym_198 D δ q (-g) k - aux_sym_198 D δ q g k - aux_sym_165 D k ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr g k B hg hk h_step_41157 h_step_6258 h_step_52986 h_step_52313 hj1 h_step_42644
  have h_step_35783 := hL K F D u hu w δ q h2 hap hfr
  have hom1 : aux_sym_165 D (1 : F) = 0 := by simp [aux_sym_5167.aux_sym_6426.aux_sym_165]
  have h_step_36775 : aux_sym_165 D (-1 : F) = 0 := by simp [aux_sym_5167.aux_sym_6426.aux_sym_165]
  have h_step_238 : w (aux_sym_165 D g⁻¹) ≤ B := by rw [eq_of_derivation_lem_696, Valuation.map_neg]; exact h_step_41157
  have h_step_15414 : w (0 : F) ≤ B := by rw [map_zero]; exact zero_le
  have aux_sym_2965 : ∀ x, w (aux_sym_4775 D δ x k) ≤ B → w (aux_sym_165 D x) ≤ B → size D w δ x k ≤ B := by
    intro x h1 h_step_48525
    unfold aux_sym_5167.aux_sym_6426.size
    exact max_le h1 (max_le h_step_48525 h_step_6258)
  have hmax : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul_right (aux_le_lem_3491 (max_le ha hb)) _
  have hfg := le_of_valuation_derivation_lem_270 D w δ q hfr g k B hg hk h_step_52986 h_step_41157 h_step_6258
  refine ⟨?_, hfg, ?_, ?_⟩
  · unfold aux_sym_5167.aux_sym_6426.aux_sym_198 aux_sym_5167.aux_sym_6426.aux_sym_4775 aux_sym_5167.AuxNs3564.symbol
    ring
  · have e1 := (h_step_35783 g k g⁻¹ hg hk (inv_ne_zero hg)).1
    rw [mul_inv_cancel₀ hg] at e1
    have e2 := (h_step_35783 1 k 1 one_ne_zero hk one_ne_zero).1
    rw [mul_one] at e2
    have hs1 : size D w δ 1 k ≤ B := aux_sym_2965 1 hj1 (by rw [hom1]; exact h_step_15414)
    have hf1 : w (aux_sym_198 D δ q 1 k) ≤ w 2 * B ^ 2 := by
      have he : aux_sym_198 D δ q 1 k - aux_sym_198 D δ q 1 k - aux_sym_198 D δ q 1 k = -aux_sym_198 D δ q 1 k := by ring
      rw [he, Valuation.map_neg] at e2
      exact e2.trans (hmax _ _ hs1 hs1)
    have h_step_44587 := e1.trans (hmax _ _ (aux_sym_2965 g h_step_52986 h_step_41157) (aux_sym_2965 g⁻¹ h_step_52313 h_step_238))
    have hf2 : w (2 * aux_sym_198 D δ q g k) ≤ w 2 * B ^ 2 := by
      rw [map_mul]; exact mul_le_mul_right hfg _
    have he : aux_sym_198 D δ q g⁻¹ k - aux_sym_198 D δ q g k = aux_sym_198 D δ q 1 k - 2 * aux_sym_198 D δ q g k -
        (aux_sym_198 D δ q 1 k - aux_sym_198 D δ q g k - aux_sym_198 D δ q g⁻¹ k) := by ring
    rw [he]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w hf1 hf2) h_step_44587
  · have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have aux_sym_7858 := (h_step_35783 (-1) k g hm1 hk hg).1
    rw [neg_one_mul] at aux_sym_7858
    have aux_sym_755 := (h_step_35783 (-1) k g hm1 hk hg).2.1
    have he : aux_sym_198 D δ q (-g) k - aux_sym_198 D δ q g k - aux_sym_165 D k ^ 2 =
        (aux_sym_198 D δ q (-g) k - aux_sym_198 D δ q (-1) k - aux_sym_198 D δ q g k) +
          (aux_sym_198 D δ q (-1) k - aux_sym_165 D k ^ 2) := by ring
    rw [he]
    refine Valuation.map_add_le w
      (aux_sym_7858.trans (hmax _ _ (aux_sym_2965 (-1) h_step_42644 (by rw [h_step_36775]; exact h_step_15414)) (aux_sym_2965 g h_step_52986 h_step_41157))) ?_
    exact aux_sym_755.trans (mul_le_mul_right (aux_le_lem_3491 h_step_6258) _)

theorem eq_of_derivation_lem_52 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g * h) = aux_sym_165 D g + aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_86 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  have h := eq_of_derivation_lem_52 D g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h
  have h1 : aux_sym_165 D (1 : F) = 0 := by simp [aux_sym_165]
  rw [h1] at h
  linear_combination -h

theorem eq_of_derivation_lem_324 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_450 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  rw [div_eq_mul_inv, eq_of_derivation_lem_52 D g h⁻¹ hg (inv_ne_zero hh),
    eq_of_derivation_lem_86 D h hh]
  ring

theorem subgroup_le_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (B : Γ) (s : Set Fˣ)
    (hs : ∀ a ∈ s, w (aux_sym_165 D (a : F)) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (aux_sym_165 D (a : F)) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · simp [aux_sym_165]
    · exact hs x hx
  | one => simp [aux_sym_165]
  | mul x y _ _ ihx ihy =>
    rw [Units.val_mul, eq_of_derivation_lem_52 D _ _ x.ne_zero y.ne_zero]
    exact Valuation.map_add_le w ihx ihy
  | inv x _ ih =>
    rw [Units.val_inv_eq_inv_val, eq_of_derivation_lem_86 D _ x.ne_zero, Valuation.map_neg]
    exact ih

theorem subgroup_le_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (B : Γ) (k : F)
    (hk : k ≠ 0) (h_step_50299 : w (aux_sym_165 D k) ≤ B) (s : Set Fˣ) (hs : ∀ a ∈ s, w (aux_sym_4775 D δ (a : F) k) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (aux_sym_4775 D δ (a : F) k) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · have h := (le_of_valuation_derivation_lem_171 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.1
      simpa using h.trans h_step_50299
    · exact hs x hx
  | one =>
    have h := (le_of_valuation_derivation_lem_171 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    simpa using h.trans h_step_50299
  | mul x y _ _ ihx ihy =>
    have h := (le_of_valuation_derivation_lem_171 D w δ hap _ _ k x.ne_zero y.ne_zero hk).1
    have e : aux_sym_4775 D δ ((x : F) * y) k =
        (aux_sym_4775 D δ ((x : F) * y) k - aux_sym_4775 D δ x k - aux_sym_4775 D δ y k) + aux_sym_4775 D δ x k + aux_sym_4775 D δ y k := by ring
    rw [Units.val_mul, e]
    exact Valuation.map_add_le w (Valuation.map_add_le w (h.trans h_step_50299) ihx) ihy
  | inv x _ ih =>
    have hx : (x : F) ≠ 0 := x.ne_zero
    have h := (le_of_valuation_derivation_lem_171 D w δ hap _ _ k hx (inv_ne_zero hx) hk).1
    have h1 := (le_of_valuation_derivation_lem_171 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    have e : aux_sym_4775 D δ (x : F)⁻¹ k =
        aux_sym_4775 D δ 1 k - (aux_sym_4775 D δ ((x : F) * (x : F)⁻¹) k - aux_sym_4775 D δ x k - aux_sym_4775 D δ (x : F)⁻¹ k) -
          aux_sym_4775 D δ x k := by
      rw [mul_inv_cancel₀ hx]
      ring
    rw [Units.val_inv_eq_inv_val, e]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (h1.trans h_step_50299) (h.trans h_step_50299)) ih

theorem subgroup_le_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (B : Γ)
    (s : Set Fˣ) (hO : ∀ a ∈ s, w (aux_sym_165 D (a : F)) ≤ B)
    (aux_sym_5952 : ∀ a ∈ s, ∀ b ∈ s, w (aux_sym_4775 D δ (a : F) b) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), ∀ b ∈ Subgroup.closure (insert (-1) s),
      w (aux_sym_4775 D δ (a : F) b) ≤ B := by
  intro a ha b hb
  have h1 : ∀ c ∈ s, w (aux_sym_4775 D δ (b : F) c) ≤ B := fun c hc =>
    subgroup_le_of_valuation_derivation_lem_2 D w δ hap B c c.ne_zero (hO c hc) s (fun x hx => aux_sym_5952 x hx c hc) b hb
  have h2 : ∀ c ∈ s, w (aux_sym_4775 D δ (c : F) b) ≤ B := by
    intro c hc
    rw [(le_of_valuation_derivation_lem_171 D w δ hap _ _ _ c.ne_zero c.ne_zero b.ne_zero).2.2.2, Valuation.map_neg]
    exact h1 c hc
  exact subgroup_le_of_valuation_derivation_lem_2 D w δ hap B b b.ne_zero (subgroup_le_of_valuation_derivation_lem_3 D w B s hO b hb) s h2
    a ha

theorem eq_of_valuation_derivation_lem_106 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : aux_sym_49 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) : aux_sym_198 D δ q g k = aux_sym_198 D δ q k g := by
  unfold aux_sym_198
  rw [(le_of_valuation_derivation_lem_171 D w δ hap g g k hg hg hk).2.2.2]
  ring

theorem eq_zero_of_valuation_derivation_lem_9 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (g : F)
    (hg : g ≠ 0) : aux_sym_4775 D δ g g = 0 := by
  have h := (le_of_valuation_derivation_lem_171 D w δ hap g g g hg hg hg).2.2.2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at this
  have h3 : (2 : F) * aux_sym_4775 D δ g g = 0 := by linear_combination h
  exact (mul_eq_zero.1 h3).resolve_left h2

theorem aux_ne_zero_lem_654 : AuxNs263 → Val fun {_ F} _ _ _ D _ w δ q => ∀ (x y z : F) (B : Γ), x ≠ 0 →
    y ≠ 0 → z ≠ 0 → w (aux_sym_165 D x) ≤ B → w (aux_sym_165 D y) ≤ B → w (aux_sym_165 D z) ≤ B → w (aux_sym_4775 D δ x y) ≤ B →
    w (aux_sym_4775 D δ x z) ≤ B → w (aux_sym_4775 D δ z y) ≤ B →
    w (aux_sym_198 D δ q (-x / z) (-y / z) - aux_sym_198 D δ q (-x) (-y) - aux_sym_198 D δ q (-x) (-z) -
      aux_sym_198 D δ q (-z) (-y) - aux_sym_165 D (x / z) ^ 2 - aux_sym_165 D (y / z) ^ 2 - aux_sym_165 D z ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y z B hx hy hz h_step_12583 h_step_29871 h_step_43680 hxy hxz hzy
  have h_step_43374 := hL K F D u hu w δ q h2 hap hfr
  have hB := aux_ne_zero_lem_679 hL K F D u hu w δ q h2 hap hfr
  have h_step_16278 : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (aux_sym_165 D (a : F)) ≤ B := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> simpa
  have alt : ∀ g k : F, g ≠ 0 → k ≠ 0 → aux_sym_4775 D δ g k = -aux_sym_4775 D δ k g := fun g k hg hk =>
    (le_of_valuation_derivation_lem_171 D w δ hap g g k hg hg hk).2.2.2
  have dg : ∀ g : F, g ≠ 0 → w (aux_sym_4775 D δ g g) ≤ B := fun g hg => by
    rw [eq_zero_of_valuation_derivation_lem_9 D w δ hap g hg, Valuation.map_zero]
    exact zero_le
  have h_step_19081 : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      ∀ b ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (aux_sym_4775 D δ (a : F) b) ≤ B := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [Units.val_mk0]
    · exact dg x hx
    · exact hxy
    · exact hxz
    · rw [alt y x hy hx, Valuation.map_neg]; exact hxy
    · exact dg y hy
    · rw [alt y z hy hz, Valuation.map_neg]; exact hzy
    · rw [alt z x hz hx, Valuation.map_neg]; exact hxz
    · exact hzy
    · exact dg z hz
  have aux_sym_5952 := subgroup_le_of_valuation_derivation_lem D w δ hap B _ h_step_16278 h_step_19081
  have hO := subgroup_le_of_valuation_derivation_lem_3 D w B _ h_step_16278
  have m1 : (-1 : Fˣ) ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have aux_sym_4537 : Units.mk0 x hx ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have my : Units.mk0 y hy ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have aux_sym_7331 : Units.mk0 z hz ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have aux_sym_1718 := Subgroup.mul_mem _ m1 aux_sym_4537
  have aux_sym_1612 := Subgroup.mul_mem _ m1 my
  have h_step_37357 := Subgroup.inv_mem _ aux_sym_7331
  have h_step_38614 := Subgroup.mul_mem _ aux_sym_1612 h_step_37357
  have aux_sym_1403 := Subgroup.one_mem (Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)))
  have aux_sym_8599 : ((-1 * Units.mk0 x hx : Fˣ) : F) = -x := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have aux_sym_2906 : ((-1 * Units.mk0 y hy : Fˣ) : F) = -y := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have h_step_10703 : (((Units.mk0 z hz)⁻¹ : Fˣ) : F) = z⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  have h_step_13729 : ((-1 * Units.mk0 y hy * (Units.mk0 z hz)⁻¹ : Fˣ) : F) = -y / z := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    ring
  have aux_sym_7755 : ((Units.mk0 z hz : Fˣ) : F) = z := Units.val_mk0 hz
  have c1 : ((1 : Fˣ) : F) = 1 := Units.val_one
  have aux_sym_6466 : ((-1 : Fˣ) : F) = -1 := by simp
  have aux_sym_9936 : ∀ (a b : Fˣ) (g k : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      b ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → (b : F) = k → w (aux_sym_4775 D δ g k) ≤ B := by
    rintro a b g k ha hb rfl rfl
    exact aux_sym_5952 a ha b hb
  have h_step_24293 : ∀ (a : Fˣ) (g : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → w (aux_sym_165 D g) ≤ B := by
    rintro a g ha rfl
    exact hO a ha
  have hX : -x ≠ 0 := neg_ne_zero.2 hx
  have hY : -y ≠ 0 := neg_ne_zero.2 hy
  have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
  have h_step_27161 : -y / z ≠ 0 := div_ne_zero hY hz
  have h_step_29963 := h_step_24293 _ _ aux_sym_1718 aux_sym_8599
  have h_step_25304 := h_step_24293 _ _ aux_sym_1612 aux_sym_2906
  have h_step_40170 := h_step_24293 _ _ h_step_37357 h_step_10703
  have h_step_28232 := h_step_24293 _ _ h_step_38614 h_step_13729
  have sz : ∀ g k : F, w (aux_sym_4775 D δ g k) ≤ B → w (aux_sym_165 D g) ≤ B → w (aux_sym_165 D k) ≤ B →
      size D w δ g k ≤ B := fun g k h1 h2 h3 => max_le h1 (max_le h2 h3)
  have aux_sym_7868 : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have e1 := ((h_step_43374 (-x) (-y / z) z⁻¹ hX h_step_27161 hzi).1).trans (aux_sym_7868 _ _
    (sz _ _ (aux_sym_9936 _ _ _ _ aux_sym_1718 h_step_38614 aux_sym_8599 h_step_13729) h_step_29963 h_step_28232) (sz _ _ (aux_sym_9936 _ _ _ _ h_step_37357 h_step_38614 h_step_10703 h_step_13729) h_step_40170 h_step_28232))
  have e2 := ((h_step_43374 (-y) (-x) z⁻¹ hY hX hzi).1).trans (aux_sym_7868 _ _
    (sz _ _ (aux_sym_9936 _ _ _ _ aux_sym_1612 aux_sym_1718 aux_sym_2906 aux_sym_8599) h_step_25304 h_step_29963) (sz _ _ (aux_sym_9936 _ _ _ _ h_step_37357 aux_sym_1718 h_step_10703 aux_sym_8599) h_step_40170 h_step_29963))
  have aux_sym_7858 := ((h_step_43374 (-y) z⁻¹ z⁻¹ hY hzi hzi).1).trans (aux_sym_7868 _ _
    (sz _ _ (aux_sym_9936 _ _ _ _ aux_sym_1612 h_step_37357 aux_sym_2906 h_step_10703) h_step_25304 h_step_40170) (sz _ _ (aux_sym_9936 _ _ _ _ h_step_37357 h_step_37357 h_step_10703 h_step_10703) h_step_40170 h_step_40170))
  have aux_sym_755 := ((h_step_43374 z⁻¹ z⁻¹ z⁻¹ hzi hzi hzi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' h_step_40170 2))
  have aux_sym_768 := hB z (-x) B hz hX h_step_43680 h_step_29963 (aux_sym_9936 _ _ _ _ aux_sym_7331 aux_sym_1718 aux_sym_7755 aux_sym_8599) (aux_sym_9936 _ _ _ _ h_step_37357 aux_sym_1718 h_step_10703 aux_sym_8599)
    (aux_sym_9936 _ _ _ _ aux_sym_1403 aux_sym_1718 c1 aux_sym_8599) (aux_sym_9936 _ _ _ _ m1 aux_sym_1718 aux_sym_6466 aux_sym_8599)
  have aux_sym_4699 := hB z (-y) B hz hY h_step_43680 h_step_25304 (aux_sym_9936 _ _ _ _ aux_sym_7331 aux_sym_1612 aux_sym_7755 aux_sym_2906) (aux_sym_9936 _ _ _ _ h_step_37357 aux_sym_1612 h_step_10703 aux_sym_2906)
    (aux_sym_9936 _ _ _ _ aux_sym_1403 aux_sym_1612 c1 aux_sym_2906) (aux_sym_9936 _ _ _ _ m1 aux_sym_1612 aux_sym_6466 aux_sym_2906)
  have aux_sym_6595 := aux_sym_768.2.2.1
  have aux_sym_8197 := aux_sym_768.2.2.2
  have h_step_33036 := aux_sym_4699.2.2.1
  have aux_sym_8291 := aux_sym_4699.2.2.2
  rw [← div_eq_mul_inv, eq_of_valuation_derivation_lem_106 D w δ q hap (-x) (-y / z) hX h_step_27161,
    eq_of_valuation_derivation_lem_106 D w δ q hap z⁻¹ (-y / z) hzi h_step_27161] at e1
  rw [← div_eq_mul_inv, eq_of_valuation_derivation_lem_106 D w δ q hap (-y) (-x) hY hX] at e2
  rw [← div_eq_mul_inv, eq_of_valuation_derivation_lem_106 D w δ q hap (-y) z⁻¹ hY hzi] at aux_sym_7858
  rw [eq_of_derivation_lem_86 D z hz] at aux_sym_755
  rw [eq_of_valuation_derivation_lem_106 D w δ q hap (-z) (-x) (neg_ne_zero.2 hz) hX,
    eq_of_derivation_lem_324 D x] at aux_sym_8197
  rw [eq_of_derivation_lem_324 D y] at aux_sym_8291
  have pr : ∀ g k : F, w g ≤ B → w k ≤ B → w (g * k) ≤ B ^ 2 := fun g k hg hk => by
    rw [Valuation.map_mul, sq]
    exact mul_le_mul' hg hk
  have aux_sym_3783 : w (2 * (-(aux_sym_165 D x * aux_sym_165 D x) - aux_sym_165 D y * aux_sym_165 D y + aux_sym_165 D x * aux_sym_165 D z + aux_sym_165 D y * aux_sym_165 D z -
      aux_sym_165 D z * aux_sym_165 D z)) ≤ w 2 * B ^ 2 := by
    rw [Valuation.map_mul]
    refine mul_le_mul' le_rfl ?_
    refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ (pr _ _ h_step_29871 h_step_29871)) (pr _ _ h_step_12583 h_step_43680)) (pr _ _ h_step_29871 h_step_43680))
      (pr _ _ h_step_43680 h_step_43680)
    rw [Valuation.map_neg]
    exact pr _ _ h_step_12583 h_step_12583
  have s1 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w e1 e2) aux_sym_6595) aux_sym_8197
  have s2 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w s1 aux_sym_7858) h_step_33036) aux_sym_8291
  have hsum := Valuation.map_add_le w (Valuation.map_add_le w s2 aux_sym_755) aux_sym_3783
  refine le_trans (le_of_eq (congrArg w ?_)) hsum
  rw [eq_of_derivation_lem_450 D x z hx hz, eq_of_derivation_lem_450 D y z hy hz]
  ring

theorem eq_of_derivation_lem_546 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g k : F) :
    aux_sym_198 D δ q g k = aux_sym_198 D δ q k g := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_198 aux_sym_5167.aux_sym_6426.aux_sym_4775 aux_sym_5167.AuxNs3564.symbol
  ring

theorem eq_of_derivation_lem_128 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_165 D (a * b) = aux_sym_165 D a + aux_sym_165 D b := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_356 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem le_of_valuation_derivation_lem_424 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (h_step_6258 : w (aux_sym_165 D k) ≤ B) (hj : w (aux_sym_4775 D δ g k) ≤ B) :
    w (aux_sym_4775 D δ (-g) k) ≤ B ∧ w (aux_sym_4775 D δ g⁻¹ k) ≤ B ∧ w (aux_sym_4775 D δ k g) ≤ B := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := le_of_valuation_derivation_lem_171 D w δ hap (-1) g k (by norm_num) hg hk
    have e : aux_sym_4775 D δ (-g) k = (aux_sym_4775 D δ (-1 * g) k - aux_sym_4775 D δ (-1) k - aux_sym_4775 D δ g k) +
        aux_sym_4775 D δ (-1) k + aux_sym_4775 D δ g k := by
      rw [neg_one_mul]; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h1.trans h_step_6258) (h2.trans h_step_6258)) hj
  · obtain ⟨h1, -, h3, -⟩ := le_of_valuation_derivation_lem_171 D w δ hap g⁻¹ g k (inv_ne_zero hg) hg hk
    have e : aux_sym_4775 D δ g⁻¹ k = -(aux_sym_4775 D δ (g⁻¹ * g) k - aux_sym_4775 D δ g⁻¹ k - aux_sym_4775 D δ g k) +
        aux_sym_4775 D δ 1 k - aux_sym_4775 D δ g k := by
      rw [inv_mul_cancel₀ hg]; ring
    rw [e]
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ (h3.trans h_step_6258)) hj
    rw [Valuation.map_neg]
    exact h1.trans h_step_6258
  · have e : aux_sym_4775 D δ k g = -aux_sym_4775 D δ g k := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_4775 aux_sym_5167.AuxNs3564.symbol
      ring
    rw [e, Valuation.map_neg]
    exact hj

theorem le_of_valuation_derivation_lem_227 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (h_step_41157 : w (aux_sym_165 D g) ≤ B) (h_step_6258 : w (aux_sym_165 D k) ≤ B)
    (hj : w (aux_sym_4775 D δ g k) ≤ B) :
    w (aux_sym_165 D (-g)) ≤ B ∧ w (aux_sym_165 D (-k)) ≤ B ∧ w (aux_sym_4775 D δ (-g) (-k)) ≤ B ∧
      w (aux_sym_4775 D δ (-g)⁻¹ (-k)) ≤ B ∧ w (aux_sym_4775 D δ 1 (-k)) ≤ B ∧ w (aux_sym_4775 D δ (-1) (-k)) ≤ B := by
  have aux_sym_6568 : -g ≠ 0 := neg_ne_zero.2 hg
  have aux_sym_2375 : -k ≠ 0 := neg_ne_zero.2 hk
  have aux_sym_9350 : w (aux_sym_165 D (-g)) ≤ B := by rw [eq_of_derivation_lem_356]; exact h_step_41157
  have ok : w (aux_sym_165 D (-k)) ≤ B := by rw [eq_of_derivation_lem_356]; exact h_step_6258
  have a1 := (le_of_valuation_derivation_lem_424 D w δ hap g k B hg hk h_step_6258 hj).1
  have a2 := (le_of_valuation_derivation_lem_424 D w δ hap (-g) k B aux_sym_6568 hk h_step_6258 a1).2.2
  have a3 := (le_of_valuation_derivation_lem_424 D w δ hap k (-g) B hk aux_sym_6568 aux_sym_9350 a2).1
  have aux_sym_6438 := (le_of_valuation_derivation_lem_424 D w δ hap (-k) (-g) B aux_sym_2375 aux_sym_6568 aux_sym_9350 a3).2.2
  have aux_sym_6135 := (le_of_valuation_derivation_lem_424 D w δ hap (-g) (-k) B aux_sym_6568 aux_sym_2375 ok aux_sym_6438).2.1
  obtain ⟨-, h2, h3, -⟩ := le_of_valuation_derivation_lem_171 D w δ hap 1 1 (-k) one_ne_zero one_ne_zero aux_sym_2375
  exact ⟨aux_sym_9350, ok, aux_sym_6438, aux_sym_6135, h3.trans ok, h2.trans ok⟩

theorem aux_le_lem_6025 : AuxNs263 → Val fun D u w δ q => ∀ B : Γ, (∀ i j, w (aux_sym_165 D (u i / u j)) ≤ B) →
    w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (aux_sym_4775 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w (aux_sym_260 D δ q u + aux_sym_260 D δ q (u ∘ Equiv.swap 0 1) + aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) +
      aux_sym_260 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - aux_sym_9676 D u ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr B hom hj1 hj2 h_step_16832
  have aux_sym_8036 := hu.ne
  have h_step_5417 : u 1 / u 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_22063 : u 0 / u 3 ≠ 0 := div_ne_zero (aux_sym_8036 0) (aux_sym_8036 3)
  have h_step_24309 : u 2 / u 3 ≠ 0 := div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3)
  have hC := aux_ne_zero_lem_654 hL K F D u hu w δ q h2 hap hfr (u 1 / u 3) (u 0 / u 3) (u 2 / u 3) B
    h_step_5417 h_step_22063 h_step_24309 (hom 1 3) (hom 0 3) (hom 2 3) h_step_16832 hj1
    (le_of_valuation_derivation_lem_424 D w δ hap _ _ B h_step_22063 h_step_24309 (hom 2 3) hj2).2.2
  have e1 : -(u 1 / u 3) / (u 2 / u 3) = -u 1 / u 2 := by field_simp [aux_sym_8036 3]
  have e2 : -(u 0 / u 3) / (u 2 / u 3) = -u 0 / u 2 := by field_simp [aux_sym_8036 3]
  have aux_sym_7858 : u 1 / u 3 / (u 2 / u 3) = u 1 / u 2 := by field_simp [aux_sym_8036 3]
  have aux_sym_755 : u 0 / u 3 / (u 2 / u 3) = u 0 / u 2 := by field_simp [aux_sym_8036 3]
  rw [e1, e2, aux_sym_7858, aux_sym_755] at hC
  simp only [← neg_div] at hC
  rw [eq_of_derivation_lem_546 D δ q (-u 2 / u 3) (-u 0 / u 3)] at hC
  have h0 : aux_sym_260 D δ q u = aux_sym_198 D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  have h1 : aux_sym_260 D δ q (u ∘ Equiv.swap 0 1) = aux_sym_198 D δ q (-u 0 / u 3) (-u 2 / u 3) := rfl
  have h2' : aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) = aux_sym_198 D δ q (-u 1 / u 3) (-u 0 / u 3) := rfl
  have h_step_54981 : aux_sym_260 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      aux_sym_198 D δ q (-u 1 / u 2) (-u 0 / u 2) := rfl
  have hg : aux_sym_165 D (u 0 / u 1) = aux_sym_165 D (u 0 / u 2) - aux_sym_165 D (u 1 / u 2) := by
    have e : u 0 / u 2 = u 0 / u 1 * (u 1 / u 2) := by field_simp [aux_sym_8036 1, aux_sym_8036 2]
    rw [e, eq_of_derivation_lem_128 D _ _ (div_ne_zero (aux_sym_8036 0) (aux_sym_8036 1))
      (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 2))]
    ring
  have key : aux_sym_260 D δ q u + aux_sym_260 D δ q (u ∘ Equiv.swap 0 1) + aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) +
      aux_sym_260 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - aux_sym_9676 D u ^ 2 =
      (aux_sym_198 D δ q (-u 1 / u 2) (-u 0 / u 2) - aux_sym_198 D δ q (-u 1 / u 3) (-u 0 / u 3) -
        aux_sym_198 D δ q (-u 1 / u 3) (-u 2 / u 3) - aux_sym_198 D δ q (-u 0 / u 3) (-u 2 / u 3) -
        aux_sym_165 D (u 1 / u 2) ^ 2 - aux_sym_165 D (u 0 / u 2) ^ 2 - aux_sym_165 D (u 2 / u 3) ^ 2) +
      2 * (aux_sym_198 D δ q (-u 1 / u 3) (-u 2 / u 3) + aux_sym_198 D δ q (-u 0 / u 3) (-u 2 / u 3) +
        aux_sym_198 D δ q (-u 1 / u 3) (-u 0 / u 3) + aux_sym_165 D (u 1 / u 2) * aux_sym_165 D (u 0 / u 2) -
        aux_sym_165 D (u 0 / u 2) * aux_sym_165 D (u 2 / u 3) + aux_sym_165 D (u 1 / u 2) * aux_sym_165 D (u 2 / u 3)) := by
    rw [h0, h1, h2', h_step_54981]
    unfold aux_sym_5167.aux_sym_6426.aux_sym_9676
    rw [hg]
    ring
  rw [key]
  have hF : ∀ g k : F, g ≠ 0 → k ≠ 0 → w (aux_sym_165 D g) ≤ B → w (aux_sym_165 D k) ≤ B →
      w (aux_sym_4775 D δ g k) ≤ B → w (aux_sym_198 D δ q (-g) (-k)) ≤ B ^ 2 := by
    intro g k hg hk h_step_41157 h_step_6258 hj
    obtain ⟨a, b, c, d, e, f⟩ := le_of_valuation_derivation_lem_227 D w δ hap g k B hg hk h_step_41157 h_step_6258 hj
    exact (aux_ne_zero_lem_679 hL K F D u hu w δ q h2 hap hfr (-g) (-k) B (neg_ne_zero.2 hg)
      (neg_ne_zero.2 hk) a b c d e f).2.1
  have aux_sym_5369 := hF _ _ h_step_5417 h_step_24309 (hom 1 3) (hom 2 3) hj1
  have aux_sym_4354 := hF _ _ h_step_22063 h_step_24309 (hom 0 3) (hom 2 3) hj2
  have aux_sym_10335 := hF _ _ h_step_5417 h_step_22063 (hom 1 3) (hom 0 3) h_step_16832
  simp only [← neg_div] at aux_sym_5369 aux_sym_4354 aux_sym_10335
  have aux_sym_4104 : ∀ i j k l : Fin 4, w (aux_sym_165 D (u i / u j) * aux_sym_165 D (u k / u l)) ≤ B ^ 2 := by
    intro i j k l
    rw [map_mul, sq]
    exact mul_le_mul' (hom i j) (hom k l)
  have hX : w (aux_sym_198 D δ q (-u 1 / u 3) (-u 2 / u 3) + aux_sym_198 D δ q (-u 0 / u 3) (-u 2 / u 3) +
      aux_sym_198 D δ q (-u 1 / u 3) (-u 0 / u 3) + aux_sym_165 D (u 1 / u 2) * aux_sym_165 D (u 0 / u 2) -
      aux_sym_165 D (u 0 / u 2) * aux_sym_165 D (u 2 / u 3) + aux_sym_165 D (u 1 / u 2) * aux_sym_165 D (u 2 / u 3)) ≤ B ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ (Valuation.map_add_le _ aux_sym_5369 aux_sym_4354) aux_sym_10335) (aux_sym_4104 1 2 0 2)) (aux_sym_4104 0 2 2 3)) (aux_sym_4104 1 2 2 3)
  refine Valuation.map_add_le _ hC ?_
  rw [map_mul]
  exact mul_le_mul' le_rfl hX

theorem eq_of_derivation_lem_433 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_4775 aux_sym_5167.AuxNs3564.symbol
  ring

theorem eq_of_derivation_lem_206 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_198
  rw [eq_of_derivation_lem_433 D δ g h]
  ring

theorem le_of_valuation_derivation_lem_31 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) (B : Γ)
    (hg : w (aux_sym_165 D g) ≤ B) (hh' : w (aux_sym_165 D h) ≤ B) (hj : w (aux_sym_4775 D δ h g) ≤ B) :
    size D w δ g h ≤ B := by
  unfold aux_sym_5167.aux_sym_6426.size
  rw [eq_of_derivation_lem_433 D δ g h, Valuation.map_neg]
  exact max_le hj (max_le hg hh')

theorem le_of_valuation_lem_478 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu3 : u 3 ≠ 0) (h3 : w (u 3) = aux_sym_4 w u) (X : F) (B : Γ)
    (hX : w X ≤ w 2 * (aux_sym_4 w u * B) ^ 2) : w (X / u 3 ^ 2) ≤ w 2 * B ^ 2 := by
  have aux_sym_8036 : aux_sym_4 w u ^ 2 ≠ 0 := pow_ne_zero _ (h3 ▸ (Valuation.ne_zero_iff w).2 hu3)
  rw [map_div₀, map_pow, h3, div_eq_mul_inv]
  calc w X * (aux_sym_4 w u ^ 2)⁻¹ ≤ (w 2 * B ^ 2 * aux_sym_4 w u ^ 2) * (aux_sym_4 w u ^ 2)⁻¹ :=
        mul_le_mul' (by rw [mul_pow, mul_comm (aux_sym_4 w u ^ 2), ← mul_assoc] at hX; exact hX) le_rfl
    _ = w 2 * B ^ 2 := by rw [mul_assoc _ (aux_sym_4 w u ^ 2), mul_inv_cancel₀ aux_sym_8036, mul_one]

theorem le_of_valuation_lem_247 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h3 : w (u 3) = aux_sym_4 w u) (a b : Fin 4) (s t : Γ) (x : F) (B : Γ) (hs : s ≤ B)
    (ht : t ≤ B) (ho : w x ≤ B) :
    w 2 * max (max (w (u a) * s) (w (u b) * t)) (w (u 3 * x)) ^ 2 ≤ w 2 * (aux_sym_4 w u * B) ^ 2 := by
  refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ 2)
  refine max_le (max_le ?_ ?_) ?_
  · exact mul_le_mul' (aux_sym_896 w u a) hs
  · exact mul_le_mul' (aux_sym_896 w u b) ht
  · rw [map_mul, h3]; exact mul_le_mul' le_rfl ho

theorem aux_le_lem_5390 : AuxNs411 → Val fun D u w δ q => w (u 3) = aux_sym_4 w u → ∀ B : Γ,
    (∀ i j, w (aux_sym_165 D (u i / u j)) ≤ B) →
    w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (aux_sym_4775 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w ((u 2 / u 3) ^ 2 * aux_sym_260 D δ q u + (u 0 / u 3) ^ 2 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) -
      u 0 / u 3 * (u 2 / u 3) * aux_sym_165 D (u 1 / u 3) * (aux_sym_165 D (u 0 / u 2) + aux_sym_165 D (u 1 / u 3))) ≤
        w 2 * B ^ 2 ∧
    w ((u 2 / u 3) ^ 2 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 1) +
      (u 1 / u 3) ^ 2 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) -
      u 1 / u 3 * (u 2 / u 3) * aux_sym_165 D (u 0 / u 3) * (aux_sym_165 D (u 1 / u 2) + aux_sym_165 D (u 0 / u 3))) ≤
        w 2 * B ^ 2 := by
  intro hK K F _ _ _ _ _ D u hu w δ q h2 hap hfr h3 B hom h_step_39746 h_step_31869 h_step_13258
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have a0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have a1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have a2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have a3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  have aux_sym_8407 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have aux_sym_6691 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have aux_sym_5404 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  obtain ⟨c, c0, c1, c2, aux_sym_10146⟩ : ∃ c : Equiv.Perm (Fin 4), c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0 ∧ c 3 = 3 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide⟩
  have d1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have d2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
  have d3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  have hjs : ∀ g h : F, w (aux_sym_4775 D δ h g) = w (aux_sym_4775 D δ g h) := fun g h => by
    rw [eq_of_derivation_lem_433 D δ h g, Valuation.map_neg]
  constructor
  · have k := (hK K F D (u ∘ Equiv.swap 1 2) (aux_lem_9629 D u hu _) w δ q h2 hap hfr
      (by rw [aux_sym_7268]; simpa [a3] using h3)).2
    simp only [Function.comp_apply, aux_sym_5167.aux_sym_6426.aux_sym_260, aux_sym_5167.aux_sym_6426.aux_sym_9676, a0, a1, a2, a3, aux_sym_8407, aux_sym_6691,
      aux_sym_5404] at k
    have e : (u 2 / u 3) ^ 2 * aux_sym_260 D δ q u + (u 0 / u 3) ^ 2 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) -
        u 0 / u 3 * (u 2 / u 3) * aux_sym_165 D (u 1 / u 3) * (aux_sym_165 D (u 0 / u 2) + aux_sym_165 D (u 1 / u 3)) =
        (u 2 ^ 2 * aux_sym_198 D δ q (-u 2 / u 3) (-u 1 / u 3) + u 0 ^ 2 * aux_sym_198 D δ q (-u 0 / u 3)
          (-u 1 / u 3) - u 0 * u 2 * aux_sym_165 D (u 1 / u 3) * (aux_sym_165 D (u 0 / u 2) + aux_sym_165 D (u 1 / u 3))) /
          u 3 ^ 2 := by
      simp only [aux_sym_5167.aux_sym_6426.aux_sym_260, Function.comp_apply, d1, d2, d3]
      rw [eq_of_derivation_lem_206 D δ q (-u 2 / u 3), eq_of_derivation_lem_206 D δ q (-u 0 / u 3)]
      ring
    rw [e]
    refine le_of_valuation_lem_478 w u hu3 h3 _ B (le_trans k ?_)
    refine le_of_valuation_lem_247 w u h3 2 0 _ _ _ B ?_ ?_ (hom 1 3)
    · exact le_of_valuation_derivation_lem_31 D w δ _ _ B (hom 2 3) (hom 1 3) h_step_39746
    · exact le_of_valuation_derivation_lem_31 D w δ _ _ B (hom 0 3) (hom 1 3) h_step_13258
  · have k := (hK K F D (u ∘ c) (aux_lem_9629 D u hu _) w δ q h2 hap
      hfr (by rw [aux_sym_7268]; simpa [aux_sym_10146] using h3)).2
    simp only [Function.comp_apply, aux_sym_5167.aux_sym_6426.aux_sym_260, aux_sym_5167.aux_sym_6426.aux_sym_9676, c0, c1, c2, aux_sym_10146, aux_sym_8407, aux_sym_6691,
      aux_sym_5404] at k
    have e : (u 2 / u 3) ^ 2 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 1) +
        (u 1 / u 3) ^ 2 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) -
        u 1 / u 3 * (u 2 / u 3) * aux_sym_165 D (u 0 / u 3) * (aux_sym_165 D (u 1 / u 2) + aux_sym_165 D (u 0 / u 3)) =
        (u 2 ^ 2 * aux_sym_198 D δ q (-u 2 / u 3) (-u 0 / u 3) + u 1 ^ 2 * aux_sym_198 D δ q (-u 1 / u 3)
          (-u 0 / u 3) - u 1 * u 2 * aux_sym_165 D (u 0 / u 3) * (aux_sym_165 D (u 1 / u 2) + aux_sym_165 D (u 0 / u 3))) /
          u 3 ^ 2 := by
      simp only [aux_sym_5167.aux_sym_6426.aux_sym_260, Function.comp_apply, aux_sym_8407, aux_sym_6691, aux_sym_5404, d1, d2, d3]
      rw [eq_of_derivation_lem_206 D δ q (-u 0 / u 3) (-u 2 / u 3)]
      ring
    rw [e]
    refine le_of_valuation_lem_478 w u hu3 h3 _ B (le_trans k ?_)
    refine le_of_valuation_lem_247 w u h3 2 1 _ _ _ B ?_ ?_ (hom 0 3)
    · exact le_of_valuation_derivation_lem_31 D w δ _ _ B (hom 2 3) (hom 0 3) h_step_31869
    · exact le_of_valuation_derivation_lem_31 D w δ _ _ B (hom 1 3) (hom 0 3) (by rw [hjs]; exact h_step_13258)

theorem eq_of_derivation_lem_388 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) : aux_sym_165 D (a / c) = aux_sym_165 D a - aux_sym_165 D c := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_zero_of_derivation_sum_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (aux_sym_8036 : ∀ i, u i ≠ 0) :
    u 0 * aux_sym_165 D (u 0) + u 1 * aux_sym_165 D (u 1) + u 2 * aux_sym_165 D (u 2) + u 3 * aux_sym_165 D (u 3) = 0 := by
  have h : ∀ i, u i * aux_sym_165 D (u i) = D (u i) := fun i => by
    unfold aux_sym_165
    exact mul_div_cancel₀ _ (aux_sym_8036 i)
  rw [h, h, h, h, ← map_add, ← map_add, ← map_add]
  rw [Fin.sum_univ_four] at hsum
  rw [hsum, map_zero]

theorem aux_lem_16697 {F : Type} [Field F] (aux_sym_3389 aux_sym_8407 aux_sym_6691 aux_sym_6643 aux_sym_3055 aux_sym_2416 aux_sym_9490 H0 H1 H2 aux_sym_5587 : F)
    (hs : aux_sym_3389 + aux_sym_8407 + aux_sym_6691 + 1 = 0) (ht : aux_sym_3389 * aux_sym_6643 + aux_sym_8407 * aux_sym_3055 + aux_sym_6691 * aux_sym_2416 + aux_sym_9490 = 0) :
    H2 - aux_sym_6691 ^ 2 * aux_sym_5587 + aux_sym_6691 * (aux_sym_6643 - aux_sym_3055) * ((aux_sym_6643 - aux_sym_3055) + (aux_sym_2416 - aux_sym_9490)) =
      -aux_sym_6691 ^ 2 * (H0 + H1 + H2 + aux_sym_5587 - ((aux_sym_6643 - aux_sym_3055) + (aux_sym_2416 - aux_sym_9490)) ^ 2) +
        (aux_sym_6691 ^ 2 * H0 + aux_sym_3389 ^ 2 * H2 - aux_sym_3389 * aux_sym_6691 * (aux_sym_3055 - aux_sym_9490) * ((aux_sym_6643 - aux_sym_2416) + (aux_sym_3055 - aux_sym_9490))) +
        (aux_sym_6691 ^ 2 * H1 + aux_sym_8407 ^ 2 * H2 - aux_sym_8407 * aux_sym_6691 * (aux_sym_6643 - aux_sym_9490) * ((aux_sym_3055 - aux_sym_2416) + (aux_sym_6643 - aux_sym_9490))) +
        2 * (aux_sym_3389 * aux_sym_8407 - aux_sym_6691) * H2 +
        2 * (aux_sym_6691 * ((aux_sym_3055 - aux_sym_2416) * (aux_sym_3389 * (aux_sym_3055 - aux_sym_9490) + aux_sym_8407 * (aux_sym_6643 - aux_sym_9490)) -
          ((aux_sym_6643 - aux_sym_3055) + (aux_sym_2416 - aux_sym_9490)) * (aux_sym_3389 * (aux_sym_6643 - aux_sym_3055) + aux_sym_6691 * ((aux_sym_6643 - aux_sym_3055) + (aux_sym_2416 - aux_sym_9490))))) := by
  linear_combination
    (-H2*aux_sym_3389 - H2*aux_sym_8407 + H2*aux_sym_6691 + H2 + aux_sym_3389^2*aux_sym_6691*aux_sym_6643^2 + 2*aux_sym_3389*aux_sym_8407*aux_sym_6691*aux_sym_6643*aux_sym_3055 + 2*aux_sym_3389*aux_sym_6691^2*aux_sym_6643*aux_sym_2416
      + 2*aux_sym_3389*aux_sym_6691*aux_sym_6643^2 - 2*aux_sym_3389*aux_sym_6691*aux_sym_6643*aux_sym_3055 + aux_sym_3389*aux_sym_6691*aux_sym_6643*aux_sym_2416 + aux_sym_8407^2*aux_sym_6691*aux_sym_3055^2 + 2*aux_sym_8407*aux_sym_6691^2*aux_sym_3055*aux_sym_2416
      + 2*aux_sym_8407*aux_sym_6691*aux_sym_6643*aux_sym_3055 - 2*aux_sym_8407*aux_sym_6691*aux_sym_3055^2 + aux_sym_8407*aux_sym_6691*aux_sym_3055*aux_sym_2416 + aux_sym_6691^3*aux_sym_2416^2 + 2*aux_sym_6691^2*aux_sym_6643*aux_sym_2416 - 2*aux_sym_6691^2*aux_sym_3055*aux_sym_2416
      + aux_sym_6691^2*aux_sym_2416^2 + aux_sym_6691*aux_sym_6643^2 - 2*aux_sym_6691*aux_sym_6643*aux_sym_3055 + aux_sym_6691*aux_sym_6643*aux_sym_2416 + aux_sym_6691*aux_sym_3055^2 - aux_sym_6691*aux_sym_3055*aux_sym_2416) * hs +
    (-aux_sym_6691*(aux_sym_3389^2*aux_sym_6643 + aux_sym_3389*aux_sym_8407*aux_sym_6643 + aux_sym_3389*aux_sym_8407*aux_sym_3055 + aux_sym_3389*aux_sym_6691*aux_sym_6643 + aux_sym_3389*aux_sym_6691*aux_sym_2416 + 3*aux_sym_3389*aux_sym_6643 - 2*aux_sym_3389*aux_sym_3055 + aux_sym_3389*aux_sym_2416
      - aux_sym_3389*aux_sym_9490 + aux_sym_8407^2*aux_sym_3055 + aux_sym_8407*aux_sym_6691*aux_sym_3055 + aux_sym_8407*aux_sym_6691*aux_sym_2416 + 2*aux_sym_8407*aux_sym_6643 - aux_sym_8407*aux_sym_3055 + aux_sym_8407*aux_sym_2416 - aux_sym_8407*aux_sym_9490 + aux_sym_6691^2*aux_sym_2416
      + 2*aux_sym_6691*aux_sym_6643 - 2*aux_sym_6691*aux_sym_3055 + 2*aux_sym_6691*aux_sym_2416 - aux_sym_6691*aux_sym_9490 + aux_sym_6643 - aux_sym_3055)) * ht

theorem le_of_valuation_derivation_lem_342 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (H0 H1 H2 aux_sym_5587 : F) (B : Γ) (hsum : ∑ i, u i = 0)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (h3 : w (u 3) = aux_sym_4 w u) (hom : ∀ i j, w (aux_sym_165 D (u i / u j)) ≤ B)
    (h_step_43708 : w H2 ≤ B ^ 2) (hC : w (H0 + H1 + H2 + aux_sym_5587 - aux_sym_9676 D u ^ 2) ≤ w 2 * B ^ 2)
    (h_step_32407 : w ((u 2 / u 3) ^ 2 * H0 + (u 0 / u 3) ^ 2 * H2 -
      u 0 / u 3 * (u 2 / u 3) * aux_sym_165 D (u 1 / u 3) * (aux_sym_165 D (u 0 / u 2) + aux_sym_165 D (u 1 / u 3))) ≤
        w 2 * B ^ 2)
    (h12 : w ((u 2 / u 3) ^ 2 * H1 + (u 1 / u 3) ^ 2 * H2 -
      u 1 / u 3 * (u 2 / u 3) * aux_sym_165 D (u 0 / u 3) * (aux_sym_165 D (u 1 / u 2) + aux_sym_165 D (u 0 / u 3))) ≤
        w 2 * B ^ 2) :
    w (H2 - (u 2 / u 3) ^ 2 * aux_sym_5587 + u 2 / u 3 * aux_sym_165 D (u 0 / u 1) * aux_sym_9676 D u) ≤ w 2 * B ^ 2 := by
  have hω : ∀ i j, aux_sym_165 D (u i / u j) = aux_sym_165 D (u i) - aux_sym_165 D (u j) := fun i j =>
    eq_of_derivation_lem_388 D (aux_sym_8036 i) (aux_sym_8036 j)
  have h_step_35379 := aux_sym_8036 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 + 1 = 0 := by
    have h := hsum
    rw [Fin.sum_univ_four] at h
    field_simp
    linear_combination h
  have ht : u 0 / u 3 * aux_sym_165 D (u 0) + u 1 / u 3 * aux_sym_165 D (u 1) + u 2 / u 3 * aux_sym_165 D (u 2) +
      aux_sym_165 D (u 3) = 0 := by
    have h := eq_zero_of_derivation_sum_lem_4 D u hsum aux_sym_8036
    field_simp
    linear_combination h
  have e := aux_lem_16697 (u 0 / u 3) (u 1 / u 3) (u 2 / u 3) (aux_sym_165 D (u 0)) (aux_sym_165 D (u 1))
    (aux_sym_165 D (u 2)) (aux_sym_165 D (u 3)) H0 H1 H2 aux_sym_5587 hs ht
  rw [← hω 0 1, ← hω 2 3, ← hω 1 3, ← hω 0 2, ← hω 0 3, ← hω 1 2] at e
  unfold aux_sym_9676 at hC ⊢
  rw [e]
  have hpos : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_step_35379)
  have hb : ∀ i, w (u i / u 3) ≤ 1 := fun i => by
    rw [map_div₀]
    exact (div_le_one₀ hpos).2 (h3 ▸ aux_sym_896 w u i)
  have hm : ∀ x y : F, w x ≤ 1 → w y ≤ B → w (x * y) ≤ B := fun x y hx hy => by
    rw [map_mul]
    simpa using mul_le_mul' hx hy
  have hga : w (aux_sym_165 D (u 0 / u 1) + aux_sym_165 D (u 2 / u 3)) ≤ B := w.map_add_le (hom 0 1) (hom 2 3)
  have h_step_45557 : ∀ x y : F, w x ≤ B → w y ≤ B → w (x * y) ≤ B ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]
    exact mul_le_mul' hx hy
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ h_step_32407) h12) ?_) ?_
  · rw [map_mul, Valuation.map_neg, map_pow]
    calc _ ≤ 1 * (w 2 * B ^ 2) := mul_le_mul' (pow_le_one' (hb 2) 2) hC
      _ = _ := one_mul _
  · have hb01 : w (u 0 / u 3 * (u 1 / u 3) - u 2 / u 3) ≤ 1 :=
      w.map_sub_le (by rw [map_mul]; exact mul_le_one' (hb 0) (hb 1)) (hb 2)
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * 1 * B ^ 2 := mul_le_mul' (mul_le_mul' le_rfl hb01) h_step_43708
      _ = _ := by rw [mul_one]
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul]
    calc _ ≤ 1 * B ^ 2 := by
          refine mul_le_mul' (hb 2) (w.map_sub_le (h_step_45557 _ _ (hom 1 2) ?_) (h_step_45557 _ _ hga ?_))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 1 3)) (hm _ _ (hb 1) (hom 0 3))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 0 1)) (hm _ _ (hb 2) hga)
      _ = _ := one_mul _

theorem eq_of_derivation_lem_345 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_165 D (a / b) = aux_sym_165 D a - aux_sym_165 D b := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem eq_zero_of_derivation_sum_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (aux_sym_8036 : ∀ i, u i ≠ 0) :
    u 0 * (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)) + u 2 * (aux_sym_165 D (u 2) - aux_sym_165 D (u 1)) +
      u 3 * (aux_sym_165 D (u 3) - aux_sym_165 D (u 1)) = 0 := by
  have hD : ∑ i, D (u i) = 0 := by rw [← map_sum, hsum, map_zero]
  have hw : ∀ i, D (u i) = u i * aux_sym_165 D (u i) := fun i => by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_165
    field_simp [aux_sym_8036 i]
  rw [Fin.sum_univ_four] at hsum hD
  rw [hw, hw, hw, hw] at hD
  linear_combination hD - aux_sym_165 D (u 1) * hsum

theorem of_derivation_sum_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (aux_sym_8036 : ∀ i, u i ≠ 0) :
    derivationDef_62 D δ q u - derivationDef_62 D δ q (u ∘ Equiv.swap 2 3) =
      u 0 / u 2 ^ 2 * (aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) -
        (u 2 / u 3) ^ 2 * aux_sym_260 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) +
        u 2 / u 3 * aux_sym_165 D (u 0 / u 1) * aux_sym_9676 D u) - 2 * aux_sym_165 D (u 0 / u 1) * aux_sym_165 D (u 1 / u 2) / u 3 := by
  have e0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := by simp
  have aux_sym_7858 : (u ∘ Equiv.swap 2 3) 3 = u 2 := by simp
  have hE := eq_zero_of_derivation_sum_lem D u hsum aux_sym_8036
  unfold derivationDef_62 aux_sym_5167.aux_sym_6426.aux_sym_9676
  rw [e0, e1, e2, aux_sym_7858, eq_of_derivation_lem_345 D (aux_sym_8036 1) (aux_sym_8036 3),
    eq_of_derivation_lem_345 D (aux_sym_8036 1) (aux_sym_8036 2), eq_of_derivation_lem_345 D (aux_sym_8036 0) (aux_sym_8036 1),
    eq_of_derivation_lem_345 D (aux_sym_8036 2) (aux_sym_8036 3), eq_of_derivation_lem_345 D (aux_sym_8036 3) (aux_sym_8036 2)]
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  generalize aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) = X at *
  generalize aux_sym_260 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) = Y at *
  generalize aux_sym_165 D (u 0) = a at *
  generalize aux_sym_165 D (u 1) = b at *
  generalize aux_sym_165 D (u 2) = c at *
  generalize aux_sym_165 D (u 3) = d at *
  rw [← sub_eq_zero]
  have hz : -(a - b + (c - d)) * (u 0 * (a - b) + u 2 * (c - b) + u 3 * (d - b)) /
      (u 2 * u 3) = 0 := by rw [hE]; simp
  rw [← hz]
  field_simp
  ring

theorem eq_of_derivation_lem_517 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_394 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) (hx : x ≠ 0) : x * aux_sym_165 D x = D x := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_165
  field_simp

theorem of_derivation_sum_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (hsum : ∑ i, v i = 0) (aux_sym_8036 : ∀ i, v i ≠ 0) :
    derivationDef_62 D δ q v - derivationDef_62 D δ q (v ∘ Equiv.swap 1 2) =
      v 0 / (v 1 ^ 2 * v 2 ^ 2) * (v 1 ^ 2 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) -
        v 2 ^ 2 * aux_sym_260 D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
        v 1 * v 2 * aux_sym_165 D (v 0 / v 3) * aux_sym_9676 D v) - 2 * aux_sym_165 D (v 0 / v 3) * aux_sym_165 D (v 2 / v 3) / v 1 := by
  have aux_sym_6589 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hS : v 0 * aux_sym_165 D (v 0) + v 1 * aux_sym_165 D (v 1) + v 2 * aux_sym_165 D (v 2) + v 3 * aux_sym_165 D (v 3) = 0 := by
    rw [eq_of_derivation_lem_394 D _ (aux_sym_8036 0), eq_of_derivation_lem_394 D _ (aux_sym_8036 1),
      eq_of_derivation_lem_394 D _ (aux_sym_8036 2), eq_of_derivation_lem_394 D _ (aux_sym_8036 3), ← map_add, ← map_add,
      ← map_add, aux_sym_6589, map_zero]
  have e1 : aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) = aux_sym_198 D δ q (-v 1 / v 3) (-v 0 / v 3) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_260
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : aux_sym_260 D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) =
      aux_sym_198 D δ q (-v 2 / v 3) (-v 0 / v 3) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_260
    simp [Equiv.swap_apply_of_ne_of_ne]
  have aux_sym_7858 : aux_sym_9676 D (v ∘ Equiv.swap 1 2) = aux_sym_165 D (v 0 / v 2) + aux_sym_165 D (v 1 / v 3) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_9676
    simp [Equiv.swap_apply_of_ne_of_ne]
  have aux_sym_755 : (v ∘ Equiv.swap 1 2) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have aux_sym_6595 : (v ∘ Equiv.swap 1 2) 1 = v 2 := by simp
  have aux_sym_8197 : (v ∘ Equiv.swap 1 2) 2 = v 1 := by simp
  have h_step_33036 : (v ∘ Equiv.swap 1 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  unfold derivationDef_62
  rw [e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197, h_step_33036]
  unfold aux_sym_5167.aux_sym_6426.aux_sym_9676
  have aux_sym_1930 := aux_sym_8036 0
  have hn1 := aux_sym_8036 1
  have hn2 := aux_sym_8036 2
  have hn3 := aux_sym_8036 3
  rw [eq_of_derivation_lem_517 D _ _ hn1 hn3, eq_of_derivation_lem_517 D _ _ aux_sym_1930 hn1,
    eq_of_derivation_lem_517 D _ _ hn2 hn3, eq_of_derivation_lem_517 D _ _ aux_sym_1930 hn2,
    eq_of_derivation_lem_517 D _ _ aux_sym_1930 hn3]
  generalize aux_sym_198 D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize aux_sym_198 D δ q (-v 2 / v 3) (-v 0 / v 3) = f2
  generalize aux_sym_165 D (v 0) = a at hS ⊢
  generalize aux_sym_165 D (v 1) = b at hS ⊢
  generalize aux_sym_165 D (v 2) = c at hS ⊢
  generalize aux_sym_165 D (v 3) = d at hS ⊢
  have hT : v 0 * a + v 1 * b + v 2 * c + v 3 * d - d * (v 0 + v 1 + v 2 + v 3) = 0 := by
    rw [hS, aux_sym_6589]
    ring
  linear_combination (norm := skip) ((a - d) - (b - d) + (c - d)) / (v 1 * v 2) * hT
  field_simp
  ring

theorem eq_of_derivation_lem_384 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : F) : aux_sym_165 D (-a) = aux_sym_165 D a := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem le_of_valuation_derivation_lem_82 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (B : Γ) (h_step_25904 : w (aux_sym_165 D a) ≤ B) (h_step_55938 : w (aux_sym_165 D b) ≤ B) (hba : w (aux_sym_4775 D δ b a) ≤ B) :
    w (aux_sym_4775 D δ a b) ≤ B ∧ w (aux_sym_4775 D δ (-a) (-b)) ≤ B := by
  have hab := (AuxNs4831.le_of_valuation_derivation_lem_171 D w δ hap a 1 b ha one_ne_zero hb).2.2.2
  have hnb := (AuxNs4831.le_of_valuation_derivation_lem_171 D w δ hap a 1 (-b) ha one_ne_zero (neg_ne_zero.2 hb)).2.2.2
  obtain ⟨h1, h2, -, -⟩ :=
    AuxNs4831.le_of_valuation_derivation_lem_171 D w δ hap (-1) a (-b) (by norm_num) ha (neg_ne_zero.2 hb)
  obtain ⟨h3, h4, -, -⟩ :=
    AuxNs4831.le_of_valuation_derivation_lem_171 D w δ hap (-1) b a (by norm_num) hb ha
  rw [eq_of_derivation_lem_384, neg_one_mul] at h1
  rw [eq_of_derivation_lem_384] at h2
  rw [neg_one_mul] at h3
  refine ⟨by rw [hab, Valuation.map_neg]; exact hba, ?_⟩
  have hX : w (aux_sym_4775 D δ (-b) a) ≤ B := by
    have e : aux_sym_4775 D δ (-b) a =
        (aux_sym_4775 D δ (-b) a - aux_sym_4775 D δ (-1) a - aux_sym_4775 D δ b a) + aux_sym_4775 D δ (-1) a + aux_sym_4775 D δ b a := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h3.trans h_step_25904) (h4.trans h_step_25904)) hba
  rw [hnb] at h1
  have e' : aux_sym_4775 D δ (-a) (-b) =
      (aux_sym_4775 D δ (-a) (-b) - aux_sym_4775 D δ (-1) (-b) - -aux_sym_4775 D δ (-b) a) + aux_sym_4775 D δ (-1) (-b) -
        aux_sym_4775 D δ (-b) a := by ring
  rw [e']
  exact Valuation.map_sub_le _ (Valuation.map_add_le _ (h1.trans h_step_55938) (h2.trans h_step_55938)) hX

theorem le_of_valuation_derivation_lem_295 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : AuxStruct248 w δ q) (g h : F)
    (hg : g ≠ 0) (hh' : h ≠ 0) (B : Γ) (hj : w (aux_sym_4775 D δ g h) ≤ B) (h_step_41157 : w (aux_sym_165 D g) ≤ B)
    (h_step_35954 : w (aux_sym_165 D h) ≤ B) : w (aux_sym_198 D δ q g h) ≤ B ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hfr.bound x) zero_le
  unfold aux_sym_198
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    calc w (q g / g ^ 2) * w (aux_sym_165 D h) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq g hg) (pow_le_pow_left' h_step_35954 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc w (q h / h ^ 2) * w (aux_sym_165 D g) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq h hh') (pow_le_pow_left' h_step_41157 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, pow_two]; exact mul_le_mul' h_step_41157 h_step_35954

theorem eq_of_derivation_lem_740 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_165 D (a / b) = aux_sym_165 D a - aux_sym_165 D b := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c * b := ⟨a / b, (div_mul_cancel₀ a hb).symm⟩
  have hc : c ≠ 0 := left_ne_zero_of_mul ha
  rw [mul_div_cancel_right₀ c hb]
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem aux_le_lem_4910 : AuxNs411 → Val fun D v w δ q => w (v 3) = aux_sym_4 w v → ∀ B : Γ,
    (∀ i j, w (aux_sym_165 D (v i / v j)) ≤ B) →
    w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3)) ≤ B → w (aux_sym_4775 D δ (v 0 / v 3) (v 2 / v 3)) ≤ B →
    w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3)) ≤ B →
    w (v 1 ^ 2 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) -
      v 2 ^ 2 * aux_sym_260 D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
      v 1 * v 2 * aux_sym_165 D (v 0 / v 3) * aux_sym_9676 D v) ≤ w 2 * (aux_sym_4 w v * B) ^ 2 := by
  intro hK K F _ _ _ _ _ D v aux_sym_6589 w δ q h2 hap hfr h3 B hom hj1 hj2 h_step_16832
  have aux_sym_8036 : ∀ i, v i ≠ 0 := aux_sym_6589.ne
  set v' := (v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2 with hv'
  have e0 : v' 0 = v 1 := congrArg v (by decide)
  have e1 : v' 1 = v 2 := congrArg v (by decide)
  have e2 : v' 2 = v 0 := congrArg v (by decide)
  have aux_sym_7858 : v' 3 = v 3 := congrArg v (by decide)
  have hs' : aux_sym_9970 D v' := aux_lem_9629 D _ (aux_lem_9629 D v aux_sym_6589 _) _
  have hn' : aux_sym_4 w v' = aux_sym_4 w v := by rw [hv', aux_sym_7268, aux_sym_7268]
  have h_step_54981 : w (v' 3) = aux_sym_4 w v' := by rw [aux_sym_7858, hn', h3]
  obtain ⟨-, hk⟩ := hK K F D v' hs' w δ q h2 hap hfr h_step_54981
  have hH : aux_sym_260 D δ q (v' ∘ Equiv.swap 0 1) = aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) := by
    unfold aux_sym_260
    simp [v', Equiv.swap_apply_def]
  have hg' : aux_sym_9676 D v' = aux_sym_165 D (v 1 / v 2) + aux_sym_165 D (v 0 / v 3) := by
    unfold aux_sym_9676
    rw [e0, e1, e2, aux_sym_7858]
  have hg : aux_sym_9676 D v = aux_sym_165 D (v 1 / v 2) + aux_sym_165 D (v 0 / v 3) + 2 * aux_sym_165 D (v 2 / v 1) := by
    unfold aux_sym_9676
    simp only [eq_of_derivation_lem_740 D _ _ (aux_sym_8036 _) (aux_sym_8036 _)]
    ring
  rw [e0, e1, e2, aux_sym_7858, hH, hg'] at hk
  obtain ⟨h_step_31081, h_step_43679⟩ := le_of_valuation_derivation_lem_82 D w δ hap (v 2 / v 3) (v 0 / v 3)
    (div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3)) (div_ne_zero (aux_sym_8036 0) (aux_sym_8036 3)) B (hom 2 3) (hom 0 3) hj2
  have h_step_45867 : w (aux_sym_260 D δ q v') ≤ B ^ 2 := by
    unfold aux_sym_260
    rw [e1, e2, aux_sym_7858, neg_div, neg_div]
    refine le_of_valuation_derivation_lem_295 D w δ q hfr _ _ (neg_ne_zero.2 (div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3)))
      (neg_ne_zero.2 (div_ne_zero (aux_sym_8036 0) (aux_sym_8036 3))) B h_step_43679 ?_ ?_
    · rw [eq_of_derivation_lem_384]; exact hom 2 3
    · rw [eq_of_derivation_lem_384]; exact hom 0 3
  have h_step_41242 : ∀ i, w (v i) ≤ aux_sym_4 w v := fun i => aux_sym_896 w v i
  have h_step_25411 : size D w δ (v 2 / v 3) (v 0 / v 3) ≤ B :=
    max_le h_step_31081 (max_le (hom 2 3) (hom 0 3))
  have h_step_45645 : size D w δ (v 1 / v 3) (v 0 / v 3) ≤ B :=
    max_le h_step_16832 (max_le (hom 1 3) (hom 0 3))
  have hM : max (max (w (v 2) * size D w δ (v 2 / v 3) (v 0 / v 3))
      (w (v 1) * size D w δ (v 1 / v 3) (v 0 / v 3))) (w (v 3 * aux_sym_165 D (v 0 / v 3))) ≤
      aux_sym_4 w v * B := by
    refine max_le (max_le (mul_le_mul' (h_step_41242 2) h_step_25411) (mul_le_mul' (h_step_41242 1) h_step_45645)) ?_
    rw [map_mul]
    exact mul_le_mul' (h_step_41242 3) (hom 0 3)
  have hK' : w (v 2 ^ 2 * aux_sym_260 D δ q v' + v 1 ^ 2 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) -
      v 1 * v 2 * aux_sym_165 D (v 0 / v 3) * (aux_sym_165 D (v 1 / v 2) + aux_sym_165 D (v 0 / v 3))) ≤
      w 2 * (aux_sym_4 w v * B) ^ 2 :=
    hk.trans (mul_le_mul_right (pow_le_pow_left' hM 2) _)
  have hX : w (2 * v 2 ^ 2 * aux_sym_260 D δ q v') ≤ w 2 * (aux_sym_4 w v * B) ^ 2 := by
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow_left' (h_step_41242 2) 2) h_step_45867) _
  have hY : w (2 * v 1 * v 2 * aux_sym_165 D (v 0 / v 3) * aux_sym_165 D (v 2 / v 1)) ≤
      w 2 * (aux_sym_4 w v * B) ^ 2 := by
    have e : 2 * v 1 * v 2 * aux_sym_165 D (v 0 / v 3) * aux_sym_165 D (v 2 / v 1) =
        2 * ((v 1 * aux_sym_165 D (v 0 / v 3)) * (v 2 * aux_sym_165 D (v 2 / v 1))) := by ring
    rw [e, map_mul, map_mul, pow_two]
    refine mul_le_mul_right (mul_le_mul' ?_ ?_) _
    · rw [map_mul]; exact mul_le_mul' (h_step_41242 1) (hom 0 3)
    · rw [map_mul]; exact mul_le_mul' (h_step_41242 2) (hom 2 1)
  have hT : v 1 ^ 2 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) - v 2 ^ 2 * aux_sym_260 D δ q v' -
      v 1 * v 2 * aux_sym_165 D (v 0 / v 3) * aux_sym_9676 D v =
      (v 2 ^ 2 * aux_sym_260 D δ q v' + v 1 ^ 2 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) -
        v 1 * v 2 * aux_sym_165 D (v 0 / v 3) * (aux_sym_165 D (v 1 / v 2) + aux_sym_165 D (v 0 / v 3))) -
      2 * v 2 ^ 2 * aux_sym_260 D δ q v' - 2 * v 1 * v 2 * aux_sym_165 D (v 0 / v 3) * aux_sym_165 D (v 2 / v 1) := by
    rw [hg]; ring
  rw [hT]
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hK' hX) hY

theorem eq_of_derivation_lem_183 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g k : F) : aux_sym_4775 D δ k g = -aux_sym_4775 D δ g k := by
  unfold aux_sym_4775 symbol
  rw [mul_comm k g]
  ring

theorem eq_zero_of_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : aux_sym_4775 D δ g g = 0 := by
  unfold aux_sym_4775 symbol
  simp

theorem le_of_valuation_derivation_lem_90 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g k : F) (B : Γ)
    (h : w (aux_sym_4775 D δ g k) ≤ B) : w (aux_sym_4775 D δ k g) ≤ B := by
  rw [eq_of_derivation_lem_183, Valuation.map_neg]
  exact h

theorem le_of_valuation_derivation_lem_103 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (g g' k : F)
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (aux_sym_4775 D δ g k) ≤ B)
    (h2 : w (aux_sym_4775 D δ g' k) ≤ B) (hk' : w (aux_sym_165 D k) ≤ B) : w (aux_sym_4775 D δ (g * g') k) ≤ B := by
  have hA := (le_of_valuation_derivation_lem_171 D w δ hap g g' k hg hg' hk).1
  have e : aux_sym_4775 D δ (g * g') k =
      (aux_sym_4775 D δ (g * g') k - aux_sym_4775 D δ g k - aux_sym_4775 D δ g' k) + aux_sym_4775 D δ g k + aux_sym_4775 D δ g' k := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (hA.trans hk') h1)) h2)

theorem le_of_valuation_derivation_lem_71 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (aux_sym_4775 D δ g k) ≤ B) (hk' : w (aux_sym_165 D k) ≤ B) :
    w (aux_sym_4775 D δ g⁻¹ k) ≤ B := by
  obtain ⟨hA, -, h_step_28776, -⟩ := le_of_valuation_derivation_lem_171 D w δ hap g g⁻¹ k hg (inv_ne_zero hg) hk
  rw [mul_inv_cancel₀ hg] at hA
  have e : aux_sym_4775 D δ g⁻¹ k =
      aux_sym_4775 D δ 1 k - aux_sym_4775 D δ g k - (aux_sym_4775 D δ 1 k - aux_sym_4775 D δ g k - aux_sym_4775 D δ g⁻¹ k) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
    (max_le (h_step_28776.trans hk') h1)) (hA.trans hk'))

theorem le_of_valuation_derivation_lem_185 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (aux_sym_4775 D δ g k) ≤ B) (hk' : w (aux_sym_165 D k) ≤ B) :
    w (aux_sym_4775 D δ (-g) k) ≤ B := by
  have h := (le_of_valuation_derivation_lem_171 D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk).2.1
  rw [neg_eq_neg_one_mul g]
  exact le_of_valuation_derivation_lem_103 D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk B (h.trans hk')
    h1 hk'

theorem eq_of_derivation_lem_577 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem le_of_valuation_lem_188 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hq : AuxStruct248 w δ q) (g : F) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have h0 : w g ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hg)
  rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 h0)]
  exact hq.bound g

theorem le_of_valuation_derivation_lem_257 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : AuxStruct248 w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (B : Γ) (hj : w (aux_sym_4775 D δ g h) ≤ B) (h_step_41157 : w (aux_sym_165 D g) ≤ B)
    (h_step_35954 : w (aux_sym_165 D h) ≤ B) : w (aux_sym_198 D δ q g h) ≤ B ^ 2 := by
  unfold aux_sym_198
  have t1 : w (aux_sym_4775 D δ g h ^ 2) ≤ B ^ 2 := by rw [map_pow]; exact pow_le_pow_left' hj 2
  have t2 : w (q g / g ^ 2 * aux_sym_165 D h ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (le_of_valuation_lem_188 w δ q hq g hg) (pow_le_pow_left' h_step_35954 2)).trans_eq
      (one_mul _)
  have aux_sym_9222 : w (q h / h ^ 2 * aux_sym_165 D g ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (le_of_valuation_lem_188 w δ q hq h hh) (pow_le_pow_left' h_step_41157 2)).trans_eq
      (one_mul _)
  have aux_sym_8421 : w (aux_sym_165 D g * aux_sym_165 D h) ≤ B ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' h_step_41157 h_step_35954
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (le_trans (Valuation.map_add _ _ _) (max_le t1 t2)) aux_sym_9222)) aux_sym_8421)

theorem le_of_valuation_derivation_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0)
    (B : Γ) (hom : ∀ i j, w (aux_sym_165 D (u i / u j)) ≤ B) (hj1 : w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B)
    (hj2 : w (aux_sym_4775 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B) (h_step_16832 : w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B)
    (a b c : Fin 4) : w (aux_sym_4775 D δ (u a / u c) (u b / u c)) ≤ B ∧
      ∀ q : F → F, AuxStruct248 w δ q → w (aux_sym_198 D δ q (-u a / u c) (-u b / u c)) ≤ B ^ 2 := by
  have h3 : u 3 ≠ 0 := aux_sym_8036 3
  have h_step_46345 : ∀ i, u i / u 3 ≠ 0 := fun i => div_ne_zero (aux_sym_8036 i) h3
  have hX : ∀ i j, w (aux_sym_4775 D δ (u i / u 3) (u j / u 3)) ≤ B := by
    have h_step_32283 : u 3 / u 3 = 1 := div_self h3
    have aux_sym_3753 : ∀ j, w (aux_sym_4775 D δ 1 (u j / u 3)) ≤ B := fun j =>
      ((le_of_valuation_derivation_lem_171 D w δ hap 1 1 (u j / u 3) one_ne_zero one_ne_zero
        (h_step_46345 j)).2.2.1).trans (hom j 3)
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [eq_zero_of_derivation_lem_5, Valuation.map_zero]; exact zero_le)
      | exact hj1 | exact hj2 | exact h_step_16832
      | exact le_of_valuation_derivation_lem_90 D w δ _ _ B hj1
      | exact le_of_valuation_derivation_lem_90 D w δ _ _ B hj2
      | exact le_of_valuation_derivation_lem_90 D w δ _ _ B h_step_16832
      | (simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at *
         first
         | (rw [h_step_32283]; exact aux_sym_3753 _)
         | (rw [h_step_32283]; exact le_of_valuation_derivation_lem_90 D w δ _ _ B (aux_sym_3753 _)))
  have hr : ∀ a c, u a / u c = u a / u 3 * (u c / u 3)⁻¹ := fun a c => by
    have := aux_sym_8036 a; have := aux_sym_8036 c; field_simp
  have hL : ∀ k : F, k ≠ 0 → w (aux_sym_165 D k) ≤ B → (∀ i, w (aux_sym_4775 D δ (u i / u 3) k) ≤ B) →
      ∀ a c, w (aux_sym_4775 D δ (u a / u c) k) ≤ B := by
    intro k hk h_step_6258 hik a c
    rw [hr a c]
    exact le_of_valuation_derivation_lem_103 D w δ hap _ _ k (h_step_46345 a) (inv_ne_zero (h_step_46345 c)) hk B (hik a)
      (le_of_valuation_derivation_lem_71 D w δ hap _ k (h_step_46345 c) hk B (hik c) h_step_6258) h_step_6258
  have aux_sym_5952 : ∀ a b c, w (aux_sym_4775 D δ (u a / u c) (u b / u c)) ≤ B := by
    intro a b c
    refine hL _ (div_ne_zero (aux_sym_8036 b) (aux_sym_8036 c)) (hom b c) (fun i => ?_) a c
    exact le_of_valuation_derivation_lem_90 D w δ _ _ B
      (hL _ (h_step_46345 i) (hom i 3) (fun j => hX j i) b c)
  refine ⟨aux_sym_5952 a b c, fun q hq => ?_⟩
  have hx : u a / u c ≠ 0 := div_ne_zero (aux_sym_8036 a) (aux_sym_8036 c)
  have hy : u b / u c ≠ 0 := div_ne_zero (aux_sym_8036 b) (aux_sym_8036 c)
  rw [neg_div, neg_div]
  refine le_of_valuation_derivation_lem_257 D w δ q hq _ _ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy) B ?_
    (by rw [eq_of_derivation_lem_577]; exact hom a c) (by rw [eq_of_derivation_lem_577]; exact hom b c)
  have hxy : w (aux_sym_4775 D δ (-(u a / u c)) (u b / u c)) ≤ B :=
    le_of_valuation_derivation_lem_185 D w δ hap _ _ hx hy B (aux_sym_5952 a b c) (hom b c)
  have hyx : w (aux_sym_4775 D δ (-(u b / u c)) (-(u a / u c))) ≤ B :=
    le_of_valuation_derivation_lem_185 D w δ hap _ _ hy (neg_ne_zero.2 hx) B (le_of_valuation_derivation_lem_90 D w δ _ _ B hxy)
      (by rw [eq_of_derivation_lem_577]; exact hom a c)
  exact le_of_valuation_derivation_lem_90 D w δ _ _ B hyx

theorem le_of_valuation_lem_261 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h2 : w (u 2) = aux_sym_4 w u) (h3 : w (u 3) = aux_sym_4 w u) (i j : Fin 4) (hij : i ≠ j) :
    w (u 0) * w (u 1) ≤ w (u i) * w (u j) := by
  have ha := aux_sym_896 w u 0
  have hb := aux_sym_896 w u 1
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h2, h3]
       first
        | exact le_rfl
        | exact (mul_comm _ _).le
        | exact mul_le_mul_right hb _
        | exact (mul_le_mul_right hb _).trans (mul_comm _ _).le
        | exact mul_le_mul_left ha _
        | exact (mul_le_mul_left ha _).trans (mul_comm _ _).le
        | exact mul_le_mul' ha hb)

theorem finset_le_of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (h2 : w (u 2) = aux_sym_4 w u)
    (h3 : w (u 3) = aux_sym_4 w u) :
    valuationDerivationFinsetDef D w δ u ^ 7 * (w (u 0) * w (u 1)) ≤
      max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) * aux_sym_4 w u ^ 2 := by
  set M := max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := aux_sym_4 w u with hN
  have aux_sym_6804 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (aux_sym_8036 2)
  have h_step_16365 : 0 < N := zero_lt_iff.mpr aux_sym_6804
  have aux_sym_8200 : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have hom : ∀ c : Fin 4 × Fin 4,
      w (aux_sym_165 D (u c.1 / u c.2)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have : aux_sym_165 D (u i / u i) = 0 := by
        rw [div_self (aux_sym_8036 i)]; unfold aux_sym_5167.aux_sym_6426.aux_sym_165; simp
      rw [this, map_zero, zero_pow (by norm_num), zero_mul]
      exact zero_le
    · have hpp : pp D w u i j ≤ M :=
        le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
          (Finset.mem_univ (i, j))) (le_max_left _ _)
      unfold aux_sym_5167.aux_sym_6426.pp at hpp
      rw [div_le_iff₀ (pow_pos h_step_16365 2), map_mul, map_mul, map_pow] at hpp
      calc w (aux_sym_165 D (u i / u j)) ^ 7 * (w (u 0) * w (u 1))
          ≤ w (aux_sym_165 D (u i / u j)) ^ 7 * (w (u i) * w (u j)) :=
            mul_le_mul_right (le_of_valuation_lem_261 w u h2 h3 i j hij) _
        _ = w (u i) * w (u j) * w (aux_sym_165 D (u i / u j)) ^ 7 := mul_comm _ _
        _ ≤ M * N ^ 2 := hpp
  have hjk : ∀ k : Fin 4, w (aux_sym_4775 D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro k
    have hj : aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k) ≤ M :=
      le_trans (Finset.le_sup (f := fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
        (le_max_right _ _)
    unfold aux_sym_5167.aux_sym_6426.aux_sym_7353 at hj
    have hpc : ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i := Equiv.prod_comp (Equiv.swap 0 k) u
    rw [aux_sym_7268, ← hN, hpc, div_le_iff₀ (pow_pos h_step_16365 4), map_mul, map_pow, aux_sym_8200] at hj
    rw [← mul_le_mul_iff_left₀ (pow_pos h_step_16365 2)]
    convert hj using 1
    · ac_rfl
    · rw [mul_assoc, ← pow_add]
  have aux_sym_6142 := hjk 0
  have aux_sym_6640 := hjk 1
  have aux_sym_969 := hjk 2
  simp only [Equiv.swap_self, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.swap_apply_def]
    at aux_sym_6142 aux_sym_6640 aux_sym_969
  simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true] at aux_sym_6142 aux_sym_6640 aux_sym_969
  unfold valuationDerivationFinsetDef
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2)))
  rw [hc]
  have key : ∀ x y : Γ, x ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 →
      y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 → max x y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  exact key _ _ (hom c) (key _ _ aux_sym_6142 (key _ _ aux_sym_6640 aux_sym_969))

theorem finset_le_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (h2 : w (u 2) = aux_sym_4 w u)
    (h3 : w (u 3) = aux_sym_4 w u) (X : F)
    (hX : w X ≤ w 2 * (w (u 0) * valuationDerivationFinsetDef D w δ u ^ 2 / aux_sym_4 w u ^ 2)) :
    aux_sym_344 w u X ≤ w 2 ^ 49 *
      max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  set M := max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) with hM
  have hB := finset_le_of_valuation_derivation_lem_4 D w δ u aux_sym_8036 h2 h3
  rw [← hM] at hB
  set N := aux_sym_4 w u with hN
  set aux_sym_1942 := valuationDerivationFinsetDef D w δ u with h_step_28211
  have aux_sym_6804 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (aux_sym_8036 2)
  have h_step_16365 : 0 < N := zero_lt_iff.mpr aux_sym_6804
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)
  have hap : 0 < w (u 0) := zero_lt_iff.mpr ha0
  have aux_sym_8200 : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / w (u 0) ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ hap, aux_sym_8200]
    calc (w (u 0) * w (u 1) * N ^ 2) ^ 2 * w X ^ 7
        ≤ (w (u 0) * w (u 1) * N ^ 2) ^ 2 * (w 2 * (w (u 0) * aux_sym_1942 ^ 2 / N ^ 2)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * w (u 0) * (aux_sym_1942 ^ 7 * (w (u 0) * w (u 1))) ^ 2 * (w (u 0) ^ 6 / N ^ 10) := by
          field_simp
      _ ≤ w 2 ^ 7 * w (u 0) * (M * N ^ 2) ^ 2 * (w (u 0) ^ 6 / N ^ 10) :=
          mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hB 2) _) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) * (w (u 0) ^ 6 / N ^ 6) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * w (u 0) * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos h_step_16365 6)).mpr (pow_le_pow_left' (aux_sym_896 w u 0) 6)) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) := mul_one _
  unfold aux_sym_344
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem finset_le_of_valuation_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w (u i) * w (u j) * w (aux_sym_165 D (u i / u j)) ^ 7 ≤
      max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) * aux_sym_4 w u ^ 2 := by
  have hN : 0 < aux_sym_4 w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 0))) (aux_sym_896 w u 0)
  have hpp : pp D w u i j ≤
      max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) :=
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  unfold aux_sym_5167.aux_sym_6426.pp at hpp
  rwa [div_le_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow] at hpp

theorem finset_le_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (h2 : w (u 2) = aux_sym_4 w u)
    (h3 : w (u 3) = aux_sym_4 w u) (a b : Fin 4) (ha : a = 1 ∨ w (u a) = aux_sym_4 w u)
    (hb : w (u b) = aux_sym_4 w u) (X : F)
    (hX : w X ≤ w 2 * (w (aux_sym_165 D (u 0 / u a)) * w (aux_sym_165 D (u a / u b)) / aux_sym_4 w u)) :
    aux_sym_344 w u X ≤ w 2 ^ 49 *
      max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have h_step_20285 : w (u 1) ≤ w (u a) := by
    rcases ha with rfl | ha
    · exact le_rfl
    · rw [ha]; exact aux_sym_896 w u 1
  have h1 := finset_le_of_valuation_derivation_lem_6 D w δ u aux_sym_8036 0 a
  have h2' := finset_le_of_valuation_derivation_lem_6 D w δ u aux_sym_8036 a b
  rw [hb] at h2'
  set M := max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := aux_sym_4 w u with hN
  have aux_sym_6804 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (aux_sym_8036 2)
  have h_step_16365 : 0 < N := zero_lt_iff.mpr aux_sym_6804
  have h_step_1054 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)
  have h_step_14199 : 0 < w (u 0) := zero_lt_iff.mpr h_step_1054
  have h_step_37854 : w (u a) ≠ 0 := (Valuation.ne_zero_iff w).mpr (aux_sym_8036 a)
  have h_step_35244 : 0 < w (u a) := zero_lt_iff.mpr h_step_37854
  have aux_sym_8200 : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  set aux_sym_3143 := w (aux_sym_165 D (u 0 / u a)) with h_step_33471
  set aux_sym_1772 := w (aux_sym_165 D (u a / u b)) with h_step_4870
  set Z := w (u 0) with aux_sym_5944
  set Y := w (u 1) with hY
  set A := w (u a) with hA
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / Z ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ h_step_14199, aux_sym_8200]
    calc (Z * Y * N ^ 2) ^ 2 * w X ^ 7
        ≤ (Z * Y * N ^ 2) ^ 2 * (w 2 * (aux_sym_3143 * aux_sym_1772 / N)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * Z * ((Z * A * aux_sym_3143 ^ 7) * (A * N * aux_sym_1772 ^ 7)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) := by
          field_simp
      _ ≤ w 2 ^ 7 * Z * ((M * N ^ 2) * (M * N ^ 2)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) :=
          mul_le_mul_left (mul_le_mul_right (mul_le_mul' h1 h2') _) _
      _ = w 2 ^ 7 * M ^ 2 * Z * (Y ^ 2 / A ^ 2) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * Z * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos h_step_35244 2)).mpr (pow_le_pow_left' h_step_20285 2)) _
      _ = w 2 ^ 7 * M ^ 2 * Z := mul_one _
  unfold aux_sym_344
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

end AuxNs4831

theorem le_of_valuation_lem_194 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F)
    (h : w X ≤ w Y) : aux_sym_344 w u X ≤ aux_sym_344 w u Y := by
  unfold aux_sym_344
  apply pow_le_pow_left'
  simp only [map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _

theorem le_of_valuation_lem_140 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    aux_sym_344 w u (X - Y) ≤ max (aux_sym_344 w u X) (aux_sym_344 w u Y) := by
  rcases le_total (w X) (w Y) with h | h
  · refine le_max_of_le_right (le_of_valuation_lem_194 w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le h le_rfl
  · refine le_max_of_le_left (le_of_valuation_lem_194 w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le le_rfl h

theorem le_of_valuation_derivation_lem_166 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    w (aux_sym_165 D (u i / u j)) ≤ valuationDerivationFinsetDef D w δ u :=
  le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2)))
    (Finset.mem_univ (i, j)))

theorem finset_le_of_valuation_derivation_lem (hA : aux_sym_9507) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q)
    (hu2 : w (u 2) = aux_sym_4 w u) (hu3 : w (u 3) = aux_sym_4 w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (aux_sym_799 : τ 1 = 1 ∨ w (u (τ 1)) = aux_sym_4 w u) (aux_sym_4050 : w (u (τ 2)) = aux_sym_4 w u)
    (aux_sym_393 : w (u (τ 3)) = aux_sym_4 w u) :
    aux_sym_344 w u (derivationDef_62 D δ q (u ∘ τ) - derivationDef_62 D δ q ((u ∘ τ) ∘ Equiv.swap 2 3)) ≤
      w 2 ^ 49 * max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have aux_sym_6589 : aux_sym_9970 D (u ∘ τ) := aux_lem_9629 D u hu τ
  have h_step_48919 : aux_sym_4 w (u ∘ τ) = aux_sym_4 w u := aux_sym_7268 w u τ
  have hom : ∀ i j, w (aux_sym_165 D ((u ∘ τ) i / (u ∘ τ) j)) ≤ valuationDerivationFinsetDef D w δ u :=
    fun i j => le_of_valuation_derivation_lem_166 D w δ u (τ i) (τ j)
  have aux_sym_5952 := AuxNs4831.le_of_valuation_derivation_lem_23 D w δ hap u hu.ne (valuationDerivationFinsetDef D w δ u)
    (le_of_valuation_derivation_lem_166 D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hj1 : w (aux_sym_4775 D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ valuationDerivationFinsetDef D w δ u :=
    (aux_sym_5952 (τ 1) (τ 2) (τ 3)).1
  have hj2 : w (aux_sym_4775 D δ ((u ∘ τ) 0 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ valuationDerivationFinsetDef D w δ u :=
    (aux_sym_5952 (τ 0) (τ 2) (τ 3)).1
  have h_step_16832 : w (aux_sym_4775 D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 0 / (u ∘ τ) 3)) ≤ valuationDerivationFinsetDef D w δ u :=
    (aux_sym_5952 (τ 1) (τ 0) (τ 3)).1
  have h_step_38136 : w ((u ∘ τ) 3) = aux_sym_4 w (u ∘ τ) := by rw [h_step_48919]; exact aux_sym_393
  have hC := AuxNs4831.aux_le_lem_6025 hA.2.1 K F D (u ∘ τ) aux_sym_6589 w δ q h2 hap hfr _ hom hj1 hj2 h_step_16832
  obtain ⟨h_step_478, h_step_38120⟩ := AuxNs4831.aux_le_lem_5390 hA.2.2.1 K F D (u ∘ τ) aux_sym_6589 w δ q h2 hap hfr h_step_38136
    _ hom hj1 hj2 h_step_16832
  have h_step_43708 : w (aux_sym_260 D δ q ((u ∘ τ) ∘ Equiv.swap 0 2)) ≤ valuationDerivationFinsetDef D w δ u ^ 2 :=
    (aux_sym_5952 (τ 1) (τ 0) (τ 3)).2 q hfr
  have hKx := AuxNs4831.le_of_valuation_derivation_lem_342 D w (u ∘ τ) _ _ _ _ _ aux_sym_6589.eq aux_sym_6589.ne h_step_38136 hom h_step_43708 hC h_step_478 h_step_38120
  rw [AuxNs4831.of_derivation_sum_lem_4 D δ q (u ∘ τ) aux_sym_6589.eq aux_sym_6589.ne]
  have aux_sym_1930 : aux_sym_4 w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (le_of_valuation_lem_140 w u _ _).trans (max_le ?_ ?_)
  · apply AuxNs4831.finset_le_of_valuation_derivation_lem_3 D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / u (τ 2) ^ 2 * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_pow, aux_sym_4050]
    calc w (u 0) / aux_sym_4 w u ^ 2 * w _ ≤ w (u 0) / aux_sym_4 w u ^ 2 * (w 2 * valuationDerivationFinsetDef D w δ u ^ 2) :=
          mul_le_mul_right hKx _
      _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
  · apply AuxNs4831.finset_le_of_valuation_derivation_lem_2 D w δ u hu.ne hu2 hu3 (τ 1) (τ 2) aux_sym_799 aux_sym_4050
    show w (2 * aux_sym_165 D (u (τ 0) / u (τ 1)) * aux_sym_165 D (u (τ 1) / u (τ 2)) / u (τ 3)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, aux_sym_393, mul_assoc, mul_div_assoc]

theorem finset_le_of_valuation_derivation_lem_5 (hA : aux_sym_9507) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q)
    (hu2 : w (u 2) = aux_sym_4 w u) (hu3 : w (u 3) = aux_sym_4 w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (aux_sym_799 : w (u (τ 1)) = aux_sym_4 w u) (aux_sym_4050 : w (u (τ 2)) = aux_sym_4 w u) (aux_sym_393 : w (u (τ 3)) = aux_sym_4 w u) :
    aux_sym_344 w u (derivationDef_62 D δ q (u ∘ τ) - derivationDef_62 D δ q ((u ∘ τ) ∘ Equiv.swap 1 2)) ≤
      w 2 ^ 49 * max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have aux_sym_6589 : aux_sym_9970 D (u ∘ τ) := aux_lem_9629 D u hu τ
  have h_step_48919 : aux_sym_4 w (u ∘ τ) = aux_sym_4 w u := aux_sym_7268 w u τ
  have hom : ∀ i j, w (aux_sym_165 D ((u ∘ τ) i / (u ∘ τ) j)) ≤ valuationDerivationFinsetDef D w δ u :=
    fun i j => le_of_valuation_derivation_lem_166 D w δ u (τ i) (τ j)
  have aux_sym_5952 := AuxNs4831.le_of_valuation_derivation_lem_23 D w δ hap u hu.ne (valuationDerivationFinsetDef D w δ u)
    (le_of_valuation_derivation_lem_166 D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have h_step_38136 : w ((u ∘ τ) 3) = aux_sym_4 w (u ∘ τ) := by rw [h_step_48919]; exact aux_sym_393
  have hR := AuxNs4831.aux_le_lem_4910 hA.2.2.1 K F D (u ∘ τ) aux_sym_6589 w δ q h2 hap hfr h_step_38136 _ hom
    (aux_sym_5952 (τ 1) (τ 2) (τ 3)).1 (aux_sym_5952 (τ 0) (τ 2) (τ 3)).1 (aux_sym_5952 (τ 1) (τ 0) (τ 3)).1
  rw [h_step_48919] at hR
  rw [AuxNs4831.of_derivation_sum_lem_2 D δ q (u ∘ τ) aux_sym_6589.eq aux_sym_6589.ne]
  have aux_sym_1930 : aux_sym_4 w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (le_of_valuation_lem_140 w u _ _).trans (max_le ?_ ?_)
  · apply AuxNs4831.finset_le_of_valuation_derivation_lem_3 D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / (u (τ 1) ^ 2 * u (τ 2) ^ 2) * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_mul, map_pow, map_pow, aux_sym_799, aux_sym_4050]
    calc w (u 0) / (aux_sym_4 w u ^ 2 * aux_sym_4 w u ^ 2) * w _ ≤
          w (u 0) / (aux_sym_4 w u ^ 2 * aux_sym_4 w u ^ 2) * (w 2 * (aux_sym_4 w u * valuationDerivationFinsetDef D w δ u) ^ 2) :=
          mul_le_mul_right hR _
      _ = _ := by
        rw [mul_pow]
        field_simp
  · apply AuxNs4831.finset_le_of_valuation_derivation_lem_2 D w δ u hu.ne hu2 hu3 (τ 3) (τ 2) (Or.inr aux_sym_393) aux_sym_4050
    show w (2 * aux_sym_165 D (u (τ 0) / u (τ 3)) * aux_sym_165 D (u (τ 2) / u (τ 3)) / u (τ 1)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, aux_sym_799, ← inv_div (u (τ 2)) (u (τ 3)), eq_of_derivation_lem_696,
      Valuation.map_neg, mul_assoc, mul_div_assoc]

theorem le_of_valuation_lem_33 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    aux_sym_344 w u (X + Y) ≤ max (aux_sym_344 w u X) (aux_sym_344 w u Y) := by
  have h := le_of_valuation_lem_140 w u X (-Y)
  rw [sub_neg_eq_add] at h
  exact h.trans (max_le_max le_rfl (le_of_valuation_lem_194 w u _ _ (by rw [Valuation.map_neg])))

theorem aux_sym_2913 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    σ = 1 ∨ σ = 1 * Equiv.swap 2 3 ∨ σ = 1 * Equiv.swap 1 2 ∨
      σ = 1 * Equiv.swap 2 3 * Equiv.swap 1 2 ∨ σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 ∨
      σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 := by
  decide

theorem aux_sym_873 : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by
  decide

theorem finset_le_of_valuation_derivation_lem_9 (hA : aux_sym_9507) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q)
    (hu1 : w (u 1) = aux_sym_4 w u) (hu2 : w (u 2) = aux_sym_4 w u) (hu3 : w (u 3) = aux_sym_4 w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    aux_sym_344 w u (derivationDef_62 D δ q u - derivationDef_62 D δ q (u ∘ σ)) ≤ w 2 ^ 49 * max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have h_step_34892 : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∀ i : Fin 4, i ≠ 0 → w (u (τ i)) = aux_sym_4 w u := by
    intro τ hτ i hi
    have h0 : τ i ≠ 0 := fun h => hi (τ.injective (h.trans hτ.symm))
    rcases aux_sym_873 _ h0 with h | h | h <;> rw [h]
    · exact hu1
    · exact hu2
    · exact hu3
  have ext : ∀ τ s : Equiv.Perm (Fin 4), τ 0 = 0 → (s = Equiv.swap 2 3 ∨ s = Equiv.swap 1 2) →
      aux_sym_344 w u (derivationDef_62 D δ q u - derivationDef_62 D δ q (u ∘ τ)) ≤ w 2 ^ 49 * max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 →
      aux_sym_344 w u (derivationDef_62 D δ q u - derivationDef_62 D δ q (u ∘ ⇑(τ * s))) ≤ w 2 ^ 49 * max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    intro τ s hτ hs hP
    have e : derivationDef_62 D δ q u - derivationDef_62 D δ q (u ∘ ⇑(τ * s)) =
        (derivationDef_62 D δ q u - derivationDef_62 D δ q (u ∘ τ)) +
          (derivationDef_62 D δ q (u ∘ τ) - derivationDef_62 D δ q ((u ∘ τ) ∘ s)) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
      ring
    rw [e]
    refine (le_of_valuation_lem_33 w u _ _).trans (max_le hP ?_)
    rcases hs with rfl | rfl
    · exact finset_le_of_valuation_derivation_lem hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (Or.inr (h_step_34892 τ hτ 1 (by decide))) (h_step_34892 τ hτ 2 (by decide)) (h_step_34892 τ hτ 3 (by decide))
    · exact finset_le_of_valuation_derivation_lem_5 hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (h_step_34892 τ hτ 1 (by decide)) (h_step_34892 τ hτ 2 (by decide)) (h_step_34892 τ hτ 3 (by decide))
  have aux_sym_918 : aux_sym_344 w u (derivationDef_62 D δ q u - derivationDef_62 D δ q (u ∘ ⇑(1 : Equiv.Perm (Fin 4)))) ≤
      w 2 ^ 49 * max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
    rw [e1, sub_self, aux_lem_1131]
    exact zero_le
  have A1 := ext 1 (Equiv.swap 2 3) rfl (Or.inl rfl) aux_sym_918
  have A2 := ext 1 (Equiv.swap 1 2) rfl (Or.inr rfl) aux_sym_918
  have aux_sym_8971 := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) A1
  have aux_sym_705 := ext _ (Equiv.swap 2 3) (by decide) (Or.inl rfl) A2
  have aux_sym_8648 := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) aux_sym_705
  rcases aux_sym_2913 σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact aux_sym_918
  · exact A1
  · exact A2
  · exact aux_sym_8971
  · exact aux_sym_705
  · exact aux_sym_8648

theorem AuxNs4831 : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => ¬ auxDef_5698 D w u → w (u 0) < aux_sym_4 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → auxDef_4460 D w δ q u E → auxDef_4460 D w δ q (u ∘ σ) E' →
      aux_sym_344 w u (E - E') ≤ w 2 ^ 49 * max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  refine finset_eq_zero_lem_2 ?_ ?_
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h2u h_step_34867
    exact finset_le_of_valuation_derivation_lem hA D u hu w δ q h2 hap hfr h2u h_step_34867 1 rfl (Or.inl rfl) h2u h_step_34867
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h_step_44778 h2u h_step_34867 σ hσ
    exact finset_le_of_valuation_derivation_lem_9 hA D u hu w δ q h2 hap hfr h_step_44778 h2u h_step_34867 σ hσ

theorem valuation_list_le_lem_2 {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) :
    ∀ (l : List F), (∀ y ∈ l, w y ≤ B) → w l.sum ≤ B
  | [], _ => by rw [List.sum_nil, Valuation.map_zero]; exact zero_le
  | y :: l, h => by
    rw [List.sum_cons]
    exact (Valuation.map_add w _ _).trans (max_le (h y (by simp))
      (valuation_list_le_lem_2 w B l fun z hz => h z (by simp [hz])))

theorem le_of_valuation_list_lem {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) {x : F}
    (l : List F) (hx : x = l.sum) (h : ∀ y ∈ l, w y ≤ B) : w x ≤ B := by
  rw [hx]
  exact valuation_list_le_lem_2 w B l h

theorem aux_ne_zero_lem_1106 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : (algebraMap K F) 2 = 2 := map_ofNat _ 2
  rw [← h]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem eq_zero_of_valuation_lem_37 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simpa using h

theorem le_of_valuation_lem_449 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one, Nat.cast_ofNat] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem le_of_valuation_lem_455 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, Valuation.map_one, Valuation.map_neg, max_self, mul_one,
    Nat.cast_ofNat, eq_zero_of_valuation_lem_37 w δ hap] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub w _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (le_of_valuation_lem_449 w δ hap))

theorem eq_of_derivation_lem_375 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (aux_sym_8602 : h ≠ 0) :
    aux_sym_165 D (g * h) = aux_sym_165 D g + aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_712 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_275 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_165 D (b / a) = -aux_sym_165 D (a / b) := by
  have h := eq_of_derivation_lem_375 D (div_ne_zero hb ha) (div_ne_zero ha hb)
  rw [show b / a * (a / b) = 1 by field_simp] at h
  have h1 : aux_sym_165 D (1 : F) = 0 := by simp [aux_sym_165]
  rw [h1] at h
  linear_combination -h

theorem eq_of_derivation_lem_769 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g := by
  unfold aux_sym_4775 symbol
  ring

theorem eq_zero_of_derivation_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : aux_sym_4775 D δ g g = 0 := by
  unfold aux_sym_4775 symbol
  ring

theorem of_derivation_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (aux_sym_8602 : h ≠ 0) (h2 : (2 : F) ≠ 0) :
    aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (2 * (g * g')) * aux_sym_165 D h := by
  unfold aux_sym_4775 symbol aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_309 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (aux_sym_8602 : h ≠ 0) :
    w (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) ≤ w (aux_sym_165 D h) := by
  rw [of_derivation_lem_24 D δ hg hg' aux_sym_8602 h2, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  have hm := hap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have hw : w 2 * w (g * g') ≠ 0 := by
    rw [← Valuation.map_mul]
    exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h2 (mul_ne_zero hg hg'))
  have hle : w (δ (g * g') - g * δ g' - g' * δ g) / (w 2 * w (g * g')) ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul, Valuation.map_mul]
    exact hm
  calc _ ≤ 1 * w (aux_sym_165 D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem le_of_valuation_derivation_lem_119 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) {c h : F}
    (hc : w c = 1) (h_step_3241 : D c = 0) (hδ : w (δ c) ≤ w 2) :
    w (aux_sym_4775 D δ c h) ≤ w (aux_sym_165 D h) := by
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hc
    exact zero_ne_one hc
  by_cases aux_sym_8602 : h = 0
  · subst aux_sym_8602
    simp [aux_sym_4775, symbol]
  have e : aux_sym_4775 D δ c h = δ c / (2 * c) * aux_sym_165 D h := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [h_step_3241, mul_zero, sub_zero]
    field_simp
  rw [e, Valuation.map_mul, Valuation.map_div, Valuation.map_mul, hc, mul_one]
  have hw : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hle : w (δ c) / w 2 ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul]
    exact hδ
  calc _ ≤ 1 * w (aux_sym_165 D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem eq_of_derivation_lem_777 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  unfold aux_sym_198
  rw [eq_of_derivation_lem_769 D δ g h]
  ring

theorem le_of_valuation_derivation_lem_367 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : AuxStruct248 w δ q) (g h : F) :
    w (aux_sym_198 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hq : ∀ x : F, w (q x / x ^ 2) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr
      ((Valuation.ne_zero_iff w).mpr (pow_ne_zero 2 hx))), one_mul]
    simpa using hfr.bound x
  have hj : w (aux_sym_4775 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have h_step_41157 : w (aux_sym_165 D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
  have h_step_35954 : w (aux_sym_165 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
  unfold aux_sym_198
  refine le_of_valuation_list_lem w _ [aux_sym_4775 D δ g h ^ 2, q g / g ^ 2 * aux_sym_165 D h ^ 2,
    q h / h ^ 2 * aux_sym_165 D g ^ 2, aux_sym_165 D g * aux_sym_165 D h] (by simp only [List.sum_cons, List.sum_nil]; ring) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rw [Valuation.map_pow]; exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq g) (pow_le_pow_left' h_step_35954 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq h) (pow_le_pow_left' h_step_41157 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, sq]; exact mul_le_mul' h_step_41157 h_step_35954

theorem le_of_valuation_derivation_lem_38 (hA : aux_sym_9507) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (aux_sym_198 D δ q (-a / b) (-c / b) - aux_sym_198 D δ q (-a / c) (-b / c)) ≤
      w 2 * size D w δ (-a / c) (-b / c) ^ 2 := by
  have hL := hA.2.1 K F D u hu w δ q h2 hap hfr
  have ht : (2 : F) ≠ 0 := aux_ne_zero_lem_1106 (K := K)
  set x := -a / c with hxd
  set y := -b / c with h_step_33282
  set m := -c / b with h_step_23904
  set Z := size D w δ x y with aux_sym_5944
  have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hc
  have hy0 : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hc
  have hm0 : m ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hb
  have aux_sym_5077 : -a / b = x * -m := by rw [hxd, h_step_23904]; field_simp
  have h_step_54716 : y * m = 1 := by rw [h_step_33282, h_step_23904]; field_simp
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have aux_sym_5643 : aux_sym_165 D (1 : F) = 0 := by simp [aux_sym_165]
  have h_step_38031 : aux_sym_165 D (-1 : F) = 0 := by rw [eq_of_derivation_lem_712, aux_sym_5643]
  have h_step_19294 : aux_sym_165 D m = -aux_sym_165 D y := by
    have h := eq_of_derivation_lem_375 D hy0 hm0
    rw [h_step_54716, aux_sym_5643] at h
    linear_combination -h
  have h_step_12583 : w (aux_sym_165 D x) ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have h_step_29871 : w (aux_sym_165 D y) ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have hom : w (aux_sym_165 D m) ≤ Z := by rw [h_step_19294, Valuation.map_neg]; exact h_step_29871
  have h_step_37149 : w (aux_sym_165 D (-m)) ≤ Z := by rw [eq_of_derivation_lem_712]; exact hom
  have h_step_18726 : w (0 : F) ≤ Z := by rw [Valuation.map_zero]; exact zero_le
  have h_step_21336 : w (aux_sym_4775 D δ x y) ≤ Z := le_max_left _ _
  have h_step_41901 : w (aux_sym_4775 D δ y x) ≤ Z := by
    rw [eq_of_derivation_lem_769, Valuation.map_neg]; exact h_step_21336
  have aux_sym_1538 : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have h_step_25876 : D (-1 : F) = 0 := by rw [map_neg, aux_sym_1538, neg_zero]
  have hj1 : ∀ h : F, w (aux_sym_4775 D δ 1 h) ≤ w (aux_sym_165 D h) := fun h =>
    le_of_valuation_derivation_lem_119 D w δ ht (Valuation.map_one w) aux_sym_1538 (le_of_valuation_lem_449 w δ hap)
  have h_step_23547 : ∀ h : F, w (aux_sym_4775 D δ (-1) h) ≤ w (aux_sym_165 D h) := fun h =>
    le_of_valuation_derivation_lem_119 D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) h_step_25876
      (le_of_valuation_lem_455 w δ hap)
  have h_step_49904 : w (aux_sym_4775 D δ (-m) m) ≤ Z := by
    have h := le_of_valuation_derivation_lem_309 D w δ hap ht hn1 hm0 hm0
    rw [neg_one_mul, eq_zero_of_derivation_lem_24, sub_zero] at h
    have e : aux_sym_4775 D δ (-m) m = (aux_sym_4775 D δ (-m) m - aux_sym_4775 D δ (-1) m) + aux_sym_4775 D δ (-1) m := by ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le (h.trans hom) ((h_step_23547 m).trans hom))
  have h_step_51070 : w (aux_sym_4775 D δ x m) ≤ Z := by
    have h := le_of_valuation_derivation_lem_309 D w δ hap ht hy0 hm0 hx0
    rw [h_step_54716] at h
    rw [eq_of_derivation_lem_769, Valuation.map_neg]
    have e : aux_sym_4775 D δ m x = aux_sym_4775 D δ 1 x - aux_sym_4775 D δ y x - (aux_sym_4775 D δ 1 x - aux_sym_4775 D δ y x - aux_sym_4775 D δ m x) := by
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ((hj1 x).trans h_step_12583) h_step_41901)) (h.trans h_step_12583))
  have hs : ∀ {g h : F}, w (aux_sym_4775 D δ g h) ≤ Z → w (aux_sym_165 D g) ≤ Z → w (aux_sym_165 D h) ≤ Z →
      size D w δ g h ≤ Z := fun h1 h2 h3 => max_le h1 (max_le h2 h3)
  have hsq : ∀ s t : Γ, s ≤ Z → t ≤ Z → w 2 * max s t ^ 2 ≤ w 2 * Z ^ 2 := fun s t hs ht =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le hs ht) 2)
  have h_step_50534 : ∀ s : Γ, s ≤ Z → w 2 * s ^ 2 ≤ w 2 * Z ^ 2 := fun s hs =>
    mul_le_mul' le_rfl (pow_le_pow_left' hs 2)
  have h_step_50147 : size D w δ x m ≤ Z := hs h_step_51070 h_step_12583 hom
  have h_step_15067 : size D w δ (-m) m ≤ Z := hs h_step_49904 h_step_37149 hom
  have h_step_15238 : size D w δ (-1) m ≤ Z := hs ((h_step_23547 m).trans hom) (by rw [h_step_38031]; exact h_step_18726) hom
  have h_step_15522 : size D w δ m m ≤ Z := hs (by rw [eq_zero_of_derivation_lem_24]; exact h_step_18726) hom hom
  have h_step_39126 : size D w δ y x ≤ Z := hs h_step_41901 h_step_29871 h_step_12583
  have h_step_22080 : size D w δ m x ≤ Z := hs (by rw [eq_of_derivation_lem_769, Valuation.map_neg]; exact h_step_51070)
    hom h_step_12583
  have h_step_38580 : size D w δ 1 x ≤ Z := hs ((hj1 x).trans h_step_12583) (by rw [aux_sym_5643]; exact h_step_18726) h_step_12583
  have p1 := (hL x m (-m) hx0 hm0 (neg_ne_zero.mpr hm0)).1
  have p2 := (hL (-1) m m hn1 hm0 hm0).1
  have aux_sym_838 := (hL x m x hx0 hm0 hx0).2.1
  have aux_sym_2364 := (hL x m x hx0 hm0 hx0).2.2.1
  have aux_sym_8279 := (hL y x m hy0 hx0 hm0).1
  have aux_sym_9678 := (hL 1 x 1 one_ne_zero hx0 one_ne_zero).1
  rw [neg_one_mul] at p2
  rw [h_step_54716] at aux_sym_8279
  rw [one_mul] at aux_sym_9678
  have hxm := eq_of_derivation_lem_777 D δ q x m
  have hyx := eq_of_derivation_lem_777 D δ q y x
  have aux_sym_5848 : w (2 : F) ≤ w 2 := le_rfl
  rw [aux_sym_5077]
  refine le_of_valuation_list_lem w _
    [aux_sym_198 D δ q (x * -m) m - aux_sym_198 D δ q x m - aux_sym_198 D δ q (-m) m,
     aux_sym_198 D δ q (-m) m - aux_sym_198 D δ q (-1) m - aux_sym_198 D δ q m m,
     aux_sym_198 D δ q (-1) m - aux_sym_165 D m ^ 2, aux_sym_198 D δ q m m - aux_sym_165 D m ^ 2, 2 * aux_sym_165 D m ^ 2,
     -(aux_sym_198 D δ q 1 x - aux_sym_198 D δ q y x - aux_sym_198 D δ q m x),
     -(aux_sym_198 D δ q 1 x - aux_sym_198 D δ q 1 x - aux_sym_198 D δ q 1 x), -(2 * aux_sym_198 D δ q x y)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination hxm - hyx) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p1.trans (hsq _ _ h_step_50147 h_step_15067)
  · exact p2.trans (hsq _ _ h_step_15238 h_step_15522)
  · exact aux_sym_838.trans (h_step_50534 _ hom)
  · exact aux_sym_2364.trans (h_step_50534 _ hom)
  · rw [Valuation.map_mul, Valuation.map_pow]; exact h_step_50534 _ hom
  · rw [Valuation.map_neg]; exact aux_sym_8279.trans (hsq _ _ h_step_39126 h_step_22080)
  · rw [Valuation.map_neg]; exact aux_sym_9678.trans (hsq _ _ h_step_38580 h_step_38580)
  · rw [Valuation.map_neg, Valuation.map_mul]
    exact mul_le_mul' le_rfl (le_of_valuation_derivation_lem_367 D w δ q hfr x y)

theorem le_of_valuation_derivation_lem_284 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (ht : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (aux_sym_8602 : h ≠ 0) :
    w (aux_sym_4775 D δ ((-1) * g) ((-1) * h)) ≤ max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h))) := by
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h_step_13461 : (-1) * h ≠ 0 := mul_ne_zero hn1 aux_sym_8602
  have aux_sym_1538 : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have h_step_25876 : D (-1 : F) = 0 := by rw [map_neg, aux_sym_1538, neg_zero]
  have h_step_23547 : ∀ k : F, w (aux_sym_4775 D δ (-1) k) ≤ w (aux_sym_165 D k) := fun k =>
    le_of_valuation_derivation_lem_119 D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) h_step_25876
      (le_of_valuation_lem_455 w δ hap)
  have h_step_54650 : aux_sym_165 D ((-1) * h) = aux_sym_165 D h := by rw [neg_one_mul, eq_of_derivation_lem_712]
  have e1 := le_of_valuation_derivation_lem_309 D w δ hap ht hn1 hg h_step_13461
  have e2 := le_of_valuation_derivation_lem_309 D w δ hap ht hn1 aux_sym_8602 hg
  rw [h_step_54650] at e1
  set M := max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)))
  have h_step_41157 : w (aux_sym_165 D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_step_35954 : w (aux_sym_165 D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hj : w (aux_sym_4775 D δ g h) ≤ M := le_max_left _ _
  have a1 := eq_of_derivation_lem_769 D δ g ((-1) * h)
  have a2 := eq_of_derivation_lem_769 D δ h g
  refine le_of_valuation_list_lem w M
    [aux_sym_4775 D δ ((-1) * g) ((-1) * h) - aux_sym_4775 D δ (-1) ((-1) * h) - aux_sym_4775 D δ g ((-1) * h),
     aux_sym_4775 D δ (-1) ((-1) * h),
     -(aux_sym_4775 D δ ((-1) * h) g - aux_sym_4775 D δ (-1) g - aux_sym_4775 D δ h g), -aux_sym_4775 D δ (-1) g, aux_sym_4775 D δ g h]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl
  · exact e1.trans h_step_35954
  · exact (h_step_23547 _).trans (by rw [h_step_54650]; exact h_step_35954)
  · rw [Valuation.map_neg]; exact e2.trans h_step_41157
  · rw [Valuation.map_neg]; exact (h_step_23547 g).trans h_step_41157
  · exact hj

theorem le_of_valuation_derivation_lem_93 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (ht : (2 : F) ≠ 0) {g h k : F} (hg : g ≠ 0) (aux_sym_8602 : h ≠ 0) (hk : k ≠ 0) (hgk : g * k = 1) :
    w (aux_sym_4775 D δ g h) ≤ max (w (aux_sym_4775 D δ k (h * k))) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h))) := by
  have aux_sym_1538 : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have aux_sym_5643 : aux_sym_165 D (1 : F) = 0 := by simp [aux_sym_165]
  have h_step_27240 : aux_sym_165 D k = -aux_sym_165 D g := by
    have h := eq_of_derivation_lem_375 D hg hk
    rw [hgk, aux_sym_5643] at h
    linear_combination -h
  have e1 := le_of_valuation_derivation_lem_309 D w δ hap ht aux_sym_8602 hk hk
  have e2 := le_of_valuation_derivation_lem_309 D w δ hap ht hg hk aux_sym_8602
  rw [eq_zero_of_derivation_lem_24, sub_zero] at e1
  rw [hgk] at e2
  have hj1 : w (aux_sym_4775 D δ 1 h) ≤ w (aux_sym_165 D h) :=
    le_of_valuation_derivation_lem_119 D w δ ht (Valuation.map_one w) aux_sym_1538 (le_of_valuation_lem_449 w δ hap)
  set M := max (w (aux_sym_4775 D δ k (h * k))) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)))
  have h_step_41157 : w (aux_sym_165 D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_step_35954 : w (aux_sym_165 D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h_step_6258 : w (aux_sym_165 D k) ≤ M := by rw [h_step_27240, Valuation.map_neg]; exact h_step_41157
  have a1 := eq_of_derivation_lem_769 D δ k (h * k)
  have a2 := eq_of_derivation_lem_769 D δ k h
  refine le_of_valuation_list_lem w M
    [aux_sym_4775 D δ 1 h, -(aux_sym_4775 D δ 1 h - aux_sym_4775 D δ g h - aux_sym_4775 D δ k h),
     -(aux_sym_4775 D δ (h * k) k - aux_sym_4775 D δ h k), -aux_sym_4775 D δ k (h * k)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  · exact hj1.trans h_step_35954
  · rw [Valuation.map_neg]; exact e2.trans h_step_35954
  · rw [Valuation.map_neg]; exact e1.trans h_step_6258
  · rw [Valuation.map_neg]; exact le_max_left _ _

theorem eq_of_valuation_derivation_lem_74 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) :
    size D w δ g h = size D w δ h g := by
  unfold size
  rw [eq_of_derivation_lem_769 D δ g h, Valuation.map_neg, max_comm (w (aux_sym_165 D g))]

theorem eq_of_valuation_derivation_lem_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (aux_sym_8036 : ∀ k, u k ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [eq_of_derivation_lem_275 D (aux_sym_8036 i) (aux_sym_8036 j), Odd.neg_pow (by decide : Odd 7), mul_neg,
    Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem of_valuation_derivation_lem_93 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_8036 : ∀ k, v k ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h : aux_sym_7087 D w (v ∘ Equiv.swap 2 3)) : aux_sym_7087 D w v := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have aux_sym_7858 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  rw [e0, e1] at h2 h3
  rw [aux_sym_7858] at h3
  refine ⟨?_, h2, ?_⟩
  · have hn : aux_sym_6 D w (v ∘ Equiv.swap 2 3) = aux_sym_6 D w v := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      rw [eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        eq_of_valuation_derivation_lem_22 D w v aux_sym_8036 3 2]
    rw [← hn, ← eq_of_valuation_derivation_lem_301 D w v (Equiv.swap 2 3)]
    exact h1
  · have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
    rw [e, Valuation.map_neg] at h3 ⊢
    by_contra hc
    have h_step_11522 : w (v 2) ≠ w (v 3) := by
      intro h23
      rw [← h23] at hc
      exact hc h3
    rw [Valuation.map_add_of_distinct_val w h_step_11522] at h3
    exact absurd (le_max_left _ _) (not_le.mpr h3)

theorem aux_le_lem_846 {a b c Z : Γ} (ha : a ^ 7 ≤ Z) (hb : b ^ 7 ≤ Z) (hc : c ^ 7 ≤ Z) :
    max a (max b c) ^ 7 ≤ Z := by
  have hmono : ∀ x y : Γ, x ^ 7 ≤ Z → y ^ 7 ≤ Z → max x y ^ 7 ≤ Z := fun x y hx hy => by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  exact hmono _ _ ha (hmono _ _ hb hc)

theorem le_of_valuation_derivation_lem_215 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (aux_sym_8036 : ∀ k, v k ≠ 0) (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h0 : w (v 0) = aux_sym_4 w v)
    (hN : ¬ aux_sym_7087 D w v) (hn : aux_sym_6 D w v < aux_sym_2 D w v) :
    max (aux_sym_2 D w v * aux_sym_6 D w v) (max ((aux_sym_43 w v * aux_sym_2 D w v) ^ 2) (aux_sym_7353 D w δ v ^ 2)) ^ 7 ≤
      aux_sym_5278 D w δ v ∧ w (v 2) ≤ aux_sym_43 w v * aux_sym_4 w v ∧ w (v 3) ≤ aux_sym_43 w v * aux_sym_4 w v := by
  set N := aux_sym_4 w v with h_step_3918
  set M := max (w (v 2)) (w (v 3)) with h_step_33150
  have hw : ∀ k, w (v k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (aux_sym_8036 k)
  have aux_sym_6804 : N ≠ 0 := by rw [← h0]; exact hw 0
  have hM : M ≤ N := max_le (aux_sym_896 w v 2) (aux_sym_896 w v 3)
  have hmax : max (w (v 0)) (w (v 1)) = N := by rw [h0]; exact max_eq_left (aux_sym_896 w v 1)
  have aux_sym_9897 : aux_sym_43 w v = M / N := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [hmax, min_eq_right hM]
  have h_step_1245 : aux_sym_43 w v * N = M := by rw [aux_sym_9897]; exact div_mul_cancel₀ M aux_sym_6804
  have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
  have h_step_13645 : w (v 0 + v 1) = M := by
    apply le_antisymm
    · rw [e, Valuation.map_neg]; exact Valuation.map_add w _ _
    by_contra hlt
    push Not at hlt
    apply hN
    have h_step_14694 : w (v 0 + v 1) < w (v 0) := by rw [h0]; exact lt_of_lt_of_le hlt hM
    have h1 : w (v 0 + v 1) < w (v 1) := by
      have aux_sym_10642 : w (v 0) ≤ max (w (v 0 + v 1)) (w (v 1)) := by
        have := Valuation.map_sub w (v 0 + v 1) (v 1)
        rwa [add_sub_cancel_right] at this
      rcases le_max_iff.mp aux_sym_10642 with h | h
      · exact absurd h (not_le.mpr h_step_14694)
      · exact lt_of_lt_of_le h_step_14694 h
    refine ⟨hn, h1, ?_⟩
    by_contra h3
    push Not at h3
    have h32 : w (v 3) < w (v 2) := by
      have h_step_36656 : w (v 3) < M := lt_of_le_of_lt h3 hlt
      rcases le_total (w (v 2)) (w (v 3)) with h | h
      · rw [h_step_33150, max_eq_right h] at h_step_36656; exact absurd h_step_36656 (lt_irrefl _)
      · exact lt_of_le_of_ne h (fun h' => by rw [h_step_33150, h', max_self] at h_step_36656; exact lt_irrefl _ h_step_36656)
    have h_step_147 : w (v 2 + v 3) = M := by
      rw [Valuation.map_add_of_distinct_val w (ne_of_gt h32)]
    rw [e, Valuation.map_neg, h_step_147] at hlt
    exact lt_irrefl _ hlt
  have aux_sym_7333 : M ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 2)) (le_max_left _ _))
  have h_step_48665 : aux_sym_43 w v ≠ 0 := by
    intro h
    rw [h, zero_mul] at h_step_1245
    exact aux_sym_7333 h_step_1245.symm
  have hjs : aux_sym_6248 D w δ v = aux_sym_7353 D w δ v := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    rw [if_neg hN, if_pos h0]
  refine ⟨aux_le_lem_846 ?_ ?_ ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · have aux_sym_799 : ((w (v 0 + v 1) / N) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5) ^ 7 =
        ((aux_sym_43 w v * aux_sym_2 D w v) ^ 2) ^ 7 := by
      congr 1
      rw [h_step_13645, ← aux_sym_9897, mul_pow, show aux_sym_43 w v ^ 7 = aux_sym_43 w v ^ 5 * aux_sym_43 w v ^ 2 by rw [← pow_add],
        mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 5 h_step_48665)]
    rw [← aux_sym_799]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [← pow_mul, ← hjs]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [h_step_1245]; exact le_max_left _ _
  · rw [h_step_1245]; exact le_max_right _ _

theorem aux_eq_lem_9452 (N p : Γ) : (N * N) ^ 2 * (p * N ^ 2) ^ 2 = p ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem aux_eq_lem_14543 (N s e : Γ) :
    (N * (s * N)) ^ 2 * (e * N ^ 2) ^ 2 = (s * e) ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem prod_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b c d : Fin 4)
    (hP : ∏ i, v i = v c * v d * (v a * v b)) (aux_sym_6804 : aux_sym_4 w v ≠ 0) :
    w (∏ i, v i) ^ 2 * w (aux_sym_165 D (v a / v b)) ^ 14 =
      (w (v c) * w (v d)) ^ 2 * (pp D w v a b * aux_sym_4 w v ^ 2) ^ 2 := by
  have hpp : pp D w v a b * aux_sym_4 w v ^ 2 = w (v a * v b * aux_sym_165 D (v a / v b) ^ 7) := by
    unfold aux_sym_5167.aux_sym_6426.pp
    exact div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)
  have e : (∏ i, v i) ^ 2 * aux_sym_165 D (v a / v b) ^ 14 =
      (v c * v d) ^ 2 * (v a * v b * aux_sym_165 D (v a / v b) ^ 7) ^ 2 := by
    rw [hP]; ring
  rw [hpp, ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_pow,
    ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_mul, e]

theorem prod_le_of_valuation_derivation_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (aux_sym_8036 : ∀ k, v k ≠ 0) (h2 : w (v 2) ≤ aux_sym_43 w v * aux_sym_4 w v) (h3 : w (v 3) ≤ aux_sym_43 w v * aux_sym_4 w v) :
    w (∏ i, v i) ^ 2 * max (w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3))) (max (w (aux_sym_165 D (v 1 / v 2)))
      (max (w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 2 / v 3))))) ^ 14 ≤
      max (aux_sym_2 D w v * aux_sym_6 D w v) (max ((aux_sym_43 w v * aux_sym_2 D w v) ^ 2) (aux_sym_7353 D w δ v ^ 2)) * aux_sym_4 w v ^ 8 := by
  set N := aux_sym_4 w v with h_step_3918
  set T := max (aux_sym_2 D w v * aux_sym_6 D w v) (max ((aux_sym_43 w v * aux_sym_2 D w v) ^ 2) (aux_sym_7353 D w δ v ^ 2))
  have aux_sym_6804 : N ≠ 0 := by
    intro h
    have := aux_sym_896 w v 0
    rw [← h_step_3918, h, le_zero_iff, Valuation.zero_iff] at this
    exact aux_sym_8036 0 this
  have h_step_54789 : ∀ k, w (v k) ≤ N := fun k => aux_sym_896 w v k
  have hep : ∀ a b, pp D w v a b ≤ aux_sym_2 D w v := fun a b => by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  have aux_sym_9572 : aux_sym_2 D w v * aux_sym_6 D w v ≤ T := le_max_left _ _
  have aux_sym_10464 : (aux_sym_43 w v * aux_sym_2 D w v) ^ 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have aux_sym_9278 : aux_sym_7353 D w δ v ^ 2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hP := Fin.prod_univ_four v
  have aux_sym_5952 : w (∏ i, v i) ^ 2 * w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    have hjk : aux_sym_7353 D w δ v * N ^ 4 = w ((∏ i, v i) * aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_7353
      exact div_mul_cancel₀ _ (pow_ne_zero 4 aux_sym_6804)
    have e : w (∏ i, v i) ^ 2 * w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 =
        aux_sym_7353 D w δ v ^ 2 * N ^ 8 := by
      rw [show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul], ← mul_pow, hjk, Valuation.map_mul,
        Valuation.map_pow, mul_pow, ← pow_mul]
    rw [e]
    exact mul_le_mul' aux_sym_9278 le_rfl
  have h_step_39662 : w (∏ i, v i) ^ 2 * w (aux_sym_165 D (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [prod_of_valuation_derivation_lem D w v 2 3 0 1 (by rw [hP]; ring) aux_sym_6804]
    have hnn : pp D w v 2 3 ≤ aux_sym_6 D w v := le_max_right _ _
    calc _ ≤ (N * N) ^ 2 * (pp D w v 2 3 * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_step_54789 0) (h_step_54789 1)) 2) le_rfl
      _ = pp D w v 2 3 ^ 2 * N ^ 8 := aux_eq_lem_9452 N _
      _ ≤ T * N ^ 8 := mul_le_mul' ((sq (pp D w v 2 3)).le.trans
          ((mul_le_mul' (hep 2 3) hnn).trans aux_sym_9572)) le_rfl
  have h_step_49527 : w (∏ i, v i) ^ 2 * w (aux_sym_165 D (v 1 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [prod_of_valuation_derivation_lem D w v 1 3 0 2 (by rw [hP]; ring) aux_sym_6804]
    calc _ ≤ (N * (aux_sym_43 w v * N)) ^ 2 * (aux_sym_2 D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_step_54789 0) h2) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 3) le_rfl) 2)
      _ = (aux_sym_43 w v * aux_sym_2 D w v) ^ 2 * N ^ 8 := aux_eq_lem_14543 N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' aux_sym_10464 le_rfl
  have h_step_18786 : w (∏ i, v i) ^ 2 * w (aux_sym_165 D (v 1 / v 2)) ^ 14 ≤ T * N ^ 8 := by
    rw [prod_of_valuation_derivation_lem D w v 1 2 0 3 (by rw [hP]; ring) aux_sym_6804]
    calc _ ≤ (N * (aux_sym_43 w v * N)) ^ 2 * (aux_sym_2 D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_step_54789 0) h3) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 2) le_rfl) 2)
      _ = (aux_sym_43 w v * aux_sym_2 D w v) ^ 2 * N ^ 8 := aux_eq_lem_14543 N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' aux_sym_10464 le_rfl
  rcases max_choice (w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 2 / v 3))) with h | h <;> rw [h] <;>
    rcases max_choice (w (aux_sym_165 D (v 1 / v 2))) _ with h' | h' <;> rw [h'] <;>
    rcases max_choice (w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3))) _ with h'' | h'' <;> rw [h''] <;>
    assumption

theorem le_of_valuation_prod_lem {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (d : F)
    {Z aux_sym_924 T R : Γ} (aux_sym_6804 : aux_sym_4 w u ≠ 0) (h0 : w (u 0) = aux_sym_4 w u) (hd : w d ≤ w 2 * Z ^ 2)
    (aux_sym_5944 : Z ≤ aux_sym_924) (hG : w (∏ i, u i) ^ 2 * aux_sym_924 ^ 14 ≤ T * aux_sym_4 w u ^ 8) (hT : T ^ 7 ≤ R) :
    aux_sym_344 w u (d / u 0) ≤ w 2 ^ 49 * R := by
  have e : (∏ i, u i) ^ 2 * (d / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * d ^ 7 / u 0 ^ 8 := by ring
  unfold aux_sym_5167.aux_sym_6426.aux_sym_344
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, h0]
  have hX : w (∏ i, u i) ^ 2 * w d ^ 7 / aux_sym_4 w u ^ 8 ≤ w 2 ^ 7 * T := by
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 aux_sym_6804))]
    calc w (∏ i, u i) ^ 2 * w d ^ 7 ≤ w (∏ i, u i) ^ 2 * (w 2 * aux_sym_924 ^ 2) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left'
            (hd.trans (mul_le_mul' le_rfl (pow_le_pow_left' aux_sym_5944 2))) 7)
      _ = w 2 ^ 7 * (w (∏ i, u i) ^ 2 * aux_sym_924 ^ 14) := by
          simp only [mul_pow, ← pow_mul, Nat.reduceMul]; exact mul_left_comm _ _ _
      _ ≤ w 2 ^ 7 * (T * aux_sym_4 w u ^ 8) := mul_le_mul' le_rfl hG
      _ = w 2 ^ 7 * T * aux_sym_4 w u ^ 8 := (mul_assoc _ _ _).symm
  calc (w (∏ i, u i) ^ 2 * w d ^ 7 / aux_sym_4 w u ^ 8) ^ 7 ≤ (w 2 ^ 7 * T) ^ 7 := pow_le_pow_left' hX 7
    _ = w 2 ^ 49 * T ^ 7 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    _ ≤ w 2 ^ 49 * R := mul_le_mul' le_rfl hT

theorem le_of_valuation_derivation_lem_99 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (ht : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    size D w δ (-a / c) (-b / c) ≤
      max (w (aux_sym_4775 D δ (a / c) (b / c))) (max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c)))) := by
  have aux_sym_10896 : -a / c = (-1) * (a / c) := by ring
  have aux_sym_8738 : -b / c = (-1) * (b / c) := by ring
  unfold size
  rw [aux_sym_10896, aux_sym_8738, neg_one_mul, neg_one_mul, eq_of_derivation_lem_712, eq_of_derivation_lem_712, ← neg_one_mul,
    ← neg_one_mul (b / c)]
  exact max_le (le_of_valuation_derivation_lem_284 D w δ hap ht (div_ne_zero ha hc) (div_ne_zero hb hc))
    (max_le_max (le_refl _) (le_refl _) |>.trans (le_max_right _ _))

theorem aux_eq_zero_lem_1663 : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => ∀ i, aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_2 D w u →
    (∀ j, ¬ aux_sym_7087 D w (aux_sym_7863 j u)) → w (u 0) = aux_sym_4 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → auxDef_4460 D w δ q u E → auxDef_4460 D w δ q (u ∘ σ) E' →
      aux_sym_344 w u (E - E') ≤ w 2 ^ 49 * aux_sym_5278 D w δ (aux_sym_7863 i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE h_step_42058
  have ht : (2 : F) ≠ 0 := aux_ne_zero_lem_1106 (K := K)
  have aux_sym_8036 : ∀ k, u k ≠ 0 := hu.ne
  have aux_sym_6804 : aux_sym_4 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)
  have h_step_4308 : E = aux_sym_260 D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd (by rw [aux_eq_lem_15778]; exact hN) (hnn 0)
    · exact h
    · exact absurd h0 (ne_of_lt h)
  have hcases : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → τ = 1 ∨ τ = Equiv.swap 2 3 ∨
      τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 2 3 ∨ τ = Equiv.swap 1 3 ∨
      τ = Equiv.swap 1 3 * Equiv.swap 2 3 := by decide
  have h_step_28025 : ∀ τ : Equiv.Perm (Fin 4),
      (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    intro τ
    have := (aux_lem_9629 D u hu τ).eq
    rwa [Fin.sum_univ_four] at this
  have h_step_19338 : ∀ τ : Equiv.Perm (Fin 4), ∀ k, (u ∘ τ) k ≠ 0 := fun τ k => aux_sym_8036 (τ k)
  have t1 : aux_sym_7863 1 u = u ∘ Equiv.swap 1 2 := rfl
  have t2 : aux_sym_7863 2 u = u ∘ Equiv.swap 1 3 := rfl
  have h_step_36861 : ¬ aux_sym_7087 D w (u ∘ σ) := by
    have h_step_12413 : ∀ τ : Equiv.Perm (Fin 4), ¬ aux_sym_7087 D w (u ∘ τ) →
        ¬ aux_sym_7087 D w (u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) := by
      intro τ h hN
      have e : u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) = (u ∘ τ) ∘ Equiv.swap 2 3 := rfl
      rw [e] at hN
      exact h (of_valuation_derivation_lem_93 D w (u ∘ τ) (h_step_19338 τ) (h_step_28025 τ) hN)
    have n0 : ¬ aux_sym_7087 D w (u ∘ (1 : Equiv.Perm (Fin 4))) := by
      have := hnn 0
      rwa [aux_eq_lem_15778] at this
    have n1 : ¬ aux_sym_7087 D w (u ∘ Equiv.swap 1 2) := by rw [← t1]; exact hnn 1
    have aux_sym_6544 : ¬ aux_sym_7087 D w (u ∘ Equiv.swap 1 3) := by rw [← t2]; exact hnn 2
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · have := h_step_12413 1 n0
      rwa [one_mul] at this
    · exact n1
    · exact h_step_12413 _ n1
    · exact aux_sym_6544
    · exact h_step_12413 _ aux_sym_6544
  have h_step_50976 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have h_step_814 : E' = aux_sym_260 D δ q (u ∘ σ) / u 0 := by
    rcases h_step_42058 with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd hN h_step_36861
    · rw [h, h_step_50976]
    · rw [h_step_50976, aux_sym_7268] at h
      exact absurd h0 (ne_of_lt h)
  have aux_sym_10729 : w (aux_sym_198 D δ q (-u 1 / u 3) (-u 2 / u 3) - aux_sym_198 D δ q (-u 1 / u 2) (-u 3 / u 2)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact le_of_valuation_derivation_lem_38 hA D u hu w δ q h2 hap hfr (aux_sym_8036 1) (aux_sym_8036 2) (aux_sym_8036 3)
  have aux_sym_7296 : w (aux_sym_198 D δ q (-u 1 / u 3) (-u 2 / u 3) - aux_sym_198 D δ q (-u 2 / u 1) (-u 3 / u 1)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap, eq_of_derivation_lem_777 D δ q (-u 1 / u 3),
      eq_of_valuation_derivation_lem_74 D w δ (-u 1 / u 3)]
    exact le_of_valuation_derivation_lem_38 hA D u hu w δ q h2 hap hfr (aux_sym_8036 2) (aux_sym_8036 1) (aux_sym_8036 3)
  have aux_sym_6647 : w (0 : F) ≤ w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_zero]; exact zero_le
  have hdiff : w (aux_sym_260 D δ q u - aux_sym_260 D δ q (u ∘ σ)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    have aux_sym_4336 : ∀ τ : Equiv.Perm (Fin 4), aux_sym_260 D δ q (u ∘ τ) =
        aux_sym_198 D δ q (-u (τ 1) / u (τ 3)) (-u (τ 2) / u (τ 3)) := fun τ => rfl
    have h_step_21538 : aux_sym_260 D δ q u = aux_sym_198 D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
    rw [aux_sym_4336 σ, h_step_21538]
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Equiv.Perm.one_apply, sub_self]; exact aux_sym_6647
    · rw [show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide]
      exact aux_sym_10729
    · rw [show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide,
        eq_of_derivation_lem_777 D δ q (-u 2 / u 3), sub_self]
      exact aux_sym_6647
    · rw [show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide]
      exact aux_sym_7296
    · rw [show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
        eq_of_derivation_lem_777 D δ q (-u 3 / u 1)]
      exact aux_sym_7296
    · rw [show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
        eq_of_derivation_lem_777 D δ q (-u 3 / u 2)]
      exact aux_sym_10729
  have hd' : E - E' = (aux_sym_260 D δ q u - aux_sym_260 D δ q (u ∘ σ)) / u 0 := by rw [h_step_4308, h_step_814, sub_div]
  have aux_sym_10642 : (aux_sym_7863 i u) 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have h_step_33297 : aux_sym_4 w (aux_sym_7863 i u) = aux_sym_4 w u := aux_sym_7268 w u _
  have h_step_46342 : aux_sym_2 D w (aux_sym_7863 i u) = aux_sym_2 D w u := eq_of_valuation_derivation_lem_301 D w u _
  have aux_sym_8200 : ∏ k, (aux_sym_7863 i u) k = ∏ k, u k := Equiv.prod_comp _ u
  have hz := le_of_valuation_derivation_lem_215 D w δ (aux_sym_7863 i u) (h_step_19338 _) (h_step_28025 _) (by rw [aux_sym_10642, h_step_33297]; exact h0)
    (hnn i) (by rw [h_step_46342]; exact hi)
  have hG := prod_le_of_valuation_derivation_lem_16 D w δ (aux_sym_7863 i u) (h_step_19338 _) hz.2.1 hz.2.2
  rw [aux_sym_8200, h_step_33297] at hG
  rw [hd']
  refine le_of_valuation_prod_lem w u _ aux_sym_6804 h0 hdiff ?_ hG hz.1
  refine (le_of_valuation_derivation_lem_99 D w δ hap ht (aux_sym_8036 1) (aux_sym_8036 2) (aux_sym_8036 3)).trans ?_
  have key : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases key i with rfl | rfl | rfl
  · show _ ≤ max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3))) (max (w (aux_sym_165 D (u 1 / u 2)))
      (max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))))
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (aux_sym_4775 D δ (u 2 / u 3) (u 1 / u 3))) (max (w (aux_sym_165 D (u 2 / u 1)))
      (max (w (aux_sym_165 D (u 2 / u 3))) (w (aux_sym_165 D (u 1 / u 3)))))
    rw [eq_of_derivation_lem_769 D δ (u 2 / u 3), Valuation.map_neg, max_comm (w (aux_sym_165 D (u 2 / u 3)))]
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (aux_sym_4775 D δ (u 3 / u 1) (u 2 / u 1))) (max (w (aux_sym_165 D (u 3 / u 2)))
      (max (w (aux_sym_165 D (u 3 / u 1))) (w (aux_sym_165 D (u 2 / u 1)))))
    have hk : u 1 / u 3 * (u 3 / u 1) = 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), div_self (mul_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))]
    have hhk : u 2 / u 3 * (u 3 / u 1) = u 2 / u 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), mul_div_mul_right _ _ (aux_sym_8036 3)]
    have hj := le_of_valuation_derivation_lem_93 D w δ hap ht (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
      (div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3)) (div_ne_zero (aux_sym_8036 3) (aux_sym_8036 1)) hk
    rw [hhk] at hj
    have aux_sym_10586 : w (aux_sym_165 D (u 1 / u 3)) = w (aux_sym_165 D (u 3 / u 1)) := by
      rw [eq_of_derivation_lem_275 D (aux_sym_8036 1) (aux_sym_8036 3), Valuation.map_neg]
    have h_step_23632 : w (aux_sym_165 D (u 2 / u 3)) ≤ max (w (aux_sym_165 D (u 2 / u 1))) (w (aux_sym_165 D (u 3 / u 1))) := by
      have e := eq_of_derivation_lem_375 D (div_ne_zero (aux_sym_8036 2) (aux_sym_8036 1)) (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
      rw [show u 2 / u 1 * (u 1 / u 3) = u 2 / u 3 by
        rw [div_mul_div_comm, mul_comm (u 2) (u 1), mul_div_mul_left _ _ (aux_sym_8036 1)]] at e
      rw [e, ← aux_sym_10586]
      exact Valuation.map_add w _ _
    set aux_sym_924 := max (w (aux_sym_4775 D δ (u 3 / u 1) (u 2 / u 1))) (max (w (aux_sym_165 D (u 3 / u 2)))
      (max (w (aux_sym_165 D (u 3 / u 1))) (w (aux_sym_165 D (u 2 / u 1)))))
    have aux_sym_5952 : w (aux_sym_4775 D δ (u 3 / u 1) (u 2 / u 1)) ≤ aux_sym_924 := le_max_left _ _
    have h31 : w (aux_sym_165 D (u 3 / u 1)) ≤ aux_sym_924 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h21 : w (aux_sym_165 D (u 2 / u 1)) ≤ aux_sym_924 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h13 : w (aux_sym_165 D (u 1 / u 3)) ≤ aux_sym_924 := aux_sym_10586 ▸ h31
    have h23 : w (aux_sym_165 D (u 2 / u 3)) ≤ aux_sym_924 := h_step_23632.trans (max_le h21 h31)
    exact max_le (hj.trans (max_le aux_sym_5952 (max_le h13 h23))) (max_le h13 h23)


theorem eq_of_derivation_lem_326 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    aux_sym_165 D (a / c) = D a / a - D c / c := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_726 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (hD : D a + D b + D c + D d = 0) :
    (a + b) * aux_sym_165 D (a / c) = b * aux_sym_165 D (a / b) - d * aux_sym_165 D (d / c) := by
  rw [eq_of_derivation_lem_326 D ha hc, eq_of_derivation_lem_326 D ha hb, eq_of_derivation_lem_326 D hd hc]
  field_simp
  linear_combination (a * c) * hD - (a * D c) * hs

theorem le_of_valuation_derivation_lem_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hs : a + b + c + d = 0) (hab : a + b ≠ 0) (M : Γ)
    (hM : w (a + b) = M) (haM : w a ≤ M) (h_step_43635 : w b ≤ M) (hcM : w c ≤ M) (h_step_53173 : w d ≤ M) :
    w (a * c * aux_sym_165 D (a / c) ^ 7) ≤
      max (w (a * b * aux_sym_165 D (a / b) ^ 7)) (w (c * d * aux_sym_165 D (c / d) ^ 7)) := by
  have hD : D a + D b + D c + D d = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have aux_sym_8526 := congrArg w (eq_of_derivation_lem_726 D ha hb hc hd hs hD)
  have aux_sym_7333 : 0 < M := by rw [← hM]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hab)
  have key : M * w (aux_sym_165 D (a / c)) ≤ max (w b * w (aux_sym_165 D (a / b))) (w d * w (aux_sym_165 D (d / c))) := by
    rw [← hM, ← Valuation.map_mul, aux_sym_8526, ← Valuation.map_mul, ← Valuation.map_mul]
    exact Valuation.map_sub _ _ _
  have aux_sym_5944 : w (aux_sym_165 D (c / d)) = w (aux_sym_165 D (d / c)) := by
    rw [eq_of_derivation_lem_326 D hc hd, eq_of_derivation_lem_326 D hd hc, ← Valuation.map_neg]
    congr 1
    ring
  have e : ∀ x y z : F, w (x * y * z ^ 7) = w x * w y * w z ^ 7 := fun x y z => by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  rw [e, e, e, aux_sym_5944]
  refine le_of_mul_le_mul_right (a := M ^ 7) ?_ (pow_pos aux_sym_7333 7)
  rcases le_max_iff.1 key with h | h
  · calc w a * w c * w (aux_sym_165 D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (aux_sym_165 D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w b * w (aux_sym_165 D (a / b))) ^ 7 := by gcongr
      _ = w a * w b * w (aux_sym_165 D (a / b)) ^ 7 * (w c * w b ^ 6) := by
            rw [mul_pow, pow_succ' (w b) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w b * w (aux_sym_165 D (a / b)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (aux_sym_165 D (a / b)) ^ 7) (w c * w d * w (aux_sym_165 D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_left _ _
  · calc w a * w c * w (aux_sym_165 D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (aux_sym_165 D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w d * w (aux_sym_165 D (d / c))) ^ 7 := by gcongr
      _ = w c * w d * w (aux_sym_165 D (d / c)) ^ 7 * (w a * w d ^ 6) := by
            rw [mul_pow, pow_succ' (w d) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w c * w d * w (aux_sym_165 D (d / c)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (aux_sym_165 D (a / b)) ^ 7) (w c * w d * w (aux_sym_165 D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_right _ _

theorem eq_of_valuation_derivation_lem_347 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (b * a * aux_sym_165 D (b / a) ^ 7) = w (a * b * aux_sym_165 D (a / b) ^ 7) := by
  have h : b * a * aux_sym_165 D (b / a) ^ 7 = -(a * b * aux_sym_165 D (a / b) ^ 7) := by
    rw [eq_of_derivation_lem_326 D hb ha, eq_of_derivation_lem_326 D ha hb]
    ring
  rw [h, Valuation.map_neg]

theorem eq_of_valuation_derivation_lem_192 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0)
    (i j : Fin 4) : pp D w v j i = pp D w v i j := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [eq_of_valuation_derivation_lem_347 D w (aux_sym_6589 i) (aux_sym_6589 j)]

theorem eq_zero_of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0)
    (i : Fin 4) : pp D w v i i = 0 := by
  unfold aux_sym_5167.aux_sym_6426.pp aux_sym_165
  simp [div_self (aux_sym_6589 i)]

theorem le_of_valuation_derivation_lem_352 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v)
    (hM : w (v 0 + v 1) = aux_sym_4 w v) : aux_sym_2 D w v ≤ aux_sym_6 D w v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by rw [← aux_sym_6589.eq, Fin.sum_univ_four]
  have hM' : w (v 2 + v 3) = aux_sym_4 w v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hs, Valuation.map_neg, hM]
  have hle := aux_sym_896 w v
  have aux_sym_8036 := aux_sym_6589.ne
  have cr : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → v a + v b ≠ 0 →
      w (v a + v b) = aux_sym_4 w v → pp D w v a c ≤ max (pp D w v a b) (pp D w v c d) := by
    intro a b c d hs' hab h_step_21684
    unfold aux_sym_5167.aux_sym_6426.pp
    have := le_of_valuation_derivation_lem_40 D w (aux_sym_8036 a) (aux_sym_8036 b) (aux_sym_8036 c) (aux_sym_8036 d) hs' hab _ h_step_21684
      (hle a) (hle b) (hle c) (hle d)
    have aux_sym_3308 : ∀ x y n : Γ, x ≤ y → x / n ≤ y / n := fun x y n h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
    rcases le_max_iff.1 this with h | h
    · exact le_max_of_le_left (aux_sym_3308 _ _ _ h)
    · exact le_max_of_le_right (aux_sym_3308 _ _ _ h)
  have aux_sym_3078 : pp D w v 0 1 ≤ aux_sym_6 D w v := le_max_left _ _
  have h_step_53994 : pp D w v 2 3 ≤ aux_sym_6 D w v := le_max_right _ _
  have h_step_6081 : pp D w v 1 0 ≤ aux_sym_6 D w v := (eq_of_valuation_derivation_lem_192 D w v aux_sym_8036 0 1).le.trans aux_sym_3078
  have h_step_55312 : pp D w v 3 2 ≤ aux_sym_6 D w v := (eq_of_valuation_derivation_lem_192 D w v aux_sym_8036 2 3).le.trans h_step_53994
  have h_step_10718 : v 0 + v 1 ≠ 0 := aux_sym_6589.off 0 1 (by decide)
  have aux_sym_4072 : v 1 + v 0 ≠ 0 := aux_sym_6589.off 1 0 (by decide)
  have h_step_23632 : v 2 + v 3 ≠ 0 := aux_sym_6589.off 2 3 (by decide)
  have h_step_5375 : v 3 + v 2 ≠ 0 := aux_sym_6589.off 3 2 (by decide)
  have aux_sym_8388 : w (v 1 + v 0) = aux_sym_4 w v := by rw [add_comm]; exact hM
  have aux_sym_7651 : w (v 3 + v 2) = aux_sym_4 w v := by rw [add_comm]; exact hM'
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (le_of_eq (eq_zero_of_valuation_derivation_lem_4 D w v aux_sym_8036 _)).trans zero_le
    | exact aux_sym_3078 | exact h_step_6081 | exact h_step_53994 | exact h_step_55312
    | exact (cr 0 1 2 3 (by linear_combination hs) h_step_10718 hM).trans (max_le aux_sym_3078 h_step_53994)
    | exact (cr 0 1 3 2 (by linear_combination hs) h_step_10718 hM).trans (max_le aux_sym_3078 h_step_55312)
    | exact (cr 1 0 2 3 (by linear_combination hs) aux_sym_4072 aux_sym_8388).trans (max_le h_step_6081 h_step_53994)
    | exact (cr 1 0 3 2 (by linear_combination hs) aux_sym_4072 aux_sym_8388).trans (max_le h_step_6081 h_step_55312)
    | exact (cr 2 3 0 1 (by linear_combination hs) h_step_23632 hM').trans (max_le h_step_53994 aux_sym_3078)
    | exact (cr 2 3 1 0 (by linear_combination hs) h_step_23632 hM').trans (max_le h_step_53994 h_step_6081)
    | exact (cr 3 2 0 1 (by linear_combination hs) h_step_5375 aux_sym_7651).trans (max_le h_step_55312 aux_sym_3078)
    | exact (cr 3 2 1 0 (by linear_combination hs) h_step_5375 aux_sym_7651).trans (max_le h_step_55312 h_step_6081)

theorem aux_sym_6217 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = Equiv.swap 2 3 ∨
    ((σ 1 = 2 ∨ σ 1 = 3) ∧ (σ 2 = 1 ∨ σ 3 = 1)) := by
  decide

namespace AuxNs5450

theorem le_of_valuation_lem_102 {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem ne_zero_of_valuation_derivation_lem_17 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, aux_sym_4775 D δ h g = -aux_sym_4775 D δ g h) ∧ (∀ g, aux_sym_4775 D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) ≤ w (aux_sym_165 D h)) ∧
    (∀ h, h ≠ 0 → w (aux_sym_4775 D δ (-1) h) ≤ w (aux_sym_165 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * aux_sym_4775 D δ (1 + g) h - g * aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D h)) := by
  obtain ⟨aux_sym_1264, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at aux_sym_1264 hmul
  have h0 : δ 0 = 0 := by
    have := aux_sym_1264 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (aux_sym_1264 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (aux_sym_4775 D δ (-1) h) ≤ w (aux_sym_165 D h) := by
    intro h hh
    refine le_of_valuation_lem_102 w _ _ 2 h2 ?_
    have e : aux_sym_4775 D δ (-1) h * 2 = -δ (-1) * aux_sym_165 D h := by
      simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (aux_sym_165 D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [aux_sym_4775, symbol]
    ring
  · simp [aux_sym_4775, symbol]
  · refine le_of_valuation_lem_102 w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) * (2 * (g * g')) =
        aux_sym_165 D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine le_of_valuation_lem_102 w _ _ 2 h2 ?_
      have e : ((1 + g) * aux_sym_4775 D δ (1 + g) h - g * aux_sym_4775 D δ g h) * 2 =
          (δ (1 + g) - δ g) * aux_sym_165 D h := by
        simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (aux_sym_165 D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (aux_sym_1264 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem le_of_valuation_derivation_lem_74 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (g h k : F)
    (hh : h ≠ 0) (hk : k ≠ 0) (hhk : h + k ≠ 0) :
    w ((h + k) * aux_sym_4775 D δ (h + k) g - h * aux_sym_4775 D δ h g - k * aux_sym_4775 D δ k g) ≤
      max (w h) (w k) * w (aux_sym_165 D g) := by
  obtain ⟨aux_sym_1264, -, -⟩ := hap
  simp only [Nat.cast_ofNat] at aux_sym_1264
  by_cases hg : g = 0
  · subst hg
    simp [aux_sym_4775, symbol, aux_sym_165]
  have e : ((h + k) * aux_sym_4775 D δ (h + k) g - h * aux_sym_4775 D δ h g - k * aux_sym_4775 D δ k g) * 2 =
      (δ (h + k) - δ h - δ k) * aux_sym_165 D g := by
    simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.map_add]
    field_simp
    ring
  refine (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h2))).1 ?_
  rw [← map_mul, e, map_mul]
  calc w (δ (h + k) - δ h - δ k) * w (aux_sym_165 D g) ≤ w 2 * max (w h) (w k) * w (aux_sym_165 D g) :=
        mul_le_mul' (aux_sym_1264 h k) le_rfl
    _ = max (w h) (w k) * w (aux_sym_165 D g) * w 2 := by
        rw [mul_comm (w 2), mul_assoc, mul_assoc, mul_comm (w 2)]

theorem ne_zero_of_valuation_derivation_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ h, h ≠ 0 → w (aux_sym_4775 D δ 1 h) ≤ w (aux_sym_165 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w (aux_sym_4775 D δ g⁻¹ h + aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D h)) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 →
      w (aux_sym_4775 D δ x y - aux_sym_4775 D δ (1 / y) (x / y)) ≤ max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) := by
  obtain ⟨hanti, aux_sym_6294, hmul, -, -⟩ := ne_zero_of_valuation_derivation_lem_17 D w δ hap h2
  obtain ⟨-, hmul', -⟩ := hap
  simp only [Nat.cast_ofNat] at hmul'
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul' 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have c1 : ∀ h, h ≠ 0 → w (aux_sym_4775 D δ 1 h) ≤ w (aux_sym_165 D h) := by
    intro h hh
    refine le_of_valuation_lem_102 w _ _ 2 h2 ?_
    have e : aux_sym_4775 D δ 1 h * 2 = δ 1 * aux_sym_165 D h := by
      simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.map_one_eq_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, mul_comm (w (aux_sym_165 D h))]
    exact mul_le_mul' h1 le_rfl
  have c2 : ∀ g h, g ≠ 0 → h ≠ 0 → w (aux_sym_4775 D δ g⁻¹ h + aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D h) := by
    intro g h hg hh
    have hm := hmul g g⁻¹ h hg (inv_ne_zero hg) hh
    rw [mul_inv_cancel₀ hg] at hm
    have e : aux_sym_4775 D δ g⁻¹ h + aux_sym_4775 D δ g h =
        aux_sym_4775 D δ 1 h - (aux_sym_4775 D δ 1 h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le _ (c1 h hh) hm
  have h_step_1120 : ∀ y, y ≠ 0 → w (aux_sym_165 D y⁻¹) = w (aux_sym_165 D y) := by
    intro y hy
    have e := eq_of_derivation_lem_326 D (one_ne_zero : (1 : F) ≠ 0) hy
    rw [one_div, Derivation.map_one_eq_zero, zero_div, zero_sub] at e
    rw [e, Valuation.map_neg]
    rfl
  refine ⟨c1, c2, fun x y hx hy => ?_⟩
  have hyi : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hA := hmul x y⁻¹ y⁻¹ hx hyi hyi
  rw [h_step_1120 y hy] at hA
  have hB := c2 y x hy hx
  have e : aux_sym_4775 D δ x y - aux_sym_4775 D δ (1 / y) (x / y) =
      (aux_sym_4775 D δ (x * y⁻¹) y⁻¹ - aux_sym_4775 D δ x y⁻¹ - aux_sym_4775 D δ y⁻¹ y⁻¹) - (aux_sym_4775 D δ y⁻¹ x + aux_sym_4775 D δ y x) := by
    rw [one_div, div_eq_mul_inv]
    linear_combination (-1 : F) * hanti (x * y⁻¹) y⁻¹ + hanti y⁻¹ x + hanti x y + aux_sym_6294 y⁻¹
  rw [e]
  exact Valuation.map_sub_le _ (hA.trans (le_max_right _ _)) (hB.trans (le_max_left _ _))

theorem eq_of_derivation_lem_655 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : aux_sym_4775 D δ h g = -aux_sym_4775 D δ g h := by
  simp only [aux_sym_4775, symbol]
  rw [mul_comm h g]
  ring

theorem eq_of_derivation_lem_438 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  simp only [aux_sym_165]
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem aux_ne_zero_lem_302 (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem le_of_valuation_lem_208 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hfr : AuxStruct248 w δ q) (g x : F) (hg : g ≠ 0) : w (q g / g ^ 2 * x) ≤ w x := by
  rw [map_mul, map_div₀, map_pow]
  have hpos : (0 : Γ) < w g ^ 2 := pow_pos ((Valuation.pos_iff w).2 hg) 2
  have h1 : w (q g) / w g ^ 2 ≤ 1 := div_le_one_of_le₀ (hfr.bound g) (le_of_lt hpos)
  calc w (q g) / w g ^ 2 * w x ≤ 1 * w x := mul_le_mul' h1 le_rfl
    _ = w x := one_mul _

theorem aux_ne_zero_lem_1148 : AuxNs263 → Val fun {_ F} _ _ _ D _ w δ q =>
    (∀ g h : F, aux_sym_198 D δ q g h = aux_sym_198 D δ q h g) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (aux_sym_198 D δ q g h) ≤ size D w δ g h ^ 2) ∧
    (∀ h : F, h ≠ 0 → w (aux_sym_198 D δ q 1 h) ≤ w 2 * w (aux_sym_165 D h) ^ 2) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (aux_sym_198 D δ q g⁻¹ h + aux_sym_198 D δ q g h) ≤ w 2 * size D w δ g h ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q aux_sym_5848 hap hfr
  have h2 : (2 : F) ≠ 0 := aux_ne_zero_lem_302 K F
  obtain ⟨hA1, hA2, -⟩ := ne_zero_of_valuation_derivation_lem_16 D w δ hap h2
  have h_step_25479 := hL K F D u hu w δ q aux_sym_5848 hap hfr
  have hom1 : aux_sym_165 D (1 : F) = 0 := by simp [aux_sym_165]
  have hsq : ∀ a b : Γ, a ≤ b → a ^ 2 ≤ b ^ 2 := fun a b hab => by
    rw [sq, sq]
    exact mul_le_mul' hab hab
  have aux_sym_3753 : ∀ h : F, h ≠ 0 → w (aux_sym_198 D δ q 1 h) ≤ w 2 * w (aux_sym_165 D h) ^ 2 := by
    intro h hh
    have hs : size D w δ 1 h ≤ w (aux_sym_165 D h) := by
      unfold size
      refine max_le (hA1 h hh) (max_le ?_ le_rfl)
      rw [hom1, map_zero]
      exact zero_le
    obtain ⟨hl, -⟩ := h_step_25479 1 h 1 one_ne_zero hh one_ne_zero
    rw [mul_one, max_self] at hl
    have e : aux_sym_198 D δ q 1 h - aux_sym_198 D δ q 1 h - aux_sym_198 D δ q 1 h = -aux_sym_198 D δ q 1 h := by ring
    rw [e, Valuation.map_neg] at hl
    exact hl.trans (mul_le_mul' le_rfl (hsq _ _ hs))
  refine ⟨?_, ?_, aux_sym_3753, ?_⟩
  · intro g h
    simp only [aux_sym_198]
    rw [eq_of_derivation_lem_655 D δ g h]
    ring
  · intro g h hg hh
    have hj : w (aux_sym_4775 D δ g h) ≤ size D w δ g h := le_max_left _ _
    have hg' : w (aux_sym_165 D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
    have hh' : w (aux_sym_165 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    unfold aux_sym_198
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      exact hsq _ _ hj
    · refine (le_of_valuation_lem_208 w δ q hfr g _ hg).trans ?_
      rw [map_pow]
      exact hsq _ _ hh'
    · refine (le_of_valuation_lem_208 w δ q hfr h _ hh).trans ?_
      rw [map_pow]
      exact hsq _ _ hg'
    · rw [map_mul, sq]
      exact mul_le_mul' hg' hh'
  · intro g h hg hh
    have hh' : w (aux_sym_165 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    have aux_sym_2965 : size D w δ g⁻¹ h ≤ size D w δ g h := by
      unfold size
      refine max_le ?_ (max_le ?_ (le_max_right _ _ |>.trans (le_max_right _ _)))
      · have e : aux_sym_4775 D δ g⁻¹ h = (aux_sym_4775 D δ g⁻¹ h + aux_sym_4775 D δ g h) - aux_sym_4775 D δ g h := by ring
        rw [e]
        exact Valuation.map_sub_le w ((hA2 g h hg hh).trans
          ((le_max_right _ _).trans (le_max_right _ _))) (le_max_left _ _)
      · rw [eq_of_derivation_lem_438 D g hg, Valuation.map_neg]
        exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨hl, -⟩ := h_step_25479 g h g⁻¹ hg hh (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg, max_eq_left aux_sym_2965] at hl
    have e : aux_sym_198 D δ q g⁻¹ h + aux_sym_198 D δ q g h =
        aux_sym_198 D δ q 1 h - (aux_sym_198 D δ q 1 h - aux_sym_198 D δ q g h - aux_sym_198 D δ q g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le w
      ((aux_sym_3753 h hh).trans (mul_le_mul' le_rfl (hsq _ _ hh'))) hl

theorem ne_zero_of_valuation_derivation_lem_34 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : w x < 1) (hy1 : w y < 1)
    (hb : w (x + y) = max (w x) (w y)) :
    x + y ≠ 0 ∧ 1 + (x + y) ≠ 0 ∧ w (1 + (x + y)) = 1 ∧
    w (aux_sym_165 D (x + y)) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) ∧
    w (aux_sym_165 D (1 + (x + y))) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) ∧
    w (aux_sym_4775 D δ x (x + y)) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) ∧
    w (aux_sym_4775 D δ y (x + y)) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) ∧
    w (aux_sym_4775 D δ x (1 + (x + y))) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) ∧
    w (aux_sym_4775 D δ y (1 + (x + y))) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) := by
  obtain ⟨aux_sym_8854, aux_sym_6294, -, -, hshift⟩ := ne_zero_of_valuation_derivation_lem_17 D w δ hap h2
  have h_step_27819 : w (aux_sym_4775 D δ x y) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) :=
    le_max_left _ _
  have h_step_42628 : w (aux_sym_165 D x) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) :=
    le_max_of_le_right (le_max_left _ _)
  have h_step_9341 : w (aux_sym_165 D y) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) :=
    le_max_of_le_right (le_max_right _ _)
  generalize max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) = M at h_step_27819 h_step_42628 h_step_9341 ⊢
  have hxpos : 0 < w x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hx)
  have h_step_41952 : 0 < w (x + y) := by rw [hb]; exact lt_max_of_lt_left hxpos
  have aux_sym_989 : x + y ≠ 0 := (Valuation.ne_zero_iff w).1 h_step_41952.ne'
  have hb1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hxb : w x ≤ w (x + y) := by rw [hb]; exact le_max_left _ _
  have hyb : w y ≤ w (x + y) := by rw [hb]; exact le_max_right _ _
  have hP : w (1 + (x + y)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rwa [map_one]), map_one]
  have hP0 : 1 + (x + y) ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hP]; exact one_ne_zero)
  have cancel : ∀ t : Γ, w (x + y) * t ≤ w (x + y) * M → t ≤ M := fun t h =>
    (mul_le_mul_iff_of_pos_left h_step_41952).1 h
  have h_step_55938 : w (aux_sym_165 D (x + y)) ≤ M := by
    have e1 : (x + y) * aux_sym_165 D (x + y) = x * aux_sym_165 D x + y * aux_sym_165 D y := by
      simp only [aux_sym_165]
      rw [map_add D x y]
      field_simp
    apply cancel
    rw [← Valuation.map_mul, e1]
    refine Valuation.map_add_le w ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb h_step_42628
    · rw [Valuation.map_mul]; exact mul_le_mul' hyb h_step_9341
  have h_step_28783 : w (aux_sym_165 D (1 + (x + y))) ≤ M := by
    have e2 : (1 + (x + y)) * aux_sym_165 D (1 + (x + y)) = (x + y) * aux_sym_165 D (x + y) := by
      simp only [aux_sym_165]
      rw [map_add D 1 (x + y), Derivation.map_one_eq_zero, zero_add]
      field_simp
    have h3 := congrArg w e2
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul, Valuation.map_mul] at h3
    rw [h3]
    calc w (x + y) * w (aux_sym_165 D (x + y)) ≤ 1 * M := mul_le_mul' hb1.le h_step_55938
      _ = M := one_mul M
  have h_step_13812 : ∀ g, g ≠ 0 → w (aux_sym_165 D g) ≤ M → w (x * aux_sym_4775 D δ x g) ≤ w (x + y) * M →
      w (y * aux_sym_4775 D δ y g) ≤ w (x + y) * M → w (aux_sym_4775 D δ (x + y) g) ≤ M := by
    intro g hg h_step_56129 h1 h3
    apply cancel
    rw [← Valuation.map_mul]
    have s := le_of_valuation_derivation_lem_74 D w δ hap h2 g x y hx hy aux_sym_989
    rw [← hb] at s
    have e : (x + y) * aux_sym_4775 D δ (x + y) g = ((x + y) * aux_sym_4775 D δ (x + y) g - x * aux_sym_4775 D δ x g -
        y * aux_sym_4775 D δ y g) + x * aux_sym_4775 D δ x g + y * aux_sym_4775 D δ y g := by ring
    rw [e]
    refine Valuation.map_add_le w (Valuation.map_add_le w (s.trans ?_) h1) h3
    exact mul_le_mul' le_rfl h_step_56129
  have h_step_21061 : w (aux_sym_4775 D δ (x + y) x) ≤ M := by
    refine h_step_13812 x hx h_step_42628 ?_ ?_
    · rw [aux_sym_6294 x, mul_zero, map_zero]; exact zero_le
    · rw [aux_sym_8854 x y, Valuation.map_mul, Valuation.map_neg]; exact mul_le_mul' hyb h_step_27819
  have h_step_22357 : w (aux_sym_4775 D δ (x + y) y) ≤ M := by
    refine h_step_13812 y hy h_step_9341 ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb h_step_27819
    · rw [aux_sym_6294 y, mul_zero, map_zero]; exact zero_le
  have h_step_2478 : ∀ g, g ≠ 0 → w (aux_sym_165 D g) ≤ M → w (aux_sym_4775 D δ (x + y) g) ≤ M →
      w (aux_sym_4775 D δ (1 + (x + y)) g) ≤ M := by
    intro g hg h_step_56129 hbg
    have s := hshift (x + y) g aux_sym_989 hg hb1.le
    have e : (1 + (x + y)) * aux_sym_4775 D δ (1 + (x + y)) g = ((1 + (x + y)) * aux_sym_4775 D δ (1 + (x + y)) g -
        (x + y) * aux_sym_4775 D δ (x + y) g) + (x + y) * aux_sym_4775 D δ (x + y) g := by ring
    have h3 := congrArg w e
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul] at h3
    rw [h3]
    refine Valuation.map_add_le w (s.trans h_step_56129) ?_
    rw [Valuation.map_mul]
    calc w (x + y) * w (aux_sym_4775 D δ (x + y) g) ≤ 1 * M := mul_le_mul' hb1.le hbg
      _ = M := one_mul M
  refine ⟨aux_sym_989, hP0, hP, h_step_55938, h_step_28783, ?_, ?_, ?_, ?_⟩
  · rw [aux_sym_8854 (x + y) x, Valuation.map_neg]; exact h_step_21061
  · rw [aux_sym_8854 (x + y) y, Valuation.map_neg]; exact h_step_22357
  · rw [aux_sym_8854 (1 + (x + y)) x, Valuation.map_neg]; exact h_step_2478 x hx h_step_42628 h_step_21061
  · rw [aux_sym_8854 (1 + (x + y)) y, Valuation.map_neg]; exact h_step_2478 y hy h_step_9341 h_step_22357

theorem aux_ne_zero_lem_1157 : AuxNs263 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w (aux_sym_198 D δ q (-y) (-x) - (aux_sym_198 D δ q x y + aux_sym_165 D x ^ 2 + aux_sym_165 D y ^ 2)) ≤
      w 2 * max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q aux_sym_5848 hap hfr x y hx hy
  have hL' := hL K F D u hu w δ q aux_sym_5848 hap hfr
  have h2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  obtain ⟨halt, -, hmul, hneg, -⟩ := ne_zero_of_valuation_derivation_lem_17 D w δ hap h2
  set M := max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) with hM
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : aux_sym_165 D (-x) = aux_sym_165 D x := by simp only [aux_sym_165, map_neg, neg_div_neg_eq]
  have hom1 : aux_sym_165 D (-1 : F) = 0 := by simp [aux_sym_165]
  have h_step_27819 : w (aux_sym_4775 D δ x y) ≤ M := le_max_left _ _
  have h_step_42628 : w (aux_sym_165 D x) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_step_9341 : w (aux_sym_165 D y) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsym : ∀ g h : F, aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
    intro g h
    simp only [aux_sym_198]
    rw [halt g h]
    ring
  have h_step_30343 : w (aux_sym_4775 D δ (-x) y) ≤ M := by
    have e : aux_sym_4775 D δ (-x) y = (aux_sym_4775 D δ ((-1) * x) y - aux_sym_4775 D δ (-1) y - aux_sym_4775 D δ x y) +
        aux_sym_4775 D δ (-1) y + aux_sym_4775 D δ x y := by rw [neg_one_mul]; ring
    rw [e]
    refine (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) h_step_27819)
    · exact (hmul (-1) x y hm1 hx hy).trans h_step_9341
    · exact (hneg y hy).trans h_step_9341
  have s1 : size D w δ (-1) (-x) ≤ M := by
    refine max_le ((hneg (-x) hnx).trans ?_) (max_le ?_ ?_)
    · rw [hom]; exact h_step_42628
    · rw [hom1, map_zero]; exact zero_le
    · rw [hom]; exact h_step_42628
  have s2 : size D w δ y (-x) ≤ M := by
    refine max_le ?_ (max_le h_step_9341 ?_)
    · rw [halt (-x) y, Valuation.map_neg]; exact h_step_30343
    · rw [hom]; exact h_step_42628
  have aux_sym_7098 : size D w δ (-1) y ≤ M := by
    refine max_le ((hneg y hy).trans h_step_9341) (max_le ?_ h_step_9341)
    rw [hom1, map_zero]; exact zero_le
  have aux_sym_9858 : size D w δ x y ≤ M := le_rfl
  have e1 := (hL' (-1) (-x) y hm1 hnx hy).1
  have e2 := (hL' (-1) (-x) y hm1 hnx hy).2.1
  have aux_sym_7858 := (hL' (-1) y x hm1 hy hx).1
  have aux_sym_755 := (hL' (-1) y x hm1 hy hx).2.1
  have aux_sym_8407 : w (aux_sym_198 D δ q ((-1) * y) (-x) - aux_sym_198 D δ q (-1) (-x) - aux_sym_198 D δ q y (-x)) ≤
      w 2 * M ^ 2 := e1.trans (by gcongr; exact max_le s1 s2)
  have aux_sym_6691 : w (aux_sym_198 D δ q (-1) (-x) - aux_sym_165 D (-x) ^ 2) ≤ w 2 * M ^ 2 := by
    refine e2.trans ?_
    rw [hom]
    gcongr
  have aux_sym_5404 : w (aux_sym_198 D δ q ((-1) * x) y - aux_sym_198 D δ q (-1) y - aux_sym_198 D δ q x y) ≤ w 2 * M ^ 2 :=
    aux_sym_7858.trans (by gcongr; exact max_le aux_sym_7098 aux_sym_9858)
  have aux_sym_9087 : w (aux_sym_198 D δ q (-1) y - aux_sym_165 D y ^ 2) ≤ w 2 * M ^ 2 := aux_sym_755.trans (by gcongr)
  have key : aux_sym_198 D δ q (-y) (-x) - (aux_sym_198 D δ q x y + aux_sym_165 D x ^ 2 + aux_sym_165 D y ^ 2) =
      ((aux_sym_198 D δ q ((-1) * y) (-x) - aux_sym_198 D δ q (-1) (-x) - aux_sym_198 D δ q y (-x)) +
        (aux_sym_198 D δ q (-1) (-x) - aux_sym_165 D (-x) ^ 2)) +
      ((aux_sym_198 D δ q ((-1) * x) y - aux_sym_198 D δ q (-1) y - aux_sym_198 D δ q x y) +
        (aux_sym_198 D δ q (-1) y - aux_sym_165 D y ^ 2)) := by
    rw [neg_one_mul, neg_one_mul, hom, hsym y (-x)]
    ring
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ aux_sym_8407 aux_sym_6691) (Valuation.map_add_le _ aux_sym_5404 aux_sym_9087)

theorem eq_of_derivation_lem_442 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  simp only [aux_sym_165, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_60 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g * h) = aux_sym_165 D g + aux_sym_165 D h := by
  simp only [aux_sym_165, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem aux_ne_zero_lem_1117 : AuxNs263 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) →
    w (aux_sym_198 D δ q (y / (1 + (x + y))) (x / (1 + (x + y))) - (aux_sym_198 D δ q x y -
      aux_sym_198 D δ q x (1 + (x + y)) - aux_sym_198 D δ q y (1 + (x + y)) + aux_sym_165 D (1 + (x + y)) ^ 2)) ≤
      w 2 * max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨-, hP0, -, -, h_step_28783, -, -, h_step_49731, h_step_31582⟩ :=
    ne_zero_of_valuation_derivation_lem_34 D w δ hap h_step_15702 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, aux_sym_6294, aux_sym_1264, -, -⟩ := ne_zero_of_valuation_derivation_lem_17 D w δ hap h_step_15702
  obtain ⟨-, hinv, -⟩ := ne_zero_of_valuation_derivation_lem_16 D w δ hap h_step_15702
  obtain ⟨hsym, -, -, h_step_27853⟩ := aux_ne_zero_lem_1148 hL K F D u hu w δ q h2 hap hfr
  have hL' := hL K F D u hu w δ q h2 hap hfr
  rw [div_eq_mul_inv, div_eq_mul_inv]
  set P := 1 + (x + y) with h_step_45036
  set M := max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) with hM
  have hPi : P⁻¹ ≠ 0 := inv_ne_zero hP0
  have h_step_35863 : x * P⁻¹ ≠ 0 := mul_ne_zero hx hPi
  have h_step_12583 : w (aux_sym_165 D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have h_step_29871 : w (aux_sym_165 D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have h_step_21336 : w (aux_sym_4775 D δ x y) ≤ M := le_max_left _ _
  have h_step_39232 : w (aux_sym_165 D P⁻¹) ≤ M := by
    rw [eq_of_derivation_lem_442 D P hP0, Valuation.map_neg]
    exact h_step_28783
  have h_step_46453 : w (aux_sym_165 D (x * P⁻¹)) ≤ M := by
    rw [eq_of_derivation_lem_60 D x P⁻¹ hx hPi]
    exact Valuation.map_add_le _ h_step_12583 h_step_39232
  have h_step_7628 : w (aux_sym_4775 D δ P y) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_step_31582
  have h_step_5637 : w (aux_sym_4775 D δ P x) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_step_49731
  have h_step_3877 : w (aux_sym_4775 D δ P⁻¹ y) ≤ M := by
    have e : aux_sym_4775 D δ P⁻¹ y = (aux_sym_4775 D δ P⁻¹ y + aux_sym_4775 D δ P y) - aux_sym_4775 D δ P y := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P y hP0 hy).trans h_step_29871) h_step_7628
  have h_step_41693 : w (aux_sym_4775 D δ P⁻¹ x) ≤ M := by
    have e : aux_sym_4775 D δ P⁻¹ x = (aux_sym_4775 D δ P⁻¹ x + aux_sym_4775 D δ P x) - aux_sym_4775 D δ P x := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P x hP0 hx).trans h_step_12583) h_step_5637
  have h_step_12812 : w (aux_sym_4775 D δ x P⁻¹) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_step_41693
  have h_step_54626 : w (aux_sym_4775 D δ P⁻¹ P⁻¹) ≤ M := by
    rw [aux_sym_6294, map_zero]
    exact zero_le
  have h_step_32672 : w (aux_sym_4775 D δ (x * P⁻¹) y) ≤ M := by
    have e : aux_sym_4775 D δ (x * P⁻¹) y = (aux_sym_4775 D δ (x * P⁻¹) y - aux_sym_4775 D δ x y - aux_sym_4775 D δ P⁻¹ y) +
        aux_sym_4775 D δ x y + aux_sym_4775 D δ P⁻¹ y := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((aux_sym_1264 x P⁻¹ y hx hPi hy).trans h_step_29871) h_step_21336) h_step_3877
  have h_step_55000 : w (aux_sym_4775 D δ y (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_step_32672
  have h_step_13456 : w (aux_sym_4775 D δ (x * P⁻¹) P⁻¹) ≤ M := by
    have e : aux_sym_4775 D δ (x * P⁻¹) P⁻¹ = (aux_sym_4775 D δ (x * P⁻¹) P⁻¹ - aux_sym_4775 D δ x P⁻¹ - aux_sym_4775 D δ P⁻¹ P⁻¹) +
        aux_sym_4775 D δ x P⁻¹ + aux_sym_4775 D δ P⁻¹ P⁻¹ := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((aux_sym_1264 x P⁻¹ P⁻¹ hx hPi hPi).trans h_step_39232) h_step_12812) h_step_54626
  have h_step_45666 : w (aux_sym_4775 D δ P⁻¹ (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_step_13456
  have aux_sym_2965 : ∀ g h : F, w (aux_sym_4775 D δ g h) ≤ M → w (aux_sym_165 D g) ≤ M → w (aux_sym_165 D h) ≤ M →
      size D w δ g h ≤ M := fun g h a b c => max_le a (max_le b c)
  have hsq : ∀ a b : Γ, a ≤ M → b ≤ M → w 2 * max a b ^ 2 ≤ w 2 * M ^ 2 :=
    fun a b ha hb => mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have aux_sym_8407 := ((hL' y (x * P⁻¹) P⁻¹ hy h_step_35863 hPi).1).trans
    (hsq _ _ (aux_sym_2965 _ _ h_step_55000 h_step_29871 h_step_46453) (aux_sym_2965 _ _ h_step_45666 h_step_39232 h_step_46453))
  have aux_sym_6691 := ((hL' x y P⁻¹ hx hy hPi).1).trans
    (hsq _ _ (aux_sym_2965 _ _ h_step_21336 h_step_12583 h_step_29871) (aux_sym_2965 _ _ h_step_3877 h_step_39232 h_step_29871))
  have aux_sym_5404 := ((hL' x P⁻¹ P⁻¹ hx hPi hPi).1).trans
    (hsq _ _ (aux_sym_2965 _ _ h_step_12812 h_step_12583 h_step_39232) (aux_sym_2965 _ _ h_step_54626 h_step_39232 h_step_39232))
  have aux_sym_9087 := (h_step_27853 P y hP0 hy).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (aux_sym_2965 _ _ h_step_7628 h_step_28783 h_step_29871) 2))
  have aux_sym_7089 := (h_step_27853 P x hP0 hx).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (aux_sym_2965 _ _ h_step_5637 h_step_28783 h_step_12583) 2))
  have aux_sym_4226 := ((hL' P⁻¹ P⁻¹ P⁻¹ hPi hPi hPi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' h_step_39232 2))
  have aux_sym_4919 : aux_sym_165 D P⁻¹ ^ 2 = aux_sym_165 D P ^ 2 := by rw [eq_of_derivation_lem_442 D P hP0, neg_sq]
  have key : aux_sym_198 D δ q (y * P⁻¹) (x * P⁻¹) -
      (aux_sym_198 D δ q x y - aux_sym_198 D δ q x P - aux_sym_198 D δ q y P + aux_sym_165 D P ^ 2) =
      (aux_sym_198 D δ q (y * P⁻¹) (x * P⁻¹) - aux_sym_198 D δ q y (x * P⁻¹) - aux_sym_198 D δ q P⁻¹ (x * P⁻¹)) +
      (aux_sym_198 D δ q (x * P⁻¹) y - aux_sym_198 D δ q x y - aux_sym_198 D δ q P⁻¹ y) +
      (aux_sym_198 D δ q (x * P⁻¹) P⁻¹ - aux_sym_198 D δ q x P⁻¹ - aux_sym_198 D δ q P⁻¹ P⁻¹) +
      (aux_sym_198 D δ q P⁻¹ y + aux_sym_198 D δ q P y) + (aux_sym_198 D δ q P⁻¹ x + aux_sym_198 D δ q P x) +
      (aux_sym_198 D δ q P⁻¹ P⁻¹ - aux_sym_165 D P⁻¹ ^ 2) := by
    linear_combination hsym y (x * P⁻¹) + hsym P⁻¹ (x * P⁻¹) + hsym x P⁻¹ - hsym P y -
      hsym P x + aux_sym_4919
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ aux_sym_8407 aux_sym_6691) aux_sym_5404) aux_sym_9087) aux_sym_7089) aux_sym_4226

theorem le_of_valuation_derivation_lem_205 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0)
    (L1 : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      w (aux_sym_198 D δ q (g * g') h - aux_sym_198 D δ q g h - aux_sym_198 D δ q g' h) ≤
        w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (aux_sym_1764 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w h ≤ 1 → w (1 + h) = 1 →
      w ((1 + h) ^ 2 * aux_sym_198 D δ q g (1 + h) - h ^ 2 * aux_sym_198 D δ q g h -
        h * aux_sym_165 D g * (aux_sym_165 D h - aux_sym_165 D g)) ≤
        w 2 * max (w (aux_sym_4775 D δ g (1 + h))) (w (aux_sym_165 D g)) * w (aux_sym_165 D g))
    (h_step_10533 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (aux_sym_198 D δ q g h) ≤ size D w δ g h ^ 2)
    (h_step_13221 : ∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (aux_sym_198 D δ q g⁻¹ h + aux_sym_198 D δ q g h) ≤ w 2 * size D w δ g h ^ 2)
    (aux_sym_5865 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (aux_sym_4775 D δ g⁻¹ h + aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D h))
    (g x y : F) (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hyx : w y ≤ w x) (hb : w (x + y) = w x) :
    w ((x + y) ^ 2 * aux_sym_198 D δ q g (x + y) - x ^ 2 * aux_sym_198 D δ q g x -
      y ^ 2 * aux_sym_198 D δ q g y - x * y * aux_sym_165 D g * (aux_sym_165 D x + aux_sym_165 D y + aux_sym_165 D g)) ≤
      w 2 * w x ^ 2 * max (max (w (aux_sym_4775 D δ g x)) (w (aux_sym_4775 D δ g y)))
        (max (w (aux_sym_165 D g)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y)))) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = max (max (w (aux_sym_4775 D δ g x)) (w (aux_sym_4775 D δ g y)))
      (max (w (aux_sym_165 D g)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y)))) := ⟨_, rfl⟩
  rw [← hS]
  have sjx : w (aux_sym_4775 D δ g x) ≤ S := hS ▸ le_max_of_le_left (le_max_left _ _)
  have h_step_47051 : w (aux_sym_4775 D δ g y) ≤ S := hS ▸ le_max_of_le_left (le_max_right _ _)
  have h_step_50293 : w (aux_sym_165 D g) ≤ S := hS ▸ le_max_of_le_right (le_max_left _ _)
  have h_step_47999 : w (aux_sym_165 D x) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h_step_28842 : w (aux_sym_165 D y) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have anti : ∀ a b : F, aux_sym_4775 D δ a b = -aux_sym_4775 D δ b a := fun a b => by
    unfold aux_sym_4775 symbol
    ring
  have sym : ∀ a b : F, aux_sym_198 D δ q a b = aux_sym_198 D δ q b a := fun a b => by
    unfold aux_sym_198
    rw [anti a b]
    ring
  have h_step_178 : ∀ a b : F, w (aux_sym_4775 D δ a b) = w (aux_sym_4775 D δ b a) := fun a b => by
    rw [anti, Valuation.map_neg]
  obtain ⟨-, -, aux_sym_6998, -, h_step_42492⟩ := ne_zero_of_valuation_derivation_lem_17 D w δ hap h2
  obtain ⟨t, ht⟩ : ∃ t, t = y * x⁻¹ := ⟨_, rfl⟩
  have aux_sym_5826 : y = x * t := by
    rw [ht]
    field_simp
  have aux_sym_9449 : t ≠ 0 := by
    rw [ht]
    exact mul_ne_zero hy (inv_ne_zero hx)
  have hx0 : 0 < w x := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hxt : x * (1 + t) = x + y := by
    rw [aux_sym_5826]
    ring
  have h1t : 1 + t ≠ 0 := by
    intro h
    apply hxy
    rw [← hxt, h, mul_zero]
  have wt : w t ≤ 1 := by
    have h : w x * w t ≤ w x * 1 := by
      rw [← map_mul, ← aux_sym_5826, mul_one]
      exact hyx
    exact le_of_mul_le_mul_left h hx0
  have h_step_46854 : w (1 + t) = 1 := by
    have h : w x * w (1 + t) = w x * 1 := by
      rw [← map_mul, hxt, hb, mul_one]
    exact mul_left_cancel₀ (ne_of_gt hx0) h
  have h_step_44133 : aux_sym_165 D t = aux_sym_165 D y - aux_sym_165 D x := by
    rw [ht, ← div_eq_mul_inv, eq_of_derivation_lem_326 D hy hx]
    rfl
  have oinv : aux_sym_165 D x⁻¹ = -aux_sym_165 D x := by
    rw [← one_div, eq_of_derivation_lem_326 D one_ne_zero hx, Derivation.map_one_eq_zero]
    unfold aux_sym_165
    ring
  have h_step_29895 : w (aux_sym_165 D t) ≤ S := by
    rw [h_step_44133]
    exact Valuation.map_sub_le _ h_step_28842 h_step_47999
  have h_step_8241 : w (aux_sym_165 D (1 + t)) ≤ S := by
    have e : aux_sym_165 D (1 + t) = t * aux_sym_165 D t / (1 + t) := by
      unfold aux_sym_165
      rw [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
    rw [e, map_div₀, h_step_46854, div_one, map_mul]
    exact (mul_le_mul' wt h_step_29895).trans (one_mul S).le
  have h_step_34460 : w (aux_sym_4775 D δ x⁻¹ g) ≤ S := by
    have e : aux_sym_4775 D δ x⁻¹ g = (aux_sym_4775 D δ x⁻¹ g + aux_sym_4775 D δ x g) - aux_sym_4775 D δ x g := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((aux_sym_5865 x g hx hg).trans h_step_50293) (by rw [h_step_178]; exact sjx)
  have h_step_17541 : w (aux_sym_4775 D δ t g) ≤ S := by
    have e : aux_sym_4775 D δ t g = (aux_sym_4775 D δ (y * x⁻¹) g - aux_sym_4775 D δ y g - aux_sym_4775 D δ x⁻¹ g) +
        aux_sym_4775 D δ y g + aux_sym_4775 D δ x⁻¹ g := by
      rw [ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) h_step_34460
    · exact (aux_sym_6998 y x⁻¹ g hy (inv_ne_zero hx) hg).trans h_step_50293
    · rw [h_step_178]
      exact h_step_47051
  have h_step_48578 : w (aux_sym_4775 D δ (1 + t) g) ≤ S := by
    have e : (1 + t) * aux_sym_4775 D δ (1 + t) g =
        ((1 + t) * aux_sym_4775 D δ (1 + t) g - t * aux_sym_4775 D δ t g) + t * aux_sym_4775 D δ t g := by ring
    have h := congrArg w e
    rw [map_mul, h_step_46854, one_mul] at h
    rw [h]
    refine Valuation.map_add_le _ ((h_step_42492 t g aux_sym_9449 hg wt).trans h_step_50293) ?_
    rw [map_mul]
    exact (mul_le_mul' wt h_step_17541).trans (one_mul S).le
  have h_step_11798 : size D w δ x g ≤ S := max_le (by rw [h_step_178]; exact sjx) (max_le h_step_47999 h_step_50293)
  have h_step_3216 : size D w δ (1 + t) g ≤ S := max_le h_step_48578 (max_le h_step_8241 h_step_50293)
  have h_step_2696 : size D w δ y g ≤ S := max_le (by rw [h_step_178]; exact h_step_47051) (max_le h_step_28842 h_step_50293)
  have aux_sym_6185 : size D w δ x⁻¹ g ≤ S :=
    max_le h_step_34460 (max_le (by rw [oinv, Valuation.map_neg]; exact h_step_47999) h_step_50293)
  have h_step_5342 : size D w δ g x ≤ S := max_le sjx (max_le h_step_50293 h_step_47999)
  have aux_sym_4735 : w (aux_sym_198 D δ q g (x + y) - aux_sym_198 D δ q g x - aux_sym_198 D δ q g (1 + t)) ≤
      w 2 * S ^ 2 := by
    have h := L1 x g (1 + t) hx hg h1t
    rw [hxt, sym (x + y) g, sym x g, sym (1 + t) g] at h
    refine h.trans ?_
    gcongr
    exact max_le h_step_11798 h_step_3216
  have aux_sym_2947 : w ((1 + t) ^ 2 * aux_sym_198 D δ q g (1 + t) - t ^ 2 * aux_sym_198 D δ q g t -
      t * aux_sym_165 D g * (aux_sym_165 D y - aux_sym_165 D x - aux_sym_165 D g)) ≤ w 2 * S ^ 2 := by
    have h := aux_sym_1764 g t hg aux_sym_9449 wt h_step_46854
    rw [h_step_44133] at h
    refine h.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
    exact max_le (by rw [h_step_178]; exact h_step_48578) h_step_50293
  have aux_sym_3652 : w (aux_sym_198 D δ q g t - aux_sym_198 D δ q g y + aux_sym_198 D δ q g x) ≤ w 2 * S ^ 2 := by
    have e : aux_sym_198 D δ q g t - aux_sym_198 D δ q g y + aux_sym_198 D δ q g x =
        (aux_sym_198 D δ q (y * x⁻¹) g - aux_sym_198 D δ q y g - aux_sym_198 D δ q x⁻¹ g) +
        (aux_sym_198 D δ q x⁻¹ g + aux_sym_198 D δ q x g) := by
      rw [sym (y * x⁻¹) g, sym y g, sym x⁻¹ g, sym x g, ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ ((L1 y g x⁻¹ hy hg (inv_ne_zero hx)).trans ?_)
      ((h_step_13221 x g hx hg).trans ?_)
    · gcongr
      exact max_le h_step_2696 aux_sym_6185
    · gcongr
  have aux_sym_4384 : w (aux_sym_198 D δ q g x - aux_sym_165 D g * aux_sym_165 D x - aux_sym_165 D g ^ 2) ≤ S ^ 2 := by
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · exact (h_step_10533 g x hg hx).trans (by gcongr)
    · rw [map_mul, sq]
      exact mul_le_mul' h_step_50293 h_step_47999
    · rw [map_pow]
      gcongr
  have key : (x + y) ^ 2 * aux_sym_198 D δ q g (x + y) - x ^ 2 * aux_sym_198 D δ q g x -
      y ^ 2 * aux_sym_198 D δ q g y - x * y * aux_sym_165 D g * (aux_sym_165 D x + aux_sym_165 D y + aux_sym_165 D g) =
      (x + y) ^ 2 * (aux_sym_198 D δ q g (x + y) - aux_sym_198 D δ q g x - aux_sym_198 D δ q g (1 + t)) +
      x ^ 2 * ((1 + t) ^ 2 * aux_sym_198 D δ q g (1 + t) - t ^ 2 * aux_sym_198 D δ q g t -
        t * aux_sym_165 D g * (aux_sym_165 D y - aux_sym_165 D x - aux_sym_165 D g)) +
      y ^ 2 * (aux_sym_198 D δ q g t - aux_sym_198 D δ q g y + aux_sym_198 D δ q g x) +
      2 * x * y * (aux_sym_198 D δ q g x - aux_sym_165 D g * aux_sym_165 D x - aux_sym_165 D g ^ 2) := by
    linear_combination (aux_sym_198 D δ q g (1 + t) * (2 * x + x * t + y) -
      aux_sym_198 D δ q g t * (y + x * t) - x * aux_sym_165 D g * (aux_sym_165 D y - aux_sym_165 D x - aux_sym_165 D g)) * aux_sym_5826
  rw [key]
  have ac : ∀ a : Γ, w x ^ 2 * (w 2 * a) = w 2 * w x ^ 2 * a := fun a => by
    rw [mul_left_comm, mul_assoc]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow, hb, ← ac]
    exact mul_le_mul' le_rfl aux_sym_4735
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' le_rfl aux_sym_2947
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' (pow_le_pow_left' hyx 2) aux_sym_3652
  · rw [map_mul, map_mul, map_mul, sq (w x), ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hyx) aux_sym_4384


theorem aux_ne_zero_lem_771 : AuxNs263 → Val fun {_ F} _ _ _ D _ w δ q => ∀ g x y : F, g ≠ 0 → x ≠ 0 →
    y ≠ 0 → x + y ≠ 0 → w (x + y) = max (w x) (w y) →
    w ((x + y) ^ 2 * aux_sym_198 D δ q g (x + y) - x ^ 2 * aux_sym_198 D δ q g x - y ^ 2 * aux_sym_198 D δ q g y -
      x * y * aux_sym_165 D g * (aux_sym_165 D x + aux_sym_165 D y + aux_sym_165 D g)) ≤
      w 2 * w (x + y) ^ 2 * max (max (w (aux_sym_4775 D δ g x)) (w (aux_sym_4775 D δ g y)))
        (max (w (aux_sym_165 D g)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y)))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h_step_14473 hap hfr g x y hg hx hy hxy hb
  have h2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have L := hL K F D u hu w δ q h_step_14473 hap hfr
  obtain ⟨-, h_step_10533, -, h_step_13221⟩ := aux_ne_zero_lem_1148 hL K F D u hu w δ q h_step_14473 hap hfr
  obtain ⟨-, aux_sym_5865, -⟩ := ne_zero_of_valuation_derivation_lem_16 D w δ hap h2
  have L1 := fun a b c (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) => (L a b c ha hb hc).1
  have aux_sym_1764 := fun a b (ha : a ≠ 0) (hb : b ≠ 0) => (L a b a ha hb ha).2.2.2
  rcases le_total (w y) (w x) with hyx | hxy'
  · rw [hb, max_eq_left hyx]
    exact le_of_valuation_derivation_lem_205 D w δ q hap h2 L1 aux_sym_1764 h_step_10533 h_step_13221 aux_sym_5865 g x y hg hx hy hxy hyx
      (hb.trans (max_eq_left hyx))
  · have h := le_of_valuation_derivation_lem_205 D w δ q hap h2 L1 aux_sym_1764 h_step_10533 h_step_13221 aux_sym_5865 g y x hg hy hx
      (by rwa [add_comm]) hxy' (by rw [add_comm, hb, max_eq_right hxy'])
    rw [add_comm y x] at h
    rw [hb, max_eq_right hxy', max_comm (w (aux_sym_4775 D δ g x)), max_comm (w (aux_sym_165 D x))]
    refine le_of_eq_of_le ?_ h
    congr 1
    ring

theorem aux_ne_zero_lem_968 : AuxNs263 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y g : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → (g = x ∨ g = y) →
    w ((1 + (x + y)) ^ 2 * aux_sym_198 D δ q g (1 + (x + y)) - (x ^ 2 * aux_sym_198 D δ q g x +
      y ^ 2 * aux_sym_198 D δ q g y + x * y * aux_sym_165 D g * (aux_sym_165 D x + aux_sym_165 D y + aux_sym_165 D g)) -
      (x + y) * aux_sym_165 D g * (aux_sym_165 D (x + y) - aux_sym_165 D g)) ≤
      w 2 * max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y g hx hy hx1 hy1 hb hg
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  obtain ⟨aux_sym_989, -, hP1, -, -, -, -, h_step_49731, h_step_31582⟩ :=
    ne_zero_of_valuation_derivation_lem_34 D w δ hap h_step_15702 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, aux_sym_6294, -⟩ := ne_zero_of_valuation_derivation_lem_17 D w δ hap h_step_15702
  set M := max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) with h_step_20107
  have h_step_42628 : w (aux_sym_165 D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have h_step_9341 : w (aux_sym_165 D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have h_step_27819 : w (aux_sym_4775 D δ x y) ≤ M := le_max_left _ _
  have hg0 : g ≠ 0 := by rcases hg with rfl | rfl <;> assumption
  have h_step_56129 : w (aux_sym_165 D g) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have h_step_32812 : w (aux_sym_4775 D δ g (1 + (x + y))) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have hbw : w (x + y) ≤ 1 := hb ▸ max_le hx1.le hy1.le
  have hA := ((hL K F D u hu w δ q h2 hap hfr g (x + y) g hg0 aux_sym_989 hg0).2.2.2 hbw hP1).trans
    (show w 2 * max (w (aux_sym_4775 D δ g (1 + (x + y)))) (w (aux_sym_165 D g)) * w (aux_sym_165 D g) ≤ w 2 * M ^ 2 by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' le_rfl (max_le h_step_32812 h_step_56129)) h_step_56129)
  have hS : max (max (w (aux_sym_4775 D δ g x)) (w (aux_sym_4775 D δ g y)))
      (max (w (aux_sym_165 D g)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y)))) ≤ M := by
    refine max_le (max_le ?_ ?_) (max_le h_step_56129 (max_le h_step_42628 h_step_9341))
    · rcases hg with rfl | rfl
      · rw [aux_sym_6294, map_zero]; exact zero_le
      · rw [hanti, Valuation.map_neg]; exact h_step_27819
    · rcases hg with rfl | rfl
      · exact h_step_27819
      · rw [aux_sym_6294, map_zero]; exact zero_le
  have hB := (aux_ne_zero_lem_771 hL K F D u hu w δ q h2 hap hfr g x y hg0 hx hy aux_sym_989 hb).trans
    (show w 2 * w (x + y) ^ 2 * max (max (w (aux_sym_4775 D δ g x)) (w (aux_sym_4775 D δ g y)))
        (max (w (aux_sym_165 D g)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y)))) ^ 2 ≤ w 2 * M ^ 2 by
      calc _ ≤ w 2 * 1 * M ^ 2 := by
            gcongr
            exact pow_le_one' hbw 2
        _ = w 2 * M ^ 2 := by rw [mul_one])
  have e : (1 + (x + y)) ^ 2 * aux_sym_198 D δ q g (1 + (x + y)) - (x ^ 2 * aux_sym_198 D δ q g x +
      y ^ 2 * aux_sym_198 D δ q g y + x * y * aux_sym_165 D g * (aux_sym_165 D x + aux_sym_165 D y + aux_sym_165 D g)) -
      (x + y) * aux_sym_165 D g * (aux_sym_165 D (x + y) - aux_sym_165 D g) =
      ((1 + (x + y)) ^ 2 * aux_sym_198 D δ q g (1 + (x + y)) - (x + y) ^ 2 * aux_sym_198 D δ q g (x + y) -
        (x + y) * aux_sym_165 D g * (aux_sym_165 D (x + y) - aux_sym_165 D g)) +
      ((x + y) ^ 2 * aux_sym_198 D δ q g (x + y) - x ^ 2 * aux_sym_198 D δ q g x - y ^ 2 * aux_sym_198 D δ q g y -
        x * y * aux_sym_165 D g * (aux_sym_165 D x + aux_sym_165 D y + aux_sym_165 D g)) := by ring
  show w _ ≤ w 2 * M ^ 2
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hA hB)

theorem eq_of_derivation_lem_319 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    aux_sym_165 D (a / c) = aux_sym_165 D a - aux_sym_165 D c :=
  eq_of_derivation_lem_326 D ha hc

theorem eq_of_derivation_lem_560 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_298 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : aux_sym_165 D (1 / g) = -aux_sym_165 D g := by
  rw [eq_of_derivation_lem_319 D one_ne_zero hg]
  unfold aux_sym_165
  simp

theorem eq_of_derivation_lem_763 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : g * aux_sym_165 D g = D g := by
  unfold aux_sym_165
  field_simp

theorem aux_lem_13166 {F : Type} [Field F]
    (x y h_step_8300 h_step_55211 h_step_16214 h_step_2333 N aux_sym_5369 aux_sym_4354 h_step_1982 h_step_4510 h_step_51144 h_step_33419 h_step_26422 : F)
    (hP : 1 + (x + y) ≠ 0) (hs : x + y ≠ 0)
    (h_step_28783 : (1 + (x + y)) * h_step_16214 = x * h_step_8300 + y * h_step_55211) (aux_sym_10391 : (x + y) * h_step_2333 = x * h_step_8300 + y * h_step_55211)
    (hyx : h_step_26422 = N) :
    x * aux_sym_5369 / (-(1 + (x + y))) ^ 2 + h_step_55211 * (h_step_8300 - h_step_55211 + h_step_16214) / -(1 + (x + y)) -
      (x * aux_sym_4354 + (h_step_55211 - h_step_16214) * (h_step_8300 - h_step_55211 + -h_step_16214)) =
    -(2 * (h_step_55211 * (h_step_8300 - h_step_55211) * (1 + y) / (1 + (x + y)) ^ 2))
      - 2 * (x * (N * (x * y + x + y) - h_step_8300 ^ 2 * (x * y + 1) + h_step_8300 * h_step_55211 * (y + 2)
        - h_step_55211 ^ 2 * (x * y + y + 2)) / (1 + (x + y)) ^ 2)
      + x / (1 + (x + y)) ^ 2 * (aux_sym_5369 - (N + h_step_8300 ^ 2 + h_step_55211 ^ 2))
      - x * (aux_sym_4354 - (N - h_step_51144 - h_step_33419 + h_step_16214 ^ 2))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * h_step_51144 - (x ^ 2 * h_step_1982 + y ^ 2 * N
        + x * y * h_step_8300 * (h_step_8300 + h_step_55211 + h_step_8300)) - (x + y) * h_step_8300 * (h_step_2333 - h_step_8300))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * h_step_33419 - (x ^ 2 * h_step_26422 + y ^ 2 * h_step_4510
        + x * y * h_step_55211 * (h_step_8300 + h_step_55211 + h_step_55211)) - (x + y) * h_step_55211 * (h_step_2333 - h_step_55211))
      + x ^ 3 / (1 + (x + y)) ^ 2 * (h_step_1982 - h_step_8300 ^ 2)
      + x * y ^ 2 / (1 + (x + y)) ^ 2 * (h_step_4510 - h_step_55211 ^ 2) := by
  have e1 : h_step_16214 = (x * h_step_8300 + y * h_step_55211) / (1 + (x + y)) := by
    rw [eq_div_iff hP]; linear_combination h_step_28783
  have e2 : h_step_2333 = (x * h_step_8300 + y * h_step_55211) / (x + y) := by
    rw [eq_div_iff hs]; linear_combination aux_sym_10391
  subst hyx
  rw [e1, e2]
  have hn : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP
  field_simp
  ring

theorem aux_le_lem_5311 {a s e c m t : Γ} (ha : a ≤ s) (he : e ≤ c * m)
    (ht : c * (s * m) ≤ t) : a * e ≤ t :=
  calc a * e ≤ s * (c * m) := mul_le_mul' ha he
    _ = c * (s * m) := mul_left_comm _ _ _
    _ ≤ t := ht

theorem aux_ne_zero_lem_1073 : AuxNs263 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y r : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → 1 + x + y + r = 0 →
    w ((x * aux_sym_198 D δ q (-y) (-x) / r ^ 2 + aux_sym_165 D y * (aux_sym_165 D (x / y) + aux_sym_165 D r) / r) -
      (x * aux_sym_198 D δ q (-y / r) (-x / r) + aux_sym_165 D (y / r) * (aux_sym_165 D (x / y) + aux_sym_165 D (1 / r)))) ≤
      w 2 * max (w (aux_sym_165 D y) * w (aux_sym_165 D x - aux_sym_165 D y)) (w x * max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y r hx hy hx1 hy1 hb hr
  obtain ⟨hsym, hN, -, -⟩ := aux_ne_zero_lem_1148 hL K F D u hu w δ q h2 hap hfr
  have hD := aux_ne_zero_lem_1157 hL K F D u hu w δ q h2 hap hfr x y hx hy
  have hE := aux_ne_zero_lem_1117 hL K F D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have h_step_48548 := aux_ne_zero_lem_968 hL K F D u hu w δ q h2 hap hfr x y x hx hy hx1 hy1 hb (Or.inl rfl)
  have h_step_17485 := aux_ne_zero_lem_968 hL K F D u hu w δ q h2 hap hfr x y y hx hy hx1 hy1 hb (Or.inr rfl)
  have h_step_26865 := (hL K F D u hu w δ q h2 hap hfr x x x hx hx hx).2.2.1
  have h_step_16517 := (hL K F D u hu w δ q h2 hap hfr y y y hy hy hy).2.2.1
  have hNM : w (aux_sym_198 D δ q x y) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) ^ 2 :=
    hN x y hx hy
  set M := max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) with hM
  have hxy1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hP1 : w (1 + (x + y)) = 1 := Valuation.map_one_add_of_lt w hxy1
  have hP0 : 1 + (x + y) ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have hs0 : x + y ≠ 0 := fun h => by
    rw [h, map_zero] at hb
    exact hx ((Valuation.zero_iff w).1
      (le_antisymm ((le_max_left (w x) (w y)).trans hb.symm.le) zero_le))
  obtain rfl : r = -(1 + (x + y)) := by linear_combination hr
  have h_step_43576 : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP0
  rw [neg_div_neg_eq y, neg_div_neg_eq x, eq_of_derivation_lem_319 D hy h_step_43576,
    eq_of_derivation_lem_298 D h_step_43576, eq_of_derivation_lem_560, eq_of_derivation_lem_319 D hx hy]
  have h_step_28783 : (1 + (x + y)) * aux_sym_165 D (1 + (x + y)) = x * aux_sym_165 D x + y * aux_sym_165 D y := by
    rw [eq_of_derivation_lem_763 D hP0, eq_of_derivation_lem_763 D hx, eq_of_derivation_lem_763 D hy,
      map_add, map_add, Derivation.map_one_eq_zero, zero_add]
  have aux_sym_10391 : (x + y) * aux_sym_165 D (x + y) = x * aux_sym_165 D x + y * aux_sym_165 D y := by
    rw [eq_of_derivation_lem_763 D hs0, eq_of_derivation_lem_763 D hx, eq_of_derivation_lem_763 D hy,
      map_add]
  rw [aux_lem_13166 x y (aux_sym_165 D x) (aux_sym_165 D y) (aux_sym_165 D (1 + (x + y))) (aux_sym_165 D (x + y))
    (aux_sym_198 D δ q x y) (aux_sym_198 D δ q (-y) (-x))
    (aux_sym_198 D δ q (y / (1 + (x + y))) (x / (1 + (x + y)))) (aux_sym_198 D δ q x x) (aux_sym_198 D δ q y y)
    (aux_sym_198 D δ q x (1 + (x + y))) (aux_sym_198 D δ q y (1 + (x + y))) (aux_sym_198 D δ q y x)
    hP0 hs0 h_step_28783 aux_sym_10391 (hsym y x)]
  have hwx : w x ≤ 1 := hx1.le
  have hwy : w y ≤ 1 := hy1.le
  have aux_sym_5848 : w 2 ≤ 1 := h2.le
  have h_step_12583 : w (aux_sym_165 D x) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_29871 : w (aux_sym_165 D y) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_step_40482 : w ((1 + (x + y)) ^ 2) = 1 := by rw [Valuation.map_pow, hP1, one_pow]
  have hT : w 2 * (w x * M ^ 2) ≤
      w 2 * max (w (aux_sym_165 D y) * w (aux_sym_165 D x - aux_sym_165 D y)) (w x * M ^ 2) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have h_step_25047 : w (1 + y) ≤ 1 := w.map_add_le w.map_one.le hwy
  have hsq : ∀ a b : F, w a ≤ M → w b ≤ M → w (a * b) ≤ M ^ 2 := fun a b ha hb' => by
    rw [Valuation.map_mul, sq]; exact mul_le_mul' ha hb'
  have h_step_12763 : ∀ a : F, w a ≤ M → w (a ^ 2) ≤ M ^ 2 := fun a ha => by
    rw [sq]; exact hsq a a ha ha
  have hR : w (aux_sym_198 D δ q x y * (x * y + x + y) - aux_sym_165 D x ^ 2 * (x * y + 1) +
      aux_sym_165 D x * aux_sym_165 D y * (y + 2) - aux_sym_165 D y ^ 2 * (x * y + y + 2)) ≤ M ^ 2 := by
    have aux_sym_7635 : w (x * y) ≤ 1 := by rw [Valuation.map_mul]; exact mul_le_one' hwx hwy
    refine w.map_sub_le (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one hNM (w.map_add_le (w.map_add_le aux_sym_7635 hwx) hwy)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (h_step_12763 _ h_step_12583) (w.map_add_le aux_sym_7635 w.map_one.le)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hsq _ _ h_step_12583 h_step_29871) (w.map_add_le hwy aux_sym_5848)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (h_step_12763 _ h_step_29871) (w.map_add_le (w.map_add_le aux_sym_7635 hwy) aux_sym_5848)
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_div, h_step_40482, div_one, Valuation.map_mul,
      Valuation.map_mul]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' h_step_25047).trans (le_max_left _ _))
  · rw [Valuation.map_mul, Valuation.map_div, h_step_40482, div_one, Valuation.map_mul]
    exact le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hR)) hT
  · rw [Valuation.map_mul, Valuation.map_div, h_step_40482, div_one]
    exact aux_le_lem_5311 le_rfl hD hT
  · rw [Valuation.map_mul]
    exact aux_le_lem_5311 le_rfl hE hT
  · rw [Valuation.map_mul, Valuation.map_div, h_step_40482, div_one]
    exact aux_le_lem_5311 le_rfl h_step_48548 hT
  · rw [Valuation.map_mul, Valuation.map_div, h_step_40482, div_one]
    exact aux_le_lem_5311 le_rfl h_step_17485 hT
  · rw [Valuation.map_mul, Valuation.map_div, h_step_40482, div_one, Valuation.map_pow, pow_succ]
    exact aux_le_lem_5311 (mul_le_of_le_one_left' (pow_le_one' hwx 2))
      (h_step_26865.trans (mul_le_mul' le_rfl (pow_le_pow_left' h_step_12583 2))) hT
  · rw [Valuation.map_mul, Valuation.map_div, h_step_40482, div_one, Valuation.map_mul]
    exact aux_le_lem_5311 (mul_le_of_le_one_right' (by
        rw [Valuation.map_pow]; exact pow_le_one' hwy 2))
      (h_step_16517.trans (mul_le_mul' le_rfl (pow_le_pow_left' h_step_29871 2))) hT

theorem aux_ne_zero_lem_913 : Val fun D u w _ _ => aux_sym_6 D w u < aux_sym_2 D w u → ¬ aux_sym_7087 D w u →
    w (u 0) < aux_sym_4 w u → w (u 1) < aux_sym_4 w u → w (u 2) = aux_sym_4 w u → w (u 3) = aux_sym_4 w u →
    u 0 / u 3 ≠ 0 ∧ u 1 / u 3 ≠ 0 ∧ w (u 0 / u 3) < 1 ∧ w (u 1 / u 3) < 1 ∧
    w (u 0 / u 3 + u 1 / u 3) = max (w (u 0 / u 3)) (w (u 1 / u 3)) ∧
    1 + u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = 0 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_step_54981
  have h_step_19760 : u 3 ≠ 0 := hu.ne 3
  have h_step_26305 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h_step_19760
  have hd : ∀ a : F, w (a / u 3) = w a / w (u 3) := fun a => map_div₀ w a (u 3)
  have hlt : ∀ a : F, w a < w (u 3) → w (a / u 3) < 1 := fun a ha => by
    rw [hd, div_lt_one₀ (zero_lt_iff.2 h_step_26305)]
    exact ha
  have hmono : Monotone fun t : Γ => t / w (u 3) := fun s t hst => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_left hst _
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hmax : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    have h_step_27671 : w (u 0 + u 1) < w (u 3) := by
      rw [h_step_54981]
      exact lt_of_le_of_lt hle (max_lt h0 h1)
    have aux_sym_1561 : w (u 1) ≤ w (u 0 + u 1) := by
      by_contra hc
      exact hN ⟨hnn, lt_of_not_ge hc, h_step_27671⟩
    rcases lt_or_ge (w (u 1)) (w (u 0)) with hc | hc
    · rw [Valuation.map_add_eq_of_lt_left w hc, max_eq_left hc.le]
    · rw [max_eq_right hc]
      exact le_antisymm (hle.trans (max_eq_right hc).le) aux_sym_1561
  refine ⟨div_ne_zero (hu.ne 0) h_step_19760, div_ne_zero (hu.ne 1) h_step_19760, hlt _ (by rw [h_step_54981]; exact h0),
    hlt _ (by rw [h_step_54981]; exact h1), ?_, ?_⟩
  · rw [← add_div, hd, hd, hd, hmax]
    exact hmono.map_max
  · field_simp
    linear_combination hsum

theorem aux_lem_9019 {F : Type} [Field F] (a0 a2 a3 f1 f2 aux_sym_9003 aux_sym_6212 aux_sym_2337 aux_sym_4882 aux_sym_2799 : F)
    (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) :
    (a0 * f1 / a2 ^ 2 + aux_sym_9003 * (aux_sym_6212 + aux_sym_2337) / a2) - (a0 * f2 / a3 ^ 2 + aux_sym_4882 * (aux_sym_6212 + aux_sym_2799) / a3) =
      ((a0 / a3 * f1 / (a2 / a3) ^ 2 + aux_sym_9003 * (aux_sym_6212 + aux_sym_2337) / (a2 / a3)) -
        (a0 / a3 * f2 + aux_sym_4882 * (aux_sym_6212 + aux_sym_2799))) / a3 := by
  field_simp

theorem eq_of_valuation_lem_470 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (h23 : w (u 2) = w (u 3)) (H : F) :
    aux_sym_344 w u (H / u 3) = (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w H ^ 7) ^ 7 := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have e : (∏ i, u i) ^ 2 * (H / u 3) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * H ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hr : w (u 2 / u 3) = 1 := by
    rw [Valuation.map_div, h23]
    exact div_self ((Valuation.ne_zero_iff w).2 h3)
  unfold aux_sym_344
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hr, one_pow, mul_one]

theorem aux_le_lem_2683 : Val fun D u w δ q => w (u 2) = aux_sym_4 w u → w (u 3) = aux_sym_4 w u → ∀ W : Γ,
    w ((u 0 / u 3 * aux_sym_198 D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) / (u 2 / u 3) ^ 2 +
        aux_sym_165 D (u 1 / u 3) * (aux_sym_165 D (u 0 / u 3 / (u 1 / u 3)) + aux_sym_165 D (u 2 / u 3)) / (u 2 / u 3)) -
      (u 0 / u 3 * aux_sym_198 D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) +
        aux_sym_165 D (u 1 / u 3 / (u 2 / u 3)) * (aux_sym_165 D (u 0 / u 3 / (u 1 / u 3)) + aux_sym_165 D (1 / (u 2 / u 3))))) ≤
      w 2 * W →
    aux_sym_344 w u ((u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * aux_sym_260 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + aux_sym_165 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        aux_sym_9676 D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
      w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ h_step_4884 h_step_11331 W hW
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have a0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := rfl
  have a1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := rfl
  have a2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := rfl
  have a3 : (u ∘ Equiv.swap 2 3) 3 = u 2 := rfl
  have e1 : aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) = aux_sym_198 D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) := by
    show aux_sym_198 D δ q (-u 1 / u 3) (-u 0 / u 3) = _
    rw [neg_div, neg_div]
  have e2 : aux_sym_9676 D u = aux_sym_165 D (u 0 / u 3 / (u 1 / u 3)) + aux_sym_165 D (u 2 / u 3) := by
    show aux_sym_165 D (u 0 / u 1) + aux_sym_165 D (u 2 / u 3) = _
    congr 2
    field_simp
  have aux_sym_7858 : aux_sym_260 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      aux_sym_198 D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) := by
    show aux_sym_198 D δ q (-u 1 / u 2) (-u 0 / u 2) = _
    congr 1 <;> field_simp
  have aux_sym_755 : aux_sym_165 D (u 1 / u 2) = aux_sym_165 D (u 1 / u 3 / (u 2 / u 3)) := by
    congr 1
    field_simp
  have aux_sym_6595 : aux_sym_9676 D (u ∘ Equiv.swap 2 3) =
      aux_sym_165 D (u 0 / u 3 / (u 1 / u 3)) + aux_sym_165 D (1 / (u 2 / u 3)) := by
    show aux_sym_165 D (u 0 / u 1) + aux_sym_165 D (u 3 / u 2) = _
    congr 2 <;> field_simp
  rw [a0, a1, a2, a3, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_lem_9019 _ _ _ _ _ _ _ _ _ _ h2 h3,
    eq_of_valuation_lem_470 w u hu.ne (h_step_4884.trans h_step_11331.symm)]
  calc (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w _ ^ 7) ^ 7
      ≤ (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * (w 2 * W) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hW 7)) 7
    _ = w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
        rw [mul_pow (w 2) W 7, mul_left_comm _ (w 2 ^ 7),
          mul_pow (w 2 ^ 7), ← pow_mul]

theorem aux_le_lem_9169 (X Y aux_sym_6554 h_step_26327 h_step_33283 J h_step_1870 aux_sym_2 nn s aux_sym_6248 : Γ) (hX : X ≤ 1) (h_step_28320 : Y ≤ s)
    (hXs : X ≤ s) (h13 : Y * h_step_26327 ^ 7 ≤ aux_sym_2) (h_step_12017 : X * aux_sym_6554 ^ 7 ≤ aux_sym_2)
    (aux_sym_3145 : X * Y * h_step_33283 ^ 7 ≤ nn)
    (hjs : X * Y * J ^ 7 ≤ aux_sym_6248) (aux_sym_5952 : h_step_1870 ≤ max J (max aux_sym_6554 h_step_26327)) :
    X * Y ^ 2 * max (h_step_26327 * h_step_33283) (X * max h_step_1870 (max aux_sym_6554 h_step_26327) ^ 2) ^ 7 ≤
      max (aux_sym_2 * nn) (max ((s * aux_sym_2) ^ 2) (aux_sym_6248 ^ 2)) := by
  have hM : max h_step_1870 (max aux_sym_6554 h_step_26327) ≤ max J (max aux_sym_6554 h_step_26327) := max_le aux_sym_5952 (le_max_right _ _)
  rcases le_total (h_step_26327 * h_step_33283) (X * max h_step_1870 (max aux_sym_6554 h_step_26327) ^ 2) with h | h
  · rw [max_eq_right h]
    refine (mul_le_mul' le_rfl
      (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hM 2)) 7)).trans ?_
    rcases max_choice J (max aux_sym_6554 h_step_26327) with e | e <;> rw [e]
    · calc X * Y ^ 2 * (X * J ^ 2) ^ 7 = (X * Y * J ^ 7) ^ 2 * X ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ aux_sym_6248 ^ 2 * 1 := mul_le_mul' (pow_le_pow_left' hjs 2) (pow_le_one' hX 6)
        _ ≤ _ := by rw [mul_one]; exact le_max_of_le_right (le_max_right _ _)
    · have aux_sym_4074 : aux_sym_2 ^ 2 * (1 * s ^ 2) ≤ max (aux_sym_2 * nn) (max ((s * aux_sym_2) ^ 2) (aux_sym_6248 ^ 2)) := by
        rw [one_mul, mul_pow, mul_comm]; exact le_max_of_le_right (le_max_left _ _)
      rcases max_choice aux_sym_6554 h_step_26327 with e' | e' <;> rw [e']
      · calc X * Y ^ 2 * (X * aux_sym_6554 ^ 2) ^ 7 = (X * aux_sym_6554 ^ 7) ^ 2 * (X ^ 6 * Y ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ aux_sym_2 ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' h_step_12017 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' h_step_28320 2))
          _ ≤ _ := aux_sym_4074
      · calc X * Y ^ 2 * (X * h_step_26327 ^ 2) ^ 7 = (Y * h_step_26327 ^ 7) ^ 2 * (X ^ 6 * X ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ aux_sym_2 ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' h13 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' hXs 2))
          _ ≤ _ := aux_sym_4074
  · rw [max_eq_left h]
    calc X * Y ^ 2 * (h_step_26327 * h_step_33283) ^ 7 = (Y * h_step_26327 ^ 7) * (X * Y * h_step_33283 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ aux_sym_2 * nn := mul_le_mul' h13 aux_sym_3145
      _ ≤ _ := le_max_left _ _

theorem aux_le_lem_747 : Val fun D u w δ _ => aux_sym_6 D w u < aux_sym_2 D w u → ¬ aux_sym_7087 D w u →
    w (u 0) < aux_sym_4 w u → w (u 1) < aux_sym_4 w u → w (u 2) = aux_sym_4 w u → w (u 3) = aux_sym_4 w u →
    (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 *
      max (w (aux_sym_165 D (u 1 / u 3)) * w (aux_sym_165 D (u 0 / u 3) - aux_sym_165 D (u 1 / u 3)))
        (w (u 0 / u 3) * max (w (aux_sym_4775 D δ (u 0 / u 3) (u 1 / u 3))) (max (w (aux_sym_165 D (u 0 / u 3))) (w (aux_sym_165 D (u 1 / u 3)))) ^ 2) ^ 7) ^ 7 ≤
      aux_sym_5278 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_step_54981
  obtain ⟨hx, hy, hx1, hy1, hb, -⟩ :=
    aux_ne_zero_lem_913 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_step_54981
  have aux_sym_8036 := hu.ne
  have hu0 := aux_sym_8036 0
  have hu1 := aux_sym_8036 1
  have hu3 := aux_sym_8036 3
  have hA : aux_sym_4 w u ≠ 0 := by rw [← h_step_54981]; exact (Valuation.ne_zero_iff w).2 (aux_sym_8036 3)
  have h_step_15702 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have aux_sym_3308 : ∀ (a : F) (n : ℕ), w a / aux_sym_4 w u ^ n = w (a / u 3 ^ n) := fun a n => by
    rw [map_div₀, map_pow, h_step_54981]
  have h_step_11777 : pp D w u 1 3 = w (u 1 / u 3) * w (aux_sym_165 D (u 1 / u 3)) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [aux_sym_3308, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have aux_sym_1061 : pp D w u 0 3 = w (u 0 / u 3) * w (aux_sym_165 D (u 0 / u 3)) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [aux_sym_3308, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have aux_sym_5086 : aux_sym_165 D (u 0 / u 1) = aux_sym_165 D (u 0 / u 3) - aux_sym_165 D (u 1 / u 3) := by
    rw [eq_of_derivation_lem_326 D (aux_sym_8036 0) (aux_sym_8036 1), eq_of_derivation_lem_326 D (aux_sym_8036 0) (aux_sym_8036 3),
      eq_of_derivation_lem_326 D (aux_sym_8036 1) (aux_sym_8036 3)]
    ring
  have aux_sym_3078 : pp D w u 0 1 =
      w (u 0 / u 3) * w (u 1 / u 3) * w (aux_sym_165 D (u 0 / u 3) - aux_sym_165 D (u 1 / u 3)) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [aux_sym_5086, aux_sym_3308, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    field_simp
  have hep : ∀ i j, pp D w u i j ≤ aux_sym_2 D w u := fun i j => by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have h_step_1098 : pp D w u 0 1 ≤ aux_sym_6 D w u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    exact le_max_left _ _
  have hs : w (u 0 + u 1) / aux_sym_4 w u = w (u 0 / u 3 + u 1 / u 3) := by
    rw [← add_div, map_div₀, h_step_54981]
  have aux_sym_9897 : aux_sym_43 w u = w (u 0 / u 3 + u 1 / u 3) := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [h2', h_step_54981, max_self, min_eq_left (max_lt h0 h1).le, hb, map_div₀, map_div₀, h_step_54981]
    rcases le_total (w (u 0)) (w (u 1)) with h | h
    · rw [max_eq_right h, max_eq_right (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
    · rw [max_eq_left h, max_eq_left (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
  have hs0 : w (u 0 / u 3 + u 1 / u 3) ≠ 0 := by
    refine (Valuation.ne_zero_iff w).2 ?_
    rw [← add_div]
    exact div_ne_zero (hu.off 0 1 (by decide)) (aux_sym_8036 3)
  have aux_sym_5952 : w (aux_sym_4775 D δ (u 0 / u 3) (u 1 / u 3)) ≤ max (w (aux_sym_4775 D δ (1 / (u 1 / u 3))
      (u 0 / u 3 / (u 1 / u 3)))) (max (w (aux_sym_165 D (u 0 / u 3))) (w (aux_sym_165 D (u 1 / u 3)))) := by
    obtain ⟨-, -, h_step_32148⟩ := ne_zero_of_valuation_derivation_lem_16 D w δ hap h_step_15702
    have h3 := h_step_32148 _ _ hx hy
    have e : aux_sym_4775 D δ (u 0 / u 3) (u 1 / u 3) = (aux_sym_4775 D δ (u 0 / u 3) (u 1 / u 3) -
        aux_sym_4775 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) +
        aux_sym_4775 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (h3.trans (le_max_right _ _)) (le_max_left _ _))
  have hjs : aux_sym_6248 D w δ u = w (u 0 / u 3) * w (u 1 / u 3) *
      w (aux_sym_4775 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    rw [if_neg hN, if_neg (ne_of_lt h0)]
    unfold aux_sym_5167.aux_sym_6426.aux_sym_7353
    have hac : aux_sym_5167.AuxNs3564.aux_sym_648 u =
        u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      funext i
      fin_cases i <;> rfl
    have hnA : aux_sym_4 w (aux_sym_5167.AuxNs3564.aux_sym_648 u) = aux_sym_4 w u := by rw [hac, aux_sym_7268]
    have aux_sym_8200 : (∏ i, aux_sym_5167.AuxNs3564.aux_sym_648 u i) = u 0 * u 1 * u 2 * u 3 := by
      rw [Fin.prod_univ_four]
      show u 2 * u 3 * u 0 * u 1 = _
      ring
    have a1 : aux_sym_5167.AuxNs3564.aux_sym_648 u 1 = u 3 := rfl
    have a2 : aux_sym_5167.AuxNs3564.aux_sym_648 u 2 = u 0 := rfl
    have a3 : aux_sym_5167.AuxNs3564.aux_sym_648 u 3 = u 1 := rfl
    have h_step_32287 : u 3 / u 1 = 1 / (u 1 / u 3) := by field_simp
    have h_step_39727 : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
    have key : ∀ j : F, u 0 * u 1 * u 2 * u 3 * j ^ 7 / u 3 ^ 4 =
        u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * j ^ 7 := fun j => by field_simp
    have h_step_45294 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2', h_step_54981, div_self hA]
    rw [hnA, aux_sym_8200, a1, a2, a3, h_step_32287, h_step_39727, aux_sym_3308, key, map_mul, map_mul, map_mul, map_pow, h_step_45294,
      mul_one]
  have h_step_20283 := aux_le_lem_9169 (w (u 0 / u 3)) (w (u 1 / u 3)) (w (aux_sym_165 D (u 0 / u 3)))
    (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 0 / u 3) - aux_sym_165 D (u 1 / u 3)))
    (w (aux_sym_4775 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))))
    (w (aux_sym_4775 D δ (u 0 / u 3) (u 1 / u 3))) (aux_sym_2 D w u) (aux_sym_6 D w u) (w (u 0 / u 3 + u 1 / u 3))
    (aux_sym_6248 D w δ u) hx1.le (by rw [hb]; exact le_max_right _ _) (by rw [hb]; exact le_max_left _ _)
    (by rw [← h_step_11777]; exact hep 1 3) (by rw [← aux_sym_1061]; exact hep 0 3)
    (by rw [← aux_sym_3078]; exact h_step_1098) hjs.symm.le aux_sym_5952
  refine (pow_le_pow_left' h_step_20283 7).trans ?_
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
  rw [hs, aux_sym_9897]
  have e2 : w (u 0 / u 3 + u 1 / u 3) ^ 7 * aux_sym_2 D w u ^ 2 / w (u 0 / u 3 + u 1 / u 3) ^ 5 =
      (w (u 0 / u 3 + u 1 / u 3) * aux_sym_2 D w u) ^ 2 := by
    rw [show w (u 0 / u 3 + u 1 / u 3) ^ 7 = w (u 0 / u 3 + u 1 / u 3) ^ 5 *
      w (u 0 / u 3 + u 1 / u 3) ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 hs0), mul_pow]
  rw [e2]
  rcases max_choice (aux_sym_2 D w u * aux_sym_6 D w u)
      (max ((w (u 0 / u 3 + u 1 / u 3) * aux_sym_2 D w u) ^ 2) (aux_sym_6248 D w δ u ^ 2)) with e | e <;> rw [e]
  · exact le_max_of_le_left (le_max_left _ _)
  · rcases max_choice ((w (u 0 / u 3 + u 1 / u 3) * aux_sym_2 D w u) ^ 2) (aux_sym_6248 D w δ u ^ 2)
      with e' | e' <;> rw [e']
    · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)

end AuxNs5450

theorem aux_le_lem_8990 : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => aux_sym_6 D w u < aux_sym_2 D w u →
    ¬ aux_sym_7087 D w u → w (u 0) < aux_sym_4 w u → w (u 1) < aux_sym_4 w u → w (u 2) = aux_sym_4 w u →
    w (u 3) = aux_sym_4 w u →
    aux_sym_344 w u ((u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * aux_sym_260 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + aux_sym_165 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        aux_sym_9676 D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤ w 2 ^ 49 * aux_sym_5278 D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_step_54981
  obtain ⟨hx, hy, hx1, hy1, hb, hr⟩ :=
    AuxNs5450.aux_ne_zero_lem_913 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_step_54981
  have hH := AuxNs5450.aux_ne_zero_lem_1073 hA.2.1 K F D u hu w δ q h2 hap hfr _ _ _ hx hy hx1 hy1 hb hr
  refine (AuxNs5450.aux_le_lem_2683 K F D u hu w δ q h2 hap hfr h2' h_step_54981 _ hH).trans ?_
  exact mul_le_mul' le_rfl
    (AuxNs5450.aux_le_lem_747 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_step_54981)

theorem AuxNs5450 : aux_sym_9507 → auxDef_180 → Val fun D u w δ q => ∀ i, aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_2 D w u →
    (∀ j, ¬ aux_sym_7087 D w (aux_sym_7863 j u)) → w (u 0) < aux_sym_4 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → auxDef_4460 D w δ q u E → auxDef_4460 D w δ q (u ∘ σ) E' →
      aux_sym_344 w u (E - E') ≤ w 2 ^ 49 * aux_sym_5278 D w δ (aux_sym_7863 i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE h_step_42058
  have hle := aux_sym_896 w u
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h_step_51736, -⟩ | ⟨-, h2', h_step_54981, rfl⟩⟩
  · exact absurd (by rw [aux_eq_lem_15778]; exact hN) (hnn 0)
  · exact absurd h_step_51736 (ne_of_lt h0)
  have hsum : ∀ k, w (u k) = aux_sym_4 w u → w (u 0 + u k) = aux_sym_4 w u := fun k hk => by
    rw [Valuation.map_add_eq_of_lt_right w (by rw [hk]; exact h0), hk]
  have t0 : ∀ j : Fin 3, aux_sym_7863 j u 0 = u 0 := fun j => by
    simp only [aux_sym_7863, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm]
  have t1 : ∀ j : Fin 3, aux_sym_7863 j u 1 = u j.succ := fun j => by simp [aux_sym_7863]
  have aux_sym_8437 : w (aux_sym_7863 i u 0 + aux_sym_7863 i u 1) ≠ aux_sym_4 w u := fun hj => by
    have aux_sym_6589 : aux_sym_9970 D (aux_sym_7863 i u) := aux_lem_9629 D u hu _
    have hn : aux_sym_4 w (aux_sym_7863 i u) = aux_sym_4 w u := aux_sym_7268 w u _
    have h' := le_of_valuation_derivation_lem_352 D w (aux_sym_7863 i u) aux_sym_6589 (hj.trans hn.symm)
    have he : aux_sym_2 D w (aux_sym_7863 i u) = aux_sym_2 D w u := eq_of_valuation_derivation_lem_301 D w u _
    rw [he] at h'
    exact absurd hi (not_lt.2 h')
  have aux_sym_8999 : i = 0 := by
    by_contra aux_sym_8036
    apply aux_sym_8437
    rw [t0, t1]
    apply hsum
    fin_cases i
    · exact absurd rfl aux_sym_8036
    · simpa using h2'
    · simpa using h_step_54981
  subst aux_sym_8999
  rw [aux_eq_lem_15778] at hi ⊢
  have h1 : w (u 1) < aux_sym_4 w u := by
    refine lt_of_le_of_ne (hle 1) fun h1 => aux_sym_8437 ?_
    rw [t0, t1]
    exact hsum _ h1
  have h_step_3933 : ¬ aux_sym_7087 D w u := by simpa [aux_eq_lem_15778] using hnn 0
  rcases aux_sym_6217 σ hσ with rfl | rfl | ⟨hs1, h_step_13929⟩
  · rcases h_step_42058 with ⟨hN', -⟩ | ⟨-, ⟨h_step_51736, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exact absurd (by simpa using hN') h_step_3933
    · exact absurd (by simpa [aux_sym_7268] using h_step_51736) (ne_of_lt h0)
    · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, aux_lem_1131]
      exact zero_le
  · rcases h_step_42058 with ⟨hN', -⟩ | ⟨-, ⟨h_step_51736, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exfalso
      apply h_step_3933
      refine ⟨hi, ?_, ?_⟩
      · simpa [Equiv.swap_apply_def] using hN'.2.1
      · exact (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt h0 h1)).trans_eq h_step_54981.symm
    · exfalso
      have e0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by simp [Equiv.swap_apply_def]
      rw [e0, aux_sym_7268] at h_step_51736
      exact ne_of_lt h0 h_step_51736
    · exact aux_le_lem_8990 hA hS K F D u hu w δ q h2 hap hfr hi h_step_3933 h0 h1 h2' h_step_54981
  · have hσ1 : w (u (σ 1)) = aux_sym_4 w u := by
      rcases hs1 with h | h <;> rw [h]
      exacts [h2', h_step_54981]
    exfalso
    rcases h_step_42058 with ⟨hN', -⟩ | ⟨-, ⟨h_step_51736, -⟩ | ⟨-, h_step_8682, h_step_13938, -⟩⟩
    · have h' := hN'.2.1
      simp only [Function.comp_apply, hσ] at h'
      rw [hsum _ hσ1, hσ1] at h'
      exact lt_irrefl _ h'
    · simp only [Function.comp_apply, hσ, aux_sym_7268] at h_step_51736
      exact ne_of_lt h0 h_step_51736
    · rw [aux_sym_7268] at h_step_8682 h_step_13938
      simp only [Function.comp_apply] at h_step_8682 h_step_13938
      rcases h_step_13929 with h | h
      · rw [h] at h_step_8682
        exact ne_of_lt h1 h_step_8682
      · rw [h] at h_step_13938
        exact ne_of_lt h1 h_step_13938

end aux_sym_10009

theorem aux_sym_10009 : auxDef_6213 := by
  refine aux_sym_10009.aux_lem_15581 ?_
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr E hE
  have hsup : ∀ k, aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k) ≤
      Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k) := fun k =>
    Finset.le_sup (f := fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)
  have h_step_33938 : aux_sym_7353 D w δ u ≤ Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k) := by
    simpa using hsup 0
  have h_step_46842 : aux_sym_7087 D w u → aux_sym_5734 D w δ u = aux_sym_5278 D w δ u := fun hN =>
    (hS K F D u hu w δ q h2 hap hfr).2.2 hN.1
  refine ⟨?_, ?_⟩
  · by_cases hz : auxDef_5698 D w u
    · rcases hE with ⟨hN, rfl⟩ | ⟨hnn, ⟨h0, rfl⟩ | ⟨h0, h2', h_step_54981, rfl⟩⟩
      · rw [h_step_46842 hN, aux_sym_10009.aux_eq_lem_1510 K F D u hu δ q]
        exact aux_sym_10009.aux_le_lem_1610 hA hS K F D u hu w δ q h2 hap hfr hN
      · obtain ⟨i, hi⟩ := hz
        rw [aux_sym_10009.eq_of_valuation_derivation_lem_240 hS D u hu w δ q h2 hap hfr i hi]
        exact aux_sym_10009.aux_le_lem_8193 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0
      · obtain ⟨i, hi⟩ := hz
        rw [aux_sym_10009.eq_of_valuation_derivation_lem_240 hS D u hu w δ q h2 hap hfr i hi]
        exact aux_sym_10009.aux_le_lem_2488 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 h2' h_step_54981
    · rw [aux_sym_5167.aux_sym_6426.aux_sym_5734, dif_neg hz]
      rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h0, rfl⟩ | ⟨-, h2', h_step_54981, rfl⟩⟩
      · exact absurd (aux_sym_10009.of_valuation_derivation_lem_78 D w u hN) hz
      · exact (aux_sym_10009.aux_le_lem_680 K F D u hu w δ q h2 hap hfr h0).trans
          (pow_le_pow_left' (max_le_max le_rfl h_step_33938) 14)
      · exact (aux_sym_10009.aux_le_lem_5489 K F D u hu w δ q h2 hap hfr h2' h_step_54981).trans
          (pow_le_pow_left' (max_le_max le_rfl (hsup 2)) 14)
  · intro σ E' hσ h_step_42058
    by_cases hz : auxDef_5698 D w u
    · by_cases hN : aux_sym_7087 D w u
      · have h_step_12015 : E = aux_sym_1012 D δ q u / u 0 := by
          rcases hE with ⟨-, h⟩ | ⟨hnn, -⟩
          · exact h
          · exact absurd (by rw [aux_sym_10009.aux_eq_lem_15778]; exact hN) (hnn 0)
        subst h_step_12015
        obtain ⟨aux_sym_4939, aux_sym_7803⟩ := aux_sym_10009.aux_eq_zero_lem_748 K F D u hu w δ q h2 hap hfr hN σ hσ
        rcases h_step_42058 with ⟨hN', rfl⟩ | ⟨hnn', -⟩
        · rcases aux_sym_4939 hN' with rfl | rfl
          · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, aux_sym_10009.aux_lem_1131]
            exact zero_le
          · rw [h_step_46842 hN]
            have h0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by
              simp [Equiv.swap_apply_of_ne_of_ne]
            rw [h0]
            exact aux_sym_10009.AuxNs1825 hA hS K F D u hu w δ q h2 hap hfr hN
        · obtain ⟨j, hj⟩ := aux_sym_7803
          exact absurd hj (hnn' j)
      · rcases hE with ⟨hN', -⟩ | ⟨hnn, h_step_4308⟩
        · exact absurd hN' hN
        · obtain ⟨i, hi⟩ := hz
          rw [aux_sym_10009.eq_of_valuation_derivation_lem_240 hS D u hu w δ q h2 hap hfr i hi]
          rcases eq_or_lt_of_le (aux_sym_10009.aux_sym_896 w u 0) with h0 | h0
          · exact aux_sym_10009.aux_eq_zero_lem_1663 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, h_step_4308⟩) h_step_42058
          · exact aux_sym_10009.AuxNs5450 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, h_step_4308⟩) h_step_42058
    · rw [aux_sym_5167.aux_sym_6426.aux_sym_5734, dif_neg hz]
      rcases eq_or_lt_of_le (aux_sym_10009.aux_sym_896 w u 0) with h0 | h0
      · exact aux_sym_10009.finset_eq_zero_lem_9 hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_step_42058
      · exact aux_sym_10009.AuxNs4831 hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_step_42058

end aux_sym_5167.aux_sym_6426
