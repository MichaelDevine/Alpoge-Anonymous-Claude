import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs3521

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_lem_581 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem aux_eq_lem_14351 (x : ℝ) (k : ℤ) : aux_sym_6360 (mk x k) = x := by
  simp [aux_sym_6360, mk]

theorem aux_lem_11150 (x : ℝ) (k : ℤ) : aux_sym_9748 (mk x k) = -k := by
  simp [aux_sym_9748, mk]

theorem aux_eq_lem_3309 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem aux_lem_19054 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem aux_eq_lem_117 : (1 : Γ) = mk 0 0 := rfl

theorem aux_eq_zero_lem_1043 : aux_sym_6360 (1 : Γ) = 0 := by rw [aux_eq_lem_117, aux_eq_lem_14351]

theorem aux_lem_10854 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3309 a ha
  obtain ⟨y, j, rfl⟩ := aux_eq_lem_3309 b hb
  rw [aux_lem_581]; simp only [aux_eq_lem_14351]

theorem aux_lem_27474 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_eq_zero_lem_1043]
  | succ n ih => rw [pow_succ, aux_lem_10854 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem aux_le_lem_7508 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3309 a ha
  obtain ⟨y, j, rfl⟩ := aux_eq_lem_3309 b hb
  rw [aux_lem_19054] at h; simp only [aux_eq_lem_14351]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem aux_le_lem_7431 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : aux_sym_6360 a = aux_sym_6360 b) :
    aux_sym_9748 b ≤ aux_sym_9748 a := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3309 a ha
  obtain ⟨y, j, rfl⟩ := aux_eq_lem_3309 b hb
  rw [aux_lem_19054] at h; simp only [aux_eq_lem_14351, aux_lem_11150] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem aux_lt_lem_1332 {a b : Γ} (hb : b ≠ 0) (h : aux_sym_6360 a < aux_sym_6360 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3309 a ha
  obtain ⟨y, j, rfl⟩ := aux_eq_lem_3309 b hb
  simp only [aux_eq_lem_14351] at h
  refine not_le.mp fun h' => ?_
  rw [aux_lem_19054] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem aux_lt_lem_1086 {a : Γ} (ha : a ≠ 0) (h : a < 1) (aux_sym_1338 : aux_sym_9748 a = 0) : aux_sym_6360 a < 0 := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3309 a ha
  simp only [aux_eq_lem_14351]; simp only [aux_lem_11150] at aux_sym_1338
  have hk : k = 0 := by omega
  subst hk
  rw [aux_eq_lem_117] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [aux_lem_19054] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem aux_lem_9629 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_9970 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem lt_of_derivation_lem_130 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) : S.aux_sym_6643 2 < 1 ∧ aux_sym_6360 (S.aux_sym_6643 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have aux_sym_8036 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, aux_lt_lem_1086 ((Valuation.ne_zero_iff _).mpr aux_sym_8036) h0 (S.aux_sym_4058 2)⟩

theorem aux_lt_lem_393 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply aux_lt_lem_1332 one_ne_zero
  rw [S.size, aux_eq_zero_lem_1043]; exact (lt_of_derivation_lem_130 S).2

end AuxNs3521

theorem AuxNs3521 : auxDef_10346 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 h_step_55963 h_step_16022
  obtain ⟨_, h_step_34248, h_step_35790, h_step_37770, h_step_17670, _⟩ := hL
  simp only [AuxNs1402, not_forall, not_lt, exists_prop] at h_step_16022
  obtain ⟨h_step_6593, E, hE, hRE⟩ := h_step_16022
  have aux_sym_6589 : aux_sym_9970 D (u ∘ h_step_6593) := AuxNs3521.aux_lem_9629 hu h_step_6593
  obtain ⟨h0, aux_sym_7560⟩ := AuxNs3521.lt_of_derivation_lem_130 S
  have h_step_13458 := h_step_34248 K F D u hu S.aux_sym_6643 S.δ0 q0 h0 S.aux_sym_1668 hF0
  have h_step_34140 := ((h_step_37770 K F D (u ∘ h_step_6593) aux_sym_6589 S.aux_sym_6643 S.δ0 q0 h0 S.aux_sym_1668 hF0).2 E hE).1
  have h_step_37551 : aux_sym_5734 D S.aux_sym_6643 S.δ0 (u ∘ h_step_6593) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := h_step_13458.2.1 h_step_6593
  have h_step_12015 : aux_sym_344 S.aux_sym_6643 (u ∘ h_step_6593) E = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := le_antisymm (h_step_37551 ▸ h_step_34140) hRE
  have h_step_12408 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u ≠ 0 := h_step_13458.1
  have hy0 : S.aux_sym_6643 ((∏ i, (u ∘ h_step_6593) i) ^ 2 * E ^ 7 / (u ∘ h_step_6593) 0) ^ 7 = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := h_step_12015
  have hy : (∏ i, (u ∘ h_step_6593) i) ^ 2 * E ^ 7 / (u ∘ h_step_6593) 0 ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hy0; exact h_step_12408 hy0.symm
  have h_step_4308 : E ≠ 0 := by rintro rfl; simp at hy
  unfold Sub
  refine ⟨fun d => aux_sym_9748 (S.w d (((∏ i, (u ∘ h_step_6593) i) ^ 2 * E ^ 7 / (u ∘ h_step_6593) 0) ^ 7)),
    S.fin _, fun d => ?_, (S.sum _).le⟩
  unfold AuxNs336
  have hd := AuxNs3521.aux_lt_lem_393 S d
  have hSd := h_step_34248 K F D u hu (S.w d) (S.δ d) (q d) hd (S.ap d) (h_step_55963 d)
  obtain ⟨σ', E', hσ', h_step_42058⟩ :=
    (h_step_37770 K F D (u ∘ h_step_6593) aux_sym_6589 (S.w d) (S.δ d) (q d) hd (S.ap d) (h_step_55963 d)).1 0
  have hN' := ((h_step_37770 K F D ((u ∘ h_step_6593) ∘ σ') (AuxNs3521.aux_lem_9629 aux_sym_6589 σ') (S.w d) (S.δ d)
    (q d) hd (S.ap d) (h_step_55963 d)).2 E' h_step_42058).1
  have h_step_29834 : aux_sym_5734 D (S.w d) (S.δ d) ((u ∘ h_step_6593) ∘ σ') = aux_sym_5734 D (S.w d) (S.δ d) u := by
    have := hSd.2.1 (h_step_6593 * σ')
    rwa [Equiv.Perm.coe_mul, ← Function.comp_assoc] at this
  have h_step_46096 := h_step_17670 K F D (u ∘ h_step_6593) aux_sym_6589 S q0 q hB hF0 h_step_55963 d σ' E E' hσ' hE h_step_42058
  rw [h_step_37551, ← h_step_12015] at h_step_46096
  simp only [aux_sym_344, mul_div_right_comm _ (_ ^ 7), map_mul, map_pow] at h_step_46096
  have h_step_5862 : S.w d E' = S.w d E := by
    rcases eq_or_ne (E - E') 0 with h | h
    · rw [sub_eq_zero.mp h]
    have hc : S.aux_sym_6643 ((∏ i, (u ∘ h_step_6593) i) ^ 2 / (u ∘ h_step_6593) 0) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact div_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => aux_sym_6589.ne i))
        (aux_sym_6589.ne 0)
    set c := S.aux_sym_6643 ((∏ i, (u ∘ h_step_6593) i) ^ 2 / (u ∘ h_step_6593) 0) with h_step_12036
    have ha : S.aux_sym_6643 E ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_4308
    have hb : S.aux_sym_6643 (E - E') ≠ 0 := (Valuation.ne_zero_iff _).mpr h
    have ht : S.aux_sym_6643 2 ≠ 0 := fun h2 => by rw [h2] at aux_sym_7560; simp [aux_sym_6360] at aux_sym_7560
    have key := AuxNs3521.aux_le_lem_7508 (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ hb)))
      (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha)))) h_step_46096
    rw [AuxNs3521.aux_lem_27474 (mul_ne_zero hc (pow_ne_zero _ hb)),
      AuxNs3521.aux_lem_10854 hc (pow_ne_zero _ hb), AuxNs3521.aux_lem_27474 hb,
      AuxNs3521.aux_lem_10854 (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha))),
      AuxNs3521.aux_lem_27474 ht, AuxNs3521.aux_lem_27474 (mul_ne_zero hc (pow_ne_zero _ ha)),
      AuxNs3521.aux_lem_10854 hc (pow_ne_zero _ ha), AuxNs3521.aux_lem_27474 ha] at key
    push_cast at key
    have hlt : S.w d (E' - E) < S.w d E := by
      apply AuxNs3521.aux_lt_lem_1332 ((Valuation.ne_zero_iff _).mpr h_step_4308)
      rw [S.size, S.size, Valuation.map_sub_swap]; linarith
    have aux_sym_1264 := Valuation.map_add_eq_of_lt_left (S.w d) hlt
    have he : E + (E' - E) = E' := by ring
    rwa [he] at aux_sym_1264
  have hp : ∏ i, ((u ∘ h_step_6593) ∘ σ') i = ∏ i, (u ∘ h_step_6593) i := Equiv.prod_comp σ' (u ∘ h_step_6593)
  have h_step_51736 : ((u ∘ h_step_6593) ∘ σ') 0 = (u ∘ h_step_6593) 0 := by simp [hσ']
  have h_step_33282 : S.w d ((∏ i, (u ∘ h_step_6593) i) ^ 2 * E ^ 7 / (u ∘ h_step_6593) 0) =
      S.w d ((∏ i, ((u ∘ h_step_6593) ∘ σ') i) ^ 2 * E' ^ 7 / ((u ∘ h_step_6593) ∘ σ') 0) := by
    rw [hp, h_step_51736]; simp only [map_mul, map_div₀, map_pow, h_step_5862]
  have hle : S.w d (((∏ i, (u ∘ h_step_6593) i) ^ 2 * E ^ 7 / (u ∘ h_step_6593) 0) ^ 7) ≤
      aux_sym_5734 D (S.w d) (S.δ d) u := by
    rw [map_pow, h_step_33282, ← h_step_29834]; exact hN'
  have hlg : aux_sym_6360 (S.w d (((∏ i, (u ∘ h_step_6593) i) ^ 2 * E ^ 7 / (u ∘ h_step_6593) 0) ^ 7)) =
      aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) := by
    rw [S.size, map_pow, hy0]; exact (h_step_35790 K F D u hu S q0 q hB hF0 h_step_55963 d).symm
  exact AuxNs3521.aux_le_lem_7431 ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy)) hSd.1 hle hlg

end aux_sym_5167.aux_sym_6426
