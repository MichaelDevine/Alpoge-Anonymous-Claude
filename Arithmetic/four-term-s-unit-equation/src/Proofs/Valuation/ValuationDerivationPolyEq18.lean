import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace aux_sym_1481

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

theorem aux_lem_134 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simp [aux_eq_lem_117]
  | succ n ih => rw [pow_succ, ih, aux_lem_581]; congr 1 <;> push_cast <;> ring

theorem aux_eq_lem_11043 (a : Γ) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, aux_eq_lem_117, aux_lem_11150]; simp [aux_sym_9748]
    · rw [zero_pow hn.ne']; simp [aux_sym_9748]
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3309 a ha
  rw [aux_lem_134, aux_lem_11150, aux_lem_11150]; ring

theorem aux_lem_1670 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : aux_sym_348 2 K F D) (X : F) (h_step_12408 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u ≠ 0)
    (h_step_54353 : S.aux_sym_6643 X = aux_sym_5734 D S.aux_sym_6643 S.δ0 u)
    (hcont : ∀ d, aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) = aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u))
    (hdom : ∀ d, S.w d X ≤ aux_sym_5734 D (S.w d) (S.δ d) u) :
    Sub u S ∧ (Flat u S → ∀ d, aux_sym_9748 (S.w d X) = 0) := by
  have hX : X ≠ 0 := by rintro rfl; rw [map_zero] at h_step_54353; exact h_step_12408 h_step_54353.symm
  have h_step_37235 : ∀ d, S.w d X ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hX
  have aux_sym_8119 : ∀ d, AuxNs336 u S d ≤ aux_sym_9748 (S.w d X) := by
    intro d
    have h_step_29834 : aux_sym_5734 D (S.w d) (S.δ d) u ≠ 0 := fun h => h_step_37235 d (le_zero_iff.mp (h ▸ hdom d))
    exact aux_le_lem_7431 (h_step_37235 d) h_step_29834 (hdom d) (by rw [S.size, h_step_54353, hcont])
  refine ⟨⟨fun d => aux_sym_9748 (S.w d X), S.fin X, aux_sym_8119, (S.sum X).le⟩, fun hfl d => ?_⟩
  have hnn : ∀ d, 0 ≤ aux_sym_9748 (S.w d X) := fun d => (hfl d) ▸ aux_sym_8119 d
  by_contra aux_sym_8036
  have hs := S.sum X
  rw [finsum_eq_sum _ (S.fin X)] at hs
  have hm : d ∈ (S.fin X).toFinset := by simpa using aux_sym_8036
  exact aux_sym_8036 ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hm)

theorem lt_of_derivation_lem_33 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : aux_sym_348 p K F D) (d : S.Dir) (g h : F) (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) :
    S.w d g < S.w d h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero] at hgh; exact absurd hgh (not_lt_zero (a := S.aux_sym_6643 g))
  have h_step_3438 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]; exact zero_lt_iff.mpr h_step_3438
  have hg0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have aux_sym_8602 : S.aux_sym_6643 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hlt : aux_sym_6360 (S.aux_sym_6643 g) < aux_sym_6360 (S.aux_sym_6643 h) := by
    obtain ⟨x, k, hx⟩ := aux_eq_lem_3309 _ hg0
    obtain ⟨y, j, hy⟩ := aux_eq_lem_3309 _ aux_sym_8602
    have hk := S.aux_sym_4058 g
    have hj := S.aux_sym_4058 h
    rw [hx, aux_lem_11150] at hk
    rw [hy, aux_lem_11150] at hj
    rw [hx, hy] at hgh
    rw [hx, hy, aux_eq_lem_14351, aux_eq_lem_14351]
    by_contra hc
    rw [not_lt] at hc
    refine not_le.mpr hgh ((aux_lem_19054 y x j k).mpr ?_)
    rcases hc.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  apply aux_lt_lem_1332 h_step_3438
  rw [S.size, S.size]; exact hlt

theorem aux_lt_lem_51 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a / c < b / c := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  have h2 := mul_le_mul_left h' c
  rwa [div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc] at h2

theorem aux_lt_lem_317 {a b c : Γ} (h : a / c < b / c) : a < b := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left h' c⁻¹

theorem ne_zero_of_valuation_derivation_lem_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_9970 D u) (w : Valuation F Γ) :
    aux_sym_4 w u ≠ 0 := by
  intro h0
  have h1 : w (u 0) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  rw [h0] at h1
  exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_zero_iff.mp h1)

theorem lt_of_derivation_lem (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (hF0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hF : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (hnn : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) :
    ∀ d, aux_sym_5734 D (S.w d) (S.δ d) u = aux_sym_5278 D (S.w d) (S.δ d) u ∧ aux_sym_6 D (S.w d) u < aux_sym_2 D (S.w d) u ∧
      (aux_sym_7087 D S.aux_sym_6643 u → aux_sym_7087 D (S.w d) u) := by
  intro d
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u c.1 c.2)
  have h_step_20981 : aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u = aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u c.1 c.2 := hc
  have aux_sym_4717 : ∀ i j, aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u i j < aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u c.1 c.2 →
      aux_sym_5167.aux_sym_6426.pp D (S.w d) u i j < aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) u := by
    intro i j h
    unfold aux_sym_5167.aux_sym_6426.pp at h
    have h1 := lt_of_derivation_lem_33 S d _ _ (aux_lt_lem_317 h)
    have h2 : aux_sym_5167.aux_sym_6426.pp D (S.w d) u c.1 c.2 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ c)
    refine lt_of_lt_of_le ?_ h2
    unfold aux_sym_5167.aux_sym_6426.pp
    exact aux_lt_lem_51 (pow_ne_zero _ (ne_zero_of_valuation_derivation_lem_22 hu _)) h1
  have h_step_51996 : aux_sym_5167.aux_sym_6426.aux_sym_6 D (S.w d) u < aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) u := by
    have h0 := hnn
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6 at h0 ⊢
    rw [h_step_20981, max_lt_iff] at h0
    exact max_lt (aux_sym_4717 0 1 h0.1) (aux_sym_4717 2 3 h0.2)
  refine ⟨(hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) (aux_lt_lem_393 S d) (S.ap d) (hF d)).2.2 h_step_51996,
    h_step_51996, fun hN => ⟨h_step_51996, lt_of_derivation_lem_33 S d _ _ hN.2.1, lt_of_derivation_lem_33 S d _ _ hN.2.2⟩⟩

theorem aux_sym_6517 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (hF0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hF : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (aux_sym_8976 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u) (hnn : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) (hN : ¬ aux_sym_7087 D S.aux_sym_6643 u) :
    max (S.aux_sym_6643 (u 0)) (S.aux_sym_6643 (u 1)) < aux_sym_4 S.aux_sym_6643 u ∨ max (S.aux_sym_6643 (u 2)) (S.aux_sym_6643 (u 3)) < aux_sym_4 S.aux_sym_6643 u := by
  have hT := hL.2.2.2.2.2 K F D u hu S.aux_sym_6643 S.δ0 q0 (lt_of_derivation_lem_130 S).1 S.aux_sym_1668 hF0 aux_sym_8976 hnn
  have aux_sym_9897 : aux_sym_43 S.aux_sym_6643 u < 1 := (hT.2.1 hN).1
  have hA : 0 < aux_sym_4 S.aux_sym_6643 u := by
    have h0 : 0 < S.aux_sym_6643 (u 0) := zero_lt_iff.mpr ((Valuation.ne_zero_iff S.aux_sym_6643).mpr (hu.ne 0))
    exact lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ 0))
  unfold aux_sym_43 at aux_sym_9897
  rw [div_lt_one₀ hA] at aux_sym_9897
  exact min_lt_iff.mp aux_sym_9897

theorem aux_eq_lem_4114 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [aux_lem_581, aux_eq_lem_117]; congr 1 <;> ring

theorem aux_eq_zero_lem_901 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) : aux_sym_9748 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [aux_sym_9748]
  rcases eq_or_ne b 0 with rfl | aux_sym_989
  · simp [aux_sym_9748]
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3309 a ha0
  obtain ⟨y, j, rfl⟩ := aux_eq_lem_3309 b aux_sym_989
  rw [aux_lem_11150] at ha hb; rw [aux_lem_581, aux_lem_11150]; omega

theorem aux_eq_zero_lem_624 {a : Γ} (ha : aux_sym_9748 a = 0) : aux_sym_9748 a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [aux_sym_9748]
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3309 a ha0
  rw [aux_lem_11150] at ha; rw [aux_eq_lem_4114, aux_lem_11150]; omega

theorem aux_eq_zero_lem_1896 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) : aux_sym_9748 (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact aux_eq_zero_lem_901 ha (aux_eq_zero_lem_624 hb)

theorem aux_eq_zero_lem_1687 {a : Γ} (ha : aux_sym_9748 a = 0) (n : ℕ) : aux_sym_9748 (a ^ n) = 0 := by
  rw [aux_eq_lem_11043, ha, mul_zero]

theorem aux_eq_zero_lem_1008 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) : aux_sym_9748 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem aux_eq_zero_lem_1403 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) : aux_sym_9748 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem eq_zero_of_finset_lem_15 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i ∈ s, aux_sym_9748 (f i) = 0) :
    aux_sym_9748 (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun a => aux_sym_9748 a = 0) ?_ ?_ hf
  · show aux_sym_9748 ⊥ = 0
    rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le]; simp [aux_sym_9748]
  · intro a ha b hb
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h]; exact hb
    · rw [sup_eq_left.mpr h]; exact ha

theorem aux_eq_lem_5130 {a : Γ} (ha : a ≠ 0) : aux_sym_6360 a⁻¹ = -aux_sym_6360 a := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3309 a ha
  rw [aux_eq_lem_4114, aux_eq_lem_14351, aux_eq_lem_14351]

theorem aux_eq_lem_1910 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a / b) = aux_sym_6360 a - aux_sym_6360 b := by
  rw [div_eq_mul_inv, aux_lem_10854 ha (inv_ne_zero hb), aux_eq_lem_5130 hb]; ring

theorem aux_lt_lem_460 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : aux_sym_9748 a = aux_sym_9748 b)
    (h : a < b) : aux_sym_6360 a < aux_sym_6360 b := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3309 a ha
  obtain ⟨y, j, rfl⟩ := aux_eq_lem_3309 b hb
  rw [aux_lem_11150, aux_lem_11150] at ho; simp only [aux_eq_lem_14351]
  have hkj : k = j := by omega
  subst hkj
  by_contra hc; replace hc := not_lt.mp hc
  refine absurd h (not_lt.mpr ((aux_lem_19054 _ _ _ _).mpr ?_))
  rcases hc.lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', le_refl _⟩

theorem le_of_valuation_derivation_lem_303 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (hN : aux_sym_7087 D w u) :
    w (u 0) = w (u 1) ∧ w (u 2) = w (u 3) ∧ (aux_sym_4 w u = w (u 1) ∨ aux_sym_4 w u = w (u 3)) ∧
      w (u 1) ≤ aux_sym_4 w u ∧ w (u 3) ≤ aux_sym_4 w u ∧ aux_sym_43 w u = w (u 1) * w (u 3) / aux_sym_4 w u ^ 2 := by
  have h1 := hN.2.1
  have h3 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have e0 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : w (u 2) = w (u 3) := by
    have : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hs
    rw [this, Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hA : aux_sym_4 w u = w (u 1) ∨ aux_sym_4 w u = w (u 3) := by
    unfold aux_sym_4; rw [hk]; fin_cases k
    · exact Or.inl e0
    · exact Or.inl rfl
    · exact Or.inr e2
    · exact Or.inr rfl
  refine ⟨e0, e2, hA, hle 1, hle 3, ?_⟩
  have h_step_38790 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h_step_42554 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have l1 := hle 1
  have aux_sym_2187 := hle 3
  unfold aux_sym_43; rw [e0, e2, max_self, max_self]
  rcases hA with hA | hA <;> rw [hA, pow_two] <;> rw [hA] at l1 aux_sym_2187
  · rw [min_eq_right aux_sym_2187, mul_comm (w (u 1)) (w (u 3)), mul_div_mul_right _ _ h_step_42554]
  · rw [min_eq_left l1, mul_div_mul_right _ _ h_step_38790]

theorem le_of_valuation_lem_327 {F : Type} [Field F] (u : Fin 4 → F) (w : Valuation F Γ) :
    w (u 1) * w (u 3) / aux_sym_4 w u ^ 2 ≤ aux_sym_43 w u := by
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  rcases eq_or_ne (aux_sym_4 w u) 0 with h0 | h0
  · rw [h0]; simp
  have hp : 0 < aux_sym_4 w u := zero_lt_iff.mpr h0
  unfold aux_sym_43
  rw [pow_two, ← div_mul_div_comm]
  have h1 : w (u 1) / aux_sym_4 w u ≤ 1 := (div_le_one₀ hp).mpr (hle 1)
  have h3 : w (u 3) / aux_sym_4 w u ≤ 1 := (div_le_one₀ hp).mpr (hle 3)
  rcases le_total (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with h | h
  · rw [min_eq_left h]
    calc w (u 1) / aux_sym_4 w u * (w (u 3) / aux_sym_4 w u) ≤ w (u 1) / aux_sym_4 w u := mul_le_of_le_one_right' h3
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le
  · rw [min_eq_right h]
    calc w (u 1) / aux_sym_4 w u * (w (u 3) / aux_sym_4 w u) ≤ w (u 3) / aux_sym_4 w u := mul_le_of_le_one_left' h1
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le

theorem aux_eq_lem_14720 {a b c n : Γ} (hn : n ≠ 0) :
    (a / n ^ 2 * (b / n ^ 2)) ^ 6 * (c * n ^ 3) ^ 8 = (a * b) ^ 6 * c ^ 8 := by
  have h : (n ^ 2 * n ^ 2) ^ 6 = n ^ 24 := by rw [← pow_add, ← pow_mul]
  have h' : (n ^ 3) ^ 8 = n ^ 24 := by rw [← pow_mul]
  rw [div_mul_div_comm, div_pow, h, mul_pow c, h', div_mul_eq_mul_div, ← mul_assoc,
    mul_div_assoc, div_self (pow_ne_zero _ hn), mul_one]

theorem le_of_valuation_derivation_lem_346 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ δ' : F → F)
    (φ : F) (h2 : (2 : F) ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) :
    w (aux_sym_8883 D δ' u - aux_sym_8883 D δ u) ≤ max (w ((u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D (u 1 / u 3)))
      (w ((u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D ((u 0 + u 1) / u 3))) := by
  obtain ⟨g, hgd⟩ : ∃ g, g = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨h, h_step_3438⟩ : ∃ h, h = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = (u 0 + u 1) / (u 1 * u 3) := ⟨_, rfl⟩
  have hg : g ≠ 0 := hgd ▸ div_ne_zero (hu.ne 1) (hu.ne 3)
  have hh : h ≠ 0 := h_step_3438 ▸ div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have e1 : ∀ δ₁ : F → F, aux_sym_8883 D δ₁ u = c * ((δ₁ g * D h - δ₁ h * D g) / (g * h) / 2) := by
    intro δ₁; simp only [aux_sym_8883, aux_sym_4775, symbol]; rw [← hgd, ← h_step_3438, hcd]; ring
  have key : aux_sym_8883 D δ' u - aux_sym_8883 D δ u =
      c * ((δ' g - δ g - φ * D g) / (2 * g)) * aux_sym_165 D h -
        c * ((δ' h - δ h - φ * D h) / (2 * h)) * aux_sym_165 D g := by
    rw [e1, e1]; unfold aux_sym_165; field_simp; ring
  have hq : ∀ z, z ≠ 0 → w ((δ' z - δ z - φ * D z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul]
    exact (div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2)
      ((Valuation.ne_zero_iff _).mpr hz)))).mpr (hc z)
  rw [key, ← hgd, ← h_step_3438, ← hcd]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (le_max_right _ _)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq h hh)).trans (le_max_left _ _)

theorem lt_of_valuation_derivation_lem_62 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ : F → F)
    (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0) (hN : aux_sym_7087 D w u)
    (hT : (aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * aux_sym_6248 D w δ u ^ 8 ≠ 0)
    (hjs : aux_sym_6248 D w δ u < aux_sym_43 w u * aux_sym_2 D w u)
    (hR : (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 < (aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * aux_sym_6248 D w δ u ^ 8)
    (aux_sym_799 : ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7 <
      (aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * aux_sym_6248 D w δ u ^ 8) :
    w ((u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D (u 1 / u 3)) < w (aux_sym_8883 D δ u) ∧
      w ((u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D ((u 0 + u 1) / u 3)) < w (aux_sym_8883 D δ u) := by
  obtain ⟨e0, e2, hA, h_step_32508, h_step_30268, aux_sym_9897⟩ := le_of_valuation_derivation_lem_303 u hu w hN
  have hb1 := hN.2.1
  have h_step_52102 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have nz : ∀ g : F, g ≠ 0 → w g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hx := nz _ (hu.ne 1)
  have hy := nz _ (hu.ne 3)
  have hb := nz _ (hu.off 0 1 (by decide))
  have h_step_55697 : aux_sym_4 w u ≠ 0 := by rcases hA with h | h <;> rw [h] <;> assumption
  have h_step_2925 : aux_sym_43 w u * aux_sym_2 D w u ≠ 0 := ne_zero_pow (by norm_num) (left_ne_zero_of_mul hT)
  have h_step_48665 : aux_sym_43 w u ≠ 0 := left_ne_zero_of_mul h_step_2925
  have h_step_20981 : aux_sym_2 D w u ≠ 0 := right_ne_zero_of_mul h_step_2925
  have h_step_45127 : aux_sym_6248 D w δ u ≠ 0 := ne_zero_pow (by norm_num) (right_ne_zero_of_mul hT)
  have h_step_50798 : aux_sym_6248 D w δ u = w ((∏ i, u i) * aux_sym_8883 D δ u ^ 7) * aux_sym_4 w u ^ 3 := by
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_6248, hN, ↓reduceIte]
  have aux_sym_5952 : w (aux_sym_8883 D δ u) ≠ 0 := by
    intro h0; apply h_step_45127; rw [h_step_50798, map_mul, map_pow, h0]; simp
  have aux_sym_8200 : w (∏ i, u i) = w (u 1) ^ 2 * w (u 3) ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, e0, e2, pow_two, pow_two]; ac_rfl
  have aux_sym_2982 : aux_sym_6360 (aux_sym_43 w u) = aux_sym_6360 (w (u 1)) + aux_sym_6360 (w (u 3)) - 2 * aux_sym_6360 (aux_sym_4 w u) := by
    rw [aux_sym_9897, aux_eq_lem_1910 (mul_ne_zero hx hy) (pow_ne_zero _ h_step_55697), aux_lem_10854 hx hy,
      aux_lem_27474 h_step_55697]; push_cast; ring
  have h_step_48397 : aux_sym_6360 (aux_sym_6248 D w δ u) = 2 * aux_sym_6360 (w (u 1)) + 2 * aux_sym_6360 (w (u 3)) +
      7 * aux_sym_6360 (w (aux_sym_8883 D δ u)) + 3 * aux_sym_6360 (aux_sym_4 w u) := by
    rw [h_step_50798, map_mul, aux_sym_8200, map_pow,
      aux_lem_10854 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ aux_sym_5952))
        (pow_ne_zero _ h_step_55697),
      aux_lem_10854 (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ aux_sym_5952),
      aux_lem_10854 (pow_ne_zero _ hx) (pow_ne_zero _ hy), aux_lem_27474 hx, aux_lem_27474 hy, aux_lem_27474 aux_sym_5952, aux_lem_27474 h_step_55697]
    push_cast; ring
  have h_step_48776 : aux_sym_6360 ((aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * aux_sym_6248 D w δ u ^ 8) =
      6 * aux_sym_6360 (aux_sym_43 w u) + 6 * aux_sym_6360 (aux_sym_2 D w u) + 8 * aux_sym_6360 (aux_sym_6248 D w δ u) := by
    rw [aux_lem_10854 (pow_ne_zero _ h_step_2925) (pow_ne_zero _ h_step_45127), aux_lem_27474 h_step_2925, aux_lem_27474 h_step_45127,
      aux_lem_10854 h_step_48665 h_step_20981]; push_cast; ring
  have h_step_34610 : aux_sym_6360 (aux_sym_6248 D w δ u) ≤ aux_sym_6360 (aux_sym_43 w u) + aux_sym_6360 (aux_sym_2 D w u) := by
    rw [← aux_lem_10854 h_step_48665 h_step_20981]; exact aux_le_lem_7508 h_step_45127 h_step_2925 hjs.le
  have h_step_3466 : aux_sym_6360 (w (u 0 + u 1)) < aux_sym_6360 (w (u 1)) :=
    aux_lt_lem_460 hb hx (by rw [aux_sym_1338, aux_sym_1338]) hb1
  have h_step_17554 : aux_sym_6360 (w (u 0 + u 1)) < aux_sym_6360 (w (u 3)) :=
    aux_lt_lem_460 hb hy (by rw [aux_sym_1338, aux_sym_1338]) h_step_52102
  have h_step_22731 : aux_sym_6360 (aux_sym_4 w u) = aux_sym_6360 (w (u 1)) ∨ aux_sym_6360 (aux_sym_4 w u) = aux_sym_6360 (w (u 3)) := by
    rcases hA with h | h <;> rw [h] <;> simp
  have h_step_36928 : aux_sym_6360 (w (u 1)) ≤ aux_sym_6360 (aux_sym_4 w u) := aux_le_lem_7508 hx h_step_55697 h_step_32508
  have h_step_21600 : aux_sym_6360 (w (u 3)) ≤ aux_sym_6360 (aux_sym_4 w u) := aux_le_lem_7508 hy h_step_55697 h_step_30268
  have aux_sym_9800 : w ((u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D (u 1 / u 3)) < w (aux_sym_8883 D δ u) := by
    by_contra hc; replace hc := not_lt.mp hc
    have ho : w (aux_sym_165 D (u 1 / u 3)) ≠ 0 := by
      intro h0; apply aux_sym_5952; rw [map_mul, h0, mul_zero] at hc; exact le_zero_iff.mp hc
    have hpp : pp D w u 1 3 ≤ aux_sym_2 D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have h_step_16226 : w (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7) ≠ 0 := by
      rw [map_mul, map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero hx hy) (pow_ne_zero _ ho)
    have h_step_30020 : aux_sym_6360 (pp D w u 1 3) = aux_sym_6360 (w (u 1)) + aux_sym_6360 (w (u 3)) +
        7 * aux_sym_6360 (w (aux_sym_165 D (u 1 / u 3))) - 2 * aux_sym_6360 (aux_sym_4 w u) := by
      unfold pp
      rw [aux_eq_lem_1910 h_step_16226 (pow_ne_zero _ h_step_55697), map_mul, map_mul, map_pow,
        aux_lem_10854 (mul_ne_zero hx hy) (pow_ne_zero _ ho), aux_lem_10854 hx hy, aux_lem_27474 ho, aux_lem_27474 h_step_55697]
      push_cast; ring
    have l1 := aux_le_lem_7508 (by unfold pp; exact div_ne_zero h_step_16226 (pow_ne_zero _ h_step_55697)) h_step_20981 hpp
    have hM : w ((u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D (u 1 / u 3)) ≠ 0 := by
      rw [map_mul, Valuation.map_div, map_mul]
      exact mul_ne_zero (div_ne_zero hb (mul_ne_zero hx hy)) ho
    have aux_sym_2908 : aux_sym_6360 (w ((u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D (u 1 / u 3))) =
        aux_sym_6360 (w (u 0 + u 1)) - aux_sym_6360 (w (u 1)) - aux_sym_6360 (w (u 3)) + aux_sym_6360 (w (aux_sym_165 D (u 1 / u 3))) := by
      rw [map_mul, Valuation.map_div, map_mul, aux_lem_10854 (div_ne_zero hb (mul_ne_zero hx hy)) ho,
        aux_eq_lem_1910 hb (mul_ne_zero hx hy), aux_lem_10854 hx hy]; ring
    have aux_sym_1247 := aux_le_lem_7508 aux_sym_5952 hM hc
    have aux_sym_9449 : (w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb h_step_55697)) (pow_ne_zero _ h_step_20981))
        (pow_ne_zero _ h_step_48665)
    have aux_sym_9905 : aux_sym_6360 (((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7) =
        7 * (7 * (aux_sym_6360 (w (u 0 + u 1)) - aux_sym_6360 (aux_sym_4 w u)) + 2 * aux_sym_6360 (aux_sym_2 D w u) - 5 * aux_sym_6360 (aux_sym_43 w u)) := by
      rw [aux_lem_27474 aux_sym_9449, aux_eq_lem_1910 (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb h_step_55697))
        (pow_ne_zero _ h_step_20981)) (pow_ne_zero _ h_step_48665),
        aux_lem_10854 (pow_ne_zero _ (div_ne_zero hb h_step_55697)) (pow_ne_zero _ h_step_20981),
        aux_lem_27474 (div_ne_zero hb h_step_55697), aux_lem_27474 h_step_20981, aux_lem_27474 h_step_48665, aux_eq_lem_1910 hb h_step_55697]
      push_cast; ring
    have hlt : (aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * aux_sym_6248 D w δ u ^ 8 <
        ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7 := by
      apply aux_lt_lem_1332 (pow_ne_zero _ aux_sym_9449)
      rw [h_step_48776, aux_sym_9905, h_step_48397, aux_sym_2982]
      rw [aux_sym_2982] at h_step_34610
      rcases h_step_22731 with h | h <;> linarith
    exact absurd aux_sym_799 (not_lt.mpr hlt.le)
  refine ⟨aux_sym_9800, ?_⟩
  by_contra hc; replace hc := not_lt.mp hc
  have h3 := hu.ne 3
  have h1 := hu.ne 1
  have aux_sym_3145 := hu.off 0 1 (by decide)
  have h_step_39816 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    rw [show (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 by field_simp; linear_combination hs]
    rw [map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_step_24779 : D ((u 0 + u 1) / u 3) =
      D (u 1 / u 3) * (u 0 / u 1 + 1) + u 1 / u 3 * D (u 0 / u 1) := by
    rw [show (u 0 + u 1) / u 3 = u 1 / u 3 * (u 0 / u 1 + 1) by field_simp]
    rw [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul]; ring
  have h_step_42012 : (u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D ((u 0 + u 1) / u 3) = -(D (u 2 / u 3) / u 1) := by
    unfold aux_sym_165; rw [h_step_39816]; field_simp
  have h_step_51526 : (u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D (u 1 / u 3) + D (u 0 / u 1) / u 3 := by
    unfold aux_sym_165; rw [h_step_24779]; field_simp
  have hM3 : w ((u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D ((u 0 + u 1) / u 3)) ≤
      w (D (u 0 / u 1) / u 3) := by
    have hle := Valuation.map_add w ((u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D (u 1 / u 3))
      (D (u 0 / u 1) / u 3)
    rw [← h_step_51526] at hle
    rcases max_choice (w ((u 0 + u 1) / (u 1 * u 3) * aux_sym_165 D (u 1 / u 3)))
      (w (D (u 0 / u 1) / u 3)) with h | h
    · rw [h] at hle; exact absurd (lt_of_lt_of_le aux_sym_9800 (hc.trans hle)) (lt_irrefl _)
    · rwa [h] at hle
  have hc3 := hc.trans hM3
  rw [h_step_42012, Valuation.map_neg, Valuation.map_div] at hc
  rw [Valuation.map_div] at hc3
  have h_step_17125 : w (D (u 2 / u 3)) ≠ 0 := by
    intro h0; apply aux_sym_5952; rw [h0, zero_div] at hc; exact le_zero_iff.mp hc
  have h_step_38473 : w (D (u 0 / u 1)) ≠ 0 := by
    intro h0; apply aux_sym_5952; rw [h0, zero_div] at hc3; exact le_zero_iff.mp hc3
  have h_step_10718 : w (aux_sym_165 D (u 0 / u 1)) = w (D (u 0 / u 1)) := by
    unfold aux_sym_165; rw [Valuation.map_div, Valuation.map_div, e0, div_self hx, div_one]
  have h_step_23632 : w (aux_sym_165 D (u 2 / u 3)) = w (D (u 2 / u 3)) := by
    unfold aux_sym_165; rw [Valuation.map_div, Valuation.map_div, e2, div_self hy, div_one]
  have h_step_35336 : w (u 0 * u 1 * aux_sym_165 D (u 0 / u 1) ^ 7) = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, h_step_10718, e0, pow_two]
  have h_step_7347 : w (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7) = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, h_step_23632, e2, pow_two]
  have aux_sym_3078 : pp D w u 0 1 = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 / aux_sym_4 w u ^ 2 := by
    unfold pp; rw [h_step_35336]
  have h_step_53994 : pp D w u 2 3 = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 / aux_sym_4 w u ^ 2 := by
    unfold pp; rw [h_step_7347]
  have h_step_27140 : pp D w u 0 1 ≠ 0 := by
    rw [aux_sym_3078]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ h_step_38473))
      (pow_ne_zero _ h_step_55697)
  have h_step_15277 : pp D w u 2 3 ≠ 0 := by
    rw [h_step_53994]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ h_step_17125))
      (pow_ne_zero _ h_step_55697)
  have h_step_5229 : aux_sym_6360 (pp D w u 0 1) =
      2 * aux_sym_6360 (w (u 1)) + 7 * aux_sym_6360 (w (D (u 0 / u 1))) - 2 * aux_sym_6360 (aux_sym_4 w u) := by
    rw [aux_sym_3078, aux_eq_lem_1910 (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ h_step_38473))
      (pow_ne_zero _ h_step_55697), aux_lem_10854 (pow_ne_zero _ hx) (pow_ne_zero _ h_step_38473), aux_lem_27474 hx,
      aux_lem_27474 h_step_38473, aux_lem_27474 h_step_55697]; push_cast; ring
  have h_step_14871 : aux_sym_6360 (pp D w u 2 3) =
      2 * aux_sym_6360 (w (u 3)) + 7 * aux_sym_6360 (w (D (u 2 / u 3))) - 2 * aux_sym_6360 (aux_sym_4 w u) := by
    rw [h_step_53994, aux_eq_lem_1910 (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ h_step_17125))
      (pow_ne_zero _ h_step_55697), aux_lem_10854 (pow_ne_zero _ hy) (pow_ne_zero _ h_step_17125), aux_lem_27474 hy,
      aux_lem_27474 h_step_17125, aux_lem_27474 h_step_55697]; push_cast; ring
  have h_step_1098 : pp D w u 0 1 ≤ aux_sym_6 D w u := le_max_left _ _
  have h_step_13841 : pp D w u 2 3 ≤ aux_sym_6 D w u := le_max_right _ _
  have h_step_10526 : aux_sym_6 D w u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_step_27140) h_step_1098)
  have h_step_29423 := aux_le_lem_7508 h_step_27140 h_step_10526 h_step_1098
  have h_step_10297 := aux_le_lem_7508 h_step_15277 h_step_10526 h_step_13841
  have lc := aux_le_lem_7508 aux_sym_5952 (div_ne_zero h_step_17125 hx) hc
  have h_step_13987 := aux_le_lem_7508 aux_sym_5952 (div_ne_zero h_step_38473 hy) hc3
  rw [aux_eq_lem_1910 h_step_17125 hx] at lc
  rw [aux_eq_lem_1910 h_step_38473 hy] at h_step_13987
  have h_step_12408 : aux_sym_2 D w u * aux_sym_6 D w u ≠ 0 := mul_ne_zero h_step_20981 h_step_10526
  have lR : aux_sym_6360 ((aux_sym_2 D w u * aux_sym_6 D w u) ^ 7) = 7 * (aux_sym_6360 (aux_sym_2 D w u) + aux_sym_6360 (aux_sym_6 D w u)) := by
    rw [aux_lem_27474 h_step_12408, aux_lem_10854 h_step_20981 h_step_10526]; push_cast; ring
  have h_step_51554 : aux_sym_9748 (aux_sym_4 w u) = 0 := eq_zero_of_finset_lem_15 _ _ (fun i _ => aux_sym_1338 _)
  have h_step_22152 : ∀ i j, aux_sym_9748 (pp D w u i j) = 0 := fun i j =>
    aux_eq_zero_lem_1896 (aux_sym_1338 _) (aux_eq_zero_lem_1687 h_step_51554 2)
  have h_step_37563 : aux_sym_9748 (aux_sym_2 D w u) = 0 := eq_zero_of_finset_lem_15 _ _ (fun c _ => h_step_22152 c.1 c.2)
  have h_step_16898 : aux_sym_9748 (aux_sym_6 D w u) = 0 := aux_eq_zero_lem_1008 (h_step_22152 0 1) (h_step_22152 2 3)
  have h_step_50184 : aux_sym_9748 (aux_sym_43 w u) = 0 := aux_eq_zero_lem_1896 (aux_eq_zero_lem_1403
    (aux_eq_zero_lem_1008 (aux_sym_1338 _) (aux_sym_1338 _)) (aux_eq_zero_lem_1008 (aux_sym_1338 _) (aux_sym_1338 _))) h_step_51554
  have h_step_31568 : aux_sym_9748 (aux_sym_6248 D w δ u) = 0 := by
    rw [h_step_50798]; exact aux_eq_zero_lem_901 (aux_sym_1338 _) (aux_eq_zero_lem_1687 h_step_51554 3)
  have hlt := aux_lt_lem_460 (pow_ne_zero _ h_step_12408) hT
    (by rw [aux_eq_zero_lem_1687 (aux_eq_zero_lem_901 h_step_37563 h_step_16898),
      aux_eq_zero_lem_901 (aux_eq_zero_lem_1687 (aux_eq_zero_lem_901 h_step_50184 h_step_37563) 6)
        (aux_eq_zero_lem_1687 h_step_31568 8)]) hR
  rw [lR, h_step_48776] at hlt
  rw [aux_sym_2982] at h_step_34610
  have h_step_45983 : aux_sym_6360 (w (u 1)) + aux_sym_6360 (w (u 3)) - 2 * aux_sym_6360 (aux_sym_4 w u) ≤ 0 := by linarith
  have hjn : aux_sym_6360 (aux_sym_6248 D w δ u) ≤ aux_sym_6360 (aux_sym_6 D w u) := by
    rw [h_step_48397]; rcases h_step_22731 with h | h <;> linarith
  rw [aux_sym_2982] at hlt
  nlinarith

theorem le_of_derivation_lem_94 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (hF0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hF : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (aux_sym_8976 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u) (hnn : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) (hN : aux_sym_7087 D S.aux_sym_6643 u) :
    ∃ X : F, S.aux_sym_6643 X = aux_sym_5734 D S.aux_sym_6643 S.δ0 u ∧ ∀ d, S.w d X ≤ aux_sym_5734 D (S.w d) (S.δ d) u := by
  have h_step_39173 : S.aux_sym_6643 2 < 1 := (lt_of_derivation_lem_130 S).1
  obtain ⟨h_step_10213, hjs, hR, aux_sym_799⟩ :=
    (hL.2.2.2.2.2 K F D u hu S.aux_sym_6643 S.δ0 q0 h_step_39173 S.aux_sym_1668 hF0 aux_sym_8976 hnn).2.2 hN
  have h_step_12408 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u ≠ 0 := (hL.2.1 K F D u hu S.aux_sym_6643 S.δ0 q0 h_step_39173 S.aux_sym_1668 hF0).1
  rw [h_step_10213] at h_step_12408 hR aux_sym_799
  obtain ⟨hs1, aux_sym_4074⟩ := lt_of_valuation_derivation_lem_62 u hu S.aux_sym_6643 S.δ0 S.aux_sym_4058 hN h_step_12408 hjs hR aux_sym_799
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.aux_sym_6643 u c.1 c.2)
  have hep : aux_sym_2 D S.aux_sym_6643 u = pp D S.aux_sym_6643 u c.1 c.2 := hc
  have h_step_55697 : ∀ w : Valuation F Γ, aux_sym_4 w u ≠ 0 := fun w h0 =>
    (Valuation.ne_zero_iff w).mpr (hu.ne 0)
      (le_zero_iff.mp (h0 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  refine ⟨(u 1 * u 3 * (u c.1 * u c.2 * aux_sym_165 D (u c.1 / u c.2) ^ 7)) ^ 6 *
    ((∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7) ^ 8, ?_, fun d => ?_⟩
  · rw [h_step_10213]
    obtain ⟨-, -, -, -, -, aux_sym_9897⟩ := le_of_valuation_derivation_lem_303 u hu S.aux_sym_6643 hN
    have h_step_50798 : aux_sym_6248 D S.aux_sym_6643 S.δ0 u =
        S.aux_sym_6643 ((∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7) * aux_sym_4 S.aux_sym_6643 u ^ 3 := by
      simp only [aux_sym_5167.aux_sym_6426.aux_sym_6248, hN, ↓reduceIte]
    rw [aux_sym_9897, hep, h_step_50798]
    unfold pp
    rw [aux_eq_lem_14720 (h_step_55697 _)]
    simp only [map_mul, map_pow]
  · obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : (2 : F) ≠ 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    have h_step_43278 := le_of_valuation_derivation_lem_346 u hu S.aux_sym_6643 S.δ0 (S.δ d) φ h2
      (fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this)
    have h_step_14694 : S.aux_sym_6643 (aux_sym_8883 D (S.δ d) u - aux_sym_8883 D S.δ0 u) < S.aux_sym_6643 (aux_sym_8883 D S.δ0 u) :=
      lt_of_le_of_lt h_step_43278 (max_lt hs1 aux_sym_4074)
    have h_step_35628 : S.aux_sym_6643 (aux_sym_8883 D S.δ0 u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_step_14694)
    have h_step_17028 : S.w d (aux_sym_8883 D S.δ0 u) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((Valuation.ne_zero_iff _).mp h_step_35628)
    have h_step_21330 : S.w d (aux_sym_8883 D (S.δ d) u - aux_sym_8883 D S.δ0 u) < S.w d (aux_sym_8883 D S.δ0 u) := by
      rcases eq_or_ne (aux_sym_8883 D (S.δ d) u - aux_sym_8883 D S.δ0 u) 0 with h | h
      · rw [h, map_zero]; exact zero_lt_iff.mpr h_step_17028
      apply aux_lt_lem_1332 h_step_17028
      rw [S.size, S.size]
      exact aux_lt_lem_460 ((Valuation.ne_zero_iff _).mpr h) h_step_35628
        (by rw [S.aux_sym_4058, S.aux_sym_4058]) h_step_14694
    have h_step_33929 : S.w d (aux_sym_8883 D (S.δ d) u) = S.w d (aux_sym_8883 D S.δ0 u) := by
      have : aux_sym_8883 D (S.δ d) u = aux_sym_8883 D S.δ0 u + (aux_sym_8883 D (S.δ d) u - aux_sym_8883 D S.δ0 u) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ h_step_21330]
    obtain ⟨h_step_29834, -, h_step_3918⟩ := lt_of_derivation_lem hL u hu S q0 q hB hF0 hF hnn d
    have h_step_50798 : aux_sym_6248 D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * aux_sym_8883 D (S.δ d) u ^ 7) * aux_sym_4 (S.w d) u ^ 3 := by
      simp only [aux_sym_5167.aux_sym_6426.aux_sym_6248, h_step_3918 hN, ↓reduceIte]
    rw [h_step_29834]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [h_step_50798]
    calc S.w d ((u 1 * u 3 * (u c.1 * u c.2 * aux_sym_165 D (u c.1 / u c.2) ^ 7)) ^ 6 *
          ((∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7) ^ 8)
        = (S.w d (u 1) * S.w d (u 3) / aux_sym_4 (S.w d) u ^ 2 * pp D (S.w d) u c.1 c.2) ^ 6 *
          (S.w d ((∏ i, u i) * aux_sym_8883 D (S.δ d) u ^ 7) * aux_sym_4 (S.w d) u ^ 3) ^ 8 := by
          unfold pp
          rw [aux_eq_lem_14720 (h_step_55697 _)]
          simp only [map_mul, map_pow, h_step_33929]
      _ ≤ (aux_sym_43 (S.w d) u * aux_sym_2 D (S.w d) u) ^ 6 *
          (S.w d ((∏ i, u i) * aux_sym_8883 D (S.δ d) u ^ 7) * aux_sym_4 (S.w d) u ^ 3) ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (le_of_valuation_lem_327 u (S.w d))
            (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
              (Finset.mem_univ c))) 6) le_rfl

theorem alg_hom_eq_of_derivation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : aux_sym_348 p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.aux_sym_6643 (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with h | h
  · rw [h, map_zero, map_zero]
  obtain ⟨x, k, hx⟩ := aux_eq_lem_3309 _ ((Valuation.ne_zero_iff (S.w d)).mpr h)
  obtain ⟨y, j, hy⟩ := aux_eq_lem_3309 _ ((Valuation.ne_zero_iff S.aux_sym_6643).mpr h)
  have h1 := S.const d c
  have h2 := S.aux_sym_4058 (algebraMap K F c)
  have h3 := S.size d (algebraMap K F c)
  rw [hx, aux_lem_11150] at h1
  rw [hy, aux_lem_11150] at h2
  rw [hx, hy, aux_eq_lem_14351, aux_eq_lem_14351] at h3
  rw [hx, hy, h3]
  congr 1
  omega

theorem lt_of_valuation_sum_lem_4 {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (hs : ∑ i, u i = 0) (h0 : v (u 0) < aux_sym_4 v u) (h1 : v (u 1) < aux_sym_4 v u) :
    v (u 3) = aux_sym_4 v u ∧ v (u 2) = aux_sym_4 v u ∧ v (u 0 + u 1) < aux_sym_4 v u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at hs; linear_combination hs
  have hm : v (u 0 + u 1) < aux_sym_4 v u := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h0 h1)
  have hm' : v (u 2 + u 3) < aux_sym_4 v u := by rw [h23, Valuation.map_neg]; exact hm
  have hle : ∀ i, v (u i) ≤ aux_sym_4 v u := fun i =>
    Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
  have h3 : v (u 3) = aux_sym_4 v u := by
    by_contra h3
    have h_step_54981 : v (u 3) < aux_sym_4 v u := lt_of_le_of_ne (hle 3) h3
    have h2' : v (u 2) < aux_sym_4 v u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hm' h_step_54981)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (u i))
    have hlt : v (u k) < aux_sym_4 v u := by
      fin_cases k
      exacts [h0, h1, h2', h_step_54981]
    exact hlt.ne hk.symm
  refine ⟨h3, ?_, hm⟩
  have e : u 2 = -u 3 + (u 2 + u 3) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h3]; exact hm'),
    Valuation.map_neg, h3]

theorem eq_of_valuation_lem_429 {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (h3 : v (u 3) = aux_sym_4 v u) (aux_sym_3145 : max (v (u 0)) (v (u 1)) < aux_sym_4 v u) :
    aux_sym_43 v u = max (v (u 0)) (v (u 1)) / aux_sym_4 v u := by
  unfold aux_sym_43
  rw [min_eq_left (aux_sym_3145.le.trans ((le_of_eq h3.symm).trans (le_max_right _ _)))]

theorem of_valuation_derivation_lem_36 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (i j : Fin 4)
    (h3 : v (u 3) = aux_sym_4 v u) (aux_sym_3145 : max (v (u 0)) (v (u 1)) < aux_sym_4 v u)
    (hs : v (u 0 + u 1) = max (v (u 0)) (v (u 1))) :
    v (((u 0 + u 1) * (u i * u j * aux_sym_165 D (u i / u j) ^ 7)) ^ 14 / u 3 ^ 42) =
      (aux_sym_43 v u * pp D v u i j) ^ 14 ∧
    ((v (u 0 + u 1) / aux_sym_4 v u) ^ 7 * aux_sym_2 D v u ^ 2 / aux_sym_43 v u ^ 5) ^ 7 =
      (aux_sym_43 v u * aux_sym_2 D v u) ^ 14 := by
  have aux_sym_9897 : aux_sym_43 v u = v (u 0 + u 1) / aux_sym_4 v u := by rw [eq_of_valuation_lem_429 v u h3 aux_sym_3145, hs]
  have hN : aux_sym_4 v u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have ha : v (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  have hx : v (u 0 + u 1) / aux_sym_4 v u ≠ 0 := div_ne_zero ha hN
  constructor
  · rw [map_div₀, map_pow, map_pow, map_mul, h3, aux_sym_9897]
    unfold pp
    rw [div_mul_div_comm, div_pow]
    have h42 : (aux_sym_4 v u * aux_sym_4 v u ^ 2) ^ 14 = aux_sym_4 v u ^ 42 := by
      rw [← pow_succ', ← pow_mul]
    rw [h42]
  · rw [aux_sym_9897]
    have h7 : (v (u 0 + u 1) / aux_sym_4 v u) ^ 7 =
        (v (u 0 + u 1) / aux_sym_4 v u) ^ 2 * (v (u 0 + u 1) / aux_sym_4 v u) ^ 5 := pow_add _ 2 5
    rw [h7, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hx), ← mul_pow, ← pow_mul]

theorem eq_of_derivation_alg_hom_lem_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : aux_sym_348 p K F D) (d : S.Dir) (u : Fin 4 → F)
    (hu1 : u 1 ≠ 0) (c : K) (hc : S.aux_sym_6643 (u 0 / u 1 - algebraMap K F c) < 1)
    (aux_sym_3145 : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1)) (aux_sym_1561 : S.aux_sym_6643 (u 1) ≤ S.aux_sym_6643 (u 0 + u 1)) :
    S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = algebraMap K F c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = u 0 - a * u 1 := ⟨_, rfl⟩
  have aux_sym_4153 : a + 1 = algebraMap K F (c + 1) := by rw [ha, map_add, map_one]
  have hp0 : 0 < S.aux_sym_6643 (u 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu1)
  have he0 : S.aux_sym_6643 e < S.aux_sym_6643 (u 1) := by
    have h : e = (u 0 / u 1 - a) * u 1 := by rw [he, sub_mul, div_mul_cancel₀ _ hu1]
    rw [h, map_mul, ha]; exact mul_lt_of_lt_one_left hp0 hc
  have hed : S.w d e < S.w d (u 1) := lt_of_derivation_lem_33 S d _ _ he0
  have ha0 : S.aux_sym_6643 a = 1 := by
    have h1 : a * u 1 = u 0 - e := by rw [he]; ring
    have h2 : S.aux_sym_6643 (a * u 1) = S.aux_sym_6643 (u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_eq aux_sym_3145.symm), aux_sym_3145]
    rw [map_mul] at h2
    exact mul_right_cancel₀ hp0.ne' (h2.trans (one_mul _).symm)
  have aux_sym_989 : 1 ≤ S.aux_sym_6643 (a + 1) := by
    have h1 : (a + 1) * u 1 = (u 0 + u 1) - e := by rw [he]; ring
    have h2 : S.aux_sym_6643 ((a + 1) * u 1) = S.aux_sym_6643 (u 0 + u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_le aux_sym_1561)]
    rw [map_mul] at h2
    rw [← mul_le_mul_iff_left₀ hp0, one_mul, h2]; exact aux_sym_1561
  have aux_sym_5150 : S.w d a = 1 := by rw [ha, alg_hom_eq_of_derivation_lem_13 S d c, ← ha, ha0]
  have aux_sym_7917 : 1 ≤ S.w d (a + 1) := by rw [aux_sym_4153, alg_hom_eq_of_derivation_lem_13 S d, ← aux_sym_4153]; exact aux_sym_989
  have h_step_38473 : S.w d (u 0) = S.w d (u 1) := by
    have h1 : u 0 = a * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, aux_sym_5150, one_mul]; exact hed),
      map_mul, aux_sym_5150, one_mul]
  have hsum : S.w d (u 0 + u 1) = S.w d ((a + 1) * u 1) := by
    have h1 : u 0 + u 1 = (a + 1) * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by
      rw [map_mul]; exact hed.trans_le ((one_mul _).symm.le.trans (mul_le_mul_left aux_sym_7917 _)))]
  apply le_antisymm (Valuation.map_add _ _ _)
  rw [h_step_38473, max_self, hsum, map_mul]
  exact (one_mul _).symm.le.trans (mul_le_mul_left aux_sym_7917 _)

theorem le_of_derivation_alg_hom_lem_3 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (hF0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hF : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (aux_sym_8976 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u) (hnn : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) (hN : ¬ aux_sym_7087 D S.aux_sym_6643 u)
    (h12 : max (S.aux_sym_6643 (u 0)) (S.aux_sym_6643 (u 1)) < aux_sym_4 S.aux_sym_6643 u)
    (hnb : ¬ (S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1) ∧ S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u ∧
      ∀ c : K, ¬ S.aux_sym_6643 (u 0 / u 1 - algebraMap K F c) < 1)) :
    ∃ X : F, S.aux_sym_6643 X = aux_sym_5734 D S.aux_sym_6643 S.δ0 u ∧ ∀ d, S.w d X ≤ aux_sym_5734 D (S.w d) (S.δ d) u := by
  have h_step_21031 : S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u := lt_of_le_of_lt (le_max_left _ _) h12
  have h_step_32508 : S.aux_sym_6643 (u 1) < aux_sym_4 S.aux_sym_6643 u := lt_of_le_of_lt (le_max_right _ _) h12
  obtain ⟨h3, -, hm0⟩ := lt_of_valuation_sum_lem_4 S.aux_sym_6643 u hu.eq h_step_21031 h_step_32508
  have h_step_12017 : S.aux_sym_6643 (u 0) < S.aux_sym_6643 (u 3) := h_step_21031.trans_eq h3.symm
  have h13 : S.aux_sym_6643 (u 1) < S.aux_sym_6643 (u 3) := h_step_32508.trans_eq h3.symm
  have aux_sym_1561 : S.aux_sym_6643 (u 1) ≤ S.aux_sym_6643 (u 0 + u 1) :=
    not_lt.mp fun h => hN ⟨hnn, h, hm0.trans_eq h3.symm⟩
  have hs0 : S.aux_sym_6643 (u 0 + u 1) = max (S.aux_sym_6643 (u 0)) (S.aux_sym_6643 (u 1)) := by
    rcases lt_or_ge (S.aux_sym_6643 (u 1)) (S.aux_sym_6643 (u 0)) with h | h
    · rw [Valuation.map_add_eq_of_lt_left _ h, max_eq_left h.le]
    · rw [max_eq_right h]
      exact le_antisymm ((Valuation.map_add _ _ _).trans (max_eq_right h).le) aux_sym_1561
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
  have hep : aux_sym_2 D S.aux_sym_6643 u = pp D S.aux_sym_6643 u c.1 c.2 := hc
  have hT := (hL.2.2.2.2.2 K F D u hu S.aux_sym_6643 S.δ0 q0 (lt_of_derivation_lem_130 S).1 S.aux_sym_1668 hF0 aux_sym_8976 hnn).2.1 hN
  obtain ⟨aux_sym_10642, -⟩ := of_valuation_derivation_lem_36 D S.aux_sym_6643 u hu c.1 c.2 h3 h12 hs0
  refine ⟨((u 0 + u 1) * (u c.1 * u c.2 * aux_sym_165 D (u c.1 / u c.2) ^ 7)) ^ 14 / u 3 ^ 42,
    ?_, fun d => ?_⟩
  · rw [aux_sym_10642, hT.2, hep]
  have h_step_38850 : S.w d (u 3) ≤ aux_sym_4 (S.w d) u :=
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have aux_sym_6653 := lt_of_derivation_lem_33 S d _ _ h_step_12017
  have aux_sym_1538 := lt_of_derivation_lem_33 S d _ _ h13
  obtain ⟨h_step_37123, -, -⟩ :=
    lt_of_valuation_sum_lem_4 (S.w d) u hu.eq (aux_sym_6653.trans_le h_step_38850) (aux_sym_1538.trans_le h_step_38850)
  have h_step_22681 : max (S.w d (u 0)) (S.w d (u 1)) < aux_sym_4 (S.w d) u := (max_lt aux_sym_6653 aux_sym_1538).trans_eq h_step_37123
  have aux_sym_4289 : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.aux_sym_6643 (u 0)) (S.aux_sym_6643 (u 1)) with h | h | h
    · have h' := lt_of_derivation_lem_33 S d _ _ h
      rw [Valuation.map_add_eq_of_lt_right _ h', max_eq_right h'.le]
    · obtain ⟨c0, hc0⟩ : ∃ c : K, S.aux_sym_6643 (u 0 / u 1 - algebraMap K F c) < 1 := by
        by_contra aux_sym_8036
        push Not at aux_sym_8036
        exact hnb ⟨h, h_step_21031, fun c => not_lt.mpr (aux_sym_8036 c)⟩
      exact eq_of_derivation_alg_hom_lem_25 S d u (hu.ne 1) c0 hc0 h aux_sym_1561
    · have h' := lt_of_derivation_lem_33 S d _ _ h
      rw [Valuation.map_add_eq_of_lt_left _ h', max_eq_left h'.le]
  obtain ⟨h_step_35170, aux_sym_799⟩ := of_valuation_derivation_lem_36 D (S.w d) u hu c.1 c.2 h_step_37123 h_step_22681 aux_sym_4289
  obtain ⟨h_step_29834, -, -⟩ := lt_of_derivation_lem hL u hu S q0 q hB hF0 hF hnn d
  have hpp : pp D (S.w d) u c.1 c.2 ≤ aux_sym_2 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  rw [h_step_35170, h_step_29834]
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
  refine le_max_of_le_left (le_max_of_le_right (le_of_le_of_eq ?_ aux_sym_799.symm))
  exact pow_le_pow_left' (mul_le_mul_right hpp _) 14

theorem finset_eq_lem_159 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Perm ι) :
    Finset.univ.sup (f ∘ σ) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := f ∘ σ) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem eq_of_valuation_lem_391 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u :=
  finset_eq_lem_159 (fun i => w (u i)) σ

theorem eq_of_valuation_derivation_lem_83 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [eq_of_valuation_lem_391]; rfl

theorem eq_of_valuation_derivation_lem_282 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  unfold aux_sym_2
  simp only [eq_of_valuation_derivation_lem_83]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem eq_of_valuation_derivation_lem_117 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_6 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = aux_sym_6 D w u := by
  unfold aux_sym_6
  rw [eq_of_valuation_derivation_lem_83, eq_of_valuation_derivation_lem_83]
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have aux_sym_7098 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  rw [s0, s1, s2, aux_sym_7098]
  exact max_comm _ _

theorem iff_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) :
    aux_sym_7087 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ aux_sym_7087 D w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    linear_combination h
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have aux_sym_7098 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  unfold aux_sym_7087
  rw [eq_of_valuation_derivation_lem_117, eq_of_valuation_derivation_lem_282]
  simp only [Function.comp_apply, s0, s1, aux_sym_7098]
  rw [hs, Valuation.map_neg]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩

theorem valuation_iff_of_derivation_lem (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q0 : F → F) (hF0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) :
    (AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u → AuxNs1402 D S.aux_sym_6643 S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)))) ∧
    ∀ w : Valuation F Γ, aux_sym_4 w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = aux_sym_4 w u ∧
      aux_sym_6 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = aux_sym_6 D w u ∧ aux_sym_2 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = aux_sym_2 D w u ∧
      (aux_sym_7087 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ aux_sym_7087 D w u) := by
  refine ⟨fun aux_sym_8976 => ?_, fun w => ⟨eq_of_valuation_lem_391 w u _, eq_of_valuation_derivation_lem_117 D w u,
    eq_of_valuation_derivation_lem_282 D w u _, iff_of_valuation_derivation_lem_2 u hu w⟩⟩
  have hR : aux_sym_5734 D S.aux_sym_6643 S.δ0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u :=
    (hL.2.1 K F D u hu S.aux_sym_6643 S.δ0 q0 (lt_of_derivation_lem_130 S).1 S.aux_sym_1668 hF0).2.1 _
  unfold AuxNs1402 at aux_sym_8976 ⊢
  intro τ E hE
  have hc : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∘ ⇑τ = u ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) * τ) := by
    rw [Equiv.Perm.coe_mul]; rfl
  rw [hc] at hE ⊢
  rw [hR]
  exact aux_sym_8976 _ E hE

theorem eq_of_derivation_lem_591 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  have e := D.leibniz (g / h) h
  rw [div_mul_cancel₀ g hh] at e
  simp only [smul_eq_mul] at e
  unfold aux_sym_165
  rw [e]
  field_simp
  ring

theorem lt_of_derivation_alg_hom_lem_4 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (hF0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hF : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (aux_sym_8976 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u) (hnn : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u)
    (aux_sym_3145 : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1)) (h_step_21031 : S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u)
    (hres : ∀ c : K, ¬ S.aux_sym_6643 (u 0 / u 1 - algebraMap K F c) < 1) :
    ¬ aux_sym_7087 D S.aux_sym_6643 u ∧ S.aux_sym_6643 (u 3) = aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u 2) = aux_sym_4 S.aux_sym_6643 u ∧
      S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1)) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ∧ aux_sym_2 D S.aux_sym_6643 u = pp D S.aux_sym_6643 u 1 3 ∧
      S.aux_sym_6643 ((aux_sym_165 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have aux_sym_8036 := hu.ne
  have h2 : S.aux_sym_6643 2 < 1 := (lt_of_derivation_lem_130 S).1
  obtain ⟨aux_sym_9572, aux_sym_10464, -⟩ := hL.2.2.2.2.2 K F D u hu S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 hF0 aux_sym_8976 hnn
  have h_step_39682 : S.aux_sym_6643 (u 0 + u 1) = S.aux_sym_6643 (u 1) := by
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have e : u 0 / u 1 + 1 = (u 0 + u 1) / u 1 := by field_simp [aux_sym_8036 1]
    rw [e, map_div₀] at hc
    refine le_antisymm ((S.aux_sym_6643.map_add _ _).trans (by rw [aux_sym_3145, max_self])) (not_lt.mp fun h => hc ?_)
    have h1 : S.aux_sym_6643 (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (aux_sym_8036 1)
    calc S.aux_sym_6643 (u 0 + u 1) / S.aux_sym_6643 (u 1) < S.aux_sym_6643 (u 1) / S.aux_sym_6643 (u 1) :=
          div_lt_div_of_pos_right h (zero_lt_iff.mpr h1)
      _ = 1 := div_self h1
  have hN : ¬ aux_sym_7087 D S.aux_sym_6643 u := fun h => (lt_irrefl _ (h_step_39682 ▸ h.2.1))
  obtain ⟨h_step_45983, h_step_10213⟩ := aux_sym_10464 hN
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.aux_sym_6643 (u i))
  have h_step_32508 : S.aux_sym_6643 (u 1) < aux_sym_4 S.aux_sym_6643 u := aux_sym_3145 ▸ h_step_21031
  have h23 : S.aux_sym_6643 (u 2 + u 3) < aux_sym_4 S.aux_sym_6643 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
    rw [e, Valuation.map_neg, h_step_39682]; exact h_step_32508
  have h_step_35558 : (Finset.univ.sup fun i => S.aux_sym_6643 (u i)) = aux_sym_4 S.aux_sym_6643 u := rfl
  rw [h_step_35558] at aux_sym_8999
  have h_step_16743 : S.aux_sym_6643 (u 2) = aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u 3) = aux_sym_4 S.aux_sym_6643 u := by
    fin_cases i0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at aux_sym_8999
    · exact absurd aux_sym_8999 (ne_of_gt h_step_21031)
    · exact absurd aux_sym_8999 (ne_of_gt h_step_32508)
    · refine ⟨aux_sym_8999.symm, ?_⟩
      have e : u 3 = -u 2 + (u 2 + u 3) := by ring
      rw [e, S.aux_sym_6643.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← aux_sym_8999]; exact h23),
        Valuation.map_neg, ← aux_sym_8999]
    · refine ⟨?_, aux_sym_8999.symm⟩
      have e : u 2 = -u 3 + (u 2 + u 3) := by ring
      rw [e, S.aux_sym_6643.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← aux_sym_8999]; exact h23),
        Valuation.map_neg, ← aux_sym_8999]
  obtain ⟨hu2, hu3⟩ := h_step_16743
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by rw [← hu3]; exact (Valuation.ne_zero_iff _).mpr (aux_sym_8036 3)
  have aux_sym_9897 : aux_sym_43 S.aux_sym_6643 u = S.aux_sym_6643 (u 1) / aux_sym_4 S.aux_sym_6643 u := by
    unfold aux_sym_43; rw [aux_sym_3145, max_self, hu2, hu3, max_self, min_eq_left h_step_32508.le]
  have hom : ∀ i j, aux_sym_165 D (u i / u j) = aux_sym_165 D (u i) - aux_sym_165 D (u j) := fun i j =>
    eq_of_derivation_lem_591 D (aux_sym_8036 i) (aux_sym_8036 j)
  have hpp : ∀ i j, pp D S.aux_sym_6643 u i j =
      S.aux_sym_6643 (u i) * S.aux_sym_6643 (u j) * S.aux_sym_6643 (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ^ 7 / aux_sym_4 S.aux_sym_6643 u ^ 2 := by
    intro i j; unfold pp; rw [hom, map_mul, map_mul, map_pow]
  set x := S.aux_sym_6643 (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)) with hx
  set y := S.aux_sym_6643 (aux_sym_165 D (u 2) - aux_sym_165 D (u 3)) with hy
  set m := S.aux_sym_6643 (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) with hm
  set Q := max m (max x y) with hQ
  have aux_sym_7299 : ∀ i, S.aux_sym_6643 (aux_sym_165 D (u i) - aux_sym_165 D (u 3)) ≤ Q := by
    intro i
    fin_cases i
    · have e : aux_sym_165 D (u 0) - aux_sym_165 D (u 3) = (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)) + (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) := by
        ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact S.aux_sym_6643.map_add_le ((le_max_left x y).trans (le_max_right _ _)) (le_max_left _ _)
    · exact le_max_left _ _
    · exact (le_max_right x y).trans (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact zero_le
  have h_step_29109 : ∀ i j, S.aux_sym_6643 (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ≤ Q := by
    intro i j
    have e : aux_sym_165 D (u i) - aux_sym_165 D (u j) =
        (aux_sym_165 D (u i) - aux_sym_165 D (u 3)) - (aux_sym_165 D (u j) - aux_sym_165 D (u 3)) := by ring
    rw [e]; exact S.aux_sym_6643.map_sub_le (aux_sym_7299 i) (aux_sym_7299 j)
  have h_step_9400 : ∀ i j, S.aux_sym_6643 (u i) * S.aux_sym_6643 (u j) = S.aux_sym_6643 (u 1) * aux_sym_4 S.aux_sym_6643 u →
      pp D S.aux_sym_6643 u i j = aux_sym_43 S.aux_sym_6643 u * S.aux_sym_6643 (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ^ 7 := by
    intro i j h
    rw [hpp, h, aux_sym_9897, mul_div_right_comm, sq, mul_div_mul_right _ _ aux_sym_6804]
  have hdiag : ∀ i, pp D S.aux_sym_6643 u i i = 0 := by
    intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_div]
  have hswap : ∀ i j, pp D S.aux_sym_6643 u i j = pp D S.aux_sym_6643 u j i := by
    intro i j; rw [hpp, hpp, S.aux_sym_6643.map_sub_swap, mul_comm (S.aux_sym_6643 (u i))]
  have hb01 : pp D S.aux_sym_6643 u 0 1 ≤ max (aux_sym_6 D S.aux_sym_6643 u) (aux_sym_43 S.aux_sym_6643 u * Q ^ 7) :=
    le_max_of_le_left (le_max_left _ _)
  have h_step_48799 : pp D S.aux_sym_6643 u 2 3 ≤ max (aux_sym_6 D S.aux_sym_6643 u) (aux_sym_43 S.aux_sym_6643 u * Q ^ 7) :=
    le_max_of_le_left (le_max_right _ _)
  have hbc : ∀ i j, S.aux_sym_6643 (u i) * S.aux_sym_6643 (u j) = S.aux_sym_6643 (u 1) * aux_sym_4 S.aux_sym_6643 u →
      pp D S.aux_sym_6643 u i j ≤ max (aux_sym_6 D S.aux_sym_6643 u) (aux_sym_43 S.aux_sym_6643 u * Q ^ 7) := by
    intro i j h
    rw [h_step_9400 i j h]
    exact le_max_of_le_right (mul_le_mul_right (pow_le_pow_left₀ zero_le (h_step_29109 i j) 7) _)
  have hbound : ∀ i j, pp D S.aux_sym_6643 u i j ≤ max (aux_sym_6 D S.aux_sym_6643 u) (aux_sym_43 S.aux_sym_6643 u * Q ^ 7) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (rw [hdiag]; exact zero_le)
      | exact hb01
      | exact h_step_48799
      | (rw [hswap]; exact hb01)
      | (rw [hswap]; exact h_step_48799)
      | exact hbc _ _ (by simp only [aux_sym_3145, hu2, hu3, mul_comm])
  have h_step_54719 : aux_sym_2 D S.aux_sym_6643 u ≤ aux_sym_43 S.aux_sym_6643 u * Q ^ 7 := by
    have h' : aux_sym_2 D S.aux_sym_6643 u ≤ max (aux_sym_6 D S.aux_sym_6643 u) (aux_sym_43 S.aux_sym_6643 u * Q ^ 7) :=
      Finset.sup_le (s := Finset.univ) (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
        (fun c _ => hbound c.1 c.2)
    rcases le_max_iff.mp h' with h'' | h''
    · exact absurd h'' (not_le.mpr hnn)
    · exact h''
  have h_step_19931 : aux_sym_43 S.aux_sym_6643 u ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one' h_step_45983.le h_step_45983.le
  have h_step_55260 : x ^ 7 < aux_sym_2 D S.aux_sym_6643 u := by
    by_contra h; rw [not_lt] at h
    have h_step_35373 : pp D S.aux_sym_6643 u 0 1 = aux_sym_43 S.aux_sym_6643 u ^ 2 * x ^ 7 := by
      rw [hx, hpp, aux_sym_3145, aux_sym_9897, div_pow, ← sq, mul_div_right_comm]
    have : aux_sym_43 S.aux_sym_6643 u ^ 2 * aux_sym_2 D S.aux_sym_6643 u ≤ aux_sym_6 D S.aux_sym_6643 u :=
      (mul_le_mul_right h _).trans (h_step_35373 ▸ le_max_left _ _)
    exact absurd aux_sym_9572 (not_lt.mpr this)
  have h_step_26300 : y ^ 7 < aux_sym_2 D S.aux_sym_6643 u := by
    have h_step_33999 : pp D S.aux_sym_6643 u 2 3 = y ^ 7 := by
      rw [hy, hpp, hu2, hu3, ← sq, mul_div_right_comm, div_self (pow_ne_zero 2 aux_sym_6804), one_mul]
    calc y ^ 7 = pp D S.aux_sym_6643 u 2 3 := h_step_33999.symm
      _ ≤ aux_sym_6 D S.aux_sym_6643 u := le_max_right _ _
      _ < aux_sym_43 S.aux_sym_6643 u ^ 2 * aux_sym_2 D S.aux_sym_6643 u := aux_sym_9572
      _ ≤ aux_sym_2 D S.aux_sym_6643 u := mul_le_of_le_one_left' h_step_19931
  have h_step_45109 : aux_sym_43 S.aux_sym_6643 u * Q ^ 7 ≤ Q ^ 7 := mul_le_of_le_one_left' h_step_45983.le
  have h_step_25260 : max x y < m := by
    by_contra h; rw [not_lt] at h
    have hQ' : Q ≤ max x y := max_le h le_rfl
    rcases le_max_iff.mp hQ' with h' | h'
    · exact absurd (h_step_54719.trans (h_step_45109.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr h_step_55260)
    · exact absurd (h_step_54719.trans (h_step_45109.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr h_step_26300)
  have h_step_30683 : Q = m := max_eq_left h_step_25260.le
  have h_step_51960 : pp D S.aux_sym_6643 u 1 3 = aux_sym_43 S.aux_sym_6643 u * m ^ 7 := h_step_9400 1 3 (by rw [hu3])
  have hep : aux_sym_2 D S.aux_sym_6643 u = pp D S.aux_sym_6643 u 1 3 := by
    refine le_antisymm ?_ ?_
    · rw [h_step_51960, ← h_step_30683]; exact h_step_54719
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
        (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  refine ⟨hN, hu3, hu2, ?_, hep, ?_⟩
  · rw [hom, hom, ← hx, ← hm]; exact (le_max_left x y).trans_lt h_step_25260
  · rw [h_step_10213, hep, h_step_51960, map_pow, map_mul, map_pow, map_pow, map_div₀, h_step_39682, hu3, ← aux_sym_9897, hom,
      ← hm]
    congr 1
    rw [sq]
    ac_rfl

theorem aux_eq_lem_10856 (A m o : Γ) (hA : A ≠ 0) :
    m * A * o ^ 7 / A ^ 2 = m / A * o ^ 7 := by
  rw [div_eq_iff (pow_ne_zero 2 hA), eq_comm]
  have h : m / A * o ^ 7 * A ^ 2 = m * A * o ^ 7 * (A⁻¹ * A) := by
    rw [div_eq_mul_inv, pow_two]; ac_rfl
  rw [h, inv_mul_cancel₀ hA, mul_one]

theorem aux_eq_lem_3766 (o r : Γ) : (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 = (r * o ^ 7) ^ 2 * r ^ 7 := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem aux_le_lem_6116 (o r e c : Γ) (hc : c ≠ 0) (he : r * o ^ 7 ≤ e) (h_step_36781 : c ≤ r) :
    (o ^ 7 * r ^ 2) ^ 14 ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := by
  have h : (o ^ 7 * r ^ 2) ^ 2 ≤ r ^ 7 * e ^ 2 / c ^ 5 := by
    rw [le_div_iff₀ (pow_pos (zero_lt_iff.mpr hc) 5)]
    calc (o ^ 7 * r ^ 2) ^ 2 * c ^ 5 ≤ (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 :=
          mul_le_mul_right (pow_le_pow_left' h_step_36781 5) _
      _ = (r * o ^ 7) ^ 2 * r ^ 7 := aux_eq_lem_3766 o r
      _ ≤ e ^ 2 * r ^ 7 := mul_le_mul_left (pow_le_pow_left' he 2) _
      _ = r ^ 7 * e ^ 2 := mul_comm _ _
  calc (o ^ 7 * r ^ 2) ^ 14 = ((o ^ 7 * r ^ 2) ^ 2) ^ 7 := by rw [← pow_mul]
    _ ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := pow_le_pow_left' h 7

theorem eq_of_derivation_lem_284 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    aux_sym_165 D (a / c) = aux_sym_165 D (a / b) + aux_sym_165 D (b / c) := by
  have hab : a / c = a / b * (b / c) := by field_simp
  have h1 : a / b ≠ 0 := div_ne_zero ha hb
  have h2 : b / c ≠ 0 := div_ne_zero hb hc
  unfold aux_sym_165
  rw [hab, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem le_of_derivation_alg_hom_lem_14 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (hF0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hF : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (aux_sym_8976 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u) (hnn : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u)
    (aux_sym_3145 : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1)) (h_step_21031 : S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u)
    (hres : ∀ c : K, ¬ S.aux_sym_6643 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : ¬ S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d ((aux_sym_165 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ aux_sym_5734 D (S.w d) (S.δ d) u := by
  obtain ⟨-, h3, h2, hom, -, -⟩ :=
    lt_of_derivation_alg_hom_lem_4 hL u hu S q0 q hB hF0 hF aux_sym_8976 hnn aux_sym_3145 h_step_21031 hres
  rw [(lt_of_derivation_lem hL u hu S q0 q hB hF0 hF hnn d).1]
  have aux_sym_8036 := hu.ne
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_12017 : S.w d (u 0) < S.w d (u 3) := lt_of_derivation_lem_33 S d _ _ (by rw [h3]; exact h_step_21031)
  have h13 : S.w d (u 1) < S.w d (u 3) :=
    lt_of_derivation_lem_33 S d _ _ (by rw [h3, ← aux_sym_3145]; exact h_step_21031)
  have h_step_32407 : S.w d (u 0) < S.w d (u 2) := lt_of_derivation_lem_33 S d _ _ (by rw [h2]; exact h_step_21031)
  have h12 : S.w d (u 1) < S.w d (u 2) :=
    lt_of_derivation_lem_33 S d _ _ (by rw [h2, ← aux_sym_3145]; exact h_step_21031)
  have h_step_35520 : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, max_eq_right h.le]
    · exact le_antisymm ((S.w d).map_add _ _) (by rw [max_eq_right h.le]; exact not_lt.mp hd)
    · rw [(S.w d).map_add_eq_of_lt_left h, max_eq_left h.le]
  have h_step_49251 : S.w d (u 0 + u 1) < S.w d (u 3) := by rw [h_step_35520]; exact max_lt h_step_12017 h13
  have aux_sym_4074 : S.w d (u 0 + u 1) < S.w d (u 2) := by rw [h_step_35520]; exact max_lt h_step_32407 h12
  have h23 : S.w d (u 2) = S.w d (u 3) := by
    have he : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    by_contra h23
    rcases lt_or_gt_of_ne h23 with h | h
    · have h' := (S.w d).map_add_eq_of_lt_right h
      rw [he, Valuation.map_neg] at h'
      exact h_step_49251.ne h'
    · have h' := (S.w d).map_add_eq_of_lt_left h
      rw [he, Valuation.map_neg] at h'
      exact aux_sym_4074.ne h'
  have hA : aux_sym_4 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact h_step_12017.le
      · exact h13.le
      · exact h23.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (aux_sym_8036 3)
  have h_step_24108 : S.w d (aux_sym_165 D (u 0 / u 3)) = S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [eq_of_derivation_lem_284 D (u 0) (u 1) (u 3) (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 3)]
    exact (S.w d).map_add_eq_of_lt_right (lt_of_derivation_lem_33 S d _ _ hom)
  have hpp : ∃ i, S.w d (u i) = S.w d (u 0 + u 1) ∧
      S.w d (aux_sym_165 D (u i / u 3)) = S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rcases le_or_gt (S.w d (u 0)) (S.w d (u 1)) with h | h
    · exact ⟨1, by rw [h_step_35520, max_eq_right h], rfl⟩
    · exact ⟨0, by rw [h_step_35520, max_eq_left h.le], h_step_24108⟩
  have hep : S.w d (u 0 + u 1) / S.w d (u 3) * S.w d (aux_sym_165 D (u 1 / u 3)) ^ 7 ≤
      aux_sym_2 D (S.w d) u := by
    obtain ⟨i, hi1, aux_sym_3241⟩ := hpp
    have hle : pp D (S.w d) u i 3 ≤ aux_sym_2 D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (i, 3))
    refine le_of_eq_of_le ?_ hle
    rw [← aux_eq_lem_10856 _ _ _ hu3]
    simp only [pp, map_mul, map_pow, hi1, aux_sym_3241, hA]
  have hpos : 0 < min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) :=
    lt_min (lt_of_le_of_lt' (le_max_right _ _)
        (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 1))))
      (lt_of_le_of_lt' (le_max_right _ _) (zero_lt_iff.mpr hu3))
  have h_step_48665 : aux_sym_43 (S.w d) u ≠ 0 := by
    unfold aux_sym_43
    rw [hA]
    exact div_ne_zero hpos.ne' hu3
  have aux_sym_9897 : aux_sym_43 (S.w d) u ≤ S.w d (u 0 + u 1) / S.w d (u 3) := by
    unfold aux_sym_43
    rw [hA, ← h_step_35520]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr hu3)).mpr (min_le_left _ _)
  rw [aux_sym_5167.aux_sym_6426.aux_sym_5278]
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  rw [hA]
  exact aux_le_lem_6116 _ _ _ _ h_step_48665 hep aux_sym_9897

theorem aux_lt_lem_945 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  by_contra hh
  push Not at hh
  have := mul_le_mul_right hh c⁻¹
  rw [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at this
  exact absurd this (not_le.mpr h)

theorem aux_lt_lem_372 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra hh
  push Not at hh
  exact absurd (mul_le_mul_left hh c) (not_le.mpr h)

theorem aux_lt_lem_107 {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [pow_two, pow_two]
  exact lt_of_le_of_lt (mul_le_mul_left h.le a) (aux_lt_lem_945 hb h)

theorem aux_eq_lem_11649 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) :=
  inv_eq_of_mul_eq_one_right (by rw [aux_lem_581, aux_eq_lem_117]; congr 1 <;> ring)

theorem aux_lt_lem_865 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a < b) (aux_sym_1338 : aux_sym_9748 a = aux_sym_9748 b) :
    aux_sym_6360 a < aux_sym_6360 b := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3309 a ha
  obtain ⟨y, j, rfl⟩ := aux_eq_lem_3309 b hb
  simp only [aux_lem_11150, neg_inj] at aux_sym_1338
  subst aux_sym_1338
  simp only [aux_eq_lem_14351]
  by_contra hc
  push Not at hc
  exact absurd ((aux_lem_19054 y x k k).mpr (hc.lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)) (not_le.mpr h)

theorem eq_of_derivation_lem_373 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : aux_sym_198 D δ q x y = aux_sym_198 D δ q y x := by
  simp only [aux_sym_198, aux_sym_4775, symbol]; ring

theorem eq_of_derivation_lem_61 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  simp only [aux_sym_165, map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_564 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x * y) = aux_sym_165 D x + aux_sym_165 D y := by
  simp only [aux_sym_165, Derivation.leibniz, smul_eq_mul]; field_simp; ring

theorem eq_of_derivation_lem_231 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_4775 D δ x y = δ x / (2 * x) * aux_sym_165 D y - δ y / (2 * y) * aux_sym_165 D x := by
  simp only [aux_sym_4775, symbol, aux_sym_165]; field_simp

theorem eq_zero_of_valuation_lem_31 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : aux_sym_49 2 w δ) :
    δ 0 = 0 := by
  have := ha.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)

theorem le_of_valuation_lem_390 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : aux_sym_49 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := ha.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  rwa [sub_self, zero_sub, Valuation.map_neg] at this

theorem le_of_valuation_lem_201 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := eq_zero_of_valuation_lem_31 ha
  have h1 := le_of_valuation_lem_390 ha
  have := ha.add 1 (-1)
  rw [add_neg_cancel, h0, map_one, Valuation.map_neg, map_one, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1

theorem le_of_valuation_lem_491 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : aux_sym_49 2 w δ) (h : F) (hh : w h ≤ 1) : w (δ (1 + h) - δ h) ≤ w 2 := by
  have := ha.add 1 h
  rw [map_one, max_eq_left hh, mul_one] at this
  have e : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
  rw [e]
  exact Valuation.map_add_le _ this (le_of_valuation_lem_390 ha)

theorem le_of_valuation_lem_112 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y)) ≤ 1 := by
  have e : δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y) =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) := by field_simp; ring
  have hd : w (2 * (x * y)) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 (mul_ne_zero hx hy))
  rw [e, map_div₀, div_le_one₀ (zero_lt_iff.mpr hd), map_mul, map_mul]
  exact ha.mul x y

theorem eq_of_valuation_derivation_lem_280 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ q : F → F) (hap : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (h_step_43374 : ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      w (aux_sym_198 D δ q (x * z) y - aux_sym_198 D δ q x y - aux_sym_198 D δ q z y) ≤
        w 2 * max (size D w δ x y) (size D w δ z y) ^ 2 ∧
      w (aux_sym_198 D δ q (-1) y - aux_sym_165 D y ^ 2) ≤ w 2 * w (aux_sym_165 D y) ^ 2 ∧
      w (aux_sym_198 D δ q y y - aux_sym_165 D y ^ 2) ≤ w 2 * w (aux_sym_165 D y) ^ 2 ∧ (w y ≤ 1 → w (1 + y) = 1 →
        w ((1 + y) ^ 2 * aux_sym_198 D δ q x (1 + y) - y ^ 2 * aux_sym_198 D δ q x y -
          y * aux_sym_165 D x * (aux_sym_165 D y - aux_sym_165 D x)) ≤
          w 2 * max (w (aux_sym_4775 D δ x (1 + y))) (w (aux_sym_165 D x)) * w (aux_sym_165 D x)))
    (U h : F) (hU : U ≠ 0) (hh : h ≠ 0) (h2 : (2 : F) ≠ 0) (h_step_23650 : w h < 1)
    (h_step_13140 : w (1 + h) = 1) (hla : aux_sym_165 D U ≠ 0) (h2h : w 2 < w h)
    (hD1 : w (D h) * w (aux_sym_165 D U) < w h * w (aux_sym_165 D U) ^ 2)
    (aux_sym_8433 : w (D h) ^ 2 < w h * w (aux_sym_165 D U) ^ 2)
    (hneg : w h * w (aux_sym_4775 D δ U (h * -U)) ^ 2 < w (aux_sym_165 D U) ^ 2) :
    w (aux_sym_198 D δ q (-U) (U * (1 + h))) = w h * w (aux_sym_165 D U) ^ 2 := by
  have h_step_16362 : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have h_step_53311 : w (aux_sym_165 D U) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have h_step_40531 : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at h_step_13140; exact zero_ne_one h_step_13140
  have h_step_25206 : -U ≠ 0 := neg_ne_zero.mpr hU
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h_step_49874 : w h ≤ 1 := h_step_23650.le
  have aux_sym_5848 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have aux_sym_7560 : w h * w (aux_sym_165 D U) ^ 2 ≤ w (aux_sym_165 D U) ^ 2 := mul_le_of_le_one_left' h_step_49874
  have h_step_44293 : w (D h) ≤ w (aux_sym_165 D U) :=
    (lt_of_pow_lt_pow_left' 2 (aux_sym_8433.trans_le aux_sym_7560)).le
  have h_step_7046 : w 2 * w (aux_sym_165 D U) ^ 2 < w h * w (aux_sym_165 D U) ^ 2 := by
    have := aux_lt_lem_945 (pow_ne_zero 2 h_step_53311) h2h
    rwa [mul_comm _ (w 2), mul_comm _ (w h)] at this
  have h_step_28323 : w h ^ 2 * w (aux_sym_165 D U) ^ 2 < w h * w (aux_sym_165 D U) ^ 2 := by
    have := aux_lt_lem_945 (mul_ne_zero h_step_16362 (pow_ne_zero 2 h_step_53311)) h_step_23650
    rw [mul_one] at this
    calc w h ^ 2 * w (aux_sym_165 D U) ^ 2 = w h * w (aux_sym_165 D U) ^ 2 * w h := by rw [pow_two (w h)]; ac_rfl
      _ < _ := this
  have hj : w (h * aux_sym_4775 D δ U (h * -U)) < w (aux_sym_165 D U) := by
    apply lt_of_pow_lt_pow_left' 2
    rw [map_mul, mul_pow]
    calc w h ^ 2 * w (aux_sym_4775 D δ U (h * -U)) ^ 2 = w h * (w h * w (aux_sym_4775 D δ U (h * -U)) ^ 2) := by
          rw [pow_two (w h)]; ac_rfl
      _ ≤ w h * w (aux_sym_4775 D δ U (h * -U)) ^ 2 := mul_le_of_le_one_left' h_step_49874
      _ < _ := hneg
  have aux_sym_4153 : w (δ (-1) / (2 * -1)) ≤ 1 := by
    rw [map_div₀,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 hm1))),
      map_mul, Valuation.map_neg, map_one, mul_one]
    exact le_of_valuation_lem_201 hap
  have eA := le_of_valuation_lem_112 hap h2 hm1 hU
  rw [neg_one_mul] at eA
  have eB := le_of_valuation_lem_112 hap h2 hh h_step_25206
  obtain ⟨c1, hc1⟩ : ∃ c : F, c = δ (-1) / (2 * -1) +
      (δ (-U) / (2 * -U) - δ (-1) / (2 * -1) - δ U / (2 * U)) := ⟨_, rfl⟩
  obtain ⟨c2, aux_sym_514⟩ : ∃ c : F, c = c1 +
      (δ (h * -U) / (2 * (h * -U)) - δ h / (2 * h) - δ (-U) / (2 * -U)) := ⟨_, rfl⟩
  have h_step_44656 : w c1 ≤ 1 := by rw [hc1]; exact Valuation.map_add_le _ aux_sym_4153 eA
  have h_step_38282 : w c2 ≤ 1 := by rw [aux_sym_514]; exact Valuation.map_add_le _ h_step_44656 eB
  have aux_sym_801 : h * aux_sym_4775 D δ (-U) h - h * aux_sym_4775 D δ U (h * -U) = c1 * D h + h * c2 * aux_sym_165 D U := by
    rw [aux_sym_514, hc1, eq_of_derivation_lem_231 D δ h2 h_step_25206 hh, eq_of_derivation_lem_231 D δ h2 hU (mul_ne_zero hh h_step_25206),
      eq_of_derivation_lem_564 D hh h_step_25206, eq_of_derivation_lem_61]
    simp only [aux_sym_165]
    field_simp
    ring
  have hM : w (h * aux_sym_4775 D δ (-U) h - h * aux_sym_4775 D δ U (h * -U)) ≤ max (w (D h)) (w h * w (aux_sym_165 D U)) := by
    rw [aux_sym_801]
    apply Valuation.map_add_le
    · rw [map_mul]; exact (mul_le_of_le_one_left' h_step_44656).trans (le_max_left _ _)
    · rw [map_mul, map_mul]
      refine le_trans ?_ (le_max_right _ _)
      calc w h * w c2 * w (aux_sym_165 D U) = w c2 * (w h * w (aux_sym_165 D U)) := by ac_rfl
        _ ≤ w h * w (aux_sym_165 D U) := mul_le_of_le_one_left' h_step_38282
  have h_step_7713 : max (w (D h)) (w h * w (aux_sym_165 D U)) ≤ w (aux_sym_165 D U) :=
    max_le h_step_44293 (mul_le_of_le_one_left' h_step_49874)
  have hM2 : max (w (D h)) (w h * w (aux_sym_165 D U)) ^ 2 < w h * w (aux_sym_165 D U) ^ 2 := by
    rcases le_total (w (D h)) (w h * w (aux_sym_165 D U)) with hc | hc
    · rw [max_eq_right hc, mul_pow]; exact h_step_28323
    · rw [max_eq_left hc]; exact aux_sym_8433
  have hT : w (h * aux_sym_4775 D δ (-U) h) ≤ w (aux_sym_165 D U) := by
    have e : h * aux_sym_4775 D δ (-U) h =
        (h * aux_sym_4775 D δ (-U) h - h * aux_sym_4775 D δ U (h * -U)) + h * aux_sym_4775 D δ U (h * -U) := by ring
    rw [e]; exact Valuation.map_add_le _ (hM.trans h_step_7713) hj.le
  have aux_sym_10464 : w ((h * aux_sym_4775 D δ (-U) h) ^ 2) < w h * w (aux_sym_165 D U) ^ 2 := by
    have e : (h * aux_sym_4775 D δ (-U) h) ^ 2 = (h * aux_sym_4775 D δ U (h * -U)) ^ 2 +
        (2 * (h * aux_sym_4775 D δ U (h * -U)) * (h * aux_sym_4775 D δ (-U) h - h * aux_sym_4775 D δ U (h * -U)) +
          (h * aux_sym_4775 D δ (-U) h - h * aux_sym_4775 D δ U (h * -U)) ^ 2) := by ring
    rw [e]
    apply Valuation.map_add_lt
    · rw [Valuation.map_pow, Valuation.map_mul, mul_pow]
      have := aux_lt_lem_945 h_step_16362 hneg
      calc w h ^ 2 * w (aux_sym_4775 D δ U (h * -U)) ^ 2 = w h * (w h * w (aux_sym_4775 D δ U (h * -U)) ^ 2) := by
            rw [pow_two (w h)]; ac_rfl
        _ < _ := this
    · apply Valuation.map_add_lt
      · rw [Valuation.map_mul w (2 * (h * aux_sym_4775 D δ U (h * -U))),
          Valuation.map_mul w 2 (h * aux_sym_4775 D δ U (h * -U))]
        refine lt_of_le_of_lt ?_ h_step_7046
        rw [mul_assoc, pow_two]
        exact mul_le_mul_right (mul_le_mul' hj.le (hM.trans h_step_7713)) _
      · rw [Valuation.map_pow]; exact lt_of_le_of_lt (pow_le_pow_left' hM 2) hM2
  have h_step_38518 : (1 + h) * aux_sym_4775 D δ (-U) (1 + h) - h * aux_sym_4775 D δ (-U) h =
      -((δ (1 + h) - δ h) / 2) * aux_sym_165 D U := by
    rw [eq_of_derivation_lem_231 D δ h2 h_step_25206 h_step_40531, eq_of_derivation_lem_231 D δ h2 h_step_25206 hh, eq_of_derivation_lem_61]
    simp only [aux_sym_165, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hJ1 : w (aux_sym_4775 D δ (-U) (1 + h)) ≤ w (aux_sym_165 D U) := by
    have hd : w ((1 + h) * aux_sym_4775 D δ (-U) (1 + h) - h * aux_sym_4775 D δ (-U) h) ≤ w (aux_sym_165 D U) := by
      rw [h_step_38518, map_mul, Valuation.map_neg, map_div₀]
      refine mul_le_of_le_one_left' ?_
      rw [div_le_one₀ (zero_lt_iff.mpr aux_sym_5848)]
      exact le_of_valuation_lem_491 hap h h_step_49874
    have e : (1 + h) * aux_sym_4775 D δ (-U) (1 + h) =
        ((1 + h) * aux_sym_4775 D δ (-U) (1 + h) - h * aux_sym_4775 D δ (-U) h) + h * aux_sym_4775 D δ (-U) h := by ring
    have := Valuation.map_add_le w hd hT
    rwa [← e, map_mul, h_step_13140, one_mul] at this
  have h_step_6214 : w (aux_sym_4775 D δ U (-U)) ≤ w (aux_sym_165 D U) := by
    have e : aux_sym_4775 D δ U (-U) = -(c1 * aux_sym_165 D U) := by
      rw [hc1, eq_of_derivation_lem_231 D δ h2 hU h_step_25206, eq_of_derivation_lem_61]; ring
    rw [e, Valuation.map_neg, map_mul]; exact mul_le_of_le_one_left' h_step_44656
  have hom1 : aux_sym_165 D (-1 : F) = 0 := by simp [aux_sym_165]
  have h_step_29992 : w (aux_sym_4775 D δ (-1) U) ≤ w (aux_sym_165 D U) := by
    rw [eq_of_derivation_lem_231 D δ h2 hm1 hU, hom1, mul_zero, sub_zero, map_mul]
    exact mul_le_of_le_one_left' aux_sym_4153
  have h_step_21458 : aux_sym_4775 D δ U U = 0 := by simp [aux_sym_4775, symbol]
  have h_step_27322 : w (aux_sym_4775 D δ (1 + h) (-U)) ≤ w (aux_sym_165 D U) := by
    have e : aux_sym_4775 D δ (1 + h) (-U) = -aux_sym_4775 D δ (-U) (1 + h) := by simp only [aux_sym_4775, symbol]; ring
    rw [e, Valuation.map_neg]; exact hJ1
  have h_step_7968 : w (aux_sym_165 D (1 + h)) ≤ w (aux_sym_165 D U) := by
    rw [aux_sym_165, map_div₀, h_step_13140, div_one, map_add, Derivation.map_one_eq_zero, zero_add]; exact h_step_44293
  have hs1 : max (size D w δ U (-U)) (size D w δ (1 + h) (-U)) ≤ w (aux_sym_165 D U) := by
    simp only [size, eq_of_derivation_lem_61]
    exact max_le (max_le h_step_6214 (max_le le_rfl le_rfl)) (max_le h_step_27322 (max_le h_step_7968 le_rfl))
  have aux_sym_4074 : max (size D w δ (-1) U) (size D w δ U U) ≤ w (aux_sym_165 D U) := by
    simp only [size, hom1, h_step_21458, map_zero]
    exact max_le (max_le h_step_29992 (max_le zero_le le_rfl)) (max_le zero_le (max_le le_rfl le_rfl))
  have hsq : ∀ m : Γ, m ≤ w (aux_sym_165 D U) → w 2 * m ^ 2 < w h * w (aux_sym_165 D U) ^ 2 := fun m hm =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' hm 2) _) h_step_7046
  have aux_sym_10071 := (h_step_43374 U (-U) (1 + h) hU h_step_25206 h_step_40531).1
  have aux_sym_1732 := (h_step_43374 (-1) U U hm1 hU hU).1
  have L2 := (h_step_43374 1 U 1 one_ne_zero hU one_ne_zero).2.1
  have aux_sym_6390 := (h_step_43374 1 U 1 one_ne_zero hU one_ne_zero).2.2.1
  have aux_sym_1764 := (h_step_43374 (-U) h 1 h_step_25206 hh one_ne_zero).2.2.2 h_step_49874 h_step_13140
  rw [eq_of_derivation_lem_61] at aux_sym_1764
  have aux_sym_4936 : (1 + h) ^ 2 * aux_sym_198 D δ q (-U) (U * (1 + h)) + h * aux_sym_165 D U ^ 2 =
      (h * aux_sym_4775 D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((aux_sym_198 D δ q (U * (1 + h)) (-U) - aux_sym_198 D δ q U (-U) - aux_sym_198 D δ q (1 + h) (-U)) +
          (aux_sym_198 D δ q (-1 * U) U - aux_sym_198 D δ q (-1) U - aux_sym_198 D δ q U U) +
          (aux_sym_198 D δ q (-1) U - aux_sym_165 D U ^ 2) + (aux_sym_198 D δ q U U - aux_sym_165 D U ^ 2) + 2 * aux_sym_165 D U ^ 2) +
        ((1 + h) ^ 2 * aux_sym_198 D δ q (-U) (1 + h) - h ^ 2 * aux_sym_198 D δ q (-U) h -
          h * aux_sym_165 D U * (aux_sym_165 D h - aux_sym_165 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * aux_sym_165 D U ^ 2 + h * aux_sym_165 D U * D h + aux_sym_165 D U * D h) := by
    have aux_sym_741 : aux_sym_198 D δ q (U * (1 + h)) (-U) = aux_sym_198 D δ q (-U) (U * (1 + h)) :=
      eq_of_derivation_lem_373 D δ q _ _
    have aux_sym_3044 : aux_sym_198 D δ q U (-U) = aux_sym_198 D δ q (-1 * U) U := by
      rw [neg_one_mul]; exact eq_of_derivation_lem_373 D δ q _ _
    have cc : aux_sym_198 D δ q (1 + h) (-U) = aux_sym_198 D δ q (-U) (1 + h) :=
      eq_of_derivation_lem_373 D δ q _ _
    have cF : aux_sym_198 D δ q (-U) h = aux_sym_4775 D δ (-U) h ^ 2 + q (-U) / (-U) ^ 2 * aux_sym_165 D h ^ 2 +
        q h / h ^ 2 * aux_sym_165 D U ^ 2 + aux_sym_165 D U * aux_sym_165 D h := by
      rw [aux_sym_198, eq_of_derivation_lem_61]
    rw [aux_sym_741, aux_sym_3044, cc, cF]
    simp only [aux_sym_165]
    field_simp
    ring
  have hR : w ((1 + h) ^ 2 *
        ((aux_sym_198 D δ q (U * (1 + h)) (-U) - aux_sym_198 D δ q U (-U) - aux_sym_198 D δ q (1 + h) (-U)) +
          (aux_sym_198 D δ q (-1 * U) U - aux_sym_198 D δ q (-1) U - aux_sym_198 D δ q U U) +
          (aux_sym_198 D δ q (-1) U - aux_sym_165 D U ^ 2) + (aux_sym_198 D δ q U U - aux_sym_165 D U ^ 2) + 2 * aux_sym_165 D U ^ 2) +
        ((1 + h) ^ 2 * aux_sym_198 D δ q (-U) (1 + h) - h ^ 2 * aux_sym_198 D δ q (-U) h -
          h * aux_sym_165 D U * (aux_sym_165 D h - aux_sym_165 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * aux_sym_165 D U ^ 2 + h * aux_sym_165 D U * D h + aux_sym_165 D U * D h) <
      w h * w (aux_sym_165 D U) ^ 2 := by
    have hb := hsq (w (aux_sym_165 D U)) le_rfl
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
      (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_pow, h_step_13140, one_pow, one_mul]
      refine lt_of_le_of_lt ?_ hb
      refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
        (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
      · exact aux_sym_10071.trans (mul_le_mul_right (pow_le_pow_left' hs1 2) _)
      · exact aux_sym_1732.trans (mul_le_mul_right (pow_le_pow_left' aux_sym_4074 2) _)
      · exact L2
      · exact aux_sym_6390
      · rw [map_mul, Valuation.map_pow]
    · refine lt_of_le_of_lt (aux_sym_1764.trans ?_) hb
      rw [mul_assoc, pow_two]
      exact mul_le_mul_right (mul_le_mul_left (max_le hJ1 le_rfl) _) _
    · simp only [map_mul, map_div₀, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) aux_sym_8433
      rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr h_step_25206)))]
      exact hq.bound (-U)
    · rw [map_mul, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_mul_left (hq.bound h) _) ?_
      exact h_step_28323
    · rw [map_mul, map_mul]
      refine lt_of_le_of_lt ?_ hD1
      rw [mul_comm (w (D h))]
      exact mul_le_mul_left (mul_le_of_le_one_left' h_step_49874) _
    · rw [map_mul, mul_comm (w (aux_sym_165 D U))]; exact hD1
  have hlead : w ((1 + h) ^ 2 * aux_sym_198 D δ q (-U) (U * (1 + h))) = w h * w (aux_sym_165 D U) ^ 2 := by
    have e : (1 + h) ^ 2 * aux_sym_198 D δ q (-U) (U * (1 + h)) = -(h * aux_sym_165 D U ^ 2) +
        ((h * aux_sym_4775 D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((aux_sym_198 D δ q (U * (1 + h)) (-U) - aux_sym_198 D δ q U (-U) - aux_sym_198 D δ q (1 + h) (-U)) +
          (aux_sym_198 D δ q (-1 * U) U - aux_sym_198 D δ q (-1) U - aux_sym_198 D δ q U U) +
          (aux_sym_198 D δ q (-1) U - aux_sym_165 D U ^ 2) + (aux_sym_198 D δ q U U - aux_sym_165 D U ^ 2) + 2 * aux_sym_165 D U ^ 2) +
        ((1 + h) ^ 2 * aux_sym_198 D δ q (-U) (1 + h) - h ^ 2 * aux_sym_198 D δ q (-U) h -
          h * aux_sym_165 D U * (aux_sym_165 D h - aux_sym_165 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * aux_sym_165 D U ^ 2 + h * aux_sym_165 D U * D h + aux_sym_165 D U * D h)) := by
      linear_combination aux_sym_4936
    have h_step_45958 : w (-(h * aux_sym_165 D U ^ 2)) = w h * w (aux_sym_165 D U) ^ 2 := by
      rw [Valuation.map_neg, map_mul, Valuation.map_pow]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h_step_45958]; exact Valuation.map_add_lt _ aux_sym_10464 hR),
      h_step_45958]
  rwa [map_mul, Valuation.map_pow, h_step_13140, one_pow, one_mul] at hlead

theorem le_of_derivation_alg_hom_lem_11 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (hF0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hF : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (aux_sym_8976 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u) (hnn : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u)
    (aux_sym_3145 : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1)) (h_step_21031 : S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u)
    (hres : ∀ c : K, ¬ S.aux_sym_6643 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d (u 1) * S.w d (aux_sym_165 D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 := by
  obtain ⟨-, h_step_30268, h_step_22664, h_step_50815, -, hXR⟩ :=
    lt_of_derivation_alg_hom_lem_4 hL u hu S q0 q hB hF0 hF aux_sym_8976 hnn aux_sym_3145 h_step_21031 hres
  have aux_sym_8036 := hu.ne
  have hAlg := hL.1
  have h_step_42436 := aux_sym_8036 0
  have h_step_46587 := aux_sym_8036 1
  have h_step_30043 := aux_sym_8036 3
  have hw0 : ∀ i, S.aux_sym_6643 (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (aux_sym_8036 i)
  have hb01 : S.aux_sym_6643 (u 0 + u 1) = S.aux_sym_6643 (u 1) := by
    have h1 : S.aux_sym_6643 (u 0 / u 1) = 1 := by rw [map_div₀, aux_sym_3145, div_self (hw0 1)]
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have hle : S.aux_sym_6643 (u 0 / u 1 + 1) ≤ 1 := Valuation.map_add_le _ h1.le (by rw [map_one])
    have heq : S.aux_sym_6643 (u 0 / u 1 + 1) = 1 := le_antisymm hle (not_lt.mp hc)
    have e : u 0 + u 1 = (u 0 / u 1 + 1) * u 1 := by
      rw [add_mul, div_mul_cancel₀ _ (aux_sym_8036 1), one_mul]
    rw [e, map_mul, heq, one_mul]
  have h_step_47031 : S.aux_sym_6643 (u 1) < S.aux_sym_6643 (u 2) := by rw [← aux_sym_3145, h_step_22664]; exact h_step_21031
  have h_step_40355 : S.aux_sym_6643 (u 0) < S.aux_sym_6643 (u 2) := by rw [h_step_22664]; exact h_step_21031
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have h_step_16797 : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_step_50815)
  have hla : aux_sym_165 D (u 1 / u 3) ≠ 0 := fun e => h_step_16797 (by rw [e, map_zero])
  have h_step_3546 : aux_sym_4 S.aux_sym_6643 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) = aux_sym_4 S.aux_sym_6643 u := by
    unfold aux_sym_4
    apply le_antisymm
    · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => S.aux_sym_6643 ((u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) i))
        (Finset.mem_univ ((Equiv.swap (0 : Fin 4) 2) i))
      simpa using this
  have h_step_14936 : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2))
      (aux_sym_260 D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) / (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0) := by
    refine Or.inr ⟨fun i h_step_25440 => ?_, Or.inl ⟨?_, rfl⟩⟩
    · obtain ⟨-, hN1, hN2⟩ := h_step_25440
      fin_cases i
      · change S.aux_sym_6643 (u 2 + u 1) < S.aux_sym_6643 (u 1) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ h_step_47031] at hN1
        exact absurd hN1 (not_lt.mpr h_step_47031.le)
      · change S.aux_sym_6643 (u 2 + u 0) < S.aux_sym_6643 (u 0) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ h_step_40355] at hN1
        exact absurd hN1 (not_lt.mpr h_step_40355.le)
      · change S.aux_sym_6643 (u 2 + u 3) < S.aux_sym_6643 (u 1) at hN2
        rw [hsum, Valuation.map_neg, hb01] at hN2
        exact lt_irrefl _ hN2
    · show S.aux_sym_6643 (u 2) = _
      rw [h_step_3546]; exact h_step_22664
  have h_step_16309 := aux_sym_8976 (Equiv.swap (0 : Fin 4) 2) _ h_step_14936
  have h_step_317 : aux_sym_260 D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) =
      aux_sym_198 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := rfl
  have aux_sym_8264 : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0 = u 2 := rfl
  rw [← hXR, aux_sym_344, h_step_317, aux_sym_8264] at h_step_16309
  simp only [Function.comp_apply] at h_step_16309
  rw [Equiv.prod_comp (Equiv.swap (0 : Fin 4) 2) u, Fin.prod_univ_four] at h_step_16309
  simp only [map_pow, map_mul, map_div₀, aux_sym_3145, hb01, h_step_30268, h_step_22664] at h_step_16309
  have h_step_8519 : S.aux_sym_6643 (aux_sym_198 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
    by_contra hc
    push Not at hc
    have hnA : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by rw [← h_step_22664]; exact hw0 2
    have h_step_34586 : S.aux_sym_6643 (aux_sym_198 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (pow_ne_zero 2 h_step_16797)) hc)
    obtain ⟨xa, aux_sym_5702, aux_sym_10896⟩ := aux_eq_lem_3309 _ (hw0 1)
    obtain ⟨aux_sym_7898, aux_sym_1352, aux_sym_8738⟩ := aux_eq_lem_3309 _ hnA
    obtain ⟨xl, kl, el⟩ := aux_eq_lem_3309 _ h_step_16797
    obtain ⟨xH, aux_sym_1369, aux_sym_2954⟩ := aux_eq_lem_3309 _ h_step_34586
    rw [aux_sym_10896, aux_sym_8738, el, aux_sym_2954] at h_step_16309
    rw [el, aux_sym_2954] at hc
    simp only [div_eq_mul_inv, aux_eq_lem_11649, aux_lem_581, aux_lem_134] at h_step_16309 hc
    rw [← not_le, aux_lem_19054] at h_step_16309
    rw [aux_lem_19054] at hc
    apply h_step_16309
    push_cast at hc ⊢
    rcases hc with hc | ⟨hc1, aux_sym_514⟩
    · left; linarith
    · right; exact ⟨by linarith, by linarith⟩
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (aux_sym_8036 1)) (aux_sym_8036 3)
  have hV : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (aux_sym_8036 0)) (aux_sym_8036 3)
  have hn := div_ne_zero (aux_sym_8036 0) (aux_sym_8036 1)
  have aux_sym_9615 : aux_sym_165 D (-u 1 / u 3) = aux_sym_165 D (u 1 / u 3) := by rw [neg_div, eq_of_derivation_lem_61]
  have h_step_34864 : aux_sym_165 D (-u 0 / u 3) = aux_sym_165 D (u 1 / u 3) + aux_sym_165 D (u 0 / u 1) := by
    have e : -u 0 / u 3 = -u 1 / u 3 * (u 0 / u 1) := by
      field_simp
      try ring
    rw [e, eq_of_derivation_lem_564 D hg hn, aux_sym_9615]
  have h_step_39670 : S.aux_sym_6643 (aux_sym_165 D (-u 0 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    rw [h_step_34864]; exact Valuation.map_add_le _ le_rfl h_step_50815.le
  have aux_sym_2439 : ∀ x : F, x ≠ 0 → S.aux_sym_6643 (q0 x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 2 hx))),
      Valuation.map_pow]
    exact hF0.bound x
  have h_step_43493 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-u 1 / u 3) (-u 0 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    by_contra hc
    push Not at hc
    have h_step_12352 : S.aux_sym_6643 (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * aux_sym_165 D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * aux_sym_165 D (-u 1 / u 3) ^ 2 +
        aux_sym_165 D (-u 1 / u 3) * aux_sym_165 D (-u 0 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
      refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
      · rw [map_mul, Valuation.map_pow]
        exact (mul_le_of_le_one_left' (aux_sym_2439 _ hg)).trans (pow_le_pow_left' h_step_39670 2)
      · rw [map_mul, Valuation.map_pow, aux_sym_9615]
        exact mul_le_of_le_one_left' (aux_sym_2439 _ hV)
      · rw [map_mul, aux_sym_9615, pow_two]
        exact mul_le_mul_right h_step_39670 _
    have hsq := aux_lt_lem_107 hc
    have e : aux_sym_198 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) =
        aux_sym_4775 D S.δ0 (-u 1 / u 3) (-u 0 / u 3) ^ 2 +
        (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * aux_sym_165 D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * aux_sym_165 D (-u 1 / u 3) ^ 2 +
        aux_sym_165 D (-u 1 / u 3) * aux_sym_165 D (-u 0 / u 3)) := by rw [aux_sym_198]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_pow]; exact lt_of_le_of_lt h_step_12352 hsq), Valuation.map_pow] at h_step_8519
    exact absurd h_step_8519 (not_lt.mpr hsq.le)
  have h_step_3475 := hAlg.2.2.2 K F D u hu S q0 q hB hF0 hF d (-u 1 / u 3) (-u 0 / u 3) hg hV
  have aux_sym_2965 : size D S.aux_sym_6643 S.δ0 (-u 1 / u 3) (-u 0 / u 3) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    unfold size; rw [aux_sym_9615]; exact max_le h_step_43493 (max_le le_rfl h_step_39670)
  have h_step_33655 : S.aux_sym_6643 (aux_sym_198 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3)) <
      S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
    have e : aux_sym_198 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) =
        (aux_sym_198 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) -
          aux_sym_198 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) +
        aux_sym_198 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (lt_of_le_of_lt h_step_3475 ?_) h_step_8519
    refine lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' aux_sym_2965 2) _) ?_
    have := aux_lt_lem_945 (pow_ne_zero 2 h_step_16797) (lt_of_derivation_lem_130 S).1
    rwa [mul_one, mul_comm] at this
  obtain ⟨h, hh⟩ : ∃ h : F, h = -(u 0 + u 1) / u 1 := ⟨_, rfl⟩
  have h_step_45025 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have aux_sym_8602 : h ≠ 0 := by rw [hh]; exact div_ne_zero (neg_ne_zero.mpr h_step_45025) (aux_sym_8036 1)
  have h_step_21538 : h * u 1 = -(u 0 + u 1) := by rw [hh, div_mul_cancel₀ _ (aux_sym_8036 1)]
  have h_step_36967 : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (aux_sym_8036 1)
  have h_step_16362 : S.w d h * S.w d (u 1) = S.w d (u 0 + u 1) := by
    rw [← map_mul, h_step_21538, Valuation.map_neg]
  have h_step_23650 : S.w d h < 1 := aux_lt_lem_372 (by rw [h_step_16362, one_mul]; exact hd)
  have hu0 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [e]; exact Valuation.map_sub_eq_of_lt_right _ hd
  have h_step_13140 : S.w d (1 + h) = 1 := by
    have e : (1 + h) * u 1 = -u 0 := by rw [add_mul, one_mul, h_step_21538]; ring
    have := congrArg (S.w d) e
    rw [map_mul, Valuation.map_neg, hu0] at this
    exact mul_right_cancel₀ h_step_36967 (this.trans (one_mul _).symm)
  have h_step_5740 : aux_sym_6360 (S.w d h) = 0 := by
    rw [S.size]
    have : S.aux_sym_6643 h = 1 := by
      rw [hh, map_div₀, Valuation.map_neg, hb01, div_self (hw0 1)]
    rw [this, aux_eq_zero_lem_1043]
  have h_step_15702 : (2 : F) ≠ 0 := by
    intro e; have := (lt_of_derivation_lem_130 S).2; rw [e, map_zero] at this; simp [aux_sym_6360] at this
  have h2h : S.w d 2 < S.w d h := by
    apply aux_lt_lem_1332 ((Valuation.ne_zero_iff _).mpr aux_sym_8602)
    rw [h_step_5740, S.size]; exact (lt_of_derivation_lem_130 S).2
  have h_step_39816 : D h = -(aux_sym_165 D (u 0 / u 1) * (u 0 / u 1)) := by
    have e : h = -1 - u 0 / u 1 := by
      rw [hh]; field_simp
      try ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, aux_sym_165, div_mul_cancel₀ _ hn]; ring
  have hwq : S.w d (u 0 / u 1) = 1 := by rw [map_div₀, hu0, div_self h_step_36967]
  have h_step_37703 : S.w d (D h) = S.w d (aux_sym_165 D (u 0 / u 1)) := by
    rw [h_step_39816, Valuation.map_neg, map_mul, hwq, mul_one]
  have h_step_31482 : S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have h_step_10127 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr aux_sym_8602
  have hnl : aux_sym_165 D (u 0 / u 1) ≠ 0 →
      aux_sym_6360 (S.w d (aux_sym_165 D (u 0 / u 1))) < aux_sym_6360 (S.w d (aux_sym_165 D (u 1 / u 3))) := by
    intro aux_sym_1930
    rw [S.size, S.size]
    exact aux_lt_lem_865 ((Valuation.ne_zero_iff _).mpr aux_sym_1930) h_step_16797 h_step_50815
      (by rw [S.aux_sym_4058, S.aux_sym_4058])
  have hD1 : S.w d (D h) * S.w d (aux_sym_165 D (u 1 / u 3)) <
      S.w d h * S.w d (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
    rw [h_step_37703]
    by_cases aux_sym_1930 : aux_sym_165 D (u 0 / u 1) = 0
    · rw [aux_sym_1930, map_zero, zero_mul]
      exact zero_lt_iff.mpr (mul_ne_zero h_step_10127 (pow_ne_zero 2 h_step_31482))
    · apply aux_lt_lem_1332 (mul_ne_zero h_step_10127 (pow_ne_zero 2 h_step_31482))
      rw [aux_lem_10854 ((Valuation.ne_zero_iff _).mpr aux_sym_1930) h_step_31482, aux_lem_10854 h_step_10127 (pow_ne_zero 2 h_step_31482),
        aux_lem_27474 h_step_31482, h_step_5740]
      have := hnl aux_sym_1930; push_cast; linarith
  have aux_sym_8433 : S.w d (D h) ^ 2 < S.w d h * S.w d (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
    rw [h_step_37703]
    by_cases aux_sym_1930 : aux_sym_165 D (u 0 / u 1) = 0
    · rw [aux_sym_1930, map_zero, zero_pow two_ne_zero]
      exact zero_lt_iff.mpr (mul_ne_zero h_step_10127 (pow_ne_zero 2 h_step_31482))
    · apply aux_lt_lem_1332 (mul_ne_zero h_step_10127 (pow_ne_zero 2 h_step_31482))
      rw [aux_lem_27474 ((Valuation.ne_zero_iff _).mpr aux_sym_1930), aux_lem_10854 h_step_10127 (pow_ne_zero 2 h_step_31482),
        aux_lem_27474 h_step_31482, h_step_5740]
      have := hnl aux_sym_1930; push_cast; linarith
  by_contra hgoal
  push Not at hgoal
  have eB : (u 0 + u 1) / u 3 = h * -(u 1 / u 3) := by
    rw [hh]; field_simp
    try ring
  rw [eB] at hgoal
  have hneg : S.w d h * S.w d (aux_sym_4775 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 <
      S.w d (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
    apply aux_lt_lem_372 (c := S.w d (u 1))
    calc S.w d h * S.w d (aux_sym_4775 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 * S.w d (u 1)
        = S.w d (u 0 + u 1) * S.w d (aux_sym_4775 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 := by
          rw [← h_step_16362]; ac_rfl
      _ < _ := hgoal
      _ = _ := mul_comm _ _
  have h_step_20283 := eq_of_valuation_derivation_lem_280 (D := D) (S.w d) (S.δ d) (q d) (S.ap d) (hF d)
    (hAlg.2.1 K F D u hu (S.w d) (S.δ d) (q d) (aux_lt_lem_393 S d) (S.ap d) (hF d))
    (u 1 / u 3) h (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)) aux_sym_8602 h_step_15702 h_step_23650 h_step_13140 hla h2h hD1 aux_sym_8433 hneg
  have eg : -(u 1 / u 3) = -u 1 / u 3 := (neg_div _ _).symm
  have aux_sym_10544 : u 1 / u 3 * (1 + h) = -u 0 / u 3 := by
    rw [hh]; field_simp
    try ring
  rw [eg, aux_sym_10544] at h_step_20283
  have h_step_32150 : S.w d h * S.w d (aux_sym_165 D (u 1 / u 3)) ^ 2 ≠ 0 := mul_ne_zero h_step_10127 (pow_ne_zero 2 h_step_31482)
  have hY : aux_sym_198 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) ≠ 0 := by
    intro e; rw [e, map_zero] at h_step_20283; exact h_step_32150 h_step_20283.symm
  have hlt := aux_lt_lem_865 ((Valuation.ne_zero_iff _).mpr hY) (pow_ne_zero 2 h_step_16797) h_step_33655
    (by rw [← Valuation.map_pow, S.aux_sym_4058, S.aux_sym_4058])
  have h_step_5897 := congrArg aux_sym_6360 h_step_20283
  rw [aux_lem_10854 h_step_10127 (pow_ne_zero 2 h_step_31482), h_step_5740, zero_add, S.size, ← Valuation.map_pow, S.size,
    Valuation.map_pow] at h_step_5897
  linarith

theorem aux_eq_lem_10905 (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  unfold mk; rw [← WithZero.coe_div, ← ofAdd_sub]; rfl

theorem aux_le_lem_10497 (a N O b J s e j : Γ) (ha : a ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (h_step_2030 : a * O ^ 2 ≤ b * J ^ 2) (hs : s = a / N) (he : a * N * O ^ 7 / N ^ 2 ≤ e)
    (hj : j = a * a * N * N * (b * J / (a * N)) ^ 7 * N ^ 3) :
    (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * e) ^ 6 * j ^ 8 := by
  rcases eq_or_ne O 0 with rfl | hO
  · simp
  have aux_sym_5952 : J ≠ 0 := by
    rintro rfl
    have h0 : a * O ^ 2 = 0 := le_antisymm (by simpa using h_step_2030) zero_le
    rcases mul_eq_zero.mp h0 with h | h
    · exact ha h
    · exact hO ((pow_eq_zero_iff (by norm_num)).mp h)
  calc (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * (a * N * O ^ 7 / N ^ 2)) ^ 6 * j ^ 8 := by
        subst hs hj
        obtain ⟨xa, aux_sym_5702, rfl⟩ := aux_eq_lem_3309 a ha
        obtain ⟨h_step_43117, h_step_42282, rfl⟩ := aux_eq_lem_3309 N hN
        obtain ⟨aux_sym_8180, h_step_25412, rfl⟩ := aux_eq_lem_3309 O hO
        obtain ⟨aux_sym_7898, aux_sym_1352, rfl⟩ := aux_eq_lem_3309 b hb
        obtain ⟨h_step_53784, h_step_9913, rfl⟩ := aux_eq_lem_3309 J aux_sym_5952
        simp only [aux_lem_581, aux_eq_lem_10905, aux_lem_134] at h_step_2030 ⊢
        rw [aux_lem_19054] at h_step_2030 ⊢
        push_cast at h_step_2030 ⊢
        rcases h_step_2030 with h | ⟨h1, h2⟩
        · left; linarith
        · right; exact ⟨by linarith, by linarith⟩
    _ ≤ (s * e) ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' (mul_le_mul' le_rfl he) 6) le_rfl

theorem le_of_derivation_alg_hom_lem_2 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (hF0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hF : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (aux_sym_8976 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u) (hnn : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u)
    (aux_sym_3145 : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1)) (h_step_21031 : S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u)
    (hres : ∀ c : K, ¬ S.aux_sym_6643 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1))
    (h_step_2030 : S.w d (u 1) * S.w d (aux_sym_165 D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) :
    S.w d ((aux_sym_165 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ aux_sym_5734 D (S.w d) (S.δ d) u := by
  obtain ⟨h_step_10213, h_step_51996, -⟩ := lt_of_derivation_lem hL u hu S q0 q hB hF0 hF hnn d
  obtain ⟨-, h3, -, -, -, -⟩ := lt_of_derivation_alg_hom_lem_4 hL u hu S q0 q hB hF0 hF aux_sym_8976 hnn aux_sym_3145 h_step_21031 hres
  have h_step_52695 : S.w d (u 1) < S.w d (u 3) :=
    lt_of_derivation_lem_33 S d _ _ (by rw [← aux_sym_3145, h3]; exact h_step_21031)
  have h_step_36591 : S.w d (u 0) = S.w d (u 1) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hd; exact absurd hd (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hd; exact absurd (hd.trans h) (lt_irrefl _)
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq; rw [Fin.sum_univ_four] at h; linear_combination h
  have h_step_41653 : S.w d (u 2) = S.w d (u 3) := by
    have hlt : S.w d (u 2 + u 3) < S.w d (u 3) := by
      rw [hsum, Valuation.map_neg]; exact hd.trans h_step_52695
    rcases lt_trichotomy (S.w d (u 2)) (S.w d (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hlt; exact absurd (hlt.trans h) (lt_irrefl _)
  have hnA : aux_sym_4 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · unfold aux_sym_4; apply Finset.sup_le; intro i _
      fin_cases i <;> simp [h_step_36591, h_step_41653, h_step_52695.le]
    · unfold aux_sym_4; exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have aux_sym_9897 : aux_sym_43 (S.w d) u = S.w d (u 1) / S.w d (u 3) := by
    unfold aux_sym_43; rw [hnA, h_step_36591, h_step_41653, max_self, max_self, min_eq_left h_step_52695.le]
  have hep : pp D (S.w d) u 1 3 ≤ aux_sym_2 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (1, 3))
  have hpp : S.w d (u 1) * S.w d (u 3) * S.w d (aux_sym_165 D (u 1 / u 3)) ^ 7 / S.w d (u 3) ^ 2 ≤
      aux_sym_2 D (S.w d) u := by
    refine le_trans (le_of_eq ?_) hep
    unfold pp; rw [hnA]; simp only [map_mul, map_pow]
  have h_step_55853 : aux_sym_7087 D (S.w d) u := ⟨h_step_51996, hd, hd.trans h_step_52695⟩
  have hjs : aux_sym_6248 D (S.w d) (S.δ d) u = S.w d (u 1) * S.w d (u 1) * S.w d (u 3) * S.w d (u 3) *
      (S.w d (u 0 + u 1) * S.w d (aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) /
        (S.w d (u 1) * S.w d (u 3))) ^ 7 * S.w d (u 3) ^ 3 := by
    unfold aux_sym_6248; rw [ite_cond_eq_true _ _ (eq_true h_step_55853), aux_sym_8883, Fin.prod_univ_four, hnA]
    simp only [map_mul, map_div₀, map_pow, h_step_36591, h_step_41653]
  have ha : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hb : S.w d (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  rw [h_step_10213]; unfold aux_sym_5278
  refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  exact aux_le_lem_10497 (S.w d (u 1)) (S.w d (u 3)) (S.w d (aux_sym_165 D (u 1 / u 3)))
    (S.w d (u 0 + u 1)) (S.w d (aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3))) _ _ _
    ha hN hb h_step_2030 aux_sym_9897 hpp hjs

end aux_sym_1481

theorem aux_sym_1481 : auxDef_11710 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF aux_sym_8976 hnn
  have h_step_34248 := hL.2.1
  have h0 : S.aux_sym_6643 2 < 1 := (aux_sym_1481.lt_of_derivation_lem_130 S).1
  have hS0 := h_step_34248 K F D u hu S.aux_sym_6643 S.δ0 q0 h0 S.aux_sym_1668 hF0
  have hcont : ∀ d, aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) = aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u) :=
    hL.2.2.1 K F D u hu S q0 q hB hF0 hF
  have hfin : (∃ X : F, S.aux_sym_6643 X = aux_sym_5734 D S.aux_sym_6643 S.δ0 u ∧ ∀ d, S.w d X ≤ aux_sym_5734 D (S.w d) (S.δ d) u) →
      Sub u S := by
    rintro ⟨X, h_step_54353, h_step_37235⟩
    exact (aux_sym_1481.aux_lem_1670 u S X hS0.1 h_step_54353 hcont h_step_37235).1
  have h_step_53990 : ∀ v : Fin 4 → F, aux_sym_9970 D v → AuxNs1402 D S.aux_sym_6643 S.δ0 q0 v → aux_sym_6 D S.aux_sym_6643 v < aux_sym_2 D S.aux_sym_6643 v →
      S.aux_sym_6643 (v 0) = S.aux_sym_6643 (v 1) → S.aux_sym_6643 (v 0) < aux_sym_4 S.aux_sym_6643 v →
      (∀ c : K, ¬ S.aux_sym_6643 (v 0 / v 1 - algebraMap K F c) < 1) →
      S.aux_sym_6643 ((aux_sym_165 D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) = aux_sym_5734 D S.aux_sym_6643 S.δ0 v ∧
      ∀ d, S.w d ((aux_sym_165 D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) ≤
        aux_sym_5734 D (S.w d) (S.δ d) v := by
    intro v aux_sym_6589 hlv h_step_48919 aux_sym_3145 h_step_21031 hres
    refine ⟨(aux_sym_1481.lt_of_derivation_alg_hom_lem_4 hL v aux_sym_6589 S q0 q hB hF0 hF hlv h_step_48919 aux_sym_3145 h_step_21031 hres).2.2.2.2.2,
      fun d => ?_⟩
    by_cases hd : S.w d (v 0 + v 1) < S.w d (v 1)
    · exact aux_sym_1481.le_of_derivation_alg_hom_lem_2 hL v aux_sym_6589 S q0 q hB hF0 hF hlv h_step_48919 aux_sym_3145 h_step_21031 hres d hd
        (aux_sym_1481.le_of_derivation_alg_hom_lem_11 hL v aux_sym_6589 S q0 q hB hF0 hF hlv h_step_48919 aux_sym_3145 h_step_21031 hres d hd)
    · exact aux_sym_1481.le_of_derivation_alg_hom_lem_14 hL v aux_sym_6589 S q0 q hB hF0 hF hlv h_step_48919 aux_sym_3145 h_step_21031 hres d hd
  have h_step_38872 : ∀ v : Fin 4 → F, aux_sym_9970 D v → AuxNs1402 D S.aux_sym_6643 S.δ0 q0 v → aux_sym_6 D S.aux_sym_6643 v < aux_sym_2 D S.aux_sym_6643 v →
      ¬ aux_sym_7087 D S.aux_sym_6643 v → max (S.aux_sym_6643 (v 0)) (S.aux_sym_6643 (v 1)) < aux_sym_4 S.aux_sym_6643 v →
      ∃ X : F, S.aux_sym_6643 X = aux_sym_5734 D S.aux_sym_6643 S.δ0 v ∧ ∀ d, S.w d X ≤ aux_sym_5734 D (S.w d) (S.δ d) v := by
    intro v aux_sym_6589 hlv h_step_48919 hN h12
    by_cases hb : S.aux_sym_6643 (v 0) = S.aux_sym_6643 (v 1) ∧ S.aux_sym_6643 (v 0) < aux_sym_4 S.aux_sym_6643 v ∧
        ∀ c : K, ¬ S.aux_sym_6643 (v 0 / v 1 - algebraMap K F c) < 1
    · exact ⟨_, h_step_53990 v aux_sym_6589 hlv h_step_48919 hb.1 hb.2.1 hb.2.2⟩
    · exact aux_sym_1481.le_of_derivation_alg_hom_lem_3 hL v aux_sym_6589 S q0 q hB hF0 hF hlv h_step_48919 hN h12 hb
  refine ⟨?_, fun hfl aux_sym_3145 h_step_21031 hres d => ?_⟩
  · by_cases hN : aux_sym_7087 D S.aux_sym_6643 u
    · exact hfin (aux_sym_1481.le_of_derivation_lem_94 hL u hu S q0 q hB hF0 hF aux_sym_8976 hnn hN)
    rcases aux_sym_1481.aux_sym_6517 hL u hu S q0 q hB hF0 hF aux_sym_8976 hnn hN with h12 | aux_sym_4030
    · exact hfin (h_step_38872 u hu aux_sym_8976 hnn hN h12)
    obtain ⟨h_step_20021, h_step_24827⟩ := aux_sym_1481.valuation_iff_of_derivation_lem hL u hu S q0 hF0
    have h_step_48483 := aux_sym_1481.aux_lem_9629 hu (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
    obtain ⟨hnA, hnn', hep, hNe⟩ := h_step_24827 S.aux_sym_6643
    obtain ⟨X, h_step_54353, h_step_37235⟩ := h_step_38872 _ h_step_48483 (h_step_20021 aux_sym_8976) (by rw [hnn', hep]; exact hnn)
      (by rw [hNe]; exact hN) (by simp only [Function.comp_apply, s0, s1, hnA]; exact aux_sym_4030)
    refine hfin ⟨X, ?_, fun d => ?_⟩
    · rw [h_step_54353]; exact hS0.2.1 _
    · have hd := (h_step_34248 K F D u hu (S.w d) (S.δ d) (q d) (aux_sym_1481.aux_lt_lem_393 S d) (S.ap d)
        (hF d)).2.1 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
      rw [← hd]; exact h_step_37235 d
  · obtain ⟨h_step_54353, h_step_37235⟩ := h_step_53990 u hu aux_sym_8976 hnn aux_sym_3145 h_step_21031 hres
    have h := (aux_sym_1481.aux_lem_1670 u S _ hS0.1 h_step_54353 hcont h_step_37235).2 hfl d
    rw [map_pow, aux_sym_1481.aux_eq_lem_11043] at h
    push_cast at h
    omega

end aux_sym_5167.aux_sym_6426
