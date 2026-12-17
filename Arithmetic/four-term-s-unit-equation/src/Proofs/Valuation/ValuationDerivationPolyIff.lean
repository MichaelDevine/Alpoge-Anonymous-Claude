import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs1763

theorem aux_sym_85 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b ≤ aux_sym_9748 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_le_coe]
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (u : Fin 4 → F) (S : aux_sym_348 2 K F D)

theorem aux_lem_1670 (g : F) (h : ∀ d, AuxNs336 u S d ≤ aux_sym_9748 (S.w d g)) : Sub u S :=
  ⟨fun d => aux_sym_9748 (S.w d g), S.fin g, h, (S.sum g).le⟩

theorem aux_lt_lem_1220 (d : S.Dir) {a b : F} (h : S.aux_sym_6643 a < S.aux_sym_6643 b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa [pos_iff_ne_zero] using hb
  have ha0 : S.aux_sym_6643 a ≠ 0 := by simpa using ha
  have aux_sym_989 : S.aux_sym_6643 b ≠ 0 := by simpa using hb
  have hlg : aux_sym_6360 (S.aux_sym_6643 a) < aux_sym_6360 (S.aux_sym_6643 b) := by
    have := (aux_sym_85 aux_sym_989 ha0).not.mp (not_le.mpr h)
    rw [S.aux_sym_4058, S.aux_sym_4058] at this
    simp only [le_refl, and_true, not_or, not_lt] at this
    exact lt_of_le_of_ne this.1 fun e => this.2 e.symm
  rw [← S.size d, ← S.size d] at hlg
  refine lt_of_not_ge fun hle => ?_
  rcases (aux_sym_85 (by simpa using hb) (by simpa using ha)).mp hle with h1 | ⟨h1, _⟩
  · exact absurd h1 (not_lt.mpr hlg.le)
  · exact absurd h1 hlg.ne'

theorem aux_sym_2127 (d : S.Dir) (g : F) (hg : g ≠ 0)
    (hR : aux_sym_5734 D (S.w d) (S.δ d) u ≠ 0) (hlg : aux_sym_6360 (S.w d g) = aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u))
    (hle : S.w d g ≤ aux_sym_5734 D (S.w d) (S.δ d) u) : AuxNs336 u S d ≤ aux_sym_9748 (S.w d g) := by
  rcases (aux_sym_85 (by simpa using hg) hR).mp hle with h | ⟨_, h⟩
  · exact absurd hlg h.ne
  · exact h

theorem aux_lt_lem_393 (d : S.Dir) : S.w d 2 < 1 := by
  have := aux_lt_lem_1220 S d (a := 2) (b := 1) (by simpa using S.small)
  simpa using this

theorem aux_lem_4633 (hR : ∀ d, aux_sym_5734 D (S.w d) (S.δ d) u ≠ 0)
    (hC : ∀ d, aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) = aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u))
    (g : F) (hg : g ≠ 0) (hg0 : aux_sym_6360 (S.aux_sym_6643 g) = aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u))
    (hle : ∀ d, S.w d g ≤ aux_sym_5734 D (S.w d) (S.δ d) u) : Sub u S :=
  aux_lem_1670 u S g fun d => aux_sym_2127 u S d g hg (hR d) (by rw [S.size, hg0, hC]) (hle d)

end

theorem aux_sym_8994 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (g : F) (h : ∀ d, 0 ≤ aux_sym_9748 (S.w d g)) (d : S.Dir) : aux_sym_9748 (S.w d g) = 0 := by
  have hs := S.sum g
  have hf : (Function.support fun d => aux_sym_9748 (S.w d g)).Finite := S.fin g
  rw [finsum_eq_sum _ hf] at hs
  by_contra aux_sym_8036
  have hd : d ∈ hf.toFinset := by simpa using aux_sym_8036
  have h1 := Finset.single_le_sum (fun i _ => h i) hd
  have hpos : 0 < aux_sym_9748 (S.w d g) := lt_of_le_of_ne (h d) (Ne.symm aux_sym_8036)
  omega

def V {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Γ :=
  w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 *
    max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) ^ 14

def aux_sym_3966 {F : Type} [Field F] (u : Fin 4 → F) (η : F) (m : Fin 4) : F :=
  η ^ 98 * ((u 0 + u 1) * (u 0 + u 2) * (u 0 + u 3)) ^ 28 * (u 0 + u m) ^ 14

def AuxNs38 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k : Fin 4, k ≠ 0 → w (u 0 + u k) = aux_sym_4 w u) ∧
  (∀ k l : Fin 4, k ≠ l → w (u k) = aux_sym_4 w u → w (u l) = aux_sym_4 w u →
    w (aux_sym_165 D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l))) ∧
  (∀ k l : Fin 4, k ≠ l → (w (u k) < aux_sym_4 w u ∨ w (u l) < aux_sym_4 w u) → pp D w u k l < aux_sym_2 D w u)

def aux_sym_270 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k, S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u) → ∀ (σ : Perm (Fin 4)) (d : S.Dir),
    S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) (u ∘ σ)) < S.aux_sym_6643 (η * u 0) ^ 2

theorem le_of_valuation_lem_6 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem eq_zero_of_valuation_lem_9 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero, le_zero_iff] at this
  exact (Valuation.zero_iff w).mp this

theorem le_of_valuation_lem_23 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, eq_zero_of_valuation_lem_9 hA, Valuation.map_neg, map_one, max_self,
    mul_one] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (le_of_valuation_lem_6 hA))

theorem eq_of_derivation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_4775 D δ g h = (δ g / g * aux_sym_165 D h - δ h / h * aux_sym_165 D g) / 2 := by
  unfold aux_sym_4775 symbol aux_sym_165
  field_simp

theorem eq_of_derivation_lem_73 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_588 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem le_of_valuation_lem_336 {F : Type} [Field F] {w : Valuation F Γ} (h_step_41701 : w 2 ≠ 0) {e x : F}
    (he : w e ≤ w 2) : w (e / 2 * x) ≤ w x := by
  rw [map_mul, map_div₀]
  exact mul_le_of_le_one_left zero_le ((div_le_one₀ (zero_lt_iff.mpr h_step_41701)).mpr he)

theorem le_of_valuation_lem_335 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) {A : F} (h_step_37854 : A ≠ 0) : w (δ (-A) / (-A) - δ A / A) ≤ w 2 := by
  have h := hA.mul (-1) A
  simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
  have e : δ (-A) / (-A) - δ A / A =
      -((δ (-A) - -1 * δ A - A * δ (-1)) + A * δ (-1)) / A := by
    field_simp
    ring
  have hA' : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr h_step_37854
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hA')]
  refine (Valuation.map_add _ _ _).trans (max_le (by simpa [mul_comm] using h) ?_)
  rw [map_mul, mul_comm (w 2)]
  exact mul_le_mul_of_nonneg_left (le_of_valuation_lem_23 hA) zero_le

theorem le_of_valuation_lem_388 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) {A B : F} (h_step_37854 : A ≠ 0) (hB0 : B ≠ 0) :
    w (δ (B / A) / (B / A) - (δ B / B - δ A / A)) ≤ w 2 := by
  have h := hA.mul (B / A) A
  rw [div_mul_cancel₀ B h_step_37854, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr h_step_37854)] at h
  have e : δ (B / A) / (B / A) - (δ B / B - δ A / A) =
      -(δ B - B / A * δ A - A * δ (B / A)) / B := by
    field_simp
    ring
  have hB' : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hB')]
  exact h

theorem le_of_valuation_lem_322 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) {A : F} (h_step_37854 : A ≠ 0) : w (δ (1 / A) / (1 / A) + δ A / A) ≤ w 2 := by
  have h := hA.mul (1 / A) A
  rw [div_mul_cancel₀ 1 h_step_37854, map_div₀, map_one,
    div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr h_step_37854), mul_one] at h
  have e : δ (1 / A) / (1 / A) + δ A / A = δ 1 - (δ 1 - 1 / A * δ A - A * δ (1 / A)) := by
    field_simp
    ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (le_of_valuation_lem_6 hA) h)


theorem le_of_valuation_derivation_lem_318 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : aux_sym_49 2 w δ) (h_step_41701 : w 2 ≠ 0)
    {A B : F} (h_step_37854 : A ≠ 0) (hB0 : B ≠ 0) :
    w (aux_sym_4775 D δ (-A) (-B) - aux_sym_4775 D δ A B) ≤ max (w (aux_sym_165 D A)) (w (aux_sym_165 D B)) := by
  have e : aux_sym_4775 D δ (-A) (-B) - aux_sym_4775 D δ A B =
      (δ (-A) / (-A) - δ A / A) / 2 * aux_sym_165 D B - (δ (-B) / (-B) - δ B / B) / 2 * aux_sym_165 D A := by
    rw [eq_of_derivation_lem_13 D δ (neg_ne_zero.mpr h_step_37854) (neg_ne_zero.mpr hB0),
      eq_of_derivation_lem_13 D δ h_step_37854 hB0,
      eq_of_derivation_lem_73, eq_of_derivation_lem_73]
    ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · exact (le_of_valuation_lem_336 h_step_41701 (le_of_valuation_lem_335 hA h_step_37854)).trans (le_max_right _ _)
  · exact (le_of_valuation_lem_336 h_step_41701 (le_of_valuation_lem_335 hA hB0)).trans (le_max_left _ _)

theorem eq_of_derivation_lem_522 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : aux_sym_4775 D δ h g = -aux_sym_4775 D δ g h := by
  unfold aux_sym_4775 symbol
  rw [mul_comm h g]
  ring

theorem le_of_valuation_derivation_lem_404 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : aux_sym_49 2 w δ) (h_step_41701 : w 2 ≠ 0)
    {A B : F} (h_step_37854 : A ≠ 0) (hB0 : B ≠ 0) :
    w (aux_sym_4775 D δ (B / A) (1 / A) - aux_sym_4775 D δ A B) ≤ max (w (aux_sym_165 D A)) (w (aux_sym_165 D B)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB0 h_step_37854
  have h_step_32508 : 1 / A ≠ 0 := one_div_ne_zero h_step_37854
  have e : aux_sym_4775 D δ (B / A) (1 / A) - aux_sym_4775 D δ A B =
      -((δ (B / A) / (B / A) - (δ B / B - δ A / A)) / 2 * aux_sym_165 D A)
        - (δ (1 / A) / (1 / A) + δ A / A) / 2 * aux_sym_165 D B
        + (δ (1 / A) / (1 / A) + δ A / A) / 2 * aux_sym_165 D A := by
    rw [eq_of_derivation_lem_13 D δ hBA h_step_32508, eq_of_derivation_lem_13 D δ h_step_37854 hB0,
      eq_of_derivation_lem_588 D hB0 h_step_37854, eq_of_derivation_lem_588 D one_ne_zero h_step_37854]
    have : aux_sym_165 D 1 = 0 := by simp [aux_sym_165]
    rw [this]
    ring
  rw [e]
  have t1 := le_of_valuation_lem_336 (x := aux_sym_165 D A) h_step_41701 (le_of_valuation_lem_388 hA h_step_37854 hB0)
  have t2 := le_of_valuation_lem_336 (x := aux_sym_165 D B) h_step_41701 (le_of_valuation_lem_322 hA h_step_37854)
  have aux_sym_9222 := le_of_valuation_lem_336 (x := aux_sym_165 D A) h_step_41701 (le_of_valuation_lem_322 hA h_step_37854)
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [Valuation.map_neg]
    exact t1.trans (le_max_left _ _)
  · exact t2.trans (le_max_right _ _)
  · exact aux_sym_9222.trans (le_max_left _ _)

theorem le_of_valuation_derivation_lem_184 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : aux_sym_49 2 w δ) (h_step_41701 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (aux_sym_4775 D δ (b / a) (c / a) - aux_sym_4775 D δ (a / c) (b / c)) ≤
      max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c))) := by
  have h := le_of_valuation_derivation_lem_404 D hA h_step_41701 (div_ne_zero ha hc) (div_ne_zero hb hc)
  have e1 : b / c / (a / c) = b / a := by field_simp
  have e2 : 1 / (a / c) = c / a := by field_simp
  rwa [e1, e2] at h

theorem eq_of_valuation_derivation_lem_171 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hA : aux_sym_49 2 w δ)
    (hF : AuxStruct248 w δ q) (h_step_41701 : w 2 ≠ 0) {A B : F} (h_step_37854 : A ≠ 0) (hB0 : B ≠ 0)
    (h_step_6825 : w (aux_sym_165 D A) < w (aux_sym_4775 D δ A B)) (h_step_45495 : w (aux_sym_165 D B) < w (aux_sym_4775 D δ A B)) :
    w (aux_sym_198 D δ q (-A) (-B)) = w (aux_sym_4775 D δ A B) ^ 2 := by
  have hj : w (aux_sym_4775 D δ (-A) (-B)) = w (aux_sym_4775 D δ A B) := by
    have h := le_of_valuation_derivation_lem_318 D hA h_step_41701 h_step_37854 hB0
    have hlt : w (aux_sym_4775 D δ (-A) (-B) - aux_sym_4775 D δ A B) < w (aux_sym_4775 D δ A B) := h.trans_lt (max_lt h_step_6825 h_step_45495)
    have : aux_sym_4775 D δ (-A) (-B) = aux_sym_4775 D δ A B + (aux_sym_4775 D δ (-A) (-B) - aux_sym_4775 D δ A B) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ hlt]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hg)))).mpr
      (hF.bound g)
  have aux_sym_4350 : ∀ x : F, w x < w (aux_sym_4775 D δ A B) → w x ^ 2 < w (aux_sym_4775 D δ A B) ^ 2 := fun x hx =>
    pow_lt_pow_left₀ hx zero_le two_ne_zero
  unfold aux_sym_198
  rw [eq_of_derivation_lem_73, eq_of_derivation_lem_73, add_assoc, add_assoc,
    Valuation.map_add_eq_of_lt_left, map_pow, hj]
  rw [map_pow, hj]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr h_step_37854))).trans_lt (aux_sym_4350 _ h_step_45495)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr hB0))).trans_lt (aux_sym_4350 _ h_step_6825)
  · rw [map_mul, sq]
    exact mul_lt_mul'' h_step_6825 h_step_45495 zero_le zero_le

theorem eq_of_valuation_derivation_lem_46 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (aux_sym_4775 D δ h g) = w (aux_sym_4775 D δ g h) := by
  rw [eq_of_derivation_lem_522, Valuation.map_neg]

theorem eq_of_valuation_derivation_lem_53 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : aux_sym_49 2 w δ) (h_step_41701 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h_step_25904 : w (aux_sym_165 D (a / c)) < w (aux_sym_4775 D δ (a / c) (b / c)))
    (h_step_55938 : w (aux_sym_165 D (b / c)) < w (aux_sym_4775 D δ (a / c) (b / c))) :
    w (aux_sym_4775 D δ (b / a) (c / a)) = w (aux_sym_4775 D δ (a / c) (b / c)) := by
  have hlt := (le_of_valuation_derivation_lem_184 D hA h_step_41701 ha hb hc).trans_lt (max_lt h_step_25904 h_step_55938)
  have : aux_sym_4775 D δ (b / a) (c / a) =
      aux_sym_4775 D δ (a / c) (b / c) + (aux_sym_4775 D δ (b / a) (c / a) - aux_sym_4775 D δ (a / c) (b / c)) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ hlt]

theorem eq_of_valuation_derivation_lem_170 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : aux_sym_49 2 w δ) (h_step_41701 : w 2 ≠ 0)
    {u : Fin 4 → F} (aux_sym_8036 : ∀ i, u i ≠ 0) {x y z : Fin 4} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hom : ∀ i j, i ≠ j → w (aux_sym_165 D (u i / u j)) < w (aux_sym_4775 D δ (u x / u z) (u y / u z)))
    {x' y' z' : Fin 4} (hx' : x' = x ∨ x' = y ∨ x' = z) (hy' : y' = x ∨ y' = y ∨ y' = z)
    (hz' : z' = x ∨ z' = y ∨ z' = z) (h1 : x' ≠ y') (h2 : x' ≠ z') (h3 : y' ≠ z') :
    w (aux_sym_4775 D δ (u x' / u z') (u y' / u z')) = w (aux_sym_4775 D δ (u x / u z) (u y / u z)) := by
  have c1 : w (aux_sym_4775 D δ (u y / u x) (u z / u x)) = w (aux_sym_4775 D δ (u x / u z) (u y / u z)) :=
    eq_of_valuation_derivation_lem_53 D hA h_step_41701 (aux_sym_8036 x) (aux_sym_8036 y) (aux_sym_8036 z) (hom x z hxz) (hom y z hyz)
  have c2 : w (aux_sym_4775 D δ (u z / u y) (u x / u y)) = w (aux_sym_4775 D δ (u x / u z) (u y / u z)) :=
    (eq_of_valuation_derivation_lem_53 D hA h_step_41701 (aux_sym_8036 y) (aux_sym_8036 z) (aux_sym_8036 x) (by rw [c1]; exact hom y x hxy.symm)
      (by rw [c1]; exact hom z x hxz.symm)).trans c1
  have s0 : w (aux_sym_4775 D δ (u y / u z) (u x / u z)) = w (aux_sym_4775 D δ (u x / u z) (u y / u z)) :=
    eq_of_valuation_derivation_lem_46 D w δ _ _
  have s1 : w (aux_sym_4775 D δ (u x / u y) (u z / u y)) = w (aux_sym_4775 D δ (u x / u z) (u y / u z)) :=
    (eq_of_valuation_derivation_lem_46 D w δ _ _).trans c2
  have s2 : w (aux_sym_4775 D δ (u z / u x) (u y / u x)) = w (aux_sym_4775 D δ (u x / u z) (u y / u z)) :=
    (eq_of_valuation_derivation_lem_46 D w δ _ _).trans c1
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    rcases hz' with rfl | rfl | rfl <;>
    first | rfl | exact s0 | exact c1 | exact c2 | exact s1 | exact s2 | contradiction

theorem lt_of_valuation_derivation_lem_71 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (G : F)
    (h : aux_sym_2 D w u < w ((∏ i, u i) * G ^ 7) / aux_sym_4 w u ^ 4) :
    ∀ i j, i ≠ j → w (aux_sym_165 D (u i / u j)) < w G := by
  intro i j hij
  by_contra hle
  rw [not_lt] at hle
  have hn : 0 < aux_sym_4 w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 i)))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))
  have hpp : pp D w u i j ≤ aux_sym_2 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hP : w (∏ i, u i) ≤ w (u i) * w (u j) * aux_sym_4 w u ^ 2 := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have := Finset.prod_le_pow_card ((Finset.univ.erase i).erase j) (fun i => w (u i)) (aux_sym_4 w u)
      (fun x _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ x))
    rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
  have h1 : w ((∏ i, u i) * G ^ 7) / aux_sym_4 w u ^ 4 ≤
      w (u i) * w (u j) * aux_sym_4 w u ^ 2 * w (aux_sym_165 D (u i / u j)) ^ 7 / aux_sym_4 w u ^ 4 := by
    rw [map_mul, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' hP (pow_le_pow_left₀ zero_le hle 7)) zero_le
  have h2 : w (u i) * w (u j) * aux_sym_4 w u ^ 2 * w (aux_sym_165 D (u i / u j)) ^ 7 / aux_sym_4 w u ^ 4 =
      pp D w u i j := by
    have := hn.ne'
    unfold pp
    rw [map_mul, map_mul, map_pow]
    field_simp
  exact absurd (hpp.trans_lt (h.trans_le (h1.trans h2.le))) (lt_irrefl _)

theorem eq_of_valuation_lem_136 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {f : Fin 4 → Fin 4} (hf : Function.Bijective f) : aux_sym_4 w (u ∘ f) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (f i))
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨i', rfl⟩ := hf.2 i
    exact Finset.le_sup (f := fun i => w ((u ∘ f) i)) (Finset.mem_univ i')

theorem of_derivation_lem_32 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_9970 D u) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : aux_sym_9970 D (u ∘ f) where
  eq := by
    rw [← hu.eq]
    exact hf.sum_comp u
  ne := fun i => hu.ne (f i)
  off := fun i j hij => hu.off (f i) (f j) (hf.1.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    obtain ⟨i', rfl⟩ := hf.2 i
    obtain ⟨j', rfl⟩ := hf.2 j
    exact ⟨i', j', h⟩

theorem eq_of_valuation_derivation_lem_154 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) (a b : Fin 4) : pp D w (u ∘ f) a b = pp D w u (f a) (f b) := by
  unfold pp
  rw [eq_of_valuation_lem_136 w u hf]
  rfl

theorem eq_of_valuation_derivation_lem_73 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (aux_sym_8036 : ∀ i, u i ≠ 0)
    (a b : Fin 4) : pp D w u a b = pp D w u b a := by
  unfold pp
  have e : aux_sym_165 D (u b / u a) = -aux_sym_165 D (u a / u b) := by
    rw [eq_of_derivation_lem_588 D (aux_sym_8036 b) (aux_sym_8036 a), eq_of_derivation_lem_588 D (aux_sym_8036 a) (aux_sym_8036 b)]
    ring
  rw [e, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u b)]

theorem eq_of_valuation_derivation_lem_294 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : aux_sym_2 D w (u ∘ f) = aux_sym_2 D w u := by
  unfold aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_154 D w u hf]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (f c.1, f c.2))
  · refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, ha⟩ := hf.2 c.1
    obtain ⟨b, hb⟩ := hf.2 c.2
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ f) c.1 c.2)
      (Finset.mem_univ (a, b))
    refine le_trans (le_of_eq ?_) this
    show pp D w u c.1 c.2 = pp D w (u ∘ f) a b
    rw [eq_of_valuation_derivation_lem_154 D w u hf, ha, hb]

theorem eq_of_valuation_derivation_lem_188 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) :
    aux_sym_6 D w (u ∘ f) = max (pp D w u (f 0) (f 1)) (pp D w u (f 2) (f 3)) := by
  unfold aux_sym_6
  rw [eq_of_valuation_derivation_lem_154 D w u hf, eq_of_valuation_derivation_lem_154 D w u hf]

theorem aux_eq_zero_lem_152 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
    (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 1 ∧ d = 2) ∨ (c = 2 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem lt_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (aux_sym_8036 : ∀ i, u i ≠ 0)
    (aux_sym_5944 : ¬ auxDef_5698 D w u) (π : Perm (Fin 4)) : ¬ aux_sym_6 D w (u ∘ π) < aux_sym_2 D w u := by
  intro hlt
  have inj := π.injective
  have hj := aux_eq_zero_lem_152 (π 0) (π 1) (π 2) (π 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide))
  rw [eq_of_valuation_derivation_lem_188 D w u π.bijective] at hlt
  have aux_sym_9551 : ∀ a b x y : Fin 4, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      pp D w u a b = pp D w u x y := by
    rintro a b x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact eq_of_valuation_derivation_lem_73 D w aux_sym_8036 _ _
  have t0 : aux_sym_6 D w (aux_sym_7863 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [show aux_sym_7863 0 u = u ∘ swap (1 : Fin 4) 1 from rfl,
      eq_of_valuation_derivation_lem_188 D w u (swap (1 : Fin 4) 1).bijective]
    simp
  have t1 : aux_sym_6 D w (aux_sym_7863 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [show aux_sym_7863 1 u = u ∘ swap (1 : Fin 4) 2 from rfl,
      eq_of_valuation_derivation_lem_188 D w u (swap (1 : Fin 4) 2).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne]
  have t2 : aux_sym_6 D w (aux_sym_7863 2 u) = max (pp D w u 0 3) (pp D w u 1 2) := by
    rw [show aux_sym_7863 2 u = u ∘ swap (1 : Fin 4) 3 from rfl,
      eq_of_valuation_derivation_lem_188 D w u (swap (1 : Fin 4) 3).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne, eq_of_valuation_derivation_lem_73 D w aux_sym_8036 2 1]
  apply aux_sym_5944
  rcases hj with ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ <;>
    rw [aux_sym_9551 _ _ _ _ hab, aux_sym_9551 _ _ _ _ hcd] at hlt
  · exact ⟨0, by rw [t0]; exact hlt⟩
  · exact ⟨0, by rw [t0, max_comm]; exact hlt⟩
  · exact ⟨1, by rw [t1]; exact hlt⟩
  · exact ⟨1, by rw [t1, max_comm]; exact hlt⟩
  · exact ⟨2, by rw [t2]; exact hlt⟩
  · exact ⟨2, by rw [t2, max_comm]; exact hlt⟩

theorem ne_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_9970 D u) (w : Valuation F Γ) (l : Fin 4)
    (hl : w (u l) = aux_sym_4 w u) : ∃ m, m ≠ l ∧ w (u m) = aux_sym_4 w u := by
  by_contra h
  push Not at h
  have hlt : ∀ m ∈ Finset.univ.erase l, w (u m) < aux_sym_4 w u := by
    intro m hm
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m))
      (h m (Finset.ne_of_mem_erase hm))
  have e : u l = -∑ i ∈ Finset.univ.erase l, u i := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    exact hu.eq
  have h0 : aux_sym_4 w u ≠ 0 := by
    rw [← hl]
    exact (Valuation.ne_zero_iff w).mpr (hu.ne l)
  have := Valuation.map_sum_lt w h0 hlt
  rw [← Valuation.map_neg, ← e, hl] at this
  exact lt_irrefl _ this

theorem aux_ne_lem_166 : ∀ k l m : Fin 4, ∃ x, x ≠ k ∧ x ≠ l ∧ x ≠ m := by
  decide

theorem aux_eq_lem_6214 (σ : Perm (Fin 4)) (y : Fin 4) (hy : y ≠ σ 0) :
    y = σ 1 ∨ y = σ 2 ∨ y = σ 3 := by
  obtain ⟨i, rfl⟩ := σ.surjective y
  fin_cases i <;> simp_all

theorem aux_injective_lem_243 {l k x m : Fin 4} (h1 : l ≠ k) (h2 : l ≠ x) (h3 : l ≠ m) (h4 : k ≠ x)
    (h5 : k ≠ m) (aux_sym_10106 : x ≠ m) : Function.Injective ![l, k, x, m] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem le_of_valuation_derivation_lem_410 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q) (hw : ∀ g, aux_sym_9748 (w g) = 0)
    (h_step_16022 : AuxNs1402 D w δ q u) (aux_sym_5944 : ¬ auxDef_5698 D w u) (hO : ¬ auxDef_11970 w u) :
    ∀ k, aux_sym_7353 D w δ (u ∘ swap 0 k) ≤ aux_sym_2 D w u := by
  obtain ⟨⟨-, -, h_step_22316, -⟩, -⟩ := hL
  have aux_sym_8036 := hu.ne
  have h_step_41701 : w 2 ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    exact (Valuation.ne_zero_iff w).mpr (by rw [← map_ofNat (algebraMap K F) 2]; exact h)
  let J : Fin 4 → F := fun k => aux_sym_4775 D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
    ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)
  have hjk : ∀ k, aux_sym_7353 D w δ (u ∘ swap 0 k) = w ((∏ i, u i) * J k ^ 7) / aux_sym_4 w u ^ 4 := by
    intro k
    have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
    unfold aux_sym_7353
    rw [eq_of_valuation_lem_136 w u (swap 0 k).bijective, hp]
  have aux_sym_1930 : aux_sym_4 w u ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 0))) ?_)
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  by_contra hcon
  push Not at hcon
  obtain ⟨aux_sym_5270, aux_sym_6142⟩ := hcon
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => aux_sym_7353 D w δ (u ∘ swap 0 k)) Finset.univ_nonempty
  have h_step_34892 : aux_sym_2 D w u < aux_sym_7353 D w δ (u ∘ swap 0 k) := aux_sym_6142.trans_le (hk aux_sym_5270 (Finset.mem_univ _))
  have hom := lt_of_valuation_derivation_lem_71 D w u aux_sym_8036 (J k) (by rw [← hjk]; exact h_step_34892)
  by_cases h_step_27684 : w (u k) = aux_sym_4 w u
  · have h_step_41279 : (swap (0 : Fin 4) k) 0 = k := swap_apply_left 0 k
    have h0 : w ((u ∘ swap 0 k) 0) = aux_sym_4 w u := by simpa [h_step_41279] using h_step_27684
    have hIs : auxDef_4460 D w δ q (u ∘ swap 0 k) (aux_sym_260 D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) := by
      refine Or.inr ⟨fun i hN => ?_, Or.inl ⟨?_, rfl⟩⟩
      · have := hN.1
        rw [show aux_sym_7863 i (u ∘ swap 0 k) = u ∘ ((swap (1 : Fin 4) i.succ).trans (swap 0 k)) from rfl,
          eq_of_valuation_derivation_lem_294 D w u ((swap (1 : Fin 4) i.succ).trans (swap 0 k)).bijective] at this
        exact lt_of_valuation_derivation_lem_3 D w aux_sym_8036 aux_sym_5944 _ this
      · rw [eq_of_valuation_lem_136 w u (swap 0 k).bijective]
        exact h0
    have aux_sym_8976 := h_step_16022 (swap 0 k) _ hIs
    have h_step_10213 : aux_sym_5734 D w δ u = aux_sym_7353 D w δ (u ∘ swap 0 k) ^ 14 := by
      rw [aux_sym_5734, dif_neg aux_sym_5944]
      congr 1
      apply le_antisymm
      · exact max_le h_step_34892.le (Finset.sup_le fun l _ => hk l (Finset.mem_univ l))
      · exact le_max_of_le_right
          (Finset.le_sup (f := fun l => aux_sym_7353 D w δ (u ∘ swap 0 l)) (Finset.mem_univ k))
    have aux_sym_4336 : w (aux_sym_260 D δ q (u ∘ swap 0 k)) = w (J k) ^ 2 := by
      unfold aux_sym_260
      rw [neg_div, neg_div]
      exact eq_of_valuation_derivation_lem_171 D hA hF h_step_41701 (div_ne_zero (aux_sym_8036 _) (aux_sym_8036 _))
        (div_ne_zero (aux_sym_8036 _) (aux_sym_8036 _)) (hom _ _ ((swap 0 k).injective.ne (by decide)))
        (hom _ _ ((swap 0 k).injective.ne (by decide)))
    have h_step_13830 : aux_sym_344 w (u ∘ swap 0 k) (aux_sym_260 D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) =
        aux_sym_7353 D w δ (u ∘ swap 0 k) ^ 14 := by
      have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
      rw [hjk k]
      unfold aux_sym_344
      rw [hp]
      simp only [map_div₀, map_mul, map_pow]
      rw [aux_sym_4336, h0]
      field_simp
    rw [h_step_10213, h_step_13830] at aux_sym_8976
    exact lt_irrefl _ aux_sym_8976
  · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hl' : w (u l) = aux_sym_4 w u := hl.symm
    obtain ⟨m, hml, hm⟩ := ne_of_valuation_derivation_lem_2 hu w l hl'
    have hlk : l ≠ k := fun h => h_step_27684 (h ▸ hl')
    have aux_sym_1068 : m ≠ k := fun h => h_step_27684 (h ▸ hm)
    obtain ⟨x, hxk, hxl, hxm⟩ := aux_ne_lem_166 k l m
    have hfi := aux_injective_lem_243 hlk hxl.symm hml.symm hxk.symm aux_sym_1068.symm hxm
    have hf : Function.Bijective ![l, k, x, m] := Finite.injective_iff_bijective.mp hfi
    have cover : ∀ y, y ≠ l → y = k ∨ y = x ∨ y = m := by
      intro y hy
      obtain ⟨i, rfl⟩ := hf.2 y
      fin_cases i <;> simp_all
    have hK : w (u k * aux_sym_4775 D δ (u k / u m) (u x / u m) + u l * aux_sym_4775 D δ (u l / u m) (u x / u m)) ≤
        w (u m * aux_sym_165 D (u x / u m)) :=
      (h_step_22316 K F D (u ∘ ![l, k, x, m]) (of_derivation_lem_32 hu hf) w δ q h2 hA hF
        (by rw [eq_of_valuation_lem_136 w u hf]; exact hm)).1
    have hV : w (aux_sym_4775 D δ (u l / u m) (u x / u m)) = w (J k) :=
      eq_of_valuation_derivation_lem_170 D hA h_step_41701 aux_sym_8036 (x := (swap 0 k) 1) (y := (swap 0 k) 2) (z := (swap 0 k) 3)
        ((swap 0 k).injective.ne (by decide)) ((swap 0 k).injective.ne (by decide))
        ((swap 0 k).injective.ne (by decide)) hom
        (aux_eq_lem_6214 (swap 0 k) l (by rw [swap_apply_left]; exact hlk))
        (aux_eq_lem_6214 (swap 0 k) x (by rw [swap_apply_left]; exact hxk))
        (aux_eq_lem_6214 (swap 0 k) m (by rw [swap_apply_left]; exact aux_sym_1068))
        hxl.symm hml.symm hxm
    have hV0 : 0 < w (J k) := lt_of_le_of_lt zero_le (hom l m hml.symm)
    have hlt : w (u m * aux_sym_165 D (u x / u m)) < w (u l * aux_sym_4775 D δ (u l / u m) (u x / u m)) := by
      rw [map_mul, map_mul, hm, hl', hV]
      exact mul_lt_mul_of_pos_left (hom x m hxm) (zero_lt_iff.mpr aux_sym_1930)
    have heq : w (u k * aux_sym_4775 D δ (u k / u m) (u x / u m)) =
        w (u l * aux_sym_4775 D δ (u l / u m) (u x / u m)) := by
      have h1 := hK.trans_lt hlt
      have e : u k * aux_sym_4775 D δ (u k / u m) (u x / u m) = -(u l * aux_sym_4775 D δ (u l / u m) (u x / u m)) +
          (u k * aux_sym_4775 D δ (u k / u m) (u x / u m) + u l * aux_sym_4775 D δ (u l / u m) (u x / u m)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
    have hWV : w (J k) < w (aux_sym_4775 D δ (u k / u m) (u x / u m)) := by
      by_contra hle
      rw [not_lt] at hle
      have hk' : w (u k) < aux_sym_4 w u :=
        lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)) h_step_27684
      rw [map_mul, map_mul, hl', hV] at heq
      have := (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (mul_lt_mul_of_pos_right hk' hV0)
      rw [heq] at this
      exact lt_irrefl _ this
    have hom' : ∀ i j, i ≠ j → w (aux_sym_165 D (u i / u j)) <
        w (aux_sym_4775 D δ (u k / u m) (u x / u m)) := fun i j h => (hom i j h).trans hWV
    have h_step_17229 : ∀ i : Fin 4, i ≠ 0 → (swap 0 l) i ≠ l := fun i hi => by
      rw [← swap_apply_left (0 : Fin 4) l]
      exact (swap 0 l).injective.ne hi
    have h_step_3082 : w (J l) = w (aux_sym_4775 D δ (u k / u m) (u x / u m)) :=
      eq_of_valuation_derivation_lem_170 D hA h_step_41701 aux_sym_8036 hxk.symm aux_sym_1068.symm hxm hom'
        (cover _ (h_step_17229 _ (by decide)))
        (cover _ (h_step_17229 _ (by decide)))
        (cover _ (h_step_17229 _ (by decide)))
        ((swap 0 l).injective.ne (by decide)) ((swap 0 l).injective.ne (by decide))
        ((swap 0 l).injective.ne (by decide))
    have hP : 0 < w (∏ i, u i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => aux_sym_8036 i))
    have h_step_28252 : aux_sym_7353 D w δ (u ∘ swap 0 k) < aux_sym_7353 D w δ (u ∘ swap 0 l) := by
      rw [hjk, hjk, map_mul, map_mul, map_pow, map_pow, h_step_3082, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hWV zero_le (by norm_num)) hP)
        (zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 4 aux_sym_1930)))
    exact absurd (hk l (Finset.mem_univ l)) (not_le.mpr h_step_28252)

theorem lt_of_valuation_lem_109 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    {g : Γ} (hx : w x ≤ g) (hg : g ≠ 0) : w (2 * x) < g := by
  rw [map_mul]
  calc w 2 * w x ≤ w 2 * g := mul_le_mul_of_nonneg_left hx zero_le
    _ < g := mul_lt_of_lt_one_left (zero_lt_iff.mpr hg) h2

theorem aux_lt_lem_675 {a b c : Γ} (h : a * b < a * c) : b < c :=
  lt_of_mul_lt_mul_left h zero_le

theorem lt_of_valuation_lem_32 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (aux_sym_3145 : w (V 0 + V 1) < N) (h_step_32407 : w (V 0 + V 2) < N)
    (h12 : w (V 1 + V 2) < N) : ∀ i j, w (V i + V j) < N := by
  have hii : ∀ i, w (V i + V i) < N := fun i => by
    rw [← two_mul]; exact lt_of_valuation_lem_109 w h2 (hV i).le hN
  have h_step_12017 : w (V 0 + V 3) < N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg]; exact h12
  have h13 : w (V 1 + V 3) < N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg]; exact h_step_32407
  have h23 : w (V 2 + V 3) < N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg]; exact aux_sym_3145
  have h_step_42554 : w (V 1 + V 0) < N := by rw [add_comm]; exact aux_sym_3145
  have h_step_41701 : w (V 2 + V 0) < N := by rw [add_comm]; exact h_step_32407
  have h_step_38790 : w (V 3 + V 0) < N := by rw [add_comm]; exact h_step_12017
  have h21 : w (V 2 + V 1) < N := by rw [add_comm]; exact h12
  have h31 : w (V 3 + V 1) < N := by rw [add_comm]; exact h13
  have h32 : w (V 3 + V 2) < N := by rw [add_comm]; exact h23
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hii _ | assumption

theorem lt_of_valuation_lem_110 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V P : Fin 4 → F) (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (h_step_9506 : P 3 = 0)
    (hR1 : V 0 * P 0 + V 1 * P 1 + V 2 * P 2 = 0)
    (hp0 : w (P 0) = ε) (hp : ∀ i, w (P i) ≤ ε) (h_step_2433 : w (P 1 - P 2 + P 0) < ε)
    (aux_sym_1266 : ε ≤ max (w (P 0 - P 1)) (w (P 2 - P 3)))
    (hZ2 : ε ≤ max (w (P 0 - P 2)) (w (P 1 - P 3)))
    (hO : ∃ i j, ¬ w (V i + V j) < N) :
    ∃ η, ∀ k l, k ≠ l → w (V k + V l) = N ∧
      w ((P k - P l) - η * (V k + V l)) < w (η * (V k + V l)) := by
  have h_step_18230 : N * ε ≠ 0 := mul_ne_zero hN hε
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have aux_sym_6804 : 0 < N := zero_lt_iff.mpr hN
  have hle : ∀ i j, w (V i + V j) ≤ N := fun i j =>
    Valuation.map_add_le w (hV i).le (hV j).le
  set e := P 1 - P 2 + P 0 with he
  have hX : w ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) < N * ε := by
    rw [show (V 1 + V 2) * P 2 + (V 0 + V 1) * P 0 = 2 * (V 1 * P 0) - V 1 * e by
      rw [he]; linear_combination hR1]
    refine Valuation.map_sub_lt w (lt_of_valuation_lem_109 w h2 ?_ h_step_18230) ?_
    · rw [map_mul, hV, hp0]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left h_step_2433 aux_sym_6804
  have aux_sym_8200 : ∀ a b : F, w a < N → w b ≤ ε → w (a * b) < N * ε := fun a b ha hb => by
    rw [map_mul]
    calc w a * w b ≤ w a * ε := mul_le_mul_of_nonneg_left hb zero_le
      _ < N * ε := mul_lt_mul_of_pos_right ha hε0
  have h_step_27684 : ∀ a b : F, w a = N → w (a * b) < N * ε → w b < ε := fun a b ha h => by
    rw [map_mul, ha] at h; exact aux_lt_lem_675 h
  have h12 : w (V 1 + V 2) = N := by
    refine le_antisymm (hle 1 2) (not_lt.mp fun h12 => ?_)
    have aux_sym_3145 : w (V 0 + V 1) < N := by
      have : w ((V 0 + V 1) * P 0) < N * ε := by
        rw [show (V 0 + V 1) * P 0 =
          ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 1 + V 2) * P 2 by ring]
        exact Valuation.map_sub_lt w hX (aux_sym_8200 _ _ h12 (hp 2))
      rw [map_mul, hp0] at this
      exact lt_of_mul_lt_mul_right this hε0.le
    have h_step_32407 : w (V 0 + V 2) < N := by
      rw [show V 0 + V 2 = (V 0 + V 1) - (V 1 + V 2) + 2 * V 2 by ring]
      exact Valuation.map_add_lt w (Valuation.map_sub_lt w aux_sym_3145 h12)
        (lt_of_valuation_lem_109 w h2 (hV 2).le hN)
    obtain ⟨i, j, hij⟩ := hO
    exact hij (lt_of_valuation_lem_32 w h2 V N hN hV hs aux_sym_3145 h_step_32407 h12 i j)
  have h_step_32407 : w (V 0 + V 2) = N := by
    refine le_antisymm (hle 0 2) (not_lt.mp fun h_step_32407 => ?_)
    have aux_sym_4074 : w (P 2 + P 0) < ε := by
      refine h_step_27684 (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * (P 2 + P 0) = ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0)
        - (V 0 + V 2) * P 0 + 2 * (V 2 * P 0) by ring]
      refine Valuation.map_add_lt w (Valuation.map_sub_lt w hX (aux_sym_8200 _ _ h_step_32407 (hp 0))) ?_
      exact lt_of_valuation_lem_109 w h2 (by rw [map_mul, hV, hp0]) h_step_18230
    have ha : w (P 0 - P 2) < ε := by
      rw [show P 0 - P 2 = (P 2 + P 0) - 2 * P 2 by ring]
      exact Valuation.map_sub_lt w aux_sym_4074 (lt_of_valuation_lem_109 w h2 (hp 2) hε)
    have hb : w (P 1 - P 3) < ε := by
      rw [h_step_9506, sub_zero, show P 1 = e + (P 2 + P 0) - 2 * P 0 by rw [he]; ring]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w h_step_2433 aux_sym_4074)
        (lt_of_valuation_lem_109 w h2 (hp 0) hε)
    exact absurd hZ2 (not_le.mpr (max_lt ha hb))
  have aux_sym_3145 : w (V 0 + V 1) = N := by
    refine le_antisymm (hle 0 1) (not_lt.mp fun aux_sym_3145 => ?_)
    have hb : w (P 2) < ε := by
      refine h_step_27684 (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * P 2 =
        ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 0 + V 1) * P 0 by ring]
      exact Valuation.map_sub_lt w hX (aux_sym_8200 _ _ aux_sym_3145 (hp 0))
    have ha : w (P 0 - P 1) < ε := by
      rw [show P 0 - P 1 = 2 * P 0 - e - P 2 by rw [he]; ring]
      exact Valuation.map_sub_lt w
        (Valuation.map_sub_lt w (lt_of_valuation_lem_109 w h2 (hp 0) hε) h_step_2433) hb
    exact absurd aux_sym_1266 (not_le.mpr (max_lt ha (by rw [h_step_9506, sub_zero]; exact hb)))
  have h_step_12017 : w (V 0 + V 3) = N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg, h12]
  have h13 : w (V 1 + V 3) = N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg, h_step_32407]
  have h23 : w (V 2 + V 3) = N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg, aux_sym_3145]
  have h_step_41255 : V 0 + V 3 ≠ 0 := by
    intro h; rw [h, map_zero] at h_step_12017; exact hN h_step_12017.symm
  refine ⟨P 0 / (V 0 + V 3), ?_⟩
  set η := P 0 / (V 0 + V 3) with h_step_55017
  have h_step_25833 : P 0 = η * (V 0 + V 3) := by rw [h_step_55017, div_mul_cancel₀ _ h_step_41255]
  have h_step_38330 : w η * N = ε := by rw [h_step_55017, map_div₀, h_step_12017, hp0, div_mul_cancel₀ _ hN]
  have h_step_40036 : ∀ x : F, w x = N → w (2 * (η * x)) < ε := fun x hx =>
    lt_of_valuation_lem_109 w h2 (by rw [map_mul, hx, h_step_38330]) hε
  have h_step_1455 : w ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) < ε := by
    rw [show (P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3)) = -(2 * (η * V 2)) - e by
      rw [he]; linear_combination h_step_25833 + η * hs]
    exact Valuation.map_sub_lt w (by rw [Valuation.map_neg]; exact h_step_40036 _ (hV 2)) h_step_2433
  have hQ : w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ N * N := by
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_ <;>
      rw [map_mul, hV, hV]
  have aux_sym_1538 : w (P 1 - η * (V 1 + V 3)) < ε := by
    refine h_step_27684 (V 1 + V 2) _ h12 ?_
    rw [show (V 1 + V 2) * (P 1 - η * (V 1 + V 3)) =
      2 * (η * (V 0 * V 1 + V 0 * V 2 + V 1 * V 2))
        - V 2 * ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by
      linear_combination hR1 - V 0 * h_step_25833 - η * (V 0 + V 1 + V 2) * hs]
    refine Valuation.map_sub_lt w (lt_of_valuation_lem_109 w h2 ?_ h_step_18230) ?_
    · rw [map_mul]
      calc w η * w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ w η * (N * N) :=
            mul_le_mul_of_nonneg_left hQ zero_le
        _ = N * ε := by rw [← mul_assoc, h_step_38330, mul_comm]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left h_step_1455 aux_sym_6804
  have aux_sym_5488 : w (P 2 - η * (V 2 + V 3)) < ε := by
    rw [show P 2 - η * (V 2 + V 3) = (P 1 - η * (V 1 + V 3)) +
      ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by ring]
    exact Valuation.map_add_lt w aux_sym_1538 h_step_1455
  have hd : ∀ k, w (P k - η * (V k + V 3)) < ε := by
    intro k
    fin_cases k
    · show w (P 0 - η * (V 0 + V 3)) < ε
      rw [← h_step_25833, sub_self, map_zero]; exact hε0
    · exact aux_sym_1538
    · exact aux_sym_5488
    · show w (P 3 - η * (V 3 + V 3)) < ε
      rw [h_step_9506, zero_sub, Valuation.map_neg, ← two_mul, mul_left_comm]
      exact h_step_40036 _ (hV 3)
  have hsum : ∀ k l, k ≠ l → w (V k + V l) = N := by
    have h_step_42554 : w (V 1 + V 0) = N := by rw [add_comm]; exact aux_sym_3145
    have h_step_41701 : w (V 2 + V 0) = N := by rw [add_comm]; exact h_step_32407
    have h_step_38790 : w (V 3 + V 0) = N := by rw [add_comm]; exact h_step_12017
    have h21 : w (V 2 + V 1) = N := by rw [add_comm]; exact h12
    have h31 : w (V 3 + V 1) = N := by rw [add_comm]; exact h13
    have h32 : w (V 3 + V 2) = N := by rw [add_comm]; exact h23
    intro k l aux_sym_8910
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl aux_sym_8910 | assumption
  intro k l aux_sym_8910
  refine ⟨hsum k l aux_sym_8910, ?_⟩
  rw [map_mul, hsum k l aux_sym_8910, h_step_38330]
  rw [show (P k - P l) - η * (V k + V l) = (P k - η * (V k + V 3)) - (P l - η * (V l + V 3))
    - 2 * (η * V l) by ring]
  exact Valuation.map_sub_lt w (Valuation.map_sub_lt w (hd k) (hd l)) (h_step_40036 _ (hV l))

theorem eq_of_derivation_lem_197 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  simp only [aux_sym_165, Derivation.leibniz_div, smul_eq_mul]
  field_simp

theorem eq_of_valuation_lem_211 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ)
    (aux_sym_6589 : ∀ i, w (v i) = N) : aux_sym_4 w v = N := by
  simp only [aux_sym_4, aux_sym_6589]; exact Finset.sup_const Finset.univ_nonempty N

theorem eq_of_valuation_derivation_lem_326 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (aux_sym_6589 : ∀ i, w (v i) = N)
    (i j : Fin 4) : pp D w v i j = w (aux_sym_165 D (v i / v j)) ^ 7 := by
  rw [pp, eq_of_valuation_lem_211 w v N aux_sym_6589, map_mul, map_mul, aux_sym_6589, aux_sym_6589, Valuation.map_pow, sq,
    mul_div_cancel_left₀ _ (mul_ne_zero hN hN)]

theorem eq_of_valuation_derivation_lem_261 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0)
    (aux_sym_6589 : ∀ i, w (v i) = N) : aux_sym_7353 D w δ v = w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  rw [aux_sym_7353, eq_of_valuation_lem_211 w v N aux_sym_6589, map_mul, map_prod, Valuation.map_pow]
  simp only [aux_sym_6589, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hN)

theorem aux_le_lem_6056 {ε a b : Γ} (h : ε ≤ max a b) : ε ^ 7 ≤ max (a ^ 7) (b ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 7)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 7)

theorem lt_of_valuation_lem_197 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {M g : Γ}
    (hM : M ≤ g) (hg : g ≠ 0) : w 2 * M ^ 2 < g ^ 2 :=
  calc w 2 * M ^ 2 ≤ w 2 * g ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hM 2) zero_le
    _ < g ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hg)) h2

theorem aux_le_lem_10545 {ε : Γ} (W : Fin 4 → Fin 4 → Γ) (h_step_42554 : W 1 0 = W 0 1)
    (h_step_41701 : W 2 0 = W 0 2) (h_step_38790 : W 3 0 = W 0 3) (h21 : W 2 1 = W 1 2) (h31 : W 3 1 = W 1 3)
    (h32 : W 3 2 = W 2 3) (t0 : ε ≤ W 0 1 ∨ ε ≤ W 2 3) (t1 : ε ≤ W 0 2 ∨ ε ≤ W 1 3)
    (t2 : ε ≤ W 0 3 ∨ ε ≤ W 1 2) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (aux_sym_5150 : a ≠ d)
    (hbc : b ≠ c) (aux_sym_7917 : b ≠ d) (hcd : c ≠ d) : ε ≤ W a b ∨ ε ≤ W c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (try simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq,
      not_true_eq_false, h_step_42554, h_step_41701, h_step_38790, h21, h31, h32] at *) <;> tauto

theorem lt_of_valuation_derivation_lem_19 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q)
    (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (h_step_27684 : ∀ k, w (u k) = N)
    (hmax : ∀ i j, w (aux_sym_165 D (u i / u j)) ≤ ε)
    (h_step_34372 : ∀ i j, i ≠ 3 → j ≠ 3 → w (aux_sym_4775 D δ (u i / u 3) (u j / u 3)) ≤ ε)
    (h_step_28323 : ∀ σ : Perm (Fin 4), w (aux_sym_260 D δ q (u ∘ σ)) < ε ^ 2) (σ : Perm (Fin 4))
    (h_step_36236 : σ 3 = 3) (hσ2 : w (aux_sym_165 D (u (σ 2) / u 3)) = ε) :
    w (aux_sym_165 D (u (σ 0) / u (σ 1)) + aux_sym_165 D (u (σ 2) / u 3)) < ε := by
  have aux_sym_6589 : ∀ i, w ((u ∘ σ) i) = N := fun i => h_step_27684 _
  have h_step_2799 : aux_sym_9970 D (u ∘ σ) := by
    refine ⟨(Equiv.sum_comp σ u).trans hu.eq, fun i => hu.ne _,
      fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
  have hK := (hL.1.2.2.1 K F D (u ∘ σ) h_step_2799 w δ q h2 hA hF
    (by rw [eq_of_valuation_lem_211 w _ N aux_sym_6589]; exact aux_sym_6589 3)).2
  have aux_sym_8036 : ∀ x : Fin 4, x ≠ 3 → σ x ≠ 3 := fun x hx h =>
    hx (σ.injective (h.trans h_step_36236.symm))
  have hs1 : size D w δ ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, h_step_36236]
    exact max_le (h_step_34372 _ _ (aux_sym_8036 1 (by decide)) (aux_sym_8036 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hs0 : size D w δ ((u ∘ σ) 0 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, h_step_36236]
    exact max_le (h_step_34372 _ _ (aux_sym_8036 0 (by decide)) (aux_sym_8036 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hK2 := lt_of_le_of_lt hK (lt_of_valuation_lem_197 w h2 (max_le (max_le
    (by rw [aux_sym_6589]; exact mul_le_mul_of_nonneg_left hs1 zero_le)
    (by rw [aux_sym_6589]; exact mul_le_mul_of_nonneg_left hs0 zero_le))
    (by rw [map_mul, aux_sym_6589]; exact mul_le_mul_of_nonneg_left (hmax _ _) zero_le))
    (mul_ne_zero hN hε))
  have hA' : w (aux_sym_260 D δ q (u ∘ σ)) < ε ^ 2 := h_step_28323 σ
  have hB' : w (aux_sym_260 D δ q ((u ∘ σ) ∘ swap 0 1)) < ε ^ 2 := by
    have e : (u ∘ σ) ∘ swap 0 1 = u ∘ ⇑(σ * swap (0 : Fin 4) 1 : Perm (Fin 4)) := by
      rw [Perm.coe_mul]; rfl
    rw [e]; exact h_step_28323 _
  have hsq : ∀ (x : F) (y : F), w x = N → w y < ε ^ 2 → w (x ^ 2 * y) < (N * ε) ^ 2 :=
    fun x y hx hy => by
      rw [map_mul, Valuation.map_pow, hx, mul_pow]
      exact mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr (pow_ne_zero 2 hN))
  have hlt := Valuation.map_sub_lt w (Valuation.map_add_lt w (hsq _ _ (aux_sym_6589 1) hA')
    (hsq _ _ (aux_sym_6589 0) hB')) hK2
  rw [sub_sub_cancel] at hlt
  have hom : w (aux_sym_165 D ((u ∘ σ) 2 / (u ∘ σ) 3)) = ε := by
    simp only [Function.comp_apply, h_step_36236]; exact hσ2
  have hg : aux_sym_9676 D (u ∘ σ) = aux_sym_165 D (u (σ 0) / u (σ 1)) + aux_sym_165 D (u (σ 2) / u 3) := by
    simp only [aux_sym_9676, Function.comp_apply, h_step_36236]
  rw [map_mul, map_mul, map_mul, aux_sym_6589, aux_sym_6589, hom, hg,
    show (N * ε) ^ 2 = N * N * ε * ε by rw [mul_pow, sq, sq, ← mul_assoc]] at hlt
  exact aux_lt_lem_675 hlt

theorem exists_of_valuation_derivation_lem_2 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q) (hw : ∀ g, aux_sym_9748 (w g) = 0)
    (h_step_16022 : AuxNs1402 D w δ q u) (aux_sym_5944 : ¬ auxDef_5698 D w u) (hO : ¬ auxDef_11970 w u)
    (aux_sym_5952 : ∀ k, aux_sym_7353 D w δ (u ∘ swap 0 k) ≤ aux_sym_2 D w u) (h_step_27684 : ∀ k, w (u k) = aux_sym_4 w u) :
    ∃ η, AuxNs38 D w u η := by
  set N := aux_sym_4 w u with h_step_50861
  have hN : N ≠ 0 := by rw [← h_step_27684 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have aux_sym_6804 : 0 < N := zero_lt_iff.mpr hN
  have aux_sym_10012 : ∀ i j, aux_sym_165 D (u i / u j) = aux_sym_165 D (u i) - aux_sym_165 D (u j) := fun i j =>
    eq_of_derivation_lem_197 D (hu.ne i) (hu.ne j)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => w (aux_sym_165 D (u i / u 3))) Finset.univ_nonempty
  set ε := w (aux_sym_165 D (u m / u 3)) with h_step_14735
  have hmax : ∀ i j, w (aux_sym_165 D (u i / u j)) ≤ ε := by
    intro i j
    rw [show aux_sym_165 D (u i / u j) = aux_sym_165 D (u i / u 3) - aux_sym_165 D (u j / u 3) by
      rw [aux_sym_10012, aux_sym_10012, aux_sym_10012]; ring]
    exact Valuation.map_sub_le w (hm i (Finset.mem_univ _)) (hm j (Finset.mem_univ _))
  have h_step_18722 : ∀ σ : Perm (Fin 4), ∀ i, w ((u ∘ σ) i) = N := fun σ i => h_step_27684 _
  have hpp : ∀ v : Fin 4 → F, (∀ i, w (v i) = N) →
      ∀ i j, pp D w v i j = w (aux_sym_165 D (v i / v j)) ^ 7 :=
    fun v aux_sym_6589 => eq_of_valuation_derivation_lem_326 D w v N hN aux_sym_6589
  have h_step_9714 : ∀ σ : Perm (Fin 4), aux_sym_2 D w (u ∘ σ) ≤ ε ^ 7 := fun σ =>
    Finset.sup_le fun c _ => by
      rw [hpp _ (h_step_18722 σ)]; exact pow_le_pow_left₀ zero_le (hmax _ _) 7
  have hep : aux_sym_2 D w u = ε ^ 7 := by
    apply le_antisymm (h_step_9714 1)
    rw [h_step_14735, ← hpp u h_step_27684 m 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (m, 3))
  have h_step_10213 : aux_sym_5734 D w δ u = (ε ^ 7) ^ 14 := by
    unfold aux_sym_5734; rw [dif_neg aux_sym_5944, max_eq_left (Finset.sup_le fun k _ => aux_sym_5952 k), hep]
  have hε : ε ≠ 0 := by
    intro h
    have := (hL.2.1 K F D u hu w δ q h2 hA hF).1
    rw [h_step_10213, h] at this; simp at this
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have h_step_28093 : ∀ i : Fin 3, ε ≤ max (w (aux_sym_165 D (u (swap 1 i.succ 0) / u (swap 1 i.succ 1))))
      (w (aux_sym_165 D (u (swap 1 i.succ 2) / u (swap 1 i.succ 3)))) := by
    intro i
    have h := not_lt.mp fun h => aux_sym_5944 ⟨i, h⟩
    have aux_sym_6589 : ∀ j, w (aux_sym_7863 i u j) = N := fun j => h_step_27684 _
    rw [aux_sym_6, hpp _ aux_sym_6589, hpp _ aux_sym_6589, hep] at h
    by_contra hc
    push Not at hc
    have := max_lt
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hc) zero_le (by norm_num : 7 ≠ 0))
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hc) zero_le (by norm_num : 7 ≠ 0))
    exact absurd h (not_le.mpr this)
  have h_step_12413 : ∀ a b, w (aux_sym_165 D (u a / u b)) = w (aux_sym_165 D (u b / u a)) := fun a b => by
    rw [aux_sym_10012, aux_sym_10012, Valuation.map_sub_swap]
  have h_step_17293 : ∀ (i : Fin 3) (a b c d : Fin 4), swap 1 i.succ 0 = a → swap 1 i.succ 1 = b →
      swap 1 i.succ 2 = c → swap 1 i.succ 3 = d →
      ε ≤ w (aux_sym_165 D (u a / u b)) ∨ ε ≤ w (aux_sym_165 D (u c / u d)) := by
    intro i a b c d ha hb hc hd
    have := h_step_28093 i
    rw [ha, hb, hc, hd] at this
    exact le_max_iff.mp this
  have h_step_16059 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (aux_sym_165 D (u a / u b))) (w (aux_sym_165 D (u c / u d))) := fun a b c d h1 h2 h3 h4 h5 aux_sym_10106 =>
    le_max_iff.mpr (aux_le_lem_10545 (fun a b => w (aux_sym_165 D (u a / u b))) (h_step_12413 1 0) (h_step_12413 2 0)
      (h_step_12413 3 0) (h_step_12413 2 1) (h_step_12413 3 1) (h_step_12413 3 2) (h_step_17293 0 0 1 2 3 (by decide) (by decide)
        (by decide) (by decide))
      (h_step_17293 1 0 2 1 3 (by decide) (by decide) (by decide) (by decide))
      (by
        have h := h_step_17293 2 0 3 2 1 (by decide) (by decide) (by decide) (by decide)
        rwa [h_step_12413 2 1] at h)
      a b c d h1 h2 h3 h4 h5 aux_sym_10106)
  have h_step_42453 : ∀ σ : Perm (Fin 4), ∀ i : Fin 3, ¬ aux_sym_7087 D w (aux_sym_7863 i (u ∘ σ)) := by
    intro σ i aux_sym_3331
    have aux_sym_6589 : ∀ j, w (aux_sym_7863 i (u ∘ σ) j) = N := fun j => h_step_27684 _
    have h1 := aux_sym_3331.1
    rw [aux_sym_6, hpp _ aux_sym_6589, hpp _ aux_sym_6589] at h1
    have h2' : aux_sym_2 D w (aux_sym_7863 i (u ∘ σ)) ≤ ε ^ 7 := h_step_9714 ((swap 1 i.succ).trans σ)
    set π : Perm (Fin 4) := (swap 1 i.succ).trans σ with hπ
    have hp := h_step_16059 (π 0) (π 1) (π 2) (π 3) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
    exact absurd (h1.trans_le h2') (not_lt.mpr (aux_le_lem_6056 hp))
  have h_step_28323 : ∀ σ : Perm (Fin 4), w (aux_sym_260 D δ q (u ∘ σ)) < ε ^ 2 := by
    intro σ
    have aux_sym_8976 := h_step_16022 σ (aux_sym_260 D δ q (u ∘ σ) / (u ∘ σ) 0)
      (Or.inr ⟨h_step_42453 σ, Or.inl ⟨by rw [eq_of_valuation_lem_211 w _ N (h_step_18722 σ)]; exact h_step_18722 σ 0, rfl⟩⟩)
    have hx : w ((∏ i, (u ∘ σ) i) ^ 2 * (aux_sym_260 D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0)
        = w (aux_sym_260 D δ q (u ∘ σ)) ^ 7 := by
      rw [map_div₀, map_mul, Valuation.map_pow, Valuation.map_pow, map_prod, map_div₀]
      simp only [h_step_18722 σ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    have e1 : (w (aux_sym_260 D δ q (u ∘ σ)) ^ 7) ^ 7 = w (aux_sym_260 D δ q (u ∘ σ)) ^ 49 := by
      rw [← pow_mul]
    have e2 : (ε ^ 7) ^ 14 = (ε ^ 2) ^ 49 := by rw [← pow_mul, ← pow_mul]
    rw [h_step_10213, aux_sym_344, hx, e1, e2] at aux_sym_8976
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp aux_sym_8976
  have h_step_37976 : ∀ k, w (aux_sym_4775 D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ ε := by
    intro k
    have h := aux_sym_5952 k
    rw [eq_of_valuation_derivation_lem_261 D w δ (u ∘ swap 0 k) N hN (fun i => h_step_27684 _), hep] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have h_step_24080 : ∀ g h, aux_sym_4775 D δ h g = - aux_sym_4775 D δ g h := by
    intro g h; simp only [aux_sym_4775, symbol]; ring
  have h_step_34372 : ∀ i j, i ≠ 3 → j ≠ 3 → w (aux_sym_4775 D δ (u i / u 3) (u j / u 3)) ≤ ε := by
    have a0 : w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ≤ ε := h_step_37976 0 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a1 : w (aux_sym_4775 D δ (u 0 / u 3) (u 2 / u 3)) ≤ ε := h_step_37976 1 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a2 : w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ≤ ε := h_step_37976 2 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have aux_sym_3389 : w (aux_sym_4775 D δ (u 2 / u 3) (u 1 / u 3)) ≤ ε := by rwa [h_step_24080, Valuation.map_neg]
    have aux_sym_8407 : w (aux_sym_4775 D δ (u 2 / u 3) (u 0 / u 3)) ≤ ε := by rwa [h_step_24080, Valuation.map_neg]
    have aux_sym_6691 : w (aux_sym_4775 D δ (u 0 / u 3) (u 1 / u 3)) ≤ ε := by rwa [h_step_24080, Valuation.map_neg]
    have hd : ∀ g, w (aux_sym_4775 D δ g g) ≤ ε := fun g => by simp [aux_sym_4775, symbol]
    have d0 := hd (u 0 / u 3)
    have d1 := hd (u 1 / u 3)
    have d2 := hd (u 2 / u 3)
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first | assumption | (simp at hi; done) | (simp at hj; done)
  have aux_sym_2022 := lt_of_valuation_derivation_lem_19 hL D u hu w δ q h2 hA hF N ε hN hε h_step_27684 hmax h_step_34372 h_step_28323
  have aux_sym_1236 : m ≠ 3 := by
    rintro rfl; apply hε; rw [h_step_14735, div_self (hu.ne 3)]; simp [aux_sym_165]
  obtain ⟨τ, h_step_20523, h_step_31128, h_step_35642⟩ : ∃ τ : Perm (Fin 4), τ 3 = 3 ∧ τ 0 = m ∧ ∀ x, τ (τ x) = x :=
    ⟨swap 0 m, swap_apply_of_ne_of_ne (by decide) (Ne.symm aux_sym_1236), swap_apply_left 0 m,
      swap_apply_self 0 m⟩
  have h_step_11803 : ∀ i, w ((u ∘ τ) i) = N := fun i => h_step_27684 _
  have hs : (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    rw [← Fin.sum_univ_four]; exact (Equiv.sum_comp τ u).trans hu.eq
  have h_step_13890 : ∀ k, aux_sym_165 D ((u ∘ τ) k / (u ∘ τ) 3) = aux_sym_165 D ((u ∘ τ) k) - aux_sym_165 D ((u ∘ τ) 3) :=
    fun k => aux_sym_10012 (τ k) (τ 3)
  have h_step_9506 : aux_sym_165 D ((u ∘ τ) 3 / (u ∘ τ) 3) = 0 := by rw [h_step_13890, sub_self]
  have hR1 : (u ∘ τ) 0 * aux_sym_165 D ((u ∘ τ) 0 / (u ∘ τ) 3) + (u ∘ τ) 1 * aux_sym_165 D ((u ∘ τ) 1 / (u ∘ τ) 3)
      + (u ∘ τ) 2 * aux_sym_165 D ((u ∘ τ) 2 / (u ∘ τ) 3) = 0 := by
    have h_step_43665 : ∀ k, (u ∘ τ) k * aux_sym_165 D ((u ∘ τ) k) = D ((u ∘ τ) k) := fun k => by
      rw [aux_sym_165, mul_div_cancel₀ _ (show (u ∘ τ) k ≠ 0 from hu.ne _)]
    have hD : D ((u ∘ τ) 0) + D ((u ∘ τ) 1) + D ((u ∘ τ) 2) + D ((u ∘ τ) 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    rw [h_step_13890, h_step_13890, h_step_13890]
    linear_combination h_step_43665 0 + h_step_43665 1 + h_step_43665 2 + hD - aux_sym_165 D ((u ∘ τ) 3) * hs + h_step_43665 3
  have hp0 : w (aux_sym_165 D ((u ∘ τ) 0 / (u ∘ τ) 3)) = ε := by
    simp only [Function.comp_apply, h_step_31128, h_step_20523]
    exact h_step_14735.symm
  have h_step_2433 : w (aux_sym_165 D ((u ∘ τ) 1 / (u ∘ τ) 3) - aux_sym_165 D ((u ∘ τ) 2 / (u ∘ τ) 3)
      + aux_sym_165 D ((u ∘ τ) 0 / (u ∘ τ) 3)) < ε := by
    have aux_sym_9724 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 0 = 1 := by decide
    have h_step_16186 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 1 = 2 := by decide
    have aux_sym_5470 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 2 = 0 := by decide
    have h_step_5528 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 3 = 3 := by decide
    have h := aux_sym_2022 (τ * (swap 0 1 * swap 1 2)) (by rw [Perm.mul_apply, h_step_5528, h_step_20523])
      (by rw [Perm.mul_apply, aux_sym_5470, h_step_31128])
    simp only [Perm.mul_apply, aux_sym_9724, h_step_16186, aux_sym_5470, h_step_31128] at h
    have e : aux_sym_165 D ((u ∘ τ) 1 / (u ∘ τ) 3) - aux_sym_165 D ((u ∘ τ) 2 / (u ∘ τ) 3)
        + aux_sym_165 D ((u ∘ τ) 0 / (u ∘ τ) 3) = aux_sym_165 D (u (τ 1) / u (τ 2)) + aux_sym_165 D (u m / u 3) := by
      simp only [Function.comp_apply, h_step_31128, h_step_20523, aux_sym_10012]; ring
    rw [e]; exact h
  have hZ' : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (aux_sym_165 D ((u ∘ τ) a / (u ∘ τ) 3) - aux_sym_165 D ((u ∘ τ) b / (u ∘ τ) 3)))
        (w (aux_sym_165 D ((u ∘ τ) c / (u ∘ τ) 3) - aux_sym_165 D ((u ∘ τ) d / (u ∘ τ) 3))) := by
    intro a b c d h1 h2 h3 h4 h5 aux_sym_10106
    have := h_step_16059 (τ a) (τ b) (τ c) (τ d) (τ.injective.ne h1) (τ.injective.ne h2)
      (τ.injective.ne h3) (τ.injective.ne h4) (τ.injective.ne h5) (τ.injective.ne aux_sym_10106)
    simp only [Function.comp_apply, aux_sym_10012] at this ⊢
    simpa only [sub_sub_sub_cancel_right] using this
  have h_step_27837 : ∃ i j, ¬ w ((u ∘ τ) i + (u ∘ τ) j) < N := by
    by_contra hc
    push Not at hc
    apply hO
    intro i j
    have := hc (τ i) (τ j)
    simpa only [Function.comp_apply, h_step_35642] using this
  obtain ⟨η, hη⟩ := lt_of_valuation_lem_110 w h2 (u ∘ τ) (fun k => aux_sym_165 D ((u ∘ τ) k / (u ∘ τ) 3)) N ε
    hN hε h_step_11803 hs h_step_9506 hR1 hp0 (fun i => hmax _ _) h_step_2433
    (hZ' 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hZ' 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h_step_27837
  refine ⟨η, ?_⟩
  unfold AuxNs38
  refine ⟨fun k hk => ?_, fun k l aux_sym_8910 _ _ => ?_, fun k l _ h => ?_⟩
  · have := (hη (τ 0) (τ k) (τ.injective.ne (Ne.symm hk))).1
    simpa only [Function.comp_apply, h_step_35642] using this
  · have := (hη (τ k) (τ l) (τ.injective.ne aux_sym_8910)).2
    simp only [Function.comp_apply, h_step_35642] at this
    rwa [aux_sym_10012 k, aux_sym_10012 l, sub_sub_sub_cancel_right, ← aux_sym_10012 k l] at this
  · exfalso
    rcases h with h | h <;> exact absurd (h_step_27684 _) (ne_of_lt h)

theorem eq_of_valuation_derivation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (k l : Fin 4) : pp D w u k l = pp D w u l k := by
  have h : aux_sym_165 D (u l / u k) = -aux_sym_165 D (u k / u l) := by
    have hk := hu k
    have hl := hu l
    simp only [aux_sym_165, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring
  rw [pp, pp, h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u k) (u l)]

theorem eq_of_valuation_sum_lem_5 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (a : Fin 4) (h_step_27684 : ∀ k, k ≠ a → w (u k) = aux_sym_4 w u)
    (ha : w (u a) < aux_sym_4 w u) (k : Fin 4) (hk : k ≠ 0) : w (u 0 + u k) = aux_sym_4 w u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have key : ∀ x y, w x < aux_sym_4 w u → w y = aux_sym_4 w u → w (x + y) = aux_sym_4 w u := fun x y hx hy =>
    (w.map_add_eq_of_lt_right (hy ▸ hx)).trans hy
  have aux_sym_4918 : ∀ x y z, x = -(y + z) → w y < aux_sym_4 w u → w z = aux_sym_4 w u → w x = aux_sym_4 w u := by
    intro x y z h hy hz
    rw [h, Valuation.map_neg]
    exact key y z hy hz
  have h_step_40515 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h_step_40515 k with rfl | rfl | rfl | rfl <;> rcases h_step_40515 a with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hk
    | exact key _ _ ha (h_step_27684 _ (by decide))
    | (rw [add_comm]; exact key _ _ ha (h_step_27684 _ (by decide)))
    | exact aux_sym_4918 _ _ (u 3) (by linear_combination h4) ha (h_step_27684 3 (by decide))
    | exact aux_sym_4918 _ _ (u 2) (by linear_combination h4) ha (h_step_27684 2 (by decide))
    | exact aux_sym_4918 _ _ (u 1) (by linear_combination h4) ha (h_step_27684 1 (by decide))

theorem ne_zero_of_valuation_derivation_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (h2 : w 2 < 1) (x : Fin 4 → F) (N : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (aux_sym_8036 : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) = N) (h2' : w (x 2) = N) (h3 : w (x 3) = N)
    (hM : aux_sym_165 D (x 1 / x 2) ≠ 0)
    (hp : w (x 0 * aux_sym_165 D (x 0 / x 3)) < N * w (aux_sym_165 D (x 1 / x 2))) :
    ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      w (aux_sym_165 D (x i / x j) - aux_sym_165 D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) <
        w (aux_sym_165 D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) := by
  set f : Fin 4 → F := fun i => D (x i) / x i with h_step_21895
  have hom : ∀ i j, aux_sym_165 D (x i / x j) = f i - f j := by
    intro i j
    have hi := aux_sym_8036 i
    have hj := aux_sym_8036 j
    simp only [aux_sym_165, h_step_21895, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [h_step_21895]
    field_simp [aux_sym_8036 i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : N ≠ 0 := by
    rw [← h1]
    simpa using aux_sym_8036 1
  have h_step_7190 : 0 < N := pos_iff_ne_zero.mpr hN
  simp only [hom] at hM hp
  have h_step_52482 : 0 < w (f 1 - f 2) := pos_iff_ne_zero.mpr (by simpa using hM)
  have hNM : 0 < N * w (f 1 - f 2) := mul_pos h_step_7190 h_step_52482
  have h_step_39173 : ∀ g, w g ≤ N * w (f 1 - f 2) → w (2 * g) < N * w (f 1 - f 2) := by
    intro g hg
    rw [map_mul]
    calc w 2 * w g ≤ w 2 * (N * w (f 1 - f 2)) := by gcongr
      _ < 1 * (N * w (f 1 - f 2)) := mul_lt_mul_of_pos_right h2 hNM
      _ = _ := one_mul _
  have hsum : ∀ y z, w y = N → w z < N → w (y + z) = N := fun y z hy hz =>
    (w.map_add_eq_of_lt_left (hy ▸ hz)).trans hy
  have hs : ∀ i j y z, x i + x j = -(y + z) → w y = N → w z < N → w (x i + x j) = N := by
    intro i j y z h hy hz
    rw [h, Valuation.map_neg]
    exact hsum y z hy hz
  have h12 : w (x 1 + x 2) = N := hs 1 2 (x 3) (x 0) (by linear_combination hx) h3 h0
  have h13 : w (x 1 + x 3) = N := hs 1 3 (x 2) (x 0) (by linear_combination hx) h2' h0
  have h23 : w (x 2 + x 3) = N := hs 2 3 (x 1) (x 0) (by linear_combination hx) h1 h0
  have h_step_19645 : x 1 + x 2 ≠ 0 := by
    intro h
    rw [h, map_zero] at h12
    exact hN h12.symm
  have aux_sym_3751 : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a - b) < N * w (f 1 - f 2) := fun a b ha hb => by
    rw [sub_eq_add_neg]
    exact w.map_add_lt ha (by rwa [Valuation.map_neg])
  have h_step_49980 : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a + b) < N * w (f 1 - f 2) := fun a b ha hb => w.map_add_lt ha hb
  have hA : w (x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) < N * w (f 1 - f 2) := by
    refine aux_sym_3751 _ _ ?_ hp
    rw [map_mul]
    exact mul_lt_mul_of_pos_right h0 h_step_52482
  have hle : ∀ y, w y = N → w ((f 1 - f 2) * y) ≤ N * w (f 1 - f 2) := fun y hy => by
    rw [map_mul, hy, mul_comm]
  have h_step_22545 : w (x 2 * (f 1 - f 2)) ≤ N * w (f 1 - f 2) := by
    rw [mul_comm]
    exact hle _ h2'
  have key : ∀ i j, w (x i + x j) = N → ∀ E, (f i - f j) * (x 1 + x 2) -
      (f 1 - f 2) * (x i + x j) = E → w E < N * w (f 1 - f 2) →
      w (f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j)) <
        w ((f 1 - f 2) / (x 1 + x 2) * (x i + x j)) := by
    intro i j hij E hE h_step_4305
    have hT : f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j) = E / (x 1 + x 2) := by
      rw [← hE]
      field_simp
    rw [hT, map_div₀, map_mul, map_div₀, h12, hij, div_mul_cancel₀ _ hN, div_lt_iff₀ h_step_7190,
      mul_comm]
    exact h_step_4305
  have hc : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j hi hj hij
  simp only [hom]
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij | skip
  ·
    refine key 1 2 h12 0 (by ring) ?_
    rw [map_zero]
    exact hNM
  ·
    refine key 1 3 h13 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx)
      (h_step_49980 _ _ hA (h_step_39173 _ h_step_22545))
  ·
    have e : x 2 + x 1 = x 1 + x 2 := add_comm _ _
    refine key 2 1 (e ▸ h12) (-(2 * ((f 1 - f 2) * (x 1 + x 2)))) (by ring) ?_
    rw [Valuation.map_neg]
    exact h_step_39173 _ (hle _ h12)
  ·
    exact key 2 3 h23 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx) hA
  ·
    have e : x 3 + x 1 = x 1 + x 3 := add_comm _ _
    refine key 3 1 (e ▸ h13)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3) + 2 * (x 2 * (f 1 - f 2))) -
        2 * ((f 1 - f 2) * (x 1 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine aux_sym_3751 _ _ ?_ (h_step_39173 _ (hle _ h13))
    rw [Valuation.map_neg]
    exact h_step_49980 _ _ hA (h_step_39173 _ h_step_22545)
  ·
    have e : x 3 + x 2 = x 2 + x 3 := add_comm _ _
    refine key 3 2 (e ▸ h23)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) - 2 * ((f 1 - f 2) * (x 2 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine aux_sym_3751 _ _ ?_ (h_step_39173 _ (hle _ h23))
    rw [Valuation.map_neg]
    exact hA

theorem aux_lt_lem_484 {s X N M : Γ} (hs : s < N) (h : s * X ^ 7 < N * M ^ 7) :
    s * X < N * M := by
  by_contra hc
  rw [not_lt] at hc
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have h1 : (N * M) ^ 7 ≤ s ^ 6 * (s * X ^ 7) := by
    calc (N * M) ^ 7 ≤ (s * X) ^ 7 := pow_le_pow_left' hc 7
      _ = s ^ 6 * (s * X ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * X ^ 7) ≤ N ^ 6 * (s * X ^ 7) :=
    mul_le_mul' (pow_le_pow_left' hs.le 6) le_rfl
  have h3 : N ^ 6 * (s * X ^ 7) < N ^ 6 * (N * M ^ 7) := mul_lt_mul_of_pos_left h (pow_pos hN 6)
  have h4 : N ^ 6 * (N * M ^ 7) = (N * M) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
  exact lt_irrefl _ (h4 ▸ h1.trans_lt (h2.trans_lt h3))

theorem aux_sym_7903 : ∀ a b c d x : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → x = a ∨ x = b ∨ x = c ∨ x = d := by
  decide

theorem aux_ne_lem_250 : ∀ a : Fin 4, ∃ b c : Fin 4, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  decide

theorem aux_ne_lem_127 : ∀ a b c : Fin 4, b ≠ a → c ≠ a → b ≠ c →
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide

theorem eq_zero_of_valuation_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (k : Fin 4) :
    pp D w u k k = 0 := by
  simp [pp, aux_sym_165, div_self (hu k)]

theorem lt_of_valuation_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (h2 : w 2 < 1) (a : Fin 4)
    (h_step_27684 : ∀ k, k ≠ a → w (u k) = aux_sym_4 w u) (ha : w (u a) < aux_sym_4 w u)
    (hp : ∀ j, j ≠ a → pp D w u a j < aux_sym_2 D w u) :
    ∃ η, ∀ k l : Fin 4, k ≠ l → w (u k) = aux_sym_4 w u → w (u l) = aux_sym_4 w u →
      w (aux_sym_165 D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l)) := by
  have aux_sym_8036 := hu.ne
  have hN : aux_sym_4 w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le ha)
  have h_step_7190 : 0 < aux_sym_4 w u := pos_iff_ne_zero.mpr hN
  have hsn : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2).Nonempty := by
    obtain ⟨aux_sym_3389, c0, h1, h2, h3⟩ := aux_ne_lem_250 a
    exact ⟨(aux_sym_3389, c0), by simp [h1, h2, h3]⟩
  obtain ⟨⟨b, c⟩, hbc, hmax⟩ := Finset.exists_max_image _
    (fun p : Fin 4 × Fin 4 => w (aux_sym_165 D (u p.1 / u p.2))) hsn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbc hmax
  obtain ⟨hba, hca, hbc⟩ := hbc
  obtain ⟨d, hda, hdb, hdc⟩ := aux_ne_lem_127 a b c hba hca hbc
  have hep : 0 < aux_sym_2 D w u := by
    obtain ⟨i, j, hij⟩ := hu.aux_sym_8187
    have aux_sym_5019 : aux_sym_165 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (aux_sym_8036 i) (aux_sym_8036 j))
    have hpp : pp D w u i j ≠ 0 := by
      rw [pp]
      exact div_ne_zero ((w.ne_zero_iff).mpr
        (mul_ne_zero (mul_ne_zero (aux_sym_8036 i) (aux_sym_8036 j)) (pow_ne_zero 7 aux_sym_5019))) (pow_ne_zero 2 hN)
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hij' : aux_sym_2 D w u = pp D w u i j := hij
  have hia : i ≠ a := by
    rintro rfl
    by_cases hj : j = i
    · subst hj
      rw [eq_zero_of_valuation_derivation_lem_5 D w u aux_sym_8036] at hij'
      exact hep.ne' hij'
    · exact (hp j hj).ne hij'.symm
  have h_step_6138 : j ≠ a := by
    rintro rfl
    rw [eq_of_valuation_derivation_lem_13 D w u aux_sym_8036] at hij'
    exact (hp i hia).ne hij'.symm
  have hii : i ≠ j := by
    rintro rfl
    rw [eq_zero_of_valuation_derivation_lem_5 D w u aux_sym_8036] at hij'
    exact hep.ne' hij'
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (aux_sym_165 D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, h_step_27684 k hk, h_step_27684 l hl, ← pow_two, mul_div_cancel_left₀ _
      (pow_ne_zero 2 hN)]
  have hle : aux_sym_2 D w u ≤ w (aux_sym_165 D (u b / u c)) ^ 7 := by
    rw [hij', hfp i j hia h_step_6138]
    exact pow_le_pow_left' (hmax (i, j) ⟨hia, h_step_6138, hii⟩) 7
  have hM : aux_sym_165 D (u b / u c) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num)] at hle
    exact hep.ne' (le_antisymm hle zero_le)
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact aux_sym_7903 a b c d x hba hca hda hbc hdb.symm hdc.symm
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hba.symm, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hbc, hdb.symm]), Finset.sum_insert (by simp [hdc.symm]),
      Finset.sum_singleton] at this
    linear_combination this
  have hpd : w (u a * aux_sym_165 D (u a / u d)) < aux_sym_4 w u * w (aux_sym_165 D (u b / u c)) := by
    have h1 := (hp d hda).trans_le hle
    rw [pp, map_mul, map_mul, map_pow, h_step_27684 d hda, div_lt_iff₀ (pow_pos h_step_7190 2)] at h1
    rw [map_mul]
    refine aux_lt_lem_484 ha ?_
    refine (mul_lt_mul_iff_of_pos_right h_step_7190).mp ?_
    calc w (u a) * w (aux_sym_165 D (u a / u d)) ^ 7 * aux_sym_4 w u
        = w (u a) * aux_sym_4 w u * w (aux_sym_165 D (u a / u d)) ^ 7 := by
          ac_rfl
      _ < w (aux_sym_165 D (u b / u c)) ^ 7 * aux_sym_4 w u ^ 2 := h1
      _ = aux_sym_4 w u * w (aux_sym_165 D (u b / u c)) ^ 7 * aux_sym_4 w u := by
          rw [pow_two]
          ac_rfl
  have core := ne_zero_of_valuation_derivation_lem_23 D w h2 ![u a, u b, u c, u d] (aux_sym_4 w u) hsum
    (fun i => by fin_cases i <;> simp [aux_sym_8036]) ha (h_step_27684 b hba) (h_step_27684 c hca) (h_step_27684 d hda)
    hM hpd
  refine ⟨aux_sym_165 D (u b / u c) / (u b + u c), fun k l aux_sym_8910 hk hl => ?_⟩
  have hka : k ≠ a := fun h => (h ▸ ha).ne hk
  have hla : l ≠ a := fun h => (h ▸ ha).ne hl
  rcases aux_sym_7903 a b c d k hba hca hda hbc hdb.symm hdc.symm with hk | hk | hk | hk <;>
    rcases aux_sym_7903 a b c d l hba hca hda hbc hdb.symm hdc.symm with
      hl | hl | hl | hl <;>
    first
    | exact absurd hk hka
    | exact absurd hl hla
    | exact absurd (hk.trans hl.symm) aux_sym_8910
    | (rw [hk, hl]; simpa using core 1 2 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 1 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 2 (by decide) (by decide) (by decide))

theorem aux_lt_lem_275 {s N Y Z : Γ} (hs : s < N) (aux_sym_5944 : 0 < s * Z ^ 7)
    (h : N * Y ≤ s * Z) : N * Y ^ 7 < s * Z ^ 7 := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have aux_sym_10106 : s ^ 6 < N ^ 6 := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mpr hs
  have h1 : N ^ 6 * (N * Y ^ 7) ≤ s ^ 6 * (s * Z ^ 7) := by
    calc N ^ 6 * (N * Y ^ 7) = (N * Y) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
      _ ≤ (s * Z) ^ 7 := pow_le_pow_left' h 7
      _ = s ^ 6 * (s * Z ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * Z ^ 7) < N ^ 6 * (s * Z ^ 7) := mul_lt_mul_of_pos_right aux_sym_10106 aux_sym_5944
  exact lt_of_mul_lt_mul_left (h1.trans_lt h2) zero_le

theorem lt_of_valuation_derivation_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) (N E : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (aux_sym_8036 : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) < N) (h2 : w (x 2) = N) (h3 : w (x 3) = N)
    (hE : 0 < E) (hle : ∀ i j, w (x i * x j * aux_sym_165 D (x i / x j) ^ 7) ≤ E * N ^ 2) :
    w (x 0 * x 1 * aux_sym_165 D (x 0 / x 1) ^ 7) < E * N ^ 2 ∧
      w (x 2 * x 3 * aux_sym_165 D (x 2 / x 3) ^ 7) < E * N ^ 2 := by
  set f : Fin 4 → F := fun i => D (x i) / x i with h_step_21895
  have hom : ∀ i j, aux_sym_165 D (x i / x j) = f i - f j := by
    intro i j
    have hi := aux_sym_8036 i
    have hj := aux_sym_8036 j
    simp only [aux_sym_165, h_step_21895, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [h_step_21895]
    field_simp [aux_sym_8036 i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : 0 < N := lt_of_le_of_lt zero_le h0
  have h_step_29946 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hrel : x 3 * (f 3 - f 2) = -(x 0 * (f 0 - f 2) + x 1 * (f 1 - f 2)) := by
    linear_combination hf - f 2 * hx
  have aux_sym_2202 : ∀ t : Fin 4, w (x t * x 2 * aux_sym_165 D (x t / x 2) ^ 7) =
      w (x t) * N * w (f t - f 2) ^ 7 := fun t => by
    rw [hom, map_mul, map_mul, map_pow, h2]
  simp only [hom] at hle ⊢
  constructor
  ·
    have hsub : f 0 - f 1 = (f 0 - f 2) - (f 1 - f 2) := by ring
    have h_step_54988 : w (f 0 - f 1) ≤ max (w (f 0 - f 2)) (w (f 1 - f 2)) := by
      rw [hsub, sub_eq_add_neg]
      refine (w.map_add _ _).trans ?_
      rw [Valuation.map_neg]
    have key : ∀ t s : Fin 4, w (x t) < N → w (x s) < N → w (x 0) * w (x 1) = w (x t) * w (x s) →
        w (f 0 - f 1) ≤ w (f t - f 2) →
        w (x 0 * x 1 * (f 0 - f 1) ^ 7) < E * N ^ 2 := by
      intro t s ht hs he hft
      rw [map_mul, map_mul, map_pow, he]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have : w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · exact absurd h (by simpa using aux_sym_8036 t)
          · exact pow_eq_zero_iff (by norm_num) |>.mp h
        have h_step_51736 : w (f 0 - f 1) = 0 := le_antisymm (hft.trans this.le) zero_le
        rw [h_step_51736, zero_pow (by norm_num), mul_zero]
        exact h_step_29946
      calc w (x t) * w (x s) * w (f 0 - f 1) ^ 7 ≤ w (x t) * w (x s) * w (f t - f 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hft 7)
        _ = w (x s) * (w (x t) * w (f t - f 2) ^ 7) := by ac_rfl
        _ < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_right hs (pos_iff_ne_zero.mpr hz)
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (aux_sym_2202 t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (f 0 - f 2)) (w (f 1 - f 2)) with h | h
    · exact key 1 0 h1 h0 (mul_comm _ _) (h_step_54988.trans (max_le h le_rfl))
    · exact key 0 1 h0 h1 rfl (h_step_54988.trans (max_le le_rfl h))
  ·
    have h_step_54988 : w (x 3 * (f 3 - f 2)) ≤
        max (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) := by
      rw [hrel, Valuation.map_neg]
      exact w.map_add _ _
    have h23 : w (x 2 * x 3 * (f 2 - f 3) ^ 7) = N * (N * w (f 3 - f 2) ^ 7) := by
      rw [map_mul, map_mul, map_pow, h2, h3, ← Valuation.map_neg, neg_sub, mul_assoc]
    have key : ∀ t : Fin 4, w (x t) < N → w (x 3 * (f 3 - f 2)) ≤ w (x t * (f t - f 2)) →
        w (x 2 * x 3 * (f 2 - f 3) ^ 7) < E * N ^ 2 := by
      intro t ht hle'
      rw [map_mul, map_mul, h3] at hle'
      rw [h23]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have hz' : w (x t) * w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · rw [h, zero_mul]
          · rw [pow_eq_zero_iff (by norm_num) |>.mp h, mul_zero]
        have : w (f 3 - f 2) = 0 := by
          rw [hz'] at hle'
          rcases mul_eq_zero.mp (le_antisymm hle' zero_le) with h | h
          · exact absurd h hN.ne'
          · exact h
        rw [this, zero_pow (by norm_num), mul_zero, mul_zero]
        exact h_step_29946
      have hs := aux_lt_lem_275 ht (pos_iff_ne_zero.mpr hz) hle'
      calc N * (N * w (f 3 - f 2) ^ 7) < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_left hs hN
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (aux_sym_2202 t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) with h | h
    · exact key 1 h1 (h_step_54988.trans (max_le h le_rfl))
    · exact key 0 h0 (h_step_54988.trans (max_le le_rfl h))

theorem eq_of_valuation_lem_283 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun j => w (u j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))

theorem eq_of_valuation_derivation_lem_64 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (x y : Fin 4) :
    pp D w (aux_sym_7863 i u) x y = pp D w u (swap 1 i.succ x) (swap 1 i.succ y) := by
  unfold aux_sym_7863
  rw [pp, eq_of_valuation_lem_283]
  rfl

theorem lt_of_valuation_derivation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) :
    0 < aux_sym_2 D w u := by
  have aux_sym_8036 := hu.ne
  have hN : aux_sym_4 w u ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [show Finset.univ.sup (fun i => w (u i)) = aux_sym_4 w u from rfl, h] at this
    exact (w.ne_zero_iff.mpr (aux_sym_8036 0)) (le_antisymm this zero_le)
  obtain ⟨i, j, hij⟩ := hu.aux_sym_8187
  have aux_sym_5019 : aux_sym_165 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (aux_sym_8036 i) (aux_sym_8036 j))
  have hpp : pp D w u i j ≠ 0 := by
    rw [pp]
    exact div_ne_zero ((w.ne_zero_iff).mpr
      (mul_ne_zero (mul_ne_zero (aux_sym_8036 i) (aux_sym_8036 j)) (pow_ne_zero 7 aux_sym_5019))) (pow_ne_zero 2 hN)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))

theorem aux_ne_lem_74 : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4, c ≠ a ∧ d ≠ a ∧ c ≠ b ∧
    d ≠ b ∧ c ≠ d := by
  decide

theorem aux_ne_lem_150 : ∀ a b c d : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → ∃ i : Fin 3,
      (swap 1 i.succ 0 = a ∧ swap 1 i.succ 1 = b ∨ swap 1 i.succ 0 = b ∧ swap 1 i.succ 1 = a ∨
        swap 1 i.succ 0 = c ∧ swap 1 i.succ 1 = d ∨ swap 1 i.succ 0 = d ∧ swap 1 i.succ 1 = c) ∧
      (swap 1 i.succ 2 = a ∧ swap 1 i.succ 3 = b ∨ swap 1 i.succ 2 = b ∧ swap 1 i.succ 3 = a ∨
        swap 1 i.succ 2 = c ∧ swap 1 i.succ 3 = d ∨ swap 1 i.succ 2 = d ∧ swap 1 i.succ 3 = c) := by
  decide

theorem of_valuation_derivation_lem_72 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (aux_sym_5944 : ¬ auxDef_5698 D w u) {a b : Fin 4}
    (hab : a ≠ b) (ha : w (u a) < aux_sym_4 w u) (hb : w (u b) < aux_sym_4 w u) : False := by
  have aux_sym_8036 := hu.ne
  have h_step_7190 : 0 < aux_sym_4 w u := lt_of_le_of_lt zero_le ha
  have hle : ∀ k, w (u k) ≤ aux_sym_4 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨c, d, hca, hda, hcb, hdb, hcd⟩ := aux_ne_lem_74 a b hab
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact aux_sym_7903 a b c d x hab.symm hca hda hcb.symm hdb.symm hcd
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hab, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hcb.symm, hdb.symm]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton] at this
    linear_combination this
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hm' : aux_sym_4 w u = w (u m) := hm
  have aux_sym_3246 : ¬ (w (u c) < aux_sym_4 w u ∧ w (u d) < aux_sym_4 w u) := by
    rintro ⟨hc, hd⟩
    rcases aux_sym_7903 a b c d m hab.symm hca hda hcb.symm hdb.symm hcd with
      rfl | rfl | rfl | rfl
    · exact ha.ne hm'.symm
    · exact hb.ne hm'.symm
    · exact hc.ne hm'.symm
    · exact hd.ne hm'.symm
  have hc : w (u c) = aux_sym_4 w u := by
    refine le_antisymm (hle c) (not_lt.mp fun hc => aux_sym_3246 ⟨hc, ?_⟩)
    have e : u d = -(u a + u b + u c) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hc
  have hd : w (u d) = aux_sym_4 w u := by
    refine le_antisymm (hle d) (not_lt.mp fun hd => aux_sym_3246 ⟨?_, hd⟩)
    have e : u c = -(u a + u b + u d) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hd
  have hep := lt_of_valuation_derivation_lem_12 D u hu w
  have h_step_25869 : ∀ p q : Fin 4, w (u p * u q * aux_sym_165 D (u p / u q) ^ 7) ≤ aux_sym_2 D w u * aux_sym_4 w u ^ 2 :=
    fun p q => (div_le_iff₀ (pow_pos h_step_7190 2)).mp
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (p, q)))
  obtain ⟨hAB, hCD⟩ := lt_of_valuation_derivation_lem_18 D w (u ∘ ![a, b, c, d]) (aux_sym_4 w u) (aux_sym_2 D w u)
    (by simpa using hsum) (fun i => aux_sym_8036 _) (by simpa using ha) (by simpa using hb)
    (by simpa using hc) (by simpa using hd) hep (fun i j => h_step_25869 _ _)
  have hAB' : pp D w u a b < aux_sym_2 D w u := by
    rw [pp, div_lt_iff₀ (pow_pos h_step_7190 2)]
    simpa using hAB
  have h_step_16299 : pp D w u c d < aux_sym_2 D w u := by
    rw [pp, div_lt_iff₀ (pow_pos h_step_7190 2)]
    simpa using hCD
  have hP : ∀ x y : Fin 4, (x = a ∧ y = b ∨ x = b ∧ y = a ∨ x = c ∧ y = d ∨ x = d ∧ y = c) →
      pp D w u x y < aux_sym_2 D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hAB'
    · rw [eq_of_valuation_derivation_lem_13 D w u aux_sym_8036]
      exact hAB'
    · exact h_step_16299
    · rw [eq_of_valuation_derivation_lem_13 D w u aux_sym_8036]
      exact h_step_16299
  obtain ⟨i, aux_sym_3145, h23⟩ := aux_ne_lem_150 a b c d hab.symm hca hda hcb.symm hdb.symm hcd
  refine aux_sym_5944 ⟨i, ?_⟩
  show max (pp D w (aux_sym_7863 i u) 0 1) (pp D w (aux_sym_7863 i u) 2 3) < aux_sym_2 D w u
  rw [eq_of_valuation_derivation_lem_64, eq_of_valuation_derivation_lem_64]
  exact max_lt (hP _ _ aux_sym_3145) (hP _ _ h23)

theorem eq_of_valuation_derivation_lem_141 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) (x y : Fin 4) :
    pp D w (u ∘ ρ) x y = pp D w u (ρ x) (ρ y) := by
  rw [pp, eq_of_valuation_lem_283]
  rfl

theorem eq_of_valuation_derivation_lem_107 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    aux_sym_2 D w (u ∘ ρ) = aux_sym_2 D w u := by
  unfold aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_141]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [eq_of_valuation_derivation_lem_141] using this

theorem lt_of_valuation_derivation_lem_83 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (aux_sym_5944 : ¬ auxDef_5698 D w u) (ρ : Perm (Fin 4)) : ¬ aux_sym_6 D w (u ∘ ρ) < aux_sym_2 D w u := by
  intro h
  have aux_sym_8036 := hu.ne
  have aux_sym_3145 : pp D w u (ρ 0) (ρ 1) < aux_sym_2 D w u :=
    lt_of_le_of_lt (by rw [← eq_of_valuation_derivation_lem_141]; exact le_max_left _ _) h
  have h23 : pp D w u (ρ 2) (ρ 3) < aux_sym_2 D w u :=
    lt_of_le_of_lt (by rw [← eq_of_valuation_derivation_lem_141]; exact le_max_right _ _) h
  have hP : ∀ x y : Fin 4, (x = ρ 0 ∧ y = ρ 1 ∨ x = ρ 1 ∧ y = ρ 0 ∨ x = ρ 2 ∧ y = ρ 3 ∨
      x = ρ 3 ∧ y = ρ 2) → pp D w u x y < aux_sym_2 D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact aux_sym_3145
    · rw [eq_of_valuation_derivation_lem_13 D w u aux_sym_8036]
      exact aux_sym_3145
    · exact h23
    · rw [eq_of_valuation_derivation_lem_13 D w u aux_sym_8036]
      exact h23
  have hinj : ∀ x y : Fin 4, x ≠ y → ρ x ≠ ρ y := fun x y h => ρ.injective.ne h
  obtain ⟨i, h_step_44633, h_step_41318⟩ := aux_ne_lem_150 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (hinj 1 0 (by decide))
    (hinj 2 0 (by decide)) (hinj 3 0 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide))
    (hinj 2 3 (by decide))
  refine aux_sym_5944 ⟨i, ?_⟩
  show max (pp D w (aux_sym_7863 i u) 0 1) (pp D w (aux_sym_7863 i u) 2 3) < aux_sym_2 D w u
  rw [eq_of_valuation_derivation_lem_64, eq_of_valuation_derivation_lem_64]
  exact max_lt (hP _ _ h_step_44633) (hP _ _ h_step_41318)

theorem eq_of_valuation_derivation_lem_58 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (aux_sym_5944 : ¬ auxDef_5698 D w u) (aux_sym_5952 : ∀ k, aux_sym_7353 D w δ (u ∘ swap 0 k) ≤ aux_sym_2 D w u) :
    aux_sym_5734 D w δ u = aux_sym_2 D w u ^ 14 := by
  unfold aux_sym_5734
  rw [dif_neg aux_sym_5944, max_eq_left (Finset.sup_le fun k _ => aux_sym_5952 k)]

theorem prod_lt_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (h_step_16022 : AuxNs1402 D w δ q u) (aux_sym_5944 : ¬ auxDef_5698 D w u) (aux_sym_5952 : ∀ k, aux_sym_7353 D w δ (u ∘ swap 0 k) ≤ aux_sym_2 D w u)
    (σ : Perm (Fin 4)) (hσ : w (u (σ 0)) = aux_sym_4 w u) :
    w ((∏ i, u i) ^ 2 * aux_sym_260 D δ q (u ∘ σ) ^ 7) < aux_sym_2 D w u ^ 2 * aux_sym_4 w u ^ 8 := by
  have aux_sym_8036 := hu.ne
  have hN : 0 < aux_sym_4 w u := by
    rw [← hσ]
    exact pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (aux_sym_8036 _))
  have hIs : auxDef_4460 D w δ q (u ∘ σ) (aux_sym_260 D δ q (u ∘ σ) / (u ∘ σ) 0) := by
    refine Or.inr ⟨fun i hN' => ?_, Or.inl ⟨by rw [eq_of_valuation_lem_283]; exact hσ, rfl⟩⟩
    have h1 := hN'.1
    have e : aux_sym_7863 i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
    rw [e, eq_of_valuation_derivation_lem_107] at h1
    exact lt_of_valuation_derivation_lem_83 D u hu w aux_sym_5944 _ h1
  have hl := h_step_16022 σ _ hIs
  rw [eq_of_valuation_derivation_lem_58 D u w δ aux_sym_5944 aux_sym_5952, aux_sym_344, show aux_sym_2 D w u ^ 14 = (aux_sym_2 D w u ^ 2) ^ 7 by
    rw [← pow_mul]] at hl
  have hl' := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hl
  have aux_sym_8200 : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [aux_sym_8200] at hl'
  have hu0 : w ((u ∘ σ) 0) = aux_sym_4 w u := hσ
  have e2 : (∏ i, u i) ^ 2 * (aux_sym_260 D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
      (∏ i, u i) ^ 2 * aux_sym_260 D δ q (u ∘ σ) ^ 7 / (u ∘ σ) 0 ^ 8 := by
    have := aux_sym_8036 (σ 0)
    simp only [Function.comp_apply]
    field_simp
  rw [e2, map_div₀, map_pow, hu0, div_lt_iff₀ (pow_pos hN 8)] at hl'
  exact hl'

def derivationDef_86 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B C : F) : F :=
  δ A / A * aux_sym_165 D B - δ B / B * aux_sym_165 D A + δ B / B * aux_sym_165 D C - δ C / C * aux_sym_165 D B +
    δ C / C * aux_sym_165 D A - δ A / A * aux_sym_165 D C

theorem le_of_valuation_derivation_lem_402 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) (h2 : w 2 ≠ 0)
    {A B C : F} (h_step_37854 : A ≠ 0) (hB0 : B ≠ 0) (aux_sym_9176 : C ≠ 0) :
    w (aux_sym_4775 D δ (A / C) (B / C) - derivationDef_86 D δ A B C / 2) ≤
      max (w (aux_sym_165 D (A / C))) (w (aux_sym_165 D (B / C))) := by
  have h_step_41701 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, map_zero])
  set aux_sym_10280 := δ A - A / C * δ C - C * δ (A / C) with h_step_29419
  set E2 := δ B - B / C * δ C - C * δ (B / C) with h_step_52028
  have aux_sym_4735 : w aux_sym_10280 ≤ w 2 * w A := by
    have := hA.mul (A / C) C
    rw [div_mul_cancel₀ A aux_sym_9176, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr aux_sym_9176)] at this
    simpa [h_step_29419] using this
  have aux_sym_2947 : w E2 ≤ w 2 * w B := by
    have := hA.mul (B / C) C
    rw [div_mul_cancel₀ B aux_sym_9176, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr aux_sym_9176)] at this
    simpa [h_step_52028] using this
  have aux_sym_8526 : aux_sym_4775 D δ (A / C) (B / C) - derivationDef_86 D δ A B C / 2 =
      (-(aux_sym_10280 / A) * aux_sym_165 D (B / C) + E2 / B * aux_sym_165 D (A / C)) / 2 := by
    have h_step_8017 : δ (A / C) = (δ A - A / C * δ C - aux_sym_10280) / C := by
      rw [h_step_29419]
      field_simp
      ring
    have h_step_33835 : δ (B / C) = (δ B - B / C * δ C - E2) / C := by
      rw [h_step_52028]
      field_simp
      ring
    simp only [aux_sym_4775, symbol, derivationDef_86, aux_sym_165, Derivation.leibniz_div, smul_eq_mul, h_step_8017, h_step_33835]
    field_simp
    ring
  rw [aux_sym_8526, map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr h2)]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, map_div₀]
    calc w aux_sym_10280 / w A * w (aux_sym_165 D (B / C)) ≤ w 2 * w (aux_sym_165 D (B / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr h_step_37854))]
          exact aux_sym_4735
      _ ≤ max (w (aux_sym_165 D (A / C))) (w (aux_sym_165 D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_right _ _
  · rw [map_mul, map_div₀]
    calc w E2 / w B * w (aux_sym_165 D (A / C)) ≤ w 2 * w (aux_sym_165 D (A / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr hB0))]
          exact aux_sym_2947
      _ ≤ max (w (aux_sym_165 D (A / C))) (w (aux_sym_165 D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_left _ _

theorem aux_sym_5211 : ∀ m p a j : Fin 4, p ≠ m → a ≠ m → j ≠ m → p ≠ a → p ≠ j →
    a ≠ j →
    (swap 0 m 1 = p ∧ swap 0 m 2 = a ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = j ∧ swap 0 m 3 = p) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = p ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = p ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = p ∧ swap 0 m 2 = j ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = a ∧ swap 0 m 3 = p) := by
  decide

theorem le_of_valuation_derivation_lem_305 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) (h2 : w 2 ≠ 0)
    (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (Ω : Γ) (h_step_54887 : ∀ x y, w (aux_sym_165 D (u x / u y)) ≤ Ω)
    (m p a j : Fin 4) (aux_sym_6094 : p ≠ m) (ham : a ≠ m) (hjm : j ≠ m) (hpa : p ≠ a) (hpj : p ≠ j)
    (haj : a ≠ j)
    (hjk : w (aux_sym_4775 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω) :
    w (aux_sym_4775 D δ (u p / u j) (u a / u j)) ≤ Ω := by
  have h_step_6520 : ∀ A B C : Fin 4, w (aux_sym_4775 D δ (u A / u C) (u B / u C)) ≤ Ω →
      w (derivationDef_86 D δ (u A) (u B) (u C) / 2) ≤ Ω := by
    intro A B C hj
    have hn := le_of_valuation_derivation_lem_402 D w δ hA h2 (aux_sym_8036 A) (aux_sym_8036 B) (aux_sym_8036 C)
    have e : derivationDef_86 D δ (u A) (u B) (u C) / 2 = aux_sym_4775 D δ (u A / u C) (u B / u C) -
        (aux_sym_4775 D δ (u A / u C) (u B / u C) - derivationDef_86 D δ (u A) (u B) (u C) / 2) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le hj (hn.trans (max_le (h_step_54887 _ _) (h_step_54887 _ _))))
  have hw : ∀ x : F, w (-x / 2) = w (x / 2) := fun x => by rw [neg_div, Valuation.map_neg]
  have hΦ : w (derivationDef_86 D δ (u p) (u a) (u j) / 2) ≤ Ω := by
    rcases aux_sym_5211 m p a j aux_sym_6094 ham hjm hpa hpj haj with
      ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ |
        ⟨h1, h2', h3⟩ <;>
      rw [h1, h2', h3] at hjk <;> have hh := h_step_6520 _ _ _ hjk
    · exact hh
    · rwa [show derivationDef_86 D δ (u a) (u j) (u p) = derivationDef_86 D δ (u p) (u a) (u j) by
        unfold derivationDef_86; ring] at hh
    · rwa [show derivationDef_86 D δ (u j) (u p) (u a) = derivationDef_86 D δ (u p) (u a) (u j) by
        unfold derivationDef_86; ring] at hh
    · rwa [show derivationDef_86 D δ (u a) (u p) (u j) = -derivationDef_86 D δ (u p) (u a) (u j) by
        unfold derivationDef_86; ring, hw] at hh
    · rwa [show derivationDef_86 D δ (u p) (u j) (u a) = -derivationDef_86 D δ (u p) (u a) (u j) by
        unfold derivationDef_86; ring, hw] at hh
    · rwa [show derivationDef_86 D δ (u j) (u a) (u p) = -derivationDef_86 D δ (u p) (u a) (u j) by
        unfold derivationDef_86; ring, hw] at hh
  have hn := le_of_valuation_derivation_lem_402 D w δ hA h2 (aux_sym_8036 p) (aux_sym_8036 a) (aux_sym_8036 j)
  have e : aux_sym_4775 D δ (u p / u j) (u a / u j) = derivationDef_86 D δ (u p) (u a) (u j) / 2 +
      (aux_sym_4775 D δ (u p / u j) (u a / u j) - derivationDef_86 D δ (u p) (u a) (u j) / 2) := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le hΦ (hn.trans (max_le (h_step_54887 _ _) (h_step_54887 _ _))))

theorem eq_of_derivation_lem_776 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (h / g) = -aux_sym_165 D (g / h) := by
  simp only [aux_sym_165, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem of_derivation_lem_139 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (σ : Perm (Fin 4)) :
    aux_sym_9970 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne _
  off i j h := hu.off _ _ (σ.injective.ne h)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem aux_ne_lem_24 : ∀ k l a j : Fin 4, k ≠ l → k ≠ a → k ≠ j → l ≠ a → l ≠ j → a ≠ j →
    ∀ x y : Fin 4, ![k, l, a, j] x = ![k, l, a, j] y → x = y := by
  intro k l a j h1 h2 h3 h4 h5 aux_sym_10106 x y hxy
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at hxy ⊢ <;>
    first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›

theorem prod_eq_of_valuation_lem_3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (a : Fin 4)
    (h_step_27684 : ∀ k, k ≠ a → w (u k) = aux_sym_4 w u) : w (∏ i, u i) = w (u a) * aux_sym_4 w u ^ 3 := by
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  congr 1
  rw [Finset.prod_congr rfl fun k hk => h_step_27684 k (Finset.ne_of_mem_erase hk), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

theorem of_valuation_derivation_lem_75 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (N Ω : Γ)
    (h2 : w 2 < 1) (hN : 0 < N) (h_step_54887 : 0 < Ω)
    (h0 : w (v 0) = N) (h1 : w (v 1) = N) (h3 : w (v 3) = N)
    (h_step_39662 : w (aux_sym_165 D (v 2 / v 3)) = Ω) (h_step_9647 : w (aux_sym_165 D (v 0 / v 1)) < Ω)
    (h_step_49527 : w (aux_sym_165 D (v 1 / v 3)) ≤ Ω) (h_step_40130 : w (aux_sym_165 D (v 0 / v 3)) ≤ Ω)
    (hj1 : w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3)) ≤ Ω) (hj0 : w (aux_sym_4775 D δ (v 0 / v 3) (v 2 / v 3)) ≤ Ω)
    (h_step_23650 : w (aux_sym_260 D δ q v) < Ω ^ 2) (aux_sym_8602 : w (aux_sym_260 D δ q (v ∘ swap 0 1)) < Ω ^ 2)
    (hK : w (v 1 ^ 2 * aux_sym_260 D δ q v + v 0 ^ 2 * aux_sym_260 D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * aux_sym_165 D (v 2 / v 3) * aux_sym_9676 D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * aux_sym_165 D (v 2 / v 3))) ^ 2) :
    False := by
  have aux_sym_2022 : w (aux_sym_9676 D v) = Ω := by
    unfold aux_sym_9676
    rw [w.map_add_eq_of_lt_right (h_step_9647.trans_eq h_step_39662.symm), h_step_39662]
  have hP : w (v 0 * v 1 * aux_sym_165 D (v 2 / v 3) * aux_sym_9676 D v) = (N * Ω) ^ 2 := by
    rw [map_mul, map_mul, map_mul, h0, h1, h_step_39662, aux_sym_2022, pow_two]
    ac_rfl
  have hX1 : w (v 1 ^ 2 * aux_sym_260 D δ q v) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h1, mul_pow]
    exact mul_lt_mul_of_pos_left h_step_23650 (pow_pos hN 2)
  have h_step_54353 : w (v 0 ^ 2 * aux_sym_260 D δ q (v ∘ swap 0 1)) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h0, mul_pow]
    exact mul_lt_mul_of_pos_left aux_sym_8602 (pow_pos hN 2)
  have hLHS : w (v 1 ^ 2 * aux_sym_260 D δ q v + v 0 ^ 2 * aux_sym_260 D δ q (v ∘ swap 0 1) -
      v 0 * v 1 * aux_sym_165 D (v 2 / v 3) * aux_sym_9676 D v) = (N * Ω) ^ 2 := by
    rw [Valuation.map_sub_eq_of_lt_right _ ((w.map_add_lt hX1 h_step_54353).trans_eq hP.symm), hP]
  have hs1 : size D w δ (v 1 / v 3) (v 2 / v 3) ≤ Ω := max_le hj1 (max_le h_step_49527 h_step_39662.le)
  have hs0 : size D w δ (v 0 / v 3) (v 2 / v 3) ≤ Ω := max_le hj0 (max_le h_step_40130 h_step_39662.le)
  have hM : max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * aux_sym_165 D (v 2 / v 3))) ≤ N * Ω := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [h1]
      exact mul_le_mul' le_rfl hs1
    · rw [h0]
      exact mul_le_mul' le_rfl hs0
    · rw [map_mul, h3, h_step_39662]
  have hlt : w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * aux_sym_165 D (v 2 / v 3))) ^ 2 <
      (N * Ω) ^ 2 :=
    calc _ ≤ w 2 * (N * Ω) ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' hM 2)
      _ < 1 * (N * Ω) ^ 2 := mul_lt_mul_of_pos_right h2 (pow_pos (mul_pos hN h_step_54887) 2)
      _ = (N * Ω) ^ 2 := one_mul _
  rw [hLHS] at hK
  exact absurd hK (not_le.mpr hlt)

theorem lt_of_valuation_derivation_lem_57 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q)
    (h_step_16022 : AuxNs1402 D w δ q u) (aux_sym_5944 : ¬ auxDef_5698 D w u)
    (aux_sym_5952 : ∀ k, aux_sym_7353 D w δ (u ∘ swap 0 k) ≤ aux_sym_2 D w u) (a : Fin 4)
    (h_step_27684 : ∀ k, k ≠ a → w (u k) = aux_sym_4 w u) (ha : w (u a) < aux_sym_4 w u) (j : Fin 4)
    (hj : j ≠ a) : pp D w u a j < aux_sym_2 D w u := by
  have aux_sym_8036 := hu.ne
  have hN : 0 < aux_sym_4 w u := lt_of_le_of_lt zero_le ha
  have hep := lt_of_valuation_derivation_lem_12 D u hu w
  have hua : 0 < w (u a) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (aux_sym_8036 a))
  have h_step_15702 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have h_step_21213 : w 2 ≠ 0 := (w.ne_zero_iff).mpr h_step_15702
  obtain ⟨aux_sym_6248, hjs, h_step_47892⟩ := (Finset.univ.filter fun i : Fin 4 => i ≠ a).exists_max_image
    (fun i => w (aux_sym_165 D (u a / u i))) ⟨j, by simp [hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjs h_step_47892
  have hmono : ∀ i, i ≠ a → pp D w u a i ≤ pp D w u a aux_sym_6248 := by
    intro i hi
    rw [pp, pp, div_le_iff₀ (pow_pos hN 2), div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, h_step_27684 i hi, h_step_27684 aux_sym_6248 hjs]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (h_step_47892 i hi) 7)
  refine lt_of_le_of_lt (hmono j hj) ?_
  by_contra hcon
  rw [not_lt] at hcon
  set Ω := w (aux_sym_165 D (u a / u aux_sym_6248)) with h_step_54041
  have hE : aux_sym_2 D w u * aux_sym_4 w u ≤ w (u a) * Ω ^ 7 := by
    have h1 := hcon
    rw [pp, le_div_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow, h_step_27684 aux_sym_6248 hjs] at h1
    refine le_of_mul_le_mul_right ?_ hN
    calc aux_sym_2 D w u * aux_sym_4 w u * aux_sym_4 w u = aux_sym_2 D w u * aux_sym_4 w u ^ 2 := by rw [pow_two, mul_assoc]
      _ ≤ w (u a) * aux_sym_4 w u * Ω ^ 7 := h1
      _ = w (u a) * Ω ^ 7 * aux_sym_4 w u := by ac_rfl
  have h_step_26016 : 0 < Ω := by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_pow (by norm_num), mul_zero] at hE
    exact (mul_pos hep hN).ne' (le_antisymm hE zero_le)
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (aux_sym_165 D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, h_step_27684 k hk, h_step_27684 l hl, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  have h_step_1684 : ∀ k l, k ≠ a → l ≠ a → w (aux_sym_165 D (u k / u l)) < Ω := by
    intro k l hk hl
    have h1 : w (aux_sym_165 D (u k / u l)) ^ 7 * aux_sym_4 w u < Ω ^ 7 * aux_sym_4 w u := by
      calc w (aux_sym_165 D (u k / u l)) ^ 7 * aux_sym_4 w u ≤ aux_sym_2 D w u * aux_sym_4 w u := by
            rw [← hfp k l hk hl]
            exact mul_le_mul' (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
              (Finset.mem_univ (k, l))) le_rfl
        _ ≤ w (u a) * Ω ^ 7 := hE
        _ < aux_sym_4 w u * Ω ^ 7 := mul_lt_mul_of_pos_right ha (pow_pos h_step_26016 7)
        _ = Ω ^ 7 * aux_sym_4 w u := mul_comm _ _
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h1 zero_le)
  have h_step_43572 : ∀ x y, w (aux_sym_165 D (u x / u y)) ≤ Ω := by
    intro x y
    by_cases hx : x = a
    · by_cases hy : y = a
      · rw [hx, hy]
        simp [aux_sym_165, div_self (aux_sym_8036 a)]
      · rw [hx]
        exact h_step_47892 y hy
    · by_cases hy : y = a
      · rw [hy, eq_of_derivation_lem_776 D (aux_sym_8036 a) (aux_sym_8036 x), Valuation.map_neg]
        exact h_step_47892 x hx
      · exact (h_step_1684 x y hx hy).le
  obtain ⟨k, l, hka, hla, hkj, hlj, aux_sym_8910⟩ := aux_ne_lem_74 a aux_sym_6248 (Ne.symm hjs)
  have aux_sym_8200 := prod_eq_of_valuation_lem_3 w u a h_step_27684
  have h_step_45417 : ∀ m, m ≠ a →
      w (aux_sym_4775 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω := by
    intro m hm
    have h1 := aux_sym_5952 m
    rw [aux_sym_7353, eq_of_valuation_lem_283, div_le_iff₀ (pow_pos hN 4), map_mul, map_pow,
      show ∏ i, (u ∘ swap 0 m) i = ∏ i, u i from Equiv.prod_comp _ u, aux_sym_8200] at h1
    have h2' : w (aux_sym_4775 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 *
        (w (u a) * aux_sym_4 w u ^ 3) ≤ Ω ^ 7 * (w (u a) * aux_sym_4 w u ^ 3) := by
      calc _ = w (u a) * aux_sym_4 w u ^ 3 *
            w (aux_sym_4775 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 :=
            mul_comm _ _
        _ ≤ aux_sym_2 D w u * aux_sym_4 w u ^ 4 := h1
        _ = aux_sym_2 D w u * aux_sym_4 w u * aux_sym_4 w u ^ 3 := by rw [pow_succ' _ 3, mul_assoc]
        _ ≤ w (u a) * Ω ^ 7 * aux_sym_4 w u ^ 3 := mul_le_mul' hE le_rfl
        _ = Ω ^ 7 * (w (u a) * aux_sym_4 w u ^ 3) := by ac_rfl
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (le_of_mul_le_mul_right h2' (mul_pos hua (pow_pos hN 3)))
  have hjl := le_of_valuation_derivation_lem_305 D w δ hA h_step_21213 u aux_sym_8036 Ω h_step_43572 k l a aux_sym_6248 aux_sym_8910.symm hka.symm
    hkj.symm hla hlj (Ne.symm hjs) (h_step_45417 k hka)
  have hjk := le_of_valuation_derivation_lem_305 D w δ hA h_step_21213 u aux_sym_8036 Ω h_step_43572 l k a aux_sym_6248 aux_sym_8910 hla.symm
    hlj.symm hka hkj (Ne.symm hjs) (h_step_45417 l hla)
  have h_step_28942 : ∀ σ : Perm (Fin 4), w (u (σ 0)) = aux_sym_4 w u → w (aux_sym_260 D δ q (u ∘ σ)) < Ω ^ 2 := by
    intro σ hσ
    have h1 := prod_lt_of_valuation_derivation_lem D u hu w δ q h_step_16022 aux_sym_5944 aux_sym_5952 σ hσ
    rw [map_mul, map_pow, map_pow, aux_sym_8200] at h1
    have h3 : w (aux_sym_260 D δ q (u ∘ σ)) ^ 7 * (w (u a) * aux_sym_4 w u ^ 3) ^ 2 <
        (Ω ^ 2) ^ 7 * (w (u a) * aux_sym_4 w u ^ 3) ^ 2 := by
      calc _ = (w (u a) * aux_sym_4 w u ^ 3) ^ 2 * w (aux_sym_260 D δ q (u ∘ σ)) ^ 7 := mul_comm _ _
        _ < aux_sym_2 D w u ^ 2 * aux_sym_4 w u ^ 8 := h1
        _ = (aux_sym_2 D w u * aux_sym_4 w u ^ 4) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w (u a) * Ω ^ 7 * aux_sym_4 w u ^ 3) ^ 2 := by
            refine pow_le_pow_left' ?_ 2
            calc aux_sym_2 D w u * aux_sym_4 w u ^ 4 = aux_sym_2 D w u * aux_sym_4 w u * aux_sym_4 w u ^ 3 := by
                  rw [pow_succ' _ 3, mul_assoc]
              _ ≤ w (u a) * Ω ^ 7 * aux_sym_4 w u ^ 3 := mul_le_mul' hE le_rfl
        _ = (Ω ^ 2) ^ 7 * (w (u a) * aux_sym_4 w u ^ 3) ^ 2 := by
            rw [pow_right_comm, ← mul_pow]
            congr 1
            ac_rfl
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h3 zero_le)
  have hi1 := aux_ne_lem_24 k l a aux_sym_6248 aux_sym_8910 hka hkj hla hlj (Ne.symm hjs)
  have aux_sym_3241 := aux_ne_lem_24 l k a aux_sym_6248 aux_sym_8910.symm hla hlj hka hkj (Ne.symm hjs)
  set σ1 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi1) with hσ1
  set σ2 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp aux_sym_3241) with hσ2
  have e0 : (u ∘ σ1) 0 = u k := rfl
  have e1 : (u ∘ σ1) 1 = u l := rfl
  have e2 : (u ∘ σ1) 2 = u a := rfl
  have aux_sym_7858 : (u ∘ σ1) 3 = u aux_sym_6248 := rfl
  have h_step_10991 : (u ∘ σ1) ∘ swap 0 1 = u ∘ σ2 := by
    funext i
    fin_cases i <;> rfl
  have hK := (hL.1.2.2.1 K F D (u ∘ σ1) (of_derivation_lem_139 D u hu σ1) w δ q h2 hA hF
    (by rw [eq_of_valuation_lem_283, aux_sym_7858]; exact h_step_27684 aux_sym_6248 hjs)).2
  rw [h_step_10991] at hK
  refine of_valuation_derivation_lem_75 D w δ q (u ∘ σ1) (aux_sym_4 w u) Ω h2 hN h_step_26016
    (by rw [e0]; exact h_step_27684 k hka) (by rw [e1]; exact h_step_27684 l hla) (by rw [aux_sym_7858]; exact h_step_27684 aux_sym_6248 hjs)
    (by rw [e2, aux_sym_7858]) (by rw [e0, e1]; exact h_step_1684 k l hka hla) (by rw [e1, aux_sym_7858]; exact h_step_43572 _ _)
    (by rw [e0, aux_sym_7858]; exact h_step_43572 _ _) (by rw [e1, e2, aux_sym_7858]; exact hjl)
    (by rw [e0, e2, aux_sym_7858]; exact hjk) (h_step_28942 σ1 (h_step_27684 k hka)) ?_ hK
  rw [h_step_10991]
  exact h_step_28942 σ2 (h_step_27684 l hla)

theorem exists_of_valuation_derivation_lem (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q) (hw : ∀ g, aux_sym_9748 (w g) = 0)
    (h_step_16022 : AuxNs1402 D w δ q u) (aux_sym_5944 : ¬ auxDef_5698 D w u) (hO : ¬ auxDef_11970 w u)
    (aux_sym_5952 : ∀ k, aux_sym_7353 D w δ (u ∘ swap 0 k) ≤ aux_sym_2 D w u) (h_step_41736 : ¬ ∀ k, w (u k) = aux_sym_4 w u) :
    ∃ η, AuxNs38 D w u η := by
  have hle : ∀ k, w (u k) ≤ aux_sym_4 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨a, ha⟩ : ∃ a, w (u a) < aux_sym_4 w u := by
    by_contra h
    push Not at h
    exact h_step_41736 fun k => le_antisymm (hle k) (h k)
  have h_step_27684 : ∀ k, k ≠ a → w (u k) = aux_sym_4 w u := fun k hk =>
    le_antisymm (hle k) (not_lt.mp fun hk' => of_valuation_derivation_lem_72 D u hu w aux_sym_5944 hk hk' ha)
  have hp := lt_of_valuation_derivation_lem_57 hL D u hu w δ q h2 hA hF h_step_16022 aux_sym_5944 aux_sym_5952 a h_step_27684 ha
  obtain ⟨η, hη⟩ := lt_of_valuation_derivation_lem_28 D u hu w h2 a h_step_27684 ha hp
  refine ⟨η, fun k hk => eq_of_valuation_sum_lem_5 w u hu.eq a h_step_27684 ha k hk, hη, ?_⟩
  intro k l aux_sym_8910 h_step_9585
  have hka : k = a ∨ l = a := by
    rcases h_step_9585 with h | h
    · exact Or.inl (by_contra fun h' => h.ne (h_step_27684 k h'))
    · exact Or.inr (by_contra fun h' => h.ne (h_step_27684 l h'))
  rcases hka with rfl | rfl
  · exact hp l (Ne.symm aux_sym_8910)
  · rw [eq_of_valuation_derivation_lem_13 D w u hu.ne]
    exact hp k aux_sym_8910

theorem le_of_valuation_lem_70 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hA.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h1, ?_⟩
  have h := hA.add 1 (-1)
  rw [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem le_of_valuation_lem_96 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hA' := hA.mul g h
  rw [Nat.cast_ofNat] at hA'
  have hpos : 0 < w (g * h) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh))
  rw [e, map_div₀, div_le_iff₀ hpos, map_mul]
  exact hA'

theorem le_of_valuation_derivation_lem_179 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : aux_sym_49 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (h_step_54988 : w (aux_sym_165 D x) ≤ m) (h_step_28654 : w (aux_sym_165 D y) ≤ m) :
    w (symbol D δ (-x) (-y) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (-x) (-y) - symbol D δ x y =
      (δ (-1 * x) / (-1 * x) - δ x / x) * aux_sym_165 D y -
        (δ (-1 * y) / (-1 * y) - δ y / y) * aux_sym_165 D x := by
    simp only [symbol, aux_sym_165, neg_one_mul, map_neg]
    field_simp
    ring
  have hl : ∀ z : F, z ≠ 0 → w (δ (-1 * z) / (-1 * z) - δ z / z) ≤ w 2 := by
    intro z hz
    have h1 := le_of_valuation_lem_96 hA (neg_ne_zero.mpr one_ne_zero) hz
    have h2 : w (δ (-1) / (-1)) ≤ w 2 := by
      rw [div_neg, div_one, Valuation.map_neg]
      exact (le_of_valuation_lem_70 hA).2
    have e2 : δ (-1 * z) / (-1 * z) - δ z / z =
        (δ (-1 * z) / (-1 * z) - δ (-1) / (-1) - δ z / z) + δ (-1) / (-1) := by ring
    rw [e2]
    exact Valuation.map_add_le w h1 h2
  rw [e]
  refine Valuation.map_sub_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' (hl x hx) h_step_28654
  · rw [map_mul]
    exact mul_le_mul' (hl y hy) h_step_54988

theorem le_of_valuation_derivation_lem_397 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : aux_sym_49 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (h_step_54988 : w (aux_sym_165 D x) ≤ m) (h_step_42630 : w (aux_sym_165 D (y / x)) ≤ m) :
    w (symbol D δ (y / x) (1 / x) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (y / x) (1 / x) - symbol D δ x y =
      -((δ (y / x) / (y / x) - (δ y / y - δ x / x)) * aux_sym_165 D x +
        (δ (1 / x) / (1 / x) + δ x / x) * aux_sym_165 D (y / x)) := by
    simp only [symbol, aux_sym_165, Derivation.leibniz_div, Derivation.map_one_eq_zero, smul_eq_mul]
    field_simp
    ring
  have ha : w (δ (y / x) / (y / x) - (δ y / y - δ x / x)) ≤ w 2 := by
    have h1 := le_of_valuation_lem_96 hA (div_ne_zero hy hx) hx
    rw [div_mul_cancel₀ y hx] at h1
    have e1 : δ (y / x) / (y / x) - (δ y / y - δ x / x) =
        -(δ y / y - δ (y / x) / (y / x) - δ x / x) := by ring
    rw [e1, Valuation.map_neg]
    exact h1
  have hb : w (δ (1 / x) / (1 / x) + δ x / x) ≤ w 2 := by
    have h1 := le_of_valuation_lem_96 hA (one_div_ne_zero hx) hx
    rw [one_div_mul_cancel hx] at h1
    have h2 : w (δ 1 / 1) ≤ w 2 := by
      rw [div_one]
      exact (le_of_valuation_lem_70 hA).1
    have e1 : δ (1 / x) / (1 / x) + δ x / x =
        δ 1 / 1 - (δ 1 / 1 - δ (1 / x) / (1 / x) - δ x / x) := by
      ring
    rw [e1]
    exact Valuation.map_sub_le w h2 h1
  rw [e, Valuation.map_neg]
  refine Valuation.map_add_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' ha h_step_54988
  · rw [map_mul]
    exact mul_le_mul' hb h_step_42630

theorem le_of_valuation_lem_446 {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0) {a b : F}
    {m : Γ} (h : w (a - b) ≤ w 2 * m) : w (a / 2 - b / 2) ≤ m := by
  have hpos : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)
  rw [← sub_div, map_div₀, div_le_iff₀ hpos, mul_comm]
  exact h

theorem aux_ne_lem_86 {P : Fin 4 → Fin 4 → Fin 4 → Prop}
    (hs : ∀ a b c, P a b c → P b a c)
    (hc : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c → P b c a)
    (h0 : P 1 2 3) (h1 : P 0 2 3) (h2 : P 1 0 3) (h3 : P 1 2 0) :
    ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c := by
  have aux_sym_843 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c →
      P b a c ∧ P b c a ∧ P c a b ∧ P a c b ∧ P c b a := by
    intro a b c hab hbc hac h
    have aux_sym_5336 := hc a b c hab hbc hac h
    have aux_sym_5555 := hc b c a hbc hac.symm hab.symm aux_sym_5336
    exact ⟨hs a b c h, aux_sym_5336, aux_sym_5555, hs c a b aux_sym_5555, hs b c a aux_sym_5336⟩
  obtain ⟨a0, aux_sym_3389, c0, d0, e0⟩ := aux_sym_843 1 2 3 (by decide) (by decide) (by decide) h0
  obtain ⟨a1, aux_sym_8407, c1, d1, e1⟩ := aux_sym_843 0 2 3 (by decide) (by decide) (by decide) h1
  obtain ⟨a2, aux_sym_6691, c2, d2, e2⟩ := aux_sym_843 1 0 3 (by decide) (by decide) (by decide) h2
  obtain ⟨a3, aux_sym_5404, aux_sym_10146, d3, aux_sym_7858⟩ := aux_sym_843 1 2 0 (by decide) (by decide) (by decide) h3
  clear aux_sym_843 hs hc
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac | assumption

theorem of_derivation_lem_56 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (hF0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hF : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (h_step_16022 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u)
    (aux_sym_5944 : ¬ auxDef_5698 D S.aux_sym_6643 u) (η : F) (hS : AuxNs38 D S.aux_sym_6643 u η)
    (aux_sym_5952 : ∀ k, aux_sym_7353 D S.aux_sym_6643 S.δ0 (u ∘ swap 0 k) ≤ aux_sym_2 D S.aux_sym_6643 u) : aux_sym_270 D S q u η := by
  intro h_step_27684 σ d
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_15702 : (2 : F) ≠ 0 := two_ne_zero
  have aux_sym_4595 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  obtain ⟨N, h_step_3918⟩ : ∃ N, aux_sym_4 S.aux_sym_6643 u = N := ⟨_, rfl⟩
  have hf : ∀ k, S.aux_sym_6643 (u k) = N := fun k => (h_step_27684 k).trans h_step_3918
  have hN : N ≠ 0 := by
    rw [← hf 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  obtain ⟨m, h_step_23904⟩ : ∃ m, S.aux_sym_6643 η * N = m := ⟨_, rfl⟩
  have aux_sym_755 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have s1 : S.aux_sym_6643 (u 0 + u 1) = N := (hS.1 1 (by decide)).trans h_step_3918
  have s2 : S.aux_sym_6643 (u 0 + u 2) = N := (hS.1 2 (by decide)).trans h_step_3918
  have aux_sym_7098 : S.aux_sym_6643 (u 0 + u 3) = N := (hS.1 3 (by decide)).trans h_step_3918
  have hsum : ∀ a c : Fin 4, a ≠ c → S.aux_sym_6643 (u a + u c) = N := by
    have aux_sym_3508 : S.aux_sym_6643 (u 1 + u 0) = N := by rw [add_comm]; exact s1
    have h_step_47897 : S.aux_sym_6643 (u 2 + u 0) = N := by rw [add_comm]; exact s2
    have h_step_11724 : S.aux_sym_6643 (u 3 + u 0) = N := by rw [add_comm]; exact aux_sym_7098
    have h_step_49911 : S.aux_sym_6643 (u 1 + u 2) = N := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination aux_sym_755, Valuation.map_neg]; exact aux_sym_7098
    have h_step_41408 : S.aux_sym_6643 (u 1 + u 3) = N := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination aux_sym_755, Valuation.map_neg]; exact s2
    have h_step_49662 : S.aux_sym_6643 (u 2 + u 3) = N := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination aux_sym_755, Valuation.map_neg]; exact s1
    have h_step_48227 : S.aux_sym_6643 (u 2 + u 1) = N := by rw [add_comm]; exact h_step_49911
    have h_step_22122 : S.aux_sym_6643 (u 3 + u 1) = N := by rw [add_comm]; exact h_step_41408
    have f32 : S.aux_sym_6643 (u 3 + u 2) = N := by rw [add_comm]; exact h_step_49662
    intro a c hac
    fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | assumption
  have hom : ∀ a c : Fin 4, a ≠ c → S.aux_sym_6643 (aux_sym_165 D (u a / u c)) = m := by
    intro a c hac
    have h := hS.2.1 a c hac (h_step_27684 a) (h_step_27684 c)
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul, hsum a c hac, h_step_23904]
  have hm : m ≠ 0 := by
    have h := hS.2.1 0 1 (by decide) (h_step_27684 0) (h_step_27684 1)
    have h' := (zero_le.trans_lt h).ne'
    rwa [map_mul, hsum 0 1 (by decide), h_step_23904] at h'
  have hnA : ∀ f : Fin 4 → Fin 4, aux_sym_4 S.aux_sym_6643 (u ∘ f) = N := fun f =>
    (Finset.sup_congr rfl (fun i _ => hf (f i))).trans (Finset.sup_const Finset.univ_nonempty N)
  have aux_sym_8200 : ∀ f : Fin 4 → Fin 4, S.aux_sym_6643 (∏ i, (u ∘ f) i) = N ^ 4 := by
    intro f
    rw [map_prod]
    exact (Finset.prod_congr rfl (fun i _ => hf (f i))).trans (by simp)
  have hpp : ∀ f : Fin 4 → Fin 4, Function.Injective f → ∀ i j : Fin 4, i ≠ j →
      pp D S.aux_sym_6643 (u ∘ f) i j = m ^ 7 := by
    intro f hfi i j hij
    unfold pp
    rw [hnA f]
    simp only [Function.comp_apply]
    rw [map_mul, map_mul, map_pow, hom _ _ (hfi.ne hij), hf, hf, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have h_step_16226 : ∀ f : Fin 4 → Fin 4, ∀ i, pp D S.aux_sym_6643 (u ∘ f) i i = 0 := by
    intro f i
    simp [pp, aux_sym_165, div_self (hu.ne (f i))]
  have hep : ∀ f : Fin 4 → Fin 4, Function.Injective f → aux_sym_2 D S.aux_sym_6643 (u ∘ f) = m ^ 7 := by
    intro f hfi
    unfold aux_sym_2
    apply le_antisymm
    · apply Finset.sup_le
      intro c _
      by_cases hc : c.1 = c.2
      · rw [hc, h_step_16226]
        exact zero_le
      · rw [hpp f hfi _ _ hc]
    · rw [← hpp f hfi 0 1 (by decide)]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 (u ∘ f) c.1 c.2)
        (Finset.mem_univ (0, 1))
  have h_step_20981 : aux_sym_2 D S.aux_sym_6643 u = m ^ 7 := hep id Function.injective_id
  have h_step_10213 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = m ^ 98 := by
    unfold aux_sym_5734
    rw [dif_neg aux_sym_5944, max_eq_left (Finset.sup_le fun k _ => aux_sym_5952 k), h_step_20981, ← pow_mul]
  have key : ∀ f : Fin 4 → Fin 4, Function.Injective f →
      ¬ aux_sym_6 D S.aux_sym_6643 (u ∘ f) < aux_sym_2 D S.aux_sym_6643 (u ∘ f) := by
    intro f hfi
    unfold aux_sym_6
    rw [hpp f hfi 0 1 (by decide), hpp f hfi 2 3 (by decide), max_self, hep f hfi]
    exact lt_irrefl _
  have hjk : ∀ k : Fin 4, S.aux_sym_6643 (aux_sym_4775 D S.δ0 ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ m := by
    intro k
    have h := aux_sym_5952 k
    unfold aux_sym_7353 at h
    rw [h_step_20981, hnA, map_mul, aux_sym_8200, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero 4 hN)] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have P0 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ m := hjk 0
  have aux_sym_918 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ m := hjk 1
  have aux_sym_3199 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ m := hjk 2
  have aux_sym_7320 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 0) (u 2 / u 0)) ≤ m := hjk 3
  have h_step_12413 : ∀ a b c : Fin 4, S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u b / u c) (u a / u c)) ≤ m := by
    intro a b c h
    have e : aux_sym_4775 D S.δ0 (u b / u c) (u a / u c) = -aux_sym_4775 D S.δ0 (u a / u c) (u b / u c) := by
      simp only [aux_sym_4775, symbol]
      ring
    rwa [e, Valuation.map_neg]
  have h_step_52055 : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u b / u a) (u c / u a)) ≤ m := by
    intro a b c hab hbc hac h
    have hx : u a / u c ≠ 0 := div_ne_zero (hu.ne a) (hu.ne c)
    have hy : u b / u c ≠ 0 := div_ne_zero (hu.ne b) (hu.ne c)
    have e1 : u b / u a = (u b / u c) / (u a / u c) := by
      field_simp [hu.ne a, hu.ne c]
    have e2 : u c / u a = 1 / (u a / u c) := (one_div_div _ _).symm
    have hd := le_of_valuation_lem_446 (w := S.aux_sym_6643) h_step_15702
      (le_of_valuation_derivation_lem_397 D S.aux_sym_1668 hx hy (hom a c hac).le (by rw [← e1]; exact (hom b a hab.symm).le))
    rw [e1, e2]
    have aux_sym_7858 : aux_sym_4775 D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) =
        (aux_sym_4775 D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) -
          aux_sym_4775 D S.δ0 (u a / u c) (u b / u c)) + aux_sym_4775 D S.δ0 (u a / u c) (u b / u c) := by ring
    rw [aux_sym_7858]
    exact Valuation.map_add_le _ hd h
  have hP := aux_ne_lem_86
    (P := fun a b c => S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u a / u c) (u b / u c)) ≤ m) h_step_12413 h_step_52055 P0 aux_sym_918 aux_sym_3199 aux_sym_7320
  have aux_sym_6589 : ∀ i, (u ∘ σ) i ≠ 0 := fun i => hu.ne (σ i)
  have aux_sym_8976 : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    have hN' : ∀ i, ¬ aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i (u ∘ σ)) := fun i hN =>
      key (σ ∘ swap 1 i.succ) (σ.injective.comp (swap 1 i.succ).injective) hN.1
    have hIs : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) (aux_sym_260 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) :=
      Or.inr ⟨hN', Or.inl ⟨(hf (σ 0)).trans (hnA σ).symm, rfl⟩⟩
    have h := h_step_16022 σ _ hIs
    rw [h_step_10213] at h
    unfold aux_sym_344 at h
    have e : (∏ i, (u ∘ σ) i) ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
        aux_sym_260 D S.δ0 q0 (u ∘ σ) ^ 7 * ((∏ i, (u ∘ σ) i) ^ 2 / (u ∘ σ) 0 ^ 8) := by
      field_simp [aux_sym_6589 0]
    have aux_sym_8291 : (N ^ 4) ^ 2 / N ^ 8 = 1 := by
      rw [← pow_mul]
      exact div_self (pow_ne_zero _ hN)
    rw [e, map_mul, map_pow, map_div₀, map_pow, map_pow, aux_sym_8200] at h
    simp only [Function.comp_apply] at h
    rw [hf (σ 0), aux_sym_8291, mul_one, ← pow_mul] at h
    have h' : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 (u ∘ σ)) ^ 49 < (m ^ 2) ^ 49 := by
      rw [← pow_mul]
      exact h
    exact lt_of_pow_lt_pow_left' 49 h'
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hx : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (aux_sym_6589 1) (aux_sym_6589 3)
  have hy : (u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (aux_sym_6589 2) (aux_sym_6589 3)
  have h_step_12583 : S.aux_sym_6643 (aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3)) = m := hom _ _ h13
  have h_step_29871 : S.aux_sym_6643 (aux_sym_165 D ((u ∘ σ) 2 / (u ∘ σ) 3)) = m := hom _ _ h23
  have h_step_7648 : ∀ z : F, aux_sym_165 D (-z) = aux_sym_165 D z := fun z => by simp [aux_sym_165, neg_div_neg_eq]
  have h_step_30343 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3))) ≤ m := by
    have hd := le_of_valuation_lem_446 (w := S.aux_sym_6643) h_step_15702 (le_of_valuation_derivation_lem_179 D S.aux_sym_1668 hx hy h_step_12583.le h_step_29871.le)
    have hb : S.aux_sym_6643 (aux_sym_4775 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m :=
      hP (σ 1) (σ 2) (σ 3) h12 h23 h13
    have e : aux_sym_4775 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) =
        (aux_sym_4775 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) -
          aux_sym_4775 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) +
          aux_sym_4775 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) := by ring
    rw [e]
    exact Valuation.map_add_le _ hd hb
  have aux_sym_2965 : size D S.aux_sym_6643 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m := by
    unfold size
    rw [h_step_7648, h_step_7648]
    exact max_le h_step_30343 (max_le h_step_12583.le h_step_29871.le)
  have hU := hL.1.2.2.2 K F D u hu S q0 q hB hF0 hF d _ _ (neg_ne_zero.mpr hx)
    (neg_ne_zero.mpr hy)
  have hdiff : S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) (u ∘ σ) - aux_sym_260 D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    unfold aux_sym_260
    rw [neg_div, neg_div]
    refine lt_of_le_of_lt hU ?_
    calc S.aux_sym_6643 2 * size D S.aux_sym_6643 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ^ 2
        ≤ S.aux_sym_6643 2 * m ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' aux_sym_2965 2)
      _ < m ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hm)) aux_sym_4595
  rw [map_mul, hf 0, h_step_23904]
  have e : aux_sym_260 D (S.δ d) (q d) (u ∘ σ) =
      (aux_sym_260 D (S.δ d) (q d) (u ∘ σ) - aux_sym_260 D S.δ0 q0 (u ∘ σ)) + aux_sym_260 D S.δ0 q0 (u ∘ σ) := by ring
  rw [e]
  exact Valuation.map_add_lt _ hdiff aux_sym_8976

theorem eq_of_valuation_derivation_lem_263 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ : F → F) (η : F) (hS : AuxNs38 D w u η)
    (aux_sym_5944 : ¬ auxDef_5698 D w u) (aux_sym_5952 : ∀ k, aux_sym_7353 D w δ (u ∘ swap 0 k) ≤ aux_sym_2 D w u) (m : Fin 4)
    (hm : m ≠ 0) : w (aux_sym_3966 u η m) = aux_sym_5734 D w δ u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : aux_sym_4 w u ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact hu.ne 0 this
  have h_step_16059 : ∀ k l : Fin 4, k ≠ l → w (u k + u l) = aux_sym_4 w u := by
    have h1 : w (u 0 + u 1) = aux_sym_4 w u := hS.1 1 (by decide)
    have h2 : w (u 0 + u 2) = aux_sym_4 w u := hS.1 2 (by decide)
    have h3 : w (u 0 + u 3) = aux_sym_4 w u := hS.1 3 (by decide)
    have h12 : w (u 1 + u 2) = aux_sym_4 w u := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination h4, Valuation.map_neg, h3]
    have h13 : w (u 1 + u 3) = aux_sym_4 w u := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination h4, Valuation.map_neg, h2]
    have h23 : w (u 2 + u 3) = aux_sym_4 w u := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg, h1]
    intro k l aux_sym_8910
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl aux_sym_8910
      | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23)
  have hom : ∀ k l : Fin 4, k ≠ l → w (u k) = aux_sym_4 w u → w (u l) = aux_sym_4 w u →
      w (aux_sym_165 D (u k / u l)) = w η * aux_sym_4 w u := by
    intro k l aux_sym_8910 hk hl
    rw [Valuation.map_eq_of_sub_lt w (hS.2.1 k l aux_sym_8910 hk hl), Valuation.map_mul, h_step_16059 k l aux_sym_8910]
  have h_step_55808 : ∀ k l : Fin 4, k ≠ l → w (u k) = aux_sym_4 w u → w (u l) = aux_sym_4 w u →
      pp D w u k l = (w η * aux_sym_4 w u) ^ 7 := by
    intro k l aux_sym_8910 hk hl
    unfold pp
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hk, hl, hom k l aux_sym_8910 hk hl, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have h_step_51336 : ∀ k, pp D w u k k = 0 := by
    intro k
    simp [pp, aux_sym_165, div_self (hu.ne k)]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hi' : aux_sym_4 w u = w (u i) := hi
  have h_step_23471 : ∃ j, j ≠ i ∧ w (u j) = aux_sym_4 w u := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    have hlt : ∀ j ∈ Finset.univ.erase i, w (u j) < aux_sym_4 w u := fun j hj =>
      lt_of_le_of_ne (hle j) (aux_sym_8036 j (Finset.ne_of_mem_erase hj))
    have hs := Valuation.map_sum_lt w hN hlt
    have he : u i = -∑ j ∈ Finset.univ.erase i, u j := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hu.eq
    have h' : w (u i) < aux_sym_4 w u := by
      rw [he, Valuation.map_neg]
      exact hs
    exact h'.ne hi'.symm
  have hX : aux_sym_2 D w u = (w η * aux_sym_4 w u) ^ 7 := by
    obtain ⟨j, hji, hj⟩ := h_step_23471
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hc' : aux_sym_2 D w u = pp D w u c.1 c.2 := hc
      by_cases h12 : c.1 = c.2
      · rw [hc', h12, h_step_51336]
        exact zero_le
      by_cases hf : w (u c.1) = aux_sym_4 w u ∧ w (u c.2) = aux_sym_4 w u
      · rw [hc', h_step_55808 _ _ h12 hf.1 hf.2]
      · have aux_sym_4595 : w (u c.1) < aux_sym_4 w u ∨ w (u c.2) < aux_sym_4 w u := by
          by_contra h
          push Not at h
          exact hf ⟨le_antisymm (hle _) h.1, le_antisymm (hle _) h.2⟩
        exact absurd hc' (hS.2.2 _ _ h12 aux_sym_4595).ne'
    · rw [← h_step_55808 j i hji hj hi'.symm]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (j, i))
  have hR : aux_sym_5734 D w δ u = aux_sym_2 D w u ^ 14 := by
    unfold aux_sym_5734
    rw [dif_neg aux_sym_5944, max_eq_left (Finset.sup_le fun k _ => aux_sym_5952 k)]
  rw [hR, hX]
  simp only [aux_sym_3966, Valuation.map_mul, Valuation.map_pow, h_step_16059 0 1 (by decide),
    h_step_16059 0 2 (by decide), h_step_16059 0 3 (by decide), h_step_16059 0 m hm.symm]
  simp only [← pow_mul, mul_pow, mul_assoc, ← pow_add]

theorem finset_eq_lem_65 {k l m m' : Fin 4} (aux_sym_8910 : k ≠ l) (aux_sym_9143 : k ≠ m) (hkm' : k ≠ m')
    (hlm : l ≠ m) (h_step_4635 : l ≠ m') (hmm' : m ≠ m') :
    (Finset.univ : Finset (Fin 4)) = {k, l, m, m'} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem (by simp [aux_sym_8910, aux_sym_9143, hkm']),
    Finset.card_insert_of_notMem (by simp [hlm, h_step_4635]), Finset.card_pair hmm']
  rfl

theorem aux_ne_lem_6 (k l : Fin 4) (h : k ≠ l) :
    ∃ m m' : Fin 4, k ≠ m ∧ k ≠ m' ∧ l ≠ m ∧ l ≠ m' ∧ m ≠ m' := by
  revert k l
  decide

theorem ne_zero_of_valuation_sum_lem {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k l : Fin 4) (h : k ≠ l) :
    ∃ y : Fin 4, y ≠ 0 ∧ w (u k + u l) = w (u 0 + u y) := by
  rw [Fin.sum_univ_four] at hsum
  have e : ∀ a b c d : F, a + b = -(c + d) → w (a + b) = w (c + d) := fun a b c d h =>
    by rw [h, Valuation.map_neg]
  fin_cases k <;> fin_cases l <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at h ⊢
  all_goals first
    | exact absurd rfl h
    | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩ | exact ⟨3, by decide, rfl⟩
    | (refine ⟨1, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨2, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨3, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨1, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨2, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨3, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)

theorem ne_zero_of_valuation_sum_lem_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (aux_sym_8036 : ∀ i, u i ≠ 0) :
    ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
      (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
      (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 *
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) * aux_sym_4 w u ^ 2 ≤
        w (u k) * w (u l) * w (u k + u l) ^ 7 := by
  set A := aux_sym_4 w u with hA
  set S := max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with hS
  have hxA : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsA : ∀ y, w (u 0 + u y) ≤ A := fun y =>
    (Valuation.map_add w _ _).trans (max_le (hxA 0) (hxA y))
  have hSA : S ≤ A := max_le (hsA 1) (max_le (hsA 2) (hsA 3))
  have hs1 : w (u 0 + u 1) ≤ S := le_max_left _ _
  have aux_sym_4074 : w (u 0 + u 2) ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have h_step_49251 : w (u 0 + u 3) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have h_step_37854 : A ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (aux_sym_8036 0))) (hxA 0))
  have aux_sym_8200 : ∀ y : Fin 4, y ≠ 0 →
      w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ w (u 0 + u y) * (A * A) := by
    intro y hy
    fin_cases y
    · exact absurd rfl hy
    · calc _ = w (u 0 + u 1) * (w (u 0 + u 2) * w (u 0 + u 3)) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 2) (hsA 3))
    · calc _ = w (u 0 + u 2) * (w (u 0 + u 1) * w (u 0 + u 3)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 3))
    · calc _ = w (u 0 + u 3) * (w (u 0 + u 1) * w (u 0 + u 2)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 2))
  have C1 : ∀ k l y : Fin 4, k ≠ l → w (u k) = A → y ≠ 0 → w (u 0 + u y) ≤ w (u l) →
      w (u k + u l) = A → ∃ k l : Fin 4, k ≠ l ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l y aux_sym_8910 hk hy aux_sym_4173 ht
    refine ⟨k, l, aux_sym_8910, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨y, hy, aux_sym_4173⟩, ?_⟩
    rw [hk, ht]
    calc _ ≤ (w (u 0 + u y) * (A * A)) ^ 2 * A * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' (aux_sym_8200 y hy) 2) hSA) le_rfl
      _ = w (u 0 + u y) * w (u 0 + u y) * A ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w (u l) * A * A ^ 7 := mul_le_mul' (mul_le_mul' aux_sym_4173 (hsA y)) le_rfl
      _ = A * w (u l) * A ^ 7 := by rw [mul_comm (w (u l)) A]
  have aux_sym_2246 : ∀ k l : Fin 4, k ≠ l → w (u k) = A → w (u l) = A → w (u k + u l) = S →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l aux_sym_8910 hk hl ht
    refine ⟨k, l, aux_sym_8910, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨1, by decide, hl ▸ hsA 1⟩, ?_⟩
    rw [hk, hl, ht]
    have hP : w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ S * S * S :=
      mul_le_mul' (mul_le_mul' hs1 aux_sym_4074) h_step_49251
    calc _ ≤ (S * S * S) ^ 2 * S * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) le_rfl) le_rfl
      _ = A * A * S ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hk' : w (u k) = A := hk.symm
  have two : ∃ l, l ≠ k ∧ w (u l) = A := by
    by_contra hc
    push Not at hc
    have hlt : ∀ i ∈ Finset.univ.erase k, w (u i) < A := fun i hi =>
      lt_of_le_of_ne (hxA i) (hc i (Finset.ne_of_mem_erase hi))
    have := Valuation.map_sum_lt w h_step_37854 hlt
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hsum, zero_sub, Valuation.map_neg] at this
    exact absurd hk' this.ne
  obtain ⟨l, hlk, hl⟩ := two
  have aux_sym_8910 : k ≠ l := hlk.symm
  obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := aux_ne_lem_6 k l aux_sym_8910
  have hU := finset_eq_lem_65 aux_sym_8910 h1 h2 h3 h4 h5
  have h_step_12029 : u k + u l + u m + u m' = 0 := by
    have hs := hsum
    rw [hU, Finset.sum_insert (by simp [aux_sym_8910, h1, h2]), Finset.sum_insert (by simp [h3, h4]),
      Finset.sum_pair h5] at hs
    linear_combination hs
  by_cases ht : w (u k + u l) = A
  · exact C1 k l 1 aux_sym_8910 hk' (by decide) (hl ▸ hsA 1) ht
  have aux_sym_3877 : w (u k + u l) < A :=
    lt_of_le_of_ne ((Valuation.map_add w _ _).trans (max_le (hxA k) (hxA l))) ht
  have hmm : w (u m + u m') = w (u k + u l) := by
    rw [show u m + u m' = -(u k + u l) by linear_combination h_step_12029, Valuation.map_neg]
  obtain ⟨y, hy, aux_sym_3988⟩ := ne_zero_of_valuation_sum_lem w u hsum k l aux_sym_8910
  have R : ∀ a b : Fin 4, k ≠ a → l ≠ a → u k + u l + u a + u b = 0 →
      (Finset.univ : Finset (Fin 4)) = {k, l, a, b} → w (u k + u l) ≤ w (u a) →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro a b hka hla hab h_step_43471 aux_sym_7163
    by_cases hxa : w (u a) = A
    · have hb : w (u b) = A := by
        rw [show u b = -((u k + u l) + u a) by linear_combination hab, Valuation.map_neg,
          Valuation.map_add_eq_of_lt_right w (by rw [hxa]; exact aux_sym_3877), hxa]
      have aux_sym_3246 : ∀ i, w (u i) = A := by
        intro i
        have hi : i ∈ ({k, l, a, b} : Finset (Fin 4)) := h_step_43471 ▸ Finset.mem_univ i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact hk'
        · exact hl
        · exact hxa
        · exact hb
      have hmax : ∃ y : Fin 4, y ≠ 0 ∧ w (u 0 + u y) = S := by
        rcases max_choice (w (u 0 + u 2)) (w (u 0 + u 3)) with h23 | h23 <;>
        rcases max_choice (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with h | h
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨2, by decide, (h.trans h23).symm⟩
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨3, by decide, (h.trans h23).symm⟩
      obtain ⟨y', hy', h_step_2653⟩ := hmax
      exact aux_sym_2246 0 y' hy'.symm (aux_sym_3246 0) (aux_sym_3246 y') h_step_2653
    · have h_step_18079 : w (u a) < A := lt_of_le_of_ne (hxA a) hxa
      have h_step_12410 : w (u k + u a) = A := by
        rw [Valuation.map_add_eq_of_lt_left w (by rw [hk']; exact h_step_18079), hk']
      exact C1 k a y hka hk' hy (aux_sym_3988 ▸ aux_sym_7163) h_step_12410
  rcases Valuation.map_add' w (u m) (u m') with h | h <;> rw [hmm] at h
  · exact R m m' h1 h3 h_step_12029 hU h
  · exact R m' m h2 h4 (by linear_combination h_step_12029) (by rw [hU, Finset.pair_comm]) h

theorem le_of_derivation_lem_19 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (η : F) (hS : AuxNs38 D S.aux_sym_6643 u η)
    (d : S.Dir) : V (S.w d) u η ≤ aux_sym_2 D (S.w d) u ^ 14 := by
  obtain ⟨hS1, hS2, -⟩ := hS
  have hN : ∀ i, S.aux_sym_6643 (u i) ≤ aux_sym_4 S.aux_sym_6643 u := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ i)
  have h_step_27684 : ∀ i, (∃ y, y ≠ 0 ∧ S.w d (u 0 + u y) ≤ S.w d (u i)) →
      S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u := by
    rintro i ⟨y, hy, h⟩
    refine le_antisymm (hN i) (not_lt.mp fun hlt => ?_)
    rw [← hS1 y hy] at hlt
    exact absurd (aux_lt_lem_1220 S d hlt) (not_lt.mpr h)
  obtain ⟨k, l, aux_sym_8910, hk, hl, hP⟩ := ne_zero_of_valuation_sum_lem_2 (S.w d) u hu.eq hu.ne
  have hom : S.w d (aux_sym_165 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    rw [← map_mul]
    exact Valuation.map_eq_of_sub_lt _ (aux_lt_lem_1220 S d (hS2 k l aux_sym_8910 (h_step_27684 k hk) (h_step_27684 l hl)))
  have hpp : pp D (S.w d) u k l ≤ aux_sym_2 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  refine le_trans ?_ (pow_le_pow_left' hpp 14)
  have h_step_37854 : (0 : Γ) < aux_sym_4 (S.w d) u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.2 (((S.w d).ne_zero_iff).2 (hu.ne 0))) ?_) 2
    exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0)
  have hV : V (S.w d) u η = (S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) *
      S.w d (u 0 + u 3)) ^ 2 * max (S.w d (u 0 + u 1))
        (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))))) ^ 14 := by
    simp only [V, mul_pow, ← pow_mul, mul_assoc]
  rw [hV]
  apply pow_le_pow_left'
  unfold pp
  rw [map_mul, map_mul, map_pow, hom, le_div_iff₀ h_step_37854]
  calc _ = S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) * S.w d (u 0 + u 3)) ^ 2 *
        max (S.w d (u 0 + u 1)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) *
          aux_sym_4 (S.w d) u ^ 2) := by ac_rfl
    _ ≤ S.w d η ^ 7 * (S.w d (u k) * S.w d (u l) * S.w d (u k + u l) ^ 7) :=
        mul_le_mul' le_rfl hP
    _ = _ := by rw [mul_pow]; ac_rfl

theorem aux_le_lem_2873 {p q r : Γ} (h : q ≤ max r p) (hr : r < q) : q ≤ p := by
  rcases le_max_iff.mp h with h | h
  · exact absurd h (not_le.mpr hr)
  · exact h

theorem le_of_valuation_lem_204 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    w g ≤ max (w (g + h)) (w h) := by
  have := w.map_sub (g + h) h
  rwa [add_sub_cancel_right] at this

theorem le_of_valuation_lem_379 {F : Type} [Field F] (w : Valuation F Γ) (a b c : F) :
    w (a - b - c) ≤ max (w a) (max (w b) (w c)) := by
  calc w (a - b - c) ≤ max (w (a - b)) (w c) := w.map_sub _ _
    _ ≤ max (max (w a) (w b)) (w c) := max_le_max (w.map_sub _ _) le_rfl
    _ = max (w a) (max (w b) (w c)) := max_assoc _ _ _

theorem aux_eq_lem_16392 {N a e : Γ} (hN : N ≠ 0) (ha : a ≠ 0) (he : e ≠ 0) :
    N * a * (e * N) ^ 7 / N ^ 2 = e ^ 7 * N ^ 6 * a := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem aux_eq_lem_4075 {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    e ^ 98 * (x * N * N) ^ 28 * N ^ 14 = (e ^ 14 * x ^ 4 * N ^ 10) ^ 7 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem aux_eq_lem_11356 {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    (x / N) ^ 7 * (e ^ 7 * N ^ 6 * x) ^ 2 / (x / N) ^ 5 = e ^ 14 * x ^ 4 * N ^ 10 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem aux_eq_lem_2683 {N z e : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) :
    N * (e * z) ^ 7 = e ^ 7 * z * (N * z ^ 6) ∧ z * (e * N) ^ 7 = e ^ 7 * z * (N * N ^ 6) := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨z', rfl⟩ := WithZero.ne_zero_iff_exists.mp hz
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  constructor <;> congr 1 <;> apply Multiplicative.toAdd.injective <;>
    simp only [toAdd_mul, toAdd_div, toAdd_pow] <;> abel

theorem aux_le_lem_2078 {e N v v' : Γ} (hN : N ≠ 0) (h : v ≤ v') :
    (e * v) ^ 7 / N ^ 2 ≤ (e * v') ^ 7 / N ^ 2 :=
  div_le_div₀ zero_le (pow_le_pow_left' (mul_le_mul_right h e) 7)
    (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl

theorem aux_le_lem_8179 {e N z p : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) (h_step_46842 : z ≤ N)
    (h_step_2415 : z ≤ p) : N * N * ((e * z) ^ 7 / N ^ 2) ≤ N * p * ((e * N) ^ 7 / N ^ 2) := by
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_right
  have h1 : N * (e * z) ^ 7 ≤ z * (e * N) ^ 7 := by
    rw [(aux_eq_lem_2683 hN hz he).1, (aux_eq_lem_2683 hN hz he).2]
    exact mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' h_step_46842 6) N) _
  calc N * ((e * z) ^ 7 / N ^ 2) = N * (e * z) ^ 7 / N ^ 2 := (mul_div_assoc _ _ _).symm
    _ ≤ z * (e * N) ^ 7 / N ^ 2 :=
      div_le_div₀ zero_le h1 (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl
    _ = z * ((e * N) ^ 7 / N ^ 2) := mul_div_assoc _ _ _
    _ ≤ p * ((e * N) ^ 7 / N ^ 2) := mul_le_mul_left h_step_2415 _

theorem aux_lt_lem_106 {a b c d x y z N : Γ} (ha : a ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N)
    (t1 : a ≤ max x b) (h_step_20771 : b ≤ max x a) (h_step_41731 : c ≤ max y a)
    (aux_sym_9222 : a ≤ max z d) (h_step_37955 : d ≤ max z a) (h_step_55853 : b ≤ x ∨ d ≤ x) :
    ¬ (x < N ∧ y < N ∧ z < N) := by
  rintro ⟨hx, hy, hz⟩
  have hA : a = N := by
    rcases hex with h | h | h | h
    · exact h
    · have := aux_le_lem_2873 h_step_20771 (by rw [h]; exact hx)
      rw [h] at this
      exact le_antisymm ha this
    · have := aux_le_lem_2873 h_step_41731 (by rw [h]; exact hy)
      rw [h] at this
      exact le_antisymm ha this
    · have := aux_le_lem_2873 h_step_37955 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  subst hA
  have hB := aux_le_lem_2873 t1 hx
  have hD := aux_le_lem_2873 aux_sym_9222 hz
  rcases h_step_55853 with h | h
  · exact absurd (hB.trans h) (not_le.mpr hx)
  · exact absurd (hD.trans h) (not_le.mpr hx)

theorem aux_le_lem_4005 {a b c d z N e : Γ} (hN : N ≠ 0) (he : e ≠ 0) (h_step_18726 : z ≠ 0)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hd : d ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N) (hz : z < N)
    (t1 : a ≤ max z d) (t2 : d ≤ max z a) (aux_sym_9222 : b ≤ max z c) (aux_sym_8421 : c ≤ max z b)
    (aux_sym_9739 : z ≤ max b c) (aux_sym_7625 : z ≤ max a d) :
    a * c * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * d * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    a * d * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * c * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) := by
  have hC := aux_le_lem_2078 (e := e) hN hz.le
  have key : (a = N ∧ d = N) ∨ (b = N ∧ c = N) := by
    rcases hex with h | h | h | h
    · refine Or.inl ⟨h, ?_⟩
      have := aux_le_lem_2873 t1 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hd this
    · refine Or.inr ⟨h, ?_⟩
      have := aux_le_lem_2873 aux_sym_9222 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hc this
    · refine Or.inr ⟨?_, h⟩
      have := aux_le_lem_2873 aux_sym_8421 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hb this
    · refine Or.inl ⟨?_, h⟩
      have := aux_le_lem_2873 t2 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  rcases key with ⟨ha', hd'⟩ | ⟨hb', hc'⟩
  · rw [ha', hd'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_comm N c]
      exact mul_le_mul_left (le_max_right _ _) _
    · rw [mul_comm b N]
      exact mul_le_mul_left (le_max_left _ _) _
    · rcases le_max_iff.mp aux_sym_9739 with h | h
      · exact (aux_le_lem_8179 hN h_step_18726 he hz.le h).trans
          (mul_le_mul_left (le_max_left _ _) _)
      · refine (aux_le_lem_8179 hN h_step_18726 he hz.le h).trans ?_
        rw [mul_comm N c]
        exact mul_le_mul_left (le_max_right _ _) _
    · calc b * c * ((e * z) ^ 7 / N ^ 2) ≤ b * N * ((e * N) ^ 7 / N ^ 2) :=
            mul_le_mul' (mul_le_mul_right hc b) hC
        _ = N * b * ((e * N) ^ 7 / N ^ 2) := by rw [mul_comm b N]
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  · rw [hb', hc'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_le_mul_left (le_max_left _ _) _
    · exact mul_le_mul_left (le_max_right _ _) _
    · exact (mul_le_mul' (mul_le_mul_right hd a) hC).trans
        (mul_le_mul_left (le_max_left _ _) _)
    · rcases le_max_iff.mp aux_sym_7625 with h | h
      · refine (aux_le_lem_8179 hN h_step_18726 he hz.le h).trans ?_
        rw [mul_comm N a]
        exact mul_le_mul_left (le_max_left _ _) _
      · exact (aux_le_lem_8179 hN h_step_18726 he hz.le h).trans
          (mul_le_mul_left (le_max_right _ _) _)

theorem le_of_derivation_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.aux_sym_6643 a ≤ S.aux_sym_6643 b :=
  not_lt.mp fun h' => not_le.mpr (aux_lt_lem_1220 S d h') h

theorem aux_lt_lem_580 {a b N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0)
    (h : a < N ∨ b < N) : a * b < N * N := by
  have hp : 0 < N := pos_iff_ne_zero.mpr hN
  rcases h with h | h
  · exact (mul_le_mul_right hb a).trans_lt (mul_lt_mul_of_pos_right h hp)
  · exact (mul_le_mul_left ha b).trans_lt (mul_lt_mul_of_pos_left h hp)

theorem le_of_valuation_lem_134 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (C : Γ → Γ) (M : Γ)
    (aux_sym_3145 : w (u 0) * w (u 1) * C (w (u 0 + u 1)) ≤ M)
    (h23 : w (u 2) * w (u 3) * C (w (u 0 + u 1)) ≤ M)
    (h_step_32407 : w (u 0) * w (u 2) * C (w (u 0 + u 2)) ≤ M)
    (h13 : w (u 1) * w (u 3) * C (w (u 0 + u 2)) ≤ M)
    (h_step_12017 : w (u 0) * w (u 3) * C (w (u 0 + u 3)) ≤ M)
    (h12 : w (u 1) * w (u 2) * C (w (u 0 + u 3)) ≤ M) :
    ∀ k l, k ≠ l → w (u k) * w (u l) * C (w (u k + u l)) ≤ M := by
  have h_step_23490 : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have h_step_28134 : w (u 1 + u 3) = w (u 0 + u 2) := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg]
  have h_step_46467 : w (u 1 + u 2) = w (u 0 + u 3) := by
    rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
  intro k l aux_sym_8910
  fin_cases k <;> fin_cases l
  all_goals (try simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at aux_sym_8910 ⊢)
  all_goals first
    | exact absurd rfl aux_sym_8910
    | exact aux_sym_3145
    | exact h_step_32407
    | exact h_step_12017
    | (rw [h_step_46467]; exact h12)
    | (rw [h_step_28134]; exact h13)
    | (rw [h_step_23490]; exact h23)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact aux_sym_3145)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact h_step_32407)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact h_step_12017)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), h_step_46467]; exact h12)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), h_step_28134]; exact h13)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), h_step_23490]; exact h23)

theorem le_of_derivation_lem_107 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (η : F) (hS : AuxNs38 D S.aux_sym_6643 u η)
    (d : S.Dir) (hn : aux_sym_6 D (S.w d) u < aux_sym_2 D (S.w d) u) (hN : ¬ aux_sym_7087 D (S.w d) u) :
    V (S.w d) u η ≤ aux_sym_5278 D (S.w d) (S.δ d) u := by
  classical
  obtain ⟨hS1, hS2, aux_sym_6639⟩ := hS
  by_cases hη : η = 0
  · have h0 : V (S.w d) u η = 0 := by simp [V, hη]
    rw [h0]
    exact zero_le
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have aux_sym_8036 := hu.ne
  have h_step_35814 : ∀ i, S.aux_sym_6643 (u i) ≤ aux_sym_4 S.aux_sym_6643 u := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ i)
  have hle : ∀ i, S.w d (u i) ≤ aux_sym_4 (S.w d) u := fun i =>
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ i)
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.aux_sym_6643 (u i))
  obtain ⟨aux_sym_3336, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (u i))
  change aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u i0) at aux_sym_8999
  change aux_sym_4 (S.w d) u = S.w d (u aux_sym_3336) at hj0
  have hex : S.w d (u 0) = aux_sym_4 (S.w d) u ∨ S.w d (u 1) = aux_sym_4 (S.w d) u ∨
      S.w d (u 2) = aux_sym_4 (S.w d) u ∨ S.w d (u 3) = aux_sym_4 (S.w d) u := by
    fin_cases aux_sym_3336
    · exact Or.inl hj0.symm
    · exact Or.inr (Or.inl hj0.symm)
    · exact Or.inr (Or.inr (Or.inl hj0.symm))
    · exact Or.inr (Or.inr (Or.inr hj0.symm))
  have hw0 : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hai : ∀ i, S.w d (u i) ≠ 0 := fun i => hw0 _ (aux_sym_8036 i)
  have h_step_2910 : aux_sym_4 (S.w d) u ≠ 0 := hj0 ▸ hai aux_sym_3336
  have h_step_53230 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := aux_sym_8999 ▸ (Valuation.ne_zero_iff _).mpr (aux_sym_8036 i0)
  have h_step_7190 : 0 < aux_sym_4 (S.w d) u ^ 2 := pow_pos (pos_iff_ne_zero.mpr h_step_2910) 2
  have h_step_12943 : 0 < aux_sym_4 S.aux_sym_6643 u ^ 2 := pow_pos (pos_iff_ne_zero.mpr h_step_53230) 2
  have he : S.w d η ≠ 0 := hw0 _ hη
  have hX : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk => hw0 _ (hu.off 0 k (Ne.symm hk))
  have h_step_42418 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_step_45385 : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hsum
  have h_step_22049 : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hsum
  have h_step_23490 : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [h_step_42418, Valuation.map_neg]
  have h_step_28134 : S.w d (u 1 + u 3) = S.w d (u 0 + u 2) := by rw [h_step_45385, Valuation.map_neg]
  have h_step_46467 : S.w d (u 1 + u 2) = S.w d (u 0 + u 3) := by rw [h_step_22049, Valuation.map_neg]
  have aux_sym_5877 : S.aux_sym_6643 (u 0 + u 1) = aux_sym_4 S.aux_sym_6643 u := hS1 1 (by decide)
  have h_step_29969 : S.aux_sym_6643 (u 0 + u 2) = aux_sym_4 S.aux_sym_6643 u := hS1 2 (by decide)
  have h_step_38937 : S.aux_sym_6643 (u 0 + u 3) = aux_sym_4 S.aux_sym_6643 u := hS1 3 (by decide)
  have h_step_49662 : S.aux_sym_6643 (u 2 + u 3) = aux_sym_4 S.aux_sym_6643 u := by rw [h_step_42418, Valuation.map_neg, aux_sym_5877]
  have h_step_41408 : S.aux_sym_6643 (u 1 + u 3) = aux_sym_4 S.aux_sym_6643 u := by rw [h_step_45385, Valuation.map_neg, h_step_29969]
  have h_step_49911 : S.aux_sym_6643 (u 1 + u 2) = aux_sym_4 S.aux_sym_6643 u := by rw [h_step_22049, Valuation.map_neg, h_step_38937]
  have h_step_651 : ∀ (g : F) k, S.aux_sym_6643 g = aux_sym_4 S.aux_sym_6643 u → S.w d g ≤ S.w d (u k) →
      S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u := fun g k hg h =>
    le_antisymm (h_step_35814 k) (hg ▸ le_of_derivation_lem_20 S d h)
  have h_step_39839 : ∀ k, S.w d (u k) = aux_sym_4 (S.w d) u → S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u := fun k h =>
    h_step_651 (u i0) k aux_sym_8999.symm (h ▸ hle i0)
  have aux_sym_11019 : ∀ (g : F) k, S.aux_sym_6643 (g + u k) = aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 g < aux_sym_4 S.aux_sym_6643 u →
      S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u := by
    intro g k hs hg
    have := S.aux_sym_6643.map_add g (u k)
    rw [hs] at this
    exact le_antisymm (h_step_35814 k) (aux_le_lem_2873 this hg)
  have hpp : ∀ k l, k ≠ l → S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 (u l) = aux_sym_4 S.aux_sym_6643 u →
      pp D (S.w d) u k l = S.w d (u k) * S.w d (u l) *
        ((S.w d η * S.w d (u k + u l)) ^ 7 / aux_sym_4 (S.w d) u ^ 2) := by
    intro k l aux_sym_8910 hk hl
    have h := aux_lt_lem_1220 S d (hS2 k l aux_sym_8910 hk hl)
    have hom : S.w d (aux_sym_165 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
      rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
    simp only [pp, map_mul, map_pow, hom, mul_div_assoc]
  have h_step_10305 : ∀ k l, pp D (S.w d) u k l ≤ aux_sym_2 D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  obtain ⟨⟨aux_sym_5336, l1⟩, -, hep⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  change aux_sym_2 D (S.w d) u = pp D (S.w d) u aux_sym_5336 l1 at hep
  have h_step_52572 : aux_sym_5336 ≠ l1 := by
    rintro rfl
    have h0 : pp D (S.w d) u aux_sym_5336 aux_sym_5336 = 0 := by
      simp [pp, aux_sym_165, div_self (aux_sym_8036 aux_sym_5336)]
    rw [hep, h0] at hn
    exact absurd hn (not_lt.mpr zero_le)
  have h_step_29020 : S.aux_sym_6643 (u aux_sym_5336) = aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u l1) = aux_sym_4 S.aux_sym_6643 u := by
    by_contra hc
    have hlt : S.aux_sym_6643 (u aux_sym_5336) < aux_sym_4 S.aux_sym_6643 u ∨ S.aux_sym_6643 (u l1) < aux_sym_4 S.aux_sym_6643 u := by
      rcases not_and_or.mp hc with h | h
      · exact Or.inl (lt_of_le_of_ne (h_step_35814 aux_sym_5336) h)
      · exact Or.inr (lt_of_le_of_ne (h_step_35814 l1) h)
    have h3 := aux_sym_6639 aux_sym_5336 l1 h_step_52572 hlt
    obtain ⟨⟨aux_sym_5555, aux_sym_1247⟩, -, h_step_20981⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
    change aux_sym_2 D S.aux_sym_6643 u = pp D S.aux_sym_6643 u aux_sym_5555 aux_sym_1247 at h_step_20981
    rw [h_step_20981] at h3
    simp only [pp] at h3
    have h4 := aux_lt_lem_1220 S d ((div_lt_div_iff_of_pos_right h_step_12943).mp h3)
    have h5 : pp D (S.w d) u aux_sym_5336 l1 < pp D (S.w d) u aux_sym_5555 aux_sym_1247 := by
      simp only [pp]
      exact (div_lt_div_iff_of_pos_right h_step_7190).mpr h4
    exact absurd (hep ▸ h_step_10305 aux_sym_5555 aux_sym_1247) (not_le.mpr h5)
  have hNN : max (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) *
      ((S.w d η * S.w d (u 0 + u 1)) ^ 7 / aux_sym_4 (S.w d) u ^ 2) ≤ aux_sym_6 D (S.w d) u := by
    unfold aux_sym_6
    by_cases hA : S.aux_sym_6643 (u 0) = aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u 1) = aux_sym_4 S.aux_sym_6643 u
    · by_cases hB : S.aux_sym_6643 (u 2) = aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u 3) = aux_sym_4 S.aux_sym_6643 u
      · rw [hpp 0 1 (by decide) hA.1 hA.2, hpp 2 3 (by decide) hB.1 hB.2, h_step_23490]
        rcases le_total (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) with h | h
        · rw [max_eq_right h]
          exact le_max_right _ _
        · rw [max_eq_left h]
          exact le_max_left _ _
      · have hlt : S.aux_sym_6643 (u 2 * u 3) < S.aux_sym_6643 (u 0 * u 1) := by
          rw [map_mul, map_mul, hA.1, hA.2]
          refine aux_lt_lem_580 (h_step_35814 2) (h_step_35814 3) h_step_53230 ?_
          rcases not_and_or.mp hB with h | h
          · exact Or.inl (lt_of_le_of_ne (h_step_35814 2) h)
          · exact Or.inr (lt_of_le_of_ne (h_step_35814 3) h)
        have h := aux_lt_lem_1220 S d hlt
        rw [map_mul, map_mul] at h
        rw [max_eq_left h.le, hpp 0 1 (by decide) hA.1 hA.2]
        exact le_max_left _ _
    · have hB : S.aux_sym_6643 (u 2) = aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u 3) = aux_sym_4 S.aux_sym_6643 u := by
        rcases not_and_or.mp hA with h | h
        · have h' := lt_of_le_of_ne (h_step_35814 0) h
          exact ⟨aux_sym_11019 _ 2 h_step_29969 h', aux_sym_11019 _ 3 h_step_38937 h'⟩
        · have h' := lt_of_le_of_ne (h_step_35814 1) h
          exact ⟨aux_sym_11019 _ 2 h_step_49911 h', aux_sym_11019 _ 3 h_step_41408 h'⟩
      have hlt : S.aux_sym_6643 (u 0 * u 1) < S.aux_sym_6643 (u 2 * u 3) := by
        rw [map_mul, map_mul, hB.1, hB.2]
        refine aux_lt_lem_580 (h_step_35814 0) (h_step_35814 1) h_step_53230 ?_
        rcases not_and_or.mp hA with h | h
        · exact Or.inl (lt_of_le_of_ne (h_step_35814 0) h)
        · exact Or.inr (lt_of_le_of_ne (h_step_35814 1) h)
      have h := aux_lt_lem_1220 S d hlt
      rw [map_mul, map_mul] at h
      rw [max_eq_right h.le, hpp 2 3 (by decide) hB.1 hB.2, h_step_23490]
      exact le_max_right _ _
  have hcontra : ∀ M, (∀ k l, k ≠ l → S.w d (u k) * S.w d (u l) *
      ((S.w d η * S.w d (u k + u l)) ^ 7 / aux_sym_4 (S.w d) u ^ 2) ≤ M) →
      M ≤ aux_sym_6 D (S.w d) u → False := by
    intro M hM h_step_28705
    have := hM aux_sym_5336 l1 h_step_52572
    rw [← hpp aux_sym_5336 l1 h_step_52572 h_step_29020.1 h_step_29020.2, ← hep] at this
    exact absurd (this.trans h_step_28705) (not_le.mpr hn)
  have tr : ∀ k l, S.w d (u k) ≤ max (S.w d (u k + u l)) (S.w d (u l)) := fun k l =>
    le_of_valuation_lem_204 _ _ _
  have h_step_29344 := tr 0 1
  have t10 : S.w d (u 1) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 0)) := by
    have := tr 1 0; rwa [add_comm (u 1) (u 0)] at this
  have h_step_32452 := tr 0 2
  have h_step_24029 : S.w d (u 2) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 0)) := by
    have := tr 2 0; rwa [add_comm (u 2) (u 0)] at this
  have h_step_53780 := tr 0 3
  have h_step_40590 : S.w d (u 3) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 0)) := by
    have := tr 3 0; rwa [add_comm (u 3) (u 0)] at this
  have h_step_33917 : S.w d (u 2) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 3)) := by
    have := tr 2 3; rwa [h_step_23490] at this
  have h_step_4367 : S.w d (u 3) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 2)) := by
    have := tr 3 2; rwa [add_comm (u 3) (u 2), h_step_23490] at this
  have h_step_6516 : S.w d (u 1) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 3)) := by
    have := tr 1 3; rwa [h_step_28134] at this
  have h_step_10815 : S.w d (u 3) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 1)) := by
    have := tr 3 1; rwa [add_comm (u 3) (u 1), h_step_28134] at this
  have h_step_4600 : S.w d (u 1) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 2)) := by
    have := tr 1 2; rwa [h_step_46467] at this
  have h_step_14198 : S.w d (u 2) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 1)) := by
    have := tr 2 1; rwa [add_comm (u 2) (u 1), h_step_46467] at this
  have h_step_52790 : S.w d (u 0 + u 1) ≤ max (S.w d (u 2)) (S.w d (u 3)) := by
    rw [← h_step_23490]; exact (S.w d).map_add _ _
  have h_step_23208 : S.w d (u 0 + u 2) ≤ max (S.w d (u 1)) (S.w d (u 3)) := by
    rw [← h_step_28134]; exact (S.w d).map_add _ _
  have h_step_53016 : S.w d (u 0 + u 3) ≤ max (S.w d (u 1)) (S.w d (u 2)) := by
    rw [← h_step_46467]; exact (S.w d).map_add _ _
  have aux_sym_4933 : S.w d (u 0 + u 1) ≤ max (S.w d (u 0)) (S.w d (u 1)) := (S.w d).map_add _ _
  have h_step_50245 : S.w d (u 0 + u 2) ≤ max (S.w d (u 0)) (S.w d (u 2)) := (S.w d).map_add _ _
  have h_step_41911 : S.w d (u 0 + u 3) ≤ max (S.w d (u 0)) (S.w d (u 3)) := (S.w d).map_add _ _
  have h_step_53387 : ∀ k, S.w d (u 0 + u k) ≤ aux_sym_4 (S.w d) u := fun k =>
    ((S.w d).map_add _ _).trans (max_le (hle 0) (hle k))
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have ht : ∀ k, k ≠ 0 → S.w d (2 * u 0) < S.w d (u 0 + u k) := by
    intro k hk
    apply aux_lt_lem_1220 S d
    rw [map_mul, hS1 k hk]
    exact (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr
      ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 0))) h2).trans_le (h_step_35814 0)
  have m1 : S.w d (u 0 + u 1) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 1 = 2 * u 0 - (u 0 + u 2) - (u 0 + u 3) by linear_combination hsum]
    exact le_of_valuation_lem_379 _ _ _ _
  have aux_sym_1112 : S.w d (u 0 + u 2) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 2 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 3) by linear_combination hsum]
    exact le_of_valuation_lem_379 _ _ _ _
  have aux_sym_9946 : S.w d (u 0 + u 3) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 2))) := by
    rw [show u 0 + u 3 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 2) by linear_combination hsum]
    exact le_of_valuation_lem_379 _ _ _ _
  have h_step_55853 : S.w d (u 1) ≤ S.w d (u 0 + u 1) ∨ S.w d (u 3) ≤ S.w d (u 0 + u 1) := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  have hA1 := aux_lt_lem_106 (hle 0) hex h_step_29344 t10 h_step_24029 h_step_53780 h_step_40590 h_step_55853
  have h_step_12198 : S.w d (u 0 + u 2) < aux_sym_4 (S.w d) u → S.w d (u 0 + u 1) = aux_sym_4 (S.w d) u →
      S.w d (u 0 + u 3) = aux_sym_4 (S.w d) u → False := by
    intro hz h1 h3
    have hex' : S.w d (u 0) = aux_sym_4 (S.w d) u ∨ S.w d (u 1) = aux_sym_4 (S.w d) u ∨
        S.w d (u 3) = aux_sym_4 (S.w d) u ∨ S.w d (u 2) = aux_sym_4 (S.w d) u := by
      rcases hex with h | h | h | h <;> simp [h]
    have aux_sym_843 := aux_le_lem_4005 (e := S.w d η) h_step_2910 he (hX 2 (by decide)) (hle 0) (hle 1)
      (hle 3) (hle 2) hex' hz h_step_32452 h_step_24029 h_step_6516 h_step_10815 h_step_23208 h_step_50245
    rw [mul_comm (S.w d (u 3)) (S.w d (u 2))] at aux_sym_843
    refine hcontra _ (le_of_valuation_lem_134 (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / aux_sym_4 (S.w d) u ^ 2) _ ?_ ?_ aux_sym_843.2.2.1 aux_sym_843.2.2.2 ?_ ?_) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h3]; exact aux_sym_843.1
    · simp only [h3]; exact aux_sym_843.2.1
    · rw [h1] at hNN; exact hNN
  have h_step_52706 : S.w d (u 0 + u 3) < aux_sym_4 (S.w d) u → S.w d (u 0 + u 1) = aux_sym_4 (S.w d) u →
      S.w d (u 0 + u 2) = aux_sym_4 (S.w d) u → False := by
    intro hz h1 h2'
    have aux_sym_843 := aux_le_lem_4005 (e := S.w d η) h_step_2910 he (hX 3 (by decide)) (hle 0) (hle 1)
      (hle 2) (hle 3) hex hz h_step_53780 h_step_40590 h_step_4600 h_step_14198 h_step_53016 h_step_41911
    refine hcontra _ (le_of_valuation_lem_134 (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / aux_sym_4 (S.w d) u ^ 2) _ ?_ ?_ ?_ ?_ aux_sym_843.2.2.1 aux_sym_843.2.2.2) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h2']; exact aux_sym_843.1
    · simp only [h2']; exact aux_sym_843.2.1
    · rw [h1] at hNN; exact hNN
  have hX2 : S.w d (u 0 + u 2) = aux_sym_4 (S.w d) u := by
    by_contra h_step_21213
    have h_step_39173 := lt_of_le_of_ne (h_step_53387 2) h_step_21213
    have hX1 : S.w d (u 0 + u 1) = aux_sym_4 (S.w d) u := by
      by_contra h_step_4934
      have h_step_14482 := lt_of_le_of_ne (h_step_53387 1) h_step_4934
      have h_step_15635 : S.w d (u 0 + u 3) < aux_sym_4 (S.w d) u := by
        refine lt_of_le_of_ne (h_step_53387 3) fun h3 => ?_
        have := aux_sym_9946.trans_lt (max_lt ((ht 1 (by decide)).trans h_step_14482) (max_lt h_step_14482 h_step_39173))
        exact absurd h3 this.ne
      exact hA1 ⟨h_step_14482, h_step_39173, h_step_15635⟩
    have h_step_31342 : S.w d (u 0 + u 3) = aux_sym_4 (S.w d) u := by
      by_contra h_step_35379
      have h_step_15635 := lt_of_le_of_ne (h_step_53387 3) h_step_35379
      have := m1.trans_lt (max_lt ((ht 2 (by decide)).trans h_step_39173) (max_lt h_step_39173 h_step_15635))
      exact absurd hX1 this.ne
    exact h_step_12198 h_step_39173 hX1 h_step_31342
  have h_step_31342 : S.w d (u 0 + u 3) = aux_sym_4 (S.w d) u := by
    by_contra h_step_35379
    have h_step_15635 := lt_of_le_of_ne (h_step_53387 3) h_step_35379
    have hX1 : S.w d (u 0 + u 1) = aux_sym_4 (S.w d) u := by
      by_contra h_step_4934
      have h_step_14482 := lt_of_le_of_ne (h_step_53387 1) h_step_4934
      have := aux_sym_1112.trans_lt (max_lt ((ht 1 (by decide)).trans h_step_14482) (max_lt h_step_14482 h_step_15635))
      exact absurd hX2 this.ne
    exact h_step_52706 h_step_15635 hX1 hX2
  have aux_sym_2752 : min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) ≤
      S.w d (u 0 + u 1) := by
    rcases h_step_55853 with h | h
    · exact min_le_of_left_le (max_le (h_step_29344.trans (max_le le_rfl h)) h)
    · exact min_le_of_right_le (max_le (h_step_33917.trans (max_le le_rfl h)) h)
  have h_step_30013 : ∀ k l, k ≠ l → S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 (u l) = aux_sym_4 S.aux_sym_6643 u →
      S.w d (u k + u l) = aux_sym_4 (S.w d) u → S.w d (u k) = aux_sym_4 (S.w d) u →
      S.w d (u 0 + u 1) ≤ S.w d (u l) →
      S.w d η ^ 7 * aux_sym_4 (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ aux_sym_2 D (S.w d) u := by
    intro k l aux_sym_8910 hk hl hs h_step_47642 h_step_9377
    calc S.w d η ^ 7 * aux_sym_4 (S.w d) u ^ 6 * S.w d (u 0 + u 1)
        ≤ S.w d η ^ 7 * aux_sym_4 (S.w d) u ^ 6 * S.w d (u l) := mul_le_mul_right h_step_9377 _
      _ = S.w d (u k) * S.w d (u l) *
          ((S.w d η * S.w d (u k + u l)) ^ 7 / aux_sym_4 (S.w d) u ^ 2) := by
        rw [hs, h_step_47642, ← mul_div_assoc]
        exact (aux_eq_lem_16392 h_step_2910 (hai l) he).symm
      _ = pp D (S.w d) u k l := (hpp k l aux_sym_8910 hk hl).symm
      _ ≤ aux_sym_2 D (S.w d) u := h_step_10305 k l
  have aux_sym_10327 : S.w d (u 1 + u 0) = S.w d (u 0 + u 1) := by rw [add_comm (u 1) (u 0)]
  have aux_sym_7247 : S.w d (u 2 + u 0) = S.w d (u 0 + u 2) := by rw [add_comm (u 2) (u 0)]
  have h_step_13922 : S.w d (u 3 + u 0) = S.w d (u 0 + u 3) := by rw [add_comm (u 3) (u 0)]
  have aux_sym_2964 : S.w d (u 2 + u 1) = S.w d (u 0 + u 3) := by rw [add_comm (u 2) (u 1), h_step_46467]
  have h_step_32287 : S.w d (u 3 + u 1) = S.w d (u 0 + u 2) := by rw [add_comm (u 3) (u 1), h_step_28134]
  have aux_sym_2909 : S.w d η ^ 7 * aux_sym_4 (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ aux_sym_2 D (S.w d) u := by
    rcases hex with h | h | h | h
    · rcases le_max_iff.mp h_step_52790 with h' | h'
      · exact h_step_30013 0 2 (by decide) (h_step_39839 0 h) (h_step_651 _ 2 aux_sym_5877 h') hX2 h h'
      · exact h_step_30013 0 3 (by decide) (h_step_39839 0 h) (h_step_651 _ 3 aux_sym_5877 h') h_step_31342 h h'
    · rcases le_max_iff.mp h_step_52790 with h' | h'
      · exact h_step_30013 1 2 (by decide) (h_step_39839 1 h) (h_step_651 _ 2 aux_sym_5877 h') (h_step_46467.trans h_step_31342) h h'
      · exact h_step_30013 1 3 (by decide) (h_step_39839 1 h) (h_step_651 _ 3 aux_sym_5877 h') (h_step_28134.trans hX2) h h'
    · rcases le_max_iff.mp aux_sym_4933 with h' | h'
      · exact h_step_30013 2 0 (by decide) (h_step_39839 2 h) (h_step_651 _ 0 aux_sym_5877 h') (aux_sym_7247.trans hX2) h h'
      · exact h_step_30013 2 1 (by decide) (h_step_39839 2 h) (h_step_651 _ 1 aux_sym_5877 h') (aux_sym_2964.trans h_step_31342) h h'
    · rcases le_max_iff.mp aux_sym_4933 with h' | h'
      · exact h_step_30013 3 0 (by decide) (h_step_39839 3 h) (h_step_651 _ 0 aux_sym_5877 h') (h_step_13922.trans h_step_31342) h h'
      · exact h_step_30013 3 1 (by decide) (h_step_39839 3 h) (h_step_651 _ 1 aux_sym_5877 h') (h_step_32287.trans hX2) h h'
  have h_step_28076 := hX 1 (by decide)
  have h_step_26037 : 0 < aux_sym_43 (S.w d) u := by
    unfold aux_sym_43
    refine div_pos (lt_min ?_ ?_) (pos_iff_ne_zero.mpr h_step_2910)
    · exact (pos_iff_ne_zero.mpr (hai 0)).trans_le (le_max_left _ _)
    · exact (pos_iff_ne_zero.mpr (hai 2)).trans_le (le_max_left _ _)
  have aux_sym_9897 : aux_sym_43 (S.w d) u ≤ S.w d (u 0 + u 1) / aux_sym_4 (S.w d) u := by
    unfold aux_sym_43
    exact div_le_div₀ zero_le aux_sym_2752 (pos_iff_ne_zero.mpr h_step_2910) le_rfl
  have hV : V (S.w d) u η =
      (S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * aux_sym_4 (S.w d) u ^ 10) ^ 7 := by
    unfold V
    rw [hX2, h_step_31342, max_self, max_eq_right (h_step_53387 1)]
    exact aux_eq_lem_4075 h_step_2910 h_step_28076 he
  have aux_sym_5944 : S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * aux_sym_4 (S.w d) u ^ 10 ≤
      (S.w d (u 0 + u 1) / aux_sym_4 (S.w d) u) ^ 7 * aux_sym_2 D (S.w d) u ^ 2 / aux_sym_43 (S.w d) u ^ 5 := by
    rw [← aux_eq_lem_11356 h_step_2910 h_step_28076 he]
    exact div_le_div₀ zero_le (mul_le_mul_right (pow_le_pow_left' aux_sym_2909 2) _)
      (pow_pos h_step_26037 5) (pow_le_pow_left' aux_sym_9897 5)
  unfold aux_sym_5278
  refine le_max_of_le_left (le_max_of_le_right ?_)
  rw [hV]
  exact pow_le_pow_left' aux_sym_5944 7

theorem aux_lt_lem_557 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a * c < b * c :=
  lt_of_not_ge fun h' => h.not_ge (by simpa [mul_inv_cancel_right₀ hc] using mul_le_mul_left h' c⁻¹)

theorem aux_lt_lem_722 {a b c d : Γ} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) : a * c < b * d :=
  (mul_le_mul_right h2 a).trans_lt (aux_lt_lem_557 hd h1)

theorem aux_lt_lem_1081 {a b c : Γ} (h : a * c < b * c) : a < b :=
  lt_of_not_ge fun h' => h.not_ge (mul_le_mul_left h' c)

theorem aux_eq_lem_7991 {a b c : Γ} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  simpa [mul_inv_cancel_right₀ hc] using congrArg (· * c⁻¹) h

theorem le_of_derivation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.aux_sym_6643 a ≤ S.aux_sym_6643 b := by
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hlg : aux_sym_6360 (S.w d a) ≤ aux_sym_6360 (S.w d b) := by
    rcases (aux_sym_85 (by simpa using ha) (by simpa using hb)).mp h with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  rw [S.size, S.size] at hlg
  rw [aux_sym_85 (by simpa using ha) (by simpa using hb), S.aux_sym_4058, S.aux_sym_4058]
  rcases hlg.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

theorem eq_of_valuation_derivation_lem_32 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_9970 D u) (aux_sym_6643 W : Valuation F Γ)
    (hdn : ∀ a b, W a ≤ W b → aux_sym_6643 a ≤ aux_sym_6643 b) (η : F) (hS : AuxNs38 D aux_sym_6643 u η)
    (h1 : W (u 0 + u 1) < W (u 1)) (h3 : W (u 0 + u 1) < W (u 3)) :
    (∀ k, aux_sym_6643 (u k) = aux_sym_4 aux_sym_6643 u) ∧ W (u 0) = W (u 1) ∧ W (u 2) = W (u 3) := by
  have hle : ∀ k, aux_sym_6643 (u k) ≤ aux_sym_4 aux_sym_6643 u := fun k =>
    Finset.le_sup (f := fun i => aux_sym_6643 (u i)) (Finset.mem_univ k)
  have hs1 : aux_sym_6643 (u 0 + u 1) = aux_sym_4 aux_sym_6643 u := hS.1 1 (by decide)
  have e0 : W (u 0) = W (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : W (u 2) = W (u 3) := by
    have hsum := hu.eq
    simp only [Fin.sum_univ_four] at hsum
    have : u 2 = -((u 0 + u 1) + u 3) := by linear_combination hsum
    rw [this, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ h3]
  have f1 : aux_sym_6643 (u 1) = aux_sym_4 aux_sym_6643 u := le_antisymm (hle 1) (by rw [← hs1]; exact hdn _ _ h1.le)
  have aux_sym_2616 : aux_sym_6643 (u 3) = aux_sym_4 aux_sym_6643 u := le_antisymm (hle 3) (by rw [← hs1]; exact hdn _ _ h3.le)
  have aux_sym_1305 : aux_sym_6643 (u 0) = aux_sym_4 aux_sym_6643 u := by
    rw [← f1]; exact le_antisymm (hdn _ _ e0.le) (hdn _ _ e0.ge)
  have f2 : aux_sym_6643 (u 2) = aux_sym_4 aux_sym_6643 u := by
    rw [← aux_sym_2616]; exact le_antisymm (hdn _ _ e2.le) (hdn _ _ e2.ge)
  refine ⟨fun k => ?_, e0, e2⟩
  match k with
  | 0 => exact aux_sym_1305
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact aux_sym_2616

theorem lt_of_valuation_lem_2 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} {L : Γ}
    (hx : v x < L) (hy : v y < L) : v (x - y) < L := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem aux_le_lem_4308 {a c : Γ} (hc : c ≠ 0) (h : a ≤ c) : a / c ≤ 1 := by
  rw [div_eq_mul_inv]
  calc a * c⁻¹ ≤ c * c⁻¹ := mul_le_mul_left h _
    _ = 1 := mul_inv_cancel₀ hc

theorem aux_le_lem_9411 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b :=
  le_of_not_gt fun h' => h.not_gt (aux_lt_lem_557 hc h')

theorem aux_lt_lem_390 {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  rw [sq, sq]
  exact aux_lt_lem_722 h h.le (zero_le.trans_lt h).ne'

theorem le_of_valuation_lem_457 {F : Type} [Field F] (aux_sym_6643 W : Valuation F Γ) (a b : F) {L : Γ}
    (ha : aux_sym_6643 a ≤ L) (hb : aux_sym_6643 b ≤ L) : ∃ z, W z = max (W a) (W b) ∧ aux_sym_6643 z ≤ L := by
  rcases le_total (W a) (W b) with h | h
  · exact ⟨b, (max_eq_right h).symm, hb⟩
  · exact ⟨a, (max_eq_left h).symm, ha⟩

theorem eq_of_derivation_lem_423 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem lt_of_valuation_lem_124 {F : Type} [Field F] (aux_sym_6643 : Valuation F Γ) (h2 : aux_sym_6643 2 < 1) {a : F}
    {L : Γ} (hL : L ≠ 0) (ha : aux_sym_6643 a ≤ aux_sym_6643 2 * L) : aux_sym_6643 a < L :=
  ha.trans_lt (by simpa using aux_lt_lem_557 hL h2)

theorem lt_of_valuation_lem_120 {F : Type} [Field F] (W : Valuation F Γ) {X Y c P Q z : F}
    (hX : X * z = c * P) (hY : Y * z = c * Q) (hc : c ≠ 0) (h : W P < W Q) : W X < W Y := by
  refine aux_lt_lem_1081 (c := W z) ?_
  rw [← map_mul, ← map_mul, hX, hY, map_mul, map_mul, mul_comm (W c), mul_comm (W c)]
  exact aux_lt_lem_557 (by simpa using hc) h

theorem lt_of_valuation_derivation_lem_78 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (W : Valuation F Γ) (η : F)
    (aux_sym_8036 : ∀ k, u k ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hom : ∀ k l, k ≠ l → W (aux_sym_165 D (u k / u l)) = W η * W (u k + u l))
    (aux_sym_6589 : ∀ k, W (u k) = W (u 1)) (h2u : W (2 * u 0) < W (u 0 + u 1))
    (hn : aux_sym_6 D W u < aux_sym_2 D W u) : W (u 0 + u 1) < W (u 1 + u 3) := by
  by_contra hc
  rw [not_lt] at hc
  have h_step_49251 : W (u 0 + u 3) ≤ W (u 0 + u 1) := by
    have e : u 0 + u 3 = 2 * u 0 - (u 0 + u 1) + (u 1 + u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le h2u.le le_rfl)) hc)
  have h_step_16059 : ∀ i j : Fin 4, i ≠ j → W (u i + u j) ≤ W (u 0 + u 1) := by
    intro i j hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 1, 1 => exact absurd rfl hij
    | 2, 2 => exact absurd rfl hij
    | 3, 3 => exact absurd rfl hij
    | 0, 1 => exact le_rfl
    | 1, 0 => rw [add_comm]
    | 2, 3 =>
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 3, 2 =>
      rw [show u 3 + u 2 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 0, 2 =>
      rw [show u 0 + u 2 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 2, 0 =>
      rw [show u 2 + u 0 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 1, 3 => exact hc
    | 3, 1 => rw [add_comm]; exact hc
    | 0, 3 => exact h_step_49251
    | 3, 0 => rw [add_comm]; exact h_step_49251
    | 1, 2 =>
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact h_step_49251
    | 2, 1 =>
      rw [show u 2 + u 1 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact h_step_49251
  have h_step_736 : ∀ i j : Fin 4, W (aux_sym_165 D (u i / u j)) ≤ W η * W (u 0 + u 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (aux_sym_8036 i)]
      simp [aux_sym_165]
    · rw [hom i j hij]
      exact mul_le_mul_right (h_step_16059 i j hij) _
  have hpp : ∀ i j, pp D W u i j ≤ pp D W u 0 1 := by
    intro i j
    unfold pp
    rw [div_eq_mul_inv _ (aux_sym_4 W u ^ 2), div_eq_mul_inv _ (aux_sym_4 W u ^ 2)]
    refine mul_le_mul_left ?_ _
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, aux_sym_6589 i, aux_sym_6589 j, aux_sym_6589 0,
      hom 0 1 (by decide)]
    exact mul_le_mul_right (pow_le_pow_left' (h_step_736 i j) 7) _
  have hle : aux_sym_2 D W u ≤ aux_sym_6 D W u :=
    (Finset.sup_le fun c _ => hpp c.1 c.2).trans (le_max_left _ _)
  exact absurd hn (not_lt.mpr hle)

theorem le_of_valuation_derivation_lem_252 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_9970 D u) (aux_sym_6643 W : Valuation F Γ) (δ q : F → F) (η : F)
    (aux_sym_10764 : ∀ a b, aux_sym_6643 a < aux_sym_6643 b → W a < W b) (hdn : ∀ a b, W a ≤ W b → aux_sym_6643 a ≤ aux_sym_6643 b)
    (h2 : aux_sym_6643 2 < 1) (h_step_41701 : (2 : F) ≠ 0) (hS : AuxNs38 D aux_sym_6643 u η)
    (h_step_27684 : ∀ k, aux_sym_6643 (u k) = aux_sym_4 aux_sym_6643 u) (e0 : W (u 0) = W (u 1)) (e2 : W (u 2) = W (u 3))
    (hN : aux_sym_7087 D W u) (hH : aux_sym_6643 (aux_sym_260 D δ q u) < aux_sym_6643 (η * u 0) ^ 2)
    (hA : aux_sym_49 2 W δ) (hq : ∀ g, W (q g) ≤ W g ^ 2)
    (h_step_25479 : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      W (aux_sym_198 D δ q (g * g') h - aux_sym_198 D δ q g h - aux_sym_198 D δ q g' h) ≤
        W 2 * max (size D W δ g h) (size D W δ g' h) ^ 2 ∧
      W (aux_sym_198 D δ q (-1) h - aux_sym_165 D h ^ 2) ≤ W 2 * W (aux_sym_165 D h) ^ 2 ∧
      W (aux_sym_198 D δ q h h - aux_sym_165 D h ^ 2) ≤ W 2 * W (aux_sym_165 D h) ^ 2 ∧ (W h ≤ 1 → W (1 + h) = 1 →
        W ((1 + h) ^ 2 * aux_sym_198 D δ q g (1 + h) - h ^ 2 * aux_sym_198 D δ q g h -
          h * aux_sym_165 D g * (aux_sym_165 D h - aux_sym_165 D g)) ≤
        W 2 * max (W (aux_sym_4775 D δ g (1 + h))) (W (aux_sym_165 D g)) * W (aux_sym_165 D g))) :
    W (η ^ 2 * (u 0 + u 1)) * min (W (u 0 + u 2)) (W (u 0 + u 3)) ≤
      W (aux_sym_8883 D δ u) ^ 2 * W (u 1 * u 3) := by
  have aux_sym_8036 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hs1 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := aux_sym_8036 0
  have hu1 := aux_sym_8036 1
  have hu2 := aux_sym_8036 2
  have hu3 := aux_sym_8036 3
  have aux_sym_1930 : aux_sym_4 aux_sym_6643 u ≠ 0 := by rw [← h_step_27684 0]; simpa using hu0
  have h_step_6199 : aux_sym_6643 (u 0 + u 1) = aux_sym_4 aux_sym_6643 u := hS.1 1 (by decide)
  have h_step_53273 : aux_sym_6643 (u 0 + u 2) = aux_sym_4 aux_sym_6643 u := hS.1 2 (by decide)
  have h_step_50178 : aux_sym_6643 (u 1 + u 3) = aux_sym_4 aux_sym_6643 u := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg, h_step_53273]
  have h_step_52906 : aux_sym_6643 (u 2 + u 3) = aux_sym_4 aux_sym_6643 u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg, h_step_6199]
  have h_step_45126 : ∀ k l, k ≠ l → aux_sym_6643 (aux_sym_165 D (u k / u l) - η * (u k + u l)) < aux_sym_6643 (η * (u k + u l)) :=
    fun k l aux_sym_8910 => hS.2.1 k l aux_sym_8910 (h_step_27684 k) (h_step_27684 l)
  have hη : η ≠ 0 := by
    intro h
    have := h_step_45126 0 1 (by decide)
    rw [h, zero_mul, map_zero] at this
    exact absurd this (not_lt.mpr zero_le)
  have aux_sym_9403 : aux_sym_6643 η * aux_sym_4 aux_sym_6643 u ≠ 0 := mul_ne_zero (by simpa using hη) aux_sym_1930
  have hom : ∀ k l, k ≠ l → W (aux_sym_165 D (u k / u l)) = W η * W (u k + u l) := fun k l aux_sym_8910 => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (aux_sym_10764 _ _ (h_step_45126 k l aux_sym_8910))
  have aux_sym_5019 : ∀ k l, k ≠ l → aux_sym_6643 (aux_sym_165 D (u k / u l)) = aux_sym_6643 η * aux_sym_6643 (u k + u l) := fun k l aux_sym_8910 => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (h_step_45126 k l aux_sym_8910)
  obtain ⟨U, hU⟩ : ∃ U, U = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  have h_step_23455 : U ≠ 0 := by rw [hU]; exact div_ne_zero hu1 hu3
  have aux_sym_989 : b ≠ 0 := by rw [hb]; exact div_ne_zero hs1 hu3
  have hB : 1 + b = -u 2 / u 3 := by
    rw [hb]; field_simp; linear_combination hsum
  have hB0 : 1 + b ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have aux_sym_5638 : aux_sym_165 D (1 + b) = aux_sym_165 D (u 2 / u 3) := by rw [hB, neg_div, eq_of_derivation_lem_423]
  have h_step_46571 : D b = -D (u 2 / u 3) := by
    have : b = -(u 2 / u 3) - 1 := by linear_combination hB
    rw [this, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_step_31561 : aux_sym_165 D b = -(aux_sym_165 D (u 2 / u 3)) * u 2 / (u 0 + u 1) := by
    unfold aux_sym_165
    rw [h_step_46571, hb]
    field_simp
    try ring
  have h_step_28134 : aux_sym_6643 (aux_sym_165 D U - η * (u 1 + u 3)) < aux_sym_6643 η * aux_sym_4 aux_sym_6643 u := by
    have := h_step_45126 1 3 (by decide); rwa [map_mul, h_step_50178, ← hU] at this
  have h_step_23490 : aux_sym_6643 (aux_sym_165 D (u 2 / u 3) - η * (u 2 + u 3)) < aux_sym_6643 η * aux_sym_4 aux_sym_6643 u := by
    have := h_step_45126 2 3 (by decide); rwa [map_mul, h_step_52906] at this
  have h_step_23460 : aux_sym_165 D b - η * u 2 =
      -(aux_sym_165 D (u 2 / u 3) - η * (u 2 + u 3)) * u 2 / (u 0 + u 1) := by
    rw [h_step_31561, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum]
    field_simp
    ring
  have aux_sym_8738 : aux_sym_6643 (aux_sym_165 D b - η * u 2) < aux_sym_6643 η * aux_sym_4 aux_sym_6643 u := by
    rw [h_step_23460, map_div₀, map_mul, Valuation.map_neg, h_step_27684 2, h_step_6199, mul_div_cancel_right₀ _ aux_sym_1930]
    exact h_step_23490
  have h_step_9425 : aux_sym_6643 (aux_sym_165 D b - aux_sym_165 D U - η * u 0) < aux_sym_6643 η * aux_sym_4 aux_sym_6643 u := by
    have e : aux_sym_165 D b - aux_sym_165 D U - η * u 0 =
        (aux_sym_165 D b - η * u 2) - (aux_sym_165 D U - η * (u 1 + u 3)) + 2 * (η * u 2) := by
      linear_combination (-η) * hsum
    rw [e]
    refine Valuation.map_add_lt _ (lt_of_valuation_lem_2 _ aux_sym_8738 h_step_28134) ?_
    apply lt_of_valuation_lem_124 aux_sym_6643 h2 aux_sym_9403
    rw [map_mul, map_mul, h_step_27684 2]
  have h_step_20109 : aux_sym_6643 (aux_sym_165 D U) = aux_sym_6643 η * aux_sym_4 aux_sym_6643 u := by rw [hU, aux_sym_5019 1 3 (by decide), h_step_50178]
  have h_step_5255 : aux_sym_6643 (aux_sym_165 D (1 + b)) = aux_sym_6643 η * aux_sym_4 aux_sym_6643 u := by
    rw [aux_sym_5638, aux_sym_5019 2 3 (by decide), h_step_52906]
  have h_step_4362 : W (aux_sym_165 D U) = W η * W (u 1 + u 3) := by rw [hU]; exact hom 1 3 (by decide)
  have h_step_44295 : W (aux_sym_165 D (1 + b)) = W η * W (u 0 + u 1) := by
    rw [aux_sym_5638, hom 2 3 (by decide), show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum,
      Valuation.map_neg]
  have h_step_22170 : W (aux_sym_165 D b) = W (η * u 3) := by
    have : W (aux_sym_165 D b) = W (η * u 2) :=
      Valuation.map_eq_of_sub_lt _ (aux_sym_10764 _ _ (by rwa [map_mul, h_step_27684 2]))
    rw [this, map_mul, map_mul, e2]
  have aux_sym_6474 : W (aux_sym_165 D b - aux_sym_165 D U) = W (η * u 0) :=
    Valuation.map_eq_of_sub_lt _ (aux_sym_10764 _ _ (by rwa [map_mul, h_step_27684 0]))
  have aux_sym_9159 : W (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, e2, div_self (by simpa using hu3)]
  have h_step_36791 : W b ≤ 1 := by
    rw [hb, map_div₀]; exact aux_le_lem_4308 (by simpa using hu3) hN.2.2.le
  have h_step_27105 : aux_sym_6643 (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, h_step_27684 2, h_step_27684 3, div_self aux_sym_1930]
  have h_step_20987 : aux_sym_6643 b = 1 := by rw [hb, map_div₀, h_step_6199, h_step_27684 3, div_self aux_sym_1930]
  have h2u : W (2 * u 0) < W (u 0 + u 1) :=
    aux_sym_10764 _ _ (by rw [h_step_6199]; exact lt_of_valuation_lem_124 aux_sym_6643 h2 aux_sym_1930 (by rw [map_mul, h_step_27684 0]))
  have hK : W (u 0 + u 1) * W (u 3) < W (u 1 + u 3) * W (u 0) := by
    rw [e0]
    rcases lt_trichotomy (W (u 1)) (W (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h, mul_comm (W (u 3))]
      exact aux_lt_lem_557 (by simpa using hu3) hN.2.1
    · have aux_sym_6589 : ∀ k, W (u k) = W (u 1) := by
        intro k
        match k with
        | 0 => exact e0
        | 1 => rfl
        | 2 => rw [e2, h]
        | 3 => rw [h]
      have hz := lt_of_valuation_derivation_lem_78 D u W η aux_sym_8036 hsum hom aux_sym_6589 h2u hN.1
      rw [← h]
      exact aux_lt_lem_557 (by simpa using hu1) hz
    · rw [Valuation.map_add_eq_of_lt_left _ h]
      exact aux_lt_lem_722 hN.2.1 h.le (by simpa using hu1)
  have hK2 : W (u 0 + u 1) * W (u 1 + u 3) < W (u 3) * W (u 0) := by
    rw [e0]
    rcases le_total (W (u 1)) (W (u 3)) with h | h
    · have aux_sym_393 : W (u 1 + u 3) ≤ W (u 3) := (Valuation.map_add _ _ _).trans (max_le h le_rfl)
      rw [mul_comm (W (u 3))]
      exact aux_lt_lem_722 hN.2.1 aux_sym_393 (by simpa using hu3)
    · have aux_sym_799 : W (u 1 + u 3) ≤ W (u 1) := (Valuation.map_add _ _ _).trans (max_le le_rfl h)
      exact aux_lt_lem_722 hN.2.2 aux_sym_799 (by simpa using hu1)
  have h_step_2971 : W (u 0 + u 1) < W (u 0) := by rw [e0]; exact hN.2.1
  obtain ⟨M', hM'⟩ : ∃ M', M' = b * (η * (u 1 + u 3)) * (η * u 0) := ⟨_, rfl⟩
  have h_step_46144 : W (b * aux_sym_165 D U * (aux_sym_165 D b - aux_sym_165 D U)) = W M' := by
    rw [hM']; simp only [map_mul, h_step_4362, aux_sym_6474]
  have h_step_11424 : aux_sym_6643 M' = (aux_sym_6643 η * aux_sym_4 aux_sym_6643 u) ^ 2 := by
    rw [hM']; simp only [map_mul, h_step_20987, h_step_50178, h_step_27684 0, one_mul, sq]
  have h_step_54280 : M' * u 3 = η ^ 2 * (u 0 + u 1) * ((u 1 + u 3) * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have h_step_8922 : M' * u 3 ^ 2 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * (u 3 * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have h_step_52381 : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * u 0 := by
    rw [h_step_54280]; ring
  have hc1 : η ^ 2 * (u 0 + u 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hη) hs1
  have aux_sym_514 : η ^ 2 * (u 0 + u 1) * (u 1 + u 3) ≠ 0 := mul_ne_zero hc1 (hu.off 1 3 (by decide))
  have hqW : ∀ g, g ≠ 0 → W (q g / g ^ 2) ≤ 1 := fun g hg => by
    rw [map_div₀, map_pow]; exact aux_le_lem_4308 (pow_ne_zero 2 (by simpa using hg)) (hq g)
  have hqd0 : ∀ g y, g ≠ 0 → aux_sym_6643 (q g / g ^ 2 * y) ≤ aux_sym_6643 y := fun g y hg => by
    rw [map_mul]
    have h1 : aux_sym_6643 (q g) ≤ aux_sym_6643 (g ^ 2) := hdn _ _ (by rw [map_pow]; exact hq g)
    have h3 : aux_sym_6643 (q g / g ^ 2) ≤ 1 := by
      rw [map_div₀]; exact aux_le_lem_4308 (by simpa using pow_ne_zero 2 hg) h1
    exact (mul_le_mul_left h3 _).trans_eq (one_mul _)
  have aux_sym_1183 : W ((1 + b) ^ 2 * aux_sym_165 D (1 + b) ^ 2) < W M' := by
    have e : W ((1 + b) ^ 2 * aux_sym_165 D (1 + b) ^ 2) = W ((η * (u 0 + u 1)) ^ 2) := by
      simp only [map_mul, map_pow, aux_sym_9159, h_step_44295, one_pow, one_mul]
    rw [e]
    refine lt_of_valuation_lem_120 W (z := u 3) (P := (u 0 + u 1) * u 3) (Q := (u 1 + u 3) * u 0)
      (by ring) h_step_54280 hc1 ?_
    rw [map_mul, map_mul]; exact hK
  have aux_sym_9099 : W (b ^ 2 * (q U / U ^ 2 * aux_sym_165 D b ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q U / U ^ 2 * aux_sym_165 D b ^ 2)) ≤ W (b ^ 2 * (η * u 3) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q U / U ^ 2), map_pow W (aux_sym_165 D b), h_step_22170,
        map_mul W (b ^ 2), map_pow W (η * u 3)]
      exact mul_le_mul_right ((mul_le_mul_left (hqW U h_step_23455) _).trans_eq (one_mul _)) _
    refine e.trans_lt (lt_of_valuation_lem_120 W (z := u 3) (P := (u 0 + u 1) * u 3)
      (Q := (u 1 + u 3) * u 0) ?_ h_step_54280 hc1 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK
  have aux_sym_5021 : W (b ^ 2 * (q b / b ^ 2 * aux_sym_165 D U ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q b / b ^ 2 * aux_sym_165 D U ^ 2)) ≤ W (b ^ 2 * (η * (u 1 + u 3)) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q b / b ^ 2), map_pow W (aux_sym_165 D U), h_step_4362,
        map_mul W (b ^ 2), map_pow W (η * (u 1 + u 3)), map_mul W η]
      exact mul_le_mul_right ((mul_le_mul_left (hqW b aux_sym_989) _).trans_eq (one_mul _)) _
    refine e.trans_lt (lt_of_valuation_lem_120 W (z := u 3 ^ 2) (P := (u 0 + u 1) * (u 1 + u 3))
      (Q := u 3 * u 0) ?_ h_step_8922 aux_sym_514 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK2
  have aux_sym_7725 : W (b ^ 2 * (aux_sym_165 D U * aux_sym_165 D b)) < W M' := by
    have e : W (b ^ 2 * (aux_sym_165 D U * aux_sym_165 D b)) = W (b ^ 2 * ((η * (u 1 + u 3)) * (η * u 3))) := by
      rw [map_mul W (b ^ 2), map_mul W (aux_sym_165 D U), h_step_4362, h_step_22170, ← map_mul W η (u 1 + u 3),
        ← map_mul W (η * (u 1 + u 3)) (η * u 3), ← map_mul W (b ^ 2)]
    rw [e]
    refine lt_of_valuation_lem_120 W (z := u 3) (P := u 0 + u 1) (Q := u 0) ?_ h_step_52381 aux_sym_514 h_step_2971
    rw [hb]; field_simp; try ring
  have h_step_47210 : aux_sym_260 D δ q u = aux_sym_198 D δ q (-1 * U) (1 + b) := by
    unfold aux_sym_260; rw [hB, hU, neg_one_mul, neg_div, neg_div]
  obtain ⟨aux_sym_10280, h_step_29419⟩ : ∃ E, E = aux_sym_198 D δ q (-1 * U) (1 + b) - aux_sym_198 D δ q (-1) (1 + b) -
      aux_sym_198 D δ q U (1 + b) := ⟨_, rfl⟩
  obtain ⟨E2, h_step_52028⟩ : ∃ E, E = aux_sym_198 D δ q (-1) (1 + b) - aux_sym_165 D (1 + b) ^ 2 := ⟨_, rfl⟩
  obtain ⟨aux_sym_6929, h_step_28747⟩ : ∃ E, E = (1 + b) ^ 2 * aux_sym_198 D δ q U (1 + b) - b ^ 2 * aux_sym_198 D δ q U b -
      b * aux_sym_165 D U * (aux_sym_165 D b - aux_sym_165 D U) := ⟨_, rfl⟩
  obtain ⟨c1, c2, -, -⟩ := h_step_25479 (-1) (1 + b) U (by norm_num) hB0 h_step_23455
  obtain ⟨-, -, -, aux_sym_10046⟩ := h_step_25479 U b U h_step_23455 aux_sym_989 h_step_23455
  have h_step_254 := aux_sym_10046 h_step_36791 aux_sym_9159
  rw [← h_step_29419] at c1
  rw [← h_step_52028] at c2
  rw [← h_step_28747] at h_step_254
  simp only [size] at c1
  have aux_sym_6035 : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)
  have hδ1 : W (δ 1) ≤ W 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have h_step_41054 : W (δ (-1)) ≤ W 2 := by
    have := hA.add 1 (-1)
    simp only [add_neg_cancel, aux_sym_6035, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (by rwa [Valuation.map_neg]) hδ1)
  have hjm : aux_sym_4775 D δ (-1) (1 + b) * 2 = -δ (-1) * aux_sym_165 D (1 + b) := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    try ring
  have h_step_43042 : W (aux_sym_4775 D δ (-1) (1 + b)) ≤ W (aux_sym_165 D (1 + b)) := by
    refine aux_le_lem_9411 (c := W 2) (by simpa using h_step_41701) ?_
    rw [← map_mul, hjm, map_mul, Valuation.map_neg, mul_comm (W (aux_sym_165 D (1 + b)))]
    exact mul_le_mul_left h_step_41054 _
  have h_step_3299 : aux_sym_6643 (aux_sym_165 D (-1)) = 0 := by simp [aux_sym_165]
  have aux_sym_4735 : ∀ L', aux_sym_6643 η * aux_sym_4 aux_sym_6643 u ≤ L' → aux_sym_6643 (aux_sym_4775 D δ U (1 + b)) ≤ L' → aux_sym_6643 aux_sym_10280 ≤ aux_sym_6643 2 * L' ^ 2 := by
    intro L' hL hj
    have h_step_9677 : aux_sym_6643 (aux_sym_165 D (1 + b)) ≤ L' := h_step_5255.le.trans hL
    obtain ⟨aux_sym_7014, aux_sym_10234, h_step_2815⟩ := le_of_valuation_lem_457 aux_sym_6643 W (aux_sym_165 D (-1)) (aux_sym_165 D (1 + b))
      (by rw [h_step_3299]; exact zero_le) h_step_9677
    obtain ⟨aux_sym_619, hz2, h_step_21560⟩ := le_of_valuation_lem_457 aux_sym_6643 W (aux_sym_4775 D δ (-1) (1 + b)) aux_sym_7014
      ((hdn _ _ h_step_43042).trans h_step_9677) h_step_2815
    obtain ⟨aux_sym_2634, hz3, h_step_15743⟩ := le_of_valuation_lem_457 aux_sym_6643 W (aux_sym_165 D U) (aux_sym_165 D (1 + b))
      (h_step_20109.le.trans hL) h_step_9677
    obtain ⟨aux_sym_6603, h_step_10556, h_step_42274⟩ := le_of_valuation_lem_457 aux_sym_6643 W (aux_sym_4775 D δ U (1 + b)) aux_sym_2634 hj h_step_15743
    obtain ⟨h_step_14060, h_step_4677, h_step_9343⟩ := le_of_valuation_lem_457 aux_sym_6643 W aux_sym_619 aux_sym_6603 h_step_21560 h_step_42274
    rw [← aux_sym_10234, ← hz2, ← hz3, ← h_step_10556, ← h_step_4677] at c1
    have := hdn _ _ (c1.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * h_step_14060 ^ 2))
    rw [map_mul, map_pow] at this
    exact this.trans (mul_le_mul_right (pow_le_pow_left' h_step_9343 2) _)
  have aux_sym_2947 : aux_sym_6643 E2 ≤ aux_sym_6643 2 * (aux_sym_6643 η * aux_sym_4 aux_sym_6643 u) ^ 2 := by
    have := hdn _ _ (c2.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * aux_sym_165 D (1 + b) ^ 2))
    rwa [map_mul, map_pow, h_step_5255] at this
  have aux_sym_4384 : ∀ L', aux_sym_6643 η * aux_sym_4 aux_sym_6643 u ≤ L' → aux_sym_6643 (aux_sym_4775 D δ U (1 + b)) ≤ L' →
      aux_sym_6643 aux_sym_6929 ≤ aux_sym_6643 2 * L' * (aux_sym_6643 η * aux_sym_4 aux_sym_6643 u) := by
    intro L' hL hj
    obtain ⟨h_step_36088, h_step_397, h_step_5661⟩ := le_of_valuation_lem_457 aux_sym_6643 W (aux_sym_4775 D δ U (1 + b)) (aux_sym_165 D U) hj
      (h_step_20109.le.trans hL)
    rw [← h_step_397] at h_step_254
    have := hdn _ _ (h_step_254.trans_eq (by rw [map_mul, map_mul]) : _ ≤ W (2 * h_step_36088 * aux_sym_165 D U))
    rw [map_mul, map_mul, h_step_20109] at this
    exact this.trans (mul_le_mul_left (mul_le_mul_right h_step_5661 _) _)
  have h_step_8519 : aux_sym_6643 (aux_sym_260 D δ q u) < (aux_sym_6643 η * aux_sym_4 aux_sym_6643 u) ^ 2 := by
    have := hH; rwa [map_mul, h_step_27684 0] at this
  have h_step_316 : aux_sym_6643 (aux_sym_4775 D δ U (1 + b)) ≤ aux_sym_6643 η * aux_sym_4 aux_sym_6643 u := by
    by_contra hc
    rw [not_le] at hc
    have hj0 : aux_sym_6643 (aux_sym_4775 D δ U (1 + b)) ≠ 0 := (zero_le.trans_lt hc).ne'
    have hsq : (aux_sym_6643 η * aux_sym_4 aux_sym_6643 u) ^ 2 < aux_sym_6643 (aux_sym_4775 D δ U (1 + b)) ^ 2 := aux_lt_lem_390 hc
    have e : aux_sym_4775 D δ U (1 + b) ^ 2 = aux_sym_260 D δ q u - aux_sym_10280 - aux_sym_165 D (1 + b) ^ 2 - E2 -
        (q U / U ^ 2 * aux_sym_165 D (1 + b) ^ 2 + q (1 + b) / (1 + b) ^ 2 * aux_sym_165 D U ^ 2 +
          aux_sym_165 D U * aux_sym_165 D (1 + b)) := by
      rw [h_step_29419, h_step_52028, h_step_47210]; unfold aux_sym_198; ring
    have hlt : aux_sym_6643 (aux_sym_4775 D δ U (1 + b) ^ 2) < aux_sym_6643 (aux_sym_4775 D δ U (1 + b)) ^ 2 := by
      rw [e]
      refine lt_of_valuation_lem_2 _ (lt_of_valuation_lem_2 _ (lt_of_valuation_lem_2 _
        (lt_of_valuation_lem_2 _ (h_step_8519.trans hsq) ?_) ?_) ?_) ?_
      · exact lt_of_valuation_lem_124 aux_sym_6643 h2 (pow_ne_zero 2 hj0) (aux_sym_4735 _ hc.le le_rfl)
      · rw [map_pow, h_step_5255]; exact hsq
      · exact (lt_of_valuation_lem_124 aux_sym_6643 h2 (pow_ne_zero 2 aux_sym_9403) aux_sym_2947).trans hsq
      · refine lt_of_le_of_lt ?_ hsq
        refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
        · exact (hqd0 _ _ h_step_23455).trans (le_of_eq (by rw [map_pow, h_step_5255]))
        · exact (hqd0 _ _ hB0).trans (le_of_eq (by rw [map_pow, h_step_20109]))
        · exact le_of_eq (by rw [map_mul, h_step_20109, h_step_5255, sq])
    rw [map_pow] at hlt
    exact lt_irrefl _ hlt
  have aux_sym_8526 : b ^ 2 * aux_sym_4775 D δ U b ^ 2 = -(b * aux_sym_165 D U * (aux_sym_165 D b - aux_sym_165 D U)) +
      ((1 + b) ^ 2 * aux_sym_260 D δ q u - (1 + b) ^ 2 * aux_sym_10280 - (1 + b) ^ 2 * aux_sym_165 D (1 + b) ^ 2 -
        (1 + b) ^ 2 * E2 - aux_sym_6929 - b ^ 2 * (q U / U ^ 2 * aux_sym_165 D b ^ 2) -
        b ^ 2 * (q b / b ^ 2 * aux_sym_165 D U ^ 2) - b ^ 2 * (aux_sym_165 D U * aux_sym_165 D b)) := by
    rw [h_step_29419, h_step_52028, h_step_28747, h_step_47210]; unfold aux_sym_198; ring
  have h_step_39761 : ∀ x, aux_sym_6643 ((1 + b) ^ 2 * x) = aux_sym_6643 x := fun x => by
    rw [map_mul, map_pow, h_step_27105, one_pow, one_mul]
  have T1 : W ((1 + b) ^ 2 * aux_sym_260 D δ q u) < W M' :=
    aux_sym_10764 _ _ (by rw [h_step_39761, h_step_11424]; exact h_step_8519)
  have aux_sym_3388 : W ((1 + b) ^ 2 * aux_sym_10280) < W M' := by
    refine aux_sym_10764 _ _ ?_
    rw [h_step_39761, h_step_11424]
    exact lt_of_valuation_lem_124 aux_sym_6643 h2 (pow_ne_zero 2 aux_sym_9403) (aux_sym_4735 _ le_rfl h_step_316)
  have aux_sym_6445 : W ((1 + b) ^ 2 * E2) < W M' :=
    aux_sym_10764 _ _ (by rw [h_step_39761, h_step_11424]; exact lt_of_valuation_lem_124 aux_sym_6643 h2 (pow_ne_zero 2 aux_sym_9403) aux_sym_2947)
  have T5 : W aux_sym_6929 < W M' :=
    aux_sym_10764 _ _ (by
      rw [h_step_11424]
      exact lt_of_valuation_lem_124 aux_sym_6643 h2 (pow_ne_zero 2 aux_sym_9403)
        ((aux_sym_4384 _ le_rfl h_step_316).trans_eq (by rw [mul_assoc, sq])))
  have hR := lt_of_valuation_lem_2 W (lt_of_valuation_lem_2 W (lt_of_valuation_lem_2 W
    (lt_of_valuation_lem_2 W (lt_of_valuation_lem_2 W (lt_of_valuation_lem_2 W
      (lt_of_valuation_lem_2 W T1 aux_sym_3388) aux_sym_1183) aux_sym_6445) T5) aux_sym_9099) aux_sym_5021) aux_sym_7725
  have h_step_31047 : W (b ^ 2 * aux_sym_4775 D δ U b ^ 2) = W M' := by
    rw [aux_sym_8526, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, h_step_46144]
    rwa [Valuation.map_neg, h_step_46144]
  have h_step_14430 : aux_sym_8883 D δ u = (u 0 + u 1) * aux_sym_4775 D δ U b / (u 1 * u 3) := by
    unfold aux_sym_8883; rw [← hU, ← hb]
  have e1 : aux_sym_8883 D δ u ^ 2 * (u 1 * u 3) * u 1 = b ^ 2 * aux_sym_4775 D δ U b ^ 2 * u 3 := by
    rw [h_step_14430, hb]; field_simp; try ring
  have h_step_21217 : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 0 + u 2) * -u 0 := by
    rw [h_step_54280]; linear_combination (η ^ 2 * (u 0 + u 1) * u 0) * hsum
  have key : W (aux_sym_8883 D δ u ^ 2 * (u 1 * u 3)) = W (η ^ 2 * (u 0 + u 1)) * W (u 0 + u 2) := by
    apply aux_eq_lem_7991 (c := W (u 1)) (by simpa using hu1)
    rw [← map_mul W (aux_sym_8883 D δ u ^ 2 * (u 1 * u 3)) (u 1), e1,
      map_mul W (b ^ 2 * aux_sym_4775 D δ U b ^ 2) (u 3), h_step_31047, ← map_mul W M' (u 3), h_step_21217,
      map_mul W (η ^ 2 * (u 0 + u 1) * (u 0 + u 2)) (-u 0),
      map_mul W (η ^ 2 * (u 0 + u 1)) (u 0 + u 2), Valuation.map_neg, e0]
  rw [← map_pow, ← map_mul W (aux_sym_8883 D δ u ^ 2) (u 1 * u 3), key]
  exact mul_le_mul_right (min_le_left _ _) _

theorem le_of_derivation_lem_128 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q : S.Dir → F → F) (hF : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (η : F)
    (hS : AuxNs38 D S.aux_sym_6643 u η) (aux_sym_4595 : aux_sym_270 D S q u η) (d : S.Dir) (hN : aux_sym_7087 D (S.w d) u) :
    S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (aux_sym_8883 D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3) := by
  have hdn : ∀ a b, S.w d a ≤ S.w d b → S.aux_sym_6643 a ≤ S.aux_sym_6643 b := fun a b h => le_of_derivation_lem_12 S d h
  have aux_sym_10764 : ∀ a b, S.aux_sym_6643 a < S.aux_sym_6643 b → S.w d a < S.w d b := fun a b h => aux_lt_lem_1220 S d h
  obtain ⟨h_step_27684, e0, e2⟩ := eq_of_valuation_derivation_lem_32 D u hu S.aux_sym_6643 (S.w d) hdn η hS hN.2.1 hN.2.2
  have h_step_41701 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hH := aux_sym_4595 h_step_27684 1 d
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hH
  exact le_of_valuation_derivation_lem_252 D u hu S.aux_sym_6643 (S.w d) (S.δ d) (q d) η aux_sym_10764 hdn (by simpa using S.small)
    h_step_41701 hS h_step_27684 e0 e2 hN hH (S.ap d) (hF d).bound
    (hL.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) (aux_lt_lem_393 S d) (S.ap d) (hF d))

theorem aux_le_lem_10448 {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (e x1 aux_sym_9616 m M a1 a2 a3 b c A J P : G) (hmM : m + M = x1 + aux_sym_9616) (hM1 : x1 ≤ M) (hM3 : aux_sym_9616 ≤ M)
    (h_step_22929 : M = x1 ∨ M = aux_sym_9616) (hbc : b + c = a2 + a3) (h_step_54585 : c ≤ A) (hA : A = a1 ∨ A = a2 ∨ A = a3)
    (hj : 2 • e + a1 + b ≤ 2 • J + (x1 + aux_sym_9616))
    (aux_sym_3145 : x1 + x1 + 7 • (e + a1) - 2 • M ≤ P) (h23 : aux_sym_9616 + aux_sym_9616 + 7 • (e + a1) - 2 • M ≤ P)
    (h_step_32407 : x1 + aux_sym_9616 + 7 • (e + a2) - 2 • M ≤ P) (h_step_12017 : x1 + aux_sym_9616 + 7 • (e + a3) - 2 • M ≤ P) :
    98 • e + 28 • (a1 + a2 + a3) + 14 • A ≤
      6 • (m - M + P) + 8 • (x1 + x1 + aux_sym_9616 + aux_sym_9616 + 7 • J + 3 • M) := by
  have hP : x1 + aux_sym_9616 + 7 • (e + A) - 2 • M ≤ P := by
    rcases hA with rfl | rfl | rfl
    · rcases h_step_22929 with rfl | rfl
      · refine le_trans ?_ aux_sym_3145
        gcongr
      · refine le_trans ?_ h23
        gcongr
    · exact h_step_32407
    · exact h_step_12017
  rw [← sub_nonneg]
  have key : 6 • (m - M + P) + 8 • (x1 + x1 + aux_sym_9616 + aux_sym_9616 + 7 • J + 3 • M) -
      (98 • e + 28 • (a1 + a2 + a3) + 14 • A) =
      6 • (P - (x1 + aux_sym_9616 + 7 • (e + A) - 2 • M)) + 28 • (2 • J + (x1 + aux_sym_9616) - (2 • e + a1 + b)) +
        28 • (A - c) + 6 • (m + M - (x1 + aux_sym_9616)) - 28 • (a2 + a3 - (b + c)) := by
    abel
  rw [key, hmM, hbc, sub_self, sub_self, smul_zero, smul_zero, add_zero, sub_zero]
  exact add_nonneg (add_nonneg (nsmul_nonneg (sub_nonneg.2 hP) _)
    (nsmul_nonneg (sub_nonneg.2 hj) _)) (nsmul_nonneg (sub_nonneg.2 h_step_54585) _)

theorem aux_eq_lem_1330 {e : Γ} (he : e ≠ 0) :
    ∃ E : ℝ ×ₗ ℤ, e = ((Multiplicative.ofAdd E : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨E, h⟩ := WithZero.ne_zero_iff_exists.mp he
  exact ⟨Multiplicative.toAdd E, h.symm⟩

theorem aux_le_lem_4218 (e x1 aux_sym_9616 a1 a2 a3 J P : Γ) (he : e ≠ 0) (h1 : x1 ≠ 0) (h3 : aux_sym_9616 ≠ 0)
    (aux_sym_4153 : a1 ≠ 0) (aux_sym_2090 : a2 ≠ 0) (aux_sym_8664 : a3 ≠ 0)
    (hj : e ^ 2 * a1 * min a2 a3 ≤ J ^ 2 * (x1 * aux_sym_9616))
    (aux_sym_3145 : x1 * x1 * (e * a1) ^ 7 / max x1 aux_sym_9616 ^ 2 ≤ P)
    (h23 : aux_sym_9616 * aux_sym_9616 * (e * a1) ^ 7 / max x1 aux_sym_9616 ^ 2 ≤ P)
    (h_step_32407 : x1 * aux_sym_9616 * (e * a2) ^ 7 / max x1 aux_sym_9616 ^ 2 ≤ P)
    (h_step_12017 : x1 * aux_sym_9616 * (e * a3) ^ 7 / max x1 aux_sym_9616 ^ 2 ≤ P) :
    e ^ 98 * (a1 * a2 * a3) ^ 28 * max a1 (max a2 a3) ^ 14 ≤
      (min x1 aux_sym_9616 / max x1 aux_sym_9616 * P) ^ 6 * (x1 * x1 * aux_sym_9616 * aux_sym_9616 * J ^ 7 * max x1 aux_sym_9616 ^ 3) ^ 8 := by
  have aux_sym_989 : min a2 a3 ≠ 0 := by rcases min_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hc0 : max a2 a3 ≠ 0 := by rcases max_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hm0 : min x1 aux_sym_9616 ≠ 0 := by rcases min_choice x1 aux_sym_9616 with h | h <;> rw [h] <;> assumption
  have aux_sym_7333 : max x1 aux_sym_9616 ≠ 0 := by rcases max_choice x1 aux_sym_9616 with h | h <;> rw [h] <;> assumption
  have h_step_37854 : max a1 (max a2 a3) ≠ 0 := by
    rcases max_choice a1 (max a2 a3) with h | h <;> rw [h] <;> assumption
  have aux_sym_5952 : J ≠ 0 := by
    rintro rfl
    have : e ^ 2 * a1 * min a2 a3 = 0 := le_antisymm (by simpa using hj) zero_le
    simp [he, aux_sym_4153, aux_sym_989] at this
  have hP : P ≠ 0 := by
    rintro rfl
    have : x1 * aux_sym_9616 * (e * a2) ^ 7 / max x1 aux_sym_9616 ^ 2 = 0 := le_antisymm h_step_32407 zero_le
    simp [he, h1, h3, aux_sym_2090, aux_sym_7333] at this
  have hmM := min_mul_max x1 aux_sym_9616
  have hM1 : x1 ≤ max x1 aux_sym_9616 := le_max_left _ _
  have hM3 : aux_sym_9616 ≤ max x1 aux_sym_9616 := le_max_right _ _
  have h_step_22929 := max_choice x1 aux_sym_9616
  have hbc := min_mul_max a2 a3
  have h_step_54585 : max a2 a3 ≤ max a1 (max a2 a3) := le_max_right _ _
  have hA : max a1 (max a2 a3) = a1 ∨ max a1 (max a2 a3) = a2 ∨ max a1 (max a2 a3) = a3 := by
    rcases max_choice a1 (max a2 a3) with h | h
    · exact Or.inl h
    · rw [h]
      rcases max_choice a2 a3 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  generalize max a1 (max a2 a3) = A at *
  generalize max a2 a3 = c at *
  generalize min a2 a3 = b at *
  generalize max x1 aux_sym_9616 = M at *
  generalize min x1 aux_sym_9616 = m at *
  obtain ⟨E, rfl⟩ := aux_eq_lem_1330 he
  obtain ⟨aux_sym_8729, rfl⟩ := aux_eq_lem_1330 h1
  obtain ⟨aux_sym_5185, rfl⟩ := aux_eq_lem_1330 h3
  obtain ⟨A1, rfl⟩ := aux_eq_lem_1330 aux_sym_4153
  obtain ⟨A2, rfl⟩ := aux_eq_lem_1330 aux_sym_2090
  obtain ⟨aux_sym_8971, rfl⟩ := aux_eq_lem_1330 aux_sym_8664
  obtain ⟨J', rfl⟩ := aux_eq_lem_1330 aux_sym_5952
  obtain ⟨P', rfl⟩ := aux_eq_lem_1330 hP
  obtain ⟨m', rfl⟩ := aux_eq_lem_1330 hm0
  obtain ⟨M', rfl⟩ := aux_eq_lem_1330 aux_sym_7333
  obtain ⟨b', rfl⟩ := aux_eq_lem_1330 aux_sym_989
  obtain ⟨c', rfl⟩ := aux_eq_lem_1330 hc0
  obtain ⟨A', rfl⟩ := aux_eq_lem_1330 h_step_37854
  simp only [← WithZero.coe_mul, ← WithZero.coe_pow, ← WithZero.coe_div, ← ofAdd_add,
    ← ofAdd_nsmul, ← ofAdd_sub, WithZero.coe_le_coe, Multiplicative.ofAdd_le, WithZero.coe_inj,
    EmbeddingLike.apply_eq_iff_eq] at *
  exact aux_le_lem_10448 E aux_sym_8729 aux_sym_5185 m' M' A1 A2 aux_sym_8971 b' c' A' J' P' hmM hM1 hM3 h_step_22929 hbc h_step_54585 hA hj
    aux_sym_3145 h23 h_step_32407 h_step_12017

theorem le_of_derivation_lem_61 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (η : F) (hS : AuxNs38 D S.aux_sym_6643 u η)
    (d : S.Dir) (hN : aux_sym_7087 D (S.w d) u)
    (hj : S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (aux_sym_8883 D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3)) :
    V (S.w d) u η ≤ aux_sym_5278 D (S.w d) (S.δ d) u := by
  obtain ⟨hnn, h_step_11885, h_step_16930⟩ := hN
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hw0 : S.w d (u 0) = S.w d (u 1) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have h_step_45294 : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have aux_sym_5848 : S.w d (u 2) = S.w d (u 3) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 2 + u 3) (y := -u 3)
      (by rw [Valuation.map_neg, h_step_45294]; exact h_step_16930)
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have hlt : ∀ k, S.w d (u 0 + u 1) < S.w d (u k) := by
    intro k
    fin_cases k
    · simpa [hw0] using h_step_11885
    · simpa using h_step_11885
    · simpa [aux_sym_5848] using h_step_16930
    · simpa using h_step_16930
  have h_step_27684 : ∀ k, S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u := by
    intro k
    refine le_antisymm (Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ k)) ?_
    by_contra hc
    replace hc := lt_of_not_ge hc
    rw [← hS.1 1 (by decide)] at hc
    exact lt_asymm (hlt k) (aux_lt_lem_1220 S d hc)
  have hom : ∀ k l, k ≠ l → S.w d (aux_sym_165 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    intro k l aux_sym_8910
    have h := aux_lt_lem_1220 S d (hS.2.1 k l aux_sym_8910 (h_step_27684 k) (h_step_27684 l))
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
  have hpp : ∀ k l, k ≠ l → pp D (S.w d) u k l =
      S.w d (u k) * S.w d (u l) * (S.w d η * S.w d (u k + u l)) ^ 7 / aux_sym_4 (S.w d) u ^ 2 := by
    intro k l aux_sym_8910
    simp only [pp, map_mul, map_pow, hom k l aux_sym_8910]
  have hep : ∀ k l, pp D (S.w d) u k l ≤ aux_sym_2 D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  have hnA : aux_sym_4 (S.w d) u = max (S.w d (u 1)) (S.w d (u 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, aux_sym_5848]
    · exact max_le (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3))
  have aux_sym_9897 : aux_sym_43 (S.w d) u = min (S.w d (u 1)) (S.w d (u 3)) / aux_sym_4 (S.w d) u := by
    simp only [aux_sym_43, hw0, aux_sym_5848, max_self]
  refine le_max_of_le_right (le_max_of_le_left ?_)
  simp only [aux_sym_5167.aux_sym_6426.aux_sym_6248, show aux_sym_7087 D (S.w d) u from ⟨hnn, h_step_11885, h_step_16930⟩, ↓reduceIte]
  by_cases he : S.w d η = 0
  · simp [V, he]
  have hx : ∀ k, S.w d (u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hu.ne k)
  have ha : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk =>
    (Valuation.ne_zero_iff _).mpr (hu.off 0 k hk.symm)
  simp only [map_mul, map_pow] at hj
  have aux_sym_3145 := hep 0 1
  rw [hpp 0 1 (by decide), hw0, hnA] at aux_sym_3145
  have h_step_41318 := hep 2 3
  rw [hpp 2 3 (by decide), aux_sym_5848, h_step_45294, hnA] at h_step_41318
  have h_step_32407 := hep 0 2
  rw [hpp 0 2 (by decide), hw0, aux_sym_5848, hnA] at h_step_32407
  have h_step_12017 := hep 0 3
  rw [hpp 0 3 (by decide), hw0, hnA] at h_step_12017
  rw [aux_sym_9897, hnA, Fin.prod_univ_four]
  simp only [V, map_mul, map_pow]
  rw [hw0, aux_sym_5848]
  exact aux_le_lem_4218 _ _ _ _ _ _ _ _ he (hx 1) (hx 3) (ha 1 (by decide)) (ha 2 (by decide))
    (ha 3 (by decide)) hj aux_sym_3145 h_step_41318 h_step_32407 h_step_12017

theorem aux_eq_zero_lem_1053 (i : Fin 3) : swap (1 : Fin 4) i.succ 0 = 0 :=
  swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm

theorem eq_of_valuation_lem_305 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm k))
    simpa using this

theorem eq_of_valuation_derivation_lem_217 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (k l : Fin 4) :
    pp D w (u ∘ σ) k l = pp D w u (σ k) (σ l) := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [eq_of_valuation_lem_305]
  rfl

theorem eq_of_valuation_derivation_lem_190 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  simp only [eq_of_valuation_derivation_lem_217]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem eq_of_valuation_lem_394 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (i : Fin 3) : V w (aux_sym_7863 i u) η = V w u η := by
  fin_cases i
  · show V w (u ∘ swap 1 1) η = _
    rw [swap_self]
    rfl
  · show V w (u ∘ swap 1 2) η = _
    have e0 : swap (1 : Fin 4) 2 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 2 1 = 2 := by decide
    have e2 : swap (1 : Fin 4) 2 2 = 1 := by decide
    have aux_sym_7858 : swap (1 : Fin 4) 2 3 = 3 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, aux_sym_7858]
    rw [mul_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm]
  · show V w (u ∘ swap 1 3) η = _
    have e0 : swap (1 : Fin 4) 3 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 3 1 = 3 := by decide
    have e2 : swap (1 : Fin 4) 3 2 = 2 := by decide
    have aux_sym_7858 : swap (1 : Fin 4) 3 3 = 1 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, aux_sym_7858]
    have hp : w (u 0 + u 3) * w (u 0 + u 2) * w (u 0 + u 1) =
        w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) := by
      rw [mul_comm (w (u 0 + u 3)) (w (u 0 + u 2)), mul_right_comm,
        mul_comm (w (u 0 + u 2)) (w (u 0 + u 1))]
    have hm : max (w (u 0 + u 3)) (max (w (u 0 + u 2)) (w (u 0 + u 1))) =
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      rw [max_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm,
        max_comm (w (u 0 + u 3)) (w (u 0 + u 2))]
    rw [hp, hm]

theorem valuation_eq_of_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) (i : Fin 3)
    (hu : aux_sym_9970 D u) (hS : AuxNs38 D S.aux_sym_6643 u η) (aux_sym_4595 : aux_sym_270 D S q u η) :
    aux_sym_9970 D (aux_sym_7863 i u) ∧ AuxNs38 D S.aux_sym_6643 (aux_sym_7863 i u) η ∧ aux_sym_270 D S q (aux_sym_7863 i u) η ∧
      ∀ w : Valuation F Γ, aux_sym_2 D w (aux_sym_7863 i u) = aux_sym_2 D w u ∧ V w (aux_sym_7863 i u) η = V w u η := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = swap 1 i.succ := ⟨_, rfl⟩
  have ht : aux_sym_7863 i u = u ∘ τ := by rw [hτ]; rfl
  have h0 : τ 0 = 0 := by rw [hτ]; exact aux_eq_zero_lem_1053 i
  have h_step_35642 : ∀ k, τ (τ k) = k := fun k => by rw [hτ]; exact swap_apply_self _ _ _
  have aux_sym_8036 : ∀ k, k ≠ 0 → τ k ≠ 0 := fun k hk e => hk (by rw [← h_step_35642 k, e, h0])
  refine ⟨?_, ?_, ?_, fun w => ⟨?_, eq_of_valuation_lem_394 w u η i⟩⟩ <;> rw [ht]
  · refine ⟨(Equiv.sum_comp τ u).trans hu.eq, fun k => hu.ne _,
      fun k l aux_sym_8910 => hu.off _ _ (τ.injective.ne aux_sym_8910), ?_⟩
    obtain ⟨k, l, h⟩ := hu.aux_sym_8187
    exact ⟨τ k, τ l, by simp only [Function.comp_apply, h_step_35642]; exact h⟩
  · obtain ⟨h1, h2, h3⟩ := hS
    refine ⟨fun k hk => ?_, fun k l aux_sym_8910 hk hl => ?_, fun k l aux_sym_8910 h => ?_⟩
    · rw [eq_of_valuation_lem_305]
      show S.aux_sym_6643 (u (τ 0) + u (τ k)) = _
      rw [h0]
      exact h1 _ (aux_sym_8036 k hk)
    · rw [eq_of_valuation_lem_305] at hk hl
      exact h2 _ _ (τ.injective.ne aux_sym_8910) hk hl
    · rw [eq_of_valuation_lem_305] at h
      rw [eq_of_valuation_derivation_lem_217, eq_of_valuation_derivation_lem_190]
      exact h3 _ _ (τ.injective.ne aux_sym_8910) h
  · intro h_step_27684 σ d
    have h_step_9317 : ∀ k, S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u := fun k => by
      have := h_step_27684 (τ k)
      rwa [eq_of_valuation_lem_305, Function.comp_apply, h_step_35642] at this
    have := aux_sym_4595 h_step_9317 (τ * σ) d
    rw [Perm.coe_mul] at this
    show S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) (u ∘ (τ ∘ σ))) < S.aux_sym_6643 (η * u (τ 0)) ^ 2
    rw [h0]
    exact this
  · exact eq_of_valuation_derivation_lem_190 D w u τ

theorem ne_of_valuation_sum_lem {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (hsum : ∑ i, u i = 0) (hη : η ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (h : ∀ m : Fin 4, m ≠ 0 → w (aux_sym_3966 u η m) = V w u η) :
    ∀ i j k l, i ≠ j → k ≠ l → w (u i + u j) = w (u k + u l) := by
  have hC : w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ((map_ne_zero w).mpr hη)) (pow_ne_zero _ ?_)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> refine (map_ne_zero w).mpr (hoff _ _ ?_) <;>
      decide
  have hM : ∀ m : Fin 4, m ≠ 0 →
      w (u 0 + u m) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro m hm
    have e := h m hm
    simp only [aux_sym_3966, V, map_mul, map_pow] at e
    have e2 := mul_left_cancel₀ hC e
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp e2
  have h1 := hM 1 (by decide)
  have h2 := hM 2 (by decide)
  have h3 := hM 3 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    simpa [Fin.sum_univ_four] using hsum
  have h_step_46467 : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hs
  have h_step_28134 : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hs
  have h_step_23490 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have aux_sym_3246 : ∀ i j : Fin 4, i ≠ j →
      w (u i + u j) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at * <;>
      first
      | exact h1 | exact h2 | exact h3
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3)
      | (rw [h_step_46467, Valuation.map_neg]; exact h3)
      | (rw [h_step_28134, Valuation.map_neg]; exact h2)
      | (rw [h_step_23490, Valuation.map_neg]; exact h1)
      | (rw [add_comm, h_step_46467, Valuation.map_neg]; exact h3)
      | (rw [add_comm, h_step_28134, Valuation.map_neg]; exact h2)
      | (rw [add_comm, h_step_23490, Valuation.map_neg]; exact h1)
  intro i j k l hij aux_sym_8910
  rw [aux_sym_3246 i j hij, aux_sym_3246 k l aux_sym_8910]

theorem of_valuation_lem_32 {F : Type} [Field F] (w : Valuation F Γ) (a b c e : F)
    (hs : a + b + c + e = 0) (h1 : w (a + b) = w (a + c)) (h2 : w (c + e) = w (a + c))
    (hb : w b < w c) (he : w e < w a) : False := by
  have hac : w (a + c) = w (b + e) := by
    rw [← Valuation.map_neg w (a + c)]
    congr 1
    linear_combination -hs
  have hbe := w.map_add b e
  rcases le_or_gt (w c) (w a) with hca | hca
  · have hab : w (a + b) = w a := w.map_add_eq_of_lt_left (hb.trans_le hca)
    have h3 := hbe.trans_lt (max_lt (hb.trans_le hca) he)
    rw [← hac, ← h1, hab] at h3
    exact lt_irrefl _ h3
  · have hce : w (c + e) = w c := w.map_add_eq_of_lt_left (he.trans hca)
    have h3 := hbe.trans_lt (max_lt hb (he.trans hca))
    rw [← hac, ← h2, hce] at h3
    exact lt_irrefl _ h3

theorem lt_of_derivation_lem_70 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : aux_sym_348 2 K F D) (d : S.Dir) (x z : Fin 4)
    (hx : S.aux_sym_6643 (u x) = aux_sym_4 S.aux_sym_6643 u) (hz : S.aux_sym_6643 (u z) ≠ aux_sym_4 S.aux_sym_6643 u) :
    S.w d (u z) < S.w d (u x) := by
  have hle : S.aux_sym_6643 (u z) ≤ aux_sym_4 S.aux_sym_6643 u :=
    Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ z)
  exact aux_lt_lem_1220 S d ((lt_of_le_of_ne hle hz).trans_eq hx.symm)

theorem lt_of_valuation_derivation_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) :
    0 < aux_sym_4 w u ^ 2 := by
  have h0 : 0 < w (u 0) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hu.ne 0))
  have hle : w (u 0) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact pow_pos (h0.trans_le hle) 2

theorem eq_zero_of_valuation_derivation_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (x : Fin 4) :
    pp D w u x x = 0 := by
  simp [pp, aux_sym_165, div_self (hu.ne x)]

theorem eq_of_valuation_derivation_lem_235 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (x y : Fin 4) :
    pp D w u x y = pp D w u y x := by
  unfold pp
  congr 1
  have hom : aux_sym_165 D (u y / u x) = -aux_sym_165 D (u x / u y) := by
    rw [← inv_div, aux_sym_165, aux_sym_165, Derivation.leibniz_inv, smul_eq_mul]
    by_cases ha : u x / u y = 0
    · simp [ha]
    · field_simp
  rw [hom, show u y * u x * (-aux_sym_165 D (u x / u y)) ^ 7 = -(u x * u y * aux_sym_165 D (u x / u y) ^ 7) by
    ring, Valuation.map_neg]

theorem eq_of_valuation_derivation_lem_295 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (a b : Fin 4) : pp D w (u ∘ σ) a b = pp D w u (σ a) (σ b) := by
  have hN : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
    unfold aux_sym_4
    apply le_antisymm <;> apply Finset.sup_le <;> intro i _
    · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
    · simpa using Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
  simp only [pp, hN, Function.comp]

theorem of_derivation_lem_44 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : aux_sym_348 2 K F D) (η : F)
    (hS : AuxNs38 D S.aux_sym_6643 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) (x y : Fin 4)
    (hxy : x ≠ y) (hx : S.aux_sym_6643 (u x) = aux_sym_4 S.aux_sym_6643 u) (hy : S.aux_sym_6643 (u y) = aux_sym_4 S.aux_sym_6643 u) :
    pp D (S.w d) u x y =
      S.w d (u x * u y) * (S.w d η * S.w d (u 0 + u 1)) ^ 7 / aux_sym_4 (S.w d) u ^ 2 := by
  have h2 := aux_lt_lem_1220 S d (hS.2.1 x y hxy hx hy)
  have h3 : S.w d (aux_sym_165 D (u x / u y)) = S.w d (η * (u x + u y)) :=
    Valuation.map_eq_of_sub_lt _ h2
  unfold pp
  simp only [map_mul, map_pow, h3]
  rw [h x y 0 1 hxy (by decide)]

theorem le_of_derivation_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (η : F)
    (hS : AuxNs38 D S.aux_sym_6643 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (x x' y y' : Fin 4) (h1 : x ≠ x') (h2 : x ≠ y) (h3 : x ≠ y') (h4 : x' ≠ y)
    (h5 : x' ≠ y') (aux_sym_10106 : y ≠ y') (hs : u x + u x' + u y + u y' = 0)
    (hx : S.aux_sym_6643 (u x) = aux_sym_4 S.aux_sym_6643 u) (hy : S.aux_sym_6643 (u y) = aux_sym_4 S.aux_sym_6643 u) :
    pp D (S.w d) u x y ≤ pp D (S.w d) u x x' ∨ pp D (S.w d) u x y ≤ pp D (S.w d) u y y' := by
  by_contra hc
  push Not at hc
  obtain ⟨hc1, aux_sym_514⟩ := hc
  have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → S.aux_sym_6643 (u a) = aux_sym_4 S.aux_sym_6643 u →
      S.aux_sym_6643 (u c) = aux_sym_4 S.aux_sym_6643 u → pp D (S.w d) u a b < pp D (S.w d) u a c →
      S.w d (u b) < S.w d (u c) := by
    intro a b c hab hac ha hc hlt
    by_cases hb : S.aux_sym_6643 (u b) = aux_sym_4 S.aux_sym_6643 u
    · rw [of_derivation_lem_44 u S η hS d h a b hab ha hb,
        of_derivation_lem_44 u S η hS d h a c hac ha hc] at hlt
      have hm : S.w d (u a * u b) < S.w d (u a * u c) := lt_of_not_ge fun hle =>
        hlt.not_ge (by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_left hle _) _)
      rw [map_mul, map_mul] at hm
      exact lt_of_not_ge fun hle => hm.not_ge (mul_le_mul_right hle _)
    · exact lt_of_derivation_lem_70 u S d c b hc hb
  have hb := key x x' y h1 h2 hx hy hc1
  have he := key y y' x aux_sym_10106 h2.symm hy hx (by rw [eq_of_valuation_derivation_lem_235 D u _ y x]; exact aux_sym_514)
  exact of_valuation_lem_32 (S.w d) (u x) (u x') (u y) (u y') hs (h x x' x y h1 h2)
    (h y y' x y aux_sym_10106 h2) hb he

theorem le_of_derivation_lem_81 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (η : F)
    (hS : AuxNs38 D S.aux_sym_6643 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (k l m n : Fin 4) (aux_sym_8910 : k ≠ l) (aux_sym_9143 : k ≠ m) (aux_sym_11025 : k ≠ n) (hlm : l ≠ m) (hln : l ≠ n)
    (hmn : m ≠ n) (hs : u k + u l + u m + u n = 0) (x y : Fin 4) (hxy : x ≠ y)
    (hx : S.aux_sym_6643 (u x) = aux_sym_4 S.aux_sym_6643 u) (hy : S.aux_sym_6643 (u y) = aux_sym_4 S.aux_sym_6643 u) :
    pp D (S.w d) u x y ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
  have fin : ∀ a b, (k = a ∧ l = b ∨ l = a ∧ k = b ∨ m = a ∧ n = b ∨ n = a ∧ m = b) →
      pp D (S.w d) u a b ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact le_max_left _ _
    · exact (eq_of_valuation_derivation_lem_235 D u _ _ _).le.trans (le_max_left _ _)
    · exact le_max_right _ _
    · exact (eq_of_valuation_derivation_lem_235 D u _ _ _).le.trans (le_max_right _ _)
  have cover : ∀ z : Fin 4, k = z ∨ l = z ∨ m = z ∨ n = z := by omega
  have cr := fun a a' b b' (h1 : a ≠ a') (h2 : a ≠ b) (h3 : a ≠ b') (h4 : a' ≠ b)
      (h5 : a' ≠ b') (aux_sym_10106 : b ≠ b') (hs' : u a + u a' + u b + u b' = 0)
      (ha : S.aux_sym_6643 (u a) = aux_sym_4 S.aux_sym_6643 u) (hb : S.aux_sym_6643 (u b) = aux_sym_4 S.aux_sym_6643 u)
      (hp : k = a ∧ l = a' ∨ l = a ∧ k = a' ∨ m = a ∧ n = a' ∨ n = a ∧ m = a')
      (hq : k = b ∧ l = b' ∨ l = b ∧ k = b' ∨ m = b ∧ n = b' ∨ n = b ∧ m = b') =>
    (le_of_derivation_lem_24 u hu S η hS d h a a' b b' h1 h2 h3 h4 h5 aux_sym_10106 hs' ha hb).elim
      (fun H => H.trans (fin a a' hp)) (fun H => H.trans (fin b b' hq))
  rcases cover x with rfl | rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | (refine fin _ _ ?_; simp; done)
    | exact cr k l m n aux_sym_8910 aux_sym_9143 aux_sym_11025 hlm hln hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr k l n m aux_sym_8910 aux_sym_11025 aux_sym_9143 hln hlm hmn.symm (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k m n aux_sym_8910.symm hlm hln aux_sym_9143 aux_sym_11025 hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k n m aux_sym_8910.symm hln hlm aux_sym_11025 aux_sym_9143 hmn.symm (by linear_combination hs) hx hy
        (by simp) (by simp)
    | exact cr m n k l hmn aux_sym_9143.symm hlm.symm aux_sym_11025.symm hln.symm aux_sym_8910 (by linear_combination hs)
        hx hy (by simp) (by simp)
    | exact cr m n l k hmn hlm.symm aux_sym_9143.symm hln.symm aux_sym_11025.symm aux_sym_8910.symm
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m k l hmn.symm aux_sym_11025.symm hln.symm aux_sym_9143.symm hlm.symm aux_sym_8910
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m l k hmn.symm hln.symm aux_sym_11025.symm hlm.symm aux_sym_9143.symm aux_sym_8910.symm
        (by linear_combination hs) hx hy (by simp) (by simp)

theorem lt_of_derivation_lem_123 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (η : F)
    (hS : AuxNs38 D S.aux_sym_6643 u η) (d : S.Dir) (x y : Fin 4) (hxy : x ≠ y)
    (hn : ¬ (S.aux_sym_6643 (u x) = aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u y) = aux_sym_4 S.aux_sym_6643 u)) :
    ∃ x' y', x' ≠ y' ∧ S.aux_sym_6643 (u x') = aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u y') = aux_sym_4 S.aux_sym_6643 u ∧
      pp D (S.w d) u x y < pp D (S.w d) u x' y' := by
  have aux_sym_9393 : ∀ z, S.aux_sym_6643 (u z) ≠ aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 (u z) < aux_sym_4 S.aux_sym_6643 u := fun z hz =>
    lt_of_le_of_ne (Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ z)) hz
  have h3 := hS.2.2 x y hxy (by
    rcases not_and_or.mp hn with h | h
    · exact Or.inl (aux_sym_9393 x h)
    · exact Or.inr (aux_sym_9393 y h))
  obtain ⟨⟨x', y'⟩, -, he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.aux_sym_6643 u c.1 c.2)
  have aux_sym_7719 : aux_sym_2 D S.aux_sym_6643 u = pp D S.aux_sym_6643 u x' y' := he
  have hlt : pp D S.aux_sym_6643 u x y < pp D S.aux_sym_6643 u x' y' := aux_sym_7719 ▸ h3
  have h_step_13734 : x' ≠ y' := by
    rintro rfl
    rw [eq_zero_of_valuation_derivation_lem_23 D u hu] at hlt
    exact not_lt_zero hlt
  have hf : S.aux_sym_6643 (u x') = aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u y') = aux_sym_4 S.aux_sym_6643 u := by
    by_contra hn'
    have h4 := hS.2.2 x' y' h_step_13734 (by
      rcases not_and_or.mp hn' with h | h
      · exact Or.inl (aux_sym_9393 x' h)
      · exact Or.inr (aux_sym_9393 y' h))
    exact lt_irrefl _ (h4.trans_eq aux_sym_7719)
  refine ⟨x', y', h_step_13734, hf.1, hf.2, ?_⟩
  unfold pp at hlt ⊢
  rw [div_lt_div_iff_of_pos_right (lt_of_valuation_derivation_lem_26 u hu _)] at hlt ⊢
  exact aux_lt_lem_1220 S d hlt

theorem of_derivation_lem_134 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (η : F) (hS : AuxNs38 D S.aux_sym_6643 u η)
    (d : S.Dir) (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) :
    ¬ auxDef_5698 D (S.w d) u := by
  intro hz
  obtain ⟨i, hi⟩ := hz
  refine hi.not_ge ?_
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨k, l, m, n, aux_sym_8910, aux_sym_9143, aux_sym_11025, hlm, hln, hmn, hs, hT⟩ : ∃ k l m n : Fin 4, k ≠ l ∧
      k ≠ m ∧ k ≠ n ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ u k + u l + u m + u n = 0 ∧
      aux_sym_6 D (S.w d) (aux_sym_7863 i u) = max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    fin_cases i
    · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        hsum, by simp [aux_sym_6, aux_sym_7863, eq_of_valuation_derivation_lem_295]⟩
    · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [aux_sym_6, aux_sym_7863, eq_of_valuation_derivation_lem_295, Equiv.swap_apply_def]⟩
    · exact ⟨0, 3, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [aux_sym_6, aux_sym_7863, eq_of_valuation_derivation_lem_295, Equiv.swap_apply_def]⟩
  rw [hT]
  have h_step_27684 := le_of_derivation_lem_81 u hu S η hS d h k l m n aux_sym_8910 aux_sym_9143 aux_sym_11025 hlm hln hmn hs
  unfold aux_sym_2
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨x, y⟩ := c
  by_cases hxy : x = y
  · subst hxy
    rw [eq_zero_of_valuation_derivation_lem_23 D u hu]
    exact zero_le
  by_cases hf : S.aux_sym_6643 (u x) = aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u y) = aux_sym_4 S.aux_sym_6643 u
  · exact h_step_27684 x y hxy hf.1 hf.2
  · obtain ⟨x', y', h_step_13734, hx', hy', hlt⟩ := lt_of_derivation_lem_123 u hu S η hS d x y hxy hf
    exact hlt.le.trans (h_step_27684 x' y' h_step_13734 hx' hy')

end AuxNs1763

open AuxNs1763 in
theorem AuxNs1763 : auxDef_1295 := by
  intro hL K F _ _ _ _ _ D u h_step_49137 S q0 q hB hF0 hF h_step_16022 aux_sym_5944 hO
  have h_step_41701 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have aux_sym_5952 := le_of_valuation_derivation_lem_410 hL D u h_step_49137 S.aux_sym_6643 S.δ0 q0 h_step_41701 S.aux_sym_1668 hF0 S.aux_sym_4058 h_step_16022 aux_sym_5944 hO
  obtain ⟨η, hS⟩ : ∃ η, AuxNs38 D S.aux_sym_6643 u η := by
    by_cases h_step_27684 : ∀ k, S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u
    · exact exists_of_valuation_derivation_lem_2 hL D u h_step_49137 S.aux_sym_6643 S.δ0 q0 h_step_41701 S.aux_sym_1668 hF0 S.aux_sym_4058 h_step_16022 aux_sym_5944 hO aux_sym_5952 h_step_27684
    · exact exists_of_valuation_derivation_lem hL D u h_step_49137 S.aux_sym_6643 S.δ0 q0 h_step_41701 S.aux_sym_1668 hF0 S.aux_sym_4058 h_step_16022 aux_sym_5944 hO aux_sym_5952 h_step_27684
  have aux_sym_4595 := of_derivation_lem_56 hL D u h_step_49137 S q0 q hB hF0 hF h_step_16022 aux_sym_5944 η hS aux_sym_5952
  have aux_sym_1515 : ∀ m : Fin 4, m ≠ 0 → S.aux_sym_6643 (aux_sym_3966 u η m) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u :=
    fun m hm => eq_of_valuation_derivation_lem_263 D u h_step_49137 S.aux_sym_6643 S.δ0 η hS aux_sym_5944 aux_sym_5952 m hm
  have h_step_12408 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u ≠ 0 := (hL.2.1 K F D u h_step_49137 S.aux_sym_6643 S.δ0 q0 h_step_41701 S.aux_sym_1668 hF0).1
  have hg0 : ∀ m : Fin 4, m ≠ 0 → aux_sym_3966 u η m ≠ 0 := fun m hm h =>
    h_step_12408 (by rw [← aux_sym_1515 m hm, h, map_zero])
  have hη : η ≠ 0 := fun h => hg0 1 (by decide) (by simp [aux_sym_3966, h])
  have hR : ∀ d, aux_sym_5734 D (S.w d) (S.δ d) u ≠ 0 := fun d =>
    (hL.2.1 K F D u h_step_49137 (S.w d) (S.δ d) (q d) (aux_lt_lem_393 S d) (S.ap d) (hF d)).1
  have hC : ∀ d, aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) = aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u) :=
    hL.2.2.1 K F D u h_step_49137 S q0 q hB hF0 hF
  have hgV : ∀ m : Fin 4, m ≠ 0 → ∀ w : Valuation F Γ, w (aux_sym_3966 u η m) ≤ V w u η := by
    intro m hm w
    have hmax : w (u 0 + u m) ≤ max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      fin_cases m
      · exact absurd rfl hm
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    simp only [aux_sym_3966, V, map_mul, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hmax 14)
  have hV : ∀ d, V (S.w d) u η ≤ aux_sym_5734 D (S.w d) (S.δ d) u := by
    intro d
    by_cases hz : auxDef_5698 D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨h_step_30755, hS', h_step_27032, hep⟩ := valuation_eq_of_derivation_lem D S q u η i h_step_49137 hS aux_sym_4595
      have h_step_54753 := (hep (S.w d)).1
      have hsym := hL.2.1 K F D u h_step_49137 (S.w d) (S.δ d) (q d) (aux_lt_lem_393 S d) (S.ap d) (hF d)
      have h_step_33385 :=
        hL.2.1 K F D (aux_sym_7863 i u) h_step_30755 (S.w d) (S.δ d) (q d) (aux_lt_lem_393 S d) (S.ap d) (hF d)
      have hn : aux_sym_6 D (S.w d) (aux_sym_7863 i u) < aux_sym_2 D (S.w d) (aux_sym_7863 i u) := by rw [h_step_54753]; exact hi
      have h_step_10213 : aux_sym_5734 D (S.w d) (S.δ d) u = aux_sym_5278 D (S.w d) (S.δ d) (aux_sym_7863 i u) := by
        rw [← hsym.2.1 (Equiv.swap 1 i.succ)]
        exact h_step_33385.2.2 hn
      rw [h_step_10213, ← (hep (S.w d)).2]
      by_cases hN : aux_sym_7087 D (S.w d) (aux_sym_7863 i u)
      · exact le_of_derivation_lem_61 (aux_sym_7863 i u) h_step_30755 S η hS' d hN
          (le_of_derivation_lem_128 hL D (aux_sym_7863 i u) h_step_30755 S q hF η hS' h_step_27032 d hN)
      · exact le_of_derivation_lem_107 (aux_sym_7863 i u) h_step_30755 S η hS' d hn hN
    · refine (le_of_derivation_lem_19 u h_step_49137 S η hS d).trans ?_
      unfold aux_sym_5734
      rw [dif_neg hz]
      exact pow_le_pow_left' (le_max_left _ _) 14
  have hle : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (aux_sym_3966 u η m) ≤ aux_sym_5734 D (S.w d) (S.δ d) u :=
    fun m hm d => (hgV m hm _).trans (hV d)
  have h_step_44231 : ∀ m : Fin 4, m ≠ 0 → ∀ d, AuxNs336 u S d ≤ aux_sym_9748 (S.w d (aux_sym_3966 u η m)) :=
    fun m hm d => aux_sym_2127 u S d _ (hg0 m hm) (hR d) (by rw [S.size, aux_sym_1515 m hm, hC])
      (hle m hm d)
  refine ⟨aux_lem_1670 u S (aux_sym_3966 u η 1) (h_step_44231 1 (by decide)), fun aux_sym_10493 => ?_⟩
  have aux_sym_1338 : ∀ m : Fin 4, m ≠ 0 → ∀ d, aux_sym_9748 (S.w d (aux_sym_3966 u η m)) = 0 := by
    intro m hm
    refine aux_sym_8994 S _ fun d => ?_
    have := h_step_44231 m hm d
    rwa [aux_sym_10493 d] at this
  have heqR : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (aux_sym_3966 u η m) = aux_sym_5734 D (S.w d) (S.δ d) u := by
    intro m hm d
    refine le_antisymm (hle m hm d) ?_
    rw [aux_sym_85 (hR d) (by simpa using hg0 m hm)]
    refine Or.inr ⟨by rw [S.size, aux_sym_1515 m hm, hC], ?_⟩
    rw [aux_sym_1338 m hm d]
    exact (aux_sym_10493 d).ge
  have h_step_19167 : ∀ d i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l) := fun d =>
    ne_of_valuation_sum_lem (S.w d) u η h_step_49137.eq hη h_step_49137.off fun m hm =>
      le_antisymm (hgV m hm _) ((hV d).trans (heqR m hm d).ge)
  exact ⟨fun d => of_derivation_lem_134 u h_step_49137 S η hS d (h_step_19167 d), fun _ => h_step_19167⟩

end aux_sym_5167.aux_sym_6426
