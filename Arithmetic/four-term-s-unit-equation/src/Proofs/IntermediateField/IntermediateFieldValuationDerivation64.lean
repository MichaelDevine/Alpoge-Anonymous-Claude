import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField


namespace AuxNs6902

def derivationDef_132 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6

theorem aux_le_lem_4283 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ')
    (hle : γ ≤ γ') : aux_sym_9748 γ' ≤ aux_sym_9748 γ := by
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748
  rw [dif_neg h0] at hl ⊢
  rw [dif_neg h1] at hl ⊢
  have h := (WithZero.unzero_le_unzero h0 h1).2 hle
  have h' : Multiplicative.toAdd (WithZero.unzero h0) ≤
      Multiplicative.toAdd (WithZero.unzero h1) := Multiplicative.toAdd_le.2 h
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h2)
  · linarith

theorem aux_eq_lem_15830 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ')
    (ho : aux_sym_9748 γ = aux_sym_9748 γ') : γ = γ' := by
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748 at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem eq_of_derivation_lem_62 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (g : F) (h : ∀ d, S.w d g ≤ S.aux_sym_6643 g) : ∀ d, S.w d g = S.aux_sym_6643 g := by
  intro d
  by_cases hg : g = 0
  · subst hg
    simp
  have hn : ∀ e, S.w e g ≠ 0 := fun e => (Valuation.ne_zero_iff _).2 hg
  have aux_sym_1930 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hpos : ∀ e, 0 ≤ aux_sym_9748 (S.w e g) := by
    intro e
    have := aux_le_lem_4283 (hn e) aux_sym_1930 (S.size e g) (h e)
    rw [S.aux_sym_4058 g] at this
    exact this
  have hfin : Function.HasFiniteSupport fun e => aux_sym_9748 (S.w e g) := S.fin g
  have aux_sym_6647 : aux_sym_9748 (S.w d g) = 0 := by
    have h1 := single_le_finsum d hfin hpos
    rw [S.sum g] at h1
    exact le_antisymm h1 (hpos d)
  exact aux_eq_lem_15830 (hn d) aux_sym_1930 (S.size d g) (by rw [aux_sym_6647, S.aux_sym_4058 g])

theorem aux_lt_lem_1126 {γ : Γ} (h : aux_sym_6360 γ < 0) : γ < 1 := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    simp [aux_sym_6360] at h
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : aux_sym_6360 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [aux_sym_6360, h0]
  rw [hl] at h
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  left
  simpa using h

theorem aux_lt_lem_1092 {γ : Γ} (h0 : γ ≠ 0) (aux_sym_1338 : aux_sym_9748 γ = 0) (h : γ < 1) : aux_sym_6360 γ < 0 := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : aux_sym_6360 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [aux_sym_6360, h0]
  have ho : (ofLex (Multiplicative.toAdd m)).2 = 0 := by
    have e : aux_sym_9748 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
      simp [aux_sym_9748, h0]
    rw [e] at aux_sym_1338
    exact neg_eq_zero.mp aux_sym_1338
  rw [hl]
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · simpa using h
  · simp [ho] at h

theorem lt_of_derivation_lem_47 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {x y : F} (h : S.aux_sym_6643 x < S.aux_sym_6643 y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hy0 : 0 < S.aux_sym_6643 y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have h_step_33282 : 0 < S.w d y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  by_cases hx : x = 0
  · simpa [hx] using h_step_33282
  have hg : S.aux_sym_6643 (x / y) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ hy0).mpr h
  have hg0 : S.aux_sym_6643 (x / y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (div_ne_zero hx hy)
  have hlg := aux_lt_lem_1092 hg0 (S.aux_sym_4058 _) hg
  rw [← S.size d] at hlg
  have hd := aux_lt_lem_1126 hlg
  rw [Valuation.map_div] at hd
  exact (div_lt_one₀ h_step_33282).mp hd

theorem eq_of_valuation_lem_205 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold aux_sym_4
  refine le_antisymm (Finset.sup_le fun k _ => ?_) ?_
  · fin_cases k <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem lt_of_derivation_lem_75 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hem : aux_sym S.aux_sym_6643 c < 1) :
    aux_sym (S.w d) c < 1 ∧ aux_sym (S.w d) (aux_sym_648 c) = 1 := by
  have aux_sym_6804 : 0 < aux_sym_4 S.aux_sym_6643 c := by
    rw [eq_of_valuation_lem_205]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have aux_sym_3145 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) := by
    have h : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < aux_sym_4 S.aux_sym_6643 c := (div_lt_one₀ aux_sym_6804).mp hem
    rw [eq_of_valuation_lem_205] at h
    by_contra h'
    rw [max_eq_left (not_lt.mp h')] at h
    exact lt_irrefl _ h
  obtain ⟨j, hj, h_step_3397⟩ : ∃ j, S.aux_sym_6643 (c j) = max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) ∧
      ∀ v : Valuation F Γ, v (c j) ≤ max (v (c 2)) (v (c 3)) := by
    rcases le_total (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have aux_sym_6653 := lt_of_derivation_lem_47 S d (x := c 0) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_left _ _) aux_sym_3145)
  have aux_sym_1538 := lt_of_derivation_lem_47 S d (x := c 1) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_right _ _) aux_sym_3145)
  have hlt : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) :=
    lt_of_lt_of_le (max_lt aux_sym_6653 aux_sym_1538) (h_step_3397 _)
  have h_step_3918 : aux_sym_4 (S.w d) c = max (S.w d (c 2)) (S.w d (c 3)) := by
    rw [eq_of_valuation_lem_205, max_eq_right hlt.le]
  have hpos : 0 < max (S.w d (c 2)) (S.w d (c 3)) := lt_of_le_of_lt zero_le hlt
  constructor
  · unfold aux_sym
    rw [h_step_3918]
    exact (div_lt_one₀ hpos).mpr hlt
  · have h_step_30052 : aux_sym_4 (S.w d) (aux_sym_648 c) = aux_sym_4 (S.w d) c := by
      rw [eq_of_valuation_lem_205, eq_of_valuation_lem_205 (S.w d) c, max_comm]
      simp [aux_sym_648]
    unfold aux_sym
    rw [h_step_30052, h_step_3918]
    simp only [aux_sym_648]
    exact div_self hpos.ne'


theorem alg_hom_lt_of_derivation_lem_17 (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (i : Fin 3) (s : Bool)
    (hs : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a))) (d : S.Dir) :
    S.w d 2 < 1 ∧ ∃ s', aux_sym_644 D (S.w d) (S.δ d) (aux_sym_389 s' (aux_sym_425 (algebraMap K F z) i a)) ∧
      aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) =
        aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_389 s' (aux_sym_425 (algebraMap K F z) i a)) ∧
      aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) =
        auxDef_5415 D (S.w d) (S.δ d) (aux_sym_389 s' (aux_sym_425 (algebraMap K F z) i a)) ∧
      (aux_sym S.aux_sym_6643 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) < 1 → s' = s) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw0 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have hw : S.w d 2 < 1 := by
    have h := lt_of_derivation_lem_47 S d (x := 2) (y := 1) (by simpa using S.small)
    simpa using h
  obtain ⟨s', hs'⟩ := ((hT K F D S a z 1 hz ha).2 d).2.2 i ⟨s, hs⟩
  obtain ⟨hxi, aux_sym_9403, -⟩ :=
    (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hw (S.ap d) hζ ha (i, s')).2 hs'
  refine ⟨hw, s', hs', hxi, aux_sym_9403, fun hem => ?_⟩
  by_contra aux_sym_8036
  have hacc : ∀ b : Fin 4 → F, aux_sym_648 (aux_sym_648 b) = b := by
    intro b
    funext j
    fin_cases j <;> rfl
  have h_step_4318 : aux_sym_389 s' (aux_sym_425 (algebraMap K F z) i a) =
      aux_sym_648 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) := by
    cases s <;> cases s' <;> simp [aux_sym_389, hacc] at aux_sym_8036 ⊢
  have h_step_2799 := (hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) hw0 S.aux_sym_1668 hζ ha (i, s)).1
  obtain ⟨hlt, heq⟩ := lt_of_derivation_lem_75 S d (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) h_step_2799.ne hem
  have hR : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_648 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a))) := by
    rw [← h_step_4318]; exact hs'
  unfold aux_sym_644 at hR
  split_ifs at hR with h
  · rw [heq] at h
    exact lt_irrefl _ h
  · rw [hacc] at hR
    rw [hR.1] at hlt
    exact lt_irrefl _ hlt

theorem aux_eq_lem_16268 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold aux_sym_6360; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem aux_eq_lem_8393 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold aux_sym_9748; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem aux_lt_lem_235 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [aux_eq_lem_16268, aux_eq_lem_16268] at h
  rw [WithZero.coe_lt_coe]
  show Multiplicative.toAdd u < Multiplicative.toAdd v
  exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem aux_le_lem_762 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [aux_eq_lem_16268, aux_eq_lem_16268]
  rw [WithZero.coe_le_coe] at h
  change Multiplicative.toAdd u ≤ Multiplicative.toAdd v at h
  rcases Prod.Lex.le_iff.1 h with h' | h'
  · exact h'.le
  · exact h'.1.le

theorem aux_lt_lem_466 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : aux_sym_9748 x = aux_sym_9748 y) (h : x < y) :
    aux_sym_6360 x < aux_sym_6360 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [aux_eq_lem_16268, aux_eq_lem_16268]
  rw [aux_eq_lem_8393, aux_eq_lem_8393, neg_inj] at ho
  rw [WithZero.coe_lt_coe] at h
  change Multiplicative.toAdd u < Multiplicative.toAdd v at h
  rcases Prod.Lex.lt_iff.1 h with h' | h'
  · exact h'
  · exact absurd h'.2 (by rw [ho]; exact lt_irrefl _)

theorem aux_eq_lem_936 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, aux_eq_lem_16268, aux_eq_lem_16268, aux_eq_lem_16268,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem aux_eq_lem_11980 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, aux_eq_lem_16268]
    rfl
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_936 (pow_ne_zero n hx) hx, ih]
    push_cast; ring

theorem aux_eq_lem_8469 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (max x y) = max (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (aux_le_lem_762 hx hy h)]
  · rw [max_eq_left h, max_eq_left (aux_le_lem_762 hy hx h)]

theorem aux_eq_lem_12233 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (min x y) = min (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (aux_le_lem_762 hx hy h)]
  · rw [min_eq_right h, min_eq_right (aux_le_lem_762 hy hx h)]

theorem lt_of_valuation_lem_178 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    0 < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) :=
  lt_min (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0))) (le_max_left _ _))
    (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 2))) (le_max_left _ _))

theorem iff_of_valuation_lem_21 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    aux_sym_5 w b < aux_sym_43 w b ^ 8 ↔
      w (aux_sym_246 b) < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 := by
  have hA : 0 < aux_sym_4 w b :=
    lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0)))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  unfold aux_sym_5 aux_sym_43
  rw [div_pow]
  exact div_lt_div_iff_of_pos_right (pow_pos hA 8)

theorem of_valuation_lem_29 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    aux_sym_6360 (min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3)))) =
      min (max (aux_sym_6360 (w (b 0))) (aux_sym_6360 (w (b 1)))) (max (aux_sym_6360 (w (b 2))) (aux_sym_6360 (w (b 3)))) := by
  have h : ∀ j, w (b j) ≠ 0 := fun j => (map_ne_zero w).2 (hb j)
  rw [aux_eq_lem_12233, aux_eq_lem_8469 (h 0) (h 1), aux_eq_lem_8469 (h 2) (h 3)]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem lt_of_derivation_lem_38 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0) (h : aux_sym_5 S.aux_sym_6643 b < aux_sym_43 S.aux_sym_6643 b ^ 8)
    (d : S.Dir) : aux_sym_5 (S.w d) b < aux_sym_43 (S.w d) b ^ 8 := by
  have hM : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 ≠ 0 :=
    fun w => pow_ne_zero 8 (ne_of_gt (lt_of_valuation_lem_178 w b hb))
  rw [iff_of_valuation_lem_21 _ b hb] at h ⊢
  by_cases hbe : aux_sym_246 b = 0
  · rw [hbe, map_zero]
    exact zero_lt_iff.2 (hM _)
  have h0 : S.aux_sym_6643 (aux_sym_246 b) ≠ 0 := (map_ne_zero _).2 hbe
  have hd : S.w d (aux_sym_246 b) ≠ 0 := (map_ne_zero _).2 hbe
  obtain ⟨i, hi⟩ : ∃ i, min (max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1))) (max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3))) =
      S.aux_sym_6643 (b i) := by
    rcases max_choice (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) with h1 | h1 <;>
    rcases max_choice (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) with h2 | h2 <;>
    rcases min_choice (max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1))) (max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3))) with
      h3 | h3 <;> rw [h3] <;>
    first | exact ⟨0, h1⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2⟩ | exact ⟨3, h2⟩
  have ho : aux_sym_9748 (S.aux_sym_6643 (aux_sym_246 b)) =
      aux_sym_9748 (min (max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1))) (max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3))) ^ 8) := by
    rw [hi, ← map_pow, S.aux_sym_4058, S.aux_sym_4058]
  have aux_sym_7333 : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ≠ 0 :=
    fun w => ne_of_gt (lt_of_valuation_lem_178 w b hb)
  have hl := aux_lt_lem_466 h0 (hM _) ho h
  apply aux_lt_lem_235 hd (hM _)
  rw [aux_eq_lem_11980 (aux_sym_7333 _), of_valuation_lem_29 _ b hb] at hl ⊢
  simp only [S.size]
  exact hl

theorem aux_lt_lem_207 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [aux_sym_6360, aux_sym_6360, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem aux_lt_lem_488 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : aux_sym_9748 γ = aux_sym_9748 γ')
    (hlt : γ < γ') : aux_sym_6360 γ < aux_sym_6360 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [aux_sym_9748, aux_sym_9748, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at ho
  rw [aux_sym_6360, aux_sym_6360, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd (neg_injective ho) hlt.ne

theorem lt_of_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.aux_sym_6643 x < S.aux_sym_6643 y) (d : S.Dir) : S.w d x < S.w d y := by
  apply aux_lt_lem_207 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy)
  rw [S.size, S.size]
  exact aux_lt_lem_488 (S.aux_sym_6643.ne_zero_iff.mpr hx) (S.aux_sym_6643.ne_zero_iff.mpr hy)
    ((S.aux_sym_4058 x).trans (S.aux_sym_4058 y).symm) h

theorem eq_of_valuation_lem_226 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : v (c 0) < max (v (c 2)) (v (c 3)))
    (h1 : v (c 1) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have key : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hb : v (c 2 ^ 8 - c 3 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    rw [key]
    calc v (c 0 ^ 8 - c 1 ^ 8) ≤ max (v (c 0 ^ 8)) (v (c 1 ^ 8)) := v.map_sub _ _
      _ < _ := by
        rw [v.map_pow, v.map_pow]
        exact max_lt (pow_lt_pow_left₀ h0 zero_le' (by norm_num))
          (pow_lt_pow_left₀ h1 zero_le' (by norm_num))
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h_step_21241 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_right h_step_21241, v.map_pow, max_eq_right h.le] at hb
    exact lt_irrefl _ hb
  · exact h
  · exfalso
    have h_step_21241 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_left h_step_21241, v.map_pow, max_eq_left h.le] at hb
    exact lt_irrefl _ hb

theorem eq_of_derivation_lem_756 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : aux_sym S.aux_sym_6643 c < 1) (d : S.Dir) :
    S.w d (c 3) = aux_sym_4 (S.w d) c ∧ S.w d (c 2) = S.w d (c 3) := by
  have hx : ∀ j, S.aux_sym_6643 (c j) ≠ 0 := fun j => S.aux_sym_6643.ne_zero_iff.mpr (hc j)
  have hnA : 0 < aux_sym_4 S.aux_sym_6643 c := lt_of_lt_of_le (zero_lt_iff.mpr (hx 3))
    (Finset.le_sup (f := fun i => S.aux_sym_6643 (c i)) (Finset.mem_univ 3))
  have hm : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < aux_sym_4 S.aux_sym_6643 c := by
    have h := hem
    rw [aux_sym] at h
    exact lt_of_not_ge fun h' => (not_le.mpr h) ((one_le_div₀ hnA).mpr h')
  have hsup : aux_sym_4 S.aux_sym_6643 c ≤
      max (max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1))) (max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3))) := by
    unfold aux_sym_4
    apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  have h23 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) := by
    have h := lt_of_lt_of_le hm hsup
    rcases le_total (max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1))) (max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3))) with h' | h'
    · rwa [max_eq_right h'] at h
    · rw [max_eq_left h'] at h
      exact absurd h (lt_irrefl _)
  have e0 := eq_of_valuation_lem_226 S.aux_sym_6643 c heq (lt_of_le_of_lt (le_max_left _ _) h23)
    (lt_of_le_of_lt (le_max_right _ _) h23)
  rw [e0, max_self] at h23
  have aux_sym_7933 : S.w d (c 0) < S.w d (c 3) :=
    lt_of_derivation_lem_3 S (hc 0) (hc 3) (lt_of_le_of_lt (le_max_left _ _) h23) d
  have l1 : S.w d (c 1) < S.w d (c 3) :=
    lt_of_derivation_lem_3 S (hc 1) (hc 3) (lt_of_le_of_lt (le_max_right _ _) h23) d
  have e := eq_of_valuation_lem_226 (S.w d) c heq (lt_of_lt_of_le aux_sym_7933 (le_max_right _ _))
    (lt_of_lt_of_le l1 (le_max_right _ _))
  refine ⟨le_antisymm (Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ 3)) ?_, e⟩
  apply Finset.sup_le
  intro j _
  fin_cases j
  · exact aux_sym_7933.le
  · exact l1.le
  · exact e.le
  · exact le_rfl

theorem aux_eq_lem_2368 {γ : Γ} (h : γ ≠ 0) : ∃ u : Multiplicative (ℝ ×ₗ ℤ), γ = u := by
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨u, hu.symm⟩

theorem aux_eq_lem_14575 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold aux_sym_6360
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem aux_eq_lem_11222 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem aux_eq_lem_6170 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_6360 (γ * γ') = aux_sym_6360 γ + aux_sym_6360 γ' := by
  obtain ⟨u, rfl⟩ := aux_eq_lem_2368 h
  obtain ⟨v, rfl⟩ := aux_eq_lem_2368 h'
  rw [← WithZero.coe_mul, aux_eq_lem_14575, aux_eq_lem_14575, aux_eq_lem_14575,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem aux_eq_lem_667 {γ : Γ} (h : γ ≠ 0) : aux_sym_6360 γ⁻¹ = -aux_sym_6360 γ := by
  obtain ⟨u, rfl⟩ := aux_eq_lem_2368 h
  rw [← WithZero.coe_inv, aux_eq_lem_14575, aux_eq_lem_14575, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem aux_eq_lem_1069 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_6360 (γ / γ') = aux_sym_6360 γ - aux_sym_6360 γ' := by
  rw [div_eq_mul_inv, aux_eq_lem_6170 h (inv_ne_zero h'), aux_eq_lem_667 h',
    sub_eq_add_neg]

theorem aux_eq_lem_8359 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : aux_sym_6360 (γ ^ n) = n * aux_sym_6360 γ := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [← WithZero.coe_one, aux_eq_lem_14575]
    rfl
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_6170 (pow_ne_zero n h) h, ih]
    push_cast
    ring

theorem aux_le_lem_5358 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    aux_sym_6360 γ ≤ aux_sym_6360 γ' := by
  obtain ⟨u, rfl⟩ := aux_eq_lem_2368 h
  obtain ⟨v, rfl⟩ := aux_eq_lem_2368 h'
  rw [aux_eq_lem_14575, aux_eq_lem_14575]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at hl
  rcases hl with hl | hl
  · exact hl.le
  · exact hl.1.le

theorem aux_lt_lem_656 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  obtain ⟨u, rfl⟩ := aux_eq_lem_2368 h
  obtain ⟨v, rfl⟩ := aux_eq_lem_2368 h'
  rw [aux_eq_lem_14575, aux_eq_lem_14575] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem aux_lt_lem_249 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : aux_sym_9748 γ = aux_sym_9748 γ')
    (hl : γ < γ') : aux_sym_6360 γ < aux_sym_6360 γ' := by
  obtain ⟨u, rfl⟩ := aux_eq_lem_2368 h
  obtain ⟨v, rfl⟩ := aux_eq_lem_2368 h'
  rw [aux_eq_lem_14575, aux_eq_lem_14575]
  rw [aux_eq_lem_11222, aux_eq_lem_11222, neg_inj] at ho
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hl
  rcases hl with hl | hl
  · exact hl
  · exact absurd ho (ne_of_lt hl.2)

theorem aux_eq_lem_14718 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_6360 (max γ γ') = max (aux_sym_6360 γ) (aux_sym_6360 γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [max_eq_right hl, max_eq_right (aux_le_lem_5358 h h' hl)]
  · rw [max_eq_left hl, max_eq_left (aux_le_lem_5358 h' h hl)]

theorem aux_eq_lem_831 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_6360 (min γ γ') = min (aux_sym_6360 γ) (aux_sym_6360 γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [min_eq_left hl, min_eq_left (aux_le_lem_5358 h h' hl)]
  · rw [min_eq_right hl, min_eq_right (aux_le_lem_5358 h' h hl)]

theorem aux_eq_zero_lem_1604 : aux_sym_6360 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, aux_eq_lem_14575]
  rfl

theorem aux_eq_zero_lem_2102 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, aux_eq_lem_11222]
  rfl

theorem aux_eq_lem_16183 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_9748 (γ * γ') = aux_sym_9748 γ + aux_sym_9748 γ' := by
  obtain ⟨u, rfl⟩ := aux_eq_lem_2368 h
  obtain ⟨v, rfl⟩ := aux_eq_lem_2368 h'
  rw [← WithZero.coe_mul, aux_eq_lem_11222, aux_eq_lem_11222, aux_eq_lem_11222,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem aux_eq_lem_5812 {γ : Γ} (h : γ ≠ 0) : aux_sym_9748 γ⁻¹ = -aux_sym_9748 γ := by
  obtain ⟨u, rfl⟩ := aux_eq_lem_2368 h
  rw [← WithZero.coe_inv, aux_eq_lem_11222, aux_eq_lem_11222, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem aux_eq_zero_lem_2111 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : aux_sym_9748 γ = 0)
    (ho' : aux_sym_9748 γ' = 0) : aux_sym_9748 (γ / γ') = 0 := by
  rw [div_eq_mul_inv, aux_eq_lem_16183 h (inv_ne_zero h'), aux_eq_lem_5812 h', ho, ho']
  rfl

theorem aux_eq_zero_lem_519 {γ : Γ} (h : γ ≠ 0) (ho : aux_sym_9748 γ = 0) (n : ℕ) : aux_sym_9748 (γ ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, aux_eq_zero_lem_2102]
  | succ n ih => rw [pow_succ, aux_eq_lem_16183 (pow_ne_zero n h) h, ih, ho]; rfl

theorem aux_eq_zero_lem_735 {γ γ' : Γ} (ho : aux_sym_9748 γ = 0) (ho' : aux_sym_9748 γ' = 0) :
    aux_sym_9748 (max γ γ') = 0 := by
  rcases max_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem aux_eq_zero_lem_766 {γ γ' : Γ} (ho : aux_sym_9748 γ = 0) (ho' : aux_sym_9748 γ' = 0) :
    aux_sym_9748 (min γ γ') = 0 := by
  rcases min_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem aux_ne_zero_lem_361 {γ γ' : Γ} (h : γ ≠ 0) : max γ γ' ≠ 0 := by
  intro h'
  have := le_max_left γ γ'
  rw [h'] at this
  exact h (le_antisymm this zero_le)

theorem aux_ne_zero_lem_669 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : min γ γ' ≠ 0 := by
  rcases min_choice γ γ' with e | e <;> rw [e] <;> assumption

theorem eq_of_valuation_lem_151 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : aux_sym_6360 (w (x * y)) = aux_sym_6360 (w x) + aux_sym_6360 (w y) := by
  rw [map_mul, aux_eq_lem_6170 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem eq_of_valuation_lem_174 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : aux_sym_6360 (w (x / y)) = aux_sym_6360 (w x) - aux_sym_6360 (w y) := by
  rw [map_div₀, aux_eq_lem_1069 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem eq_of_valuation_lem_454 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0)
    (n : ℕ) : aux_sym_6360 (w (x ^ n)) = n * aux_sym_6360 (w x) := by
  rw [map_pow, aux_eq_lem_8359 ((Valuation.ne_zero_iff w).2 hx)]

theorem eq_of_valuation_lem_99 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold aux_sym_4
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]
  rw [max_assoc]
  try rfl

theorem eq_of_valuation_lem_275 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := by
  rw [eq_of_valuation_lem_99, eq_of_valuation_lem_99]
  exact max_comm _ _

theorem eq_of_derivation_lem_744 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  simp only [Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  try ring

theorem eq_of_derivation_lem_458 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  unfold lam aux_sym_68
  field_simp
  try ring

theorem of_derivation_lem_115 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0) :
    D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8) =
      2 ^ 3 * (c 0 ^ 7 * aux_sym_68 D c 1 0 / (c 1 * aux_sym_246 c)) + 2 ^ 3 * (aux_sym_68 D c 3 1 / (c 1 * c 3)) := by
  unfold aux_sym_246
  rw [Derivation.leibniz_div, map_sub, eq_of_derivation_lem_744, eq_of_derivation_lem_744,
    eq_of_derivation_lem_744]
  simp only [smul_eq_mul]
  unfold aux_sym_68
  field_simp
  try ring

theorem eq_of_derivation_lem_535 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h3 : c 3 ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hbe : aux_sym_246 c ≠ 0) :
    D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8) = 2 ^ 3 * c 2 ^ 7 * aux_sym_68 D c 3 2 / (c 3 * aux_sym_246 c) := by
  have e : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by unfold aux_sym_246; linear_combination heq
  rw [e] at hbe ⊢
  rw [Derivation.leibniz_div, map_sub, eq_of_derivation_lem_744, eq_of_derivation_lem_744]
  simp only [smul_eq_mul]
  unfold aux_sym_68
  field_simp
  try ring

theorem of_derivation_lem_295 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ' g h - symbol D δ g h =
      (δ' g - δ g - φ * D g) / g * (D h / h) - (δ' h - δ h - φ * D h) / h * (D g / g) := by
  unfold symbol
  field_simp
  try ring

theorem le_of_valuation_lem_165 {F : Type} [Field F] (w : Valuation F Γ) (P ex x Z : F) (hx : x ≠ 0)
    (he : w ex ≤ w 2 * w x) : w (P * (ex / x * Z)) ≤ w (P * 2 * Z) := by
  have hx' : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  have h1 : w ex / w x ≤ w 2 := by
    calc w ex / w x ≤ w 2 * w x / w x := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' he le_rfl
      _ = w 2 := by rw [mul_div_assoc, div_self hx', mul_one]
  rw [map_mul, map_mul, map_div₀, map_mul, map_mul]
  calc w P * (w ex / w x * w Z) ≤ w P * (w 2 * w Z) :=
        mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
    _ = w P * w 2 * w Z := by rw [mul_assoc]

theorem ne_zero_of_valuation_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0) (h2 : (2 : F) ≠ 0) (aux_sym_5848 : w 2 < 1) (hc : ∀ j, c j ≠ 0)
    (hbe : aux_sym_246 c ≠ 0) (hp : aux_sym_68 D c 0 1 ≠ 0) (hp' : aux_sym_68 D c 2 3 ≠ 0) (hX : X ≠ 0)
    (hR : aux_sym_644 D w δ c) (hz : aux_sym_2658 D w δ c = X ^ 2) (hI : aux_sym_5 w c < aux_sym_43 w c ^ 8) :
    ∃ E : Γ, E ≠ 0 ∧ (∀ i j, w (aux_sym_68 D c i j) ≤ E) ∧
      max (aux_sym_6360 (w (aux_sym_68 D c 0 1))) (aux_sym_6360 (w (aux_sym_68 D c 2 3))) + aux_sym_6360 E - 4 * aux_sym_6360 (aux_sym_4 w c) ≤ aux_sym_6360 X ∧
      2 * aux_sym_6360 E + aux_sym_6360 (w (aux_sym_246 c)) - 6 * aux_sym_6360 (aux_sym_4 w c) -
        6 * min (max (aux_sym_6360 (w (c 0))) (aux_sym_6360 (w (c 1)))) (max (aux_sym_6360 (w (c 2))) (aux_sym_6360 (w (c 3)))) <
        aux_sym_6360 X ∧
      aux_sym_6360 (w (aux_sym_246 c)) <
        8 * min (max (aux_sym_6360 (w (c 0))) (aux_sym_6360 (w (c 1)))) (max (aux_sym_6360 (w (c 2))) (aux_sym_6360 (w (c 3)))) := by
  have aux_sym_6589 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2) :=
    ⟨_, rfl⟩
  have h_step_29637 : ∀ i j, w (aux_sym_68 D c i j) ≤ E := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_step_4308 : E ≠ 0 := by
    intro h
    have := h_step_29637 0 1
    rw [h] at this
    exact aux_sym_6589 hp (le_antisymm this zero_le)
  have aux_sym_7333 : max (w (c 0)) (w (c 1)) ≠ 0 := aux_ne_zero_lem_361 (aux_sym_6589 (hc 0))
  have aux_sym_6804 : max (w (c 2)) (w (c 3)) ≠ 0 := aux_ne_zero_lem_361 (aux_sym_6589 (hc 2))
  have h_step_32708 : aux_sym_6360 (max (w (c 0)) (w (c 1))) = max (aux_sym_6360 (w (c 0))) (aux_sym_6360 (w (c 1))) :=
    aux_eq_lem_14718 (aux_sym_6589 (hc 0)) (aux_sym_6589 (hc 1))
  have h_step_30310 : aux_sym_6360 (max (w (c 2)) (w (c 3))) = max (aux_sym_6360 (w (c 2))) (aux_sym_6360 (w (c 3))) :=
    aux_eq_lem_14718 (aux_sym_6589 (hc 2)) (aux_sym_6589 (hc 3))
  have h_step_455 : aux_sym_9748 (max (w (c 0)) (w (c 1))) = 0 := aux_eq_zero_lem_735 (aux_sym_1338 _) (aux_sym_1338 _)
  have h_step_10895 : aux_sym_9748 (max (w (c 2)) (w (c 3))) = 0 := aux_eq_zero_lem_735 (aux_sym_1338 _) (aux_sym_1338 _)
  have hT : aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
    eq_of_valuation_lem_99 w c
  have aux_sym_4786 : aux_sym_4 w c ≠ 0 := by rw [hT]; exact aux_ne_zero_lem_361 aux_sym_7333
  have h_step_7433 : aux_sym_9748 (aux_sym_4 w c) = 0 := by rw [hT]; exact aux_eq_zero_lem_735 h_step_455 h_step_10895
  have h_step_12053 : aux_sym_6360 (aux_sym_4 w c) = max (max (aux_sym_6360 (w (c 0))) (aux_sym_6360 (w (c 1))))
      (max (aux_sym_6360 (w (c 2))) (aux_sym_6360 (w (c 3)))) := by
    rw [hT, aux_eq_lem_14718 aux_sym_7333 aux_sym_6804, h_step_32708, h_step_30310]
  have h_step_20981 : aux_sym_2 D w c ≠ 0 := by
    unfold aux_sym_2; rw [← hE]; exact div_ne_zero h_step_4308 (pow_ne_zero _ aux_sym_4786)
  have hep : aux_sym_6360 (aux_sym_2 D w c) = aux_sym_6360 E - 2 * aux_sym_6360 (aux_sym_4 w c) := by
    unfold aux_sym_2
    rw [← hE, aux_eq_lem_1069 h_step_4308 (pow_ne_zero _ aux_sym_4786), aux_eq_lem_8359 aux_sym_4786]
    push_cast; ring
  have h_step_10526 : aux_sym_6 D w c ≠ 0 := by
    unfold aux_sym_6; exact div_ne_zero (aux_ne_zero_lem_361 (aux_sym_6589 hp)) (pow_ne_zero _ aux_sym_4786)
  have hnn : aux_sym_6360 (aux_sym_6 D w c) =
      max (aux_sym_6360 (w (aux_sym_68 D c 0 1))) (aux_sym_6360 (w (aux_sym_68 D c 2 3))) - 2 * aux_sym_6360 (aux_sym_4 w c) := by
    unfold aux_sym_6
    rw [aux_eq_lem_1069 (aux_ne_zero_lem_361 (aux_sym_6589 hp)) (pow_ne_zero _ aux_sym_4786),
      aux_eq_lem_14718 (aux_sym_6589 hp) (aux_sym_6589 hp'), aux_eq_lem_8359 aux_sym_4786]
    push_cast; ring
  have h_step_53090 : aux_sym_5 w c ≠ 0 := by unfold aux_sym_5; exact div_ne_zero (aux_sym_6589 hbe) (pow_ne_zero _ aux_sym_4786)
  have hnb : aux_sym_6360 (aux_sym_5 w c) = aux_sym_6360 (w (aux_sym_246 c)) - 8 * aux_sym_6360 (aux_sym_4 w c) := by
    unfold aux_sym_5
    rw [aux_eq_lem_1069 (aux_sym_6589 hbe) (pow_ne_zero _ aux_sym_4786), aux_eq_lem_8359 aux_sym_4786]
    push_cast; ring
  have h_step_30738 : aux_sym_9748 (aux_sym_5 w c) = 0 := by
    unfold aux_sym_5
    exact aux_eq_zero_lem_2111 (aux_sym_6589 hbe) (pow_ne_zero _ aux_sym_4786) (aux_sym_1338 _)
      (aux_eq_zero_lem_519 aux_sym_4786 h_step_7433 _)
  have h_step_48665 : aux_sym_43 w c ≠ 0 := by
    unfold aux_sym_43; exact div_ne_zero (aux_ne_zero_lem_669 aux_sym_7333 aux_sym_6804) aux_sym_4786
  have h_step_1681 : aux_sym_9748 (aux_sym_43 w c) = 0 := by
    unfold aux_sym_43
    exact aux_eq_zero_lem_2111 (aux_ne_zero_lem_669 aux_sym_7333 aux_sym_6804) aux_sym_4786
      (aux_eq_zero_lem_766 h_step_455 h_step_10895) h_step_7433
  have aux_sym_9897 : aux_sym_6360 (aux_sym_43 w c) = min (max (aux_sym_6360 (w (c 0))) (aux_sym_6360 (w (c 1))))
      (max (aux_sym_6360 (w (c 2))) (aux_sym_6360 (w (c 3)))) - aux_sym_6360 (aux_sym_4 w c) := by
    unfold aux_sym_43
    rw [aux_eq_lem_1069 (aux_ne_zero_lem_669 aux_sym_7333 aux_sym_6804) aux_sym_4786,
      aux_eq_lem_831 aux_sym_7333 aux_sym_6804, h_step_32708, h_step_30310]
  have h_step_16991 : aux_sym w c ≠ 0 := by unfold aux_sym; exact div_ne_zero aux_sym_7333 aux_sym_4786
  have h_step_55991 : aux_sym_9748 (aux_sym w c) = 0 := by unfold aux_sym; exact aux_eq_zero_lem_2111 aux_sym_7333 aux_sym_4786 h_step_455 h_step_7433
  have h_step_47565 : aux_sym_6360 (aux_sym w c) = max (aux_sym_6360 (w (c 0))) (aux_sym_6360 (w (c 1))) - aux_sym_6360 (aux_sym_4 w c) := by
    unfold aux_sym; rw [aux_eq_lem_1069 aux_sym_7333 aux_sym_4786, h_step_32708]
  have hem : aux_sym_6360 (aux_sym w c) = aux_sym_6360 (aux_sym_43 w c) := by
    unfold aux_sym_644 at hR
    split_ifs at hR with h
    · have h1 := aux_lt_lem_249 h_step_16991 one_ne_zero (by rw [h_step_55991, aux_eq_zero_lem_2102]) h
      rw [aux_eq_zero_lem_1604, h_step_47565, h_step_12053] at h1
      rw [h_step_47565, aux_sym_9897, h_step_12053]
      rcases le_total (max (aux_sym_6360 (w (c 0))) (aux_sym_6360 (w (c 1))))
        (max (aux_sym_6360 (w (c 2))) (aux_sym_6360 (w (c 3)))) with hh | hh
      · rw [min_eq_left hh]
      · rw [max_eq_left hh] at h1; linarith
    · have h1 : 1 ≤ aux_sym w c := not_lt.1 h
      have h_step_48525 := aux_le_lem_5358 one_ne_zero h_step_16991 h1
      rw [aux_eq_zero_lem_1604, h_step_47565, h_step_12053] at h_step_48525
      have h_step_15935 : aux_sym w (aux_sym_648 c) = max (w (c 2)) (w (c 3)) / aux_sym_4 w c := by
        unfold aux_sym; rw [eq_of_valuation_lem_275]; rfl
      have h3 := congrArg aux_sym_6360 (hR.1)
      rw [h_step_15935, aux_eq_zero_lem_1604, aux_eq_lem_1069 aux_sym_6804 aux_sym_4786, h_step_30310, h_step_12053] at h3
      rw [h_step_47565, aux_sym_9897, h_step_12053]
      have hAB : max (aux_sym_6360 (w (c 0))) (aux_sym_6360 (w (c 1))) ≤ max (aux_sym_6360 (w (c 2))) (aux_sym_6360 (w (c 3))) := by
        have := le_max_left (max (aux_sym_6360 (w (c 0))) (aux_sym_6360 (w (c 1))))
          (max (aux_sym_6360 (w (c 2))) (aux_sym_6360 (w (c 3))))
        linarith
      rw [min_eq_left hAB]
  have h_step_54353 : X ^ 2 ≠ 0 := pow_ne_zero _ hX
  have h_step_22516 : (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz]; unfold aux_sym_2658; exact le_max_of_le_left (le_max_left _ _)
  have h_step_22545 : aux_sym_7 D w c ≤ X ^ 2 := by
    rw [← hz]; unfold aux_sym_2658; exact le_max_of_le_left (le_max_right _ _)
  have aux_sym_7635 := aux_le_lem_5358 (pow_ne_zero 2 (mul_ne_zero h_step_10526 h_step_20981)) h_step_54353 h_step_22516
  rw [aux_eq_lem_8359 (mul_ne_zero h_step_10526 h_step_20981), aux_eq_lem_8359 hX,
    aux_eq_lem_6170 h_step_10526 h_step_20981, hnn, hep] at aux_sym_7635
  have h_step_18870 : w 4 ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]; exact aux_sym_6589 (pow_ne_zero _ h2)
  have h_step_50035 : aux_sym_6360 (w 2) < 0 := by
    have := aux_lt_lem_249 (aux_sym_6589 h2) one_ne_zero (by rw [aux_sym_1338, aux_eq_zero_lem_2102]) aux_sym_5848
    rwa [aux_eq_zero_lem_1604] at this
  have h_step_26126 : aux_sym_6360 (w 4) = 2 * aux_sym_6360 (w 2) := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, eq_of_valuation_lem_454 w h2]; push_cast; ring
  have aux_sym_2439 : w 4 * aux_sym w c ^ 8 ≠ 0 := mul_ne_zero h_step_18870 (pow_ne_zero _ h_step_16991)
  have hI' := aux_lt_lem_249 h_step_53090 (pow_ne_zero 8 h_step_48665)
    (by rw [h_step_30738, aux_eq_zero_lem_519 h_step_48665 h_step_1681]) hI
  rw [aux_eq_lem_8359 h_step_48665] at hI'
  push_cast at hI'
  have h_step_54988 : aux_sym_6360 (max (aux_sym_5 w c) (w 4 * aux_sym w c ^ 8)) < 8 * aux_sym_6360 (aux_sym_43 w c) := by
    rw [aux_eq_lem_14718 h_step_53090 aux_sym_2439, aux_eq_lem_6170 h_step_18870 (pow_ne_zero _ h_step_16991),
      aux_eq_lem_8359 h_step_16991, hem, h_step_26126]
    push_cast
    exact max_lt hI' (by linarith)
  have hp0 : aux_sym_7 D w c ≠ 0 := by
    unfold aux_sym_7
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_20981) (pow_ne_zero _ h_step_53090))
      (mul_ne_zero (pow_ne_zero _ h_step_16991) (aux_ne_zero_lem_361 h_step_53090))
  have aux_sym_4725 := aux_le_lem_5358 hp0 h_step_54353 h_step_22545
  unfold aux_sym_7 at aux_sym_4725
  rw [aux_eq_lem_1069 (mul_ne_zero (pow_ne_zero _ h_step_20981) (pow_ne_zero _ h_step_53090))
      (mul_ne_zero (pow_ne_zero _ h_step_16991) (aux_ne_zero_lem_361 h_step_53090)),
    aux_eq_lem_6170 (pow_ne_zero _ h_step_20981) (pow_ne_zero _ h_step_53090),
    aux_eq_lem_6170 (pow_ne_zero _ h_step_16991) (aux_ne_zero_lem_361 h_step_53090),
    aux_eq_lem_8359 h_step_20981, aux_eq_lem_8359 h_step_53090, aux_eq_lem_8359 h_step_16991,
    aux_eq_lem_8359 hX, hem, hep, hnb] at aux_sym_4725
  rw [aux_sym_9897] at h_step_54988 hI'
  rw [aux_sym_9897] at aux_sym_4725
  rw [hnb] at hI'
  push_cast at aux_sym_7635 aux_sym_4725
  refine ⟨E, h_step_4308, h_step_29637, by linarith, by linarith, by linarith⟩

theorem lt_of_derivation_alg_hom_lem_12 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = aux_sym_425 (algebraMap K F z) i a) (h_step_27684 : aux_sym_142 D S.aux_sym_6643 S.δ0 b X)
    (hI : aux_sym_5 S.aux_sym_6643 b < aux_sym_43 S.aux_sym_6643 b ^ 8) (d : S.Dir) :
    S.w d (aux_sym_2142 D (S.δ d) b - aux_sym_2142 D S.δ0 b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_49137 : aux_sym_9970 D b := by
    rw [hb]; exact (hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) aux_sym_5848 S.aux_sym_1668 hz' ha (i, false)).1
  obtain ⟨heq, aux_sym_8036, hoff, h_step_8686⟩ := h_step_49137
  have hbe : aux_sym_246 b ≠ 0 := sub_ne_zero.mpr hoff.1
  have h2 : (2 : F) ≠ 0 := by
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have hX : X ≠ 0 := htop.1.1
  have h_step_51372 : aux_sym_9748 X = 0 := htop.1.2.1
  have aux_sym_6589 : ∀ {x : F}, x ≠ 0 → S.aux_sym_6643 x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).2 hx
  have aux_sym_1338 := S.aux_sym_4058
  have h_step_50035 : aux_sym_6360 (S.aux_sym_6643 2) < 0 := by
    have := aux_lt_lem_249 (aux_sym_6589 h2) one_ne_zero (by rw [aux_sym_1338, aux_eq_zero_lem_2102]) aux_sym_5848
    rwa [aux_eq_zero_lem_1604] at this
  have h_step_50760 : ∃ E : Γ, E ≠ 0 ∧ S.aux_sym_6643 (aux_sym_68 D b 3 1) ≤ E ∧
      max (aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 0 1))) (aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 2 3))) + aux_sym_6360 E - 4 * aux_sym_6360 (aux_sym_4 S.aux_sym_6643 b) ≤
        aux_sym_6360 X ∧
      2 * aux_sym_6360 E + aux_sym_6360 (S.aux_sym_6643 (aux_sym_246 b)) - 6 * aux_sym_6360 (aux_sym_4 S.aux_sym_6643 b) -
        6 * min (max (aux_sym_6360 (S.aux_sym_6643 (b 0))) (aux_sym_6360 (S.aux_sym_6643 (b 1))))
          (max (aux_sym_6360 (S.aux_sym_6643 (b 2))) (aux_sym_6360 (S.aux_sym_6643 (b 3)))) < aux_sym_6360 X ∧
      aux_sym_6360 (S.aux_sym_6643 (aux_sym_246 b)) < 8 * min (max (aux_sym_6360 (S.aux_sym_6643 (b 0))) (aux_sym_6360 (S.aux_sym_6643 (b 1))))
               (max (aux_sym_6360 (S.aux_sym_6643 (b 2))) (aux_sym_6360 (S.aux_sym_6643 (b 3)))) := by
    obtain ⟨s, hRs, h_step_44884, -⟩ := h_step_27684.1
    cases s
    · obtain ⟨E, h_step_4308, h_step_29637, c1, c2, aux_sym_10146⟩ := ne_zero_of_valuation_derivation_lem_6 D S.aux_sym_6643 S.δ0 b X aux_sym_1338 h2 aux_sym_5848 aux_sym_8036 hbe
        (h_step_8686 0 1 (by decide)) (h_step_8686 2 3 (by decide)) hX hRs h_step_44884 hI
      exact ⟨E, h_step_4308, h_step_29637 3 1, c1, c2, aux_sym_10146⟩
    · have h_step_26310 : aux_sym_246 (aux_sym_648 b) = aux_sym_246 b := by
        show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
        linear_combination (-1 : F) * heq
      have h_step_3265 : aux_sym_5 S.aux_sym_6643 (aux_sym_648 b) = aux_sym_5 S.aux_sym_6643 b := by
        unfold aux_sym_5; rw [h_step_26310, eq_of_valuation_lem_275]
      have h_step_39254 : aux_sym_43 S.aux_sym_6643 (aux_sym_648 b) = aux_sym_43 S.aux_sym_6643 b := by
        unfold aux_sym_43; rw [eq_of_valuation_lem_275, min_comm]; rfl
      obtain ⟨E, h_step_4308, h_step_29637, c1, c2, aux_sym_10146⟩ := ne_zero_of_valuation_derivation_lem_6 D S.aux_sym_6643 S.δ0 (aux_sym_648 b) X aux_sym_1338 h2
        aux_sym_5848 (fun j => by fin_cases j <;> exact aux_sym_8036 _) (h_step_26310 ▸ hbe)
        (h_step_8686 2 3 (by decide)) (h_step_8686 0 1 (by decide)) hX hRs h_step_44884
        (by rw [h_step_3265, h_step_39254]; exact hI)
      have e1 : max (aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D (aux_sym_648 b) 0 1))) (aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D (aux_sym_648 b) 2 3))) =
          max (aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 0 1))) (aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 2 3))) := max_comm _ _
      have e2 : min (max (aux_sym_6360 (S.aux_sym_6643 (aux_sym_648 b 0))) (aux_sym_6360 (S.aux_sym_6643 (aux_sym_648 b 1))))
          (max (aux_sym_6360 (S.aux_sym_6643 (aux_sym_648 b 2))) (aux_sym_6360 (S.aux_sym_6643 (aux_sym_648 b 3)))) =
          min (max (aux_sym_6360 (S.aux_sym_6643 (b 0))) (aux_sym_6360 (S.aux_sym_6643 (b 1))))
            (max (aux_sym_6360 (S.aux_sym_6643 (b 2))) (aux_sym_6360 (S.aux_sym_6643 (b 3)))) := min_comm _ _
      rw [e1, eq_of_valuation_lem_275] at c1
      rw [e2, eq_of_valuation_lem_275, h_step_26310] at c2
      rw [e2, h_step_26310] at aux_sym_10146
      exact ⟨E, h_step_4308, h_step_29637 1 3, c1, c2, aux_sym_10146⟩
  obtain ⟨E, h_step_4308, h_step_21286, c1, c2, aux_sym_10146⟩ := h_step_50760
  have h_step_27259 : aux_sym_6360 (S.aux_sym_6643 (b 0)) = aux_sym_6360 (S.aux_sym_6643 (b 1)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.aux_sym_6643 (b 0 ^ 8) < S.aux_sym_6643 (b 1 ^ 8) :=
        aux_lt_lem_656 (aux_sym_6589 (pow_ne_zero _ (aux_sym_8036 0))) (aux_sym_6589 (pow_ne_zero _ (aux_sym_8036 1)))
          (by rw [eq_of_valuation_lem_454 _ (aux_sym_8036 0), eq_of_valuation_lem_454 _ (aux_sym_8036 1)]; push_cast
              linarith)
      have e := congrArg aux_sym_6360 (Valuation.map_sub_eq_of_lt_right S.aux_sym_6643 hw)
      rw [eq_of_valuation_lem_454 _ (aux_sym_8036 1)] at e
      push_cast at e
      have hm := min_le_left (max (aux_sym_6360 (S.aux_sym_6643 (b 0))) (aux_sym_6360 (S.aux_sym_6643 (b 1))))
        (max (aux_sym_6360 (S.aux_sym_6643 (b 2))) (aux_sym_6360 (S.aux_sym_6643 (b 3))))
      have h_step_54988 := max_eq_right hlt.le
      have : aux_sym_6360 (S.aux_sym_6643 (aux_sym_246 b)) = 8 * aux_sym_6360 (S.aux_sym_6643 (b 1)) := e
      linarith
    · have hw : S.aux_sym_6643 (b 1 ^ 8) < S.aux_sym_6643 (b 0 ^ 8) :=
        aux_lt_lem_656 (aux_sym_6589 (pow_ne_zero _ (aux_sym_8036 1))) (aux_sym_6589 (pow_ne_zero _ (aux_sym_8036 0)))
          (by rw [eq_of_valuation_lem_454 _ (aux_sym_8036 0), eq_of_valuation_lem_454 _ (aux_sym_8036 1)]; push_cast
              linarith)
      have e := congrArg aux_sym_6360 (Valuation.map_sub_eq_of_lt_left S.aux_sym_6643 hw)
      rw [eq_of_valuation_lem_454 _ (aux_sym_8036 0)] at e
      push_cast at e
      have hm := min_le_left (max (aux_sym_6360 (S.aux_sym_6643 (b 0))) (aux_sym_6360 (S.aux_sym_6643 (b 1))))
        (max (aux_sym_6360 (S.aux_sym_6643 (b 2))) (aux_sym_6360 (S.aux_sym_6643 (b 3))))
      have h_step_54988 := max_eq_left hlt.le
      have : aux_sym_6360 (S.aux_sym_6643 (aux_sym_246 b)) = 8 * aux_sym_6360 (S.aux_sym_6643 (b 0)) := e
      linarith
  have h_step_43565 : aux_sym_246 b = b 2 ^ 8 - b 3 ^ 8 := by unfold aux_sym_246; linear_combination heq
  have h_step_33299 : aux_sym_6360 (S.aux_sym_6643 (b 2)) = aux_sym_6360 (S.aux_sym_6643 (b 3)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.aux_sym_6643 (b 2 ^ 8) < S.aux_sym_6643 (b 3 ^ 8) :=
        aux_lt_lem_656 (aux_sym_6589 (pow_ne_zero _ (aux_sym_8036 2))) (aux_sym_6589 (pow_ne_zero _ (aux_sym_8036 3)))
          (by rw [eq_of_valuation_lem_454 _ (aux_sym_8036 2), eq_of_valuation_lem_454 _ (aux_sym_8036 3)]; push_cast
              linarith)
      have e := congrArg aux_sym_6360 (Valuation.map_sub_eq_of_lt_right S.aux_sym_6643 hw)
      rw [eq_of_valuation_lem_454 _ (aux_sym_8036 3), ← h_step_43565] at e
      push_cast at e
      have hm := min_le_right (max (aux_sym_6360 (S.aux_sym_6643 (b 0))) (aux_sym_6360 (S.aux_sym_6643 (b 1))))
        (max (aux_sym_6360 (S.aux_sym_6643 (b 2))) (aux_sym_6360 (S.aux_sym_6643 (b 3))))
      have h_step_54988 := max_eq_right hlt.le
      linarith
    · have hw : S.aux_sym_6643 (b 3 ^ 8) < S.aux_sym_6643 (b 2 ^ 8) :=
        aux_lt_lem_656 (aux_sym_6589 (pow_ne_zero _ (aux_sym_8036 3))) (aux_sym_6589 (pow_ne_zero _ (aux_sym_8036 2)))
          (by rw [eq_of_valuation_lem_454 _ (aux_sym_8036 2), eq_of_valuation_lem_454 _ (aux_sym_8036 3)]; push_cast
              linarith)
      have e := congrArg aux_sym_6360 (Valuation.map_sub_eq_of_lt_left S.aux_sym_6643 hw)
      rw [eq_of_valuation_lem_454 _ (aux_sym_8036 2), ← h_step_43565] at e
      push_cast at e
      have hm := min_le_right (max (aux_sym_6360 (S.aux_sym_6643 (b 0))) (aux_sym_6360 (S.aux_sym_6643 (b 1))))
        (max (aux_sym_6360 (S.aux_sym_6643 (b 2))) (aux_sym_6360 (S.aux_sym_6643 (b 3))))
      have h_step_54988 := max_eq_left hlt.le
      linarith
  have hτ : aux_sym_6360 (aux_sym_4 S.aux_sym_6643 b) = max (aux_sym_6360 (S.aux_sym_6643 (b 1))) (aux_sym_6360 (S.aux_sym_6643 (b 3))) := by
    rw [eq_of_valuation_lem_99, aux_eq_lem_14718 (aux_ne_zero_lem_361 (aux_sym_6589 (aux_sym_8036 0)))
      (aux_ne_zero_lem_361 (aux_sym_6589 (aux_sym_8036 2))), aux_eq_lem_14718 (aux_sym_6589 (aux_sym_8036 0)) (aux_sym_6589 (aux_sym_8036 1)),
      aux_eq_lem_14718 (aux_sym_6589 (aux_sym_8036 2)) (aux_sym_6589 (aux_sym_8036 3)), h_step_27259, h_step_33299, max_self, max_self]
  rw [h_step_27259, h_step_33299, max_self, max_self] at c2
  rw [hτ] at c1 c2
  have hmm := min_add_max (aux_sym_6360 (S.aux_sym_6643 (b 1))) (aux_sym_6360 (S.aux_sym_6643 (b 3)))
  have hε : aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 3 1)) ≤ aux_sym_6360 E :=
    aux_le_lem_5358 (aux_sym_6589 (h_step_8686 3 1 (by decide))) h_step_4308 h_step_21286
  have h_step_13305 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 2 3)) = aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 3 2)) := by
    rw [show aux_sym_68 D b 2 3 = -aux_sym_68 D b 3 2 by unfold aux_sym_68; ring, Valuation.map_neg]
  have h_step_25951 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 1 0)) = aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 0 1)) := by
    rw [show aux_sym_68 D b 1 0 = -aux_sym_68 D b 0 1 by unfold aux_sym_68; ring, Valuation.map_neg]
  have h_step_41741 : lam D b ≠ 0 := by
    unfold lam; exact div_ne_zero (h_step_8686 3 1 (by decide)) (mul_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
  have aux_sym_6910 : aux_sym_6360 (S.aux_sym_6643 (lam D b)) =
      aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 3 1)) - aux_sym_6360 (S.aux_sym_6643 (b 1)) - aux_sym_6360 (S.aux_sym_6643 (b 3)) := by
    unfold lam
    rw [eq_of_valuation_lem_174 _ (h_step_8686 3 1 (by decide)) (mul_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)),
      eq_of_valuation_lem_151 _ (aux_sym_8036 1) (aux_sym_8036 3)]
    ring
  have hm1 := le_max_left (aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 0 1))) (aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 2 3)))
  have aux_sym_3668 := le_max_right (aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 0 1))) (aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 2 3)))
  have aux_sym_989 := aux_sym_8036 0
  have hb1 := aux_sym_8036 1
  have hb2 := aux_sym_8036 2
  have h_step_52102 := aux_sym_8036 3
  have h_step_22628 := h_step_8686 3 1 (by decide)
  have h_step_17415 := h_step_8686 3 2 (by decide)
  have h_step_5238 := h_step_8686 1 0 (by decide)
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ x, S.aux_sym_6643 (S.δ d x - S.δ0 x - φ * D x) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 x := fun x => by
    have := hφ x; rwa [Nat.cast_ofNat] at this
  have hg : aux_sym_246 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h_step_52102)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_step_52102
  have hdiff : aux_sym_2142 D (S.δ d) b - aux_sym_2142 D S.δ0 b =
      aux_sym_246 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (aux_sym_246 b / b 3 ^ 8) - S.δ0 (aux_sym_246 b / b 3 ^ 8) - φ * D (aux_sym_246 b / b 3 ^ 8)) /
          (aux_sym_246 b / b 3 ^ 8) * (D (b 1 / b 3) / (b 1 / b 3))) -
      aux_sym_246 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
          (D (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8))) := by
    have e : aux_sym_2142 D (S.δ d) b - aux_sym_2142 D S.δ0 b = aux_sym_246 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        (symbol D (S.δ d) (aux_sym_246 b / b 3 ^ 8) (b 1 / b 3) -
          symbol D S.δ0 (aux_sym_246 b / b 3 ^ 8) (b 1 / b 3)) := by
      unfold aux_sym_2142; ring
    rw [e, of_derivation_lem_295 D S.δ0 (S.δ d) φ _ _ hg hh, mul_sub]
  have h_step_7688 : S.aux_sym_6643 (aux_sym_2142 D (S.δ d) b - aux_sym_2142 D S.δ0 b) < X := by
    rw [hdiff]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (le_of_valuation_lem_165 _ _ _ _ _ hg (he _)) ?_
      rw [eq_of_derivation_lem_458 D b hb1 h_step_52102]
      apply aux_lt_lem_656 (aux_sym_6589 (by simp [hbe, h_step_41741, h2, hb1, h_step_52102])) hX
      simp (disch := simp [hbe, h_step_41741, h2, hb1, h_step_52102]) only [eq_of_valuation_lem_151,
        eq_of_valuation_lem_174, eq_of_valuation_lem_454]
      push_cast
      linarith
    · rcases le_total (aux_sym_6360 (S.aux_sym_6643 (b 3))) (aux_sym_6360 (S.aux_sym_6643 (b 1))) with hle | hle
      · have h_step_6959 := max_eq_left hle
        rw [max_eq_left hle] at c1 c2
        rw [eq_of_derivation_lem_535 D b h_step_52102 heq hbe]
        refine lt_of_le_of_lt (le_of_valuation_lem_165 _ _ _ _ _ hh (he _)) ?_
        apply aux_lt_lem_656 (aux_sym_6589 (by simp [hbe, h_step_41741, h2, hb1, h_step_52102, hb2, h_step_17415])) hX
        simp (disch := simp [hbe, h_step_41741, h2, hb1, h_step_52102, hb2, h_step_17415]) only [eq_of_valuation_lem_151,
          eq_of_valuation_lem_174, eq_of_valuation_lem_454]
        push_cast
        linarith
      · have h_step_6959 := max_eq_right hle
        rw [max_eq_right hle] at c1 c2
        rw [of_derivation_lem_115 D b hb1 h_step_52102 hbe, mul_add, mul_add]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (le_of_valuation_lem_165 _ _ _ _ _ hh (he _)) ?_
          apply aux_lt_lem_656 (aux_sym_6589 (by simp [hbe, h_step_41741, h2, hb1, h_step_52102, aux_sym_989, h_step_5238])) hX
          simp (disch := simp [hbe, h_step_41741, h2, hb1, h_step_52102, aux_sym_989, h_step_5238]) only
            [eq_of_valuation_lem_151, eq_of_valuation_lem_174, eq_of_valuation_lem_454]
          push_cast
          linarith
        · refine lt_of_le_of_lt (le_of_valuation_lem_165 _ _ _ _ _ hh (he _)) ?_
          apply aux_lt_lem_656 (aux_sym_6589 (by simp [hbe, h_step_41741, h2, hb1, h_step_52102, h_step_22628])) hX
          simp (disch := simp [hbe, h_step_41741, h2, hb1, h_step_52102, h_step_22628]) only
            [eq_of_valuation_lem_151, eq_of_valuation_lem_174, eq_of_valuation_lem_454]
          push_cast
          linarith
  by_cases aux_sym_6653 : aux_sym_2142 D (S.δ d) b - aux_sym_2142 D S.δ0 b = 0
  · rw [aux_sym_6653, map_zero]; exact zero_lt_iff.2 hX
  · apply aux_lt_lem_656 ((Valuation.ne_zero_iff _).2 aux_sym_6653) hX
    rw [S.size]
    exact aux_lt_lem_249 (aux_sym_6589 aux_sym_6653) hX (by rw [aux_sym_1338, h_step_51372]) h_step_7688

theorem aux_eq_lem_6213 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  unfold aux_sym_6360
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem aux_eq_lem_525 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem aux_eq_lem_10904 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, aux_eq_lem_6213, aux_eq_lem_6213, aux_eq_lem_6213, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem aux_eq_lem_2658 {x : Γ} (hx : x ≠ 0) : aux_sym_6360 x⁻¹ = -aux_sym_6360 x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, aux_eq_lem_6213, aux_eq_lem_6213, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem aux_eq_lem_8451 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x / y) = aux_sym_6360 x - aux_sym_6360 y := by
  rw [div_eq_mul_inv, aux_eq_lem_10904 hx (inv_ne_zero hy), aux_eq_lem_2658 hy]; ring

theorem aux_eq_lem_12168 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  induction n with
  | zero =>
    have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [pow_zero, this, aux_eq_lem_6213]; simp
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_10904 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem aux_le_lem_2396 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [aux_eq_lem_6213, aux_eq_lem_6213]
  have h' := Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h)
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨h2, _⟩
  · exact h2.le
  · exact h2.le

theorem aux_lt_lem_510 {x y : Γ} (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_lt_iff.2 hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [aux_eq_lem_6213, aux_eq_lem_6213] at h
  exact WithZero.coe_lt_coe.2 (Multiplicative.toAdd_lt.1 (Prod.Lex.lt_iff.2 (Or.inl h)))

theorem aux_lt_lem_1216 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : aux_sym_9748 x = aux_sym_9748 y) (h : x < y) :
    aux_sym_6360 x < aux_sym_6360 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [aux_eq_lem_6213, aux_eq_lem_6213]
  rw [aux_eq_lem_525, aux_eq_lem_525] at ho
  have h' := Multiplicative.toAdd_lt.2 (WithZero.coe_lt_coe.1 h)
  rcases Prod.Lex.lt_iff.1 h' with h2 | ⟨_, h2⟩
  · exact h2
  · omega

theorem le_of_valuation_lem_207 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : aux_sym_49 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h = (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hw : 0 < w (g * h) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ hw, map_mul]
  exact ap.mul g h

theorem le_of_valuation_lem_425 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := ap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -(δ 1) := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  exact h

theorem le_of_valuation_lem_142 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : aux_sym_49 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using le_of_valuation_lem_425 ap
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (le_of_valuation_lem_207 ap (pow_ne_zero _ hh) hh) ih

theorem of_derivation_lem_17 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g1 h1 h2 : F} (hg : g1 ≠ 0) (h_step_40022 : h1 ≠ 0) (h2n : h2 ≠ 0) (hm : h2 * h1 = 1) :
    symbol D δ (g1 * h2 ^ 8) h2 + symbol D δ g1 h1 =
      D h1 / h1 * (δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)) -
        D g1 / g1 * (δ h1 / h1 + δ h2 / h2) := by
  have e1 : D h2 = -h2 ^ 2 * D h1 := by
    rw [Derivation.leibniz_of_mul_eq_one D hm, smul_eq_mul]
  have e2 : D (g1 * h2 ^ 8) = g1 * (8 * h2 ^ 7 * D h2) + h2 ^ 8 * D g1 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have h_step_17385 : h1 = 1 / h2 := by field_simp; linear_combination hm
  unfold symbol
  rw [e2, e1]
  subst h_step_17385
  field_simp
  ring

theorem le_of_valuation_derivation_lem_139 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : aux_sym_49 2 w δ) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : aux_sym_246 b ≠ 0) (htwo : (2 : F) ≠ 0) :
    w (aux_sym_2142 D δ (aux_sym_648 b) - aux_sym_2142 D δ b) ≤
      max (w (aux_sym_246 b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4)))
        (w (aux_sym_246 b * lam D b * (D (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4))) := by
  have aux_sym_8407 := hb 1
  have aux_sym_5404 := hb 3
  have h_step_27275 : aux_sym_246 (aux_sym_648 b) = aux_sym_246 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * heq
  have h_step_7183 : lam D (aux_sym_648 b) = -lam D b := by
    show (b 1 * D (b 3) - b 3 * D (b 1)) / (b 3 * b 1) =
      -((b 3 * D (b 1) - b 1 * D (b 3)) / (b 1 * b 3))
    field_simp; ring
  have hg1 : aux_sym_246 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ aux_sym_5404)
  have h_step_40022 : b 1 / b 3 ≠ 0 := div_ne_zero aux_sym_8407 aux_sym_5404
  have h2n : b 3 / b 1 ≠ 0 := div_ne_zero aux_sym_5404 aux_sym_8407
  have hm : b 3 / b 1 * (b 1 / b 3) = 1 := by field_simp
  have hg2 : aux_sym_246 b / b 1 ^ 8 = aux_sym_246 b / b 3 ^ 8 * (b 3 / b 1) ^ 8 := by field_simp
  have eA : aux_sym_2142 D δ (aux_sym_648 b) = aux_sym_246 b * (-lam D b) *
      symbol D δ (aux_sym_246 b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    show aux_sym_246 (aux_sym_648 b) * lam D (aux_sym_648 b) * symbol D δ (aux_sym_246 (aux_sym_648 b) / b 1 ^ 8) (b 3 / b 1) /
      (2 * b 3 ^ 4 * b 1 ^ 4) = _
    rw [h_step_27275, h_step_7183, hg2]
  have eB : aux_sym_2142 D δ b = aux_sym_246 b * lam D b * symbol D δ (aux_sym_246 b / b 3 ^ 8) (b 1 / b 3) /
      (2 * b 1 ^ 4 * b 3 ^ 4) := rfl
  have key : aux_sym_2142 D δ (aux_sym_648 b) - aux_sym_2142 D δ b = -(aux_sym_246 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) *
      (symbol D δ (aux_sym_246 b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) +
        symbol D δ (aux_sym_246 b / b 3 ^ 8) (b 1 / b 3)) := by
    rw [eA, eB]; ring
  rw [key, of_derivation_lem_17 D δ hg1 h_step_40022 h2n hm]
  set g1 := aux_sym_246 b / b 3 ^ 8
  set h1 := b 1 / b 3
  set h2 := b 3 / b 1
  set e1 := δ h1 / h1 + δ h2 / h2
  set e2 := δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)
  set T1 := aux_sym_246 b * lam D b * (D h1 / h1) / (b 1 ^ 4 * b 3 ^ 4)
  set aux_sym_1183 := aux_sym_246 b * lam D b * (D g1 / g1) / (b 1 ^ 4 * b 3 ^ 4)
  have he1 : w e1 ≤ w 2 := by
    have e : e1 = -(δ (h2 * h1) / (h2 * h1) - δ h2 / h2 - δ h1 / h1) + δ 1 := by
      rw [hm]; simp only [div_one, e1]; ring
    rw [e]
    exact Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact le_of_valuation_lem_207 ap h2n h_step_40022)
      (le_of_valuation_lem_425 ap)
  have aux_sym_5187 : w e2 ≤ w 2 := by
    have e : e2 = -(δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) - δ g1 / g1 - δ (h2 ^ 8) / h2 ^ 8) +
        -(δ (h2 ^ 8) / h2 ^ 8 - ((8 : ℕ) : F) * (δ h2 / h2)) := by
      simp only [e2]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _
      (by rw [Valuation.map_neg]; exact le_of_valuation_lem_207 ap hg1 (pow_ne_zero _ h2n))
      (by rw [Valuation.map_neg]; exact le_of_valuation_lem_142 ap h2n 8)
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).2 htwo
  have e : -(aux_sym_246 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * (D h1 / h1 * e2 - D g1 / g1 * e1) =
      -(T1 * (e2 / 2) - aux_sym_1183 * (e1 / 2)) := by
    simp only [T1, aux_sym_1183]; field_simp
  have hq : ∀ e : F, w e ≤ w 2 → w (e / 2) ≤ 1 := by
    intro e he
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848), one_mul]; exact he
  rw [e, Valuation.map_neg]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ aux_sym_5187)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ he1)

theorem aux_eq_lem_4874 {F : Type} [Field F] (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : aux_sym_246 (aux_sym_648 b) = aux_sym_246 b := by
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq

theorem aux_eq_zero_lem_1243 : aux_sym_6360 (1 : Γ) = 0 := by
  have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, aux_eq_lem_6213]; simp

theorem eq_of_valuation_lem_19 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : aux_sym_6360 (w (g * h)) = aux_sym_6360 (w g) + aux_sym_6360 (w h) := by
  rw [map_mul]
  exact aux_eq_lem_10904 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem eq_of_valuation_lem_363 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : aux_sym_6360 (w (g / h)) = aux_sym_6360 (w g) - aux_sym_6360 (w h) := by
  rw [map_div₀]
  exact aux_eq_lem_8451 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem eq_of_valuation_lem_388 {F : Type} [Field F] (w : Valuation F Γ) {g : F} (hg : g ≠ 0)
    (n : ℕ) : aux_sym_6360 (w (g ^ n)) = n * aux_sym_6360 (w g) := by
  rw [map_pow]
  exact aux_eq_lem_12168 ((Valuation.ne_zero_iff _).2 hg) n

theorem eq_of_valuation_lem_397 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold aux_sym_4
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem lt_of_derivation_lem_77 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h :=
  aux_lt_lem_510 ((Valuation.ne_zero_iff _).2 hh) (by
    rw [S.size, S.size]
    exact aux_lt_lem_1216 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.aux_sym_4058, S.aux_sym_4058]) hlt)

theorem le_of_valuation_lem_396 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) :
    (max (w (c 0)) (w (c 1)) < max (w (c 2)) (w (c 3)) → aux_sym w c < 1) ∧
    (max (w (c 2)) (w (c 3)) ≤ max (w (c 0)) (w (c 1)) → aux_sym w c = 1) := by
  have h0 : max (w (c 0)) (w (c 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)) (le_max_left _ _))
  unfold aux_sym
  rw [eq_of_valuation_lem_397]
  constructor
  · intro h
    rw [max_eq_right h.le, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
    exact h
  · intro h
    rw [max_eq_left h, div_self h0]

theorem lt_of_derivation_alg_hom_lem_5 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = aux_sym_425 (algebraMap K F z) i a) (h_step_27684 : aux_sym_142 D S.aux_sym_6643 S.δ0 b X)
    (hI : aux_sym_5 S.aux_sym_6643 b < aux_sym_43 S.aux_sym_6643 b ^ 8) (d : S.Dir) (hd : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_648 b)) :
    S.w d (aux_sym_2142 D (S.δ d) (aux_sym_648 b) - aux_sym_2142 D (S.δ d) b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_2799 : aux_sym_9970 D b := by
    have h := (hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) S.small S.aux_sym_1668 hz' ha (i, false)).1
    rw [hb]; simpa [aux_sym_78, aux_sym_389] using h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have htwo : (2 : F) ≠ 0 := two_ne_zero
  have aux_sym_9715 := h_step_2799.ne
  have heq := h_step_2799.eq
  have hbe : aux_sym_246 b ≠ 0 := sub_ne_zero.2 h_step_2799.off.1
  have h_step_54353 : X ≠ 0 := htop.1.1
  have aux_sym_8036 : ∀ {v : Valuation F Γ} {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun h => (Valuation.ne_zero_iff _).2 h
  have h_step_51704 : aux_sym_648 (aux_sym_648 b) = b := by funext j; fin_cases j <;> rfl
  by_cases hem : aux_sym S.aux_sym_6643 b < 1
  · exfalso
    have h1 : max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) < max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) := by
      by_contra hc
      rw [(le_of_valuation_lem_396 S.aux_sym_6643 b (aux_sym_9715 0)).2 (not_lt.1 hc)] at hem
      exact lt_irrefl _ hem
    have aux_sym_1538 : max (S.w d (b 0)) (S.w d (b 1)) < max (S.w d (b 2)) (S.w d (b 3)) := by
      rcases le_total (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) with h23 | h23
      · rw [max_eq_right h23] at h1
        exact lt_of_lt_of_le (max_lt
          (lt_of_derivation_lem_77 S d (aux_sym_9715 0) (aux_sym_9715 3) (lt_of_le_of_lt (le_max_left _ _) h1))
          (lt_of_derivation_lem_77 S d (aux_sym_9715 1) (aux_sym_9715 3) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_right _ _)
      · rw [max_eq_left h23] at h1
        exact lt_of_lt_of_le (max_lt
          (lt_of_derivation_lem_77 S d (aux_sym_9715 0) (aux_sym_9715 2) (lt_of_le_of_lt (le_max_left _ _) h1))
          (lt_of_derivation_lem_77 S d (aux_sym_9715 1) (aux_sym_9715 2) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_left _ _)
    have hA : aux_sym (S.w d) (aux_sym_648 b) = 1 := (le_of_valuation_lem_396 (S.w d) (aux_sym_648 b) (aux_sym_9715 2)).2 aux_sym_1538.le
    have hB : aux_sym (S.w d) b < 1 := (le_of_valuation_lem_396 (S.w d) b (aux_sym_9715 0)).1 aux_sym_1538
    unfold aux_sym_644 at hd
    rw [if_neg (by rw [hA]; exact lt_irrefl 1), h_step_51704] at hd
    rw [hd.1] at hB
    exact lt_irrefl _ hB

  have h_step_28955 : ∀ {γ : Γ}, γ ≠ 0 → γ ^ 2 ≤ X ^ 2 → aux_sym_6360 γ ≤ aux_sym_6360 X := by
    intro γ hγ h
    have h' := aux_le_lem_2396 (pow_ne_zero 2 hγ) (pow_ne_zero 2 h_step_54353) h
    rw [aux_eq_lem_12168 hγ, aux_eq_lem_12168 h_step_54353] at h'
    push_cast at h'; linarith
  have h_step_54040 : max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) ≤ max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) := by
    by_contra hc; exact hem ((le_of_valuation_lem_396 S.aux_sym_6643 b (aux_sym_9715 0)).1 (not_le.1 hc))
  have hnA : aux_sym_4 S.aux_sym_6643 b = max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) := by
    rw [eq_of_valuation_lem_397, max_eq_left h_step_54040]
  have h_step_23299 : 0 < max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_8036 (aux_sym_9715 0))) (le_max_left _ _)
  have h_step_9451 : S.aux_sym_6643 (aux_sym_246 b) < max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) ^ 8 := by
    have h := hI
    unfold aux_sym_5 aux_sym_43 at h
    rw [hnA, min_eq_right h_step_54040, div_pow, div_lt_div_iff_of_pos_right (pow_pos h_step_23299 8)] at h
    exact h
  have h_step_43565 : aux_sym_246 b = b 2 ^ 8 - b 3 ^ 8 := by unfold aux_sym_246; linear_combination heq
  have h23 : S.aux_sym_6643 (b 2) = S.aux_sym_6643 (b 3) := by
    rcases lt_trichotomy (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) with h | h | h
    · exfalso
      have e : S.aux_sym_6643 (aux_sym_246 b) = S.aux_sym_6643 (b 3) ^ 8 := by
        rw [h_step_43565, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at h_step_9451; exact lt_irrefl _ h_step_9451
    · exact h
    · exfalso
      have e : S.aux_sym_6643 (aux_sym_246 b) = S.aux_sym_6643 (b 2) ^ 8 := by
        rw [h_step_43565, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at h_step_9451; exact lt_irrefl _ h_step_9451
  have aux_sym_3145 : S.aux_sym_6643 (b 0) = S.aux_sym_6643 (b 1) := by
    have aux_sym_1561 : max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) ^ 8 ≤ max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) ^ 8 :=
      pow_le_pow_left₀ zero_le h_step_54040 8
    rcases lt_trichotomy (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) with h | h | h
    · exfalso
      have e : S.aux_sym_6643 (aux_sym_246 b) = S.aux_sym_6643 (b 1) ^ 8 := by
        unfold aux_sym_246
        rw [Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, ← e] at aux_sym_1561; exact lt_irrefl _ (lt_of_lt_of_le h_step_9451 aux_sym_1561)
    · exact h
    · exfalso
      have e : S.aux_sym_6643 (aux_sym_246 b) = S.aux_sym_6643 (b 0) ^ 8 := by
        unfold aux_sym_246
        rw [Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, ← e] at aux_sym_1561; exact lt_irrefl _ (lt_of_lt_of_le h_step_9451 aux_sym_1561)
  rw [aux_sym_3145, max_self] at hnA h_step_54040
  rw [h23, max_self] at h_step_54040 h_step_9451
  have h_step_42132 : aux_sym_68 D b 3 1 ≠ 0 := h_step_2799.aux_sym_8187 3 1 (by decide)
  have h_step_9652 : aux_sym_68 D b 2 3 ≠ 0 := h_step_2799.aux_sym_8187 2 3 (by decide)
  have h_step_9411 : aux_sym_68 D b 3 2 ≠ 0 := h_step_2799.aux_sym_8187 3 2 (by decide)
  have hm : aux_sym_6360 (S.aux_sym_6643 (b 3)) ≤ aux_sym_6360 (S.aux_sym_6643 (b 1)) :=
    aux_le_lem_2396 (aux_sym_8036 (aux_sym_9715 3)) (aux_sym_8036 (aux_sym_9715 1)) h_step_54040
  have hβ : aux_sym_6360 (S.aux_sym_6643 (aux_sym_246 b)) < 8 * aux_sym_6360 (S.aux_sym_6643 (b 3)) := by
    rw [← map_pow] at h_step_9451
    have h := aux_lt_lem_1216 (aux_sym_8036 hbe) (aux_sym_8036 (pow_ne_zero 8 (aux_sym_9715 3)))
      (by rw [S.aux_sym_4058, S.aux_sym_4058]) h_step_9451
    rw [eq_of_valuation_lem_388 _ (aux_sym_9715 3)] at h
    push_cast at h; exact h
  have h_step_41736 : ∀ n : ℕ, n ≠ 0 → aux_sym_6360 (S.aux_sym_6643 (2 ^ n)) < 0 := by
    intro n hn
    have h : S.aux_sym_6643 (2 ^ n) < S.aux_sym_6643 1 := by
      rw [map_pow, map_one]; exact pow_lt_one₀ zero_le S.small hn
    have h' := aux_lt_lem_1216 (aux_sym_8036 (pow_ne_zero n htwo)) (aux_sym_8036 one_ne_zero)
      (by rw [S.aux_sym_4058, S.aux_sym_4058]) h
    rwa [map_one, aux_eq_zero_lem_1243] at h'
  have aux_sym_3490 : aux_sym_6360 (S.aux_sym_6643 4) < 0 := by have := h_step_41736 2 (by norm_num); norm_num at this; exact this
  have h_step_23250 : aux_sym_6360 (S.aux_sym_6643 8) < 0 := by have := h_step_41736 3 (by norm_num); norm_num at this; exact this

  obtain ⟨s, hs, hz2, -⟩ := h_step_27684.1
  have hN : S.aux_sym_6643 (b 1) ≠ 0 := aux_sym_8036 (aux_sym_9715 1)
  have hM : S.aux_sym_6643 (b 3) ≠ 0 := aux_sym_8036 (aux_sym_9715 3)
  have h_step_51285 : aux_sym_4 S.aux_sym_6643 (aux_sym_389 s b) = S.aux_sym_6643 (b 1) ∧
      aux_sym S.aux_sym_6643 (aux_sym_389 s b) = S.aux_sym_6643 (b 3) / S.aux_sym_6643 (b 1) ∧
      aux_sym_5 S.aux_sym_6643 (aux_sym_389 s b) = S.aux_sym_6643 (aux_sym_246 b) / S.aux_sym_6643 (b 1) ^ 8 ∧
      S.aux_sym_6643 (aux_sym_68 D b 3 1) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D (aux_sym_389 s b) q.1 q.2)) ∧
      S.aux_sym_6643 (aux_sym_68 D b 2 3) ≤ max (S.aux_sym_6643 (aux_sym_68 D (aux_sym_389 s b) 0 1)) (S.aux_sym_6643 (aux_sym_68 D (aux_sym_389 s b) 2 3)) := by
    cases s
    · rw [show aux_sym_389 false b = b from rfl] at hs ⊢
      have hMN : S.aux_sym_6643 (b 3) = S.aux_sym_6643 (b 1) := by
        unfold aux_sym_644 at hs
        rw [if_neg hem] at hs
        have h := hs.1
        unfold aux_sym at h
        rw [eq_of_valuation_lem_397] at h
        change max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) / max (max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)))
          (max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1))) = 1 at h
        rw [h23, aux_sym_3145, max_self, max_self, max_eq_right h_step_54040] at h
        exact (div_eq_one_iff_eq hN).1 h
      refine ⟨hnA, ?_, ?_, Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D b q.1 q.2))
        (Finset.mem_univ (3, 1)), le_max_right _ _⟩
      · unfold aux_sym; rw [hnA, aux_sym_3145, max_self, hMN]
      · unfold aux_sym_5; rw [hnA]
    · rw [show aux_sym_389 true b = aux_sym_648 b from rfl] at hs ⊢
      have hA : aux_sym_4 S.aux_sym_6643 (aux_sym_648 b) = S.aux_sym_6643 (b 1) := by
        rw [eq_of_valuation_lem_397]
        change max (max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3))) (max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1))) = _
        rw [h23, aux_sym_3145, max_self, max_self, max_eq_right h_step_54040]
      refine ⟨hA, ?_, ?_,
        Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D (aux_sym_648 b) q.1 q.2))
        (Finset.mem_univ (1, 3)), le_max_left _ _⟩
      · unfold aux_sym; rw [hA]
        change max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) / _ = _
        rw [h23, max_self]
      · unfold aux_sym_5; rw [hA, aux_eq_lem_4874 b heq]
  obtain ⟨h_step_54585, h_step_23568, h_step_14559, h_step_40525, h_step_26051⟩ := h_step_51285
  set c := aux_sym_389 s b
  set h_step_11254 := Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
  set aux_sym_8611 := max (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (S.aux_sym_6643 (aux_sym_68 D c 2 3))
  have h_step_31371 : h_step_11254 ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_8036 h_step_42132)) h_step_40525)
  have hNN : aux_sym_8611 ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_8036 h_step_9652)) h_step_26051)
  have hep : aux_sym_2 D S.aux_sym_6643 c = h_step_11254 / S.aux_sym_6643 (b 1) ^ 2 := by unfold aux_sym_2; rw [h_step_54585]
  have hnn : aux_sym_6 D S.aux_sym_6643 c = aux_sym_8611 / S.aux_sym_6643 (b 1) ^ 2 := by unfold aux_sym_6; rw [h_step_54585]
  have h_step_39442 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 3 1)) ≤ aux_sym_6360 h_step_11254 := aux_le_lem_2396 (aux_sym_8036 h_step_42132) h_step_31371 h_step_40525
  have h_step_18846 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 2 3)) ≤ aux_sym_6360 aux_sym_8611 := aux_le_lem_2396 (aux_sym_8036 h_step_9652) hNN h_step_26051
  have h_step_20981 : aux_sym_2 D S.aux_sym_6643 c ≠ 0 := by rw [hep]; exact div_ne_zero h_step_31371 (pow_ne_zero _ hN)
  have h_step_10526 : aux_sym_6 D S.aux_sym_6643 c ≠ 0 := by rw [hnn]; exact div_ne_zero hNN (pow_ne_zero _ hN)
  have h_step_53090 : aux_sym_5 S.aux_sym_6643 c ≠ 0 := by rw [h_step_14559]; exact div_ne_zero (aux_sym_8036 hbe) (pow_ne_zero _ hN)
  have h_step_16991 : aux_sym S.aux_sym_6643 c ≠ 0 := by rw [h_step_23568]; exact div_ne_zero hM hN
  have aux_sym_5620 : aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 c) = aux_sym_6360 h_step_11254 - 2 * aux_sym_6360 (S.aux_sym_6643 (b 1)) := by
    rw [hep, aux_eq_lem_8451 h_step_31371 (pow_ne_zero _ hN), aux_eq_lem_12168 hN]; push_cast; ring
  have h_step_28607 : aux_sym_6360 (aux_sym_6 D S.aux_sym_6643 c) = aux_sym_6360 aux_sym_8611 - 2 * aux_sym_6360 (S.aux_sym_6643 (b 1)) := by
    rw [hnn, aux_eq_lem_8451 hNN (pow_ne_zero _ hN), aux_eq_lem_12168 hN]; push_cast; ring
  have h_step_19073 : aux_sym_6360 (aux_sym_5 S.aux_sym_6643 c) = aux_sym_6360 (S.aux_sym_6643 (aux_sym_246 b)) - 8 * aux_sym_6360 (S.aux_sym_6643 (b 1)) := by
    rw [h_step_14559, aux_eq_lem_8451 (aux_sym_8036 hbe) (pow_ne_zero _ hN), aux_eq_lem_12168 hN]
    push_cast; ring
  have lem : aux_sym_6360 (aux_sym S.aux_sym_6643 c) = aux_sym_6360 (S.aux_sym_6643 (b 3)) - aux_sym_6360 (S.aux_sym_6643 (b 1)) := by
    rw [h_step_23568, aux_eq_lem_8451 hM hN]
  have h_step_41221 : max (aux_sym_5 S.aux_sym_6643 c) (S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 c ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_step_53090) (le_max_left _ _))
  have h_step_8904 : aux_sym_6360 (max (aux_sym_5 S.aux_sym_6643 c) (S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 c ^ 8)) <
      8 * (aux_sym_6360 (S.aux_sym_6643 (b 3)) - aux_sym_6360 (S.aux_sym_6643 (b 1))) := by
    rcases max_choice (aux_sym_5 S.aux_sym_6643 c) (S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 c ^ 8) with h | h <;> rw [h]
    · rw [h_step_19073]; linarith
    · have h4 : S.aux_sym_6643 4 ≠ 0 := aux_sym_8036 (by norm_num)
      rw [aux_eq_lem_10904 h4 (pow_ne_zero _ h_step_16991), aux_eq_lem_12168 h_step_16991, lem]
      push_cast; linarith
  have hpos : aux_sym_7 D S.aux_sym_6643 c ≤ X ^ 2 := by
    rw [← hz2]; unfold aux_sym_2658; exact le_max_of_le_left (le_max_right _ _)
  have h_step_13426 : (aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 ≤ X ^ 2 := by
    rw [← hz2]; unfold aux_sym_2658; exact le_max_of_le_left (le_max_left _ _)
  have hp1 : aux_sym_2 D S.aux_sym_6643 c ^ 4 * aux_sym_5 S.aux_sym_6643 c ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_step_20981) (pow_ne_zero _ h_step_53090)
  have hp2 : aux_sym S.aux_sym_6643 c ^ 4 * max (aux_sym_5 S.aux_sym_6643 c) (S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 c ^ 8) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_step_16991) h_step_41221
  have h_step_48 : aux_sym_6360 (aux_sym_7 D S.aux_sym_6643 c) ≤ 2 * aux_sym_6360 X := by
    have hp0 : aux_sym_7 D S.aux_sym_6643 c ≠ 0 := by unfold aux_sym_7; exact div_ne_zero hp1 hp2
    have h := aux_le_lem_2396 hp0 (pow_ne_zero 2 h_step_54353) hpos
    rw [aux_eq_lem_12168 h_step_54353] at h; push_cast at h; exact h
  have h_step_14327 : aux_sym_6360 (aux_sym_7 D S.aux_sym_6643 c) = 4 * aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 c) + 2 * aux_sym_6360 (aux_sym_5 S.aux_sym_6643 c) -
      (4 * aux_sym_6360 (aux_sym S.aux_sym_6643 c) + aux_sym_6360 (max (aux_sym_5 S.aux_sym_6643 c) (S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 c ^ 8))) := by
    unfold aux_sym_7
    rw [aux_eq_lem_8451 hp1 hp2,
      aux_eq_lem_10904 (pow_ne_zero _ h_step_20981) (pow_ne_zero _ h_step_53090),
      aux_eq_lem_10904 (pow_ne_zero _ h_step_16991) h_step_41221, aux_eq_lem_12168 h_step_20981,
      aux_eq_lem_12168 h_step_53090, aux_eq_lem_12168 h_step_16991]
    push_cast; ring
  have h_step_2758 : aux_sym_6360 (aux_sym_6 D S.aux_sym_6643 c) + aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 c) ≤ aux_sym_6360 X := by
    have h := h_step_28955 (mul_ne_zero h_step_10526 h_step_20981) h_step_13426
    rwa [aux_eq_lem_10904 h_step_10526 h_step_20981] at h
  have h_step_56050 : aux_sym_246 b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4) =
      aux_sym_246 b * aux_sym_68 D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6) := by
    have aux_sym_8407 := aux_sym_9715 1
    have aux_sym_5404 := aux_sym_9715 3
    rw [Derivation.leibniz_div]
    unfold lam aux_sym_68
    simp only [smul_eq_mul]
    field_simp
  have h_step_5476 : aux_sym_246 b * lam D b * (D (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4) =
      8 * aux_sym_68 D b 3 1 * b 2 ^ 7 * aux_sym_68 D b 3 2 / (b 1 ^ 5 * b 3 ^ 6) := by
    have aux_sym_8407 := aux_sym_9715 1
    have aux_sym_6691 := aux_sym_9715 2
    have aux_sym_5404 := aux_sym_9715 3
    have h_step_41068 : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := h_step_43565 ▸ hbe
    rw [h_step_43565, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    unfold lam aux_sym_68
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have h_step_5786 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_246 b * aux_sym_68 D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6))) = aux_sym_6360 (S.aux_sym_6643 (aux_sym_246 b)) +
      2 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 3 1)) - (6 * aux_sym_6360 (S.aux_sym_6643 (b 1)) + 6 * aux_sym_6360 (S.aux_sym_6643 (b 3))) := by
    rw [eq_of_valuation_lem_363 _ (mul_ne_zero hbe (pow_ne_zero _ h_step_42132))
        (mul_ne_zero (pow_ne_zero _ (aux_sym_9715 1)) (pow_ne_zero _ (aux_sym_9715 3))),
      eq_of_valuation_lem_19 _ hbe (pow_ne_zero _ h_step_42132),
      eq_of_valuation_lem_19 _ (pow_ne_zero _ (aux_sym_9715 1)) (pow_ne_zero _ (aux_sym_9715 3)),
      eq_of_valuation_lem_388 _ h_step_42132, eq_of_valuation_lem_388 _ (aux_sym_9715 1), eq_of_valuation_lem_388 _ (aux_sym_9715 3)]
    push_cast; ring
  have h_step_21241 : (8 : F) ≠ 0 := by norm_num
  have h_step_53310 : aux_sym_6360 (S.aux_sym_6643 (8 * aux_sym_68 D b 3 1 * b 2 ^ 7 * aux_sym_68 D b 3 2 / (b 1 ^ 5 * b 3 ^ 6))) =
      aux_sym_6360 (S.aux_sym_6643 8) + aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 3 1)) + 7 * aux_sym_6360 (S.aux_sym_6643 (b 2)) + aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 3 2)) -
        (5 * aux_sym_6360 (S.aux_sym_6643 (b 1)) + 6 * aux_sym_6360 (S.aux_sym_6643 (b 3))) := by
    rw [eq_of_valuation_lem_363 _
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h_step_21241 h_step_42132) (pow_ne_zero _ (aux_sym_9715 2))) h_step_9411)
        (mul_ne_zero (pow_ne_zero _ (aux_sym_9715 1)) (pow_ne_zero _ (aux_sym_9715 3))),
      eq_of_valuation_lem_19 _ (mul_ne_zero (mul_ne_zero h_step_21241 h_step_42132) (pow_ne_zero _ (aux_sym_9715 2))) h_step_9411,
      eq_of_valuation_lem_19 _ (mul_ne_zero h_step_21241 h_step_42132) (pow_ne_zero _ (aux_sym_9715 2)),
      eq_of_valuation_lem_19 _ h_step_21241 h_step_42132,
      eq_of_valuation_lem_19 _ (pow_ne_zero _ (aux_sym_9715 1)) (pow_ne_zero _ (aux_sym_9715 3)),
      eq_of_valuation_lem_388 _ (aux_sym_9715 2), eq_of_valuation_lem_388 _ (aux_sym_9715 1), eq_of_valuation_lem_388 _ (aux_sym_9715 3)]
    push_cast; ring
  have h_step_33299 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 3 2)) = aux_sym_6360 (S.aux_sym_6643 (aux_sym_68 D b 2 3)) := by
    rw [show aux_sym_68 D b 3 2 = -(aux_sym_68 D b 2 3) by unfold aux_sym_68; ring, Valuation.map_neg]
  refine lt_of_le_of_lt (le_of_valuation_derivation_lem_139 D (S.ap d) b aux_sym_9715 heq hbe htwo) (max_lt ?_ ?_)
  · refine aux_lt_lem_510 h_step_54353 ?_
    rw [S.size, h_step_56050, h_step_5786]
    rw [h_step_14327, aux_sym_5620, h_step_19073, lem] at h_step_48
    linarith
  · refine aux_lt_lem_510 h_step_54353 ?_
    rw [S.size, h_step_5476, h_step_53310, h23, h_step_33299]
    rw [h_step_28607, aux_sym_5620] at h_step_2758
    linarith

theorem eq_of_valuation_lem_13 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  have : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [aux_sym_4, this, Finset.sup_insert, Finset.sup_singleton]
  exact (max_assoc _ _ _).symm

theorem eq_of_valuation_lem_165 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    aux_sym_5 w (aux_sym_648 c) = aux_sym_5 w c ∧ aux_sym_43 w (aux_sym_648 c) = aux_sym_43 w c := by
  have hA : aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := by
    rw [eq_of_valuation_lem_13, eq_of_valuation_lem_13]
    simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact max_comm _ _
  have hbe : aux_sym_246 (aux_sym_648 c) = aux_sym_246 c := by
    simp only [aux_sym_246, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -heq
  refine ⟨by rw [aux_sym_5, aux_sym_5, hA, hbe], ?_⟩
  rw [aux_sym_43, aux_sym_43, hA]
  simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [min_comm]

theorem eq_of_valuation_derivation_lem_126 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (h : aux_sym_644 D w δ c) :
    aux_sym_43 w c = aux_sym w c := by
  have hA := eq_of_valuation_lem_13 w c
  have h0 : aux_sym_4 w c ≠ 0 := by
    intro h0
    have h1 : w (c 0) ≤ aux_sym_4 w c := by rw [hA]; exact le_max_of_le_left (le_max_left _ _)
    rw [h0] at h1
    exact hc 0 ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))
  suffices hle : max (w (c 0)) (w (c 1)) ≤ max (w (c 2)) (w (c 3)) by
    rw [aux_sym_43, aux_sym, min_eq_left hle]
  unfold aux_sym_644 at h
  split_ifs at h with hem
  · by_contra hlt
    push_neg at hlt
    have e1 : aux_sym_4 w c = max (w (c 0)) (w (c 1)) := by rw [hA, max_eq_left hlt.le]
    have : aux_sym w c = 1 := by rw [aux_sym, ← e1, div_self h0]
    exact absurd hem (by rw [this]; exact lt_irrefl _)
  · have h1 := h.1
    have hA' : aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := by
      rw [eq_of_valuation_lem_13, hA]
      simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact max_comm _ _
    rw [aux_sym, hA'] at h1
    simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [div_eq_one_iff_eq h0] at h1
    rw [h1, hA]
    exact le_max_left _ _

theorem aux_ne_zero_lem_847 {F : Type} [Field F] (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (s : Bool) :
    ∀ j, aux_sym_389 s c j ≠ 0 := by
  intro j
  cases s
  · simpa [aux_sym_389] using hc j
  · fin_cases j <;> simp [aux_sym_389, aux_sym_648, hc]

theorem alg_hom_eq_of_derivation_lem_26 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = aux_sym_425 (algebraMap K F z) i a) (h_step_27684 : aux_sym_142 D S.aux_sym_6643 S.δ0 b X)
    (hI : aux_sym_5 S.aux_sym_6643 b < aux_sym_43 S.aux_sym_6643 b ^ 8) :
    ∀ d, aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧ S.w d (aux_sym_2142 D (S.δ d) b) = X := by
  subst hb
  set b := aux_sym_425 (algebraMap K F z) i a with h_step_48490
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_2799 : aux_sym_9970 D b := by
    have := (hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) (by simpa using S.small) S.aux_sym_1668 hz' ha
      (i, false)).1
    simpa [aux_sym_78, aux_sym_389] using this
  have h_step_9317 := h_step_27684
  obtain ⟨⟨s, hs, -, -⟩, aux_sym_6598⟩ := h_step_27684
  have h0 : S.aux_sym_6643 (aux_sym_2142 D S.δ0 b) = X := aux_sym_6598.resolve_left (ne_of_lt hI)
  have step : ∀ d, ∃ s', aux_sym_644 D (S.w d) (S.δ d) (aux_sym_389 s' b) ∧
      aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_389 s' b) ∧
      S.w d (aux_sym_2142 D (S.δ d) (aux_sym_389 s' b)) ^ 2 ≤ aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_389 s' b) ∧
      (s' = true → S.w d (aux_sym_2142 D (S.δ d) (aux_sym_648 b) - aux_sym_2142 D (S.δ d) b) < X) := by
    intro d
    obtain ⟨-, s', hs', hxi, -, -⟩ := alg_hom_lt_of_derivation_lem_17 hC hT S a z hz ha i s hs d
    refine ⟨s', hs', hxi, ?_, ?_⟩
    · have aux_sym_9897 := eq_of_valuation_derivation_lem_126 D (S.w d) (S.δ d) _ (aux_ne_zero_lem_847 b h_step_2799.ne s') hs'
      have hC' := lt_of_derivation_lem_38 S b h_step_2799.ne hI d
      have hns : aux_sym_5 (S.w d) (aux_sym_389 s' b) = aux_sym_5 (S.w d) b ∧
          aux_sym_43 (S.w d) (aux_sym_389 s' b) = aux_sym_43 (S.w d) b := by
        cases s'
        · simp [aux_sym_389]
        · simpa [aux_sym_389] using eq_of_valuation_lem_165 (S.w d) b h_step_2799.eq
      have hlt : aux_sym_5 (S.w d) (aux_sym_389 s' b) < aux_sym (S.w d) (aux_sym_389 s' b) ^ 8 := by
        rw [← aux_sym_9897, hns.1, hns.2]; exact hC'
      unfold aux_sym_2658
      rw [if_pos hlt]
      exact le_max_right _ _
    · intro ht
      subst ht
      exact lt_of_derivation_alg_hom_lem_5 hR hC hT S a z X hz ha htop i b rfl h_step_9317 hI d
        (by simpa [aux_sym_389] using hs')
  have hle : ∀ d, S.w d (aux_sym_2142 D S.δ0 b) ≤ S.aux_sym_6643 (aux_sym_2142 D S.δ0 b) := by
    intro d
    rw [h0]
    obtain ⟨s', -, hxi, hsq, hF⟩ := step d
    have h_step_37400 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_389 s' b) ≤ X ^ 2 := by
      rw [← hxi]; exact htop.1.2.2.2 d
    have hX : S.w d (aux_sym_2142 D (S.δ d) (aux_sym_389 s' b)) ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (hsq.trans h_step_37400)
    have h_step_46079 : S.w d (aux_sym_2142 D (S.δ d) b) ≤ X := by
      cases s'
      · simpa [aux_sym_389] using hX
      · have e := hF rfl
        have hX' : S.w d (aux_sym_2142 D (S.δ d) (aux_sym_648 b)) ≤ X := by simpa [aux_sym_389] using hX
        have : aux_sym_2142 D (S.δ d) b =
            aux_sym_2142 D (S.δ d) (aux_sym_648 b) - (aux_sym_2142 D (S.δ d) (aux_sym_648 b) - aux_sym_2142 D (S.δ d) b) := by ring
        rw [this]
        exact Valuation.map_sub_le _ hX' e.le
    have hE := lt_of_derivation_alg_hom_lem_12 hR hC hT S a z X hz ha htop i b rfl h_step_9317 hI d
    have : aux_sym_2142 D S.δ0 b = aux_sym_2142 D (S.δ d) b - (aux_sym_2142 D (S.δ d) b - aux_sym_2142 D S.δ0 b) := by ring
    rw [this]
    exact Valuation.map_sub_le _ h_step_46079 hE.le
  have aux_sym_3246 := eq_of_derivation_lem_62 S (aux_sym_2142 D S.δ0 b) hle
  intro d
  have aux_sym_6653 : S.w d (aux_sym_2142 D S.δ0 b) = X := (aux_sym_3246 d).trans h0
  have hE := lt_of_derivation_alg_hom_lem_12 hR hC hT S a z X hz ha htop i b rfl h_step_9317 hI d
  have hb' : S.w d (aux_sym_2142 D (S.δ d) b) = X := by
    have : aux_sym_2142 D (S.δ d) b = (aux_sym_2142 D (S.δ d) b - aux_sym_2142 D S.δ0 b) + aux_sym_2142 D S.δ0 b := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [aux_sym_6653]; exact hE)]
    exact aux_sym_6653
  refine ⟨?_, hb'⟩
  obtain ⟨s', -, hxi, hsq, hF⟩ := step d
  have hc' : S.w d (aux_sym_2142 D (S.δ d) (aux_sym_389 s' b)) = X := by
    cases s'
    · simpa [aux_sym_389] using hb'
    · have e := hF rfl
      have : aux_sym_2142 D (S.δ d) (aux_sym_648 b) =
          (aux_sym_2142 D (S.δ d) (aux_sym_648 b) - aux_sym_2142 D (S.δ d) b) + aux_sym_2142 D (S.δ d) b := by ring
      simp only [aux_sym_389, if_true]
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hb']; exact e)]
      exact hb'
  apply le_antisymm (htop.1.2.2.2 d)
  rw [hxi, ← hc']
  exact hsq

theorem eq_of_valuation_lem_251 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    aux_sym_4 w x = max (max (w (x 0)) (w (x 1))) (max (w (x 2)) (w (x 3))) := by
  simp [aux_sym_4, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem eq_of_valuation_lem_356 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 x) = aux_sym_4 w x := by
  rw [eq_of_valuation_lem_251, eq_of_valuation_lem_251]
  simp [aux_sym_648]
  exact max_comm _ _

theorem aux_eq_lem_1706 {F : Type} (x : Fin 4 → F) : aux_sym_648 (aux_sym_648 x) = x := by
  funext i; fin_cases i <;> rfl

theorem finset_le_of_valuation_derivation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_648 y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D y q.1 q.2) := by
  have hy : ∀ i : Fin 4, aux_sym_648 y i = y (i + 2) := by
    intro i; fin_cases i <;> rfl
  refine Finset.sup_le fun q _ => ?_
  refine Finset.le_sup_of_le (Finset.mem_univ (q.1 + 2, q.2 + 2)) (le_of_eq ?_)
  simp only [aux_sym_68, hy]

theorem eq_of_valuation_derivation_lem_146 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    aux_sym_2 D w (aux_sym_648 x) = aux_sym_2 D w x := by
  unfold aux_sym_2
  rw [eq_of_valuation_lem_356]
  congr 1
  refine le_antisymm (finset_le_of_valuation_derivation_lem_8 D w x) ?_
  have h := finset_le_of_valuation_derivation_lem_8 D w (aux_sym_648 x)
  rwa [aux_eq_lem_1706] at h

theorem eq_of_valuation_derivation_lem_340 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    aux_sym_6 D w (aux_sym_648 x) = aux_sym_6 D w x := by
  unfold aux_sym_6
  rw [eq_of_valuation_lem_356]
  simp [aux_sym_68, aux_sym_648, max_comm]

theorem eq_of_valuation_lem_303 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    aux_sym_43 w (aux_sym_648 x) = aux_sym_43 w x := by
  unfold aux_sym_43
  rw [eq_of_valuation_lem_356]
  simp [aux_sym_648, min_comm]

theorem eq_of_valuation_lem_294 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : aux_sym_5 w (aux_sym_648 x) = aux_sym_5 w x := by
  unfold aux_sym_5
  rw [eq_of_valuation_lem_356]
  congr 2
  simp only [aux_sym_246, aux_sym_648]
  simp
  linear_combination -heq

theorem le_of_valuation_derivation_lem_175 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N M Q B : Γ)
    (h2 : w (a 2) = N) (h3 : w (a 3) = N) (hN : N ≠ 0) (h0 : w (a 0) ≤ M)
    (hbe : w (aux_sym_246 a) ≤ M ^ 8) (h13 : w (aux_sym_68 D a 1 3) ≤ Q) (hB : N * w (auxDef_6083 D δ a) ≤ B) :
    w (aux_sym_68 D a 1 3) * N ^ 9 * w (aux_sym_68 D a 0 1) ≤
      max (B * N ^ 13) (max (M ^ 7 * w (aux_sym_3 D δ a 2) ^ 2) (M ^ 9 * Q ^ 2)) := by
  have aux_sym_2090 : a 2 ≠ 0 := by
    intro h; rw [h, map_zero] at h2; exact hN h2.symm
  have key : aux_sym_68 D a 1 3 * (a 2 ^ 8 * a 3 * aux_sym_68 D a 0 1) =
      auxDef_6083 D δ a * a 2 ^ 14 - (a 0 ^ 7 * aux_sym_3 D δ a 2 ^ 2 + aux_sym_246 a * a 0 * aux_sym_68 D a 1 3 ^ 2) := by
    unfold auxDef_6083; field_simp; ring
  have e1 : w (aux_sym_68 D a 1 3 * (a 2 ^ 8 * a 3 * aux_sym_68 D a 0 1)) =
      w (aux_sym_68 D a 1 3) * N ^ 9 * w (aux_sym_68 D a 0 1) := by
    simp only [map_mul, map_pow, h2, h3]
    simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  rw [← e1, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul, map_pow, h2]
    calc w (auxDef_6083 D δ a) * N ^ 14 = N * w (auxDef_6083 D δ a) * N ^ 13 := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ ≤ B * N ^ 13 := mul_le_mul_of_nonneg_right hB zero_le
  · refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h0 7) zero_le
    · rw [map_mul, map_mul, map_pow]
      calc w (aux_sym_246 a) * w (a 0) * w (aux_sym_68 D a 1 3) ^ 2 ≤ M ^ 8 * M * Q ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left₀ zero_le h13 2)
        _ = M ^ 9 * Q ^ 2 := by simp only [pow_succ, pow_zero, one_mul]

theorem le_of_valuation_derivation_lem_36 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N B : Γ)
    (h0 : w (a 0) = N) (hN : N ≠ 0) (hB : N * w (aux_decl_519 D δ a) ≤ B) :
    w (aux_sym_3 D δ a 0) ^ 2 ≤ max (B * N ^ 6)
      (w (a 1) * w (a 2) * w (aux_sym_68 D a 1 3) * w (aux_sym_68 D a 2 3)) := by
  have ha0 : a 0 ≠ 0 := by
    intro h; rw [h, map_zero] at h0; exact hN h0.symm
  have key : aux_sym_3 D δ a 0 ^ 2 = aux_decl_519 D δ a * a 0 ^ 7 - a 1 * a 2 * aux_sym_68 D a 1 3 * aux_sym_68 D a 2 3 := by
    unfold aux_decl_519; field_simp; ring
  rw [← map_pow, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ (le_of_eq (by simp only [map_mul])))
  rw [map_mul, map_pow, h0]
  calc w (aux_decl_519 D δ a) * N ^ 7 = N * w (aux_decl_519 D δ a) * N ^ 6 := by
         simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ B * N ^ 6 := mul_le_mul_of_nonneg_right hB zero_le

theorem eq_of_derivation_lem_651 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 2 * aux_sym_68 D c 0 3 = c 0 * aux_sym_68 D c 2 3 + c 3 * aux_sym_68 D c 0 2 := by
  simp only [aux_sym_68]; ring

theorem eq_of_derivation_lem_594 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 3 * aux_sym_68 D c 1 2 = c 2 * aux_sym_68 D c 1 3 - c 1 * aux_sym_68 D c 2 3 := by
  simp only [aux_sym_68]; ring

theorem eq_of_derivation_lem_189 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h_step_21241 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have hD := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  apply mul_left_cancel₀ h_step_21241
  push_cast at hD
  linear_combination hD

theorem eq_of_derivation_lem_603 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h_step_21241 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * c 1 * aux_sym_68 D c 2 3 = c 0 ^ 7 * c 3 * aux_sym_68 D c 0 1 + aux_sym_246 c * aux_sym_68 D c 1 3 := by
  have hD := eq_of_derivation_lem_189 D c h_step_21241 heq
  simp only [aux_sym_68, aux_sym_246]
  linear_combination (-(c 1 * D (c 3))) * heq + (c 1 * c 3) * hD

theorem eq_of_derivation_lem_21 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h_step_21241 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 3 ^ 7 * c 0 * aux_sym_68 D c 3 2 = c 1 ^ 7 * c 2 * aux_sym_68 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * aux_sym_68 D c 0 2 := by
  have hD := eq_of_derivation_lem_189 D c h_step_21241 heq
  simp only [aux_sym_68]
  linear_combination (c 0 * D (c 2)) * heq - (c 0 * c 2) * hD

theorem eq_of_valuation_lem_416 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    aux_sym_4 w (aux_sym_634 1 x) = aux_sym_4 w x := by
  rw [eq_of_valuation_lem_251, eq_of_valuation_lem_251]
  simp only [aux_sym_634]
  simp
  rw [max_comm (w (x 1)), max_comm (w (x 3))]

theorem eq_of_valuation_lem_204 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    aux_sym_4 w (aux_sym_634 3 x) = aux_sym_4 w x := by
  rw [eq_of_valuation_lem_251, eq_of_valuation_lem_251]
  simp only [aux_sym_634]
  simp
  rw [max_comm (max (w (x 3)) _), max_comm (w (x 1)), max_comm (w (x 3))]

theorem eq_of_derivation_lem_595 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_634 1 x) 2 ^ 2 = aux_sym_3 D δ (aux_sym_634 3 x) 0 ^ 2 := by
  simp only [aux_sym_3, aux_sym_14, aux_sym_634, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem eq_of_valuation_derivation_lem_119 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) ≠ aux_sym_4 w a) (h2 : w (a 2) = aux_sym_4 w a) :
    aux_sym_8363 D w δ a = aux_sym_4 w a * w (auxDef_6083 D δ a) := by
  simp [aux_sym_8363, h0, h2]

theorem eq_of_valuation_derivation_lem_109 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) = aux_sym_4 w a) :
    aux_sym_8363 D w δ a = aux_sym_4 w a * w (aux_decl_519 D δ a) := by
  simp [aux_sym_8363, h0]

theorem aux_lt_lem_642 (N M Q q X : Γ) (h_step_12367 : M < N) (h_step_52482 : 0 < M) (h_step_24650 : 0 < X)
    (h_step_7190 : 0 < N) (hqb : N ^ 7 * M * q ≤ M ^ 8 * Q) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    q * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have h1 : N ^ 5 * (M * X * N ^ 6) ≤ M ^ 5 * (M * X * N ^ 6) := calc
    N ^ 5 * (M * X * N ^ 6) = N ^ 7 * M * (X * N ^ 4) := by
        simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ N ^ 7 * M * (q * Q) := mul_le_mul_of_nonneg_left hcon zero_le
    _ = (N ^ 7 * M * q) * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (M ^ 8 * Q) * Q := mul_le_mul_of_nonneg_right hqb zero_le
    _ = M ^ 6 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 6 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ = M ^ 5 * (M * X * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (mul_pos (mul_pos h_step_52482 h_step_24650) (pow_pos h_step_7190 6))
  exact absurd h2 (not_le.2 (pow_lt_pow_left₀ h_step_12367 zero_le (by norm_num)))

theorem aux_le_lem_4953 (N M Q p X m : Γ) (h_step_12367 : M < N) (h_step_24650 : 0 < X) (h_step_7190 : 0 < N)
    (hm : m ≤ (M * Q) ^ 2) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  calc M ^ 7 * m ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left (hm.trans hY) zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_step_12367 zero_le (by norm_num))
        (mul_pos h_step_24650 (pow_pos h_step_7190 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ Q * N ^ 9 * p := hL

theorem aux_le_lem_1825 (N M Q p X t m : Γ) (h_step_12367 : M < N) (h_step_24650 : 0 < X) (h_step_7190 : 0 < N)
    (h_step_18664 : 0 < Q) (h_step_29241 : 0 < p) (ht : t < 1) (hm : m ≤ max (t * X * N ^ 6) (N * M * Q * p)) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm zero_le) ?_
  rcases max_choice (t * X * N ^ 6) (N * M * Q * p) with e | e <;> rw [e]
  · calc M ^ 7 * (t * X * N ^ 6) ≤ N ^ 7 * (t * X * N ^ 6) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h_step_12367.le 7) zero_le
      _ = t * (X * N ^ 13) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < X * N ^ 13 := mul_lt_of_lt_one_left (mul_pos h_step_24650 (pow_pos h_step_7190 13)) ht
      _ ≤ Q * N ^ 9 * p := hL
  · calc M ^ 7 * (N * M * Q * p) = M ^ 8 * (N * Q * p) := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < N ^ 8 * (N * Q * p) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_step_12367 zero_le (by norm_num))
          (mul_pos (mul_pos h_step_7190 h_step_18664) h_step_29241)
      _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl

theorem aux_lt_lem_1227 (N M Q p X t a m : Γ) (h_step_12367 : M < N) (h_step_7190 : 0 < N)
    (h_step_24650 : 0 < X) (ht : t < 1) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) (hQa : Q ≤ a)
    (hC : a * N ^ 9 * p ≤ max (t * X * N ^ 13) (max (M ^ 7 * m) (M ^ 9 * Q ^ 2)))
    (hm : X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p) :
    p * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have hL : X * N ^ 13 ≤ Q * N ^ 9 * p := calc
    X * N ^ 13 = (X * N ^ 4) * N ^ 9 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (p * Q) * N ^ 9 := mul_le_mul_of_nonneg_right hcon zero_le
    _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have aux_sym_10464 : t * X * N ^ 13 < X * N ^ 13 := by
    rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos h_step_24650 (pow_pos h_step_7190 13)) ht
  have aux_sym_9278 : M ^ 9 * Q ^ 2 < X * N ^ 13 := calc
    M ^ 9 * Q ^ 2 = M ^ 7 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_step_12367 zero_le (by norm_num))
        (mul_pos h_step_24650 (pow_pos h_step_7190 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have hL' : Q * N ^ 9 * p ≤ a * N ^ 9 * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQa zero_le) zero_le
  exact lt_irrefl _ (lt_of_le_of_lt (hL'.trans hC)
    (max_lt (aux_sym_10464.trans_le hL) (max_lt (hm hL) (aux_sym_9278.trans_le hL))))

theorem finset_le_of_valuation_derivation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h_step_7190 : 0 < N)
    (hc0 : w (c 0) ≤ N) (hc1 : w (c 1) ≤ N) (aux_sym_514 : w (c 2) = N) (hc3 : w (c 3) = N)
    (aux_sym_3145 : w (aux_sym_68 D c 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
    (h23 : w (aux_sym_68 D c 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) ≤ w (aux_sym_68 D c 0 2) ∨
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) ≤ w (aux_sym_68 D c 1 3) := by
  generalize hQ : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) = Q at aux_sym_3145 h23 ⊢
  have h_step_18664 : 0 < Q := lt_of_le_of_lt zero_le aux_sym_3145
  rcases le_or_gt Q (w (aux_sym_68 D c 0 2)) with h_step_32407 | h_step_32407
  · exact Or.inl h_step_32407
  rcases le_or_gt Q (w (aux_sym_68 D c 1 3)) with h13 | h13
  · exact Or.inr h13
  exfalso
  have hsym : ∀ i j, w (aux_sym_68 D c j i) = w (aux_sym_68 D c i j) := fun i j => by
    rw [show aux_sym_68 D c j i = -aux_sym_68 D c i j by simp only [aux_sym_68]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (aux_sym_68 D c i i) < Q := fun i => by
    rw [show aux_sym_68 D c i i = 0 by simp only [aux_sym_68]; ring, map_zero]; exact h_step_18664
  have h_step_12017 : w (aux_sym_68 D c 0 3) < Q := by
    have e := congrArg w (eq_of_derivation_lem_651 D c)
    rw [map_mul, aux_sym_514] at e
    have h : N * w (aux_sym_68 D c 0 3) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w (c 0) * w (aux_sym_68 D c 2 3) ≤ N * w (aux_sym_68 D c 2 3) :=
              mul_le_mul_of_nonneg_right hc0 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 h_step_7190
      · rw [map_mul, hc3]; exact mul_lt_mul_of_pos_left h_step_32407 h_step_7190
    exact lt_of_mul_lt_mul_left h zero_le
  have h12 : w (aux_sym_68 D c 1 2) < Q := by
    have e := congrArg w (eq_of_derivation_lem_594 D c)
    rw [map_mul, hc3] at e
    have h : N * w (aux_sym_68 D c 1 2) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, aux_sym_514]; exact mul_lt_mul_of_pos_left h13 h_step_7190
      · rw [map_mul]
        calc w (c 1) * w (aux_sym_68 D c 2 3) ≤ N * w (aux_sym_68 D c 2 3) :=
              mul_le_mul_of_nonneg_right hc1 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 h_step_7190
    exact lt_of_mul_lt_mul_left h zero_le
  have aux_sym_3246 : ∀ r ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), w (aux_sym_68 D c r.1 r.2) < Q := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | assumption
      | (rw [hsym]; assumption)
  have hlt := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le h_step_18664)).2 aux_sym_3246
  rw [hQ] at hlt
  exact lt_irrefl Q hlt

theorem lt_of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (h_step_21241 : (8 : F) ≠ 0) (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h_step_27897 : aux_sym_68 D c 0 1 ≠ 0) (hw : w 2 < 1) (hX : X ≠ 0) (h_step_3470 : aux_sym_644 D w δ c)
    (hz2 : aux_sym_2658 D w δ c = X ^ 2) (h_step_46842 : auxDef_5415 D w δ c ≤ w 2 * X)
    (aux_sym_9897 : aux_sym_43 w c ^ 8 ≤ aux_sym_5 w c) :
    aux_sym_6 D w c * aux_sym_2 D w c < X := by
  have aux_sym_6589 : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc j))
  have hNe := eq_of_valuation_lem_251 w c
  have h_step_22885 := eq_of_valuation_lem_356 w c
  have h_step_37605 := eq_of_valuation_lem_416 w c
  have h_step_36168 := eq_of_valuation_lem_204 w c
  set N := aux_sym_4 w c with hN
  set M := max (w (c 0)) (w (c 1)) with hM
  set M' := max (w (c 2)) (w (c 3)) with hM'
  set Q := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2) with hQ
  set p := w (aux_sym_68 D c 0 1) with hp
  set q := w (aux_sym_68 D c 2 3) with hq
  have h_step_24650 : 0 < X := zero_lt_iff.2 hX
  have hMN : M ≤ N := hNe ▸ le_max_left _ _
  have h_step_52605 : M' ≤ N := hNe ▸ le_max_right _ _
  have h_step_52482 : 0 < M := lt_of_lt_of_le (aux_sym_6589 0) (le_max_left _ _)
  have h_step_7190 : 0 < N := lt_of_lt_of_le h_step_52482 hMN
  have h_step_29241 : 0 < p := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_step_27897)
  have hle : ∀ i j, w (aux_sym_68 D c i j) ≤ Q := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hpQ : p ≤ Q := hle 0 1
  have h_step_18664 : 0 < Q := lt_of_lt_of_le h_step_29241 hpQ
  have h_step_53372 : aux_sym w c = M / N := rfl
  have h_step_40517 : aux_sym_2 D w c = Q / N ^ 2 := rfl
  have h_step_52643 : aux_sym w c * aux_sym_2 D w c = M * Q / N ^ 3 := by
    rw [h_step_53372, h_step_40517, div_mul_div_comm, ← pow_succ']
  by_cases hem : aux_sym w c < 1
  swap
  · exfalso
    unfold aux_sym_644 at h_step_3470
    simp only [hem, ↓reduceIte] at h_step_3470
    obtain ⟨hA, hnb, -, -⟩ := h_step_3470
    have h1 : M = N := by
      refine le_antisymm hMN (not_lt.1 fun h => hem ?_)
      rw [h_step_53372]; exact (div_lt_one₀ h_step_7190).2 h
    have h2 : M' = N := by
      have e : aux_sym w (aux_sym_648 c) = M' / N := by
        unfold aux_sym; rw [h_step_22885]; simp [aux_sym_648, hM']
      rw [e, div_eq_one_iff_eq h_step_7190.ne'] at hA
      exact hA
    have h_step_45983 : aux_sym_43 w c = 1 := by
      have e : aux_sym_43 w c = min M M' / N := rfl
      rw [e, h1, h2, min_self]; exact div_self h_step_7190.ne'
    rw [h_step_45983, one_pow] at aux_sym_9897
    exact absurd hnb (not_lt.2 aux_sym_9897)
  have h_step_12367 : M < N := (div_lt_one₀ h_step_7190).1 (h_step_53372 ▸ hem)
  have h_step_17129 := h_step_3470
  unfold aux_sym_644 at h_step_17129
  simp only [hem, ↓reduceIte] at h_step_17129
  obtain ⟨hpn, hmn⟩ := h_step_17129
  have hR1 : p * N < M * Q := by
    have h : p / N ^ 2 < M * Q / N ^ 3 := h_step_52643 ▸ hpn
    rw [div_lt_div_iff₀ (pow_pos h_step_7190 2) (pow_pos h_step_7190 3)] at h
    have e2 : p * N ^ 3 = p * N * N ^ 2 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rw [e2] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have h_step_2433 : w (aux_sym_3 D δ c 2) < M * Q := by
    have h : w (aux_sym_3 D δ c 2) / N ^ 3 < M * Q / N ^ 3 := h_step_52643 ▸ hmn
    rw [div_lt_div_iff₀ (pow_pos h_step_7190 3) (pow_pos h_step_7190 3)] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have h_step_25552 : M' = N := by
    refine le_antisymm h_step_52605 (not_lt.1 fun h => ?_)
    have h3 := max_lt h_step_12367 h
    rw [← hNe] at h3
    exact lt_irrefl _ h3
  have h_step_32029 : w (aux_sym_246 c) ≤ M ^ 8 := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have h_step_17274 : M ^ 8 ≤ w (aux_sym_246 c) := by
    have e : aux_sym_43 w c = M / N := by
      have e' : aux_sym_43 w c = min M M' / N := rfl
      rw [e', h_step_25552, min_eq_left hMN]
    rw [e, div_pow] at aux_sym_9897
    have h := (div_le_div_iff₀ (pow_pos h_step_7190 8) (pow_pos h_step_7190 8)).1 aux_sym_9897
    exact le_of_mul_le_mul_right h (pow_pos h_step_7190 8)
  have h_step_8698 : w (aux_sym_246 c) = M ^ 8 := le_antisymm h_step_32029 h_step_17274
  have h_step_1456 : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold aux_sym_246; linear_combination heq
  have h23 : w (c 2) = w (c 3) := by
    by_contra aux_sym_8036
    have hlt : w (aux_sym_246 c) < N ^ 8 := h_step_8698 ▸ pow_lt_pow_left₀ h_step_12367 zero_le (by norm_num)
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · have hm : M' = w (c 3) := max_eq_right h.le
      have e : w (aux_sym_246 c) = w (c 3 ^ 8) := by
        rw [h_step_1456]
        exact Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, h_step_25552] at hlt
      exact lt_irrefl _ hlt
    · have hm : M' = w (c 2) := max_eq_left h.le
      have e : w (aux_sym_246 c) = w (c 2 ^ 8) := by
        rw [h_step_1456]
        exact Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, h_step_25552] at hlt
      exact lt_irrefl _ hlt
  have aux_sym_514 : w (c 2) = N := by
    rw [← h_step_25552, hM', h23, max_self]
  have hc3 : w (c 3) = N := h23 ▸ aux_sym_514
  have hc0 : w (c 0) ≤ M := le_max_left _ _
  have hc1 : w (c 1) ≤ M := le_max_right _ _
  have h_step_18870 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have h_step_51553 : aux_sym w c ≠ 0 := by
    rw [h_step_53372]; exact div_ne_zero h_step_52482.ne' h_step_7190.ne'
  have hnb : aux_sym_5 w c = aux_sym w c ^ 8 := by
    have e : aux_sym_5 w c = w (aux_sym_246 c) / N ^ 8 := rfl
    rw [e, h_step_8698, h_step_53372, div_pow]
  have h_step_3163 : aux_sym_7 D w c = (aux_sym w c * aux_sym_2 D w c) ^ 4 := by
    unfold aux_sym_7
    rw [hnb, max_eq_left (mul_le_of_le_one_left zero_le h_step_18870)]
    field_simp
  have hY : (M * Q) ^ 2 ≤ X * N ^ 6 := by
    have h1 : aux_sym_7 D w c ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
    rw [h_step_3163, h_step_52643] at h1
    have h2 : ((M * Q / N ^ 3) ^ 2) ^ 2 ≤ X ^ 2 := by rw [← pow_mul]; exact h1
    have h3 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos h_step_7190 3) 2), ← pow_mul] at h3
    exact h3
  have hgoal : aux_sym_6 D w c * aux_sym_2 D w c = max p q * Q / N ^ 4 := by
    have e : aux_sym_6 D w c = max p q / N ^ 2 := rfl
    rw [e, h_step_40517, div_mul_div_comm, ← pow_add]
  have hqb : N ^ 7 * M * q ≤ M ^ 8 * Q := by
    have h_step_41736 : M ^ 7 * N * p < M ^ 8 * Q := by
      calc M ^ 7 * N * p = M ^ 7 * (p * N) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
        _ < M ^ 7 * (M * Q) := mul_lt_mul_of_pos_left hR1 (pow_pos h_step_52482 7)
        _ = M ^ 8 * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rcases le_total (w (c 0)) (w (c 1)) with aux_sym_3145 | aux_sym_3145
    · have hm : M = w (c 1) := max_eq_right aux_sym_3145
      have e := congrArg w (eq_of_derivation_lem_603 D c h_step_21241 heq)
      rw [map_mul, map_mul, map_pow, aux_sym_514, ← hm] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_mul, map_pow, hc3]
        calc w (c 0) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc0 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := h_step_41736.le
      · rw [map_mul]; exact mul_le_mul' h_step_32029 (hle 1 3)
    · have hm : M = w (c 0) := max_eq_left aux_sym_3145
      have e := congrArg w (eq_of_derivation_lem_21 D c h_step_21241 heq)
      have h_step_41307 : w (aux_sym_68 D c 3 2) = q := by
        rw [hq, show aux_sym_68 D c 3 2 = -aux_sym_68 D c 2 3 by simp only [aux_sym_68]; ring, Valuation.map_neg]
      rw [map_mul, map_mul, map_pow, hc3, ← hm, h_step_41307] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · have h_step_9701 : w (aux_sym_68 D c 1 0) = p := by
          rw [hp, show aux_sym_68 D c 1 0 = -aux_sym_68 D c 0 1 by simp only [aux_sym_68]; ring, Valuation.map_neg]
        rw [map_mul, map_mul, map_pow, aux_sym_514, h_step_9701]
        calc w (c 1) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc1 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := h_step_41736.le
      · rw [map_mul]
        refine mul_le_mul' ?_ (hle 0 2)
        rw [Valuation.map_sub_swap]; exact h_step_32029

  rw [hgoal, div_lt_iff₀ (pow_pos h_step_7190 4)]
  unfold auxDef_5415 at h_step_46842
  split_ifs at h_step_46842 with h_step_41736
  · have h := lt_of_le_of_lt h_step_46842 (mul_lt_of_lt_one_left h_step_24650 hw)
    rw [hgoal, div_lt_iff₀ (pow_pos h_step_7190 4)] at h
    exact h
  have h_step_33569 : ∀ k, aux_sym_8363 D w δ (aux_sym_634 k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k c)) (Finset.mem_univ k)) h_step_46842
  have h_step_2817 : w (c 0) ≠ N := (lt_of_le_of_lt hc0 h_step_12367).ne
  have h_step_19630 : w (c 1) ≠ N := (lt_of_le_of_lt hc1 h_step_12367).ne
  have hB0 : N * w (auxDef_6083 D δ c) ≤ w 2 * X := by
    have h := h_step_33569 0
    rw [show aux_sym_634 0 c = c from rfl, eq_of_valuation_derivation_lem_119 D w δ c h_step_2817 aux_sym_514] at h
    exact h
  have hB1 : N * w (auxDef_6083 D δ (aux_sym_634 1 c)) ≤ w 2 * X := by
    have h := h_step_33569 1
    rw [eq_of_valuation_derivation_lem_119 D w δ (aux_sym_634 1 c) (h_step_37605 ▸ h_step_19630) (h_step_37605 ▸ hc3), h_step_37605] at h
    exact h
  have aux_sym_8842 : N * w (aux_decl_519 D δ (aux_sym_634 3 c)) ≤ w 2 * X := by
    have h := h_step_33569 3
    rw [eq_of_valuation_derivation_lem_109 D w δ (aux_sym_634 3 c) (h_step_36168 ▸ hc3), h_step_36168] at h
    exact h
  have aux_sym_9176 := le_of_valuation_derivation_lem_175 D w δ c N M Q (w 2 * X) aux_sym_514 hc3 h_step_7190.ne' hc0 h_step_32029
    (hle 1 3) hB0
  have aux_sym_9197 := le_of_valuation_derivation_lem_175 D w δ (aux_sym_634 1 c) N M Q (w 2 * X) hc3 aux_sym_514 h_step_7190.ne' hc1
    (by show w (c 1 ^ 8 - c 0 ^ 8) ≤ M ^ 8; rw [Valuation.map_sub_swap]; exact h_step_32029)
    (hle 0 2) hB1
  have aux_sym_2909 := le_of_valuation_derivation_lem_36 D w δ (aux_sym_634 3 c) N (w 2 * X) hc3 h_step_7190.ne' aux_sym_8842
  have hp1 : w (aux_sym_68 D (aux_sym_634 1 c) 0 1) = p := by
    rw [hp, show aux_sym_68 D (aux_sym_634 1 c) 0 1 = -aux_sym_68 D c 0 1 by simp only [aux_sym_68, aux_sym_634]; simp,
      Valuation.map_neg]
  have h13 : w (aux_sym_68 D (aux_sym_634 1 c) 1 3) = w (aux_sym_68 D c 0 2) := rfl
  rw [hp1, h13, ← map_pow, eq_of_derivation_lem_595, map_pow] at aux_sym_9197
  have aux_sym_1236 : w (aux_sym_3 D δ (aux_sym_634 3 c) 0) ^ 2 ≤ max (w 2 * X * N ^ 6) (N * M * Q * p) := by
    refine aux_sym_2909.trans (max_le_max le_rfl ?_)
    have e1 : w (aux_sym_634 3 c 1) = N := aux_sym_514
    have aux_sym_7858 : w (aux_sym_68 D (aux_sym_634 3 c) 2 3) = p := by
      rw [hp, show aux_sym_68 D (aux_sym_634 3 c) 2 3 = -aux_sym_68 D c 0 1 by simp only [aux_sym_68, aux_sym_634]; simp,
        Valuation.map_neg]
    have aux_sym_755 : w (aux_sym_68 D (aux_sym_634 3 c) 1 3) ≤ Q := by
      rw [show aux_sym_68 D (aux_sym_634 3 c) 1 3 = -aux_sym_68 D c 0 2 by simp only [aux_sym_68, aux_sym_634]; simp,
        Valuation.map_neg]
      exact hle 0 2
    rw [e1, aux_sym_7858]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' (mul_le_mul_of_nonneg_left hc1 zero_le) aux_sym_755)
      zero_le

  have h_step_28014 : p < Q := by
    have h : N * p < N * Q := by
      calc N * p = p * N := mul_comm _ _
        _ < M * Q := hR1
        _ ≤ N * Q := mul_le_mul_of_nonneg_right hMN zero_le
    exact lt_of_mul_lt_mul_left h zero_le
  have h_step_3981 : q < Q := by
    have h : N ^ 7 * M * q < N ^ 7 * M * Q := by
      calc N ^ 7 * M * q ≤ M ^ 8 * Q := hqb
        _ = M ^ 7 * (M * Q) := by rw [pow_succ, mul_assoc]
        _ < N ^ 7 * (M * Q) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_step_12367 zero_le (by norm_num))
            (mul_pos h_step_52482 h_step_18664)
        _ = N ^ 7 * M * Q := (mul_assoc _ _ _).symm
    exact lt_of_mul_lt_mul_left h zero_le
  have h_step_13145 := finset_le_of_valuation_derivation_lem_13 D w c N h_step_7190 (hc0.trans hMN) (hc1.trans hMN) aux_sym_514 hc3
    h_step_28014 h_step_3981
  have h_step_23864 := aux_lt_lem_642 N M Q q X h_step_12367 h_step_52482 h_step_24650 h_step_7190 hqb hY
  have h_step_2127 : p * Q < X * N ^ 4 := by
    rcases h_step_13145 with h_step_32407 | h13
    · exact aux_lt_lem_1227 N M Q p X (w 2) _ _ h_step_12367 h_step_7190 h_step_24650 hw hY h_step_32407 aux_sym_9197
        (aux_le_lem_1825 N M Q p X (w 2) _ h_step_12367 h_step_24650 h_step_7190 h_step_18664 h_step_29241 hw aux_sym_1236)
    · exact aux_lt_lem_1227 N M Q p X (w 2) _ _ h_step_12367 h_step_7190 h_step_24650 hw hY h13 aux_sym_9176
        (aux_le_lem_4953 N M Q p X _ h_step_12367 h_step_24650 h_step_7190
          (pow_le_pow_left₀ zero_le h_step_2433.le 2) hY)
  rcases max_choice p q with e | e <;> rw [e]
  · exact h_step_2127
  · exact h_step_23864

theorem lt_of_derivation_alg_hom_lem_10 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = aux_sym_425 (algebraMap K F z) i a) (h_step_27684 : aux_sym_142 D S.aux_sym_6643 S.δ0 b X)
    (h_step_41930 : aux_sym_43 S.aux_sym_6643 b ^ 8 ≤ aux_sym_5 S.aux_sym_6643 b) :
    aux_sym_6 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b < X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_21241 : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e]; exact (map_ne_zero _).2 (by norm_num)
  have h_step_41736 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have hX : X ≠ 0 := htop.1.1
  obtain ⟨⟨s, hs, hz2, h_step_46842⟩, -⟩ := h_step_27684
  have h_step_42545 : aux_sym_9970 D b := by
    have h := (hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) h_step_41736 S.aux_sym_1668 hζ ha (i, false)).1
    rw [hb]; exact h
  cases s
  · exact lt_of_valuation_derivation_lem_4 D S.aux_sym_6643 S.δ0 b X h_step_21241 h_step_42545.ne h_step_42545.eq
      (h_step_42545.aux_sym_8187 0 1 (by decide)) h_step_41736 hX hs hz2 h_step_46842 h_step_41930
  · have h_step_33625 : aux_sym_9970 D (aux_sym_648 b) := by
      have h := (hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) h_step_41736 S.aux_sym_1668 hζ ha (i, true)).1
      rw [hb]; exact h
    have key := lt_of_valuation_derivation_lem_4 D S.aux_sym_6643 S.δ0 (aux_sym_648 b) X h_step_21241 h_step_33625.ne h_step_33625.eq
      (h_step_33625.aux_sym_8187 0 1 (by decide)) h_step_41736 hX hs hz2 h_step_46842
      (by rw [eq_of_valuation_lem_303, eq_of_valuation_lem_294 _ _ h_step_42545.eq]; exact h_step_41930)
    rwa [eq_of_valuation_derivation_lem_340, eq_of_valuation_derivation_lem_146] at key

theorem aux_eq_lem_14573 {F : Type} (b : Fin 4 → F) (i : Fin 4) :
    aux_sym_648 b i = b (i + 2) := by
  fin_cases i <;> rfl

theorem aux_eq_lem_2792 (i : Fin 4) : i + 2 + 2 = i := by
  fin_cases i <;> rfl

theorem eq_of_valuation_lem_286 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    show w (aux_sym_648 b i) ≤ _
    rw [aux_eq_lem_14573]
    exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    show w (b i) ≤ _
    calc w (b i) = w (aux_sym_648 b (i + 2)) := by
          rw [aux_eq_lem_14573, aux_eq_lem_2792]
      _ ≤ _ := Finset.le_sup (f := fun j => w (aux_sym_648 b j)) (Finset.mem_univ _)

theorem eq_of_derivation_lem_780 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (i j : Fin 4) :
    aux_sym_68 D (aux_sym_648 b) i j = aux_sym_68 D b (i + 2) (j + 2) := by
  simp only [aux_sym_68, aux_eq_lem_14573]

theorem eq_of_valuation_derivation_lem_139 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_2 D w (aux_sym_648 b) = aux_sym_2 D w b := by
  unfold aux_sym_2
  rw [eq_of_valuation_lem_286]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    show w (aux_sym_68 D (aux_sym_648 b) q.1 q.2) ≤ _
    rw [eq_of_derivation_lem_780]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    show w (aux_sym_68 D b q.1 q.2) ≤ _
    calc w (aux_sym_68 D b q.1 q.2) = w (aux_sym_68 D (aux_sym_648 b) (q.1 + 2) (q.2 + 2)) := by
          rw [eq_of_derivation_lem_780, aux_eq_lem_2792, aux_eq_lem_2792]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_648 b) q.1 q.2))
          (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem eq_of_valuation_derivation_lem_266 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_6 D w (aux_sym_648 b) = aux_sym_6 D w b := by
  unfold aux_sym_6
  rw [eq_of_valuation_lem_286, eq_of_derivation_lem_780, eq_of_derivation_lem_780, max_comm]
  rfl

theorem eq_of_valuation_lem_412 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_43 w (aux_sym_648 b) = aux_sym_43 w b := by
  unfold aux_sym_43
  rw [eq_of_valuation_lem_286, min_comm]
  rfl

theorem eq_of_valuation_lem_64 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : aux_sym_5 w (aux_sym_648 b) = aux_sym_5 w b := by
  unfold aux_sym_5
  rw [eq_of_valuation_lem_286]
  congr 2
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq
theorem eq_of_valuation_derivation_lem_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hw : w 2 < 1)
    (h_step_41930 : aux_sym_43 w c ^ 8 ≤ aux_sym_5 w c) (hG : aux_sym_6 D w c * aux_sym_2 D w c < X) (hs : aux_sym_644 D w δ c)
    (hz2 : aux_sym_2658 D w δ c = X ^ 2) : w (derivationDef_132 D c) = X := by
  have hle : ∀ j, w (c j) ≤ aux_sym_4 w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have hpos : ∀ j, 0 < w (c j) := fun j => (Valuation.pos_iff w).2 (hc j)
  have aux_sym_6804 : 0 < aux_sym_4 w c := lt_of_lt_of_le (hpos 0) (hle 0)
  have hm0 : 0 < max (w (c 0)) (w (c 1)) := lt_of_lt_of_le (hpos 0) (le_max_left _ _)
  have hmN : max (w (c 0)) (w (c 1)) ≤ aux_sym_4 w c := max_le (hle 0) (hle 1)
  have h_step_7108 : aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      show w (c j) ≤ _
      fin_cases j <;> simp
    · exact max_le hmN (max_le (hle 2) (hle 3))
  have hem : aux_sym w c < 1 := by
    by_contra hcon
    unfold aux_sym_644 at hs
    rw [if_neg hcon] at hs
    obtain ⟨h1, h2, -, -⟩ := hs
    have h_step_36677 : max (w (c 0)) (w (c 1)) = aux_sym_4 w c :=
      le_antisymm hmN (not_lt.1 fun h => hcon ((div_lt_one₀ aux_sym_6804).2 h))
    have h23 : max (w (c 2)) (w (c 3)) = aux_sym_4 w c := by
      have : aux_sym w (aux_sym_648 c) = max (w (c 2)) (w (c 3)) / aux_sym_4 w c := by
        unfold aux_sym; rw [eq_of_valuation_lem_286]; rfl
      rw [this, div_eq_one_iff_eq aux_sym_6804.ne'] at h1
      exact h1
    have h_step_45983 : aux_sym_43 w c = 1 := by
      unfold aux_sym_43; rw [h_step_36677, h23, min_self, div_self aux_sym_6804.ne']
    rw [h_step_45983, one_pow] at h_step_41930
    exact absurd (lt_of_le_of_lt h_step_41930 h2) (lt_irrefl _)
  have h_step_52370 : max (w (c 0)) (w (c 1)) < aux_sym_4 w c := (div_lt_one₀ aux_sym_6804).1 hem
  have h23 : max (w (c 2)) (w (c 3)) = aux_sym_4 w c := by
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
    · rw [h_step_7108, max_eq_right h]
    · exfalso; rw [h_step_7108, max_eq_left h] at h_step_52370; exact lt_irrefl _ h_step_52370
  have aux_sym_9897 : aux_sym_43 w c = aux_sym w c := by
    unfold aux_sym_43 aux_sym; rw [h23, min_eq_left hmN]
  have h_step_16991 : aux_sym w c ≠ 0 := div_ne_zero hm0.ne' aux_sym_6804.ne'
  have hmem : max (w (c 0)) (w (c 1)) = aux_sym w c * aux_sym_4 w c :=
    (div_mul_cancel₀ _ aux_sym_6804.ne').symm
  have h_step_32171 : w (aux_sym_246 c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold aux_sym_246
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have hnb : aux_sym_5 w c = aux_sym w c ^ 8 := by
    apply le_antisymm
    · unfold aux_sym_5 aux_sym
      rw [div_pow, div_le_iff₀ (pow_pos aux_sym_6804 8), div_mul_cancel₀ _ (pow_ne_zero 8 aux_sym_6804.ne')]
      exact h_step_32171
    · rw [← aux_sym_9897]; exact h_step_41930
  have hbe : w (aux_sym_246 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb
    unfold aux_sym_5 aux_sym at this
    rw [div_pow, div_left_inj' (pow_ne_zero 8 aux_sym_6804.ne')] at this
    exact this
  have hc3 : w (c 3) = aux_sym_4 w c := by
    by_contra h3
    have h_step_54981 : w (c 3) < aux_sym_4 w c := lt_of_le_of_ne (hle 3) h3
    have h2 : w (c 2) = aux_sym_4 w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rw [max_eq_left h] at h23; exact h23
    have hdiff : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by unfold aux_sym_246; linear_combination heq
    have aux_sym_6589 : w (c 2 ^ 8 - c 3 ^ 8) = aux_sym_4 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h2]
      rw [Valuation.map_pow, Valuation.map_pow, h2]
      exact pow_lt_pow_left₀ h_step_54981 zero_le (by norm_num)
    rw [← hdiff, hbe] at aux_sym_6589
    exact absurd aux_sym_6589 (pow_lt_pow_left₀ h_step_52370 zero_le (by norm_num)).ne
  have hsum : w (c 0 + c 1) = max (w (c 0)) (w (c 1)) := by
    have hfac : aux_sym_246 c =
        (c 0 + c 1) * ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) := by
      unfold aux_sym_246; ring
    have aux_sym_4074 : w (c 0 ^ 2 + c 1 ^ 2) ≤ max (w (c 0)) (w (c 1)) ^ 2 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    have h_step_6837 : w (c 0 ^ 4 + c 1 ^ 4) ≤ max (w (c 0)) (w (c 1)) ^ 4 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 4
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 4
    have h_step_12352 : w ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) ≤
        max (w (c 0)) (w (c 1)) ^ 7 := by
      rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ max (w (c 0)) (w (c 1)) *
            (max (w (c 0)) (w (c 1)) ^ 2 * max (w (c 0)) (w (c 1)) ^ 4) :=
            mul_le_mul' (Valuation.map_sub w _ _) (mul_le_mul' aux_sym_4074 h_step_6837)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    refine le_antisymm (Valuation.map_add w _ _) (not_lt.1 fun hlt => ?_)
    have h_step_8410 : w (aux_sym_246 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
      rw [hfac, Valuation.map_mul]
      calc _ ≤ w (c 0 + c 1) * max (w (c 0)) (w (c 1)) ^ 7 := mul_le_mul' le_rfl h_step_12352
        _ < max (w (c 0)) (w (c 1)) * max (w (c 0)) (w (c 1)) ^ 7 :=
            mul_lt_mul_of_pos_right hlt (pow_pos hm0 7)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact absurd hbe h_step_8410.ne
  have h_step_18870 : w 4 ≤ 1 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4, Valuation.map_mul]; exact mul_le_one' hw.le hw.le
  have h_step_3163 : aux_sym_7 D w c = (aux_sym_2 D w c * aux_sym w c) ^ 4 := by
    unfold aux_sym_7
    rw [hnb, max_eq_left (mul_le_of_le_one_left' h_step_18870),
      div_eq_iff (mul_ne_zero (pow_ne_zero _ h_step_16991) (pow_ne_zero _ h_step_16991))]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_39427 : aux_sym_2658 D w δ c = max ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) ((aux_sym_2 D w c * aux_sym w c) ^ 4) := by
    unfold aux_sym_2658
    rw [if_neg (by rw [hnb]; exact lt_irrefl _), h_step_3163, max_eq_left zero_le]
  have hX : X = (aux_sym_2 D w c * aux_sym w c) ^ 2 := by
    have hlt : (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
    rw [hz2] at h_step_39427
    have h4 : X ^ 2 = ((aux_sym_2 D w c * aux_sym w c) ^ 2) ^ 2 := by
      rcases le_total ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) ((aux_sym_2 D w c * aux_sym w c) ^ 4) with h | h
      · calc X ^ 2 = _ := h_step_39427
          _ = (aux_sym_2 D w c * aux_sym w c) ^ 4 := max_eq_right h
          _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [max_eq_left h] at h_step_39427; exact absurd h_step_39427 hlt.ne'
    rcases lt_trichotomy X ((aux_sym_2 D w c * aux_sym w c) ^ 2) with h | h | h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne
    · exact h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne'
  have h_step_4308 : 0 < aux_sym_2 D w c := by
    by_contra h
    have h0 : aux_sym_2 D w c = 0 := le_antisymm (not_lt.1 h) zero_le
    rw [h0, zero_mul, zero_pow two_ne_zero] at hX
    rw [hX] at hG
    exact not_lt.2 zero_le hG
  have hnn : aux_sym_6 D w c < aux_sym_2 D w c * aux_sym w c ^ 2 := by
    refine lt_of_mul_lt_mul_right (a := aux_sym_2 D w c) ?_ zero_le
    calc aux_sym_6 D w c * aux_sym_2 D w c < X := hG
      _ = aux_sym_2 D w c * aux_sym w c ^ 2 * aux_sym_2 D w c := by
        rw [hX]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hP : ∀ i j, w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    intro i j
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hswap : ∀ i j, w (aux_sym_68 D c j i) = w (aux_sym_68 D c i j) := by
    intro i j; unfold aux_sym_68; exact Valuation.map_sub_swap w _ _
  have h_step_5230 : 0 < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := mul_pos h_step_4308 (pow_pos aux_sym_6804 2)
  have h_step_27543 := hs
  unfold aux_sym_644 at h_step_27543
  rw [if_pos hem] at h_step_27543
  have h_step_21320 : w (aux_sym_68 D c 0 1) < aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 2 :=
    (div_lt_iff₀ (pow_pos aux_sym_6804 2)).1 h_step_27543.1
  have h_step_4541 : w (aux_sym_68 D c 0 1) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 :=
    lt_of_lt_of_le h_step_21320 (mul_le_mul' (mul_le_of_le_one_left' hem.le) le_rfl)
  have h_step_9652 : w (aux_sym_68 D c 2 3) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    calc w (aux_sym_68 D c 2 3) ≤ max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) := le_max_right _ _
      _ = aux_sym_6 D w c * aux_sym_4 w c ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804.ne')).symm
      _ < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := mul_lt_mul_of_pos_right
          (lt_of_lt_of_le hnn (mul_le_of_le_one_right' (pow_le_one' hem.le 2))) (pow_pos aux_sym_6804 2)
  have hQ : max (w (aux_sym_68 D c 3 0)) (w (aux_sym_68 D c 3 1)) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    refine le_antisymm (max_le (hP 3 0) (hP 3 1)) (not_lt.1 fun hlt => ?_)
    have h_step_38790 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h31 := lt_of_le_of_lt (le_max_right _ _) hlt
    have h_step_10441 : ∀ k, w (aux_sym_68 D c 3 k) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 →
        w (aux_sym_68 D c 2 k) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
      intro k hk
      have aux_sym_8526 : c 3 * aux_sym_68 D c 2 k = c 2 * aux_sym_68 D c 3 k + c k * aux_sym_68 D c 2 3 := by unfold aux_sym_68; ring
      refine lt_of_mul_lt_mul_left (a := aux_sym_4 w c) ?_ zero_le
      calc aux_sym_4 w c * w (aux_sym_68 D c 2 k) = w (c 3 * aux_sym_68 D c 2 k) := by rw [Valuation.map_mul, hc3]
        _ = w (c 2 * aux_sym_68 D c 3 k + c k * aux_sym_68 D c 2 3) := by rw [aux_sym_8526]
        _ ≤ max (w (c 2 * aux_sym_68 D c 3 k)) (w (c k * aux_sym_68 D c 2 3)) :=      Valuation.map_add w _ _
        _ < aux_sym_4 w c * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) := by
          rw [Valuation.map_mul, Valuation.map_mul]
          refine max_lt ?_ ?_
          · calc w (c 2) * w (aux_sym_68 D c 3 k) ≤ aux_sym_4 w c * w (aux_sym_68 D c 3 k) := mul_le_mul' (hle 2) le_rfl
              _ < _ := mul_lt_mul_of_pos_left hk aux_sym_6804
          · calc w (c k) * w (aux_sym_68 D c 2 3) ≤ aux_sym_4 w c * w (aux_sym_68 D c 2 3) := mul_le_mul' (hle k) le_rfl
              _ < _ := mul_lt_mul_of_pos_left h_step_9652 aux_sym_6804
    have hii : ∀ i, w (aux_sym_68 D c i i) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := fun i => by
      unfold aux_sym_68; rw [sub_self, Valuation.map_zero]; exact h_step_5230
    have h_step_41701 := h_step_10441 0 h_step_38790
    have h21 := h_step_10441 1 h31
    have h_step_32407 : w (aux_sym_68 D c 0 2) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by rw [hswap]; exact h_step_41701
    have h12 : w (aux_sym_68 D c 1 2) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by rw [hswap]; exact h21
    have h_step_12017 : w (aux_sym_68 D c 0 3) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by rw [hswap]; exact h_step_38790
    have h13 : w (aux_sym_68 D c 1 3) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by rw [hswap]; exact h31
    have h_step_42554 : w (aux_sym_68 D c 1 0) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by rw [hswap]; exact h_step_4541
    have h32 : w (aux_sym_68 D c 3 2) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by rw [hswap]; exact h_step_9652
    have aux_sym_3246 : ∀ i j, w (aux_sym_68 D c i j) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
          | exact hii _ | exact h_step_4541 | exact h_step_32407 | exact h_step_12017 | exact h_step_42554 | exact h12
          | exact h13 | exact h_step_41701 | exact h21 | exact h_step_9652 | exact h_step_38790 | exact h31
          | exact h32
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
    have hsup : aux_sym_2 D w c * aux_sym_4 w c ^ 2 = w (aux_sym_68 D c q.1 q.2) := by
      rw [← hq]; unfold aux_sym_2; exact div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804.ne')
    exact lt_irrefl _ (hsup ▸ aux_sym_3246 q.1 q.2)
  have he : aux_sym_68 D c 3 0 * c 1 - aux_sym_68 D c 3 1 * c 0 = c 3 * aux_sym_68 D c 1 0 := by unfold aux_sym_68; ring
  have aux_sym_398 : w (c 3 * aux_sym_68 D c 1 0) < max (w (c 0)) (w (c 1)) * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) := by
    rw [Valuation.map_mul, hc3, hswap, hmem]
    calc aux_sym_4 w c * w (aux_sym_68 D c 0 1) < aux_sym_4 w c * (aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 2) :=
          mul_lt_mul_of_pos_left h_step_21320 aux_sym_6804
      _ = aux_sym w c * aux_sym_4 w c * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_2030 : w (aux_sym_68 D c 3 0 + aux_sym_68 D c 3 1) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    rcases le_total (w (c 1)) (w (c 0)) with aux_sym_3145 | aux_sym_3145
    · rw [max_eq_left aux_sym_3145] at aux_sym_398 hsum
      have hu : w (aux_sym_68 D c 3 0) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
        by_contra hu
        have hu' := lt_of_le_of_ne (hP 3 0) hu
        have aux_sym_6589 : w (aux_sym_68 D c 3 1) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
          rcases le_total (w (aux_sym_68 D c 3 0)) (w (aux_sym_68 D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact hQ
          · rw [max_eq_left h] at hQ; exact absurd hQ hu
        have h1 : w (aux_sym_68 D c 3 0 * c 1) = w (aux_sym_68 D c 3 1) * w (c 0) := by
          rw [show aux_sym_68 D c 3 0 * c 1 = aux_sym_68 D c 3 1 * c 0 + c 3 * aux_sym_68 D c 1 0 by rw [← he]; ring]
          rw [Valuation.map_add_eq_of_lt_left, Valuation.map_mul]
          simp only [Valuation.map_mul] at aux_sym_398 ⊢; rw [aux_sym_6589]; exact aux_sym_398.trans_eq (mul_comm _ _)
        have h2 : w (aux_sym_68 D c 3 0 * c 1) < w (aux_sym_68 D c 3 1) * w (c 0) := by
          rw [Valuation.map_mul, aux_sym_6589]
          calc w (aux_sym_68 D c 3 0) * w (c 1) ≤ w (aux_sym_68 D c 3 0) * w (c 0) := mul_le_mul' le_rfl aux_sym_3145
            _ < aux_sym_2 D w c * aux_sym_4 w c ^ 2 * w (c 0) := mul_lt_mul_of_pos_right hu' (hpos 0)
        exact absurd h1 h2.ne
      have h3 : (aux_sym_68 D c 3 0 + aux_sym_68 D c 3 1) * c 0 = aux_sym_68 D c 3 0 * (c 0 + c 1) - c 3 * aux_sym_68 D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((aux_sym_68 D c 3 0 + aux_sym_68 D c 3 1) * c 0) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 * w (c 0) := by
        rw [h3, Valuation.map_sub_eq_of_lt_left, Valuation.map_mul, hu, hsum]
        simp only [Valuation.map_mul] at aux_sym_398 ⊢; rw [hu, hsum]
        exact aux_sym_398.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 0).ne' h4
    · rw [max_eq_right aux_sym_3145] at aux_sym_398 hsum
      have aux_sym_6589 : w (aux_sym_68 D c 3 1) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
        by_contra aux_sym_6589
        have hv' := lt_of_le_of_ne (hP 3 1) aux_sym_6589
        have hu : w (aux_sym_68 D c 3 0) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
          rcases le_total (w (aux_sym_68 D c 3 0)) (w (aux_sym_68 D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact absurd hQ aux_sym_6589
          · rw [max_eq_left h] at hQ; exact hQ
        have h1 : w (aux_sym_68 D c 3 0 * c 1) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 * w (c 1) := by
          rw [Valuation.map_mul, hu]
        have h2 : w (aux_sym_68 D c 3 0 * c 1) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 * w (c 1) := by
          rw [show aux_sym_68 D c 3 0 * c 1 = aux_sym_68 D c 3 1 * c 0 + c 3 * aux_sym_68 D c 1 0 by rw [← he]; ring]
          refine lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_mul]
            calc w (aux_sym_68 D c 3 1) * w (c 0) ≤ w (aux_sym_68 D c 3 1) * w (c 1) := mul_le_mul' le_rfl aux_sym_3145
              _ < aux_sym_2 D w c * aux_sym_4 w c ^ 2 * w (c 1) := mul_lt_mul_of_pos_right hv' (hpos 1)
          · exact aux_sym_398.trans_eq (mul_comm _ _)
        exact absurd h1 h2.ne
      have h3 : (aux_sym_68 D c 3 0 + aux_sym_68 D c 3 1) * c 1 = aux_sym_68 D c 3 1 * (c 0 + c 1) + c 3 * aux_sym_68 D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((aux_sym_68 D c 3 0 + aux_sym_68 D c 3 1) * c 1) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 * w (c 1) := by
        rw [h3, Valuation.map_add_eq_of_lt_left, Valuation.map_mul, aux_sym_6589, hsum]
        simp only [Valuation.map_mul] at aux_sym_398 ⊢; rw [aux_sym_6589, hsum]
        exact aux_sym_398.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 1).ne' h4
  have htop : derivationDef_132 D c = (aux_sym_68 D c 3 0 + aux_sym_68 D c 3 1) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6 := by
    unfold derivationDef_132 aux_sym_68; rw [map_add]; ring
  rw [htop, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, h_step_2030, hsum, hc3, hX, hmem, div_eq_iff (pow_ne_zero 6 aux_sym_6804.ne')]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem eq_of_derivation_alg_hom_lem_13 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = aux_sym_425 (algebraMap K F z) i a) (h_step_27684 : aux_sym_142 D S.aux_sym_6643 S.δ0 b X)
    (h_step_41930 : aux_sym_43 S.aux_sym_6643 b ^ 8 ≤ aux_sym_5 S.aux_sym_6643 b) (hG : aux_sym_6 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b < X) (s : Bool)
    (hs : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_389 s b)) (hz2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_389 s b) = X ^ 2) :
    S.aux_sym_6643 (derivationDef_132 D (aux_sym_389 s b)) = X := by
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_7384 := (hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) aux_sym_5848 S.aux_sym_1668 hz' ha (i, s)).1
  have h_step_6101 := (hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) aux_sym_5848 S.aux_sym_1668 hz' ha (i, false)).1
  subst hb
  refine eq_of_valuation_derivation_lem_136 D S.aux_sym_6643 S.δ0 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) X h_step_7384.ne
    h_step_7384.eq aux_sym_5848 ?_ ?_ hs hz2
  · cases s
    · exact h_step_41930
    · show aux_sym_43 S.aux_sym_6643 (aux_sym_648 _) ^ 8 ≤ aux_sym_5 S.aux_sym_6643 (aux_sym_648 _)
      rw [eq_of_valuation_lem_412,
        eq_of_valuation_lem_64 _ (aux_sym_425 (algebraMap K F z) i a) h_step_6101.eq]
      exact h_step_41930
  · cases s
    · exact hG
    · show aux_sym_6 D S.aux_sym_6643 (aux_sym_648 _) * aux_sym_2 D S.aux_sym_6643 (aux_sym_648 _) < X
      rw [eq_of_valuation_derivation_lem_266, eq_of_valuation_derivation_lem_139]
      exact hG

theorem le_of_valuation_derivation_lem_281 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hw : w 2 < 1)
    (h3 : w (c 3) = aux_sym_4 w c) (hnb : aux_sym_5 w c = aux_sym w c ^ 8) :
    w (derivationDef_132 D c) ^ 2 ≤ aux_sym_7 D w c := by
  have aux_sym_6804 : aux_sym_4 w c ≠ 0 := by rw [← h3]; exact (map_ne_zero w).2 (hc 3)
  have hc0 : w (c 0) ≠ 0 := (map_ne_zero w).2 (hc 0)
  have h_step_18870 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have h_step_16991 : aux_sym w c ≠ 0 := by
    rw [aux_sym]
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hc0) (le_max_left _ _))) aux_sym_6804
  have hpos : aux_sym_7 D w c = aux_sym_2 D w c ^ 4 * aux_sym w c ^ 4 := by
    rw [aux_sym_7, hnb, max_eq_left (mul_le_of_le_one_left' h_step_18870)]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 h_step_16991) (pow_ne_zero 8 h_step_16991))]
    simp only [← pow_mul, mul_assoc, ← pow_add]
  have hS : w (c 0 + c 1) ≤ aux_sym w c * aux_sym_4 w c := by
    rw [aux_sym, div_mul_cancel₀ _ aux_sym_6804]; exact Valuation.map_add w _ _
  have hP : w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    have e : c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3) = aux_sym_68 D c 3 0 + aux_sym_68 D c 3 1 := by
      simp only [aux_sym_68, map_add]; ring
    rw [e, aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
        (Finset.mem_univ (3, 0))
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
        (Finset.mem_univ (3, 1))
  have hT : w (derivationDef_132 D c) ≤ aux_sym_2 D w c ^ 2 * aux_sym w c ^ 2 := by
    rw [derivationDef_132, map_div₀, map_mul, map_pow, map_pow, map_pow, h3,
      div_le_iff₀ (pow_pos (zero_lt_iff.2 aux_sym_6804) 6)]
    calc w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * w (c 0 + c 1) ^ 2
        ≤ (aux_sym_2 D w c * aux_sym_4 w c ^ 2) ^ 2 * (aux_sym w c * aux_sym_4 w c) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' hP 2) (pow_le_pow_left' hS 2)
      _ = aux_sym_2 D w c ^ 2 * aux_sym w c ^ 2 * aux_sym_4 w c ^ 6 := by
          simp only [mul_pow, ← pow_mul, mul_assoc]
          rw [mul_left_comm (aux_sym_4 w c ^ (2 * 2)), ← pow_add]
  rw [hpos]
  calc w (derivationDef_132 D c) ^ 2 ≤ (aux_sym_2 D w c ^ 2 * aux_sym w c ^ 2) ^ 2 := pow_le_pow_left' hT 2
    _ = aux_sym_2 D w c ^ 4 * aux_sym w c ^ 4 := by simp only [mul_pow, ← pow_mul]

theorem aux_eq_lem_815 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y)
    (ho : aux_sym_9748 x = aux_sym_9748 y) : x = y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe]
    at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem lt_of_derivation_lem_139 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 ∧ S.aux_sym_6643 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have aux_sym_8036 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hs := S.small
  push_cast at hs
  refine ⟨aux_eq_lem_815 ((Valuation.ne_zero_iff _).mpr aux_sym_8036)
    ((Valuation.ne_zero_iff _).mpr aux_sym_8036) (S.size d 2) ?_, hs⟩
  rw [S.aux_sym_4058, h2]; exact S.const d 2

theorem eq_of_valuation_lem_167 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = w (c 0) ⊔ (w (c 1) ⊔ (w (c 2) ⊔ w (c 3))) := by
  rw [aux_sym_4, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]

theorem eq_of_valuation_lem_475 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c ∧ aux_sym_5 w (aux_sym_648 c) = aux_sym_5 w c ∧ aux_sym_43 w (aux_sym_648 c) = aux_sym_43 w c := by
  have hA : aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := by
    rw [eq_of_valuation_lem_167, eq_of_valuation_lem_167]
    simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ac_rfl
  refine ⟨hA, ?_, ?_⟩
  · have hbe : aux_sym_246 (aux_sym_648 c) = aux_sym_246 c := by
      simp only [aux_sym_246, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -heq
    rw [aux_sym_5, aux_sym_5, hA, hbe]
  · rw [aux_sym_43, aux_sym_43, hA]
    simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, min_comm]

theorem eq_of_valuation_lem_58 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    aux_sym_5 w (aux_sym_389 s c) = aux_sym_5 w c ∧ aux_sym_43 w (aux_sym_389 s c) = aux_sym_43 w c := by
  cases s
  · simp [aux_sym_389]
  · simp only [aux_sym_389, ↓reduceIte]
    exact (eq_of_valuation_lem_475 w c heq).2

theorem lt_of_valuation_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (aux_sym_8036 : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h_step_41930 : aux_sym_43 w b ^ 8 ≤ aux_sym_5 w b) (s : Bool)
    (hs : aux_sym_644 D w δ (aux_sym_389 s b)) : aux_sym w (aux_sym_389 s b) < 1 := by
  have aux_sym_4289 := eq_of_valuation_lem_58 w b heq s
  have hne' : ∀ j, aux_sym_389 s b j ≠ 0 := by
    intro j; cases s
    · simpa [aux_sym_389] using aux_sym_8036 j
    · fin_cases j <;> simp [aux_sym_389, aux_sym_648, aux_sym_8036]
  have hpos : 0 < aux_sym_4 w (aux_sym_389 s b) := by
    rw [eq_of_valuation_lem_167]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hne' 0))) le_sup_left
  unfold aux_sym_644 at hs
  split_ifs at hs with h
  · exact h
  · exfalso
    obtain ⟨h1, h2, -, -⟩ := hs
    have hA := (eq_of_valuation_lem_475 w (aux_sym_389 s b) (by
      cases s
      · simpa [aux_sym_389] using heq
      · simp only [aux_sym_389, ↓reduceIte, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination -heq)).1
    rw [not_lt, aux_sym, le_div_iff₀ hpos, one_mul] at h
    rw [aux_sym, hA, div_eq_one_iff_eq hpos.ne'] at h1
    simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have aux_sym_9897 : 1 ≤ aux_sym_43 w (aux_sym_389 s b) := by
      rw [aux_sym_43, le_div_iff₀ hpos, one_mul]
      exact le_min h h1.ge
    rw [aux_sym_4289.1, aux_sym_4289.2] at *
    have := one_le_pow₀ (n := 8) aux_sym_9897
    exact absurd (lt_of_lt_of_le h2 (this.trans h_step_41930)) (lt_irrefl _)

theorem alg_hom_of_derivation_lem_17 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (i : Fin 3) :
    aux_sym_9970 D (aux_sym_425 (algebraMap K F z) i a) := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hs := S.small
  push_cast at hs
  have := (hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) hs S.aux_sym_1668 hz' ha (i, false)).1
  simpa [aux_sym_78, aux_sym_389] using this

theorem lt_of_derivation_alg_hom_lem_14 (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = aux_sym_425 (algebraMap K F z) i a) (h_step_41930 : aux_sym_43 S.aux_sym_6643 b ^ 8 ≤ aux_sym_5 S.aux_sym_6643 b) (s : Bool)
    (hs : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_389 s b)) (d : S.Dir) :
    aux_sym S.aux_sym_6643 (aux_sym_389 s b) < 1 ∧ aux_sym_644 D (S.w d) (S.δ d) (aux_sym_389 s b) := by
  subst hb
  have h_step_2799 := alg_hom_of_derivation_lem_17 hC S a z hz ha i
  have hem := lt_of_valuation_derivation_lem_7 D S.aux_sym_6643 S.δ0 _ h_step_2799.ne h_step_2799.eq h_step_41930 s hs
  obtain ⟨-, s', hs', -, -, himp⟩ := alg_hom_lt_of_derivation_lem_17 hC hT S a z hz ha i s hs d
  obtain rfl := himp hem
  exact ⟨hem, hs'⟩

theorem le_of_derivation_alg_hom_lem_5 (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = aux_sym_425 (algebraMap K F z) i a) (h_step_41930 : aux_sym_43 S.aux_sym_6643 b ^ 8 ≤ aux_sym_5 S.aux_sym_6643 b) (s : Bool)
    (hs : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_389 s b)) (d : S.Dir) (h_step_31071 : aux_sym_5 (S.w d) b < aux_sym_43 (S.w d) b ^ 8) :
    aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_389 s b) ≤ X ^ 2 ∧ aux_sym_5 (S.w d) (aux_sym_389 s b) < aux_sym (S.w d) (aux_sym_389 s b) ^ 8 ∧
      S.w d (aux_sym_2142 D (S.δ d) (aux_sym_389 s b)) ≤ X := by
  have h_step_3470 := (lt_of_derivation_alg_hom_lem_14 hC hT S a z hz ha i b hb h_step_41930 s hs d).2
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_2799 := alg_hom_of_derivation_lem_17 hC S a z hz ha i
  rw [← hb] at h_step_2799
  have hch := (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) ((lt_of_derivation_lem_139 S d).1 ▸
    (lt_of_derivation_lem_139 S d).2) (S.ap d) hz' ha (i, s)).2
  have h_step_21128 : aux_sym_78 a (algebraMap K F z) (i, s) = aux_sym_389 s b := by simp [aux_sym_78, hb]
  rw [h_step_21128] at hch
  have hz2 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_389 s b) ≤ X ^ 2 := (hch h_step_3470).1 ▸ htop.1.2.2.2 d
  have aux_sym_4289 := eq_of_valuation_lem_58 (S.w d) b h_step_2799.eq s
  have hlt : aux_sym_5 (S.w d) (aux_sym_389 s b) < aux_sym (S.w d) (aux_sym_389 s b) ^ 8 := by
    rw [aux_sym_4289.1]
    refine lt_of_lt_of_le h_step_31071 ?_
    rw [← aux_sym_4289.2]
    refine pow_le_pow_left₀ zero_le ?_ 8
    rw [aux_sym_43, aux_sym]
    exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le
  refine ⟨hz2, hlt, ?_⟩
  have aux_sym_1561 : S.w d (aux_sym_2142 D (S.δ d) (aux_sym_389 s b)) ^ 2 ≤ aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_389 s b) := by
    rw [aux_sym_2658, ite_eq_left hlt]
    exact le_max_right _ _
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le (aux_sym_1561.trans hz2)

theorem aux_lt_lem_1235 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_lt_iff.mpr hy
  rcases h with h | h
  · exact absurd h hx
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd x),
    ← toLex_ofLex (Multiplicative.toAdd y), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem aux_sym_2520 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  by_contra hc
  exact absurd h (not_le.mpr (aux_lt_lem_1235 hx (Or.inr (not_le.mp hc))))

theorem aux_eq_lem_12942 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem aux_eq_lem_14670 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem lt_of_valuation_lem_84 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) (aux_sym_5848 : w 2 < 1)
    (h : w (c 0 ^ 8 - c 1 ^ 8) < max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) ∧ w (c 0 / c 1 - 1) < 1 := by
  have heq : w (c 0) = w (c 1) := by
    by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with hl | hl
    · have : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_right this, w.map_pow, max_eq_right hl.le] at h
      exact lt_irrefl _ h
    · have : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_left this, w.map_pow, max_eq_left hl.le] at h
      exact lt_irrefl _ h
  refine ⟨heq, ?_⟩
  have hc1 : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h1)
  set A := c 0 / c 1 with h_step_53407
  have hA : w A = 1 := by rw [h_step_53407, w.map_div, heq, div_self hc1.ne']
  have h_step_45589 : w (A ^ 8 - 1) < 1 := by
    have : A ^ 8 - 1 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
      rw [h_step_53407]; field_simp
    rw [this, w.map_div, w.map_pow, div_lt_one₀ (pow_pos hc1 8)]
    rwa [heq, max_self] at h
  by_contra hn
  have hu : w (A - 1) = 1 :=
    le_antisymm (w.map_sub_le hA.le w.map_one.le) (not_lt.mp hn)
  have step : ∀ x : F, w x = 1 → w (x + 2) = 1 := fun x hx => by
    rw [w.map_add_eq_of_lt_left (hx ▸ aux_sym_5848)]; exact hx
  have e1 : w (A + 1) = 1 := by
    have := step _ hu; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, w.map_mul, hu, e1, one_mul]
  have aux_sym_7858 : w (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, w.map_mul, e2, this, one_mul]
  have aux_sym_755 : w (A ^ 8 - 1) = 1 := by
    have := step _ aux_sym_7858
    rw [show A ^ 4 - 1 + 2 = A ^ 4 + 1 by ring] at this
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, w.map_mul, aux_sym_7858, this, one_mul]
  exact absurd h_step_45589 (by rw [aux_sym_755]; exact lt_irrefl _)

theorem eq_of_valuation_lem_276 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (hem : aux_sym w c < 1) (h_step_41930 : aux_sym_43 w c ^ 8 ≤ aux_sym_5 w c) :
    aux_sym_5 w c = aux_sym w c ^ 8 ∧ aux_sym_43 w c = aux_sym w c := by
  have hpos : 0 < aux_sym_4 w c := by
    rw [eq_of_valuation_lem_167]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < aux_sym_4 w c := by rwa [aux_sym, div_lt_one₀ hpos] at hem
  have h23 : max (w (c 2)) (w (c 3)) = aux_sym_4 w c := by
    have e := eq_of_valuation_lem_167 w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have aux_sym_9897 : aux_sym_43 w c = aux_sym w c := by rw [aux_sym_43, aux_sym, h23, min_eq_left hm.le]
  refine ⟨le_antisymm ?_ (aux_sym_9897 ▸ h_step_41930), aux_sym_9897⟩
  rw [aux_sym_5, aux_sym, div_pow]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine (w.map_sub _ _).trans ?_
  rw [w.map_pow, w.map_pow]
  exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

theorem eq_of_valuation_derivation_lem_225 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h_step_18870 : w 4 ≤ 1) (h0 : c 0 ≠ 0)
    (hnb : aux_sym_5 w c = aux_sym w c ^ 8) (hG : aux_sym_6 D w c * aux_sym_2 D w c < X)
    (hz2 : aux_sym_2658 D w δ c = X ^ 2) : X = aux_sym_2 D w c ^ 2 * aux_sym w c ^ 2 := by
  have hpos : 0 < aux_sym_4 w c := by
    rw [eq_of_valuation_lem_167]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have h_step_16991 : aux_sym w c ≠ 0 := by
    rw [aux_sym]
    refine div_ne_zero ?_ hpos.ne'
    exact ((lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0))
      (le_max_left _ _))).ne'
  have h_step_54988 : max (aux_sym_5 w c) (w 4 * aux_sym w c ^ 8) = aux_sym w c ^ 8 := by
    rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le h_step_18870)
  have hp : aux_sym_7 D w c = (aux_sym_2 D w c ^ 2 * aux_sym w c ^ 2) ^ 2 := by
    rw [aux_sym_7, h_step_54988, hnb]
    field_simp
  have hz : aux_sym_2658 D w δ c = max ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) (aux_sym_7 D w c) := by
    rw [aux_sym_2658, ite_eq_right_iff.mpr (fun h => absurd h (by rw [hnb]; exact lt_irrefl _))]
    exact max_eq_left zero_le
  rw [hz] at hz2
  have hlt : (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
  rcases le_total ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) (aux_sym_7 D w c) with hl | hl
  · rw [max_eq_right hl, hp] at hz2
    exact (le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.ge)).symm
  · rw [max_eq_left hl] at hz2
    exact absurd hz2 hlt.ne

theorem eq_of_valuation_derivation_lem_281 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    aux_sym_6 D w (aux_sym_389 s c) = aux_sym_6 D w c ∧ aux_sym_2 D w (aux_sym_389 s c) = aux_sym_2 D w c := by
  cases s
  · simp [aux_sym_389]
  simp only [aux_sym_389, ↓reduceIte]
  have hA := (eq_of_valuation_lem_475 w c heq).1
  have hτ : ∀ i, aux_sym_648 c i = c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  have hτ' : ∀ i, c i = aux_sym_648 c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [aux_sym_6, aux_sym_6, hA]
    simp only [aux_sym_68, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [max_comm]
  · rw [aux_sym_2, aux_sym_2, hA]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun q _ => ?_
      have : aux_sym_68 D (aux_sym_648 c) q.1 q.2 = aux_sym_68 D c (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [aux_sym_68, hτ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))
    · refine Finset.sup_le fun q _ => ?_
      have : aux_sym_68 D c q.1 q.2 = aux_sym_68 D (aux_sym_648 c) (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [aux_sym_68]; rw [hτ' q.1, hτ' q.2]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_648 c) q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))

theorem ne_zero_of_derivation_alg_hom_lem_3 (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = aux_sym_425 (algebraMap K F z) i a) (h_step_41930 : aux_sym_43 S.aux_sym_6643 b ^ 8 ≤ aux_sym_5 S.aux_sym_6643 b)
    (hG : aux_sym_6 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b < X) (s : Bool) (hs : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_389 s b))
    (hz2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_389 s b) = X ^ 2) (d : S.Dir)
    (h_step_31071 : aux_sym_5 (S.w d) b < aux_sym_43 (S.w d) b ^ 8) :
    (∀ j, aux_sym_389 s b j ≠ 0) ∧ aux_sym S.aux_sym_6643 (aux_sym_389 s b) < 1 ∧ aux_sym_5 S.aux_sym_6643 (aux_sym_389 s b) = aux_sym S.aux_sym_6643 (aux_sym_389 s b) ^ 8 ∧
      X = aux_sym_2 D S.aux_sym_6643 (aux_sym_389 s b) ^ 2 * aux_sym S.aux_sym_6643 (aux_sym_389 s b) ^ 2 ∧
      aux_sym_644 D (S.w d) (S.δ d) (aux_sym_389 s b) ∧ aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_389 s b) ≤ X ^ 2 ∧
      S.w d (aux_sym_2142 D (S.δ d) (aux_sym_389 s b)) ≤ X ∧
      S.w d (aux_sym_389 s b 0) = S.w d (aux_sym_389 s b 1) ∧
      S.w d (aux_sym_389 s b 0 / aux_sym_389 s b 1 - 1) < 1 := by
  have h_step_2799 := alg_hom_of_derivation_lem_17 hC S a z hz ha i
  rw [← hb] at h_step_2799
  have aux_sym_8036 : ∀ j, aux_sym_389 s b j ≠ 0 := by
    intro j; cases s
    · simpa [aux_sym_389] using h_step_2799.ne j
    · fin_cases j <;> simp [aux_sym_389, aux_sym_648, h_step_2799.ne]
  obtain ⟨hem, h_step_3470⟩ := lt_of_derivation_alg_hom_lem_14 hC hT S a z hz ha i b hb h_step_41930 s hs d
  have aux_sym_4289 := eq_of_valuation_lem_58 S.aux_sym_6643 b h_step_2799.eq s
  have hne' := eq_of_valuation_derivation_lem_281 D S.aux_sym_6643 b h_step_2799.eq s
  have h_step_336 : aux_sym_43 S.aux_sym_6643 (aux_sym_389 s b) ^ 8 ≤ aux_sym_5 S.aux_sym_6643 (aux_sym_389 s b) := by rwa [aux_sym_4289.1, aux_sym_4289.2]
  have hnb := (eq_of_valuation_lem_276 S.aux_sym_6643 (aux_sym_389 s b) (aux_sym_8036 0) hem h_step_336).1
  have aux_sym_5848 := S.small
  push_cast at aux_sym_5848
  have h_step_18870 : S.aux_sym_6643 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.aux_sym_6643.map_mul]
    exact mul_le_one' aux_sym_5848.le aux_sym_5848.le
  have hX := eq_of_valuation_derivation_lem_225 D S.aux_sym_6643 S.δ0 (aux_sym_389 s b) X h_step_18870 (aux_sym_8036 0) hnb
    (by rwa [hne'.1, hne'.2]) hz2
  obtain ⟨h_step_27246, hlt, h_step_20143⟩ :=
    le_of_derivation_alg_hom_lem_5 hC hT S a z X hz ha htop i b hb h_step_41930 s hs d h_step_31071
  have hpos : 0 < aux_sym_4 (S.w d) (aux_sym_389 s b) := by
    rw [eq_of_valuation_lem_167]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 0))) le_sup_left
  have hlt' : S.w d (aux_sym_389 s b 0 ^ 8 - aux_sym_389 s b 1 ^ 8) <
      max (S.w d (aux_sym_389 s b 0)) (S.w d (aux_sym_389 s b 1)) ^ 8 := by
    rw [aux_sym_5, aux_sym, div_pow, div_lt_div_iff_of_pos_right (pow_pos hpos 8)] at hlt
    exact hlt
  have h_step_30415 : S.w d 2 < 1 := (lt_of_derivation_lem_139 S d).1 ▸ aux_sym_5848
  obtain ⟨aux_sym_3145, hA⟩ := lt_of_valuation_lem_84 (S.w d) (aux_sym_389 s b) (aux_sym_8036 1) h_step_30415 hlt'
  exact ⟨aux_sym_8036, hem, hnb, hX, h_step_3470, h_step_27246, h_step_20143, aux_sym_3145, hA⟩

theorem le_of_valuation_lem_222 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    push_cast at hm
    have key : δ (h ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [← pow_succ']
      push_cast
      ring
    rw [key]
    apply Valuation.map_add_le
    · exact hm.trans_eq (by rw [map_pow, pow_succ' (w h) (n + 1)])
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := by gcongr
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1)]; exact mul_left_comm _ _ _

theorem le_of_valuation_lem_244 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (h u : F) :
    w (δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h) ≤ w 2 * (w h ^ 8 * w u) := by
  have h_step_21241 : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
    have := le_of_valuation_lem_222 w δ hap h 7
    norm_num at this
    exact this
  have hm := hap.mul (h ^ 8) u
  push_cast at hm
  have key : δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h =
      (δ (h ^ 8 * u) - h ^ 8 * δ u - u * δ (h ^ 8)) + u * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
    ring
  rw [key]
  apply Valuation.map_add_le
  · exact hm.trans_eq (by rw [map_pow])
  · rw [map_mul]
    calc w u * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w u * (w 2 * w h ^ 8) := by gcongr
      _ = w 2 * (w h ^ 8 * w u) := by rw [mul_left_comm, mul_comm (w u)]

theorem aux_lem_7662 {F : Type} [Field F] (h A aux_sym_1602 dA sh aux_sym_10768 aux_sym_6786 E : F) (hh : h ≠ 0)
    (hu : A ^ 8 - 1 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * (A ^ 8 - 1) * (aux_sym_1602 / h) *
        (((E + h ^ 8 * aux_sym_6786 + 8 * h ^ 7 * (A ^ 8 - 1) * sh) * aux_sym_1602 -
          sh * (8 * h ^ 7 * (A ^ 8 - 1) * aux_sym_1602 + h ^ 8 * (8 * A ^ 7 * dA))) /
          (h ^ 8 * (A ^ 8 - 1) * h)) / 2 -
      h ^ 4 * (aux_sym_1602 / h) ^ 2 * (A ^ 4 - 1) -
      h ^ 4 * (aux_sym_1602 / h) * A ^ 8 * 4 * ((aux_sym_10768 * aux_sym_1602 - sh * dA) / (A * h)) =
      h ^ 4 * (aux_sym_1602 / h) ^ 2 * ((aux_sym_6786 / 2 - 4 * A ^ 7 * aux_sym_10768 - (A ^ 4 - 1)) + E / (2 * h ^ 8)) := by
  field_simp
  ring

theorem le_of_valuation_derivation_lem_177 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hbe : aux_sym_246 c ≠ 0)
    (hA : w (c 0 / c 1 - 1) < 1) :
    w (aux_sym_2142 D δ c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
        (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (w (2 * ((c 0 / c 1) ^ 2 - 1))) (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    apply two_ne_zero (α := K)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h0
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hrel := (hR K F w δ hw hap).2 (c 0 / c 1) hA
  have hKA := le_of_valuation_lem_244 w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have aux_sym_8602 : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hu0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := by
    intro h0
    apply hbe
    have h1 : c 0 ^ 8 = c 1 ^ 8 := by
      have := h0
      rw [div_pow, sub_eq_zero, div_eq_one_iff_eq (pow_ne_zero _ (hc 1))] at this
      exact this
    simp [aux_sym_246, h1]
  have h_step_8698 : aux_sym_246 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    simp only [aux_sym_246]
    field_simp
  have hla : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    simp only [lam, aux_sym_68, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have h_step_32482 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have h_step_5815 : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) +
        (c 1 / c 3) ^ 8 * (8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) := by
    rw [Derivation.leibniz, h_step_32482, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  have h_step_20143 : aux_sym_2142 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) / 2 := by
    rw [aux_sym_2142, ← h_step_8698]
    generalize symbol D δ (aux_sym_246 c / c 3 ^ 8) (c 1 / c 3) = S
    generalize lam D c = L
    simp only [aux_sym_246]
    field_simp
  have hsym : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by ring
  have key := aux_lem_7662 (c 1 / c 3) (c 0 / c 1) (D (c 1 / c 3)) (D (c 0 / c 1))
    (δ (c 1 / c 3)) (δ (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1))
    (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) aux_sym_8602 hu0 h2
  rw [← hsym, ← h_step_5815, ← hla] at key
  rw [h_step_20143]
  simp only [symbol] at key ⊢
  rw [key, Valuation.map_mul]
  gcongr
  apply Valuation.map_add_le _ hrel
  rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
  have hpos : 0 < w 2 * w (c 1 / c 3) ^ 8 := by
    apply mul_pos
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
    · exact pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr aux_sym_8602)) 8
  rw [div_le_iff₀ hpos]
  calc _ ≤ w 2 * (w (c 1 / c 3) ^ 8 * w ((c 0 / c 1) ^ 8 - 1)) := hKA
    _ = w ((c 0 / c 1) ^ 8 - 1) * (w 2 * w (c 1 / c 3) ^ 8) := by ac_rfl
    _ ≤ _ := by
      gcongr
      exact le_max_of_le_right (le_max_right _ _)

theorem eq_of_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hy : y ≠ 0) : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_547 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    aux_sym_14 D c (δ ∘ c) 2 = δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1)) +
      δ (c 1) * (c 3 * D (c 0) - c 0 * D (c 3)) + δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  simp only [aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, h0, h1, h2, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem of_derivation_lem_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + aux_sym_3 D δ c 2 / (c 0 * c 1 * c 3) =
      4 * ((δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 0 / c 1) / (c 0 / c 1)) -
        (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / c 0 *
          (D (c 1 / c 3) / (c 1 / c 3))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h3, aux_sym_3, eq_of_derivation_lem_547, symbol,
    eq_of_derivation_lem_11 D _ _ h1, eq_of_derivation_lem_11 D _ _ h3]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_338 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + aux_sym_3 D δ c 2 / (c 0 * c 1 * c 3)) ≤
      w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have pos : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc j))
  have e1 := hap.mul (c 0 / c 1) (c 1)
  have e2 := hap.mul (c 1 / c 3) (c 3)
  rw [← map_mul, div_mul_cancel₀ _ h1] at e1
  rw [← map_mul, div_mul_cancel₀ _ h3] at e2
  rw [of_derivation_lem_40 D δ c hc, map_mul]
  have aux_sym_1230 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  rw [aux_sym_1230, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_div₀]
    have : w (δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / w (c 1) ≤ w 2 :=
      (div_le_iff₀ (pos 1)).mpr (by rw [div_mul_cancel₀ _ h3]; exact e2)
    exact mul_le_mul' this (le_max_right _ _)
  · rw [map_mul, map_div₀]
    have : w (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / w (c 0) ≤ w 2 :=
      (div_le_iff₀ (pos 0)).mpr (by rw [div_mul_cancel₀ _ h1]; exact e1)
    exact mul_le_mul' this (le_max_left _ _)

theorem le_of_valuation_derivation_lem_151 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g)
    (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ' A h - symbol D δ A h) ≤ w 2 * max (w (D h / h)) (w (D A / A)) := by
  have h_step_3140 : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hA
  have h_step_16362 : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have key : symbol D δ' A h - symbol D δ A h =
      (δ' A - δ A - φ * D A) / A * (D h / h) - (δ' h - δ h - φ * D h) / h * (D A / A) := by
    simp only [symbol]
    field_simp
    ring
  have h_step_39651 : w ((δ' A - δ A - φ * D A) / A) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' A - δ A - φ * D A) * (w A)⁻¹ ≤ w 2 * w A * (w A)⁻¹ :=
          mul_le_mul_left (hφ A) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ h_step_3140]
  have h_step_47748 : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' h - δ h - φ * D h) * (w h)⁻¹ ≤ w 2 * w h * (w h)⁻¹ :=
          mul_le_mul_left (hφ h) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ h_step_16362]
  rw [key]
  apply Valuation.map_sub_le
  · rw [map_mul]
    exact le_trans (mul_le_mul_left h_step_39651 _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left h_step_47748 _) (mul_le_mul_right (le_max_right _ _) _)

theorem lt_of_valuation_lem_182 {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (N : Γ)
    (hx : w x < N) (hy : w y < N) (hz : w z < N) : w (x ^ 8 + y ^ 8 - z ^ 8) < N ^ 8 := by
  have p : ∀ t : F, w t < N → w (t ^ 8) < N ^ 8 := fun t ht => by
    rw [w.map_pow]; exact pow_lt_pow_left₀ ht zero_le (by norm_num)
  exact lt_of_le_of_lt (w.map_sub _ _)
    (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt (p x hx) (p y hy))) (p z hz))

theorem eq_of_valuation_lem_379 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : aux_sym w c < 1) :
    w (c 3) = aux_sym_4 w c ∧ w (c 2) = aux_sym_4 w c := by
  have hpos : 0 < aux_sym_4 w c := by
    rw [eq_of_valuation_lem_167]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 0))) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < aux_sym_4 w c := by rwa [aux_sym, div_lt_one₀ hpos] at hem
  have h0 : w (c 0) < aux_sym_4 w c := lt_of_le_of_lt (le_max_left _ _) hm
  have h1 : w (c 1) < aux_sym_4 w c := lt_of_le_of_lt (le_max_right _ _) hm
  have hle : ∀ j, w (c j) ≤ aux_sym_4 w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have h23 : max (w (c 2)) (w (c 3)) = aux_sym_4 w c := by
    have e := eq_of_valuation_lem_167 w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have h3 : w (c 3) = aux_sym_4 w c := by
    by_contra aux_sym_8036
    have h_step_8052 : w (c 3) < aux_sym_4 w c := lt_of_le_of_ne (hle 3) aux_sym_8036
    have h2 : w (c 2) = aux_sym_4 w c := by
      rcases le_total (w (c 2)) (w (c 3)) with hl | hl
      · rw [max_eq_right hl] at h23; exact absurd h23 aux_sym_8036
      · rwa [max_eq_left hl] at h23
    have e : c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 := by linear_combination -heq
    have := lt_of_valuation_lem_182 w (c 0) (c 3) (c 1) _ h0 h_step_8052 h1
    rw [← e, w.map_pow, h2] at this
    exact lt_irrefl _ this
  refine ⟨h3, ?_⟩
  by_contra aux_sym_8036
  have h_step_7046 : w (c 2) < aux_sym_4 w c := lt_of_le_of_ne (hle 2) aux_sym_8036
  have e : c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 - c 0 ^ 8 := by linear_combination heq
  have := lt_of_valuation_lem_182 w (c 1) (c 2) (c 0) _ h1 h_step_7046 h0
  rw [← e, w.map_pow, h3] at this
  exact lt_irrefl _ this

theorem eq_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : aux_sym w c < 1) (aux_sym_3145 : w (c 0) = w (c 1))
    (hpn : aux_sym_2030 D w c < aux_sym w c * aux_sym_2 D w c) (hnn : aux_sym_6 D w c < aux_sym_2 D w c * aux_sym w c ^ 2) :
    w (c 3) = aux_sym_4 w c ∧ w (c 2) = aux_sym_4 w c ∧ w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
  obtain ⟨h3, h2⟩ := eq_of_valuation_lem_379 w c hc heq hem
  refine ⟨h3, h2, ?_⟩
  have hpos : 0 < aux_sym_4 w c := by
    rw [← h3]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 3))
  have hM : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 1))
  obtain ⟨P, hP⟩ : ∃ P, Finset.univ.sup (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) = P :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, aux_sym_4 w c = N := ⟨_, rfl⟩
  have hn2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (hN ▸ hpos.ne')
  have h_step_7172 : aux_sym w c * N = w (c 1) := by
    rw [aux_sym, aux_sym_3145, max_self, hN, div_mul_cancel₀ _ (hN ▸ hpos.ne')]
  have h_step_35392 : aux_sym_2030 D w c * N ^ 2 = w (aux_sym_68 D c 0 1) := by rw [aux_sym_2030, hN, div_mul_cancel₀ _ hn2]
  have hnn' : aux_sym_6 D w c * N ^ 2 = max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) := by
    rw [aux_sym_6, hN, div_mul_cancel₀ _ hn2]
  have h_step_20194 : aux_sym_2 D w c * N ^ 2 = P := by rw [aux_sym_2, hP, hN, div_mul_cancel₀ _ hn2]
  rw [hN, h_step_20194]
  rw [hN] at hpos h3 h2
  have hle : w (aux_sym_68 D c 1 3) ≤ P :=
    hP ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (1, 3))
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h_step_5230 : 0 < P := lt_of_le_of_lt zero_le hlt
  have hMN : w (c 1) ≤ N := by
    rw [← h_step_7172]; exact mul_le_of_le_one_left zero_le hem.le
  have hQ : aux_sym_6 D w c * N ^ 2 < P := by
    rw [← h_step_20194]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hnn (pow_pos hpos 2)) ?_
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hem.le)
  have aux_sym_4933 : w (aux_sym_68 D c 0 1) < P := lt_of_le_of_lt (hnn' ▸ le_max_left _ _) hQ
  have aux_sym_2387 : w (aux_sym_68 D c 2 3) < P := lt_of_le_of_lt (hnn' ▸ le_max_right _ _) hQ
  have h_step_25355 : w (c 1) * w (aux_sym_68 D c 2 3) < N * P :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le) (mul_lt_mul_of_pos_left aux_sym_2387 hpos)
  have h_step_41911 : w (aux_sym_68 D c 0 3) < P := by
    have e : c 1 * aux_sym_68 D c 0 3 = c 3 * aux_sym_68 D c 0 1 + c 0 * aux_sym_68 D c 1 3 := by simp only [aux_sym_68]; ring
    have h := w.map_add (c 3 * aux_sym_68 D c 0 1) (c 0 * aux_sym_68 D c 1 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, aux_sym_3145] at h
    have aux_sym_5336 : N * w (aux_sym_68 D c 0 1) < w (c 1) * P := by
      rw [← h_step_35392, ← h_step_7172, ← h_step_20194]
      have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpn (pow_pos hpos 2)) hpos
      refine lt_of_lt_of_eq this ?_
      ac_rfl
    have aux_sym_5555 : w (c 1) * w (aux_sym_68 D c 1 3) < w (c 1) * P := mul_lt_mul_of_pos_left hlt hM
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h (max_lt aux_sym_5336 aux_sym_5555)) zero_le
  have aux_sym_10300 : w (aux_sym_68 D c 1 2) < P := by
    have e : c 3 * aux_sym_68 D c 1 2 = c 2 * aux_sym_68 D c 1 3 - c 1 * aux_sym_68 D c 2 3 := by simp only [aux_sym_68]; ring
    have h := w.map_sub (c 2 * aux_sym_68 D c 1 3) (c 1 * aux_sym_68 D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left hlt hpos) h_step_25355)) zero_le
  have h_step_50245 : w (aux_sym_68 D c 0 2) < P := by
    have e : c 3 * aux_sym_68 D c 0 2 = c 2 * aux_sym_68 D c 0 3 - c 0 * aux_sym_68 D c 2 3 := by simp only [aux_sym_68]; ring
    have h := w.map_sub (c 2 * aux_sym_68 D c 0 3) (c 0 * aux_sym_68 D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2, aux_sym_3145] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left h_step_41911 hpos) h_step_25355)) zero_le
  have hd : ∀ i, w (aux_sym_68 D c i i) < P := fun i => by
    simp only [aux_sym_68, sub_self, map_zero]; exact h_step_5230
  have hs : ∀ i j, w (aux_sym_68 D c i j) < P → w (aux_sym_68 D c j i) < P := fun i j h => by
    rwa [show aux_sym_68 D c j i = -aux_sym_68 D c i j by simp only [aux_sym_68]; ring, w.map_neg]
  have aux_sym_3246 : ∀ i j : Fin 4, w (aux_sym_68 D c i j) < P := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hd _ | exact aux_sym_4933 | exact h_step_50245 | exact h_step_41911 | exact aux_sym_10300 | exact hlt | exact aux_sym_2387
      | exact hs 0 1 aux_sym_4933 | exact hs 0 2 h_step_50245 | exact hs 0 3 h_step_41911 | exact hs 1 2 aux_sym_10300
      | exact hs 1 3 hlt | exact hs 2 3 aux_sym_2387
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
  rw [hP] at hq
  exact lt_irrefl P (hq ▸ aux_sym_3246 q.1 q.2)

theorem aux_lem_25341 {F : Type} [Field F] (h u la A aux_sym_2868 h_step_45714 h_step_46340 h_step_7676 E : F)
    (hh : h ≠ 0) (hu : u ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * u / 2 * (-la) * ((h_step_45714 * (-h⁻¹ ^ 2 * (la * h)) - h_step_7676 * (8 * A ^ 7 * aux_sym_2868)) / (u * h⁻¹)) -
        h ^ 4 * u / 2 * la * (((E + h ^ 8 * h_step_45714 + 8 * h ^ 7 * u * h_step_46340) * (la * h) -
          h_step_46340 * (h ^ 8 * (8 * A ^ 7 * aux_sym_2868) + 8 * h ^ 7 * u * (la * h))) / (h ^ 8 * u * h)) =
      h ^ 4 * la * A ^ 7 * aux_sym_2868 * (4 * (h * h_step_7676 + h⁻¹ * h_step_46340)) -
        h ^ 4 * la ^ 2 * u * (E / (2 * h ^ 8 * u)) := by
  field_simp
  ring

theorem le_of_valuation_lem_280 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (h : F) (hh : h ≠ 0) :
    w (h * δ h⁻¹ + h⁻¹ * δ h) ≤ w 2 := by
  have m1 := hap.mul h h⁻¹
  have m0 := hap.mul 1 1
  have hu : w h * w h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hh, map_one]
  rw [hu, mul_one, mul_inv_cancel₀ hh] at m1
  simp only [one_mul, mul_one, map_one] at m0
  simp only [Nat.cast_ofNat] at m0 m1
  have h1 : w (δ 1) ≤ w 2 := by
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m0
  rw [show h * δ h⁻¹ + h⁻¹ * δ h = δ 1 - (δ 1 - h * δ h⁻¹ - h⁻¹ * δ h) by ring]
  exact (Valuation.map_sub w _ _).trans (max_le h1 m1)

theorem le_of_valuation_derivation_lem_399 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    w (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c) ≤
      max (w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)))
        (w 8 * w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1))) := by
  by_cases h2 : (2 : F) = 0
  · have h0 : ∀ b, aux_sym_2142 D δ b = 0 := fun b => by simp [aux_sym_2142, h2]
    rw [h0, h0, sub_self, map_zero]
    exact zero_le
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have h_step_27275 : aux_sym_246 (aux_sym_648 c) = aux_sym_246 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -heq
  have h_step_7183 : lam D (aux_sym_648 c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    ring
  by_cases hu : ((c 0 / c 1) ^ 8 - 1) = 0
  · have hbe : aux_sym_246 c = 0 := by
      have e : aux_sym_246 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [aux_sym_246]
        field_simp
      rw [e, hu, mul_zero]
    have h0 : ∀ b, aux_sym_246 b = 0 → aux_sym_2142 D δ b = 0 := fun b hb => by simp [aux_sym_2142, hb]
    rw [h0 _ (h_step_27275 ▸ hbe), h0 _ hbe, sub_self, map_zero]
    exact zero_le
  have aux_sym_8602 : (c 1 / c 3) ≠ 0 := div_ne_zero hc1 hc3
  have hbe : aux_sym_246 c / (2 * c 1 ^ 4 * c 3 ^ 4) = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 := by
    rw [aux_sym_246]
    field_simp
    try ring
  have h_step_27673 : aux_sym_246 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [aux_sym_246]
    field_simp
    try ring
  have h_step_9755 : aux_sym_246 c / c 1 ^ 8 = ((c 0 / c 1) ^ 8 - 1) := by
    rw [aux_sym_246]
    field_simp
  have e1 : aux_sym_2142 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) := by
    rw [aux_sym_2142, h_step_27673, ← hbe]
    ring
  have e2 : aux_sym_2142 D δ (aux_sym_648 c) =
      (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * (-lam D c) *
        symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)⁻¹ := by
    rw [aux_sym_2142, h_step_27275, h_step_7183]
    show aux_sym_246 c * -lam D c * symbol D δ (aux_sym_246 c / c 1 ^ 8) (c 3 / c 1) / (2 * c 3 ^ 4 * c 1 ^ 4) = _
    rw [h_step_9755, show c 3 / c 1 = (c 1 / c 3)⁻¹ by rw [inv_div], ← hbe]
    ring
  have h_step_39816 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    rw [Derivation.leibniz_div]
    simp only [lam, aux_sym_68, smul_eq_mul]
    field_simp
    try ring
  have h_step_11744 : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (c 1 / c 3) ^ 8 * D ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have h_step_32482 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have hKA := le_of_valuation_lem_244 w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  obtain ⟨E, h_step_41183⟩ : ∃ E, E = δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := ⟨_, rfl⟩
  rw [← h_step_41183] at hKA
  have hδ : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) = E +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by
    rw [h_step_41183]
    ring
  have key := aux_lem_25341 (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1) (lam D c) (c 0 / c 1)
    (D (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1)) (δ (c 1 / c 3))
    (δ (c 1 / c 3)⁻¹) E aux_sym_8602 hu h2
  have hdiff : aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c =
      (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) *
          (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) -
        (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1) *
          (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) := by
    rw [e1, e2, ← key]
    simp only [symbol, Derivation.leibniz_inv, h_step_11744, h_step_32482, h_step_39816, hδ, smul_eq_mul]
    try ring
  have hy := le_of_valuation_lem_280 w δ hap (c 1 / c 3) aux_sym_8602
  have hE : w (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) ≤ 1 := by
    have aux_sym_5944 : w (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) ≠ 0 :=
      (Valuation.ne_zero_iff w).mpr (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 8 aux_sym_8602)) hu)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr aux_sym_5944)]
    simpa [map_mul, map_pow, mul_assoc] using hKA
  rw [hdiff, max_comm]
  refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_)
  · have h4 : w (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) ≤ w 8 := by
      rw [map_mul, show (8 : F) = 4 * 2 by norm_num, map_mul]
      exact mul_le_mul_right hy _
    rw [map_mul, mul_comm (w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)))]
    exact mul_le_mul_left h4 _
  · rw [map_mul]
    calc _ ≤ w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)) * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _

theorem lt_of_derivation_lem_132 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_step_54353 : X ≠ 0)
    (hem : aux_sym S.aux_sym_6643 c < 1) (hnb : aux_sym_5 S.aux_sym_6643 c = aux_sym S.aux_sym_6643 c ^ 8)
    (hX : X = aux_sym_2 D S.aux_sym_6643 c ^ 2 * aux_sym S.aux_sym_6643 c ^ 2) (h_step_3470 : aux_sym_644 D S.aux_sym_6643 S.δ0 c)
    (hG : aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c < X) (d : S.Dir) (aux_sym_3145 : S.w d (c 0) = S.w d (c 1)) :
    S.aux_sym_6643 (c 0) = S.aux_sym_6643 (c 1) ∧ S.aux_sym_6643 (c 3) = aux_sym_4 S.aux_sym_6643 c ∧ S.aux_sym_6643 (c 0 / c 1) = 1 ∧
      S.aux_sym_6643 (c 0 / c 1 - 1) = 1 ∧ S.aux_sym_6643 ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X ∧
      S.aux_sym_6643 (D (c 0 / c 1)) < S.aux_sym_6643 (lam D c) ∧
      S.aux_sym_6643 (aux_sym_3 D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.aux_sym_6643 (lam D c) := by
  have h_step_10306 : ∀ j, S.aux_sym_6643 (c j) ≠ 0 := fun j => (Valuation.ne_zero_iff _).mpr (hc j)
  have h_step_44633 : S.aux_sym_6643 (c 0) = S.aux_sym_6643 (c 1) := by
    refine aux_eq_lem_815 (h_step_10306 0) (h_step_10306 1) ?_ ?_
    · rw [← S.size d (c 0), ← S.size d (c 1), aux_sym_3145]
    · rw [S.aux_sym_4058, S.aux_sym_4058]
  have hr : aux_sym_2030 D S.aux_sym_6643 c < aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c ∧
      aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 < aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c := by
    have h := h_step_3470
    unfold aux_sym_644 at h
    simpa only [hem, ↓reduceIte] using h
  have hnn : aux_sym_6 D S.aux_sym_6643 c < aux_sym_2 D S.aux_sym_6643 c * aux_sym S.aux_sym_6643 c ^ 2 := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := mul_le_mul_left hle (aux_sym_2 D S.aux_sym_6643 c)
    have e : aux_sym_2 D S.aux_sym_6643 c ^ 2 * aux_sym S.aux_sym_6643 c ^ 2 = aux_sym_2 D S.aux_sym_6643 c * aux_sym S.aux_sym_6643 c ^ 2 * aux_sym_2 D S.aux_sym_6643 c := by
      rw [sq]; ac_rfl
    rw [hX, e] at hG
    exact absurd (lt_of_lt_of_le hG h1) (lt_irrefl _)
  obtain ⟨h3, -, aux_sym_7039⟩ := eq_of_valuation_derivation_lem_2 D S.aux_sym_6643 c hc heq hem h_step_44633 hr.1 hnn
  have hN : aux_sym_4 S.aux_sym_6643 c ≠ 0 := h3 ▸ h_step_10306 3
  have hM : S.aux_sym_6643 (c 1) ≠ 0 := h_step_10306 1
  have h_step_48424 : aux_sym S.aux_sym_6643 c = S.aux_sym_6643 (c 1) / aux_sym_4 S.aux_sym_6643 c := by rw [aux_sym, h_step_44633, max_self]
  have hA1 : S.aux_sym_6643 (c 0 / c 1) = 1 := by rw [map_div₀, h_step_44633, div_self hM]
  have hbe : S.aux_sym_6643 (aux_sym_246 c) = S.aux_sym_6643 (c 1) ^ 8 := by
    have h := hnb
    rw [aux_sym_5, h_step_48424, div_pow] at h
    exact (div_left_inj' (pow_ne_zero 8 hN)).mp h
  have h_step_45589 : S.aux_sym_6643 ((c 0 / c 1) ^ 8 - 1) = 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = aux_sym_246 c / c 1 ^ 8 := by
      simp only [aux_sym_246]
      field_simp [hc 1]
    rw [e, map_div₀, hbe, map_pow, div_self (pow_ne_zero 8 hM)]
  have h_step_15998 : S.aux_sym_6643 (c 0 / c 1 - 1) = 1 := by
    set A := c 0 / c 1 with h_step_53407
    have hle : S.aux_sym_6643 (A - 1) ≤ 1 :=
      (S.aux_sym_6643.map_sub _ _).trans (by rw [hA1, map_one, max_self])
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hk : ∀ k : ℕ, S.aux_sym_6643 (A ^ k + 1) ≤ 1 := fun k =>
      (S.aux_sym_6643.map_add _ _).trans (by rw [map_pow, hA1, one_pow, map_one, max_self])
    have hQ : S.aux_sym_6643 ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) ≤ 1 := by
      rw [map_mul, map_mul]
      exact mul_le_one' (mul_le_one' (hk 1) (hk 2)) (hk 4)
    have e : A ^ 8 - 1 = (A - 1) * ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) := by ring
    have h_step_21241 : S.aux_sym_6643 (A ^ 8 - 1) < 1 := by
      rw [e, map_mul]
      have h2 := mul_le_mul_right hQ (S.aux_sym_6643 (A - 1))
      rw [mul_one] at h2
      exact lt_of_le_of_lt h2 hlt
    rw [h_step_45589] at h_step_21241
    exact lt_irrefl _ h_step_21241
  have h_step_42132 : S.aux_sym_6643 (aux_sym_68 D c 3 1) = aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
    rw [show aux_sym_68 D c 3 1 = -aux_sym_68 D c 1 3 by simp only [aux_sym_68]; ring, Valuation.map_neg, aux_sym_7039]
  have hla : S.aux_sym_6643 (lam D c) =
      aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 / (S.aux_sym_6643 (c 1) * aux_sym_4 S.aux_sym_6643 c) := by
    rw [lam, map_div₀, map_mul, h_step_42132, h3]
  have hD : D (c 0 / c 1) = -aux_sym_68 D c 0 1 / c 1 ^ 2 := by
    rw [Derivation.leibniz_div]
    simp only [aux_sym_68, smul_eq_mul]
    field_simp [hc 1]
    ring
  refine ⟨h_step_44633, h3, hA1, h_step_15998, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, map_div₀, hla, h3, hX, h_step_48424]
    field_simp
  · have e1 : S.aux_sym_6643 (aux_sym_68 D c 0 1) = aux_sym_2030 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
      rw [aux_sym_2030, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hpos : 0 < aux_sym_4 S.aux_sym_6643 c ^ 2 / S.aux_sym_6643 (c 1) ^ 2 :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 2 hN) (pow_ne_zero 2 hM))
    rw [hD, map_div₀, Valuation.map_neg, map_pow, e1, hla]
    calc aux_sym_2030 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 / S.aux_sym_6643 (c 1) ^ 2
        = aux_sym_2030 D S.aux_sym_6643 c * (aux_sym_4 S.aux_sym_6643 c ^ 2 / S.aux_sym_6643 (c 1) ^ 2) := mul_div_assoc _ _ _
      _ < aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * (aux_sym_4 S.aux_sym_6643 c ^ 2 / S.aux_sym_6643 (c 1) ^ 2) :=
          mul_lt_mul_of_pos_right hr.1 hpos
      _ = _ := by
          rw [h_step_48424]
          field_simp
  · have e1 : S.aux_sym_6643 (aux_sym_3 D S.δ0 c 2) = aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
      rw [aux_sym_6281, div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    have hpos : 0 < aux_sym_4 S.aux_sym_6643 c ^ 3 / (S.aux_sym_6643 (c 1) * S.aux_sym_6643 (c 1) * aux_sym_4 S.aux_sym_6643 c) :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 3 hN) (mul_ne_zero (mul_ne_zero hM hM) hN))
    rw [map_div₀, map_mul, map_mul, e1, h_step_44633, h3, hla]
    calc aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 * aux_sym_4 S.aux_sym_6643 c ^ 3 / (S.aux_sym_6643 (c 1) * S.aux_sym_6643 (c 1) * aux_sym_4 S.aux_sym_6643 c)
        = aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 *
            (aux_sym_4 S.aux_sym_6643 c ^ 3 / (S.aux_sym_6643 (c 1) * S.aux_sym_6643 (c 1) * aux_sym_4 S.aux_sym_6643 c)) := mul_div_assoc _ _ _
      _ < aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c *
            (aux_sym_4 S.aux_sym_6643 c ^ 3 / (S.aux_sym_6643 (c 1) * S.aux_sym_6643 (c 1) * aux_sym_4 S.aux_sym_6643 c)) :=
          mul_lt_mul_of_pos_right hr.2 hpos
      _ = _ := by
          rw [h_step_48424]
          field_simp

theorem eq_of_derivation_lem_67 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := hc 1
  have h3 := hc 3
  rw [lam, aux_sym_68, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem aux_lt_lem_860 {x y : Γ} (hx : x ≠ 0) (ho : aux_sym_9748 x = aux_sym_9748 y) (h : x < y) :
    aux_sym_6360 x < aux_sym_6360 y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases lt_trichotomy (aux_sym_6360 x) (aux_sym_6360 y) with h1 | h1 | h1
  · exact h1
  · exact absurd (aux_eq_lem_815 hx hy h1 ho) h.ne
  · exact absurd h (not_lt.mpr (aux_lt_lem_1235 (x := y) (y := x) hx (Or.inr h1)).le)

theorem lt_of_derivation_lem_117 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (d : S.Dir)
    (h_step_16797 : lam D c ≠ 0) (hA1 : S.aux_sym_6643 (c 0 / c 1) = 1)
    (hDA : S.aux_sym_6643 (D (c 0 / c 1)) < S.aux_sym_6643 (lam D c))
    (hmi : S.aux_sym_6643 (aux_sym_3 D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.aux_sym_6643 (lam D c)) :
    S.aux_sym_6643 (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < S.aux_sym_6643 (lam D c) := by
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := (lt_of_derivation_lem_139 S d).2
  have h_step_18870 : S.aux_sym_6643 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.aux_sym_6643.map_mul]
    exact mul_le_one' aux_sym_5848.le aux_sym_5848.le
  have h_step_31734 : S.aux_sym_6643 8 = S.aux_sym_6643 4 * S.aux_sym_6643 2 := by
    rw [← S.aux_sym_6643.map_mul]; norm_num
  have h_step_24111 : S.aux_sym_6643 8 < 1 := by
    rw [h_step_31734]; exact lt_of_le_of_lt (mul_le_mul_left h_step_18870 _) (by rw [one_mul]; exact aux_sym_5848)
  have h_step_25479 : S.aux_sym_6643 (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_16797
  have h_step_19507 : c 0 / c 1 ≠ 0 := div_ne_zero (hc 0) (hc 1)
  have h_step_34578 : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hmax : max (S.aux_sym_6643 (D (c 1 / c 3) / (c 1 / c 3))) (S.aux_sym_6643 (D (c 0 / c 1) / (c 0 / c 1))) =
      S.aux_sym_6643 (lam D c) := by
    rw [eq_of_derivation_lem_67 D c hc, S.aux_sym_6643.map_div (D (c 0 / c 1)), hA1, div_one]
    exact max_eq_left hDA.le
  have h_step_41736 : S.aux_sym_6643 8 * S.aux_sym_6643 (lam D c) < S.aux_sym_6643 (lam D c) := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_25479) h_step_24111
  have hKC := le_of_valuation_derivation_lem_338 D S.aux_sym_6643 S.δ0 S.aux_sym_1668 c hc
  rw [hmax] at hKC
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_step_23481 := le_of_valuation_derivation_lem_151 D S.aux_sym_6643 S.δ0 (S.δ d) φ
    (by intro g; have := hφ g; push_cast at this; exact this) (c 0 / c 1) (c 1 / c 3) h_step_19507 h_step_34578
  rw [hmax] at h_step_23481
  have hsplit : 4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) =
      (4 * symbol D S.δ0 (c 0 / c 1) (c 1 / c 3) + aux_sym_3 D S.δ0 c 2 / (c 0 * c 1 * c 3)) -
        aux_sym_3 D S.δ0 c 2 / (c 0 * c 1 * c 3) +
        4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          symbol D S.δ0 (c 0 / c 1) (c 1 / c 3)) := by
    ring
  have h3 : S.aux_sym_6643 (4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
      symbol D S.δ0 (c 0 / c 1) (c 1 / c 3))) ≤ S.aux_sym_6643 8 * S.aux_sym_6643 (lam D c) := by
    rw [S.aux_sym_6643.map_mul, h_step_31734, mul_assoc]
    exact mul_le_mul_right h_step_23481 _
  rw [hsplit]
  refine lt_of_le_of_lt (S.aux_sym_6643.map_add _ _) (max_lt ?_ (h3.trans_lt h_step_41736))
  exact lt_of_le_of_lt (S.aux_sym_6643.map_sub _ _) (max_lt (hKC.trans_lt h_step_41736) hmi)


theorem lt_of_derivation_lem_27 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_step_54353 : X ≠ 0) (h_step_51372 : aux_sym_9748 X = 0)
    (hem : aux_sym S.aux_sym_6643 c < 1) (hnb : aux_sym_5 S.aux_sym_6643 c = aux_sym S.aux_sym_6643 c ^ 8)
    (hX : X = aux_sym_2 D S.aux_sym_6643 c ^ 2 * aux_sym S.aux_sym_6643 c ^ 2) (h_step_3470 : aux_sym_644 D S.aux_sym_6643 S.δ0 c)
    (hG : aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c < X) (d : S.Dir) (aux_sym_3145 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
  obtain ⟨-, -, hA1, -, hX', hDA, hmi⟩ :=
    lt_of_derivation_lem_132 S c X hc heq h_step_54353 hem hnb hX h_step_3470 hG d aux_sym_3145
  have h_step_16797 : lam D c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, map_zero] at hX'
    exact h_step_54353 hX'.symm
  have h_step_20283 := lt_of_derivation_lem_117 S c hc d h_step_16797 hA1 hDA hmi
  have hB : S.aux_sym_6643 ((c 1 / c 3) ^ 4 * lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (mul_ne_zero (pow_ne_zero _ (div_ne_zero (hc 1) (hc 3))) h_step_16797)
  have h_step_4308 : S.aux_sym_6643 ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
    have aux_sym_2720 : S.aux_sym_6643 ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
        symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) = S.aux_sym_6643 ((c 1 / c 3) ^ 4 * lam D c) *
          S.aux_sym_6643 (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) := by
      simp only [S.aux_sym_6643.map_mul, S.aux_sym_6643.map_pow, hA1, one_pow, mul_one]
      ac_rfl
    have hXs : X = S.aux_sym_6643 ((c 1 / c 3) ^ 4 * lam D c) * S.aux_sym_6643 (lam D c) := by
      rw [← hX', ← S.aux_sym_6643.map_mul]; ring_nf
    rw [aux_sym_2720, hXs]
    exact mul_lt_mul_of_pos_left h_step_20283 (zero_lt_iff.mpr hB)
  rcases eq_or_ne ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) 0 with h0 | h0
  · rw [h0, map_zero]; exact zero_lt_iff.mpr h_step_54353
  have aux_sym_8036 := (Valuation.ne_zero_iff S.aux_sym_6643).mpr h0
  have hlg := aux_lt_lem_860 aux_sym_8036 (by rw [S.aux_sym_4058, h_step_51372]) h_step_4308
  rw [← S.size d] at hlg
  exact aux_lt_lem_1235 h_step_54353 (Or.inr hlg)

theorem of_derivation_lem_253 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    derivationDef_132 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) =
      (c 1 / c 3) ^ 4 * (2 * (lam D c ^ 2 * ((c 0 / c 1 + 1) *
          (2 * (c 0 / c 1) ^ 2 + c 0 / c 1 + 1))) +
        2 * (lam D c * (c 0 / c 1 + 1) ^ 3 * D (c 0 / c 1)) +
        (c 0 / c 1 + 1) ^ 2 * D (c 0 / c 1) ^ 2) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [Derivation.leibniz_div]
  simp only [derivationDef_132, lam, aux_sym_68, map_add, smul_eq_mul]
  field_simp
  ring

theorem aux_lt_lem_367 {x X : Γ} (hx : x ≠ 0) (h_step_54353 : X ≠ 0) (ho : aux_sym_9748 x = aux_sym_9748 X)
    (h : x < X) : aux_sym_6360 x < aux_sym_6360 X := by
  rcases lt_trichotomy (aux_sym_6360 x) (aux_sym_6360 X) with hl | hl | hl
  · exact hl
  · exact absurd (aux_eq_lem_815 hx h_step_54353 hl ho) h.ne
  · exact absurd (aux_lt_lem_1235 hx (Or.inr hl)) (not_lt.mpr h.le)


theorem lt_of_derivation_lem_81 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_step_54353 : X ≠ 0) (h_step_51372 : aux_sym_9748 X = 0)
    (hem : aux_sym S.aux_sym_6643 c < 1) (hnb : aux_sym_5 S.aux_sym_6643 c = aux_sym S.aux_sym_6643 c ^ 8)
    (hX : X = aux_sym_2 D S.aux_sym_6643 c ^ 2 * aux_sym S.aux_sym_6643 c ^ 2) (h_step_3470 : aux_sym_644 D S.aux_sym_6643 S.δ0 c)
    (hG : aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c < X) (d : S.Dir) (aux_sym_3145 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (derivationDef_132 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) < X ∧
      S.w d (derivationDef_132 D c) = S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by
  have key := of_derivation_lem_253 D c hc
  obtain ⟨-, -, hA1, h_step_5902, hX', hDA, -⟩ :=
    lt_of_derivation_lem_132 S c X hc heq h_step_54353 hem hnb hX h_step_3470 hG d aux_sym_3145
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  set A := c 0 / c 1 with h_step_53407
  set h := c 1 / c 3 with h_step_41166
  set la := lam D c with h_step_34849
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := (lt_of_derivation_lem_139 S d).2
  have step : ∀ x : F, S.aux_sym_6643 x = 1 → S.aux_sym_6643 (x + 2) = 1 := fun x hx => by
    rw [S.aux_sym_6643.map_add_eq_of_lt_left (hx ▸ aux_sym_5848)]; exact hx
  have e1 : S.aux_sym_6643 (A + 1) = 1 := by
    have := step _ h_step_5902; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : S.aux_sym_6643 (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, S.aux_sym_6643.map_mul, h_step_5902, e1, one_mul]
  have aux_sym_7858 : S.aux_sym_6643 (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, S.aux_sym_6643.map_mul, e2, this, one_mul]
  have aux_sym_7333 : S.aux_sym_6643 (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) = X := by
    rw [S.aux_sym_6643.map_mul, hX', aux_sym_7858, mul_one]
  have hu : 0 < S.aux_sym_6643 la := lt_of_le_of_lt zero_le hDA
  have hH : 0 < S.aux_sym_6643 (h ^ 4) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 4 hh))
  have hA2 : S.aux_sym_6643 (2 * A ^ 2 + A + 1) ≤ 1 := by
    refine (S.aux_sym_6643.map_add _ _).trans (max_le ((S.aux_sym_6643.map_add _ _).trans (max_le ?_ ?_))
      S.aux_sym_6643.map_one.le)
    · rw [S.aux_sym_6643.map_mul, S.aux_sym_6643.map_pow, hA1, one_pow, mul_one]; exact aux_sym_5848.le
    · exact hA1.le
  have hu2 : S.aux_sym_6643 2 * S.aux_sym_6643 la ^ 2 < S.aux_sym_6643 la ^ 2 := mul_lt_of_lt_one_left (pow_pos hu 2) aux_sym_5848
  have hS : S.aux_sym_6643 (2 * (la ^ 2 * ((A + 1) * (2 * A ^ 2 + A + 1))) +
      2 * (la * (A + 1) ^ 3 * D A) + (A + 1) ^ 2 * D A ^ 2) < S.aux_sym_6643 la ^ 2 := by
    refine S.aux_sym_6643.map_add_lt (S.aux_sym_6643.map_add_lt ?_ ?_) ?_
    · rw [S.aux_sym_6643.map_mul, S.aux_sym_6643.map_mul, S.aux_sym_6643.map_pow, S.aux_sym_6643.map_mul, e1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_right' hA2) _) hu2
    · rw [S.aux_sym_6643.map_mul, S.aux_sym_6643.map_mul, S.aux_sym_6643.map_mul, S.aux_sym_6643.map_pow, e1, one_pow, mul_one]
      refine lt_of_le_of_lt (mul_le_mul_right (mul_le_mul_right hDA.le _) _) ?_
      rw [← pow_two]; exact hu2
    · rw [S.aux_sym_6643.map_mul, S.aux_sym_6643.map_pow, S.aux_sym_6643.map_pow, e1, one_pow, one_mul]
      exact pow_lt_pow_left₀ hDA zero_le (by norm_num)
  have he0 : S.aux_sym_6643 (derivationDef_132 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    rw [key, ← hX', S.aux_sym_6643.map_mul, S.aux_sym_6643.map_mul (h ^ 4)]
    exact mul_lt_mul_of_pos_left (hS.trans_eq (S.aux_sym_6643.map_pow la 2).symm) hH
  have h_step_54372 : h ^ 4 * la ^ 2 * (A ^ 4 - 1) ≠ 0 := fun h0 => h_step_54353 (by rw [← aux_sym_7333, h0, map_zero])
  have h_step_48445 : derivationDef_132 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0 ∨
      aux_sym_6360 (S.w d (derivationDef_132 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))) < aux_sym_6360 X := by
    by_cases he : derivationDef_132 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0
    · exact Or.inl he
    right
    rw [S.size]
    exact aux_lt_lem_367 ((Valuation.ne_zero_iff _).mpr he) h_step_54353 (by rw [S.aux_sym_4058, h_step_51372]) he0
  have h_step_13577 : S.w d (derivationDef_132 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    apply aux_lt_lem_1235 h_step_54353
    rcases h_step_48445 with he | he
    · left; rw [he, map_zero]
    · exact Or.inr he
  refine ⟨h_step_13577, ?_⟩
  have h_step_28252 : S.w d (derivationDef_132 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) <
      S.w d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) := by
    apply aux_lt_lem_1235 ((Valuation.ne_zero_iff _).mpr h_step_54372)
    rcases h_step_48445 with he | he
    · left; rw [he, map_zero]
    · right; rw [S.size d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)), aux_sym_7333]; exact he
  rw [show derivationDef_132 D c = h ^ 4 * la ^ 2 * (A ^ 4 - 1) + (derivationDef_132 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))
    by ring]
  exact (S.w d).map_add_eq_of_lt_left h_step_28252

theorem aux_lt_lem_753 {x : Γ} (hx : x ≠ 0) (ho : aux_sym_9748 x = 0) (h1 : x < 1) :
    aux_sym_6360 x < 0 := by
  have aux_sym_2961 : aux_sym_6360 (1 : Γ) = 0 := by
    have := aux_eq_lem_12942 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; linarith
  have h_step_6791 : aux_sym_9748 (1 : Γ) = 0 := by
    have := aux_eq_lem_14670 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; omega
  have hle := aux_sym_2520 hx h1.le
  rw [aux_sym_2961] at hle
  rcases hle.lt_or_eq with h | h
  · exact h
  · exact absurd (aux_eq_lem_815 hx one_ne_zero (by rw [h, aux_sym_2961]) (by rw [ho, h_step_6791]))
      h1.ne

theorem aux_eq_zero_lem_1713 : aux_sym_6360 (1 : Γ) = 0 := by
  have := aux_eq_lem_12942 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [one_mul] at this; linarith

theorem of_derivation_lem_141 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_step_54353 : X ≠ 0) (h_step_51372 : aux_sym_9748 X = 0)
    (hem : aux_sym S.aux_sym_6643 c < 1) (hnb : aux_sym_5 S.aux_sym_6643 c = aux_sym S.aux_sym_6643 c ^ 8)
    (hX : X = aux_sym_2 D S.aux_sym_6643 c ^ 2 * aux_sym S.aux_sym_6643 c ^ 2) (h_step_3470 : aux_sym_644 D S.aux_sym_6643 S.δ0 c)
    (hG : aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c < X) (d : S.Dir) (aux_sym_3145 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (S.w d (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (S.w d 4) (S.w d ((c 0 / c 1) ^ 8 - 1))) <
      max X (S.w d (derivationDef_132 D c)) := by
  obtain ⟨-, -, -, hA1, hP, -, -⟩ :=
    lt_of_derivation_lem_132 S c X hc heq h_step_54353 hem hnb hX h_step_3470 hG d aux_sym_3145
  have hI := (lt_of_derivation_lem_81 S c X hc heq h_step_54353 h_step_51372 hem hnb hX h_step_3470 hG d aux_sym_3145 hA).2
  obtain ⟨h_step_38452, h_step_41701⟩ := lt_of_derivation_lem_139 S d
  set A := c 0 / c 1 with h_step_53407
  set Q := (c 1 / c 3) ^ 4 * lam D c ^ 2 with hQ
  have hne2 : S.aux_sym_6643 (2 : F) ≠ 0 := by
    intro h; rw [h] at h_step_41701
    have h_step_15702 : (2 : F) ≠ 0 := by
      have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
      rw [this]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
    exact h_step_15702 ((Valuation.zero_iff _).mp h)
  have h_step_4419 : aux_sym_6360 (S.aux_sym_6643 2) < 0 := aux_lt_lem_753 hne2 (S.aux_sym_4058 2) h_step_41701
  have aux_sym_5488 : S.w d (2 : F) ≠ 0 := by rw [h_step_38452]; exact hne2
  have aux_sym_1264 : ∀ g : F, S.w d g ≠ 0 → aux_sym_6360 (S.w d g) = 0 → S.w d (g + 2) = S.w d g := by
    intro g hg hl
    apply Valuation.map_add_eq_of_lt_left
    exact aux_lt_lem_1235 hg (Or.inr (by rw [h_step_38452, hl]; exact h_step_4419))
  have hu0 : S.w d (A - 1) ≠ 0 := by
    intro h
    have : A - 1 = 0 := (Valuation.zero_iff _).mp h
    rw [this, map_zero] at hA1; exact zero_ne_one hA1
  have hul : aux_sym_6360 (S.w d (A - 1)) = 0 := by
    rw [S.size d, hA1]; exact aux_eq_zero_lem_1713
  set u := S.w d (A - 1) with hu
  have h_step_25558 : S.w d (A + 1) = u := by
    rw [show A + 1 = (A - 1) + 2 by ring]; exact aux_sym_1264 _ hu0 hul
  have h_step_24686 : S.w d (A ^ 2 - 1) = u ^ 2 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h_step_25558, sq]
  have h_step_45897 : u ^ 2 ≠ 0 := pow_ne_zero _ hu0
  have h_step_7845 : aux_sym_6360 (u ^ 2) = 0 := by
    rw [sq, aux_eq_lem_12942 hu0 hu0, hul]; simp
  have h_step_54304 : S.w d (A ^ 2 + 1) = u ^ 2 := by
    rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring, aux_sym_1264 _ (by rw [h_step_24686]; exact h_step_45897)
      (by rw [h_step_24686]; exact h_step_7845), h_step_24686]
  have h_step_596 : S.w d (A ^ 4 - 1) = u ^ 2 * u ^ 2 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, h_step_24686, h_step_54304]
  set v := S.w d (A ^ 4 - 1) with aux_sym_6589
  have aux_sym_10642 : v ≠ 0 := by rw [h_step_596]; exact mul_ne_zero h_step_45897 h_step_45897
  have h_step_756 : aux_sym_6360 v = 0 := by rw [h_step_596, aux_eq_lem_12942 h_step_45897 h_step_45897, h_step_7845]; simp
  have hv1 : v < 1 := by
    rw [h_step_596]
    have hu1 : u < 1 := hA
    have h_step_23996 : u ^ 2 < 1 := pow_lt_one₀ zero_le hu1 two_ne_zero
    calc u ^ 2 * u ^ 2 ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right h_step_23996.le zero_le
      _ = u ^ 2 := one_mul _
      _ < 1 := h_step_23996
  have h_step_35029 : S.w d (A ^ 4 + 1) = v := by
    rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact aux_sym_1264 _ aux_sym_10642 h_step_756
  have h_step_45589 : S.w d (A ^ 8 - 1) = v * v := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, h_step_35029]
  have h_step_17208 : Q ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact h_step_54353 hP.symm
  have h_step_28935 : S.w d Q ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_17208
  have hPl : aux_sym_6360 (S.w d Q) = aux_sym_6360 X := by rw [S.size d, hP]
  have hT : S.w d (derivationDef_132 D c) = S.w d Q * v := by rw [hI, map_mul]
  have h1 : S.w d Q * S.w d (2 * (A ^ 2 - 1)) < max X (S.w d (derivationDef_132 D c)) := by
    refine lt_max_of_lt_left (aux_lt_lem_1235 h_step_54353 (Or.inr ?_))
    rw [map_mul (S.w d) 2 (A ^ 2 - 1), h_step_24686, aux_eq_lem_12942 h_step_28935 (mul_ne_zero aux_sym_5488 h_step_45897),
      aux_eq_lem_12942 aux_sym_5488 h_step_45897, hPl, h_step_7845, h_step_38452]
    linarith
  have h2 : S.w d Q * S.w d 4 < max X (S.w d (derivationDef_132 D c)) := by
    refine lt_max_of_lt_left (aux_lt_lem_1235 h_step_54353 (Or.inr ?_))
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul (S.w d) 2 2,
      aux_eq_lem_12942 h_step_28935 (mul_ne_zero aux_sym_5488 aux_sym_5488), aux_eq_lem_12942 aux_sym_5488 aux_sym_5488, hPl, h_step_38452]
    linarith
  have h3 : S.w d Q * S.w d (A ^ 8 - 1) < max X (S.w d (derivationDef_132 D c)) := by
    refine lt_max_of_lt_right ?_
    rw [hT, h_step_45589]
    have h_step_51869 : v * v < v := by
      calc v * v < 1 * v := mul_lt_mul_of_pos_right hv1 (zero_lt_iff.mpr aux_sym_10642)
        _ = v := one_mul _
    exact mul_lt_mul_of_pos_left h_step_51869 (zero_lt_iff.mpr h_step_28935)
  rcases max_choice (S.w d (2 * (A ^ 2 - 1))) (max (S.w d 4) (S.w d (A ^ 8 - 1))) with h | h <;>
    rw [h]
  · exact h1
  · rcases max_choice (S.w d 4) (S.w d (A ^ 8 - 1)) with h' | h' <;> rw [h']
    · exact h2
    · exact h3

theorem lt_of_derivation_lem_114 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ) (h_step_54353 : X ≠ 0)
    (hA1 : S.aux_sym_6643 (c 0 / c 1) = 1) (hX' : S.aux_sym_6643 ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X)
    (hDA : S.aux_sym_6643 (D (c 0 / c 1)) < S.aux_sym_6643 (lam D c)) (d : S.Dir) :
    S.w d 8 * S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) < X := by
  set g := (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) with hg
  rcases eq_or_ne g 0 with h0 | h0
  · rw [h0, (S.w d).map_zero, mul_zero]; exact zero_lt_iff.mpr h_step_54353
  have h_step_21241 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = algebraMap K F 8 from (map_ofNat (algebraMap K F) 8).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr (by norm_num)
  have h2 : (2 : F) ≠ 0 := by
    rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have h_step_31734 : S.w d 8 ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_21241
  have h_step_17737 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have h_step_20919 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have h_step_23470 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hw01 : S.aux_sym_6643 1 ≠ 0 := by rw [S.aux_sym_6643.map_one]; exact one_ne_zero
  have hs := S.small
  push_cast at hs
  have aux_sym_2961 : aux_sym_6360 (S.aux_sym_6643 1) = 0 := by
    have e := aux_eq_lem_12942 hw01 hw01
    rw [← S.aux_sym_6643.map_mul, one_mul] at e
    linarith
  have aux_sym_7560 : aux_sym_6360 (S.aux_sym_6643 2) < aux_sym_6360 (S.aux_sym_6643 1) := by
    rcases (aux_sym_2520 h_step_23470 (hs.le.trans_eq S.aux_sym_6643.map_one.symm)).lt_or_eq with h | h
    · exact h
    · exfalso
      have e := aux_eq_lem_815 h_step_23470 hw01 h (by rw [S.aux_sym_4058, S.aux_sym_4058])
      rw [S.aux_sym_6643.map_one] at e
      exact hs.ne e
  have h_step_42574 : aux_sym_6360 (S.aux_sym_6643 8) = 3 * aux_sym_6360 (S.aux_sym_6643 2) := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num, S.aux_sym_6643.map_mul, S.aux_sym_6643.map_mul,
      aux_eq_lem_12942 (mul_ne_zero h_step_23470 h_step_23470) h_step_23470, aux_eq_lem_12942 h_step_23470 h_step_23470]
    ring
  have h_step_40088 : S.aux_sym_6643 g ≤ X := by
    rw [← hX', hg]
    simp only [map_mul, map_pow, hA1, one_pow, mul_one]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_right hDA.le _
  have hlg : aux_sym_6360 (S.aux_sym_6643 g) ≤ aux_sym_6360 X := aux_sym_2520 h_step_20919 h_step_40088
  refine aux_lt_lem_1235 h_step_54353 (Or.inr ?_)
  rw [aux_eq_lem_12942 h_step_31734 h_step_17737, S.size, S.size, h_step_42574]
  linarith

theorem lt_of_derivation_lem_108 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_step_54353 : X ≠ 0) (h_step_51372 : aux_sym_9748 X = 0)
    (hem : aux_sym S.aux_sym_6643 c < 1) (hnb : aux_sym_5 S.aux_sym_6643 c = aux_sym S.aux_sym_6643 c ^ 8)
    (hX : X = aux_sym_2 D S.aux_sym_6643 c ^ 2 * aux_sym S.aux_sym_6643 c ^ 2) (h_step_3470 : aux_sym_644 D S.aux_sym_6643 S.δ0 c)
    (hG : aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c < X) (d : S.Dir) (aux_sym_3145 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (aux_sym_2142 D (S.δ d) (aux_sym_648 c) - aux_sym_2142 D (S.δ d) c) < max X (S.w d (derivationDef_132 D c)) := by
  obtain ⟨-, -, hA1, -, hX', hDA, -⟩ :=
    lt_of_derivation_lem_132 S c X hc heq h_step_54353 hem hnb hX h_step_3470 hG d aux_sym_3145
  have aux_sym_5952 := of_derivation_lem_141 S c X hc heq h_step_54353 h_step_51372 hem hnb hX h_step_3470 hG d aux_sym_3145 hA
  refine lt_of_le_of_lt (le_of_valuation_derivation_lem_399 D (S.w d) (S.δ d) (S.ap d) c hc heq) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ aux_sym_5952
    rw [(S.w d).map_mul]
    exact mul_le_mul_right ((le_max_right _ _).trans (le_max_right _ _)) _
  · exact lt_of_lt_of_le (lt_of_derivation_lem_114 S c X h_step_54353 hA1 hX' hDA d) (le_max_left _ _)

theorem le_of_derivation_alg_hom_lem_26 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = aux_sym_425 (algebraMap K F z) i a) (h_step_27684 : aux_sym_142 D S.aux_sym_6643 S.δ0 b X)
    (h_step_41930 : aux_sym_43 S.aux_sym_6643 b ^ 8 ≤ aux_sym_5 S.aux_sym_6643 b) (hG : aux_sym_6 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b < X) (s : Bool)
    (hs : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_389 s b)) (hz2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_389 s b) = X ^ 2) (d : S.Dir)
    (h_step_31071 : aux_sym_5 (S.w d) b < aux_sym_43 (S.w d) b ^ 8) :
    S.w d (derivationDef_132 D (aux_sym_389 s b)) ≤ X ∧ (S.w d (derivationDef_132 D (aux_sym_389 s b)) = X →
      S.w d (aux_sym_2142 D (S.δ d) b) = X ∧ S.w d (aux_sym_2142 D (S.δ d) (aux_sym_389 s b)) = X) := by
  obtain ⟨aux_sym_8036, hem, hnb, hX, -, -, h_step_20143, aux_sym_3145, hA⟩ :=
    ne_zero_of_derivation_alg_hom_lem_3 hC hT S a z X hz ha htop i b hb h_step_41930 hG s hs hz2 d h_step_31071
  have h_step_2799 := alg_hom_of_derivation_lem_17 hC S a z hz ha i
  rw [← hb] at h_step_2799
  have h_step_43692 : aux_sym_389 s b 0 ^ 8 + aux_sym_389 s b 3 ^ 8 = aux_sym_389 s b 1 ^ 8 + aux_sym_389 s b 2 ^ 8 := by
    cases s
    · simpa [aux_sym_389] using h_step_2799.eq
    · simp only [aux_sym_389, ↓reduceIte, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -h_step_2799.eq
  have h_step_32086 : aux_sym_6 D S.aux_sym_6643 (aux_sym_389 s b) * aux_sym_2 D S.aux_sym_6643 (aux_sym_389 s b) < X := by
    rw [(eq_of_valuation_derivation_lem_281 D S.aux_sym_6643 b h_step_2799.eq s).1, (eq_of_valuation_derivation_lem_281 D S.aux_sym_6643 b h_step_2799.eq s).2]
    exact hG
  have h_step_54353 : X ≠ 0 := htop.1.1
  have h_step_51372 : aux_sym_9748 X = 0 := htop.1.2.1
  have hbc : b = aux_sym_389 s b ∨ b = aux_sym_648 (aux_sym_389 s b) := by
    cases s
    · left; simp [aux_sym_389]
    · right; funext j; fin_cases j <;> rfl
  generalize aux_sym_389 s b = c at aux_sym_8036 hem hnb hX h_step_20143 aux_sym_3145 hA h_step_43692 h_step_32086 hs hbc ⊢
  have hbe : aux_sym_246 c ≠ 0 := by
    intro h0
    have hpos : 0 < aux_sym_4 S.aux_sym_6643 c := by
      rw [eq_of_valuation_lem_167]
      exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 0))) le_sup_left
    have h_step_16991 : aux_sym S.aux_sym_6643 c ≠ 0 := by
      rw [aux_sym]
      refine div_ne_zero ?_ hpos.ne'
      exact (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 0)))
        (le_max_left _ _)).ne'
    rw [aux_sym_5, h0, map_zero, zero_div] at hnb
    exact h_step_16991 (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp hnb.symm)
  have two := lt_of_derivation_lem_139 S d
  have aux_sym_5848 : S.w d 2 < 1 := two.1 ▸ two.2
  have aux_sym_878 := le_of_valuation_derivation_lem_177 hR D (S.w d) (S.δ d) aux_sym_5848 (S.ap d) c aux_sym_8036 hbe hA
  have aux_sym_1369 := lt_of_derivation_lem_27 S c X aux_sym_8036 h_step_43692 h_step_54353 h_step_51372 hem hnb hX hs h_step_32086 d aux_sym_3145 hA
  have aux_sym_2360 := lt_of_derivation_lem_81 S c X aux_sym_8036 h_step_43692 h_step_54353 h_step_51372 hem hnb hX hs h_step_32086 d aux_sym_3145 hA
  have h_step_9913 := of_derivation_lem_141 S c X aux_sym_8036 h_step_43692 h_step_54353 h_step_51372 hem hnb hX hs h_step_32086 d aux_sym_3145 hA
  have kK := lt_of_derivation_lem_108 S c X aux_sym_8036 h_step_43692 h_step_54353 h_step_51372 hem hnb hX hs h_step_32086 d aux_sym_3145 hA
  have hle : X ≤ max X (S.w d (derivationDef_132 D c)) := le_max_left _ _
  have key : S.w d (aux_sym_2142 D (S.δ d) c - derivationDef_132 D c) < max X (S.w d (derivationDef_132 D c)) := by
    have e : aux_sym_2142 D (S.δ d) c - derivationDef_132 D c =
        (aux_sym_2142 D (S.δ d) c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
          (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        -(derivationDef_132 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (lt_of_le_of_lt aux_sym_878 h_step_9913)
      (lt_of_lt_of_le aux_sym_1369 hle)) ?_
    rw [Valuation.map_neg]
    exact lt_of_lt_of_le aux_sym_2360.1 hle
  have hsplit : ∀ y : F, y = derivationDef_132 D c + (y - derivationDef_132 D c) := fun y => by ring
  have h_step_1003 : S.w d (derivationDef_132 D c) ≤ X := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le] at key
    have : S.w d (aux_sym_2142 D (S.δ d) c) = S.w d (derivationDef_132 D c) := by
      rw [hsplit (aux_sym_2142 D (S.δ d) c)]
      exact Valuation.map_add_eq_of_lt_left _ key
    exact absurd (this ▸ h_step_20143) (not_le.mpr hgt)
  refine ⟨h_step_1003, fun hT => ?_⟩
  rw [hT, max_self] at key kK
  have hc : S.w d (aux_sym_2142 D (S.δ d) c) = X := by
    rw [hsplit (aux_sym_2142 D (S.δ d) c), Valuation.map_add_eq_of_lt_left _ (hT ▸ key), hT]
  refine ⟨?_, hc⟩
  rcases hbc with rfl | rfl
  · exact hc
  · have e : aux_sym_2142 D (S.δ d) (aux_sym_648 c) =
        aux_sym_2142 D (S.δ d) c + (aux_sym_2142 D (S.δ d) (aux_sym_648 c) - aux_sym_2142 D (S.δ d) c) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (hc ▸ kK), hc]

theorem eq_of_valuation_lem_121 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold aux_sym_4
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, Finset.sup_singleton, max_assoc]

theorem eq_of_valuation_lem_336 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := by
  rw [eq_of_valuation_lem_121, eq_of_valuation_lem_121]
  simp [aux_sym_648, max_comm]

theorem aux_mono_lem_26 (n : Γ) : Monotone fun x : Γ => x / n := by
  intro x y h
  simp only [div_eq_mul_inv]
  exact mul_le_mul_left h _

theorem eq_of_valuation_lem_291 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_43 w c = min (aux_sym w c) (aux_sym w (aux_sym_648 c)) := by
  unfold aux_sym_43 aux_sym
  rw [eq_of_valuation_lem_336]
  exact (aux_mono_lem_26 (aux_sym_4 w c)).map_min

theorem le_of_valuation_lem_483 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) : aux_sym_5 w c ≤ aux_sym_43 w c ^ 8 := by
  have aux_sym_6094 : ∀ x y : Γ, max (x ^ 8) (y ^ 8) = max x y ^ 8 := fun x y =>
    ((pow_left_mono 8).map_max).symm
  have h1 : w (aux_sym_246 c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold aux_sym_246
    calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, aux_sym_6094]
  have h2 : w (aux_sym_246 c) ≤ max (w (c 2)) (w (c 3)) ^ 8 := by
    have hb : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by unfold aux_sym_246; linear_combination heq
    rw [hb]
    calc w (c 2 ^ 8 - c 3 ^ 8) ≤ max (w (c 2 ^ 8)) (w (c 3 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, aux_sym_6094]
  have h3 : w (aux_sym_246 c) ≤ min (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) ^ 8 := by
    rw [(pow_left_mono 8).map_min]
    exact le_min h1 h2
  unfold aux_sym_5 aux_sym_43
  rw [div_pow]
  exact aux_mono_lem_26 _ h3

theorem eq_of_valuation_lem_439 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (s : Bool) :
    aux_sym_5 w (aux_sym_389 s b) = aux_sym_5 w b ∧ aux_sym_43 w (aux_sym_389 s b) = aux_sym_43 w b := by
  cases s
  · exact ⟨rfl, rfl⟩
  · have hbe : aux_sym_246 (aux_sym_648 b) = aux_sym_246 b := by
      simp only [aux_sym_246, aux_sym_648]
      simp
      linear_combination -heq
    refine ⟨?_, ?_⟩
    · simp only [aux_sym_389, ite_true]
      unfold aux_sym_5
      rw [hbe, eq_of_valuation_lem_336]
    · simp only [aux_sym_389, ite_true]
      rw [eq_of_valuation_lem_291, eq_of_valuation_lem_291 w b, min_comm]
      unfold aux_sym
      rw [eq_of_valuation_lem_336, eq_of_valuation_lem_336]
      simp [aux_sym_648]

theorem lt_of_valuation_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hr : aux_sym_644 D w δ c) (h : aux_sym_43 w c ^ 8 ≤ aux_sym_5 w c) : aux_sym w c < 1 := by
  by_contra aux_sym_1561
  unfold aux_sym_644 at hr
  rw [if_neg aux_sym_1561] at hr
  obtain ⟨hac, hnb, -⟩ := hr
  have aux_sym_9897 : aux_sym_43 w c = 1 := by
    rw [eq_of_valuation_lem_291, hac]
    exact min_eq_right (not_lt.1 aux_sym_1561)
  rw [aux_sym_9897, one_pow] at h
  exact absurd (lt_of_le_of_lt h hnb) (lt_irrefl _)

theorem eq_of_valuation_lem_122 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h3 : w (c 3) = aux_sym_4 w c) : aux_sym_43 w c = aux_sym w c := by
  unfold aux_sym_43 aux_sym
  congr 1
  apply min_eq_left
  calc max (w (c 0)) (w (c 1)) ≤ aux_sym_4 w c := by rw [eq_of_valuation_lem_121]; exact le_max_left _ _
    _ = w (c 3) := h3.symm
    _ ≤ _ := le_max_right _ _

theorem alg_hom_eq_of_derivation_lem_12 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = aux_sym_425 (algebraMap K F z) i a) (h_step_27684 : aux_sym_142 D S.aux_sym_6643 S.δ0 b X)
    (h_step_41930 : aux_sym_43 S.aux_sym_6643 b ^ 8 ≤ aux_sym_5 S.aux_sym_6643 b) :
    ∀ d, aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (aux_sym_5 (S.w d) b = aux_sym_43 (S.w d) b ^ 8 ∨ S.w d (aux_sym_2142 D (S.δ d) b) = X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  obtain ⟨s, hs, hz2, -⟩ := h_step_27684.1
  have hG := lt_of_derivation_alg_hom_lem_10 hR hC hT S a z X hz ha htop i b hb h_step_27684 h_step_41930
  have hI := eq_of_derivation_alg_hom_lem_13 hR hC hT S a z X hz ha htop i b hb h_step_27684 h_step_41930 hG s hs hz2
  have h_step_42545 : aux_sym_9970 D b := by
    have := (hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) h2 S.aux_sym_1668 hζ ha (i, false)).1
    rw [hb]; exact this
  have h_step_26366 : aux_sym_9970 D (aux_sym_389 s b) := by
    have := (hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) h2 S.aux_sym_1668 hζ ha (i, s)).1
    rw [hb]; exact this
  have h_step_51285 := fun w => eq_of_valuation_lem_439 w b h_step_42545.eq s
  have h_step_16991 : aux_sym S.aux_sym_6643 (aux_sym_389 s b) < 1 :=
    lt_of_valuation_derivation_lem_15 D S.aux_sym_6643 S.δ0 _ hs (by rw [(h_step_51285 _).1, (h_step_51285 _).2]; exact h_step_41930)
  have hdir : ∀ d, S.w d 2 < 1 ∧
      aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_389 s b) ∧
      S.w d (aux_sym_389 s b 3) = aux_sym_4 (S.w d) (aux_sym_389 s b) ∧ aux_sym_43 (S.w d) b = aux_sym (S.w d) (aux_sym_389 s b) := by
    intro d
    have hsB : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) := by rw [← hb]; exact hs
    obtain ⟨hw, s', -, hxi, -, hss⟩ := alg_hom_lt_of_derivation_lem_17 hC hT S a z hz ha i s hsB d
    rw [← hb] at hxi hss
    rw [hss h_step_16991] at hxi
    obtain ⟨h3, -⟩ := eq_of_derivation_lem_756 S (aux_sym_389 s b) h_step_26366.ne h_step_26366.eq h_step_16991 d
    refine ⟨hw, hxi, h3, ?_⟩
    rw [← (h_step_51285 _).2]
    exact eq_of_valuation_lem_122 _ _ h3
  have hbound : ∀ d, aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := htop.1.2.2.2
  have h_step_49023 : ∀ d, ¬ aux_sym_5 (S.w d) b < aux_sym_43 (S.w d) b ^ 8 → aux_sym_5 (S.w d) b = aux_sym_43 (S.w d) b ^ 8 ∧
      S.w d (derivationDef_132 D (aux_sym_389 s b)) ^ 2 ≤ aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) := by
    intro d h
    have he : aux_sym_5 (S.w d) b = aux_sym_43 (S.w d) b ^ 8 :=
      le_antisymm (le_of_valuation_lem_483 _ b h_step_42545.eq) (not_lt.1 h)
    obtain ⟨hw, hxi, h3, aux_sym_9897⟩ := hdir d
    refine ⟨he, ?_⟩
    rw [hxi]
    calc S.w d (derivationDef_132 D (aux_sym_389 s b)) ^ 2 ≤ aux_sym_7 D (S.w d) (aux_sym_389 s b) :=
          le_of_valuation_derivation_lem_281 D (S.w d) _ h_step_26366.ne hw h3 (by rw [(h_step_51285 _).1, he, aux_sym_9897])
      _ ≤ aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_389 s b) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA := eq_of_derivation_lem_62 S (derivationDef_132 D (aux_sym_389 s b)) (fun d => by
    rw [hI]
    by_cases h : aux_sym_5 (S.w d) b < aux_sym_43 (S.w d) b ^ 8
    · exact (le_of_derivation_alg_hom_lem_26 hR hC hT S a z X hz ha htop i b hb h_step_27684 h_step_41930 hG s hs hz2 d h).1
    · exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1
        ((h_step_49023 d h).2.trans (hbound d)))
  rw [hI] at hA
  intro d
  by_cases h : aux_sym_5 (S.w d) b < aux_sym_43 (S.w d) b ^ 8
  · obtain ⟨-, hK⟩ := le_of_derivation_alg_hom_lem_26 hR hC hT S a z X hz ha htop i b hb h_step_27684 h_step_41930 hG s hs hz2 d h
    obtain ⟨he1, aux_sym_5187⟩ := hK (hA d)
    refine ⟨le_antisymm (hbound d) ?_, Or.inr he1⟩
    obtain ⟨-, hxi, -, aux_sym_9897⟩ := hdir d
    rw [hxi]
    have hlt : aux_sym_5 (S.w d) (aux_sym_389 s b) < aux_sym (S.w d) (aux_sym_389 s b) ^ 8 := by
      rw [(h_step_51285 _).1, ← aux_sym_9897]; exact h
    unfold aux_sym_2658
    rw [if_pos hlt, aux_sym_5187]
    exact le_max_right _ _
  · obtain ⟨he, hle⟩ := h_step_49023 d h
    exact ⟨le_antisymm (hbound d) (by rw [← hA d]; exact hle), Or.inl he⟩

end AuxNs6902

theorem AuxNs6902 : AuxStruct28 auxDef_5840 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz ha htop i h_step_27684
  refine ⟨htop.1.1, htop.1.2.1, h_step_27684, fun d => ?_⟩
  obtain ⟨s, hs, -, -⟩ := h_step_27684.1
  obtain ⟨-, s', hs', hxi, aux_sym_9403, -⟩ := AuxNs6902.alg_hom_lt_of_derivation_lem_17 hC hT S a z hz ha i s hs d
  have key : aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (aux_sym_5 (S.w d) (aux_sym_425 (algebraMap K F z) i a) = aux_sym_43 (S.w d) (aux_sym_425 (algebraMap K F z) i a) ^ 8 ∨
        S.w d (aux_sym_2142 D (S.δ d) (aux_sym_425 (algebraMap K F z) i a)) = X) := by
    rcases lt_or_ge (aux_sym_5 S.aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a)) (aux_sym_43 S.aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a) ^ 8)
      with h | h
    · have g := AuxNs6902.alg_hom_eq_of_derivation_lem_26 hR hC hT S a z X hz ha htop i _ rfl h_step_27684 h d
      exact ⟨g.1, Or.inr g.2⟩
    · exact AuxNs6902.alg_hom_eq_of_derivation_lem_12 hR hC hT S a z X hz ha htop i _ rfl h_step_27684 h d
  refine ⟨⟨s', hs', ?_, ?_⟩, key.2⟩
  · rw [← hxi]; exact key.1
  · rw [← aux_sym_9403]; exact htop.2.2.2 d

end aux_sym_5167.aux_sym_4461
