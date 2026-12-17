import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs1521


theorem aux_lt_lem_586 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (aux_sym_1338 : aux_sym_9748 x = aux_sym_9748 y) (h : x < y) : aux_sym_6360 x < aux_sym_6360 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at aux_sym_1338 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem aux_lt_lem_1332 {x y : Γ} (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem aux_lt_lem_159 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) {x y : F} (h : S.aux_sym_6643 x < S.aux_sym_6643 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy0 : S.aux_sym_6643 y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hy : y ≠ 0 := fun h' => hy0 (by simp [h'])
  have hdy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; simpa using zero_lt_iff.mpr hdy
  have hx0 : S.aux_sym_6643 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl := aux_lt_lem_586 hx0 hy0 (by rw [S.aux_sym_4058, S.aux_sym_4058]) h
  rw [← S.size d x, ← S.size d y] at hl
  exact aux_lt_lem_1332 hdy hl ((Valuation.ne_zero_iff _).mpr hx)

theorem aux_le_lem_1249 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (e : S.Dir → Γ) (g : F) (k : ℕ)
    (hd : ∀ d, ∃ H, S.w d H * aux_sym_4 (S.w d) a ^ k ≤ e d ∧ S.aux_sym_6643 (g - H) < S.aux_sym_6643 g) :
    ∀ d, S.w d g * aux_sym_4 (S.w d) a ^ k ≤ e d := by
  intro d
  obtain ⟨H, hH, hc⟩ := hd d
  have h1 := aux_lt_lem_159 S hc d
  have h2 : S.w d g ≤ max (S.w d H) (S.w d (g - H)) := by
    simpa using Valuation.map_add (S.w d) H (g - H)
  rcases le_max_iff.mp h2 with h | h
  · exact le_trans (mul_le_mul_left h _) hH
  · exact absurd h (not_le.mpr h1)

theorem finset_eq_lem_63 {b : Fin 4 → Γ} : Finset.univ.sup b = max (max (b 0) (b 1)) (max (b 2) (b 3)) := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> simp
  · exact max_le (max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1)))
      (max_le (Finset.le_sup (Finset.mem_univ 2)) (Finset.le_sup (Finset.mem_univ 3)))

theorem eq_of_valuation_lem_444 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

theorem eq_of_valuation_lem_278 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    aux_sym_4 v (aux_sym_634 k c) = aux_sym_4 v c := by
  fin_cases k <;> simp [aux_sym_634, aux_sym_648, aux_sym_4, finset_eq_lem_63, max_comm, max_left_comm]

theorem eq_of_valuation_lem_272 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : v ζ = 1)
    (q : Fin 3 × Bool) : aux_sym_4 v (aux_sym_78 a ζ q) = aux_sym_4 v a := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_4, finset_eq_lem_63, hζ, max_comm, max_left_comm]

def valuationDerivationDef_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)
    (δ : F → F) (c : Fin 4 → F) : F :=
  if v (c 0) = aux_sym_4 v c then aux_decl_519 D δ c else if v (c 2) = aux_sym_4 v c then auxDef_6083 D δ c
  else auxDef_6083 D δ ![c 0, c 2, c 1, c 3]

theorem eq_of_valuation_derivation_lem_150 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : aux_sym_8363 D v δ c = aux_sym_4 v c * v (valuationDerivationDef_6 D v δ c) := by
  unfold aux_sym_8363 valuationDerivationDef_6; split_ifs <;> rfl

theorem eq_of_valuation_derivation_lem_324 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : ∃ k, finsetDef_69 D v δ c = aux_sym_8363 D v δ (aux_sym_634 k c) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => aux_sym_8363 D v δ (aux_sym_634 k c))
  exact ⟨k, hk⟩


theorem aux_le_lem_3330 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y) (h : x ≤ y) :
    aux_sym_9748 y ≤ aux_sym_9748 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · omega

theorem aux_eq_lem_2079 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y)
    (ho : aux_sym_9748 x = aux_sym_9748 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : x' = y' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by omega)
  rw [h]

theorem le_of_valuation_lem_160 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (j : Fin 4) :
    v (a j) ≤ aux_sym_4 v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ j)

theorem eq_of_derivation_lem_235 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (h_step_29946 : E < S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k)
    (hle : ∀ d, e d ≤ S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k)
    (aux_sym_4336 : ∀ d, S.w d g * aux_sym_4 (S.w d) a ^ k ≤ max (e d) E)
    (i : Fin 4) (hi : S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a) (d : S.Dir) :
    S.w d (a i) = aux_sym_4 (S.w d) a ∧ e d = S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k := by
  have aux_sym_6804 : S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_step_29946)
  have hg : g ≠ 0 := by
    rintro rfl
    exact aux_sym_6804 (by simp)
  have hgi : g * a i ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (ha i))
  have hw0 : S.aux_sym_6643 (g * a i ^ k) = S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k := by rw [map_mul, map_pow, hi]
  have h_step_4595 : aux_sym_9748 (S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k) = 0 := by rw [← hw0]; exact S.aux_sym_4058 _
  have hM : ∀ d, S.w d (g * a i ^ k) ≤ S.w d g * aux_sym_4 (S.w d) a ^ k := by
    intro d
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (le_of_valuation_lem_160 _ a i) k) zero_le
  have hP : ∀ d, S.w d (g * a i ^ k) ≤ S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k := fun d =>
    le_trans (hM d) (le_trans (aux_sym_4336 d) (max_le (hle d) h_step_29946.le))
  have hpos : ∀ d, 0 ≤ aux_sym_9748 (S.w d (g * a i ^ k)) := by
    intro d
    have h := aux_le_lem_3330 ((Valuation.ne_zero_iff _).mpr hgi) aux_sym_6804
      (by rw [S.size, hw0]) (hP d)
    rwa [h_step_4595] at h
  have aux_sym_6647 : ∀ d, aux_sym_9748 (S.w d (g * a i ^ k)) = 0 := by
    have hs := S.sum (g * a i ^ k)
    have hf := S.fin (g * a i ^ k)
    intro d
    by_contra aux_sym_8036
    rw [finsum_eq_sum _ hf] at hs
    have hmem : d ∈ hf.toFinset := by simpa using aux_sym_8036
    exact aux_sym_8036 ((Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hpos d)).mp hs d hmem)
  have hPN : S.w d (g * a i ^ k) = S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k :=
    aux_eq_lem_2079 ((Valuation.ne_zero_iff _).mpr hgi) aux_sym_6804 (by rw [S.size, hw0])
      (by rw [aux_sym_6647, h_step_4595])
  have hMN : S.w d g * aux_sym_4 (S.w d) a ^ k = S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k :=
    le_antisymm (le_trans (aux_sym_4336 d) (max_le (hle d) h_step_29946.le)) (hPN ▸ hM d)
  refine ⟨?_, ?_⟩
  · apply le_antisymm (le_of_valuation_lem_160 _ a i)
    have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have h2 : S.w d g * S.w d (a i) ^ k = S.w d g * aux_sym_4 (S.w d) a ^ k := by
      rw [← map_pow, ← map_mul, hPN, hMN]
    exact le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hk) zero_le
      (mul_left_cancel₀ hgd h2).symm.le
  · apply le_antisymm (hle d)
    have h3 := aux_sym_4336 d
    rw [hMN] at h3
    rcases le_max_iff.mp h3 with h | h
    · exact h
    · exact absurd h (not_le.mpr h_step_29946)

theorem eq_of_derivation_lem_116 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (hE : aux_sym_9748 E = 0) (h_step_29946 : E < S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k)
    (hle : ∀ d, e d ≤ S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k)
    (aux_sym_4336 : ∀ d, S.w d g * aux_sym_4 (S.w d) a ^ k ≤ max (e d) E) :
    ¬ AuxNs3684 S a ∧ ∀ d, e d = S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k := by
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨c, hc⟩ := S.regular (a j / a i) (fun d => by
      rw [map_div₀, (eq_of_derivation_lem_235 S a ha e E g k hk h_step_29946 hle aux_sym_4336 i hi d).1]
      exact div_le_one_of_le₀ (le_of_valuation_lem_160 _ a j) zero_le)
    exact hj c hc
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    exact (eq_of_derivation_lem_235 S a ha e E g k hk h_step_29946 hle aux_sym_4336 i hi.symm d).2

theorem eq_of_derivation_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    aux_sym_3 D δ' a k - aux_sym_3 D δ a k = 4 * (
      (δ' (a (k.succAbove 0)) - δ (a (k.succAbove 0)) - φ * D (a (k.succAbove 0))) *
        aux_sym_68 D a (k.succAbove 1) (k.succAbove 2) -
      (δ' (a (k.succAbove 1)) - δ (a (k.succAbove 1)) - φ * D (a (k.succAbove 1))) *
        aux_sym_68 D a (k.succAbove 0) (k.succAbove 2) +
      (δ' (a (k.succAbove 2)) - δ (a (k.succAbove 2)) - φ * D (a (k.succAbove 2))) *
        aux_sym_68 D a (k.succAbove 0) (k.succAbove 1)) := by
  simp only [aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  ring

theorem le_of_valuation_derivation_lem_250 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    v (aux_sym_68 D a i j) ≤ aux_sym_2 D v a * aux_sym_4 v a ^ 2 := by
  by_cases h0 : aux_sym_4 v a = 0
  · have ha : ∀ l, a l = 0 := fun l => by
      have : v (a l) ≤ aux_sym_4 v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
      rw [h0] at this
      exact (Valuation.zero_iff v).mp (le_antisymm this zero_le)
    simp [aux_sym_68, ha]
  · rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))

theorem le_of_valuation_derivation_lem_308 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (i j l : Fin 4) :
    v ((δ' (a i) - δ (a i) - φ * D (a i)) * aux_sym_68 D a j l) ≤ v 2 * (aux_sym_2 D v a * aux_sym_4 v a ^ 3) := by
  rw [Valuation.map_mul]
  have hi : v (a i) ≤ aux_sym_4 v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)
  calc v (δ' (a i) - δ (a i) - φ * D (a i)) * v (aux_sym_68 D a j l)
      ≤ (v 2 * aux_sym_4 v a) * (aux_sym_2 D v a * aux_sym_4 v a ^ 2) :=
        mul_le_mul' (le_trans (h i) (mul_le_mul_right hi _)) (le_of_valuation_derivation_lem_250 D v a j l)
    _ = v 2 * (aux_sym_2 D v a * aux_sym_4 v a ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem le_of_valuation_derivation_lem_44 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (k : Fin 4) :
    v (aux_sym_3 D δ' a k - aux_sym_3 D δ a k) ≤ v 8 * (aux_sym_2 D v a * aux_sym_4 v a ^ 3) := by
  rw [eq_of_derivation_lem_24 D δ δ' φ a k, Valuation.map_mul]
  have h_step_21241 : v 8 = v 4 * v 2 := by rw [← Valuation.map_mul]; norm_num
  rw [h_step_21241, mul_assoc (v 4)]
  refine mul_le_mul_right (α := Γ) ?_ _
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (le_of_valuation_derivation_lem_308 D v δ δ' φ a h _ _ _))
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;>
    exact le_of_valuation_derivation_lem_308 D v δ δ' φ a h _ _ _

theorem of_valuation_derivation_lem_65 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (v : Valuation F Γ) {a : Fin 4 → F} (hs : aux_sym_9970 D a) (j : Fin 4)
    (h : ∀ i, i ≠ j → v (a i) < aux_sym_4 v a) : False := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  have hN : aux_sym_4 v a = v (a k) := hk
  have hkj : k = j := by
    by_contra aux_sym_8036
    exact lt_irrefl _ (hN ▸ h k aux_sym_8036)
  subst hkj
  have hp : ∀ i, i ≠ k → v (a i ^ 8) < v (a k ^ 8) := fun i hi => by
    rw [map_pow, map_pow, ← hN]
    exact pow_lt_pow_left₀ (h i hi) zero_le (by norm_num)
  have he := hs.eq
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 3 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 2 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 1 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 0 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this

theorem lt_of_valuation_lem_81 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (hN : 0 < aux_sym_4 v a) (q : Fin 3 × Bool) (hq : aux_sym v (aux_sym_78 a ζ q) < 1) :
    v (aux_sym_78 a ζ q 0) < aux_sym_4 v a ∧ v (aux_sym_78 a ζ q 1) < aux_sym_4 v a := by
  unfold aux_sym at hq
  rw [eq_of_valuation_lem_272 v a hζ q, div_lt_one₀ hN, max_lt_iff] at hq
  exact hq

theorem eq_of_valuation_derivation_lem_307 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : aux_sym_9970 D a)
    (q q' : Fin 3 × Bool) (hq : aux_sym v (aux_sym_78 a ζ q) < 1) (hq' : aux_sym v (aux_sym_78 a ζ q') < 1) : q = q' := by
  have hz := eq_of_valuation_lem_444 v hζ
  have hN : 0 < aux_sym_4 v a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hs.ne 0)))
    (Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0))
  have h := lt_of_valuation_lem_81 v a hz hN q hq
  have h' := lt_of_valuation_lem_81 v a hz hN q' hq'
  have key := of_valuation_derivation_lem_65 v hs
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;>
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, map_mul, hz] at h h' ⊢ <;>
    obtain ⟨h0, h1⟩ := h <;> obtain ⟨h2, h3⟩ := h' <;>
    first
    | (refine (key 0 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 1 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 2 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 3 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)

theorem aux_lem_30977 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem le_of_valuation_lem_146 {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one v)))

theorem eq_of_derivation_lem_625 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * a 1 * aux_sym_68 D a 2 3 - a 0 ^ 7 * a 3 * aux_sym_68 D a 0 1 = aux_sym_246 a * aux_sym_68 D a 1 3 := by
  have := aux_lem_30977 (K := K) (F := F)
  have hD := congrArg D h
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  have hD' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h_step_21241 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_21241
    norm_num at hD
    linear_combination hD
  simp only [aux_sym_68, aux_sym_246]
  linear_combination (-(a 1) * D (a 3)) * h + (a 1 * a 3) * hD'

theorem lt_of_valuation_lem_199 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x : F)
    (hx : v (x ^ 8 - 1) < 1) : v (x - 1) < 1 := by
  by_contra hy
  rw [not_lt] at hy
  have hpos : (0 : Γ) < v (x - 1) := lt_of_lt_of_le zero_lt_one hy
  have hk : ∀ (n k : ℕ), k ≤ 7 → v ((n : F) * (x - 1) ^ k) ≤ v (x - 1) ^ 7 := by
    intro n k hk
    rw [Valuation.map_mul, map_pow]
    calc v (n : F) * v (x - 1) ^ k ≤ 1 * v (x - 1) ^ k :=
          mul_le_mul_left (le_of_valuation_lem_146 v n) _
      _ = v (x - 1) ^ k := one_mul _
      _ ≤ v (x - 1) ^ 7 := pow_le_pow_right₀ hy hk
  have hP : v ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 + (28 : ℕ) * (x - 1) ^ 5 +
      (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 + (14 : ℕ) * (x - 1) ^ 2 +
      (4 : ℕ) * (x - 1) ^ 1) ≤ v (x - 1) ^ 7 := by
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    exact hk _ _ (by norm_num)
  have he : (x - 1) ^ 8 = (x ^ 8 - 1) - 2 * ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 +
      (28 : ℕ) * (x - 1) ^ 5 + (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 +
      (14 : ℕ) * (x - 1) ^ 2 + (4 : ℕ) * (x - 1) ^ 1) := by
    push_cast; ring
  have h7 : v (x - 1) ^ 7 ≤ v (x - 1) ^ 8 := pow_le_pow_right₀ hy (by norm_num)
  have h1 : 1 ≤ v (x - 1) ^ 8 := one_le_pow₀ hy
  have hlt : v ((x - 1) ^ 8) < v (x - 1) ^ 8 := by
    rw [he]
    refine Valuation.map_sub_lt _ (lt_of_lt_of_le hx h1) ?_
    rw [Valuation.map_mul]
    calc v 2 * _ ≤ v 2 * v (x - 1) ^ 7 := mul_le_mul_right hP _
      _ < 1 * v (x - 1) ^ 7 := by
          apply mul_lt_mul_of_pos_right h2 (pow_pos hpos 7)
      _ = v (x - 1) ^ 7 := one_mul _
      _ ≤ v (x - 1) ^ 8 := h7
  rw [map_pow] at hlt
  exact lt_irrefl _ hlt

theorem eq_of_valuation_lem_301 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 v (aux_sym_648 c) = aux_sym_4 v c := by
  simpa [aux_sym_634] using eq_of_valuation_lem_278 v c 2

theorem eq_of_valuation_derivation_lem_50 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_6 D v (aux_sym_648 c) = aux_sym_6 D v c := by
  simp only [aux_sym_6, eq_of_valuation_lem_301]
  rw [max_comm]
  rfl

theorem eq_of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_2 D v (aux_sym_648 c) = aux_sym_2 D v c := by
  have h : ∀ i j, aux_sym_68 D (aux_sym_648 c) i j = aux_sym_68 D c (i + 2) (j + 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have h4 : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  simp only [aux_sym_2, eq_of_valuation_lem_301]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    rw [h]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have e : aux_sym_68 D c q.1 q.2 = aux_sym_68 D (aux_sym_648 c) (q.1 + 2) (q.2 + 2) := by rw [h, h4, h4]
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D (aux_sym_648 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem aux_eq_lem_1612 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y)
    (ho : aux_sym_9748 x = aux_sym_9748 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem eq_of_derivation_lem_286 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 := by
  have := aux_lem_30977 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply aux_eq_lem_1612 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.aux_sym_4058, e, S.const]

theorem eq_of_valuation_lem_78 {F : Type} [Field F] (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    aux_sym_4 v (aux_sym_389 s c) = aux_sym_4 v c := by
  cases s <;> simp [aux_sym_389, eq_of_valuation_lem_301]

theorem eq_of_valuation_derivation_lem_316 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    aux_sym_6 D v (aux_sym_389 s c) = aux_sym_6 D v c := by
  cases s <;> simp [aux_sym_389, eq_of_valuation_derivation_lem_50]

theorem eq_of_valuation_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    aux_sym_2 D v (aux_sym_389 s c) = aux_sym_2 D v c := by
  cases s <;> simp [aux_sym_389, eq_of_valuation_derivation_lem_4]

theorem alg_hom_exists_of_derivation_lem (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (q : Fin 3 × Bool)
    (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) (d : S.Dir) :
    ∃ s, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) ∧
      aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) =
        auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨s, hs'⟩ := ((hT K F D S a z X hz hs).2 d).2.2 q.1 ⟨q.2, hq⟩
  have h2 : S.w d 2 < 1 := by rw [eq_of_derivation_lem_286]; exact S.small
  exact ⟨s, hs', ((hC K F D (S.w d) (S.δ d) a _ h2 (S.ap d) hζ hs (q.1, s)).2 hs').2.1⟩

theorem le_of_valuation_derivation_lem_379 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) (j : Fin 4)
    (hj : v (c j) = aux_sym_4 v c) (p : F) (hp : p = aux_sym_68 D c 0 1 ∨ p = aux_sym_68 D c 2 3) (i i' : Fin 4) :
    v (p * aux_sym_68 D c i i' / c j ^ 6) * aux_sym_4 v c ^ 2 ≤ aux_sym_6 D v c * aux_sym_2 D v c := by
  by_cases h0 : aux_sym_4 v c = 0
  · rw [h0]; simp
  have hp1 : v p ≤ max (v (aux_sym_68 D c 0 1)) (v (aux_sym_68 D c 2 3)) := by
    rcases hp with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hp2 : v (aux_sym_68 D c i i') ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, i'))
  have e1 : v (p * aux_sym_68 D c i i' / c j ^ 6) * aux_sym_4 v c ^ 2 =
      v p * v (aux_sym_68 D c i i') / (aux_sym_4 v c ^ 2 * aux_sym_4 v c ^ 2) := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, hj, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  rw [e1, aux_sym_6, aux_sym_2, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul' hp1 hp2) zero_le'

theorem eq_of_derivation_lem_268 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (hc : aux_sym_9970 D c) (hem : aux_sym S.aux_sym_6643 c < 1) :
    S.aux_sym_6643 (c 3) = aux_sym_4 S.aux_sym_6643 c ∧ ∀ d, S.w d (c 3) = aux_sym_4 (S.w d) c := by
  have hn : ∀ v : Valuation F Γ,
      aux_sym_4 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => finset_eq_lem_63
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hpos : (0 : Γ) < aux_sym_4 S.aux_sym_6643 c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc3)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have aux_sym_3145 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < aux_sym_4 S.aux_sym_6643 c := (div_lt_one₀ hpos).mp hem
  have hbe : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hc.eq
  have h_step_23202 : S.aux_sym_6643 (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 S.aux_sym_6643 c ^ 8 := by
    rw [hbe]
    refine Valuation.map_sub_lt _ ?_ ?_ <;> rw [map_pow] <;>
      refine pow_lt_pow_left₀ (lt_of_le_of_lt ?_ aux_sym_3145) zero_le' (by norm_num)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hm : max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) = aux_sym_4 S.aux_sym_6643 c := by
    have e := hn S.aux_sym_6643
    rcases le_total (max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1))) (max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3))) with h | h
    · rw [e, max_eq_right h]
    · rw [e, max_eq_left h] at aux_sym_3145
      exact absurd aux_sym_3145 (lt_irrefl _)
  have h23 : S.aux_sym_6643 (c 2) = S.aux_sym_6643 (c 3) := by
    by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · have e : S.aux_sym_6643 (c 2 ^ 8 - c 3 ^ 8) = S.aux_sym_6643 (c 3) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have aux_sym_7858 : S.aux_sym_6643 (c 3) = aux_sym_4 S.aux_sym_6643 c := by rw [← hm, max_eq_right (le_of_lt h)]
      rw [e, aux_sym_7858] at h_step_23202
      exact lt_irrefl _ h_step_23202
    · have e : S.aux_sym_6643 (c 2 ^ 8 - c 3 ^ 8) = S.aux_sym_6643 (c 2) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have e2 : S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c := by rw [← hm, max_eq_left (le_of_lt h)]
      rw [e, e2] at h_step_23202
      exact lt_irrefl _ h_step_23202
  have h3 : S.aux_sym_6643 (c 3) = aux_sym_4 S.aux_sym_6643 c := by rw [← hm, h23, max_self]
  have h_step_38136 : (0 : Γ) < S.aux_sym_6643 (c 3) := (Valuation.pos_iff _).mpr hc3
  have h_step_23563 : S.aux_sym_6643 ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = (c 2 ^ 8 - c 3 ^ 8) / c 3 ^ 8 := by field_simp
    rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos h_step_38136 8), h3]
    exact h_step_23202
  have h_step_42453 := lt_of_valuation_lem_199 S.aux_sym_6643 S.small (c 2 / c 3) h_step_23563
  have hlt : S.aux_sym_6643 (c 2 - c 3) < S.aux_sym_6643 (c 3) := by
    have e : c 2 - c 3 = c 3 * (c 2 / c 3 - 1) := by field_simp
    rw [e, Valuation.map_mul]
    calc S.aux_sym_6643 (c 3) * S.aux_sym_6643 (c 2 / c 3 - 1) < S.aux_sym_6643 (c 3) * 1 :=
          mul_lt_mul_of_pos_left h_step_42453 h_step_38136
      _ = S.aux_sym_6643 (c 3) := mul_one _
  refine ⟨h3, fun d => ?_⟩
  have h_step_23490 : S.w d (c 2) = S.w d (c 3) := Valuation.map_eq_of_sub_lt _ (aux_lt_lem_159 S hlt d)
  have h0d : S.w d (c 0) < S.w d (c 3) :=
    aux_lt_lem_159 S (lt_of_le_of_lt (le_max_left _ _) (aux_sym_3145.trans_eq h3.symm)) d
  have h_step_26893 : S.w d (c 1) < S.w d (c 3) :=
    aux_lt_lem_159 S (lt_of_le_of_lt (le_max_right _ _) (aux_sym_3145.trans_eq h3.symm)) d
  rw [hn, h_step_23490, max_self, max_eq_right (max_le h0d.le h_step_26893.le)]

theorem alg_hom_le_of_derivation_lem_5 (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (q : Fin 3 × Bool)
    (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
      aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q))
    (g : F) (hg0 : S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ^ 2 =
      aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q))
    (hgd : ∀ d, S.w d g * aux_sym_4 (S.w d) (aux_sym_78 a (algebraMap K F z) q) ^ 2 ≤
      aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q))
    (hnd : ∀ d s, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) →
      ¬ aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) *
          aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) ≤
        max (finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s))) (S.aux_sym_6643 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k = aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * aux_sym_4 (S.w d) a ^ k ≤
        max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hA : ∀ v : Valuation F Γ, aux_sym_4 v a = aux_sym_4 v (aux_sym_78 a (algebraMap K F z) q) :=
    fun v => (eq_of_valuation_lem_272 v a (eq_of_valuation_lem_444 v hζ) q).symm
  refine ⟨g, 2, by norm_num, by rw [aux_sym_9403, hA, hg0], fun d => ?_⟩
  rw [hA]
  obtain ⟨s, h_step_29834, aux_sym_9899⟩ := alg_hom_exists_of_derivation_lem hC hT K F D S a z X hz hs q hq d
  have hb := hgd d
  rw [aux_sym_9899, auxDef_5415]
  split_ifs with h_step_47722
  · have hnn : aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) *
        aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) =
        aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) := by
      have e : aux_sym_78 a (algebraMap K F z) (q.1, s) = aux_sym_389 s (aux_sym_425 (algebraMap K F z) q.1 a) := rfl
      have e' : aux_sym_78 a (algebraMap K F z) q = aux_sym_389 q.2 (aux_sym_425 (algebraMap K F z) q.1 a) := rfl
      rw [e, e', eq_of_valuation_derivation_lem_316, eq_of_valuation_derivation_lem_28, eq_of_valuation_derivation_lem_316, eq_of_valuation_derivation_lem_28]
    rw [hnn]
    exact le_trans hb (le_max_left _ _)
  · exact le_trans hb (hnd d s h_step_29834 h_step_47722)

theorem le_of_derivation_lem_122 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (hc : aux_sym_9970 D c) (j : Fin 4)
    (hj0 : S.aux_sym_6643 (c j) = aux_sym_4 S.aux_sym_6643 c) (h_step_4516 : ∀ d, S.w d (c j) = aux_sym_4 (S.w d) c) :
    ∃ g : F, S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 c ^ 2 = aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c ∧
      ∀ d, S.w d g * aux_sym_4 (S.w d) c ^ 2 ≤ aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c := by
  obtain ⟨p, hp, h_step_40064⟩ : ∃ p, (p = aux_sym_68 D c 0 1 ∨ p = aux_sym_68 D c 2 3) ∧
      S.aux_sym_6643 p = max (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (S.aux_sym_6643 (aux_sym_68 D c 2 3)) := by
    rcases le_total (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (S.aux_sym_6643 (aux_sym_68 D c 2 3)) with h | h
    · exact ⟨_, Or.inr rfl, (max_eq_right h).symm⟩
    · exact ⟨_, Or.inl rfl, (max_eq_left h).symm⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
  refine ⟨p * aux_sym_68 D c r.1 r.2 / c j ^ 6, ?_,
    fun d => le_of_valuation_derivation_lem_379 D (S.w d) c j (h_step_4516 d) p hp r.1 r.2⟩
  have h0 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := by
    rw [← hj0]; exact (Valuation.ne_zero_iff _).mpr (hc.ne j)
  rw [aux_sym_6, aux_sym_2, hr, ← h_step_40064, Valuation.map_div, Valuation.map_mul, map_pow, hj0,
    div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
  simp only [mul_assoc, ← pow_add, Nat.reduceAdd]

theorem lt_of_valuation_lem_129 {F : Type} [Field F] (v : Valuation F Γ) (x : F)
    (hx : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  have h1 : v x = 1 := by
    have := Valuation.map_eq_of_sub_lt v (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  rw [← geom_sum_mul, Valuation.map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i) ≤ 1 :=
    Valuation.map_sum_le v fun i _ => by rw [map_pow, h1, one_pow]
  calc v (∑ i ∈ Finset.range n, x ^ i) * v (x - 1) ≤ 1 * v (x - 1) := mul_le_mul_left hs _
    _ < 1 := by rw [one_mul]; exact hx

theorem lt_of_valuation_lem_90 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : v (x / y - 1) < 1) : v (x - y) < v y := by
  have aux_sym_6589 : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy
  have e : x - y = y * (x / y - 1) := by field_simp
  rw [e, Valuation.map_mul]
  calc v y * v (x / y - 1) < v y * 1 := mul_lt_mul_of_pos_left h aux_sym_6589
    _ = v y := mul_one _

theorem lt_of_valuation_lem_184 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x y : F)
    (N : Γ) (hy0 : y ≠ 0) (hm : max (v x) (v y) = N) (hb : v (x ^ 8 - y ^ 8) < N ^ 8) :
    v x = N ∧ v y = N ∧ v (x / y - 1) < 1 := by
  have hxy : v x = v y := by
    by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_right h.le] at hb
      exact lt_irrefl _ hb
    · rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_left h.le] at hb
      exact lt_irrefl _ hb
  have h_step_18367 : v y = N := by rw [← hm, hxy, max_self]
  refine ⟨hxy.trans h_step_18367, h_step_18367, lt_of_valuation_lem_199 v h2 _ ?_⟩
  have aux_sym_6589 : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy0
  have e : (x / y) ^ 8 - 1 = (x ^ 8 - y ^ 8) / y ^ 8 := by field_simp
  rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos aux_sym_6589 8), h_step_18367]
  exact hb

theorem lt_of_valuation_lem_198 {F : Type} [Field F] (v : Valuation F Γ) (x y u P : F) (N m : Γ)
    (hx : v x = N) (hy : v y = N) (hy0 : y ≠ 0) (hP : v P ≤ m) (hm : 0 < m) (hN : 0 < N)
    (hq : v (u / y - 1) < 1) : v (x * P * (u ^ 7 - y ^ 7)) < m * N ^ 8 := by
  have e : u ^ 7 - y ^ 7 = y ^ 7 * ((u / y) ^ 7 - 1) := by field_simp
  have hr := lt_of_valuation_lem_129 v _ hq 7
  rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hx, hy]
  calc N * v P * (N ^ 7 * v ((u / y) ^ 7 - 1)) ≤ N * m * (N ^ 7 * v ((u / y) ^ 7 - 1)) :=
        mul_le_mul_left (mul_le_mul_right hP N) _
    _ < N * m * (N ^ 7 * 1) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hr (pow_pos hN 7)) (mul_pos hN hm)
    _ = m * N ^ 8 := by rw [mul_one, mul_comm N m, mul_assoc, ← pow_succ']

theorem lt_of_valuation_derivation_lem_38 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hem : aux_sym w c = 1)
    (hE : 0 < aux_sym_2 D w c) (h2 : 0 < w 2)
    (hX : aux_sym_2658 D w δ c ≤ X ^ 2) (h_step_34892 : w 2 * X < aux_sym_6 D w c * aux_sym_2 D w c)
    (h_step_47722 : aux_sym_2658 D w δ c ≤ (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2) :
    aux_sym_5 w c * aux_sym_2 D w c < aux_sym_6 D w c := by
  have hpos : aux_sym_7 D w c ≤ aux_sym_2658 D w δ c := by
    unfold aux_sym_2658; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [hem, one_mul] at h_step_47722
  simp only [aux_sym_7, hem, one_pow, one_mul, mul_one] at hpos
  rcases le_or_gt (aux_sym_5 w c) (w 4) with hb | hb
  · have h_step_31637 : 0 < w 4 := by rw [h4]; exact pow_pos h2 2
    rw [max_eq_right hb, div_le_iff₀ h_step_31637] at hpos
    have h1 : aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 < (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 := by
      calc aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 ≤ aux_sym_2658 D w δ c * w 4 := hpos
        _ ≤ X ^ 2 * w 4 := mul_le_mul_left hX _
        _ = (w 2 * X) ^ 2 := by   rw [h4, mul_pow, mul_comm]
        _ < (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 := pow_lt_pow_left₀ h_step_34892 zero_le' (by norm_num)
    have e1 : aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 = (aux_sym_5 w c * aux_sym_2 D w c) ^ 2 * aux_sym_2 D w c ^ 2 := by
      rw [mul_pow, mul_assoc,     ← pow_add, mul_comm]
    rw [e1, mul_pow (aux_sym_6 D w c)] at h1
    exact lt_of_pow_lt_pow_left₀  2 zero_le' (lt_of_mul_lt_mul_right h1 zero_le')
  · exfalso
    have aux_sym_989 : 0 < aux_sym_5 w c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ aux_sym_989] at hpos
    have : aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 < aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 := by
      calc aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 ≤ aux_sym_2658 D w δ c * aux_sym_5 w c := hpos
        _ ≤ (w 2 * aux_sym_2 D w c ^ 2) ^ 2 * aux_sym_5 w c := mul_le_mul_left h_step_47722 _
        _ = w 4 * aux_sym_2 D w c ^ 4 * aux_sym_5 w c := by rw [mul_pow, h4, ← pow_mul]
        _ < aux_sym_5 w c * aux_sym_2 D w c ^ 4 * aux_sym_5 w c := by
            refine mul_lt_mul_of_pos_right ?_ aux_sym_989
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 := by rw [mul_comm (aux_sym_5 w c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this

theorem le_of_derivation_lem_51 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (hc : aux_sym_9970 D c)
    (hem : aux_sym S.aux_sym_6643 c = 1) (h_step_7172 : aux_sym S.aux_sym_6643 (aux_sym_648 c) = 1) (hnb : aux_sym_5 S.aux_sym_6643 c < 1)
    (hlt : aux_sym_5 S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c < aux_sym_6 D S.aux_sym_6643 c) :
    ∃ g : F, S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 c ^ 2 = aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c ∧
      ∀ d, S.w d g * aux_sym_4 (S.w d) c ^ 2 ≤ aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c := by
  obtain ⟨N, hN⟩ : ∃ N, aux_sym_4 S.aux_sym_6643 c = N := ⟨_, rfl⟩
  have hn : ∀ v : Valuation F Γ,
      aux_sym_4 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => finset_eq_lem_63
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have aux_sym_6804 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_step_16365 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm aux_sym_6804)
  rw [aux_sym, hN] at hem
  rw [aux_sym, eq_of_valuation_lem_301, hN] at h_step_7172
  have e0 : aux_sym_648 c 0 = c 2 := rfl
  have e1 : aux_sym_648 c 1 = c 3 := rfl
  rw [e0, e1] at h_step_7172
  rw [aux_sym_5, hN] at hnb
  have h_step_51421 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = N := (div_eq_one_iff_eq aux_sym_6804).mp hem
  have h_step_38127 : max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) = N := (div_eq_one_iff_eq aux_sym_6804).mp h_step_7172
  have hbe : S.aux_sym_6643 (aux_sym_246 c) < N ^ 8 := (div_lt_one₀ (pow_pos h_step_16365 8)).mp hnb
  have h_step_41068 : c 2 ^ 8 - c 3 ^ 8 = aux_sym_246 c := by
    simp only [aux_sym_246]; linear_combination (-1 : F) * hc.eq
  obtain ⟨-, h_step_23923, h_step_31063⟩ := lt_of_valuation_lem_184 S.aux_sym_6643 S.small (c 0) (c 1) N hc1 h_step_51421 hbe
  obtain ⟨-, h_step_5069, h_step_3050⟩ :=
    lt_of_valuation_lem_184 S.aux_sym_6643 S.small (c 2) (c 3) N hc3 h_step_38127 (by rw [h_step_41068]; exact hbe)
  have h_step_16741 : 0 < S.aux_sym_6643 (aux_sym_68 D c 0 1) := (Valuation.pos_iff _).mpr (hc.aux_sym_8187 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
  have hsup : ∀ i j, S.aux_sym_6643 (aux_sym_68 D c i j) ≤ S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hP : 0 < S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) := lt_of_lt_of_le h_step_16741 (hsup 0 1)
  obtain ⟨m, h_step_20199⟩ : ∃ m, max (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (S.aux_sym_6643 (aux_sym_68 D c 2 3)) = m := ⟨_, rfl⟩
  have h_step_21668 : S.aux_sym_6643 (aux_sym_68 D c 0 1) ≤ m := h_step_20199 ▸ le_max_left _ _
  have h_step_37394 : S.aux_sym_6643 (aux_sym_68 D c 2 3) ≤ m := h_step_20199 ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le h_step_16741 h_step_21668
  have h_step_2030 : S.aux_sym_6643 (aux_sym_246 c) * S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) < m * N ^ 8 := by
    rw [aux_sym_5, aux_sym_2, aux_sym_6, hN, hr, h_step_20199, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos h_step_16365 8)
      (pow_pos h_step_16365 2)) (pow_pos h_step_16365 2), ← mul_assoc] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le'
  have t1 : S.aux_sym_6643 (aux_sym_246 c * aux_sym_68 D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) h_step_2030
  have t2 := lt_of_valuation_lem_198 S.aux_sym_6643 (c 1) (c 3) (c 2) (aux_sym_68 D c 2 3) N m h_step_23923 h_step_5069 hc3 h_step_37394 hm h_step_16365 h_step_3050
  have aux_sym_9222 := lt_of_valuation_lem_198 S.aux_sym_6643 (c 3) (c 1) (c 0) (aux_sym_68 D c 0 1) N m h_step_5069 h_step_23923 hc1 h_step_21668 hm h_step_16365 h_step_31063
  have aux_sym_8526 : c 1 * c 3 * (c 3 ^ 6 * aux_sym_68 D c 2 3 - c 1 ^ 6 * aux_sym_68 D c 0 1) =
      aux_sym_246 c * aux_sym_68 D c 1 3 - c 1 * aux_sym_68 D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * aux_sym_68 D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination eq_of_derivation_lem_625 D c hc.eq
  have hdiff : S.aux_sym_6643 (c 3 ^ 6 * aux_sym_68 D c 2 3 - c 1 ^ 6 * aux_sym_68 D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.aux_sym_6643 (Valuation.map_sub_lt S.aux_sym_6643 t1 t2) aux_sym_9222
    rw [← aux_sym_8526, Valuation.map_mul, Valuation.map_mul, h_step_23923, h_step_5069] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have aux_sym_6589 : S.aux_sym_6643 (aux_sym_68 D c 0 1) = m ∧ S.aux_sym_6643 (aux_sym_68 D c 2 3) = m := by
    rcases lt_trichotomy (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (S.aux_sym_6643 (aux_sym_68 D c 2 3)) with h | h | h
    · exfalso
      have h_step_41393 : S.aux_sym_6643 (aux_sym_68 D c 2 3) = m := by rw [← h_step_20199, max_eq_right h.le]
      have h_step_28252 : S.aux_sym_6643 (c 1 ^ 6 * aux_sym_68 D c 0 1) < S.aux_sym_6643 (c 3 ^ 6 * aux_sym_68 D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_step_23923, h_step_5069]
        exact mul_lt_mul_of_pos_left h (pow_pos h_step_16365 6)
      rw [Valuation.map_sub_eq_of_lt_left _ h_step_28252, Valuation.map_mul, map_pow, h_step_5069, h_step_41393,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have h_step_54988 : max (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (S.aux_sym_6643 (aux_sym_68 D c 2 3)) = S.aux_sym_6643 (aux_sym_68 D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← h_step_20199, h_step_54988], by rw [← h, ← h_step_20199, h_step_54988]⟩
    · exfalso
      have h_step_50975 : S.aux_sym_6643 (aux_sym_68 D c 0 1) = m := by rw [← h_step_20199, max_eq_left h.le]
      have h_step_28252 : S.aux_sym_6643 (c 3 ^ 6 * aux_sym_68 D c 2 3) < S.aux_sym_6643 (c 1 ^ 6 * aux_sym_68 D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_step_23923, h_step_5069]
        exact mul_lt_mul_of_pos_left h (pow_pos h_step_16365 6)
      rw [Valuation.map_sub_eq_of_lt_right _ h_step_28252, Valuation.map_mul, map_pow, h_step_23923, h_step_50975,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hg : S.aux_sym_6643 (aux_sym_68 D c 0 1 * aux_sym_68 D c r.1 r.2 / c 3 ^ 6) =
      m * S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) / N ^ 6 := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, h_step_5069, aux_sym_6589.1]
  have hgg : S.aux_sym_6643 (aux_sym_68 D c 0 1 * aux_sym_68 D c r.1 r.2 / c 3 ^ 6 - aux_sym_68 D c 2 3 * aux_sym_68 D c r.1 r.2 / c 1 ^ 6)
      < S.aux_sym_6643 (aux_sym_68 D c 0 1 * aux_sym_68 D c r.1 r.2 / c 3 ^ 6) := by
    have e : aux_sym_68 D c 0 1 * aux_sym_68 D c r.1 r.2 / c 3 ^ 6 - aux_sym_68 D c 2 3 * aux_sym_68 D c r.1 r.2 / c 1 ^ 6 =
        aux_sym_68 D c r.1 r.2 * (c 1 ^ 6 * aux_sym_68 D c 0 1 - c 3 ^ 6 * aux_sym_68 D c 2 3) / (c 1 ^ 6 * c 3 ^ 6) := by
      field_simp
    rw [hg, e, Valuation.map_div, Valuation.map_mul, Valuation.map_sub_swap, Valuation.map_mul,
      map_pow, map_pow, h_step_23923, h_step_5069,
      div_lt_div_iff₀ (mul_pos (pow_pos h_step_16365 6) (pow_pos h_step_16365 6)) (pow_pos h_step_16365 6)]
    calc S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) * S.aux_sym_6643 (c 3 ^ 6 * aux_sym_68 D c 2 3 - c 1 ^ 6 * aux_sym_68 D c 0 1) * N ^ 6
        < S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) * (m * N ^ 6) * N ^ 6 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiff hP) (pow_pos h_step_16365 6)
      _ = m * S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) * (N ^ 6 * N ^ 6) := by ac_rfl
  refine ⟨aux_sym_68 D c 0 1 * aux_sym_68 D c r.1 r.2 / c 3 ^ 6, ?_, fun d => ?_⟩
  · rw [hg, aux_sym_6, aux_sym_2, hN, hr, h_step_20199, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ aux_sym_6804) (mul_ne_zero (pow_ne_zero _ aux_sym_6804) (pow_ne_zero _ aux_sym_6804))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  · have h_step_38473 : S.w d (c 0) = S.w d (c 1) :=
      Valuation.map_eq_of_sub_lt _ (aux_lt_lem_159 S (lt_of_valuation_lem_90 S.aux_sym_6643 _ _ hc1 h_step_31063) d)
    have h_step_17125 : S.w d (c 2) = S.w d (c 3) :=
      Valuation.map_eq_of_sub_lt _ (aux_lt_lem_159 S (lt_of_valuation_lem_90 S.aux_sym_6643 _ _ hc3 h_step_3050) d)
    have hnd : aux_sym_4 (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
      rw [hn, h_step_38473, h_step_17125, max_self, max_self]
    rcases le_total (S.w d (c 1)) (S.w d (c 3)) with h | h
    · have hj : S.w d (c 3) = aux_sym_4 (S.w d) c := by rw [hnd, max_eq_right h]
      exact le_of_valuation_derivation_lem_379 D (S.w d) c 3 hj _ (Or.inl         rfl) r.1 r.2
    · have hj : S.w d (c 1) = aux_sym_4 (S.w d) c := by rw [hnd, max_eq_left h]
      have hb := le_of_valuation_derivation_lem_379 D (S.w d) c 1 hj              _ (Or.inr rfl) r.1 r.2
      have he : S.w d (aux_sym_68 D c 2 3 * aux_sym_68 D c r.1 r.2 / c 1 ^ 6) =
          S.w d (aux_sym_68 D c 0 1 * aux_sym_68 D c r.1 r.2 / c 3 ^ 6) :=
        Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact aux_lt_lem_159 S hgg d)
      rw [← he]
      exact hb

theorem alg_hom_le_of_derivation_lem_11 (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hB : AuxNs203 S a (algebraMap K F z) X)
    (h_step_34892 : S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) *
        aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
      aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q))
    (hnd : ∀ d s, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) →
      ¬ aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) *
          aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) ≤
        max (finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s))) (S.aux_sym_6643 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k = aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * aux_sym_4 (S.w d) a ^ k ≤
        max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_4739 := hC K F D S.aux_sym_6643 S.δ0 a _ S.small S.aux_sym_1668 hζ hs q
  have aux_sym_9897 : aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) q) := h_step_4739.1
  have aux_sym_4336 : ∃ g : F, S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ^ 2 =
      aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ∧
      ∀ d, S.w d g * aux_sym_4 (S.w d) (aux_sym_78 a (algebraMap K F z) q) ^ 2 ≤
        aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) := by
    by_cases hem : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1
    · obtain ⟨h3, h_step_56180⟩ := eq_of_derivation_lem_268 S _ aux_sym_9897 hem
      exact le_of_derivation_lem_122 S _ aux_sym_9897 3 h3 h_step_56180
    · have hq' := hq
      rw [aux_sym_644, if_neg hem] at hq'
      obtain ⟨h_step_30052, hnb, -, -⟩ := hq'
      have aux_sym_1930 : 0 < aux_sym_4 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) := by
        rw [aux_sym_4, finset_eq_lem_63]
        exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (aux_sym_9897.ne 0))
          (le_trans (le_max_left _ _) (le_max_left _ _))
      have h_step_15944 : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) = 1 := by
        refine le_antisymm ?_ (not_lt.mp hem)
        rw [aux_sym, div_le_one₀ aux_sym_1930, aux_sym_4, finset_eq_lem_63]
        exact le_max_left _ _
      have hE : 0 < aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) := by
        rw [aux_sym_2]
        refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (aux_sym_9897.aux_sym_8187 0 1 (by decide)))
          (Finset.le_sup (f := fun p : Fin 4 × Fin 4 =>
            S.aux_sym_6643 (aux_sym_68 D (aux_sym_78 a (algebraMap K F z) q) p.1 p.2)) (Finset.mem_univ (0, 1))))
          (pow_pos aux_sym_1930 2)
      have h2 : (0 : Γ) < S.aux_sym_6643 2 := by
        have := aux_lem_30977 (K := K) (F := F)
        exact (Valuation.pos_iff _).mpr two_ne_zero
      have hX : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤ X ^ 2 := by
        rw [← (h_step_4739.2 hq).1]
        exact hB.2.2.1
      have hlt := lt_of_valuation_derivation_lem_38 D S.aux_sym_6643 S.δ0 _ X h_step_15944 hE h2 hX (aux_sym_9403 ▸ h_step_34892) h_step_47722
      exact le_of_derivation_lem_51 S _ aux_sym_9897 h_step_15944 h_step_30052 hnb hlt
  obtain ⟨g, hg0, hgd⟩ := aux_sym_4336
  exact alg_hom_le_of_derivation_lem_5 hC hT K F D S a z X hz hs q hq aux_sym_9403 g hg0 hgd hnd

namespace IntermediateFieldValuationNs32

theorem aux_eq_lem_7068 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem aux_eq_lem_5614 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem aux_eq_lem_15843 {x : Γ} (hx : x ≠ 0) : aux_sym_6360 x⁻¹ = -aux_sym_6360 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem aux_eq_lem_9829 {x : Γ} (hx : x ≠ 0) : aux_sym_9748 x⁻¹ = -aux_sym_9748 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem aux_eq_lem_5344 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [aux_sym_6360]
    rfl
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_7068 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem aux_le_lem_6092 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem aux_eq_zero_lem_2022 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [aux_sym_9748]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [aux_sym_9748]
  rw [aux_eq_lem_5614 h0 h1, hx, hy, add_zero]

theorem aux_eq_zero_lem_1851 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine aux_eq_zero_lem_2022 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [aux_sym_9748]
  rw [aux_eq_lem_9829 h1, hy, neg_zero]

theorem aux_eq_zero_lem_1649 {x : Γ} (hx : aux_sym_9748 x = 0) (n : ℕ) : aux_sym_9748 (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [aux_sym_9748]
    rfl
  | succ n ih => rw [pow_succ]; exact aux_eq_zero_lem_2022 ih hx

theorem aux_eq_zero_lem_2016 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem eq_zero_of_finset_lem_9 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, aux_sym_9748 (f i) = 0) : aux_sym_9748 (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show aux_sym_9748 ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [aux_sym_9748]
  | insert b s hb ih => rw [Finset.sup_insert]; exact aux_eq_zero_lem_2016 (h b) ih

theorem aux_iff_lem_174 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : (y = 0 ↔ y' = 0) ∧ aux_sym_6360 y = aux_sym_6360 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ aux_sym_6360 (x * y) = aux_sym_6360 (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, zero_mul, zero_mul]
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, mul_zero, mul_zero]
  rw [aux_eq_lem_7068 h0 h1,
    aux_eq_lem_7068 (fun h => h0 (hx.1.mpr h)) (fun h => h1 (hy.1.mpr h)), hx.2, hy.2]

theorem aux_iff_lem_206 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : (y = 0 ↔ y' = 0) ∧ aux_sym_6360 y = aux_sym_6360 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ aux_sym_6360 (x / y) = aux_sym_6360 (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine aux_iff_lem_174 hx ⟨by simp only [inv_eq_zero, hy.1], ?_⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, inv_zero]
  rw [aux_eq_lem_15843 h1, aux_eq_lem_15843 (fun h => h1 (hy.1.mpr h)), hy.2]

theorem aux_iff_lem_1194 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ aux_sym_6360 (x ^ n) = aux_sym_6360 (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact aux_iff_lem_174 ih hx

theorem aux_iff_lem_1860 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : (y = 0 ↔ y' = 0) ∧ aux_sym_6360 y = aux_sym_6360 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ aux_sym_6360 (max x y) = aux_sym_6360 (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, max_eq_right zero_le', max_eq_right zero_le']; exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, max_eq_left zero_le', max_eq_left zero_le']; exact hx
  have h_step_51736 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_step_48525 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  have hm : max x y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left _ _))
  have hm' : max x' y' ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_step_51736) (le_max_left _ _))
  refine ⟨⟨fun h => absurd h hm, fun h => absurd h hm'⟩, ?_⟩
  have key : ∀ {u v u' v' : Γ}, u ≠ 0 → v ≠ 0 → u' ≠ 0 → v' ≠ 0 → aux_sym_6360 u = aux_sym_6360 u' → aux_sym_6360 v = aux_sym_6360 v' →
      u ≤ v → aux_sym_6360 (max u v) = aux_sym_6360 (max u' v') := by
    intro u v u' v' hu aux_sym_6589 hu' hv' e1 e2 huv
    rw [max_eq_right huv]
    rcases le_total u' v' with h | h
    · rw [max_eq_right h, e2]
    · rw [max_eq_left h]
      have a1 := aux_le_lem_6092 hu huv
      have a2 := aux_le_lem_6092 hv' h
      linarith
  rcases le_total x y with h | h
  · exact key h0 h1 h_step_51736 h_step_48525 hx.2 hy.2 h
  · rw [max_comm x, max_comm x']
    exact key h1 h0 h_step_48525 h_step_51736 hy.2 hx.2 h

theorem iff_of_finset_lem_25 {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ aux_sym_6360 (f i) = aux_sym_6360 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ aux_sym_6360 (s.sup f) = aux_sym_6360 (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert b s hb ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact aux_iff_lem_1860 (h b) ih

theorem iff_of_valuation_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v v' : Valuation F Γ) (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = aux_sym_6360 (v' g))
    (c : Fin 4 → F) :
    (v 2 * (aux_sym v c * aux_sym_2 D v c) ^ 2 = 0 ↔ v' 2 * (aux_sym v' c * aux_sym_2 D v' c) ^ 2 = 0) ∧
      aux_sym_6360 (v 2 * (aux_sym v c * aux_sym_2 D v c) ^ 2) = aux_sym_6360 (v' 2 * (aux_sym v' c * aux_sym_2 D v' c) ^ 2) := by
  have hs : ∀ g, (v g = 0 ↔ v' g = 0) ∧ aux_sym_6360 (v g) = aux_sym_6360 (v' g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], aux_sym_6589 g⟩
  have hn : (aux_sym_4 v c = 0 ↔ aux_sym_4 v' c = 0) ∧ aux_sym_6360 (aux_sym_4 v c) = aux_sym_6360 (aux_sym_4 v' c) := by
    unfold aux_sym_4; exact iff_of_finset_lem_25 _ _ _ fun i => hs (c i)
  have he : (aux_sym v c = 0 ↔ aux_sym v' c = 0) ∧ aux_sym_6360 (aux_sym v c) = aux_sym_6360 (aux_sym v' c) := by
    unfold aux_sym; exact aux_iff_lem_206 (aux_iff_lem_1860 (hs _) (hs _)) hn
  have hp : (aux_sym_2 D v c = 0 ↔ aux_sym_2 D v' c = 0) ∧ aux_sym_6360 (aux_sym_2 D v c) = aux_sym_6360 (aux_sym_2 D v' c) := by
    unfold aux_sym_2
    exact aux_iff_lem_206 (iff_of_finset_lem_25 _ _ _ fun q => hs _)
      (aux_iff_lem_1194 hn 2)
  exact aux_iff_lem_174 (hs 2) (aux_iff_lem_1194 (aux_iff_lem_174 he hp) 2)

theorem eq_zero_of_valuation_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (aux_sym_6589 : ∀ g, aux_sym_9748 (v g) = 0) (c : Fin 4 → F) :
    aux_sym_9748 (v 2 * (aux_sym v c * aux_sym_2 D v c) ^ 2) = 0 := by
  have hn : aux_sym_9748 (aux_sym_4 v c) = 0 := by unfold aux_sym_4; exact eq_zero_of_finset_lem_9 _ _ fun i => aux_sym_6589 (c i)
  have he : aux_sym_9748 (aux_sym v c) = 0 := by
    unfold aux_sym; exact aux_eq_zero_lem_1851 (aux_eq_zero_lem_2016 (aux_sym_6589 _) (aux_sym_6589 _)) hn
  have hp : aux_sym_9748 (aux_sym_2 D v c) = 0 := by
    unfold aux_sym_2
    exact aux_eq_zero_lem_1851 (eq_zero_of_finset_lem_9 _ _ fun q => aux_sym_6589 _)
      (aux_eq_zero_lem_1649 hn 2)
  exact aux_eq_zero_lem_2022 (aux_sym_6589 2) (aux_eq_zero_lem_1649 (aux_eq_zero_lem_2022 he hp) 2)

theorem aux_eq_lem_14938 {F : Type} (c : Fin 4 → F) : aux_sym_648 (aux_sym_648 c) = c := by
  funext i; fin_cases i <;> rfl

theorem aux_eq_lem_9495 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) (hs : s ≠ q.2) : aux_sym_78 a ζ (q.1, s) = aux_sym_648 (aux_sym_78 a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases t <;> cases s <;> simp at hs
  · rfl
  · show aux_sym_425 ζ i a = aux_sym_648 (aux_sym_648 (aux_sym_425 ζ i a))
    rw [aux_eq_lem_14938]

theorem eq_of_derivation_lem_44 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (aux_sym_9897 : aux_sym_9970 D (aux_sym_78 a ζ q)) (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ q)) (d : S.Dir) (s : Bool)
    (h_step_29834 : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a ζ (q.1, s))) :
    aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (q.1, s)) = aux_sym S.aux_sym_6643 (aux_sym_78 a ζ q) := by
  by_cases hs : s = q.2
  · subst hs; rfl
  rw [aux_eq_lem_9495 a ζ q s hs] at h_step_29834 ⊢
  set c := aux_sym_78 a ζ q with h_step_47321
  have hn : ∀ v : Valuation F Γ,
      aux_sym_4 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => finset_eq_lem_63
  by_cases hem : aux_sym S.aux_sym_6643 c < 1
  · exfalso
    obtain ⟨h3, h_step_56180⟩ := eq_of_derivation_lem_268 S c aux_sym_9897 hem
    have h_step_38136 : (0 : Γ) < S.aux_sym_6643 (c 3) := (Valuation.pos_iff _).mpr (aux_sym_9897.ne 3)
    have aux_sym_3145 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < S.aux_sym_6643 (c 3) := by
      rw [h3]; exact (div_lt_one₀ (h3 ▸ h_step_38136)).mp hem
    have aux_sym_6653 := aux_lt_lem_159 S (lt_of_le_of_lt (le_max_left _ _) aux_sym_3145) d
    have aux_sym_1538 := aux_lt_lem_159 S (lt_of_le_of_lt (le_max_right _ _) aux_sym_3145) d
    have hpd : (0 : Γ) < aux_sym_4 (S.w d) c := by
      rw [← h_step_56180 d]; exact (Valuation.pos_iff _).mpr (aux_sym_9897.ne 3)
    have h_step_27537 : aux_sym (S.w d) (aux_sym_648 c) = 1 := by
      rw [aux_sym, eq_of_valuation_lem_301]
      show max (S.w d (c 2)) (S.w d (c 3)) / aux_sym_4 (S.w d) c = 1
      rw [h_step_56180 d, max_eq_right (by rw [hn]; exact le_trans (le_max_left _ _) (le_max_right _ _)),
        div_self (ne_of_gt hpd)]
    rw [aux_sym_644, if_neg (by rw [h_step_27537]; exact lt_irrefl 1), aux_eq_lem_14938] at h_step_29834
    have hlt : aux_sym (S.w d) c < 1 := by
      rw [aux_sym, div_lt_one₀ hpd, ← h_step_56180 d]
      exact max_lt aux_sym_6653 aux_sym_1538
    exact absurd h_step_29834.1 (ne_of_lt hlt)
  · have hq' := hq
    rw [aux_sym_644, if_neg hem] at hq'
    have aux_sym_1930 : 0 < aux_sym_4 S.aux_sym_6643 c := by
      rw [hn]
      exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (aux_sym_9897.ne 0))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have h_step_15944 : aux_sym S.aux_sym_6643 c = 1 := by
      refine le_antisymm ?_ (not_lt.mp hem)
      rw [aux_sym, div_le_one₀ aux_sym_1930, hn]
      exact le_max_left _ _
    rw [hq'.1, h_step_15944]

theorem alg_hom_le_of_derivation_lem_20 (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hB : AuxNs203 S a (algebraMap K F z) X) (q : Fin 3 × Bool)
    (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) (d : S.Dir) (s : Bool)
    (h_step_29834 : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s)))
    (hnd : ¬ aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) ≤
      (S.w d 2 * (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) *
        aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2) :
    S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2
      ≤ X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_38452 : S.w d 2 < 1 := by rw [eq_of_derivation_lem_286]; exact S.small
  have aux_sym_9176 := hC K F D S.aux_sym_6643 S.δ0 a _ S.small S.aux_sym_1668 hζ hs q
  have aux_sym_9897 : aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) q) := aux_sym_9176.1
  have hx0 := (aux_sym_9176.2 hq).1
  have hxd := ((hC K F D (S.w d) (S.δ d) a _ h_step_38452 (S.ap d) hζ hs (q.1, s)).2 h_step_29834).1
  obtain ⟨h_step_10306, hT'⟩ := hT K F D S a z X hz hs
  obtain ⟨h_step_20439, hlg, -⟩ := hT' d
  obtain ⟨h_step_54353, h_step_36992, hB0, -⟩ := hB
  have hem := eq_of_derivation_lem_44 S a _ q aux_sym_9897 hq d s h_step_29834
  have hep : aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (q.1, s)) =
      aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) := by
    have e : aux_sym_78 a (algebraMap K F z) (q.1, s) = aux_sym_389 s (aux_sym_425 (algebraMap K F z) q.1 a) := rfl
    have e' : aux_sym_78 a (algebraMap K F z) q = aux_sym_389 q.2 (aux_sym_425 (algebraMap K F z) q.1 a) := rfl
    rw [e, e', eq_of_valuation_derivation_lem_28, eq_of_valuation_derivation_lem_28]
  have h_step_46083 := iff_of_valuation_derivation_lem_11 D (S.w d) S.aux_sym_6643 (S.size d)
    (aux_sym_78 a (algebraMap K F z) (q.1, s))
  rw [hem, hep] at h_step_46083
  have aux_sym_1338 := eq_zero_of_valuation_derivation_lem_11 D S.aux_sym_6643 S.aux_sym_4058 (aux_sym_78 a (algebraMap K F z) q)
  by_cases aux_sym_989 : S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) *
      aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2 = 0
  · rw [aux_sym_989]; exact zero_le'
  have aux_sym_7917 := fun h => aux_sym_989 (h_step_46083.1.mp h)
  have h1 := aux_le_lem_6092 (pow_ne_zero 2 aux_sym_7917) (le_of_lt (not_le.mp hnd))
  rw [← hxd, hlg, aux_eq_lem_5344 aux_sym_7917, h_step_46083.2] at h1
  have h3 := aux_le_lem_6092 h_step_10306 hB0
  rw [aux_eq_lem_5344 h_step_54353] at h3
  have hle : aux_sym_6360 (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) *
      aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ≤ aux_sym_6360 X := by
    push_cast at h1 h3; linarith
  rcases lt_or_eq_of_le hle with h | h
  · exact le_of_lt (aux_lt_lem_1332 h_step_54353 h aux_sym_989)
  · exact le_of_eq (aux_eq_lem_1612 aux_sym_989 h_step_54353 h (by rw [aux_sym_1338, h_step_36992]))

theorem le_of_valuation_lem_242 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 v δ) (x y : F) :
    v (δ (x * y) - x * δ y - y * δ x) ≤ v 2 * (v x * v y) := by
  have h := hap.mul x y
  simp only [Nat.cast_ofNat] at h
  exact h

theorem le_of_valuation_lem_279 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 v δ) (x : F) (n : ℕ) :
    v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) ≤ v 2 * v x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := le_of_valuation_lem_242 v δ hap (x ^ (n + 1)) x
    have he : δ (x ^ (n + 1 + 1)) - ((n + 1 + 1 : ℕ) : F) * x ^ (n + 1) * δ x =
        (δ (x ^ (n + 1) * x) - x ^ (n + 1) * δ x - x * δ (x ^ (n + 1))) +
        x * (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, ← pow_succ]
    · rw [Valuation.map_mul]
      calc v x * v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x)
          ≤ v x * (v 2 * v x ^ (n + 1)) := mul_le_mul_right ih _
        _ = v 2 * v x ^ (n + 1 + 1) := by rw [pow_succ _ (n + 1)]; ac_rfl

theorem eq_zero_of_valuation_lem_34 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 v δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff v).mp (le_antisymm h zero_le)

theorem aux_lem_914 {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A h g dA aux_sym_1602 dg aux_sym_3501 aux_sym_10768 sh sg aux_sym_10903 : F) (hA : A ≠ 0) (hh : h ≠ 0)
    (aux_sym_4448 : dg = 8 * A ^ 7 * dA) (hdx : aux_sym_3501 = h ^ 8 * dg + g * (8 * h ^ 7 * aux_sym_1602)) :
    4 * A ^ 8 * ((aux_sym_10768 * aux_sym_1602 - sh * dA) / (A * h)) =
      (aux_sym_10903 * aux_sym_1602 - sh * aux_sym_3501) / (2 * h ^ 9) -
        (aux_sym_10903 - 8 * h ^ 7 * g * sh - h ^ 8 * sg) / (2 * h ^ 8) * (aux_sym_1602 / h) -
        (sg / 2 - 4 * A ^ 7 * aux_sym_10768) * (aux_sym_1602 / h) := by
  subst hdx aux_sym_4448
  field_simp
  ring

theorem of_valuation_derivation_lem_69 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 v δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hh : h ≠ 0) :
    g * symbol D δ (h ^ 8 * g) h / 2 =
      (δ (h ^ 8 * g) * D h - δ h * D (h ^ 8 * g)) / (2 * h ^ 9) := by
  by_cases hg : g = 0
  · subst hg
    simp [eq_zero_of_valuation_lem_34 v δ hap]
  · unfold symbol
    field_simp

theorem le_of_valuation_lem_417 {F : Type} [Field F] (v : Valuation F Γ) (A : F)
    (hg : v (A ^ 8 - 1) ≤ v 2 * v 2) : v (A ^ 4 - 1) ≤ v 2 := by
  by_contra hu
  rw [not_le] at hu
  have hpos : (0 : Γ) < v (A ^ 4 - 1) := lt_of_le_of_lt zero_le hu
  have hsum : v ((A ^ 4 - 1) + 2) = v (A ^ 4 - 1) := Valuation.map_add_eq_of_lt_left _ hu
  have he : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  rw [he, Valuation.map_mul, hsum] at hg
  have hlt : v 2 * v 2 < v (A ^ 4 - 1) * v (A ^ 4 - 1) :=
    calc v 2 * v 2 ≤ v 2 * v (A ^ 4 - 1) := mul_le_mul_right hu.le _
      _ < v (A ^ 4 - 1) * v (A ^ 4 - 1) := mul_lt_mul_of_pos_right hu hpos
  exact absurd hg (not_le.mpr hlt)

theorem le_of_valuation_derivation_lem_349 (hR : AuxNs297) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : aux_sym_49 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (aux_sym_3145 : v (c 0) = v (c 1))
    (hbe : v (aux_sym_246 c) ≤ v 4 * v (c 1) ^ 8) (hl : lam D c ≠ 0) :
    v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      max (v (aux_sym_2142 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c))) (v 2 * v (lam D c)) := by
  have hcz := aux_lem_30977 (K := K) (F := F)
  have h_step_15702 : (2 : F) ≠ 0 := two_ne_zero
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hv1 : v (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have h4 : v (4 : F) = v 2 * v 2 := by rw [← Valuation.map_mul]; norm_num
  have h_step_11716 : v 2 * v 2 ≤ v (2 : F) :=
    calc v 2 * v 2 ≤ 1 * v 2 := mul_le_mul_left h2.le _
      _ = v 2 := one_mul _
  have h42 : v (4 : F) ≤ v 2 := h4 ▸ h_step_11716
  have h_step_22870 : v (4 : F) < 1 := lt_of_le_of_lt h42 h2
  set A := c 0 / c 1 with hA
  set h := c 1 / c 3 with hh
  obtain ⟨g, hg⟩ : ∃ g : F, g = A ^ 8 - 1 := ⟨_, rfl⟩
  have h_step_37854 : A ≠ 0 := div_ne_zero hc0 hc1
  have aux_sym_8602 : h ≠ 0 := div_ne_zero hc1 hc3
  have h_step_3190 : v A = 1 := by rw [hA, map_div₀, aux_sym_3145, div_self hv1]
  have h_step_9451 : aux_sym_246 c = c 1 ^ 8 * g := by
    rw [aux_sym_246, hg, hA]
    field_simp
  have h_step_9735 : v g ≤ v 4 := by
    have hb : v g * v (c 1) ^ 8 ≤ v 4 * v (c 1) ^ 8 := by
      rw [h_step_9451, Valuation.map_mul, map_pow] at hbe
      rw [mul_comm (v g)]
      exact hbe
    exact le_of_mul_le_mul_right hb (pow_pos ((Valuation.pos_iff _).mpr hc1) 8)
  have h_step_42453 : v (A - 1) < 1 := lt_of_valuation_lem_199 v h2 A (hg ▸ lt_of_le_of_lt h_step_9735 h_step_22870)
  have hRA := (hR K F v δ h2 hap).2 A h_step_42453
  rw [← hg] at hRA
  have hu := le_of_valuation_lem_417 v A (hg ▸ h4 ▸ h_step_9735)
  have hA2 : v (A ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq (map_one v)))
    rw [map_pow, h_step_3190, one_pow]
  have hRb : v (δ g / 2 - 4 * A ^ 7 * δ A) ≤ v 2 := by
    have he : δ g / 2 - 4 * A ^ 7 * δ A =
        (A ^ 4 - 1) + (δ g / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) := by ring
    have h_step_22664 : v (2 * (A ^ 2 - 1)) ≤ v 2 := by
      rw [Valuation.map_mul]
      calc v 2 * v (A ^ 2 - 1) ≤ v 2 * 1 := mul_le_mul_right hA2 _
        _ = v 2 := mul_one _
    rw [he]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le hu (le_trans hRA (max_le h_step_22664 (max_le h42 (h_step_9735.trans h42)))))
  have hx : aux_sym_246 c / c 3 ^ 8 = h ^ 8 * g := by
    rw [h_step_9451, hh]
    field_simp
  have hla : lam D c = D h / h := by
    rw [lam, aux_sym_68, hh, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have h_step_20143 : aux_sym_2142 D δ c * c 3 ^ 4 = g * symbol D δ (h ^ 8 * g) h / 2 * (c 1 ^ 4 * lam D c) := by
    rw [aux_sym_2142, hx, ← hh, h_step_9451]
    field_simp
  have hlv : v (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hl
  have hM : v (aux_sym_2142 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c)) =
      v (g * symbol D δ (h ^ 8 * g) h / 2) := by
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 hv1) hlv), ← map_pow, ← Valuation.map_mul, h_step_20143,
      Valuation.map_mul, Valuation.map_mul, map_pow]
  have aux_sym_4448 : D g = 8 * A ^ 7 * D A := by
    rw [hg, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hdx : D (h ^ 8 * g) = h ^ 8 * D g + g * (8 * h ^ 7 * D h) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, show (8 - 1 : ℕ) = 7 from rfl]
    push_cast
    ring
  have aux_sym_8526 := aux_lem_914 h_step_15702 A h g (D A) (D h) (D g) (D (h ^ 8 * g)) (δ A) (δ h) (δ g)
    (δ (h ^ 8 * g)) h_step_37854 aux_sym_8602 aux_sym_4448 hdx
  rw [← hla, ← of_valuation_derivation_lem_69 D v δ hap h_step_15702 g h aux_sym_8602] at aux_sym_8526
  have hsym : symbol D δ A h = (δ A * D h - δ h * D A) / (A * h) := rfl
  have hp : v (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ v 2 * v h ^ 8 := by
    have := le_of_valuation_lem_279 v δ hap h 7
    norm_num at this
    exact this
  have hE : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8)) ≤ v g := by
    have hpos : (0 : Γ) < v (2 * h ^ 8) :=
      (Valuation.pos_iff _).mpr (mul_ne_zero h_step_15702 (pow_ne_zero 8 aux_sym_8602))
    rw [map_div₀, div_le_iff₀ hpos, Valuation.map_mul, map_pow]
    have he : δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g =
        (δ (h ^ 8 * g) - h ^ 8 * δ g - g * δ (h ^ 8)) + g * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans (le_of_valuation_lem_242 v δ hap (h ^ 8) g) (le_of_eq ?_)
      rw [map_pow]
      ac_rfl
    · rw [Valuation.map_mul]
      exact mul_le_mul_right hp _
  have hP : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8) * lam D c) ≤
      v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left (hE.trans (h_step_9735.trans h42)) _
  have hQ : v ((δ g / 2 - 4 * A ^ 7 * δ A) * lam D c) ≤ v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left hRb _
  have h_step_21241 : v (4 * symbol D δ A h) = v (4 * A ^ 8 * symbol D δ A h) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_step_3190, one_pow, mul_one]
  rw [h_step_21241, hsym, aux_sym_8526, hM]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hQ (le_max_right _ _)))
  refine le_trans (Valuation.map_sub _ _ _)
    (max_le (le_max_left _ _) (le_trans hP (le_max_right _ _)))

theorem aux_lem_28850 {F : Type} [Field F]
    (c0 c1 aux_sym_10146 g h h_step_54008 h_step_45273 h_step_23475 Dg aux_sym_5554 d0 d1 d3 dg aux_sym_1602 : F)
    (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h3 : aux_sym_10146 ≠ 0) (hg : c0 = g * c1) (hh : c1 = h * aux_sym_10146)
    (h_step_5815 : h_step_54008 = g * h_step_45273 + c1 * Dg) (h_step_39816 : h_step_45273 = h * h_step_23475 + aux_sym_10146 * aux_sym_5554) :
    4 * (c0 * (h_step_45273 * d3 - d1 * h_step_23475) - h_step_54008 * (c1 * d3 - d1 * aux_sym_10146) + d0 * (c1 * h_step_23475 - h_step_45273 * aux_sym_10146)) =
      -(c0 * c1 * aux_sym_10146) * (4 * ((dg * aux_sym_5554 - aux_sym_1602 * Dg) / (g * h)))
        - 4 * c1 * aux_sym_10146 * (d0 - g * d1 - c1 * dg) * ((aux_sym_10146 * h_step_45273 - c1 * h_step_23475) / (c1 * aux_sym_10146))
        - 4 * aux_sym_10146 * (d1 - h * d3 - aux_sym_10146 * aux_sym_1602) * (c0 * h_step_45273 - c1 * h_step_54008) / c1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h0 (by rw [hg, zero_mul])
  have aux_sym_8602 : h ≠ 0 := by
    rintro rfl
    exact h1 (by rw [hh, zero_mul])
  subst h_step_5815
  subst h_step_39816
  subst hg
  subst hh
  field_simp
  ring

theorem le_of_valuation_derivation_lem_409 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    v (aux_sym_3 D δ c 2) ≤ v (c 0) * v (c 1) * v (c 3) *
      max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max (v (lam D c)) (v (aux_sym_68 D c 0 1) / (v (c 0) * v (c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have hg : c 0 = c 0 / c 1 * c 1 := (div_mul_cancel₀ _ h1).symm
  have hh : c 1 = c 1 / c 3 * c 3 := (div_mul_cancel₀ _ h3).symm
  have h_step_5815 : D (c 0) = c 0 / c 1 * D (c 1) + c 1 * D (c 0 / c 1) := by
    have := D.leibniz (c 0 / c 1) (c 1)
    rw [div_mul_cancel₀ _ h1, smul_eq_mul, smul_eq_mul] at this
    exact this
  have h_step_39816 : D (c 1) = c 1 / c 3 * D (c 3) + c 3 * D (c 1 / c 3) := by
    have := D.leibniz (c 1 / c 3) (c 3)
    rw [div_mul_cancel₀ _ h3, smul_eq_mul, smul_eq_mul] at this
    exact this
  have aux_sym_8526 : aux_sym_3 D δ c 2 = -(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3))
      - 4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c
      - 4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * aux_sym_68 D c 0 1 / c 1 := by
    have key := aux_lem_28850 (c 0) (c 1) (c 3) (c 0 / c 1) (c 1 / c 3) (D (c 0)) (D (c 1))
      (D (c 3)) (D (c 0 / c 1)) (D (c 1 / c 3)) (δ (c 0)) (δ (c 1)) (δ (c 3)) (δ (c 0 / c 1))
      (δ (c 1 / c 3)) h0 h1 h3 hg hh h_step_5815 h_step_39816
    have e0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have e1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have e2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    rw [aux_sym_3, aux_sym_14, Matrix.det_fin_three]
    simp only [Matrix.of_apply, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Function.comp, symbol, lam, aux_sym_68]
    linear_combination key
  have aux_sym_4735 : v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ v (2 * c 0) := by
    have := hap.mul (c 0 / c 1) (c 1)
    have hm : v (c 0 / c 1) * v (c 1) = v (c 0) := by rw [← map_mul, div_mul_cancel₀ _ h1]
    rw [div_mul_cancel₀ _ h1, hm] at this
    simpa [map_mul] using this
  have aux_sym_2947 : v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ v (2 * c 1) := by
    have := hap.mul (c 1 / c 3) (c 3)
    have hm : v (c 1 / c 3) * v (c 3) = v (c 1) := by rw [← map_mul, div_mul_cancel₀ _ h3]
    rw [div_mul_cancel₀ _ h3, hm] at this
    simpa [map_mul] using this
  have hmax : ∀ x y z : F, v (x - y - z) ≤ max (max (v x) (v y)) (v z) := fun x y z =>
    le_trans (v.map_sub _ _) (max_le_max (v.map_sub _ _) le_rfl)
  rw [aux_sym_8526]
  refine le_trans (hmax _ _ _) (max_le (max_le ?_ ?_) ?_)
  · calc v (-(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
          = v (c 0 * c 1 * c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul, Valuation.map_neg]
        _ = v (c 0) * v (c 1) * v (c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul v (c 0 * c 1), map_mul v (c 0)]
        _ ≤ _ := mul_le_mul_right (le_max_left _ _) _
  · calc v (4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c)
          = v (4 * c 1 * c 3 * lam D c *
            (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1))) := by
            congr 1; ring
        _ = v (4 * c 1 * c 3 * lam D c) *
            v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) := map_mul _ _ _
        _ ≤ v (4 * c 1 * c 3 * lam D c) * v (2 * c 0) := mul_le_mul_right aux_sym_4735 _
        _ = v (c 0 * c 1 * c 3 * (8 * lam D c)) := by
            rw [← map_mul]; congr 1; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * v (lam D c)) := by simp only [map_mul]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_left _ _) _)) _
  · calc v (4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * aux_sym_68 D c 0 1 / c 1)
          = v (4 * c 3 * aux_sym_68 D c 0 1 / c 1 *
            (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3))) := by
            congr 1; ring
        _ = v (4 * c 3 * aux_sym_68 D c 0 1 / c 1) *
            v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) := map_mul _ _ _
        _ ≤ v (4 * c 3 * aux_sym_68 D c 0 1 / c 1) * v (2 * c 1) := mul_le_mul_right aux_sym_2947 _
        _ = v (c 0 * c 1 * c 3 * (8 * (aux_sym_68 D c 0 1 / (c 0 * c 1)))) := by
            rw [← map_mul]; congr 1; field_simp; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * (v (aux_sym_68 D c 0 1) / (v (c 0) * v (c 1)))) := by
            simp only [map_mul, map_div₀]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_right _ _) _)) _

theorem eq_of_derivation_lem_194 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h3 : c 3 ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 2 ^ 7 * aux_sym_3 D δ c 3 = c 3 ^ 7 * aux_sym_3 D δ c 2 - aux_sym_68 D c 0 1 *
      (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) := by
  simp only [aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def]
  linear_combination (4 * (δ (c 0) * D (c 1) - δ (c 1) * D (c 0))) * heq +
    (4 * (c 0 * δ (c 1) - c 1 * δ (c 0))) * hD

theorem le_of_valuation_derivation_lem_355 (hR : AuxNs297) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : aux_sym_49 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (N e : Γ)
    (h0 : v (c 0) = N) (h1 : v (c 1) = N) (h3 : v (c 3) = N) (hN : 0 < N)
    (hbe : v (aux_sym_246 c) ≤ v 4 * N ^ 8) (hl : v (lam D c) = e) (he : 0 < e)
    (hp : v (aux_sym_68 D c 0 1) ≤ e * N ^ 2) (aux_sym_9403 : v (aux_sym_2142 D δ c) ≤ v 2 * e ^ 2) :
    v (aux_sym_3 D δ c 2) ≤ v 2 * e * N ^ 3 := by
  have h_step_17229 : lam D c ≠ 0 := by
    intro h
    rw [h, map_zero] at hl
    exact (ne_of_gt he) hl.symm
  have hB := le_of_valuation_derivation_lem_349 hR K F D v δ h2 hap c hc (h0.trans h1.symm) (by rw [h1]; exact hbe) h_step_17229
  have h_step_27643 := le_of_valuation_derivation_lem_409 D v δ hap c hc
  rw [h1, h3, hl] at hB
  rw [h0, h1, h3, hl] at h_step_27643
  have aux_sym_9796 : 0 < N ^ 4 := pow_pos hN 4
  have t1 : v (aux_sym_2142 D δ c) * N ^ 4 / (N ^ 4 * e) ≤ v 2 * e := by
    rw [div_le_iff₀ (mul_pos aux_sym_9796 he)]
    calc v (aux_sym_2142 D δ c) * N ^ 4 ≤ v 2 * e ^ 2 * N ^ 4 := mul_le_mul' aux_sym_9403 le_rfl
      _ = v 2 * e * (N ^ 4 * e) := by rw [pow_two]; ac_rfl
  have hS : v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤ v 2 * e :=
    le_trans hB (max_le t1 le_rfl)
  have h_step_21241 : v (8 : F) ≤ v 2 := by
    have aux_sym_8291 : (8 : F) = 2 * 4 := by norm_num
    have h4 : v (4 : F) ≤ 1 := by simpa using le_of_valuation_lem_146 v 4
    rw [aux_sym_8291, Valuation.map_mul]
    calc v 2 * v 4 ≤ v 2 * 1 := mul_le_mul' le_rfl h4
      _ = v 2 := mul_one _
  have t2 : v (aux_sym_68 D c 0 1) / (N * N) ≤ e := by
    rw [div_le_iff₀ (mul_pos hN hN), ← pow_two]
    exact hp
  have aux_sym_9222 : v 8 * max e (v (aux_sym_68 D c 0 1) / (N * N)) ≤ v 2 * e :=
    mul_le_mul' h_step_21241 (max_le le_rfl t2)
  calc v (aux_sym_3 D δ c 2) ≤ N * N * N * max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max e (v (aux_sym_68 D c 0 1) / (N * N))) := h_step_27643
    _ ≤ N * N * N * (v 2 * e) := mul_le_mul' le_rfl (max_le hS aux_sym_9222)
    _ = v 2 * e * N ^ 3 := by rw [pow_three]; ac_rfl

theorem finset_eq_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (hN : 0 < N) (h0 : v (c 0) = N)
    (h1 : v (c 1) = N) (h2 : v (c 2) = N) (h3 : v (c 3) = N)
    (hlt : max (v (aux_sym_68 D c 0 1)) (v (aux_sym_68 D c 2 3)) <
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2)) :
    v (aux_sym_68 D c 1 3) = Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2) := by
  obtain ⟨B, hB⟩ : ∃ B, max (v (aux_sym_68 D c 1 3)) (max (v (aux_sym_68 D c 0 1)) (v (aux_sym_68 D c 2 3))) = B :=
    ⟨_, rfl⟩
  have h_step_50936 : v (aux_sym_68 D c 1 3) ≤ B := hB ▸ le_max_left _ _
  have h_step_49132 : v (aux_sym_68 D c 0 1) ≤ B := hB ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_10407 : v (aux_sym_68 D c 2 3) ≤ B := hB ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have cancel : ∀ x y : Γ, N * x ≤ N * y → x ≤ y := fun x y h =>
    not_lt.mp fun hxy => not_le.mpr (mul_lt_mul_of_pos_left hxy hN) h
  have hanti : ∀ i j, v (aux_sym_68 D c j i) = v (aux_sym_68 D c i j) := by
    intro i j
    have e : aux_sym_68 D c j i = -aux_sym_68 D c i j := by simp only [aux_sym_68]; ring
    rw [e, Valuation.map_neg]
  have hz : ∀ i, v (aux_sym_68 D c i i) ≤ B := fun i => by
    have e : aux_sym_68 D c i i = 0 := by simp only [aux_sym_68]; ring
    rw [e, map_zero]
    exact zero_le'
  have h_step_28836 : c 1 * aux_sym_68 D c 0 3 = c 0 * aux_sym_68 D c 1 3 + c 3 * aux_sym_68 D c 0 1 := by simp only [aux_sym_68]; ring
  have aux_sym_10700 : c 3 * aux_sym_68 D c 1 2 = c 2 * aux_sym_68 D c 1 3 - c 1 * aux_sym_68 D c 2 3 := by simp only [aux_sym_68]; ring
  have h_step_25003 : c 3 * aux_sym_68 D c 0 2 = c 2 * aux_sym_68 D c 0 3 - c 0 * aux_sym_68 D c 2 3 := by simp only [aux_sym_68]; ring
  have h_step_41911 : v (aux_sym_68 D c 0 3) ≤ B := by
    apply cancel
    calc N * v (aux_sym_68 D c 0 3) = v (c 1 * aux_sym_68 D c 0 3) := by rw [Valuation.map_mul, h1]
      _ = v (c 0 * aux_sym_68 D c 1 3 + c 3 * aux_sym_68 D c 0 1) := by rw [h_step_28836]
      _ ≤ max (v (c 0 * aux_sym_68 D c 1 3)) (v (c 3 * aux_sym_68 D c 0 1)) := Valuation.map_add _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h0];           exact mul_le_mul' le_rfl h_step_50936)
          (by rw [Valuation.map_mul, h3]; exact mul_le_mul'         le_rfl h_step_49132)
  have aux_sym_10300 : v (aux_sym_68 D c 1 2) ≤ B := by
    apply cancel
    calc N * v (aux_sym_68 D c 1 2) = v (c 3 * aux_sym_68 D c 1 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * aux_sym_68 D c 1 3 - c 1 * aux_sym_68 D c 2 3) := by rw [aux_sym_10700]
      _ ≤ max (v (c 2 * aux_sym_68 D c 1 3)) (v (c 1 * aux_sym_68 D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl h_step_50936)
          (by rw [Valuation.map_mul, h1]; exact mul_le_mul'         le_rfl h_step_10407)
  have h_step_50245 : v (aux_sym_68 D c 0 2) ≤ B := by
    apply cancel
    calc N * v (aux_sym_68 D c 0 2) = v (c 3 * aux_sym_68 D c 0 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * aux_sym_68 D c 0 3 - c 0 * aux_sym_68 D c 2 3) := by rw [h_step_25003]
      _ ≤ max (v (c 2 * aux_sym_68 D c 0 3)) (v (c 0 * aux_sym_68 D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl h_step_41911)
          (by rw [Valuation.map_mul, h0]; exact mul_le_mul'         le_rfl h_step_10407)
  have aux_sym_3246 : ∀ i j, v (aux_sym_68 D c i j) ≤ B := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hz _
      | exact h_step_49132 | exact h_step_10407 | exact h_step_50936 | exact h_step_41911 | exact aux_sym_10300 | exact h_step_50245
      | (rw [hanti]; first
          | exact h_step_49132 | exact h_step_10407 | exact h_step_50936 | exact h_step_41911 | exact aux_sym_10300 | exact h_step_50245)
  have aux_sym_9596 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2)) ≤ B :=
    Finset.sup_le fun q _ => aux_sym_3246 q.1 q.2
  refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2))
    (Finset.mem_univ (1, 3))) ?_
  by_contra h
  push_neg at h
  rw [← hB] at aux_sym_9596
  exact lt_irrefl _ (lt_of_le_of_lt aux_sym_9596 (max_lt h hlt))

theorem le_of_valuation_derivation_lem_37 (hR : AuxNs297) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : aux_sym_49 2 v δ) (c : Fin 4 → F) (hc : aux_sym_9970 D c) (hem : aux_sym v c = 1)
    (h_step_7172 : aux_sym v (aux_sym_648 c) = 1) (hnb : aux_sym_5 v c < 1) (hnn : aux_sym_6 D v c < aux_sym_2 D v c)
    (h_step_47722 : aux_sym_2658 D v δ c ≤ (v 2 * aux_sym_2 D v c ^ 2) ^ 2)
    (h_step_25076 : aux_sym_2658 D v δ (aux_sym_648 c) ≤ (v 2 * aux_sym_2 D v c ^ 2) ^ 2) :
    aux_sym_6281 D v δ c 0 ≤ v 2 * aux_sym_2 D v c ∧ aux_sym_6281 D v δ c 2 ≤ v 2 * aux_sym_2 D v c := by
  have hn : ∀ a : Fin 4 → F,
      aux_sym_4 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := fun a => finset_eq_lem_63
  obtain ⟨N, hN⟩ : ∃ N, aux_sym_4 v c = N := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have aux_sym_6804 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_step_16365 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm aux_sym_6804)
  have h_step_16991 := hem
  rw [aux_sym, hN] at h_step_16991
  have h_step_15944 := h_step_7172
  rw [aux_sym, eq_of_valuation_lem_301, hN] at h_step_15944
  have e0 : aux_sym_648 c 0 = c 2 := rfl
  have e1 : aux_sym_648 c 1 = c 3 := rfl
  rw [e0, e1] at h_step_15944
  have h_step_53090 := hnb
  rw [aux_sym_5, hN] at h_step_53090
  have h_step_51421 : max (v (c 0)) (v (c 1)) = N := (div_eq_one_iff_eq aux_sym_6804).mp h_step_16991
  have h_step_38127 : max (v (c 2)) (v (c 3)) = N := (div_eq_one_iff_eq aux_sym_6804).mp h_step_15944
  have h_step_16306 : v (aux_sym_246 c) < N ^ 8 := (div_lt_one₀ (pow_pos h_step_16365 8)).mp h_step_53090
  have h_step_41068 : c 2 ^ 8 - c 3 ^ 8 = aux_sym_246 c := by
    simp only [aux_sym_246]; linear_combination (-1 : F) * hc.eq
  obtain ⟨h_step_25897, h_step_23923, -⟩ := lt_of_valuation_lem_184 v h2 (c 0) (c 1) N hc1 h_step_51421 h_step_16306
  obtain ⟨h_step_16116, h_step_5069, -⟩ := lt_of_valuation_lem_184 v h2 (c 2) (c 3) N hc3 h_step_38127 (by rw [h_step_41068]; exact h_step_16306)
  obtain ⟨M, hM⟩ : ∃ M, (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2)) = M :=
    ⟨_, rfl⟩
  have hep : aux_sym_2 D v c = M / N ^ 2 := by rw [aux_sym_2, hN, hM]
  have hsup : ∀ i j, v (aux_sym_68 D c i j) ≤ M := fun i j => hM ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_19697 : max (v (aux_sym_68 D c 0 1)) (v (aux_sym_68 D c 2 3)) < M := by
    have h := hnn
    rw [aux_sym_6, hep, hN, div_lt_div_iff₀ (pow_pos h_step_16365 2) (pow_pos h_step_16365 2)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have aux_sym_7333 : 0 < M := lt_of_le_of_lt zero_le' h_step_19697
  have hE : 0 < aux_sym_2 D v c := by rw [hep]; exact div_pos aux_sym_7333 (pow_pos h_step_16365 2)
  have h_step_14710 : M = aux_sym_2 D v c * N ^ 2 := (div_eq_iff (pow_ne_zero 2 aux_sym_6804)).mp hep.symm
  have h_step_39048 : v (aux_sym_68 D c 1 3) = M := by
    rw [← hM]
    exact finset_eq_of_valuation_derivation_lem D v c N h_step_16365 h_step_25897 h_step_23923 h_step_16116 h_step_5069 (hM ▸ h_step_19697)
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have hpos : aux_sym_7 D v c ≤ aux_sym_2658 D v δ c := by
    unfold aux_sym_2658; exact le_trans (le_max_right _ _) (le_max_left _ _)
  simp only [aux_sym_7, hem, one_pow, one_mul, mul_one] at hpos
  have h_step_6758 : aux_sym_5 v c ≤ v 4 := by
    by_contra hb
    push_neg at hb
    have aux_sym_989 : 0 < aux_sym_5 v c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ aux_sym_989] at hpos
    have : aux_sym_2 D v c ^ 4 * aux_sym_5 v c ^ 2 < aux_sym_2 D v c ^ 4 * aux_sym_5 v c ^ 2 := by
      calc aux_sym_2 D v c ^ 4 * aux_sym_5 v c ^ 2 ≤ aux_sym_2658 D v δ c * aux_sym_5 v c := hpos
        _ ≤ (v 2 * aux_sym_2 D v c ^ 2) ^ 2 * aux_sym_5 v c := mul_le_mul' h_step_47722 le_rfl
        _ = v 4 * aux_sym_2 D v c ^ 4 * aux_sym_5 v c := by rw [mul_pow, h4, ← pow_mul]
        _ < aux_sym_5 v c * aux_sym_2 D v c ^ 4 * aux_sym_5 v c := by
            refine mul_lt_mul_of_pos_right ?_ aux_sym_989
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = aux_sym_2 D v c ^ 4 * aux_sym_5 v c ^ 2 := by rw [mul_comm (aux_sym_5 v c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this
  have h_step_9292 : v (aux_sym_246 c) ≤ v 4 * N ^ 8 := by
    have h := h_step_6758
    rw [aux_sym_5, hN, div_le_iff₀ (pow_pos h_step_16365 8)] at h
    exact h
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    not_lt.mp fun hlt => not_le.mpr (pow_lt_pow_left₀ hlt zero_le' (by norm_num)) h
  have aux_sym_9403 : v (aux_sym_2142 D δ c) ≤ v 2 * aux_sym_2 D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ h_step_47722
    unfold aux_sym_2658
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have h_step_27275 : aux_sym_246 (aux_sym_648 c) = aux_sym_246 c := by rw [← h_step_41068]; rfl
  have h_step_44529 : aux_sym_5 v (aux_sym_648 c) = aux_sym_5 v c := by rw [aux_sym_5, aux_sym_5, h_step_27275, eq_of_valuation_lem_301]
  have h_step_29631 : v (aux_sym_2142 D δ (aux_sym_648 c)) ≤ v 2 * aux_sym_2 D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ h_step_25076
    unfold aux_sym_2658
    rw [if_pos (by rw [h_step_7172, one_pow, h_step_44529]; exact hnb)]
    exact le_max_right _ _
  have aux_sym_6910 : v (lam D c) = aux_sym_2 D v c := by
    have e : aux_sym_68 D c 3 1 = -aux_sym_68 D c 1 3 := by simp only [aux_sym_68]; ring
    rw [lam, Valuation.map_div, Valuation.map_mul, e, Valuation.map_neg, h_step_23923, h_step_5069, h_step_39048, hep,
      pow_two]
  have h_step_7183 : v (lam D (aux_sym_648 c)) = aux_sym_2 D v c := by
    rw [lam, Valuation.map_div, Valuation.map_mul]
    show v (aux_sym_68 D c 1 3) / (v (c 3) * v (c 1)) = _
    rw [h_step_5069, h_step_23923, h_step_39048, hep, pow_two]
  have h_step_54585 : ∀ i, aux_sym_648 c i ≠ 0 := by
    intro i
    fin_cases i
    exacts [hc.ne 2, hc.ne 3, hc.ne 0, hc.ne 1]
  have hmi : aux_sym_3 D δ (aux_sym_648 c) 2 = aux_sym_3 D δ c 0 := by
    have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    have t0 : (0 : Fin 4).succAbove 0 = 1 := by decide
    have t1 : (0 : Fin 4).succAbove 1 = 2 := by decide
    have t2 : (0 : Fin 4).succAbove 2 = 3 := by decide
    simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, s0, s1, s2, t0, t1, t2,
      Function.comp_apply]
    have a0 : aux_sym_648 c 0 = c 2 := rfl
    have a1 : aux_sym_648 c 1 = c 3 := rfl
    have a3 : aux_sym_648 c 3 = c 1 := rfl
    simp only [a0, a1, a3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  have aux_sym_1112 := le_of_valuation_derivation_lem_355 hR K F D v δ h2 hap c hc.ne N (aux_sym_2 D v c) h_step_25897 h_step_23923 h_step_5069 h_step_16365 h_step_9292
    aux_sym_6910 hE (le_trans (le_max_left _ _) (le_of_lt (h_step_14710 ▸ h_step_19697))) aux_sym_9403
  have m0 := le_of_valuation_derivation_lem_355 hR K F D v δ h2 hap (aux_sym_648 c) h_step_54585 N (aux_sym_2 D v c) h_step_16116 h_step_5069 h_step_23923 h_step_16365
    (by rw [h_step_27275]; exact h_step_9292) h_step_7183 hE
    (le_trans (le_max_right _ _) (le_of_lt (h_step_14710 ▸ h_step_19697))) h_step_29631
  rw [hmi] at m0
  constructor
  · rw [aux_sym_6281, hN, div_le_iff₀ (pow_pos h_step_16365 3)]
    exact m0
  · rw [aux_sym_6281, hN, div_le_iff₀ (pow_pos h_step_16365 3)]
    exact aux_sym_1112

theorem aux_le_lem_3650 {x y z : Γ} (hz : 0 < z) (h : z * x ≤ z * y) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_left hxy hz))

theorem aux_le_lem_7998 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hxy zero_le' (by norm_num)))

theorem le_of_valuation_lem_474 {F : Type} [Field F] (v : Valuation F Γ) (x u : F) (U : Γ)
    (hu : v u ≤ U) (h : v (x * (x + 2 * u)) ≤ (v 2 * U) ^ 2) : v x ≤ v 2 * U := by
  by_contra hx
  rw [not_le] at hx
  have h2u : v (2 * u) < v x := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hu) hx
  rw [Valuation.map_mul, Valuation.map_add_eq_of_lt_left _ h2u, ← pow_two] at h
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hx zero_le' (by norm_num)))

theorem aux_le_lem_3042 {x y z : Γ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hxy hz))

theorem le_of_valuation_derivation_lem_206 (hR : AuxNs297) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : aux_sym_49 2 v δ) (c : Fin 4 → F) (hc : aux_sym_9970 D c) (hem : aux_sym v c < 1)
    (hpn : aux_sym_2030 D v c < aux_sym v c * aux_sym_2 D v c)
    (h_step_47722 : aux_sym_2658 D v δ c ≤ (v 2 * (aux_sym v c * aux_sym_2 D v c) ^ 2) ^ 2)
    (h_step_34892 : v 4 * (aux_sym v c * aux_sym_2 D v c) ^ 2 < aux_sym_6 D v c * aux_sym_2 D v c)
    (h13 : v (aux_sym_68 D c 1 3) = aux_sym_2 D v c * aux_sym_4 v c ^ 2) :
    aux_sym_5 v c ≤ v 4 * aux_sym v c ^ 8 ∧ v (aux_sym_68 D c 2 3) < v (aux_sym_68 D c 0 1) ∧
      aux_sym_6281 D v δ c 2 ≤ v 2 * (aux_sym v c * aux_sym_2 D v c) ∧
      aux_sym_6281 D v δ c 3 ≤ v 2 * (aux_sym v c * aux_sym_2 D v c) := by
  have := aux_lem_30977 (K := K) (F := F)
  have hn : aux_sym_4 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := finset_eq_lem_63
  have h_step_3163 : aux_sym_7 D v c ≤ aux_sym_2658 D v δ c := by
    unfold aux_sym_2658; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_step_41240 : aux_sym_5 v c < aux_sym v c ^ 8 → v (aux_sym_2142 D δ c) ^ 2 ≤ aux_sym_2658 D v δ c := by
    intro h; unfold aux_sym_2658; rw [if_pos h]; exact le_max_right _ _
  obtain ⟨N, hN⟩ : ∃ N, aux_sym_4 v c = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, max (v (c 0)) (v (c 1)) = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, aux_sym v c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, aux_sym_2 D v c = E := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, v (aux_sym_68 D c 0 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, v (aux_sym_68 D c 2 3) = b := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hmp : 0 < m := by
    rw [← hm]; exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1) (le_max_right _ _)
  have h_step_36677 : m ≤ N := by rw [← hm, ← hN, hn]; exact le_max_left _ _
  have h_step_16365 : 0 < N := lt_of_lt_of_le hmp h_step_36677
  have hmN : m < N := by
    rw [aux_sym, hm, hN] at hem; exact (div_lt_one₀ h_step_16365).mp hem
  have h_step_47120 : m = e * N := by rw [← he, aux_sym, hm, hN, div_mul_cancel₀ _ (ne_of_gt h_step_16365)]
  have hep : 0 < e := by rw [← he, aux_sym, hm, hN]; exact div_pos hmp h_step_16365
  have aux_sym_3543 : (0 : Γ) < v 2 := (Valuation.pos_iff _).mpr two_ne_zero
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_step_21241 : v 8 = v 2 ^ 3 := by rw [← map_pow]; norm_num
  have h_step_25670 : v 4 < 1 := by
    rw [h4, pow_two]
    calc v 2 * v 2 < 1 * v 2 := mul_lt_mul_of_pos_right h2 aux_sym_3543
      _ = v 2 := one_mul _
      _ < 1 := h2
  have ha0 : 0 < a := by rw [← ha]; exact (Valuation.pos_iff _).mpr (hc.aux_sym_8187 0 1 (by decide))
  have aux_sym_989 : 0 < b := by rw [← hb]; exact (Valuation.pos_iff _).mpr (hc.aux_sym_8187 2 3 (by decide))
  have h_step_14754 : v (aux_sym_68 D c 1 3) = E * N ^ 2 := by rw [h13, hE, hN]
  have h_step_36968 : 0 < E := by
    have h := (Valuation.pos_iff v).mpr (hc.aux_sym_8187 1 3 (by decide))
    rw [h_step_14754] at h
    exact lt_of_le_of_ne zero_le' (fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h)
  rw [he, hE] at hpn h_step_47722 h_step_34892
  rw [he] at h_step_41240
  rw [he, hE]
  have hB1 : aux_sym_5 v c ≤ v 4 * e ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have h_step_1158 : 0 < aux_sym_5 v c := lt_of_le_of_lt zero_le' hlt
    have h := h_step_3163.trans h_step_47722
    rw [aux_sym_7, he, hE, max_eq_left hlt.le, div_le_iff₀ (mul_pos (pow_pos hep 4) h_step_1158)] at h
    have e1 : (v 2 * (e * E) ^ 2) ^ 2 * (e ^ 4 * aux_sym_5 v c) =
        E ^ 4 * aux_sym_5 v c * (v 4 * e ^ 8) := by
      rw [h4, show e ^ 8 = e ^ 4 * e ^ 4 from pow_add e 4 4]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h
    have h' : E ^ 4 * aux_sym_5 v c * aux_sym_5 v c ≤ E ^ 4 * aux_sym_5 v c * (v 4 * e ^ 8) :=
      calc E ^ 4 * aux_sym_5 v c * aux_sym_5 v c = E ^ 4 * aux_sym_5 v c ^ 2 := by rw [mul_assoc, ← pow_two]
        _ ≤ _ := h
    exact absurd h' (not_le.mpr (mul_lt_mul_of_pos_left hlt (mul_pos (pow_pos h_step_36968 4) h_step_1158)))

  have h_step_28139 : aux_sym_5 v c < e ^ 8 :=
    lt_of_le_of_lt hB1 (by
      calc v 4 * e ^ 8 < 1 * e ^ 8 := mul_lt_mul_of_pos_right h_step_25670 (pow_pos hep 8)
        _ = e ^ 8 := one_mul _)
  have hbe : v (aux_sym_246 c) ≤ v 4 * m ^ 8 := by
    have h := hB1
    rw [aux_sym_5, hN, div_le_iff₀ (pow_pos h_step_16365 8)] at h
    rw [h_step_47120, mul_pow, ← mul_assoc]; exact h
  have h_step_16306 : v (aux_sym_246 c) < m ^ 8 :=
    lt_of_le_of_lt hbe (by
      calc v 4 * m ^ 8 < 1 * m ^ 8 := mul_lt_mul_of_pos_right h_step_25670 (pow_pos hmp 8)
        _ = m ^ 8 := one_mul _)
  have h_step_41068 : c 2 ^ 8 - c 3 ^ 8 = aux_sym_246 c := by
    simp only [aux_sym_246]; linear_combination (-1 : F) * hc.eq
  obtain ⟨h_step_11345, h_step_22576, -⟩ := lt_of_valuation_lem_184 v h2 (c 0) (c 1) m hc1 hm h_step_16306
  have h_step_50755 : max (v (c 2)) (v (c 3)) = N := by
    rcases le_total m (max (v (c 2)) (v (c 3))) with h | h
    · rw [← hN, hn, hm, max_eq_right h]
    · exfalso; rw [← hN, hn, hm, max_eq_left h] at hmN; exact lt_irrefl _ hmN
  obtain ⟨h_step_16116, h_step_5069, -⟩ := lt_of_valuation_lem_184 v h2 (c 2) (c 3) N hc3 h_step_50755 (by
    rw [h_step_41068]; exact h_step_16306.trans (pow_lt_pow_left₀ hmN zero_le' (by norm_num)))
  have h_step_29876 : v 4 * m ^ 2 * E < max a b := by
    rw [aux_sym_6, hN, ha, hb, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos h_step_16365 2)] at h_step_34892
    have e1 : v 4 * (e * E) ^ 2 * N ^ 2 = v 4 * m ^ 2 * E * E := by
      rw [h_step_47120]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h_step_34892
    exact lt_of_mul_lt_mul_right h_step_34892 zero_le'
  have hsum : c 2 ^ 7 * c 1 * aux_sym_68 D c 2 3 =
      c 0 ^ 7 * c 3 * aux_sym_68 D c 0 1 + aux_sym_246 c * aux_sym_68 D c 1 3 := by
    linear_combination eq_of_derivation_lem_625 D c hc.eq
  have aux_sym_1515 : N ^ 7 * m * b ≤ max (m ^ 7 * N * a) (v (aux_sym_246 c) * (E * N ^ 2)) := by
    have h := Valuation.map_add v (c 0 ^ 7 * c 3 * aux_sym_68 D c 0 1) (aux_sym_246 c * aux_sym_68 D c 1 3)
    rw [← hsum] at h
    simpa only [Valuation.map_mul, map_pow, h_step_16116, h_step_22576, h_step_11345, h_step_5069, h_step_14754, ha, hb] using h
  have hab : b < a := by
    by_contra hba
    rw [not_lt] at hba
    rw [max_eq_right hba] at h_step_29876
    rcases le_max_iff.mp aux_sym_1515 with h | h
    · have h1 : m ^ 7 * N * a ≤ m ^ 7 * N * b := mul_le_mul' le_rfl hba
      have h3 : m ^ 7 * N * b < N ^ 7 * m * b := by
        have e1 : m ^ 7 * N * b = m ^ 6 * (m * N * b) := by
          rw [show m ^ 7 = m ^ 6 * m from pow_succ m 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        have e2 : N ^ 7 * m * b = N ^ 6 * (m * N * b) := by
          rw [show N ^ 7 = N ^ 6 * N from pow_succ N 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [e1, e2]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hmN zero_le' (by norm_num))
          (mul_pos (mul_pos hmp h_step_16365) aux_sym_989)
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)
    · have h1 : v (aux_sym_246 c) * (E * N ^ 2) ≤ v 4 * m ^ 8 * (E * N ^ 2) := mul_le_mul' hbe le_rfl
      have e1 : v 4 * m ^ 8 * (E * N ^ 2) = v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) := by
        rw [show m ^ 8 = m ^ 2 * m ^ 6 from pow_add m 2 6,
          show m ^ 6 = m ^ 5 * m from pow_succ m 5]; simp only [mul_comm, mul_assoc, mul_left_comm]
      have e2 : N ^ 7 * m * b = b * (N ^ 5 * (m * N ^ 2)) := by
        rw [show N ^ 7 = N ^ 5 * N ^ 2 from pow_add N 5 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]
      have h3 : v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (N ^ 5 * (m * N ^ 2)) :=
        calc v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (m ^ 5 * (m * N ^ 2)) :=
              mul_lt_mul_of_pos_right h_step_29876
                (mul_pos (pow_pos hmp 5) (mul_pos hmp (pow_pos h_step_16365 2)))
          _ ≤ b * (N ^ 5 * (m * N ^ 2)) :=
              mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le' hmN.le 5) le_rfl)
      rw [← e1, ← e2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)

  have h_step_14704 : lam D c ≠ 0 := by
    simp only [lam]; exact div_ne_zero (hc.aux_sym_8187 3 1 (by decide)) (mul_ne_zero hc1 hc3)
  have h31 : v (aux_sym_68 D c 3 1) = E * N ^ 2 := by
    have e : aux_sym_68 D c 3 1 = -aux_sym_68 D c 1 3 := by simp only [aux_sym_68]; ring
    rw [e, Valuation.map_neg, h_step_14754]
  obtain ⟨L, hL⟩ : ∃ L, v (lam D c) = L := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [← hL]; exact (Valuation.pos_iff _).mpr h_step_14704
  have h_step_9496 : m * L = E * N := by
    have h : L * (m * N) = E * N ^ 2 := by
      rw [← hL, lam, Valuation.map_div, Valuation.map_mul, h31, h_step_22576, h_step_5069,
        div_mul_cancel₀ _ (mul_ne_zero (ne_of_gt hmp) (ne_of_gt h_step_16365))]
    apply mul_right_cancel₀ (ne_of_gt h_step_16365)
    calc m * L * N = L * (m * N) := by simp only [mul_comm, mul_assoc, mul_left_comm]
      _ = E * N ^ 2 := h
      _ = E * N * N := by rw [pow_two, mul_assoc]
  have h_step_20143 : v (aux_sym_2142 D δ c) ≤ v 2 * (e * E) ^ 2 :=
    aux_le_lem_7998 ((h_step_41240 h_step_28139).trans h_step_47722)
  have h_step_30083 : v (aux_sym_2142 D δ c) * N ^ 2 ≤ v 2 * m ^ 2 * E ^ 2 :=
    calc v (aux_sym_2142 D δ c) * N ^ 2 ≤ v 2 * (e * E) ^ 2 * N ^ 2 := mul_le_mul' h_step_20143 le_rfl
      _ = v 2 * m ^ 2 * E ^ 2 := by
        rw [h_step_47120]; simp only [mul_pow, mul_comm, mul_assoc, mul_left_comm]
  have hB := le_of_valuation_derivation_lem_349 hR K F D v δ h2 hap c hc.ne (h_step_11345.trans h_step_22576.symm)
    (by rw [h_step_22576]; exact hbe) h_step_14704
  obtain ⟨aux_sym_448, aux_sym_2784⟩ : ∃ aux_sym_448, v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = aux_sym_448 := ⟨_, rfl⟩
  rw [h_step_5069, h_step_22576, hL, aux_sym_2784] at hB
  have h_step_19773 : m * aux_sym_448 ≤ v 2 * E * N := by
    rcases le_max_iff.mp hB with h | h
    · have h' : m * aux_sym_448 * (m ^ 4 * L) ≤ v 2 * E * N * (m ^ 4 * L) :=
        calc m * aux_sym_448 * (m ^ 4 * L)
            ≤ m * (v (aux_sym_2142 D δ c) * N ^ 4 / (m ^ 4 * L)) * (m ^ 4 * L) :=
              mul_le_mul' (mul_le_mul' le_rfl h) le_rfl
          _ = m * (v (aux_sym_2142 D δ c) * N ^ 4) := by
              rw [mul_assoc m, div_mul_cancel₀ _ (ne_of_gt (mul_pos (pow_pos hmp 4) hLp))]
          _ = (m * N ^ 2) * (v (aux_sym_2142 D δ c) * N ^ 2) := by
              rw [show N ^ 4 = N ^ 2 * N ^ 2 from pow_add N 2 2]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ ≤ (m * N ^ 2) * (v 2 * m ^ 2 * E ^ 2) := mul_le_mul' le_rfl h_step_30083
          _ = v 2 * E * N * (m ^ 3 * (E * N)) := by
              rw [show m ^ 3 = m ^ 2 * m from pow_succ m 2, pow_two E, pow_two N]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N * (m ^ 4 * L) := by
              rw [← h_step_9496, show m ^ 4 = m ^ 3 * m from pow_succ m 3]
              simp only [mul_comm, mul_assoc, mul_left_comm]
      exact aux_le_lem_3042 (mul_pos (pow_pos hmp 4) hLp) h'
    · calc m * aux_sym_448 ≤ m * (v 2 * L) := mul_le_mul' le_rfl h
        _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ = v 2 * E * N := by rw [h_step_9496, mul_assoc]
  have hpa : a < m * E * N := by
    rw [aux_sym_2030, hN, ha, div_lt_iff₀ (pow_pos h_step_16365 2)] at hpn
    calc a < e * E * N ^ 2 := hpn
      _ = m * E * N := by rw [h_step_47120, pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hC := le_of_valuation_derivation_lem_409 D v δ hap c hc.ne
  rw [h_step_11345, h_step_22576, h_step_5069, aux_sym_2784, hL, ha] at hC
  have h_step_14486 : v 8 ≤ v 2 := by
    rw [h_step_21241, pow_succ]
    calc v 2 ^ 2 * v 2 ≤ 1 * v 2 := mul_le_mul' (by rw [← h4]; exact h_step_25670.le) le_rfl
      _ = v 2 := one_mul _
  have hmM : m * max aux_sym_448 (v 8 * max L (a / (m * m))) ≤ v 2 * E * N := by
    rcases max_choice aux_sym_448 (v 8 * max L (a / (m * m))) with h | h <;> rw [h]
    · exact h_step_19773
    · rcases max_choice L (a / (m * m)) with h' | h' <;> rw [h']
      · calc m * (v 8 * L) ≤ m * (v 2 * L) := mul_le_mul' le_rfl (mul_le_mul' h_step_14486 le_rfl)
          _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N := by rw [h_step_9496, mul_assoc]
      · have h'' : m * (v 8 * (a / (m * m))) * m ≤ v 2 * E * N * m :=
          calc m * (v 8 * (a / (m * m))) * m ≤ m * (v 2 * (a / (m * m))) * m :=
                mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' h_step_14486 le_rfl)) le_rfl
            _ = v 2 * (a / (m * m) * (m * m)) := by simp only [mul_comm, mul_assoc, mul_left_comm]
            _ = v 2 * a := by rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hmp hmp))]
            _ ≤ v 2 * (m * E * N) := mul_le_mul' le_rfl hpa.le
            _ = v 2 * E * N * m := by simp only [mul_comm, mul_assoc, mul_left_comm]
        exact aux_le_lem_3042 hmp h''
  have aux_sym_10464 : v (aux_sym_3 D δ c 2) ≤ v 2 * m * E * N ^ 2 :=
    calc v (aux_sym_3 D δ c 2) ≤ m * m * N * max aux_sym_448 (v 8 * max L (a / (m * m))) := hC
      _ = (m * N) * (m * max aux_sym_448 (v 8 * max L (a / (m * m)))) := by
        simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (m * N) * (v 2 * E * N) := mul_le_mul' le_rfl hmM
      _ = v 2 * m * E * N ^ 2 := by rw [pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hconv : ∀ x : F, v x ≤ v 2 * m * E * N ^ 2 → v x / N ^ 3 ≤ v 2 * (e * E) := by
    intro x hx
    rw [div_le_iff₀ (pow_pos h_step_16365 3)]
    calc v x ≤ v 2 * m * E * N ^ 2 := hx
      _ = v 2 * (e * E) * N ^ 3 := by
        rw [h_step_47120, show N ^ 3 = N ^ 2 * N from pow_succ N 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]

  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h_step_41706 := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h_step_41706
    have h_step_46257 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_46257
    norm_num at h_step_41706
    linear_combination h_step_41706
  have aux_sym_8526 := eq_of_derivation_lem_194 D δ c hc3 hc.eq hD
  generalize hQ : 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = Q at aux_sym_8526
  have hrel := (hR K F v δ h2 hap).1 c hc.eq
  rw [hQ, hN] at hrel
  have h_step_28230 : v (c 0 ^ 4 - c 1 ^ 4) ≤ v 2 * N ^ 4 := by
    apply le_of_valuation_lem_474 v _ (c 1 ^ 4) (N ^ 4)
    · rw [map_pow, h_step_22576]; exact pow_le_pow_left₀ zero_le' h_step_36677 4
    · have e : (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 1 ^ 4 + 2 * c 1 ^ 4) = aux_sym_246 c := by
        simp only [aux_sym_246]; ring
      rw [e, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' h_step_36677 8))
  have h_step_8918 : v (c 3 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    apply le_of_valuation_lem_474 v _ (c 2 ^ 4) (N ^ 4)
    · exact le_of_eq (by rw [map_pow, h_step_16116])
    · have e : (c 3 ^ 4 - c 2 ^ 4) * (c 3 ^ 4 - c 2 ^ 4 + 2 * c 2 ^ 4) = -aux_sym_246 c := by
        simp only [aux_sym_246]; linear_combination hc.eq
      rw [e, Valuation.map_neg, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm,
        ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' h_step_36677 8))
  have h_step_51153 : v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    have e : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 =
        (c 0 ^ 4 - c 1 ^ 4) + (c 3 ^ 4 - c 2 ^ 4) := by ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le h_step_28230 h_step_8918)
  have hq : v ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤ v 2 * N ^ 8 := by
    rw [Valuation.map_div, map_pow, div_le_iff₀ aux_sym_3543]
    calc v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 ≤ (v 2 * N ^ 4) ^ 2 :=
          pow_le_pow_left₀ zero_le' h_step_51153 2
      _ = v 2 * N ^ 8 * v 2 := by
          rw [mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, pow_two]
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have h_step_40344 : v Q ≤ v 2 * N ^ 8 := by
    have e : Q = (Q + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) -
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := by ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le hrel hq)
  have h7 : N ^ 7 * v (aux_sym_3 D δ c 3) ≤ N ^ 7 * (v 2 * m * E * N ^ 2) := by
    have h := Valuation.map_sub v (c 3 ^ 7 * aux_sym_3 D δ c 2) (aux_sym_68 D c 0 1 * Q)
    rw [← aux_sym_8526, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, map_pow,
      h_step_16116, h_step_5069, ha] at h
    refine h.trans (max_le (mul_le_mul' le_rfl aux_sym_10464) ?_)
    calc a * v Q ≤ (m * E * N) * (v 2 * N ^ 8) := mul_le_mul' hpa.le h_step_40344
      _ = N ^ 7 * (v 2 * m * E * N ^ 2) := by
        rw [show N ^ 8 = N ^ 7 * N from pow_succ N 7, pow_two]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  have h_step_54981 : v (aux_sym_3 D δ c 3) ≤ v 2 * m * E * N ^ 2 := aux_le_lem_3650 (pow_pos h_step_16365 7) h7
  refine ⟨hB1, by rw [ha, hb]; exact hab, ?_, ?_⟩
  · rw [aux_sym_6281, hN]; exact hconv _ aux_sym_10464
  · rw [aux_sym_6281, hN]; exact hconv _ h_step_54981

theorem le_of_valuation_derivation_lem_247 (hR : AuxNs297) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : aux_sym_49 2 v δ) (c : Fin 4 → F) (hc : aux_sym_9970 D c) (hem : aux_sym v c < 1)
    (hpn : aux_sym_2030 D v c < aux_sym v c * aux_sym_2 D v c)
    (h_step_47722 : aux_sym_2658 D v δ c ≤ (v 2 * (aux_sym v c * aux_sym_2 D v c) ^ 2) ^ 2)
    (h_step_34892 : v 4 * (aux_sym v c * aux_sym_2 D v c) ^ 2 < aux_sym_6 D v c * aux_sym_2 D v c)
    (h13 : v (aux_sym_68 D c 1 3) = aux_sym_2 D v c * aux_sym_4 v c ^ 2) :
    aux_sym_5 v c ≤ v 4 * aux_sym v c ^ 8 ∧ v (aux_sym_68 D c 2 3) < v (aux_sym_68 D c 0 1) ∧
      aux_sym_6281 D v δ c 2 ≤ v 2 * (aux_sym v c * aux_sym_2 D v c) ∧ aux_sym_6281 D v δ c 3 ≤ v 2 * (aux_sym v c * aux_sym_2 D v c) :=
  le_of_valuation_derivation_lem_206 hR K F D v δ h2 hap c hc hem hpn h_step_47722 h_step_34892 h13

theorem eq_of_valuation_lem_25 {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F}
    (h : x * A = y * B + z * C) (hlt : v (z * C) < v (x * A)) (hxy : v x = v y) (hx : x ≠ 0) :
    v B = v A := by
  have e : v (y * B) = v (x * A) := by
    have e1 : y * B = x * A + -(z * C) := by linear_combination -h
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
  rw [Valuation.map_mul, Valuation.map_mul, ← hxy] at e
  exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr hx) e

theorem le_of_valuation_lem_426 {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F} {n : Γ}
    (h : x * A = y * B + z * C) (hx : v x = n) (hy : v y = n) (hz : v z = n) (hn : 0 < n) :
    v A ≤ max (v B) (v C) := by
  have e := congrArg v h
  rw [Valuation.map_mul, hx] at e
  rw [← mul_le_mul_iff_right₀ hn, e, ← max_mul_mul_left]
  calc v (y * B + z * C) ≤ max (v (y * B)) (v (z * C)) := Valuation.map_add _ _ _
    _ = max (n * v B) (n * v C) := by rw [Valuation.map_mul, Valuation.map_mul, hy, hz]

theorem eq_of_derivation_lem_507 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) {T M A B : F} (h : T = A + M + B) (hA : S.aux_sym_6643 A < S.aux_sym_6643 M)
    (hB : S.aux_sym_6643 B < S.aux_sym_6643 M) (d : S.Dir) : S.w d T = S.w d M := by
  apply Valuation.map_eq_of_sub_lt
  apply aux_lt_lem_159 S _ d
  rw [show T - M = A + B by rw [h]; ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB)

theorem eq_of_derivation_lem_611 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : aux_sym_3 D δ (aux_sym_648 c) 2 = aux_sym_3 D δ c 0 := by
  unfold aux_sym_3 aux_sym_14
  congr 1
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [aux_sym_648, Fin.succAbove, Fin.lt_def]
  ring

theorem le_of_valuation_derivation_lem_419 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (B : Γ) (aux_sym_3145 : v (aux_sym_68 D c 0 1) ≤ B)
    (h_step_32407 : v (aux_sym_68 D c 0 2) ≤ B) (h_step_12017 : v (aux_sym_68 D c 0 3) ≤ B) (h12 : v (aux_sym_68 D c 1 2) ≤ B)
    (h13 : v (aux_sym_68 D c 1 3) ≤ B) (h23 : v (aux_sym_68 D c 2 3) ≤ B) (i j : Fin 4) :
    v (aux_sym_68 D c i j) ≤ B := by
  have hsym : ∀ i j, v (aux_sym_68 D c i j) ≤ B → v (aux_sym_68 D c j i) ≤ B := fun i j h => by
    rw [show aux_sym_68 D c j i = -aux_sym_68 D c i j by simp only [aux_sym_68]; ring, Valuation.map_neg]; exact h
  have hdiag : ∀ i, v (aux_sym_68 D c i i) ≤ B := fun i => by simp [aux_sym_68]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hdiag _
    | exact aux_sym_3145 | exact h_step_32407 | exact h_step_12017 | exact h12 | exact h13 | exact h23
    | exact hsym _ _ aux_sym_3145 | exact hsym _ _ h_step_32407 | exact hsym _ _ h_step_12017
    | exact hsym _ _ h12 | exact hsym _ _ h13 | exact hsym _ _ h23

theorem le_of_valuation_lem_28 {F : Type} [Field F] (v : Valuation F Γ) {x y P Q : F} (hx : x ≠ 0)
    (hyx : v y ≤ v x) (h : v (y ^ 6 * Q) = v (x ^ 6 * P)) : v P ≤ v Q := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : 0 < v x := (Valuation.pos_iff _).mpr hx
  rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow] at h
  have : v y ^ 6 * v Q < v x ^ 6 * v P :=
    lt_of_le_of_lt (mul_le_mul_left (pow_le_pow_left₀ zero_le' hyx 6) _)
      (mul_lt_mul_of_pos_left hlt (pow_pos hx0 6))
  exact absurd h (ne_of_lt this)

theorem aux_lt_lem_843 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (h_step_34892 : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    N ^ 7 * μ ^ 2 < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc N ^ 7 * μ ^ 2 ≤ N ^ 7 * (t * E * N ^ 3) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' hμ 2) _
    _ = t ^ 2 * E ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 13 := mul_lt_mul_of_pos_right h_step_34892 (pow_pos hN 13)
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem aux_lt_lem_1243 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (h_step_34892 : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    μ ^ 2 < N * N * (E * N ^ 2) * (n * N ^ 2) := by
  calc μ ^ 2 ≤ (t * E * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hμ 2
    _ = t ^ 2 * E ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 6 := mul_lt_mul_of_pos_right h_step_34892 (pow_pos hN 6)
    _ = N * N * (E * N ^ 2) * (n * N ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem aux_lt_lem_330 {b E n N : Γ} (hlt : b * E < n) (hE : 0 < E) (hN : 0 < N) :
    E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) = b * E * (E * N ^ 13) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * (E * N ^ 13) := mul_lt_mul_of_pos_right hlt (mul_pos hE (pow_pos hN 13))
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem le_of_derivation_lem_57 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (hc : aux_sym_9970 D c)
    (hem : aux_sym S.aux_sym_6643 c = 1) (h_step_7172 : aux_sym S.aux_sym_6643 (aux_sym_648 c) = 1) (hnb : aux_sym_5 S.aux_sym_6643 c < 1)
    (hnn : aux_sym_6 D S.aux_sym_6643 c < aux_sym_2 D S.aux_sym_6643 c) (hlt : aux_sym_5 S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c < aux_sym_6 D S.aux_sym_6643 c)
    (hmi : aux_sym_6281 D S.aux_sym_6643 S.δ0 c 0 ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c ∧ aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c)
    (h_step_34892 : S.aux_sym_6643 4 * aux_sym_2 D S.aux_sym_6643 c ^ 2 < aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) (d : S.Dir) :
    aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c ≤ finsetDef_69 D (S.w d) (S.δ d) c := by
  have hn : ∀ v : Valuation F Γ,
      aux_sym_4 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => finset_eq_lem_63
  have hc0 : c 0 ≠ 0 := hc.ne 0
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have aux_sym_514 : c 2 ≠ 0 := hc.ne 2
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hneg : ∀ (v : Valuation F Γ) (i j : Fin 4), v (aux_sym_68 D c j i) = v (aux_sym_68 D c i j) := by
    intro v i j
    rw [show aux_sym_68 D c j i = -aux_sym_68 D c i j by simp only [aux_sym_68]; ring, Valuation.map_neg]
  obtain ⟨N, hN⟩ : ∃ N, aux_sym_4 S.aux_sym_6643 c = N := ⟨_, rfl⟩
  have aux_sym_6804 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_step_16365 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm aux_sym_6804)
  have h_step_51421 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = N := by
    have h := hem
    rw [aux_sym, hN] at h
    exact (div_eq_one_iff_eq aux_sym_6804).mp h
  have h_step_38127 : max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) = N := by
    have h := h_step_7172
    rw [aux_sym, eq_of_valuation_lem_301, hN] at h
    exact (div_eq_one_iff_eq aux_sym_6804).mp h
  have hbe : S.aux_sym_6643 (aux_sym_246 c) < N ^ 8 := by
    have h := hnb
    rw [aux_sym_5, hN] at h
    exact (div_lt_one₀ (pow_pos h_step_16365 8)).mp h
  have h_step_41068 : c 2 ^ 8 - c 3 ^ 8 = aux_sym_246 c := by
    simp only [aux_sym_246]; linear_combination (-1 : F) * hc.eq
  obtain ⟨h_step_25897, h_step_23923, h_step_31063⟩ := lt_of_valuation_lem_184 S.aux_sym_6643 S.small (c 0) (c 1) N hc1 h_step_51421 hbe
  obtain ⟨h_step_16116, h_step_5069, h_step_3050⟩ :=
    lt_of_valuation_lem_184 S.aux_sym_6643 S.small (c 2) (c 3) N hc3 h_step_38127 (by rw [h_step_41068]; exact hbe)
  have h_step_16741 : 0 < S.aux_sym_6643 (aux_sym_68 D c 0 1) := (Valuation.pos_iff _).mpr (hc.aux_sym_8187 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
  have hsup : ∀ i j, S.aux_sym_6643 (aux_sym_68 D c i j) ≤ S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  obtain ⟨m, h_step_20199⟩ : ∃ m, max (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (S.aux_sym_6643 (aux_sym_68 D c 2 3)) = m := ⟨_, rfl⟩
  have h_step_21668 : S.aux_sym_6643 (aux_sym_68 D c 0 1) ≤ m := h_step_20199 ▸ le_max_left _ _
  have h_step_37394 : S.aux_sym_6643 (aux_sym_68 D c 2 3) ≤ m := h_step_20199 ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le h_step_16741 h_step_21668
  have h_step_2030 : S.aux_sym_6643 (aux_sym_246 c) * S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) < m * N ^ 8 := by
    have h := hlt
    rw [aux_sym_5, aux_sym_2, aux_sym_6, hN, hr, h_step_20199, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos h_step_16365 8)
      (pow_pos h_step_16365 2)) (pow_pos h_step_16365 2), ← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have t1 : S.aux_sym_6643 (aux_sym_246 c * aux_sym_68 D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) h_step_2030
  have t2 := lt_of_valuation_lem_198 S.aux_sym_6643 (c 1) (c 3) (c 2) (aux_sym_68 D c 2 3) N m h_step_23923 h_step_5069 hc3 h_step_37394 hm h_step_16365 h_step_3050
  have aux_sym_9222 := lt_of_valuation_lem_198 S.aux_sym_6643 (c 3) (c 1) (c 0) (aux_sym_68 D c 0 1) N m h_step_5069 h_step_23923 hc1 h_step_21668 hm h_step_16365 h_step_31063
  have aux_sym_8526 : c 1 * c 3 * (c 3 ^ 6 * aux_sym_68 D c 2 3 - c 1 ^ 6 * aux_sym_68 D c 0 1) =
      aux_sym_246 c * aux_sym_68 D c 1 3 - c 1 * aux_sym_68 D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * aux_sym_68 D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination eq_of_derivation_lem_625 D c hc.eq
  have hdiff : S.aux_sym_6643 (c 3 ^ 6 * aux_sym_68 D c 2 3 - c 1 ^ 6 * aux_sym_68 D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.aux_sym_6643 (Valuation.map_sub_lt S.aux_sym_6643 t1 t2) aux_sym_9222
    rw [← aux_sym_8526, Valuation.map_mul, Valuation.map_mul, h_step_23923, h_step_5069] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have aux_sym_6589 : S.aux_sym_6643 (aux_sym_68 D c 0 1) = m ∧ S.aux_sym_6643 (aux_sym_68 D c 2 3) = m := by
    rcases lt_trichotomy (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (S.aux_sym_6643 (aux_sym_68 D c 2 3)) with h | h | h
    · exfalso
      have h_step_41393 : S.aux_sym_6643 (aux_sym_68 D c 2 3) = m := by rw [← h_step_20199, max_eq_right h.le]
      have h_step_28252 : S.aux_sym_6643 (c 1 ^ 6 * aux_sym_68 D c 0 1) < S.aux_sym_6643 (c 3 ^ 6 * aux_sym_68 D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_step_23923, h_step_5069]
        exact mul_lt_mul_of_pos_left h (pow_pos h_step_16365 6)
      rw [Valuation.map_sub_eq_of_lt_left _ h_step_28252, Valuation.map_mul, map_pow, h_step_5069, h_step_41393,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have h_step_54988 : max (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (S.aux_sym_6643 (aux_sym_68 D c 2 3)) = S.aux_sym_6643 (aux_sym_68 D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← h_step_20199, h_step_54988], by rw [← h, ← h_step_20199, h_step_54988]⟩
    · exfalso
      have h_step_50975 : S.aux_sym_6643 (aux_sym_68 D c 0 1) = m := by rw [← h_step_20199, max_eq_left h.le]
      have h_step_28252 : S.aux_sym_6643 (c 3 ^ 6 * aux_sym_68 D c 2 3) < S.aux_sym_6643 (c 1 ^ 6 * aux_sym_68 D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_step_23923, h_step_5069]
        exact mul_lt_mul_of_pos_left h (pow_pos h_step_16365 6)
      rw [Valuation.map_sub_eq_of_lt_right _ h_step_28252, Valuation.map_mul, map_pow, h_step_23923, h_step_50975,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hep : S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) = aux_sym_2 D S.aux_sym_6643 c * N ^ 2 := by
    rw [aux_sym_2, hN, hr, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
  have h_step_44291 : m = aux_sym_6 D S.aux_sym_6643 c * N ^ 2 := by
    rw [aux_sym_6, hN, h_step_20199, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
  have h_step_30287 : S.aux_sym_6643 (aux_sym_246 c) = aux_sym_5 S.aux_sym_6643 c * N ^ 8 := by
    rw [aux_sym_5, hN, div_mul_cancel₀ _ (pow_ne_zero 8 aux_sym_6804)]
  have h_step_44034 : m < S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) := by
    rw [h_step_44291, hep]; exact mul_lt_mul_of_pos_right hnn (pow_pos h_step_16365 2)
  have h_step_4308 : 0 < aux_sym_2 D S.aux_sym_6643 c := lt_of_le_of_lt zero_le' hnn
  have aux_sym_6736 : c 1 * aux_sym_68 D c 0 3 = c 0 * aux_sym_68 D c 1 3 + c 3 * aux_sym_68 D c 0 1 := by simp only [aux_sym_68]; ring
  have aux_sym_7689 : c 3 * aux_sym_68 D c 1 2 = c 2 * aux_sym_68 D c 1 3 + c 1 * aux_sym_68 D c 3 2 := by simp only [aux_sym_68]; ring
  have aux_sym_4211 : c 1 * aux_sym_68 D c 0 2 = c 0 * aux_sym_68 D c 1 2 + c 2 * aux_sym_68 D c 0 1 := by simp only [aux_sym_68]; ring
  have aux_sym_3299 : c 0 * aux_sym_68 D c 1 3 = c 1 * aux_sym_68 D c 0 3 + c 3 * aux_sym_68 D c 1 0 := by simp only [aux_sym_68]; ring
  have aux_sym_6878 : c 2 * aux_sym_68 D c 1 3 = c 3 * aux_sym_68 D c 1 2 + c 1 * aux_sym_68 D c 2 3 := by simp only [aux_sym_68]; ring
  have aux_sym_9337 : c 0 * aux_sym_68 D c 1 2 = c 1 * aux_sym_68 D c 0 2 + c 2 * aux_sym_68 D c 1 0 := by simp only [aux_sym_68]; ring
  have h_step_41911 : S.aux_sym_6643 (aux_sym_68 D c 0 3) ≤ max (S.aux_sym_6643 (aux_sym_68 D c 1 3)) m := by
    refine le_trans (le_of_valuation_lem_426 S.aux_sym_6643 aux_sym_6736 h_step_23923 h_step_25897 h_step_5069 h_step_16365) ?_
    exact max_le_max le_rfl h_step_21668
  have aux_sym_10300 : S.aux_sym_6643 (aux_sym_68 D c 1 2) ≤ max (S.aux_sym_6643 (aux_sym_68 D c 1 3)) m := by
    refine le_trans (le_of_valuation_lem_426 S.aux_sym_6643 aux_sym_7689 h_step_5069 h_step_16116 h_step_23923 h_step_16365) ?_
    rw [hneg S.aux_sym_6643 2 3]
    exact max_le_max le_rfl h_step_37394
  have h_step_50245 : S.aux_sym_6643 (aux_sym_68 D c 0 2) ≤ max (S.aux_sym_6643 (aux_sym_68 D c 1 3)) m := by
    refine le_trans (le_of_valuation_lem_426 S.aux_sym_6643 aux_sym_4211 h_step_23923 h_step_25897 h_step_16116 h_step_16365) ?_
    exact max_le aux_sym_10300 (le_trans h_step_21668 (le_max_right _ _))
  have aux_sym_3246 := le_of_valuation_derivation_lem_419 D S.aux_sym_6643 c (max (S.aux_sym_6643 (aux_sym_68 D c 1 3)) m)
    (le_trans h_step_21668 (le_max_right _ _)) h_step_50245 h_step_41911 aux_sym_10300 (le_max_left _ _)
    (le_trans h_step_37394 (le_max_right _ _))
  have h_step_35559 : S.aux_sym_6643 (aux_sym_68 D c 1 3) = aux_sym_2 D S.aux_sym_6643 c * N ^ 2 := by
    rw [← hep]
    refine le_antisymm (hsup 1 3) ?_
    rcases le_max_iff.mp (aux_sym_3246 r.1 r.2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h h_step_44034) (lt_irrefl _)
  rw [hep] at h_step_44034
  have h_step_28252 : S.aux_sym_6643 (c 1 * aux_sym_68 D c 2 3) < S.aux_sym_6643 (c 2 * aux_sym_68 D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_step_23923, h_step_16116, aux_sym_6589.2, h_step_35559]
    exact mul_lt_mul_of_pos_left h_step_44034 h_step_16365
  have h_step_32520 : S.aux_sym_6643 (aux_sym_68 D c 1 2) = aux_sym_2 D S.aux_sym_6643 c * N ^ 2 :=
    (eq_of_valuation_lem_25 S.aux_sym_6643 aux_sym_6878 h_step_28252 (h_step_16116.trans h_step_5069.symm) aux_sym_514).trans h_step_35559
  have h_step_38473 : S.w d (c 0) = S.w d (c 1) :=
    Valuation.map_eq_of_sub_lt _ (aux_lt_lem_159 S (lt_of_valuation_lem_90 S.aux_sym_6643 _ _ hc1 h_step_31063) d)
  have h_step_17125 : S.w d (c 2) = S.w d (c 3) :=
    Valuation.map_eq_of_sub_lt _ (aux_lt_lem_159 S (lt_of_valuation_lem_90 S.aux_sym_6643 _ _ hc3 h_step_3050) d)
  have h_step_13577 : S.aux_sym_6643 (c 3 * aux_sym_68 D c 1 0) < S.aux_sym_6643 (c 0 * aux_sym_68 D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_step_5069, h_step_25897, hneg S.aux_sym_6643 0 1, aux_sym_6589.1, h_step_35559]
    exact mul_lt_mul_of_pos_left h_step_44034 h_step_16365
  have h_step_18747 : S.aux_sym_6643 (c 2 * aux_sym_68 D c 1 0) < S.aux_sym_6643 (c 0 * aux_sym_68 D c 1 2) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_step_16116, h_step_25897, hneg S.aux_sym_6643 0 1, aux_sym_6589.1, h_step_32520]
    exact mul_lt_mul_of_pos_left h_step_44034 h_step_16365
  have h_step_34769 : S.w d (aux_sym_68 D c 0 3) = S.w d (aux_sym_68 D c 1 3) :=
    eq_of_valuation_lem_25 (S.w d) aux_sym_3299 (aux_lt_lem_159 S h_step_13577 d) h_step_38473 hc0
  have h_step_19828 : S.w d (aux_sym_68 D c 1 2) = S.w d (aux_sym_68 D c 1 3) :=
    eq_of_valuation_lem_25 (S.w d) aux_sym_6878 (aux_lt_lem_159 S h_step_28252 d) h_step_17125 aux_sym_514
  have h_step_31242 : S.w d (aux_sym_68 D c 0 2) = S.w d (aux_sym_68 D c 1 2) :=
    eq_of_valuation_lem_25 (S.w d) aux_sym_9337 (aux_lt_lem_159 S h_step_18747 d) h_step_38473 hc0
  have h_step_20470 : S.w d (aux_sym_68 D c 0 1) < S.w d (aux_sym_68 D c 1 3) :=
    aux_lt_lem_159 S (by rw [aux_sym_6589.1, h_step_35559]; exact h_step_44034) d
  have h_step_39985 : S.w d (aux_sym_68 D c 2 3) < S.w d (aux_sym_68 D c 1 3) :=
    aux_lt_lem_159 S (by rw [aux_sym_6589.2, h_step_35559]; exact h_step_44034) d
  have h_step_42768 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D c q.1 q.2)) =
      S.w d (aux_sym_68 D c 1 3) := by
    refine le_antisymm (Finset.sup_le fun q _ => ?_)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D c q.1 q.2))
        (Finset.mem_univ (1, 3)))
    exact le_of_valuation_derivation_lem_419 D (S.w d) c _ h_step_20470.le (h_step_31242.trans h_step_19828).le h_step_34769.le h_step_19828.le le_rfl
      h_step_39985.le q.1 q.2
  have h_step_5438 : 0 < aux_sym_4 (S.w d) c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_54753 : aux_sym_2 D (S.w d) c * aux_sym_4 (S.w d) c ^ 2 = S.w d (aux_sym_68 D c 1 3) := by
    rw [aux_sym_2, h_step_42768, div_mul_cancel₀ _ (pow_ne_zero 2 h_step_5438.ne')]
  have h_step_51996 : aux_sym_6 D (S.w d) c * aux_sym_4 (S.w d) c ^ 2 =
      max (S.w d (aux_sym_68 D c 0 1)) (S.w d (aux_sym_68 D c 2 3)) := by
    rw [aux_sym_6, div_mul_cancel₀ _ (pow_ne_zero 2 h_step_5438.ne')]
  have h_step_24047 : S.w d (c 3 ^ 6 * aux_sym_68 D c 2 3) = S.w d (c 1 ^ 6 * aux_sym_68 D c 0 1) :=
    Valuation.map_eq_of_sub_lt _ (aux_lt_lem_159 S (by
      rw [Valuation.map_mul, map_pow, h_step_23923, aux_sym_6589.1, mul_comm (N ^ 6) m]; exact hdiff) d)
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_step_48767 : S.aux_sym_6643 4 ≤ 1 := by simpa using le_of_valuation_lem_146 S.aux_sym_6643 4
  have h_step_21241 : S.aux_sym_6643 8 ≤ S.aux_sym_6643 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 4 ≤ S.aux_sym_6643 2 * 1 := mul_le_mul_right h_step_48767 _
      _ = S.aux_sym_6643 2 := mul_one _
  have h_step_53620 : ∀ k, aux_sym_6281 D S.aux_sym_6643 S.δ0 c k ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c →
      S.aux_sym_6643 (aux_sym_3 D (S.δ d) c k) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c * N ^ 3 := by
    intro k hk
    rw [aux_sym_6281, hN, div_le_iff₀ (pow_pos h_step_16365 3)] at hk
    have hB := le_of_valuation_derivation_lem_44 D S.aux_sym_6643 S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
    rw [hN] at hB
    have e : aux_sym_3 D (S.δ d) c k = aux_sym_3 D S.δ0 c k + (aux_sym_3 D (S.δ d) c k - aux_sym_3 D S.δ0 c k) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le hk ?_)
    calc _ ≤ S.aux_sym_6643 8 * (aux_sym_2 D S.aux_sym_6643 c * N ^ 3) := hB
      _ ≤ S.aux_sym_6643 2 * (aux_sym_2 D S.aux_sym_6643 c * N ^ 3) := mul_le_mul_left h_step_21241 _
      _ = S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c * N ^ 3 := (mul_assoc _ _ _).symm
  have h_step_20609 := h_step_53620 0 hmi.1
  have h_step_50010 := h_step_53620 2 hmi.2
  have h4 : S.aux_sym_6643 4 = S.aux_sym_6643 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_step_29876 : S.aux_sym_6643 2 ^ 2 * aux_sym_2 D S.aux_sym_6643 c ^ 2 < aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c := by
    rw [← h4]; exact h_step_34892
  have hlast : S.aux_sym_6643 (aux_sym_68 D c 1 3) * (S.aux_sym_6643 (aux_sym_246 c) * N * S.aux_sym_6643 (aux_sym_68 D c 1 3)) <
      S.aux_sym_6643 (aux_sym_68 D c 1 3) * (N ^ 8 * N * m) := by
    rw [h_step_35559, h_step_30287, h_step_44291]
    exact aux_lt_lem_330 hlt h_step_4308 h_step_16365
  obtain ⟨aux_sym_10849, h_step_3918⟩ : ∃ aux_sym_10849, aux_sym_4 (S.w d) c = aux_sym_10849 := ⟨_, rfl⟩
  rw [h_step_3918] at h_step_5438 h_step_54753 h_step_51996
  have h_step_17314 : ∀ k, aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c) ≤ finsetDef_69 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) (Finset.mem_univ k)
  rcases lt_trichotomy (S.w d (c 1)) (S.w d (c 3)) with h | h | h
  ·
    have aux_sym_4271 : S.w d (c 3) = aux_sym_10849 := by
      rw [← h_step_3918, hn, h_step_38473, h_step_17125, max_self, max_self, max_eq_right h.le]
    have aux_sym_8526 : auxDef_6083 D (S.δ d) c * c 2 ^ 14 = c 0 ^ 7 * aux_sym_3 D (S.δ d) c 2 ^ 2 +
        aux_sym_68 D c 1 3 * (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1) + aux_sym_68 D c 1 3 * (aux_sym_246 c * c 0 * aux_sym_68 D c 1 3) := by
      rw [auxDef_6083, div_mul_cancel₀ _ (pow_ne_zero 14 aux_sym_514)]; ring
    have hA : S.aux_sym_6643 (c 0 ^ 7 * aux_sym_3 D (S.δ d) c 2 ^ 2) <
        S.aux_sym_6643 (aux_sym_68 D c 1 3 * (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_step_25897, h_step_16116, h_step_5069, h_step_35559, aux_sym_6589.1, h_step_44291]
      exact aux_lt_lem_843 h_step_50010 h_step_29876 h_step_16365
    have hB : S.aux_sym_6643 (aux_sym_68 D c 1 3 * (aux_sym_246 c * c 0 * aux_sym_68 D c 1 3)) <
        S.aux_sym_6643 (aux_sym_68 D c 1 3 * (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_step_25897, h_step_16116, h_step_5069, aux_sym_6589.1]
      exact hlast
    have hT := eq_of_derivation_lem_507 S aux_sym_8526 hA hB d
    have h_step_16059 : S.w d (aux_sym_68 D c 2 3) ≤ S.w d (aux_sym_68 D c 0 1) :=
      le_of_valuation_lem_28 (S.w d) hc3 h.le h_step_24047.symm
    have h_step_13830 : aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 0 c) = aux_sym_10849 * S.w d (auxDef_6083 D (S.δ d) c) := by
      have hk : aux_sym_634 0 c = c := rfl
      have h_step_51736 : ¬ S.w d (c 0) = aux_sym_4 (S.w d) c := by
        rw [h_step_3918, ← aux_sym_4271, h_step_38473]; exact ne_of_lt h
      have h2' : S.w d (c 2) = aux_sym_4 (S.w d) c := by rw [h_step_3918, ← aux_sym_4271, h_step_17125]
      rw [hk, aux_sym_8363, if_neg h_step_51736, if_pos h2', h_step_3918]
    refine le_trans ?_ (h_step_17314 0)
    rw [h_step_13830, ← mul_le_mul_iff_left₀ (pow_pos h_step_5438 13)]
    calc aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c * aux_sym_10849 ^ 13
        = (aux_sym_6 D (S.w d) c * aux_sym_10849 ^ 2) * (aux_sym_2 D (S.w d) c * aux_sym_10849 ^ 2) * aux_sym_10849 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (aux_sym_68 D c 0 1)) (S.w d (aux_sym_68 D c 2 3)) * S.w d (aux_sym_68 D c 1 3) * aux_sym_10849 ^ 9 := by
          rw [h_step_51996, h_step_54753]
      _ ≤ S.w d (aux_sym_68 D c 0 1) * S.w d (aux_sym_68 D c 1 3) * aux_sym_10849 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le le_rfl h_step_16059) _) _
      _ = S.w d (aux_sym_68 D c 1 3 * (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_step_17125, aux_sym_4271]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (auxDef_6083 D (S.δ d) c * c 2 ^ 14) := hT.symm
      _ = aux_sym_10849 * S.w d (auxDef_6083 D (S.δ d) c) * aux_sym_10849 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_step_17125, aux_sym_4271]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = aux_sym_10849 := by
      rw [← h_step_3918, hn, h_step_38473, h_step_17125, max_self, max_self, h, max_self]
    have aux_sym_8526 : aux_decl_519 D (S.δ d) c * c 0 ^ 7 = aux_sym_3 D (S.δ d) c 0 ^ 2 +
        c 1 * c 2 * aux_sym_68 D c 1 3 * aux_sym_68 D c 2 3 + 0 := by
      rw [aux_decl_519, div_mul_cancel₀ _ (pow_ne_zero 7 hc0)]; ring
    have hA : S.aux_sym_6643 (aux_sym_3 D (S.δ d) c 0 ^ 2) < S.aux_sym_6643 (c 1 * c 2 * aux_sym_68 D c 1 3 * aux_sym_68 D c 2 3) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_step_23923, h_step_16116, h_step_35559, aux_sym_6589.2, h_step_44291]
      exact aux_lt_lem_1243 h_step_20609 h_step_29876 h_step_16365
    have hB : S.aux_sym_6643 (0 : F) < S.aux_sym_6643 (c 1 * c 2 * aux_sym_68 D c 1 3 * aux_sym_68 D c 2 3) := by
      rw [Valuation.map_zero]; exact lt_of_le_of_lt zero_le' hA
    have hT := eq_of_derivation_lem_507 S aux_sym_8526 hA hB d
    have h_step_16059 : S.w d (aux_sym_68 D c 0 1) ≤ S.w d (aux_sym_68 D c 2 3) :=
      le_of_valuation_lem_28 (S.w d) hc1 h.ge h_step_24047
    have h_step_13830 : aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 0 c) = aux_sym_10849 * S.w d (aux_decl_519 D (S.δ d) c) := by
      have hk : aux_sym_634 0 c = c := rfl
      have h_step_51736 : S.w d (c 0) = aux_sym_4 (S.w d) c := by rw [h_step_3918, ← hN1, h_step_38473]
      rw [hk, aux_sym_8363, if_pos h_step_51736, h_step_3918]
    refine le_trans ?_ (h_step_17314 0)
    rw [h_step_13830, ← mul_le_mul_iff_left₀ (pow_pos h_step_5438 6)]
    calc aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c * aux_sym_10849 ^ 6
        = (aux_sym_6 D (S.w d) c * aux_sym_10849 ^ 2) * (aux_sym_2 D (S.w d) c * aux_sym_10849 ^ 2) * aux_sym_10849 ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (aux_sym_68 D c 0 1)) (S.w d (aux_sym_68 D c 2 3)) * S.w d (aux_sym_68 D c 1 3) * aux_sym_10849 ^ 2 := by
          rw [h_step_51996, h_step_54753]
      _ ≤ S.w d (aux_sym_68 D c 2 3) * S.w d (aux_sym_68 D c 1 3) * aux_sym_10849 ^ 2 :=
          mul_le_mul_left (mul_le_mul_left (max_le h_step_16059 le_rfl) _) _
      _ = S.w d (c 1 * c 2 * aux_sym_68 D c 1 3 * aux_sym_68 D c 2 3) := by
          simp only [Valuation.map_mul]
          rw [h_step_17125, ← h, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (aux_decl_519 D (S.δ d) c * c 0 ^ 7) := hT.symm
      _ = aux_sym_10849 * S.w d (aux_decl_519 D (S.δ d) c) * aux_sym_10849 ^ 6 := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_step_38473, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = aux_sym_10849 := by
      rw [← h_step_3918, hn, h_step_38473, h_step_17125, max_self, max_self, max_eq_left h.le]
    have aux_sym_8526 : auxDef_6083 D (S.δ d) (aux_sym_648 c) * c 0 ^ 14 = c 2 ^ 7 * aux_sym_3 D (S.δ d) c 0 ^ 2 +
        aux_sym_68 D c 3 1 * (c 0 ^ 8 * c 1 * aux_sym_68 D c 2 3) + aux_sym_68 D c 3 1 * (aux_sym_246 c * c 2 * aux_sym_68 D c 3 1) := by
      have e : auxDef_6083 D (S.δ d) (aux_sym_648 c) = (c 2 ^ 7 * aux_sym_3 D (S.δ d) c 0 ^ 2 + aux_sym_68 D c 3 1 *
          (c 0 ^ 8 * c 1 * aux_sym_68 D c 2 3 + aux_sym_246 c * c 2 * aux_sym_68 D c 3 1)) / c 0 ^ 14 := by
        rw [auxDef_6083, eq_of_derivation_lem_611, ← h_step_41068]; rfl
      rw [e, div_mul_cancel₀ _ (pow_ne_zero 14 hc0)]; ring
    have hA : S.aux_sym_6643 (c 2 ^ 7 * aux_sym_3 D (S.δ d) c 0 ^ 2) <
        S.aux_sym_6643 (aux_sym_68 D c 3 1 * (c 0 ^ 8 * c 1 * aux_sym_68 D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.aux_sym_6643 1 3, h_step_25897, h_step_23923, h_step_16116, h_step_35559, aux_sym_6589.2, h_step_44291]
      exact aux_lt_lem_843 h_step_20609 h_step_29876 h_step_16365
    have hB : S.aux_sym_6643 (aux_sym_68 D c 3 1 * (aux_sym_246 c * c 2 * aux_sym_68 D c 3 1)) <
        S.aux_sym_6643 (aux_sym_68 D c 3 1 * (c 0 ^ 8 * c 1 * aux_sym_68 D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.aux_sym_6643 1 3, h_step_25897, h_step_23923, h_step_16116, aux_sym_6589.2]
      exact hlast
    have hT := eq_of_derivation_lem_507 S aux_sym_8526 hA hB d
    have h_step_16059 : S.w d (aux_sym_68 D c 0 1) ≤ S.w d (aux_sym_68 D c 2 3) :=
      le_of_valuation_lem_28 (S.w d) hc1 h.le h_step_24047
    have h_step_13830 : aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 2 c) = aux_sym_10849 * S.w d (auxDef_6083 D (S.δ d) (aux_sym_648 c)) := by
      have hk : aux_sym_634 2 c = aux_sym_648 c := rfl
      have h_step_51736 : ¬ S.w d (aux_sym_648 c 0) = aux_sym_4 (S.w d) (aux_sym_648 c) := by
        rw [eq_of_valuation_lem_301, h_step_3918, ← hN1]
        show ¬ S.w d (c 2) = S.w d (c 1)
        rw [h_step_17125]; exact ne_of_lt h
      have h2' : S.w d (aux_sym_648 c 2) = aux_sym_4 (S.w d) (aux_sym_648 c) := by
        rw [eq_of_valuation_lem_301, h_step_3918, ← hN1]
        exact h_step_38473
      rw [hk, aux_sym_8363, if_neg h_step_51736, if_pos h2', eq_of_valuation_lem_301, h_step_3918]
    refine le_trans ?_ (h_step_17314 2)
    rw [h_step_13830, ← mul_le_mul_iff_left₀ (pow_pos h_step_5438 13)]
    calc aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c * aux_sym_10849 ^ 13
        = (aux_sym_6 D (S.w d) c * aux_sym_10849 ^ 2) * (aux_sym_2 D (S.w d) c * aux_sym_10849 ^ 2) * aux_sym_10849 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (aux_sym_68 D c 0 1)) (S.w d (aux_sym_68 D c 2 3)) * S.w d (aux_sym_68 D c 1 3) * aux_sym_10849 ^ 9 := by
          rw [h_step_51996, h_step_54753]
      _ ≤ S.w d (aux_sym_68 D c 2 3) * S.w d (aux_sym_68 D c 1 3) * aux_sym_10849 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le h_step_16059 le_rfl) _) _
      _ = S.w d (aux_sym_68 D c 3 1 * (c 0 ^ 8 * c 1 * aux_sym_68 D c 2 3)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [hneg (S.w d) 1 3, h_step_38473, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (auxDef_6083 D (S.δ d) (aux_sym_648 c) * c 0 ^ 14) := hT.symm
      _ = aux_sym_10849 * S.w d (auxDef_6083 D (S.δ d) (aux_sym_648 c)) * aux_sym_10849 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_step_38473, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem eq_of_derivation_lem_108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) :
    c 3 * (aux_sym_68 D c 0 3 - aux_sym_68 D c 0 2) = c 0 * aux_sym_68 D c 2 3 - (c 2 - c 3) * aux_sym_68 D c 0 3 ∧
      c 3 * (aux_sym_68 D c 1 2 - aux_sym_68 D c 1 3) = (c 2 - c 3) * aux_sym_68 D c 1 3 - c 1 * aux_sym_68 D c 2 3 := by
  constructor <;> simp only [aux_sym_68] <;> ring

theorem aux_lt_lem_532 {x y N M : Γ} (hx : x < N) (hy : y ≤ M) (hM : 0 < M) :
    x * y < N * M :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hM)

theorem eq_of_valuation_derivation_lem_176 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N M : Γ) (h3 : v (c 3) = N) (h0 : v (c 0) < N)
    (h1 : v (c 1) < N) (h23 : v (c 2 - c 3) < N) (hM : ∀ i j, v (aux_sym_68 D c i j) ≤ M)
    (aux_sym_3145 : v (aux_sym_68 D c 0 1) < M) (h_step_13305 : v (aux_sym_68 D c 2 3) < M) (i j : Fin 4)
    (hij : v (aux_sym_68 D c i j) = M) : v (aux_sym_68 D c 0 2) = M ∨ v (aux_sym_68 D c 1 3) = M := by
  have hMp : 0 < M := lt_of_le_of_lt zero_le' aux_sym_3145
  have hsym : ∀ i j, v (aux_sym_68 D c j i) = v (aux_sym_68 D c i j) := fun i j => by
    rw [show aux_sym_68 D c j i = -aux_sym_68 D c i j by simp only [aux_sym_68]; ring, Valuation.map_neg]
  have hdiag : ∀ i, aux_sym_68 D c i i = 0 := fun i => by simp only [aux_sym_68]; ring
  obtain ⟨r1, r2⟩ := eq_of_derivation_lem_108 D c
  have hlt : ∀ x y : F, v (c 3 * (x - y)) < N * M → v (x - y) < M := fun x y h => by
    rw [Valuation.map_mul, h3] at h; exact lt_of_mul_lt_mul_left h zero_le'
  have h_step_54770 : v (aux_sym_68 D c 0 3 - aux_sym_68 D c 0 2) < M := hlt _ _ (by
    rw [r1]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact aux_lt_lem_532 h0 h_step_13305.le hMp)
      (by rw [Valuation.map_mul]; exact aux_lt_lem_532 h23 (hM 0 3) hMp))
  have h_step_46467 : v (aux_sym_68 D c 1 2 - aux_sym_68 D c 1 3) < M := hlt _ _ (by
    rw [r2]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact aux_lt_lem_532 h23 (hM 1 3) hMp)
      (by rw [Valuation.map_mul]; exact aux_lt_lem_532 h1 h_step_13305.le hMp))
  have h_step_9971 : v (aux_sym_68 D c 0 3) = M → v (aux_sym_68 D c 0 2) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact h_step_54770)
  have h_step_50904 : v (aux_sym_68 D c 1 2) = M → v (aux_sym_68 D c 1 3) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact h_step_46467)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
  all_goals first
    | exact Or.inl hij | exact Or.inr hij
    | exact Or.inl (by rw [← hsym]; exact hij) | exact Or.inr (by rw [← hsym]; exact hij)
    | exact Or.inl (h_step_9971 hij) | exact Or.inr (h_step_50904 hij)
    | exact Or.inl (h_step_9971 (by rw [← hsym]; exact hij))
    | exact Or.inr (h_step_50904 (by rw [← hsym]; exact hij))
    | (exfalso; rw [hdiag, map_zero] at hij; exact absurd hij (ne_of_lt hMp))
    | (exfalso; exact absurd hij (ne_of_lt aux_sym_3145)) | (exfalso; exact absurd hij (ne_of_lt h_step_13305))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt aux_sym_3145))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt h_step_13305))

theorem aux_lt_lem_921 {t e E n : Γ} (ht : t ≤ 1) (he : e ≤ 1)
    (h_step_34892 : t ^ 2 * (e * E) ^ 2 < n * E) : e ^ 7 * max (t * (e * E)) (t ^ 3 * E) ^ 2 < E * n := by
  rw [mul_comm E n]
  refine lt_of_le_of_lt ?_ h_step_34892
  rcases le_total (t * (e * E)) (t ^ 3 * E) with h | h
  · rw [max_eq_right h]
    have e1 : e ^ 7 * (t ^ 3 * E) ^ 2 = (e ^ 5 * t ^ 4) * (t ^ 2 * (e * E) ^ 2) := by
      simp only [mul_pow, ← pow_mul]
      rw [show e ^ 7 = e ^ 5 * e ^ 2 by rw [← pow_add],
        show t ^ (3 * 2) = t ^ 4 * t ^ 2 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1]
    exact mul_le_of_le_one_left zero_le' (mul_le_one' (pow_le_one' he 5) (pow_le_one' ht 4))
  · rw [max_eq_left h, mul_pow, ← mul_assoc, mul_comm (e ^ 7)]
    rw [show t ^ 2 * e ^ 7 * (e * E) ^ 2 = e ^ 7 * (t ^ 2 * (e * E) ^ 2) by
      simp only [mul_comm, mul_left_comm, mul_assoc]]
    exact mul_le_of_le_one_left zero_le' (pow_le_one' he 7)

theorem aux_lt_lem_543 {t e E n : Γ} (he : e ≤ 1) (h_step_34892 : t ^ 2 * (e * E) ^ 2 < n * E) :
    t ^ 2 * e ^ 8 * E < n := by
  have h1 : t ^ 2 * e ^ 2 * E < n := by
    have e1 : t ^ 2 * (e * E) ^ 2 = t ^ 2 * e ^ 2 * E * E := by
      rw [mul_pow, sq E]; simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1] at h_step_34892
    exact lt_of_mul_lt_mul_right h_step_34892 zero_le'
  refine lt_of_le_of_lt ?_ h1
  refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
  exact pow_le_pow_right_of_le_one' he (by norm_num)

theorem of_derivation_lem_105 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (δ : F → F) (c : Fin 4 → F) (d : S.Dir) (N e E n : Γ) (hN : 0 < N)
    (hE : 0 < E) (he : e ≤ 1) (h0 : S.aux_sym_6643 (c 0) ≤ e * N) (h2 : S.aux_sym_6643 (c 2) = N)
    (h3 : S.aux_sym_6643 (c 3) = N)
    (hmi : S.aux_sym_6643 (aux_sym_3 D δ c 2) ≤ max (S.aux_sym_6643 2 * (e * E)) (S.aux_sym_6643 2 ^ 3 * E) * N ^ 3)
    (hP : S.aux_sym_6643 (aux_sym_68 D c 1 3) = E * N ^ 2) (hQ : S.aux_sym_6643 (aux_sym_68 D c 0 1) = n * N ^ 2)
    (hB : S.aux_sym_6643 (aux_sym_246 c) ≤ S.aux_sym_6643 2 ^ 2 * e ^ 8 * N ^ 8)
    (h_step_34892 : S.aux_sym_6643 2 ^ 2 * (e * E) ^ 2 < n * E) :
    S.w d (auxDef_6083 D δ c) =
      S.w d (aux_sym_68 D c 1 3 * (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1)) / S.w d (c 2) ^ 14 := by
  have ht : S.aux_sym_6643 2 ≤ 1 := S.small.le
  have hnum : auxDef_6083 D δ c = (c 0 ^ 7 * aux_sym_3 D δ c 2 ^ 2 + (aux_sym_68 D c 1 3 * (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1) +
      aux_sym_68 D c 1 3 * (aux_sym_246 c * c 0 * aux_sym_68 D c 1 3))) / c 2 ^ 14 := by
    simp only [auxDef_6083]; ring
  have hY : S.aux_sym_6643 (aux_sym_68 D c 1 3 * (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1)) = E * N ^ 2 * (N ^ 11 * n) := by
    simp only [Valuation.map_mul, map_pow, hP, h2, h3, hQ]
    rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_step_29946 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hX : S.aux_sym_6643 (c 0 ^ 7 * aux_sym_3 D δ c 2 ^ 2) <
      S.aux_sym_6643 (aux_sym_68 D c 1 3 * (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1)) := by
    rw [hY, Valuation.map_mul, map_pow, map_pow]
    have e1 : (e * N) ^ 7 * (max (S.aux_sym_6643 2 * (e * E)) (S.aux_sym_6643 2 ^ 3 * E) * N ^ 3) ^ 2 =
        e ^ 7 * max (S.aux_sym_6643 2 * (e * E)) (S.aux_sym_6643 2 ^ 3 * E) ^ 2 * N ^ 13 := by
      rw [mul_pow, mul_pow, ← pow_mul, show N ^ 13 = N ^ 7 * N ^ (3 * 2) by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    have e2 : E * N ^ 2 * (N ^ 11 * n) = E * n * N ^ 13 := by
      rw [show N ^ 13 = N ^ 2 * N ^ 11 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    calc S.aux_sym_6643 (c 0) ^ 7 * S.aux_sym_6643 (aux_sym_3 D δ c 2) ^ 2
        ≤ (e * N) ^ 7 * (max (S.aux_sym_6643 2 * (e * E)) (S.aux_sym_6643 2 ^ 3 * E) * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le' h0 7) (pow_le_pow_left₀ zero_le' hmi 2)
      _ < E * N ^ 2 * (N ^ 11 * n) := by
          rw [e1, e2]
          exact mul_lt_mul_of_pos_right (aux_lt_lem_921 ht he h_step_34892) (pow_pos hN 13)
  have aux_sym_5944 : S.aux_sym_6643 (aux_sym_68 D c 1 3 * (aux_sym_246 c * c 0 * aux_sym_68 D c 1 3)) <
      S.aux_sym_6643 (aux_sym_68 D c 1 3 * (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1)) := by
    rw [hY, Valuation.map_mul, hP]
    refine mul_lt_mul_of_pos_left ?_ h_step_29946
    rw [Valuation.map_mul, Valuation.map_mul, hP]
    have hx0 : S.aux_sym_6643 (c 0) ≤ N := le_trans h0 (mul_le_of_le_one_left zero_le' he)
    calc S.aux_sym_6643 (aux_sym_246 c) * S.aux_sym_6643 (c 0) * (E * N ^ 2) ≤ S.aux_sym_6643 (aux_sym_246 c) * (N * (E * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' hx0 le_rfl)
      _ ≤ S.aux_sym_6643 2 ^ 2 * e ^ 8 * N ^ 8 * (N * (E * N ^ 2)) :=
          mul_le_mul' hB le_rfl
      _ = S.aux_sym_6643 2 ^ 2 * e ^ 8 * E * N ^ 11 := by
          rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ < N ^ 11 * n := by
          rw [mul_comm (N ^ 11)]
          exact mul_lt_mul_of_pos_right (aux_lt_lem_543 he h_step_34892) (pow_pos hN 11)
  have h_step_37235 := aux_lt_lem_159 S hX d
  have h_step_38057 := aux_lt_lem_159 S aux_sym_5944 d
  have h_step_4428 := Valuation.map_add_eq_of_lt_left (S.w d) h_step_38057
  rw [hnum, Valuation.map_div, map_pow, Valuation.map_add_eq_of_lt_right _ (by rw [h_step_4428]; exact h_step_37235),
    h_step_4428]

theorem eq_of_derivation_lem_166 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : aux_sym_3 D δ (aux_sym_634 1 c) 2 = -aux_sym_3 D δ c 3 := by
  simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_634, Fin.succAbove]
  ring

theorem le_of_derivation_lem_47 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (hc : aux_sym_9970 D c) (k : Fin 4) (d : S.Dir) (x : Γ)
    (h : aux_sym_6281 D S.aux_sym_6643 S.δ0 c k ≤ S.aux_sym_6643 2 * x) :
    S.aux_sym_6643 (aux_sym_3 D (S.δ d) c k) ≤
      max (S.aux_sym_6643 2 * x) (S.aux_sym_6643 2 ^ 3 * aux_sym_2 D S.aux_sym_6643 c) * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hB := le_of_valuation_derivation_lem_44 D S.aux_sym_6643 S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
  have hN : 0 < aux_sym_4 S.aux_sym_6643 c := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.ne 0))
    (Finset.le_sup (f := fun i => S.aux_sym_6643 (c i)) (Finset.mem_univ 0))
  have h_step_21241 : S.aux_sym_6643 8 = S.aux_sym_6643 2 ^ 3 := by rw [← map_pow]; norm_num
  have h0 : S.aux_sym_6643 (aux_sym_3 D S.δ0 c k) ≤ S.aux_sym_6643 2 * x * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
    rw [aux_sym_6281, div_le_iff₀ (pow_pos hN 3)] at h; exact h
  rw [h_step_21241, ← mul_assoc] at hB
  have e : aux_sym_3 D (S.δ d) c k = aux_sym_3 D S.δ0 c k + (aux_sym_3 D (S.δ d) c k - aux_sym_3 D S.δ0 c k) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · exact le_trans h0 (mul_le_mul' (le_max_left _ _) le_rfl)
  · exact le_trans hB (mul_le_mul' (le_max_right _ _) le_rfl)

theorem aux_eq_lem_9024 (N M p : Γ) (hN : N ≠ 0) :
    p / N ^ 2 * (M / N ^ 2) = N * (M * (N ^ 8 * N * p) / N ^ 14) := by
  rw [div_mul_div_comm, mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hN)
    (pow_ne_zero _ hN)) (pow_ne_zero _ hN)]
  rw [show N ^ 14 = N * (N ^ 8 * N) * (N ^ 2 * N ^ 2) by
    rw [← pow_succ, ← pow_succ', ← pow_add, ← pow_add]]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem le_of_derivation_lem_129 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (hc : aux_sym_9970 D c)
    (hem : aux_sym S.aux_sym_6643 c < 1) (hpn : aux_sym_2030 D S.aux_sym_6643 c < aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c)
    (hnb : aux_sym_5 S.aux_sym_6643 c ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 c ^ 8) (h23 : S.aux_sym_6643 (aux_sym_68 D c 2 3) < S.aux_sym_6643 (aux_sym_68 D c 0 1))
    (hmi : aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 ≤ S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ∧
      aux_sym_6281 D S.aux_sym_6643 S.δ0 c 3 ≤ S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c))
    (h_step_34892 : S.aux_sym_6643 4 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 < aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) (d : S.Dir) :
    aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c ≤ finsetDef_69 D (S.w d) (S.δ d) c := by
  have h_step_38869 := hc.ne 3
  obtain ⟨h3, h_step_56180⟩ := eq_of_derivation_lem_268 S c hc hem
  obtain ⟨N, hN⟩ : ∃ N, aux_sym_4 S.aux_sym_6643 c = N := ⟨_, rfl⟩
  have aux_sym_6804 : N ≠ 0 := by rw [← hN, ← h3]; exact (Valuation.ne_zero_iff _).mpr h_step_38869
  have h_step_16365 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm aux_sym_6804)
  rw [hN] at h3
  obtain ⟨e, he⟩ : ∃ e, aux_sym S.aux_sym_6643 c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, aux_sym_2 D S.aux_sym_6643 c = E := ⟨_, rfl⟩
  have h_step_16449 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = e * N := by
    rw [← he, aux_sym, hN, div_mul_cancel₀ _ aux_sym_6804]
  rw [he, hE] at hpn hmi h_step_34892
  rw [he] at hnb hem
  have h0 : S.aux_sym_6643 (c 0) ≤ e * N := h_step_16449 ▸ le_max_left _ _
  have h1 : S.aux_sym_6643 (c 1) ≤ e * N := h_step_16449 ▸ le_max_right _ _
  have heN : e * N < N := mul_lt_of_lt_one_left h_step_16365 hem
  have h_step_41068 : c 2 ^ 8 - c 3 ^ 8 = aux_sym_246 c := by simp only [aux_sym_246]; linear_combination (-1 : F) * hc.eq
  have h4 : S.aux_sym_6643 4 = S.aux_sym_6643 2 ^ 2 := by rw [← map_pow]; norm_num
  have hB : S.aux_sym_6643 (aux_sym_246 c) ≤ S.aux_sym_6643 2 ^ 2 * e ^ 8 * N ^ 8 := by
    rw [aux_sym_5, hN, div_le_iff₀ (pow_pos h_step_16365 8), h4] at hnb; exact hnb
  have hB1 : S.aux_sym_6643 (aux_sym_246 c) < N ^ 8 := lt_of_le_of_lt hB (mul_lt_of_lt_one_left (pow_pos h_step_16365 8)
      (lt_of_le_of_lt (mul_le_of_le_one_right zero_le' (pow_le_one' hem.le 8))
        (pow_lt_one₀ zero_le' S.small (by norm_num))))
  have h_step_22545 : S.aux_sym_6643 (c 2) ≤ N := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.aux_sym_6643 (c i)) (Finset.mem_univ 2)
  obtain ⟨h2, -, h_step_3050⟩ := lt_of_valuation_lem_184 S.aux_sym_6643 S.small (c 2) (c 3) N h_step_38869
    (by rw [h3, max_eq_right h_step_22545]) (by rw [h_step_41068]; exact hB1)
  have hsub : S.aux_sym_6643 (c 2 - c 3) < S.aux_sym_6643 (c 3) := lt_of_valuation_lem_90 S.aux_sym_6643 _ _ h_step_38869 h_step_3050
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
  have aux_sym_7333 : S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) = E * N ^ 2 := by
    rw [← hE, aux_sym_2, hr, hN, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
  have h_step_25019 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D c i j) ≤ E * N ^ 2 := fun i j => by
    rw [← aux_sym_7333]
    exact (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hr
  obtain ⟨n, hn⟩ : ∃ n, aux_sym_2030 D S.aux_sym_6643 c = n := ⟨_, rfl⟩
  have hQ : S.aux_sym_6643 (aux_sym_68 D c 0 1) = n * N ^ 2 := by
    rw [← hn, aux_sym_2030, hN, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
  have hnn : aux_sym_6 D S.aux_sym_6643 c = n := by rw [aux_sym_6, max_eq_left h23.le, ← hn, aux_sym_2030]
  rw [hnn, h4] at h_step_34892
  rw [hn] at hpn
  have h_step_36968 : 0 < E := by
    have hpos := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.aux_sym_8187 0 1 (by decide))) (h_step_25019 0 1)
    refine lt_of_le_of_ne zero_le' fun h => ?_
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have h_step_16741 : S.aux_sym_6643 (aux_sym_68 D c 0 1) < S.aux_sym_6643 (aux_sym_68 D c r.1 r.2) := by
    rw [hQ, aux_sym_7333]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le' hem.le))
      (pow_pos h_step_16365 2)
  have aux_sym_6653 : S.w d (c 0) < aux_sym_4 (S.w d) c := by
    rw [← h_step_56180 d]; exact aux_lt_lem_159 S (by rw [h3]; exact lt_of_le_of_lt h0 heN) d
  have aux_sym_1538 : S.w d (c 1) < aux_sym_4 (S.w d) c := by
    rw [← h_step_56180 d]; exact aux_lt_lem_159 S (by rw [h3]; exact lt_of_le_of_lt h1 heN) d
  have aux_sym_5488 : S.w d (c 2) = aux_sym_4 (S.w d) c := by
    rw [← h_step_56180 d]; exact Valuation.map_eq_of_sub_lt _ (aux_lt_lem_159 S hsub d)
  have h_step_27315 : S.w d (c 2 - c 3) < aux_sym_4 (S.w d) c := by rw [← h_step_56180 d]; exact aux_lt_lem_159 S hsub d
  obtain ⟨aux_sym_3555, -, hrd⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D c q.1 q.2))
  have h_step_42768 : ∀ i j, S.w d (aux_sym_68 D c i j) ≤ S.w d (aux_sym_68 D c aux_sym_3555.1 aux_sym_3555.2) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hrd
  have h_step_38473 : S.w d (aux_sym_68 D c 0 1) < S.w d (aux_sym_68 D c aux_sym_3555.1 aux_sym_3555.2) :=
    lt_of_lt_of_le (aux_lt_lem_159 S h_step_16741 d) (h_step_42768 _ _)
  have h_step_39985 : S.w d (aux_sym_68 D c 2 3) < S.w d (aux_sym_68 D c 0 1) := aux_lt_lem_159 S h23 d
  have h_step_22216 := eq_of_valuation_derivation_lem_176 D (S.w d) c _ _ (h_step_56180 d) aux_sym_6653 aux_sym_1538 h_step_27315 h_step_42768 h_step_38473
    (h_step_39985.trans h_step_38473) aux_sym_3555.1 aux_sym_3555.2 rfl
  have h_step_27684 : ∀ i j, S.w d (aux_sym_68 D c i j) = S.w d (aux_sym_68 D c aux_sym_3555.1 aux_sym_3555.2) →
      S.aux_sym_6643 (aux_sym_68 D c i j) = E * N ^ 2 := by
    intro i j h
    refine le_antisymm (h_step_25019 i j) (not_lt.mp fun hlt => ?_)
    rw [← aux_sym_7333] at hlt
    have := lt_of_lt_of_le (aux_lt_lem_159 S hlt d) (h_step_42768 _ _)
    rw [h] at this
    exact lt_irrefl _ this
  have h_step_5438 : aux_sym_4 (S.w d) c ≠ 0 := by
    rw [← h_step_56180 d]; exact (Valuation.ne_zero_iff _).mpr h_step_38869
  have h_step_20067 : ∀ k, aux_sym_6281 D S.aux_sym_6643 S.δ0 c k ≤ S.aux_sym_6643 2 * (e * E) →
      S.aux_sym_6643 (aux_sym_3 D (S.δ d) c k) ≤ max (S.aux_sym_6643 2 * (e * E)) (S.aux_sym_6643 2 ^ 3 * E) * N ^ 3 := by
    intro k hk
    have := le_of_derivation_lem_47 S c hc k d _ hk
    rwa [hE, hN] at this
  rw [aux_sym_6, max_eq_left h_step_39985.le, aux_sym_2, hrd]
  rcases h_step_22216 with h_step_3859 | h_step_39048
  · have hk : aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 1 c) ≤ finsetDef_69 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) (Finset.mem_univ 1)
    refine le_trans (le_of_eq ?_) hk
    rw [eq_of_valuation_derivation_lem_150, valuationDerivationDef_6, eq_of_valuation_lem_278]
    split_ifs with ha hb
    · exact absurd (show S.w d (c 1) = aux_sym_4 (S.w d) c from ha) (ne_of_lt aux_sym_1538)
    · have hm : S.aux_sym_6643 (aux_sym_3 D (S.δ d) (aux_sym_634 1 c) 2) ≤
          max (S.aux_sym_6643 2 * (e * E)) (S.aux_sym_6643 2 ^ 3 * E) * N ^ 3 := by
        rw [eq_of_derivation_lem_166, Valuation.map_neg]; exact h_step_20067 3 hmi.2
      have hQ' : S.aux_sym_6643 (aux_sym_68 D (aux_sym_634 1 c) 0 1) = n * N ^ 2 := by
        show S.aux_sym_6643 (aux_sym_68 D c 1 0) = _
        rw [← hQ, show aux_sym_68 D c 1 0 = -aux_sym_68 D c 0 1 by simp only [aux_sym_68]; ring, Valuation.map_neg]
      have hB' : S.aux_sym_6643 (aux_sym_246 (aux_sym_634 1 c)) ≤ S.aux_sym_6643 2 ^ 2 * e ^ 8 * N ^ 8 := by
        show S.aux_sym_6643 (c 1 ^ 8 - c 0 ^ 8) ≤ _
        rw [show c 1 ^ 8 - c 0 ^ 8 = -aux_sym_246 c by simp only [aux_sym_246]; ring, Valuation.map_neg]
        exact hB
      rw [of_derivation_lem_105 S (S.δ d) (aux_sym_634 1 c) d N e E n h_step_16365 h_step_36968 hem.le h1 h3 h2 hm
        (h_step_27684 0 2 h_step_3859) hQ' hB' h_step_34892]
      have aux_sym_2418 : S.w d (aux_sym_68 D (aux_sym_634 1 c) 1 3) = S.w d (aux_sym_68 D c aux_sym_3555.1 aux_sym_3555.2) := h_step_3859
      have aux_sym_1855 : S.w d (aux_sym_68 D (aux_sym_634 1 c) 0 1) = S.w d (aux_sym_68 D c 0 1) := by
        show S.w d (aux_sym_68 D c 1 0) = _
        rw [show aux_sym_68 D c 1 0 = -aux_sym_68 D c 0 1 by simp only [aux_sym_68]; ring, Valuation.map_neg]
      have e2 : S.w d (aux_sym_634 1 c 2) = aux_sym_4 (S.w d) c := h_step_56180 d
      have aux_sym_7858 : S.w d (aux_sym_634 1 c 3) = aux_sym_4 (S.w d) c := aux_sym_5488
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, aux_sym_2418, aux_sym_1855, e2, aux_sym_7858]
      exact aux_eq_lem_9024 _ _ _ h_step_5438
    · exact absurd (show S.w d (c 3) = aux_sym_4 (S.w d) c from h_step_56180 d) hb
  · have hk : aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 0 c) ≤ finsetDef_69 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) (Finset.mem_univ 0)
    have aux_sym_6142 : aux_sym_8363 D (S.w d) (S.δ d) c ≤ finsetDef_69 D (S.w d) (S.δ d) c := hk
    refine le_trans (le_of_eq ?_) aux_sym_6142
    rw [eq_of_valuation_derivation_lem_150, valuationDerivationDef_6]
    split_ifs with ha hb
    · exact absurd ha (ne_of_lt aux_sym_6653)
    · rw [of_derivation_lem_105 S (S.δ d) c d N e E n h_step_16365 h_step_36968 hem.le h0 h2 h3 (h_step_20067 2 hmi.1)
        (h_step_27684 1 3 h_step_39048) hQ hB h_step_34892]
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_step_39048, aux_sym_5488, h_step_56180 d]
      exact aux_eq_lem_9024 _ _ _ h_step_5438

theorem eq_zero_of_derivation_lem_81 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j k : Fin 4) :
    c i * aux_sym_68 D c j k - c j * aux_sym_68 D c i k + c k * aux_sym_68 D c i j = 0 := by
  simp only [aux_sym_68]; ring

theorem eq_of_valuation_derivation_lem_239 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    u (aux_sym_68 D c j i) = u (aux_sym_68 D c i j) := by
  rw [show aux_sym_68 D c j i = -aux_sym_68 D c i j by simp only [aux_sym_68]; ring, Valuation.map_neg]

theorem eq_zero_of_derivation_lem_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i : Fin 4) : aux_sym_68 D c i i = 0 := by
  simp only [aux_sym_68]; ring

theorem le_of_valuation_derivation_lem_106 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (X : Γ)
    (aux_sym_3145 : u (aux_sym_68 D c 0 1) ≤ X) (h12 : u (aux_sym_68 D c 1 2) ≤ X) (h13 : u (aux_sym_68 D c 1 3) ≤ X)
    (h23 : u (aux_sym_68 D c 2 3) ≤ X) (h_step_32407 : u (aux_sym_68 D c 0 2) ≤ X) (h_step_12017 : u (aux_sym_68 D c 0 3) ≤ X) :
    ∀ q : Fin 4 × Fin 4, u (aux_sym_68 D c q.1 q.2) ≤ X := by
  have h_step_12413 : ∀ i j, u (aux_sym_68 D c j i) = u (aux_sym_68 D c i j) := eq_of_valuation_derivation_lem_239 D u c
  have hd : ∀ i, u (aux_sym_68 D c i i) ≤ X := fun i => by rw [eq_zero_of_derivation_lem_47]; simp
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hd _
    | exact aux_sym_3145 | exact h_step_32407 | exact h_step_12017 | exact h12 | exact h13 | exact h23
    | exact (h_step_12413 0 1).trans_le aux_sym_3145 | exact (h_step_12413 0 2).trans_le h_step_32407
    | exact (h_step_12413 0 3).trans_le h_step_12017 | exact (h_step_12413 1 2).trans_le h12
    | exact (h_step_12413 1 3).trans_le h13 | exact (h_step_12413 2 3).trans_le h23

theorem le_of_valuation_derivation_lem_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hm : 0 < aux_sym w c) (hE : 0 < aux_sym_2 D w c)
    (h_step_47722 : aux_sym_2658 D w δ c ≤ (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2) :
    aux_sym_5 w c ≤ w 4 * aux_sym w c ^ 8 := by
  have hpos : aux_sym_7 D w c ≤ aux_sym_2658 D w δ c := by
    unfold aux_sym_2658; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  by_contra hb
  rw [not_le] at hb
  have aux_sym_989 : 0 < aux_sym_5 w c := lt_of_le_of_lt zero_le' hb
  simp only [aux_sym_7] at hpos
  rw [max_eq_left hb.le] at hpos
  have key : aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 ≤
      (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2 * (aux_sym w c ^ 4 * aux_sym_5 w c) := by
    rw [← div_le_iff₀ (mul_pos (pow_pos hm 4) aux_sym_989)]
    exact le_trans hpos h_step_47722
  have : aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 < aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 := by
    calc aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2
        ≤ (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2 * (aux_sym w c ^ 4 * aux_sym_5 w c) := key
      _ = (w 4 * aux_sym w c ^ 8) * aux_sym_2 D w c ^ 4 * aux_sym_5 w c := by
          rw [h4]; simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ < aux_sym_5 w c * aux_sym_2 D w c ^ 4 * aux_sym_5 w c := by
          refine mul_lt_mul_of_pos_right ?_ aux_sym_989
          exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
      _ = aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact lt_irrefl _ this

theorem eq_of_derivation_lem_323 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    auxDef_6083 D δ (aux_sym_634 1 c) = (-(aux_sym_68 D c 0 2 * (c 3 ^ 8 * c 2 * aux_sym_68 D c 0 1)) +
      (c 1 ^ 7 * aux_sym_3 D δ c 3 ^ 2 - aux_sym_68 D c 0 2 * (aux_sym_246 c * c 1 * aux_sym_68 D c 0 2))) / c 3 ^ 14 := by
  have hmi : aux_sym_3 D δ (aux_sym_634 1 c) 2 = -aux_sym_3 D δ c 3 := by
    simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, aux_sym_634, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [auxDef_6083, hmi]
  simp only [aux_sym_634, aux_sym_246, aux_sym_68]
  simp
  ring

theorem eq_of_derivation_lem_92 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    aux_decl_519 D δ (aux_sym_634 3 c) = (aux_sym_3 D δ c 3 ^ 2 + c 2 * c 1 * aux_sym_68 D c 0 2 * aux_sym_68 D c 0 1) / c 3 ^ 7 := by
  have hmi : aux_sym_3 D δ (aux_sym_634 3 c) 0 = -aux_sym_3 D δ c 3 := by
    simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, aux_sym_634, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [aux_decl_519, hmi]
  simp only [aux_sym_634, aux_sym_68]
  simp
  ring

theorem le_of_derivation_lem_139 (hR : AuxNs297) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (hc : aux_sym_9970 D c)
    (hem : aux_sym S.aux_sym_6643 c < 1) (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 c)
    (h_step_47722 : aux_sym_2658 D S.aux_sym_6643 S.δ0 c ≤ (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2) ^ 2)
    (h_step_34892 : S.aux_sym_6643 4 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 < aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c)
    (h13 : S.aux_sym_6643 (aux_sym_68 D c 1 3) < aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) (d : S.Dir)
    (h_step_29834 : aux_sym_644 D (S.w d) (S.δ d) c)
    (hd : ¬ aux_sym_2658 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (aux_sym (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2) ^ 2) :
    aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c ≤ finsetDef_69 D (S.w d) (S.δ d) c := by
  have := aux_lem_30977 (K := K) (F := F)
  have aux_sym_8036 : ∀ i, c i ≠ 0 := hc.ne
  have hpos : ∀ (u : Valuation F Γ) {x : F}, x ≠ 0 → 0 < u x :=
    fun u x hx => (Valuation.pos_iff _).mpr hx
  obtain ⟨h3, h_step_37123⟩ := eq_of_derivation_lem_268 S c hc hem
  have h2 : S.aux_sym_6643 2 < 1 := S.small
  obtain ⟨N, hN⟩ : ∃ N, aux_sym_4 S.aux_sym_6643 c = N := ⟨_, rfl⟩
  rw [hN] at h3
  have h_step_16365 : 0 < N := h3 ▸ hpos _ (aux_sym_8036 3)
  have aux_sym_6804 : N ≠ 0 := h_step_16365.ne'
  have hle : ∀ i, S.aux_sym_6643 (c i) ≤ N := fun i =>
    hN ▸ Finset.le_sup (f := fun i => S.aux_sym_6643 (c i)) (Finset.mem_univ i)
  obtain ⟨μ, hμ⟩ : ∃ μ, max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = μ := ⟨_, rfl⟩
  have h_step_3203 : aux_sym S.aux_sym_6643 c = μ / N := by rw [aux_sym, hN, hμ]
  have h_step_50151 : μ < N := by have h := hem; rwa [h_step_3203, div_lt_one₀ h_step_16365] at h
  have hμp : 0 < μ := hμ ▸ lt_of_lt_of_le (hpos _ (aux_sym_8036 0)) (le_max_left _ _)
  obtain ⟨E, hE⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2)) = E :=
    ⟨_, rfl⟩
  have h_step_46342 : aux_sym_2 D S.aux_sym_6643 c = E / N ^ 2 := by rw [aux_sym_2, hN, hE]
  have h_step_15903 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D c i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_36968 : 0 < E := lt_of_lt_of_le (hpos _ (hc.aux_sym_8187 0 2 (by decide))) (h_step_15903 0 2)
  have hN2 : 0 < N ^ 2 := pow_pos h_step_16365 2
  have hbe : S.aux_sym_6643 (aux_sym_246 c) ≤ S.aux_sym_6643 4 * μ ^ 8 := by
    have h := le_of_valuation_derivation_lem_102 D S.aux_sym_6643 S.δ0 c (by rw [h_step_3203]; exact div_pos hμp h_step_16365)
      (by rw [h_step_46342]; exact div_pos h_step_36968 hN2) h_step_47722
    rw [aux_sym_5, hN, h_step_3203] at h
    field_simp at h

    exact h
  have h4 : S.aux_sym_6643 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, Valuation.map_mul]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 2 ≤ S.aux_sym_6643 2 * 1 := mul_le_mul' le_rfl h2.le
      _ = S.aux_sym_6643 2 := mul_one _
      _ < 1 := h2
  have h_step_18870 : 0 < S.aux_sym_6643 4 := hpos _ (by norm_num)
  have h_step_9451 : S.aux_sym_6643 (aux_sym_246 c) < μ ^ 8 := lt_of_le_of_lt hbe (by
    calc S.aux_sym_6643 4 * μ ^ 8 < 1 * μ ^ 8 := mul_lt_mul_of_pos_right h4 (pow_pos hμp 8)
      _ = μ ^ 8 := one_mul _)
  obtain ⟨h_step_18758, h_step_29418, -⟩ := lt_of_valuation_lem_184 S.aux_sym_6643 h2 (c 0) (c 1) μ (aux_sym_8036 1) hμ h_step_9451
  have h_step_1456 : c 2 ^ 8 - c 3 ^ 8 = aux_sym_246 c := by
    simp only [aux_sym_246]; linear_combination (-1 : F) * hc.eq
  have h_step_6539 : S.aux_sym_6643 (aux_sym_246 c) < N ^ 8 := lt_trans h_step_9451 (pow_lt_pow_left₀ h_step_50151 zero_le (by norm_num))
  have h_step_38127 : max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) = N := by rw [h3]; exact max_eq_right (hle 2)
  obtain ⟨h_step_16116, -, -⟩ :=
    lt_of_valuation_lem_184 S.aux_sym_6643 h2 (c 2) (c 3) N (aux_sym_8036 3) h_step_38127 (by rw [h_step_1456]; exact h_step_6539)
  have h_step_27543 := hq
  rw [aux_sym_644, if_pos hem] at h_step_27543
  have h_step_30487 : S.aux_sym_6643 (aux_sym_68 D c 0 1) < E := by
    have h := lt_of_lt_of_le h_step_27543.1
      (le_of_le_of_eq (mul_le_mul' hem.le le_rfl) (one_mul (aux_sym_2 D S.aux_sym_6643 c)))
    rw [aux_sym_2030, hN, h_step_46342] at h
    field_simp at h
    exact h
  have h_step_50697 : S.aux_sym_6643 (aux_sym_68 D c 1 3) < E := by
    rw [h_step_46342, hN, div_mul_cancel₀ _ hN2.ne'] at h13; exact h13
  have h_step_29876 : S.aux_sym_6643 4 * μ ^ 2 * E <
      max (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (S.aux_sym_6643 (aux_sym_68 D c 2 3)) * N ^ 2 := by
    have h := h_step_34892
    rw [h_step_3203, h_step_46342, aux_sym_6, hN] at h
    field_simp at h

    rwa [mul_comm (N ^ 2)] at h
  have h_step_16741 : 0 < S.aux_sym_6643 (aux_sym_68 D c 0 1) := hpos _ (hc.aux_sym_8187 0 1 (by decide))
  have hI2 := eq_of_derivation_lem_625 D c hc.eq
  have h23 : S.aux_sym_6643 (aux_sym_68 D c 2 3) < S.aux_sym_6643 (aux_sym_68 D c 0 1) := by
    by_contra aux_sym_1561
    rw [not_lt] at aux_sym_1561
    rw [max_eq_right aux_sym_1561] at h_step_29876
    have h_step_13305 : 0 < S.aux_sym_6643 (aux_sym_68 D c 2 3) := lt_of_lt_of_le h_step_16741 aux_sym_1561
    have hL : S.aux_sym_6643 (c 2 ^ 7 * c 1 * aux_sym_68 D c 2 3) = N ^ 7 * μ * S.aux_sym_6643 (aux_sym_68 D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, h_step_16116, h_step_29418]
    have hA : S.aux_sym_6643 (c 0 ^ 7 * c 3 * aux_sym_68 D c 0 1) < N ^ 7 * μ * S.aux_sym_6643 (aux_sym_68 D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, h_step_18758, h3]
      calc μ ^ 7 * N * S.aux_sym_6643 (aux_sym_68 D c 0 1) ≤ μ ^ 7 * N * S.aux_sym_6643 (aux_sym_68 D c 2 3) := mul_le_mul' le_rfl aux_sym_1561
        _ < N ^ 7 * μ * S.aux_sym_6643 (aux_sym_68 D c 2 3) := by
          apply mul_lt_mul_of_pos_right _ h_step_13305
          calc μ ^ 7 * N = μ ^ 6 * (μ * N) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
            _ < N ^ 6 * (μ * N) := mul_lt_mul_of_pos_right
                (pow_lt_pow_left₀ h_step_50151 zero_le (by norm_num)) (mul_pos hμp h_step_16365)
            _ = N ^ 7 * μ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hB : S.aux_sym_6643 (aux_sym_246 c * aux_sym_68 D c 1 3) ≤ S.aux_sym_6643 4 * μ ^ 8 * E := by
      rw [Valuation.map_mul]; exact mul_le_mul' hbe (h_step_15903 1 3)
    have hsum : c 2 ^ 7 * c 1 * aux_sym_68 D c 2 3 = c 0 ^ 7 * c 3 * aux_sym_68 D c 0 1 + aux_sym_246 c * aux_sym_68 D c 1 3 := by
      linear_combination hI2
    have hL2 : N ^ 7 * μ * S.aux_sym_6643 (aux_sym_68 D c 2 3) ≤ S.aux_sym_6643 4 * μ ^ 8 * E := by
      have h := Valuation.map_add S.aux_sym_6643 (c 0 ^ 7 * c 3 * aux_sym_68 D c 0 1) (aux_sym_246 c * aux_sym_68 D c 1 3)
      rw [← hsum, hL] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hA)
      · exact le_trans h hB
    have hX : S.aux_sym_6643 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.aux_sym_6643 4 * μ ^ 2 * E * μ ^ 6 := by
      calc S.aux_sym_6643 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.aux_sym_6643 (aux_sym_68 D c 2 3) * N ^ 2 * (N ^ 5 * μ) :=
            mul_lt_mul_of_pos_right h_step_29876 (mul_pos (pow_pos h_step_16365 5) hμp)
        _ = N ^ 7 * μ * S.aux_sym_6643 (aux_sym_68 D c 2 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ S.aux_sym_6643 4 * μ ^ 8 * E := hL2
        _ = S.aux_sym_6643 4 * μ ^ 2 * E * μ ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hY : μ ^ 6 < N ^ 5 * μ := by
      calc μ ^ 6 = μ ^ 5 * μ := pow_succ _ _
        _ < N ^ 5 * μ := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_step_50151 zero_le (by norm_num)) hμp
    exact absurd (lt_of_mul_lt_mul_left hX zero_le) (not_lt.mpr hY.le)
  rw [max_eq_left h23.le] at h_step_29876
  have h_step_46018 : S.aux_sym_6643 (aux_sym_68 D c 2 3) < E := h23.trans h_step_30487
  have h_step_40551 : S.aux_sym_6643 (aux_sym_68 D c 1 2) < E := by
    have e : c 3 * aux_sym_68 D c 1 2 = c 2 * aux_sym_68 D c 1 3 - c 1 * aux_sym_68 D c 2 3 := by
      linear_combination eq_zero_of_derivation_lem_81 D c 1 2 3
    have h : S.aux_sym_6643 (c 3 * aux_sym_68 D c 1 2) < N * E := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [Valuation.map_mul, h_step_16116]; exact mul_lt_mul_of_pos_left h_step_50697 h_step_16365
      · rw [Valuation.map_mul, h_step_29418]
        calc μ * S.aux_sym_6643 (aux_sym_68 D c 2 3) ≤ N * S.aux_sym_6643 (aux_sym_68 D c 2 3) := mul_le_mul' h_step_50151.le le_rfl
          _ < N * E := mul_lt_mul_of_pos_left h_step_46018 h_step_16365
    rw [Valuation.map_mul, h3] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_step_52040 : S.aux_sym_6643 (c 2 * aux_sym_68 D c 0 3 - c 3 * aux_sym_68 D c 0 2) < N * E := by
    have e : c 2 * aux_sym_68 D c 0 3 - c 3 * aux_sym_68 D c 0 2 = c 0 * aux_sym_68 D c 2 3 := by
      linear_combination -(eq_zero_of_derivation_lem_81 D c 0 2 3)
    rw [e, Valuation.map_mul, h_step_18758]
    calc μ * S.aux_sym_6643 (aux_sym_68 D c 2 3) ≤ N * S.aux_sym_6643 (aux_sym_68 D c 2 3) := mul_le_mul' h_step_50151.le le_rfl
      _ < N * E := mul_lt_mul_of_pos_left h_step_46018 h_step_16365
  have h_step_34382 : S.aux_sym_6643 (aux_sym_68 D c 0 2) = E := by
    rcases (h_step_15903 0 3).lt_or_eq with h_step_55005 | h_step_50955
    · rcases (h_step_15903 0 2).lt_or_eq with h_step_34124 | h_step_42147
      · exfalso
        obtain ⟨X, hX⟩ : ∃ X, max (max (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (S.aux_sym_6643 (aux_sym_68 D c 1 2)))
            (max (S.aux_sym_6643 (aux_sym_68 D c 1 3)) (max (S.aux_sym_6643 (aux_sym_68 D c 2 3))
              (max (S.aux_sym_6643 (aux_sym_68 D c 0 2)) (S.aux_sym_6643 (aux_sym_68 D c 0 3))))) = X := ⟨_, rfl⟩
        have hXE : X < E := hX ▸ max_lt (max_lt h_step_30487 h_step_40551)
          (max_lt h_step_50697 (max_lt h_step_46018 (max_lt h_step_34124 h_step_55005)))
        have hs : E ≤ X := hE ▸ Finset.sup_le fun q _ => le_of_valuation_derivation_lem_106 D S.aux_sym_6643 c X
          (hX ▸ le_max_of_le_left (le_max_left _ _)) (hX ▸ le_max_of_le_left (le_max_right _ _))
          (hX ▸ le_max_of_le_right (le_max_left _ _))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) q
        exact lt_irrefl _ (lt_of_le_of_lt hs hXE)
      · exact h_step_42147
    · have h1 : S.aux_sym_6643 (c 2 * aux_sym_68 D c 0 3) = N * E := by rw [Valuation.map_mul, h_step_16116, h_step_50955]
      have h2' := Valuation.map_eq_of_sub_lt S.aux_sym_6643 (x :=     c 2 * aux_sym_68 D c 0 3) (y := c 3 * aux_sym_68 D c 0 2)
        (by rw [h1, ← Valuation.map_neg, neg_sub]; exact         h_step_52040)
      rw [Valuation.map_mul, h3, h1] at h2'
      exact mul_left_cancel₀ aux_sym_6804 h2'

  have aux_sym_5488 : S.w d 2 < 1 := by rw [eq_of_derivation_lem_286]; exact S.small
  obtain ⟨aux_sym_10849, h_step_3918⟩ : ∃ aux_sym_10849, aux_sym_4 (S.w d) c = aux_sym_10849 := ⟨_, rfl⟩
  have h_step_2630 : S.w d (c 3) = aux_sym_10849 := (h_step_37123 d).trans h_step_3918
  have h_step_32900 : 0 < aux_sym_10849 := h_step_2630 ▸ hpos _ (aux_sym_8036 3)
  have h_step_11342 : ∀ i, S.w d (c i) ≤ aux_sym_10849 := fun i =>
    h_step_3918 ▸ Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ i)
  have h_step_32641 : S.w d (c 2 ^ 8 - c 3 ^ 8) < aux_sym_10849 ^ 8 := by
    rw [← h_step_2630, ← map_pow]
    apply aux_lt_lem_159 S _ d
    rw [h_step_1456, map_pow, h3]; exact h_step_6539
  obtain ⟨h_step_38452, -, -⟩ := lt_of_valuation_lem_184 (S.w d) aux_sym_5488 (c 2) (c 3) aux_sym_10849 (aux_sym_8036 3)
    (by rw [h_step_2630]; exact max_eq_right (h_step_11342 2)) h_step_32641
  have h_step_26893 : S.w d (c 1) < aux_sym_10849 := by
    rw [← h_step_2630]; apply aux_lt_lem_159 S _ d; rw [h_step_29418, h3]; exact h_step_50151
  have h_step_38473 : S.w d (aux_sym_68 D c 0 1) < S.w d (aux_sym_68 D c 0 2) := aux_lt_lem_159 S (h_step_30487.trans_eq h_step_34382.symm) d
  have h_step_19828 : S.w d (aux_sym_68 D c 1 2) < S.w d (aux_sym_68 D c 0 2) := aux_lt_lem_159 S (h_step_40551.trans_eq h_step_34382.symm) d
  have h_step_19556 : S.w d (aux_sym_68 D c 1 3) < S.w d (aux_sym_68 D c 0 2) := aux_lt_lem_159 S (h_step_50697.trans_eq h_step_34382.symm) d
  have h_step_17125 : S.w d (aux_sym_68 D c 2 3) < S.w d (aux_sym_68 D c 0 2) := aux_lt_lem_159 S (h_step_46018.trans_eq h_step_34382.symm) d
  have h_step_34769 : S.w d (aux_sym_68 D c 0 3) = S.w d (aux_sym_68 D c 0 2) := by
    have hlt : S.w d (c 2 * aux_sym_68 D c 0 3 - c 3 * aux_sym_68 D c 0 2) < S.w d (c 3 * aux_sym_68 D c 0 2) := by
      apply aux_lt_lem_159 S _ d
      rw [Valuation.map_mul, h3, h_step_34382]; exact h_step_52040
    have h := Valuation.map_eq_of_sub_lt (S.w d) hlt
    rw [Valuation.map_mul, Valuation.map_mul, h_step_38452, h_step_2630] at h
    exact mul_left_cancel₀ h_step_32900.ne' h
  have h_step_54753 : aux_sym_2 D (S.w d) c ≤ S.w d (aux_sym_68 D c 0 2) / aux_sym_10849 ^ 2 := by
    rw [aux_sym_2, h_step_3918]
    exact div_le_div_of_nonneg_right (Finset.sup_le fun q _ => le_of_valuation_derivation_lem_106 D (S.w d) c _
      h_step_38473.le h_step_19828.le h_step_19556.le h_step_17125.le le_rfl h_step_34769.le q) zero_le
  have h_step_51996 : aux_sym_6 D (S.w d) c = S.w d (aux_sym_68 D c 0 1) / aux_sym_10849 ^ 2 := by
    rw [aux_sym_6, h_step_3918, max_eq_left (aux_lt_lem_159 S h23 d).le]
  have hLHS : aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c ≤
      S.w d (aux_sym_68 D c 0 1) / aux_sym_10849 ^ 2 * (S.w d (aux_sym_68 D c 0 2) / aux_sym_10849 ^ 2) := by
    rw [h_step_51996]; exact mul_le_mul' le_rfl h_step_54753
  have h_step_33569 : ∀ k, aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c) ≤ finsetDef_69 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) (Finset.mem_univ k)
  have aux_sym_6640 : aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 1 c) = aux_sym_10849 * S.w d (auxDef_6083 D (S.δ d) (aux_sym_634 1 c)) := by
    rw [eq_of_valuation_derivation_lem_150, eq_of_valuation_lem_278, h_step_3918, valuationDerivationDef_6, eq_of_valuation_lem_278, h_step_3918,
      if_neg (show ¬ S.w d (aux_sym_634 1 c 0) = aux_sym_10849 from h_step_26893.ne),
      if_pos (show S.w d (aux_sym_634 1 c 2) = aux_sym_10849 from h_step_2630)]
  have aux_sym_9068 : aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 3 c) = aux_sym_10849 * S.w d (aux_decl_519 D (S.δ d) (aux_sym_634 3 c)) := by
    rw [eq_of_valuation_derivation_lem_150, eq_of_valuation_lem_278, h_step_3918, valuationDerivationDef_6, eq_of_valuation_lem_278, h_step_3918,
      if_pos (show S.w d (aux_sym_634 3 c 0) = aux_sym_10849 from h_step_2630)]

  obtain ⟨m, hm⟩ : ∃ m, aux_sym_3 D (S.δ d) c 3 = m := ⟨_, rfl⟩
  have aux_sym_7333 : S.aux_sym_6643 (-(aux_sym_68 D c 0 2 * (c 3 ^ 8 * c 2 * aux_sym_68 D c 0 1))) =
      E * (N ^ 8 * N * S.aux_sym_6643 (aux_sym_68 D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h3,
      h_step_16116, h_step_34382]
  have h_step_33150 : S.w d (-(aux_sym_68 D c 0 2 * (c 3 ^ 8 * c 2 * aux_sym_68 D c 0 1))) =
      S.w d (aux_sym_68 D c 0 2) * (aux_sym_10849 ^ 8 * aux_sym_10849 * S.w d (aux_sym_68 D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_step_2630,
      h_step_38452]
  by_cases h_step_49023 : S.aux_sym_6643 (c 1 ^ 7 * m ^ 2) < S.aux_sym_6643 (-(aux_sym_68 D c 0 2 * (c 3 ^ 8 * c 2 * aux_sym_68 D c 0 1)))
  ·
    have aux_sym_2947 : S.aux_sym_6643 (aux_sym_68 D c 0 2 * (aux_sym_246 c * c 1 * aux_sym_68 D c 0 2)) <
        S.aux_sym_6643 (-(aux_sym_68 D c 0 2 * (c 3 ^ 8 * c 2 * aux_sym_68 D c 0 1))) := by
      rw [aux_sym_7333, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, h_step_34382, h_step_29418]
      apply mul_lt_mul_of_pos_left _ h_step_36968
      calc S.aux_sym_6643 (aux_sym_246 c) * μ * E ≤ S.aux_sym_6643 4 * μ ^ 8 * μ * E :=
            mul_le_mul' (mul_le_mul' hbe le_rfl) le_rfl
        _ = S.aux_sym_6643 4 * μ ^ 2 * E * μ ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ < S.aux_sym_6643 (aux_sym_68 D c 0 1) * N ^ 2 * μ ^ 7 := mul_lt_mul_of_pos_right h_step_29876 (pow_pos hμp 7)
        _ ≤ S.aux_sym_6643 (aux_sym_68 D c 0 1) * N ^ 2 * N ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h_step_50151.le 7)
        _ = N ^ 8 * N * S.aux_sym_6643 (aux_sym_68 D c 0 1) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h_step_12408 : S.aux_sym_6643 (c 1 ^ 7 * m ^ 2 - aux_sym_68 D c 0 2 * (aux_sym_246 c * c 1 * aux_sym_68 D c 0 2)) <
        S.aux_sym_6643 (-(aux_sym_68 D c 0 2 * (c 3 ^ 8 * c 2 * aux_sym_68 D c 0 1))) :=
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_step_49023 aux_sym_2947)
    have h_step_47027 := aux_lt_lem_159 S h_step_12408 d
    have hnum := Valuation.map_eq_of_sub_lt (S.w d)
      (x := -(aux_sym_68 D c 0 2 * (c 3 ^ 8 * c 2 * aux_sym_68 D c 0 1)))
      (y := -(aux_sym_68 D c 0 2 * (c 3 ^ 8 * c 2 * aux_sym_68 D c 0 1)) +
        (c 1 ^ 7 * m ^ 2 - aux_sym_68 D c 0 2 * (aux_sym_246 c * c 1 * aux_sym_68 D c 0 2)))
      (by rwa [add_sub_cancel_left])
    have hk := h_step_33569 1
    rw [aux_sym_6640, eq_of_derivation_lem_323, hm, Valuation.map_div, hnum, h_step_33150, map_pow, h_step_2630] at hk
    refine le_trans hLHS (le_of_eq_of_le ?_ hk)
    field_simp

  ·
    rw [not_lt, aux_sym_7333, Valuation.map_mul, map_pow, map_pow, h_step_29418] at h_step_49023
    have hp0 : 0 < N ^ 2 * (E * S.aux_sym_6643 (aux_sym_68 D c 0 1)) := mul_pos hN2 (mul_pos h_step_36968 h_step_16741)
    have hmi : N ^ 2 * (E * S.aux_sym_6643 (aux_sym_68 D c 0 1)) < S.aux_sym_6643 m ^ 2 := by
      by_contra h
      rw [not_lt] at h
      have : E * (N ^ 8 * N * S.aux_sym_6643 (aux_sym_68 D c 0 1)) < E * (N ^ 8 * N * S.aux_sym_6643 (aux_sym_68 D c 0 1)) := by
        calc E * (N ^ 8 * N * S.aux_sym_6643 (aux_sym_68 D c 0 1)) ≤ μ ^ 7 * S.aux_sym_6643 m ^ 2 := h_step_49023
          _ ≤ μ ^ 7 * (N ^ 2 * (E * S.aux_sym_6643 (aux_sym_68 D c 0 1))) := mul_le_mul' le_rfl h
          _ < N ^ 7 * (N ^ 2 * (E * S.aux_sym_6643 (aux_sym_68 D c 0 1))) :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_step_50151 zero_le (by norm_num)) hp0
          _ = E * (N ^ 8 * N * S.aux_sym_6643 (aux_sym_68 D c 0 1)) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      exact lt_irrefl _ this
    have h1 : S.aux_sym_6643 (c 3 ^ 2 * (aux_sym_68 D c 0 2 * aux_sym_68 D c 0 1)) < S.aux_sym_6643 (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h3, h_step_34382]; exact hmi
    have h_step_53852 : S.aux_sym_6643 (c 2 * c 1 * aux_sym_68 D c 0 2 * aux_sym_68 D c 0 1) < S.aux_sym_6643 (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_step_16116, h_step_29418, h_step_34382]
      refine lt_trans ?_ hmi
      calc N * μ * E * S.aux_sym_6643 (aux_sym_68 D c 0 1) = (μ * N) * (E * S.aux_sym_6643 (aux_sym_68 D c 0 1)) := by ac_rfl
        _ < (N * N) * (E * S.aux_sym_6643 (aux_sym_68 D c 0 1)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h_step_50151 h_step_16365) (mul_pos h_step_36968 h_step_16741)
        _ = N ^ 2 * (E * S.aux_sym_6643 (aux_sym_68 D c 0 1)) := by rw [pow_two]
    have hnum := Valuation.map_eq_of_sub_lt (S.w d) (x := m ^ 2)
      (y := m ^ 2 + c 2 * c 1 * aux_sym_68 D c 0 2 * aux_sym_68 D c 0 1)
      (by rw [add_sub_cancel_left]; exact aux_lt_lem_159 S h_step_53852 d)
    have hk := h_step_33569 3
    rw [aux_sym_9068, eq_of_derivation_lem_92, hm, Valuation.map_div, hnum, map_pow (S.w d) (c 3), h_step_2630] at hk
    refine le_trans hLHS (le_trans ?_ hk)
    calc S.w d (aux_sym_68 D c 0 1) / aux_sym_10849 ^ 2 * (S.w d (aux_sym_68 D c 0 2) / aux_sym_10849 ^ 2) =
        aux_sym_10849 * (S.w d (c 3 ^ 2 * (aux_sym_68 D c 0 2 * aux_sym_68 D c 0 1)) / aux_sym_10849 ^ 7) := by
          rw [Valuation.map_mul, Valuation.map_mul, map_pow, h_step_2630]
          field_simp
      _ ≤ aux_sym_10849 * (S.w d (m ^ 2) / aux_sym_10849 ^ 7) :=
          mul_le_mul' le_rfl (div_le_div_of_nonneg_right (aux_lt_lem_159 S h1 d).le zero_le)

theorem aux_eq_lem_1228 {F : Type} (x : Fin 4 → F) : aux_sym_648 (aux_sym_648 x) = x := by
  funext i; fin_cases i <;> rfl

theorem aux_eq_lem_10713 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    aux_sym_78 a ζ (q.1, !q.2) = aux_sym_648 (aux_sym_78 a ζ q) := by
  obtain ⟨i, b⟩ := q
  cases b <;> simp [aux_sym_78, aux_sym_389, aux_eq_lem_1228]

theorem aux_eq_lem_1846 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : aux_sym_78 a ζ (q.1, s) = aux_sym_78 a ζ q ∨ aux_sym_78 a ζ (q.1, s) = aux_sym_648 (aux_sym_78 a ζ q) := by
  by_cases h : s = q.2
  · left; rw [h]
  · right
    have e : s = !q.2 := by cases s <;> cases hq : q.2 <;> simp_all
    rw [e, aux_eq_lem_10713]

theorem finset_eq_lem_4 (f : Fin 4 → Γ) :
    (Finset.univ.sup fun k => f (k + 2)) = Finset.univ.sup f := by
  rw [finset_eq_lem_63, finset_eq_lem_63]
  exact max_comm _ _

theorem aux_eq_lem_9611 {F : Type} (x : Fin 4 → F) (k : Fin 4) :
    aux_sym_634 k (aux_sym_648 x) = aux_sym_634 (k + 2) x := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem eq_of_valuation_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    finsetDef_69 D v δ (aux_sym_648 x) = finsetDef_69 D v δ x := by
  unfold finsetDef_69
  simp only [aux_eq_lem_9611]
  exact finset_eq_lem_4 (fun k => aux_sym_8363 D v δ (aux_sym_634 k x))

theorem eq_of_derivation_lem_358 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) (k : Fin 4) :
    aux_sym_3 D δ (aux_sym_648 x) k = aux_sym_3 D δ x (k + 2) := by
  unfold aux_sym_3
  congr 1
  fin_cases k <;>
    simp [aux_sym_14, Matrix.det_fin_three, aux_sym_648, Fin.succAbove, Fin.lt_def] <;> ring

theorem eq_of_valuation_derivation_lem_312 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    aux_sym_9735 D w δ (aux_sym_648 x) = aux_sym_9735 D w δ x := by
  have e : aux_sym_6281 D w δ (aux_sym_648 x) = fun k => aux_sym_6281 D w δ x (k + 2) := by
    funext k
    simp only [aux_sym_6281, eq_of_derivation_lem_358, eq_of_valuation_lem_301]
  rw [aux_sym_9735, aux_sym_9735, e, finset_eq_lem_4]

theorem eq_of_valuation_lem_434 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : aux_sym_5 w (aux_sym_648 x) = aux_sym_5 w x := by
  have e : aux_sym_246 (aux_sym_648 x) = aux_sym_246 x := by
    simp only [aux_sym_246, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-1 : F) * heq
  rw [aux_sym_5, aux_sym_5, e, eq_of_valuation_lem_301]

theorem le_of_valuation_lem_282 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym v c ≤ 1 := by
  rcases eq_or_ne (aux_sym_4 v c) 0 with h | h
  · rw [aux_sym, h, div_zero]; exact zero_le'
  · rw [aux_sym, div_le_one₀ (lt_of_le_of_ne zero_le' (Ne.symm h)), aux_sym_4, finset_eq_lem_63]
    exact le_max_left _ _

theorem of_valuation_derivation_lem_87 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : ¬ aux_sym w c < 1) (hR : aux_sym_644 D w δ c) :
    aux_sym_644 D w δ (aux_sym_648 c) := by
  rw [aux_sym_644, if_neg hem] at hR
  obtain ⟨h_step_30052, hnb, hnn, hjm⟩ := hR
  have h_step_15944 : aux_sym w c = 1 := le_antisymm (le_of_valuation_lem_282 w c) (not_lt.mp hem)
  have hna : ¬ aux_sym w (aux_sym_648 c) < 1 := by rw [h_step_30052]; exact lt_irrefl 1
  rw [aux_sym_644, if_neg hna, aux_eq_lem_1228, eq_of_valuation_lem_434 w c heq,
    eq_of_valuation_derivation_lem_50, eq_of_valuation_derivation_lem_4, eq_of_valuation_derivation_lem_312]
  exact ⟨h_step_15944, hnb, hnn, hjm⟩

theorem of_derivation_lem_191 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (hc : aux_sym_9970 D c)
    (hem : aux_sym S.aux_sym_6643 c < 1) (d : S.Dir) : ¬ aux_sym_644 D (S.w d) (S.δ d) (aux_sym_648 c) := by
  obtain ⟨h3, h_step_56180⟩ := eq_of_derivation_lem_268 S c hc hem
  have aux_sym_1930 : (0 : Γ) < aux_sym_4 S.aux_sym_6643 c := by rw [← h3]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have aux_sym_3145 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < S.aux_sym_6643 (c 3) := by
    rw [h3]; exact (div_lt_one₀ aux_sym_1930).mp hem
  have aux_sym_6653 := aux_lt_lem_159 S (lt_of_le_of_lt (le_max_left _ _) aux_sym_3145) d
  have aux_sym_1538 := aux_lt_lem_159 S (lt_of_le_of_lt (le_max_right _ _) aux_sym_3145) d
  have hnd : (0 : Γ) < aux_sym_4 (S.w d) c := by
    rw [← h_step_56180 d]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have h_step_7327 : aux_sym (S.w d) c < 1 := by
    rw [aux_sym, div_lt_one₀ hnd, ← h_step_56180 d]; exact max_lt aux_sym_6653 aux_sym_1538
  have h_step_15149 : ¬ aux_sym (S.w d) (aux_sym_648 c) < 1 := by
    intro h
    rw [aux_sym, eq_of_valuation_lem_301, div_lt_one₀ hnd, ← h_step_56180 d] at h
    exact absurd h (not_lt.mpr (le_max_right (S.w d (c 2)) (S.w d (c 3))))
  intro hR
  rw [aux_sym_644, if_neg h_step_15149, aux_eq_lem_1228] at hR
  rw [hR.1] at h_step_7327
  exact lt_irrefl _ h_step_7327

theorem alg_hom_le_of_derivation_lem_21 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hB : AuxNs203 S a (algebraMap K F z) X)
    (h_step_34892 : S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) :
    ∀ d s, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) →
      ¬ aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) * aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) ≤
        max (finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s))) (S.aux_sym_6643 2 * X) := by
  intro d s h_step_29834 h_step_49660
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_4739 := hC K F D S.aux_sym_6643 S.δ0 a _ S.small S.aux_sym_1668 hζ hs q
  have aux_sym_9897 : aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) q) := h_step_4739.1
  have hA := alg_hom_le_of_derivation_lem_20 hC hT K F D S a z X hz hs hB q hq d s h_step_29834 h_step_49660
  have h_step_51285 := aux_eq_lem_1846 a (algebraMap K F z) q s
  have h_step_33569 : finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (q.1, s)) =
      finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) := by
    rcases h_step_51285 with h | h
    · rw [h]
    · rw [h, eq_of_valuation_derivation_lem_15]
  rw [h_step_33569]
  refine le_trans ?_ (le_max_left _ _)
  set c := aux_sym_78 a (algebraMap K F z) q with h_step_47321
  have h4 : S.aux_sym_6643 4 = S.aux_sym_6643 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_step_5997 : S.aux_sym_6643 4 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 < aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c := by
    rw [← aux_sym_9403, h4, pow_two, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_right hA _) h_step_34892
  have aux_sym_1930 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := by
    rw [aux_sym_4, finset_eq_lem_63]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (aux_sym_9897.ne 0))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  by_cases hem : aux_sym S.aux_sym_6643 c < 1
  · have hq' := hq
    rw [aux_sym_644, if_pos hem] at hq'
    obtain ⟨hpn, -⟩ := hq'
    have hsq : aux_sym_78 a (algebraMap K F z) (q.1, s) = c := by
      rcases h_step_51285 with h | h
      · exact h
      · exact absurd (h ▸ h_step_29834) (of_derivation_lem_191 S c aux_sym_9897 hem d)
    rw [hsq] at h_step_29834 h_step_49660
    have h_step_39048 : S.aux_sym_6643 (aux_sym_68 D c 1 3) ≤ aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
      rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_1930)]
      exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c p.1 p.2))
        (Finset.mem_univ (1, 3))
    rcases eq_or_lt_of_le h_step_39048 with h13 | h13
    · obtain ⟨hnb, h23, h_step_12663, h_step_40744⟩ :=
        le_of_valuation_derivation_lem_247 hR K F D S.aux_sym_6643 S.δ0 S.small S.aux_sym_1668 c aux_sym_9897 hem hpn h_step_47722 h_step_5997 h13
      exact le_of_derivation_lem_129 S c aux_sym_9897 hem hpn hnb h23 ⟨h_step_12663, h_step_40744⟩ h_step_5997 d
    · exact le_of_derivation_lem_139 hR K F D S c aux_sym_9897 hem hq h_step_47722 h_step_5997 h13 d h_step_29834 h_step_49660
  · have hq' := hq
    rw [aux_sym_644, if_neg hem] at hq'
    obtain ⟨h_step_30052, hnb, hnn, -⟩ := hq'
    have h_step_15944 : aux_sym S.aux_sym_6643 c = 1 := le_antisymm (le_of_valuation_lem_282 _ _) (not_lt.mp hem)
    have h_step_30107 : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_648 c) := of_valuation_derivation_lem_87 D S.aux_sym_6643 S.δ0 c aux_sym_9897.eq hem hq
    have aux_sym_5010 : aux_sym_78 a (algebraMap K F z) (q.1, !q.2) = aux_sym_648 c := aux_eq_lem_10713 _ _ q
    have h_step_14512 : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (q.1, !q.2)) := by rw [aux_sym_5010]; exact h_step_30107
    have hz2 := ((hC K F D S.aux_sym_6643 S.δ0 a _ S.small S.aux_sym_1668 hζ hs (q.1, !q.2)).2 h_step_14512).1
    have aux_sym_10234 := (h_step_4739.2 hq).1
    have h_step_45611 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_648 c) = aux_sym_2658 D S.aux_sym_6643 S.δ0 c := by
      rw [← aux_sym_5010, ← hz2, aux_sym_10234]
    have h_step_48293 : aux_sym_2658 D S.aux_sym_6643 S.δ0 c ≤ (S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c ^ 2) ^ 2 := by
      rw [h_step_15944, one_mul] at h_step_47722; exact h_step_47722
    have hmi := le_of_valuation_derivation_lem_37 hR K F D S.aux_sym_6643 S.δ0 S.small S.aux_sym_1668 c aux_sym_9897 h_step_15944 h_step_30052 hnb hnn h_step_48293
      (by rw [h_step_45611]; exact h_step_48293)
    have hE : 0 < aux_sym_2 D S.aux_sym_6643 c := by
      rw [aux_sym_2]
      refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (aux_sym_9897.aux_sym_8187 0 1 (by decide)))
        (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c p.1 p.2))
          (Finset.mem_univ (0, 1)))) (pow_pos (zero_lt_iff.mpr aux_sym_1930) 2)
    have h2 : (0 : Γ) < S.aux_sym_6643 2 := by
      have := aux_lem_30977 (K := K) (F := F)
      exact (Valuation.pos_iff _).mpr two_ne_zero
    have hX : aux_sym_2658 D S.aux_sym_6643 S.δ0 c ≤ X ^ 2 := by
      rw [← aux_sym_10234]; exact hB.2.2.1
    have hlt := lt_of_valuation_derivation_lem_38 D S.aux_sym_6643 S.δ0 c X h_step_15944 hE h2 hX (aux_sym_9403 ▸ h_step_34892) h_step_47722
    rw [h_step_15944, one_mul] at h_step_5997
    exact le_of_derivation_lem_57 S c aux_sym_9897 h_step_15944 h_step_30052 hnb hnn hlt hmi h_step_5997 d

end IntermediateFieldValuationNs32

theorem alg_hom_le_of_derivation_lem_23 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (hB : AuxNs203 S a (algebraMap K F z) X)
    (h_step_34892 : S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k = aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * aux_sym_4 (S.w d) a ^ k ≤ max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X) := by
  exact alg_hom_le_of_derivation_lem_11 hC hT K F D S a z X hz hs hB h_step_34892 q hq h_step_47722 aux_sym_9403
    (IntermediateFieldValuationNs32.alg_hom_le_of_derivation_lem_21 hR hC hT K F D S a z X hz hs hB h_step_34892 q hq h_step_47722 aux_sym_9403)

def auxDef_5331 : (ℝ ×ₗ ℤ) →+ (ℝ ×ₗ ℤ) where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply (toLex : ℝ × ℤ ≃ _).symm.injective
    simp

def auxDef_12301 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative auxDef_5331)

theorem aux_mono_lem_14 : Monotone auxDef_12301 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe y =>
      simp only [auxDef_12301, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      show toLex ((ofLex (Multiplicative.toAdd x)).1, (0:ℤ)) ≤
        toLex ((ofLex (Multiplicative.toAdd y)).1, 0)
      rcases Prod.Lex.le_iff.mp h with h | ⟨h, _⟩
      · exact Prod.Lex.le_iff.mpr (Or.inl h)
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h, le_rfl⟩)

theorem aux_eq_lem_12712 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    auxDef_12301 (x : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (0:ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem aux_eq_lem_2169 {x : Γ} (h : aux_sym_9748 x = 0) : auxDef_12301 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    rw [aux_eq_lem_12712]
    simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    have e : (ofLex (Multiplicative.toAdd x)) = ((ofLex (Multiplicative.toAdd x)).1, 0) :=
      Prod.ext rfl h
    exact congrArg (fun p => ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ))
      e.symm

theorem aux_eq_lem_15220 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_6360 x = aux_sym_6360 y) :
    auxDef_12301 x = auxDef_12301 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [aux_eq_lem_12712, aux_eq_lem_12712, h]

theorem eq_of_derivation_lem_682 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) : auxDef_12301 (S.w d g) = auxDef_12301 (S.aux_sym_6643 g) := by
  by_cases hg : g = 0
  · simp [hg]
  · exact aux_eq_lem_15220 ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hg) (S.size d g)

theorem eq_of_derivation_lem_389 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) : S.aux_sym_6643.map auxDef_12301 aux_mono_lem_14 = S.aux_sym_6643 :=
  Valuation.ext fun g => by rw [Valuation.map_apply]; exact aux_eq_lem_2169 (S.aux_sym_4058 g)

theorem eq_of_derivation_lem_456 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) : (S.w d).map auxDef_12301 aux_mono_lem_14 = S.aux_sym_6643 :=
  Valuation.ext fun g => by
    rw [Valuation.map_apply, eq_of_derivation_lem_682]; exact aux_eq_lem_2169 (S.aux_sym_4058 g)

theorem eq_of_valuation_lem_32 {F : Type} [Field F] (v : Valuation F Γ) (g : F) :
    auxDef_12301 (v g) = v.map auxDef_12301 aux_mono_lem_14 g := rfl

theorem eq_of_valuation_lem_54 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    auxDef_12301 (aux_sym_4 v x) = aux_sym_4 (v.map auxDef_12301 aux_mono_lem_14) x := by
  unfold aux_sym_4
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ aux_mono_lem_14 rfl]
  rfl

theorem eq_of_valuation_lem_138 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    auxDef_12301 (aux_sym v x) = aux_sym (v.map auxDef_12301 aux_mono_lem_14) x := by
  unfold aux_sym
  rw [map_div₀, aux_mono_lem_14.map_max, eq_of_valuation_lem_54]
  rfl

theorem eq_of_valuation_lem_76 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    auxDef_12301 (aux_sym_5 v x) = aux_sym_5 (v.map auxDef_12301 aux_mono_lem_14) x := by
  unfold aux_sym_5
  rw [map_div₀, map_pow, eq_of_valuation_lem_54]
  rfl

theorem eq_of_valuation_derivation_lem_345 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    auxDef_12301 (aux_sym_2 D v x) = aux_sym_2 D (v.map auxDef_12301 aux_mono_lem_14) x := by
  unfold aux_sym_2
  rw [map_div₀, map_pow, eq_of_valuation_lem_54,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ aux_mono_lem_14 rfl]
  rfl

theorem eq_of_valuation_derivation_lem_199 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    auxDef_12301 (aux_sym_6 D v x) = aux_sym_6 D (v.map auxDef_12301 aux_mono_lem_14) x := by
  unfold aux_sym_6
  rw [map_div₀, map_pow, aux_mono_lem_14.map_max, eq_of_valuation_lem_54]
  rfl

theorem eq_of_valuation_derivation_lem_290 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F)
    (aux_sym_6589 : v.map auxDef_12301 aux_mono_lem_14 = v) :
    auxDef_12301 (aux_sym_2658 D v δ x) = aux_sym_2658 D v δ x := by
  unfold aux_sym_2658 aux_sym_7
  rw [aux_mono_lem_14.map_max, aux_mono_lem_14.map_max, apply_ite auxDef_12301, map_zero]
  simp only [map_pow, map_mul, map_div₀, aux_mono_lem_14.map_max, eq_of_valuation_derivation_lem_199,
    eq_of_valuation_lem_76, eq_of_valuation_derivation_lem_345, eq_of_valuation_lem_138, eq_of_valuation_lem_32, aux_sym_6589]

theorem aux_eq_lem_12396 {F : Type} (x : Fin 4 → F) : aux_sym_648 (aux_sym_648 x) = x := by
  funext i; fin_cases i <;> rfl

theorem aux_eq_lem_7236 {F : Type} (x : Fin 4 → F) : aux_sym_648 x = x ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem finset_le_of_valuation_derivation_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D (aux_sym_648 y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D y q.1 q.2) := by
  refine Finset.sup_le fun p _ => ?_
  rw [aux_eq_lem_7236]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D y q.1 q.2))
    (Finset.mem_univ (![2, 3, 0, 1] p.1, ![2, 3, 0, 1] p.2))

theorem eq_of_valuation_derivation_lem_207 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) : aux_sym_2 D v (aux_sym_648 x) = aux_sym_2 D v x := by
  have hA : aux_sym_4 v (aux_sym_648 x) = aux_sym_4 v x := eq_of_valuation_lem_278 v x 2
  unfold aux_sym_2
  rw [hA]
  congr 1
  apply le_antisymm (finset_le_of_valuation_derivation_lem_14 D v x)
  have h := finset_le_of_valuation_derivation_lem_14 D v (aux_sym_648 x)
  rwa [aux_eq_lem_12396] at h

theorem eq_of_valuation_derivation_lem_241 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    finsetDef_69 D v δ (aux_sym_648 x) = finsetDef_69 D v δ x := by
  have h0 : aux_sym_634 0 (aux_sym_648 x) = aux_sym_634 2 x := rfl
  have h1 : aux_sym_634 1 (aux_sym_648 x) = aux_sym_634 3 x := by funext i; fin_cases i <;> rfl
  have h2 : aux_sym_634 2 (aux_sym_648 x) = aux_sym_634 0 x := aux_eq_lem_12396 x
  have h3 : aux_sym_634 3 (aux_sym_648 x) = aux_sym_634 1 x := by funext i; fin_cases i <;> rfl
  unfold finsetDef_69
  simp only [finset_eq_lem_63, h0, h1, h2, h3]
  exact max_comm _ _

theorem lt_of_valuation_lem_167 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (aux_sym_8036 : ∀ i, x i ≠ 0) : 0 < aux_sym_4 v x :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (aux_sym_8036 0)))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))

theorem le_of_valuation_lem_58 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (aux_sym_8036 : ∀ i, x i ≠ 0) : aux_sym v x ≤ 1 := by
  unfold aux_sym
  rw [div_le_one₀ (lt_of_valuation_lem_167 v x aux_sym_8036)]
  exact max_le (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 1))

theorem of_valuation_lem_8 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (aux_sym_8036 : ∀ i, x i ≠ 0) (h1 : aux_sym v x < 1) (h2 : aux_sym v (aux_sym_648 x) < 1) : False := by
  have hpos := lt_of_valuation_lem_167 v x aux_sym_8036
  have hA : aux_sym_4 v (aux_sym_648 x) = aux_sym_4 v x := eq_of_valuation_lem_278 v x 2
  unfold aux_sym at h1 h2
  rw [div_lt_one₀ hpos] at h1
  rw [hA, div_lt_one₀ hpos] at h2
  have h4 : aux_sym_4 v x = max (max (v (x 0)) (v (x 1))) (max (v (x 2)) (v (x 3))) := finset_eq_lem_63
  have h2' : max (v (x 2)) (v (x 3)) < aux_sym_4 v x := h2
  have h5 := max_lt h1 h2'
  rw [← h4] at h5
  exact lt_irrefl _ h5

theorem aux_eq_lem_7927 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : aux_sym_78 a ζ (q.1, s) = aux_sym_78 a ζ q ∨ aux_sym_78 a ζ (q.1, s) = aux_sym_648 (aux_sym_78 a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases s <;> cases t <;> simp [aux_sym_78, aux_sym_389, aux_eq_lem_12396]

theorem alg_hom_of_derivation_lem_27 (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (q : Fin 3 × Bool)
    (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : ¬ aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) *
        aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2) (d : S.Dir) :
    aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) =
      finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_38452 : S.w d 2 < 1 := by
    by_contra h
    have h' := aux_mono_lem_14 (not_lt.mp h)
    rw [map_one, eq_of_derivation_lem_682, aux_eq_lem_2169 (S.aux_sym_4058 2)] at h'
    exact absurd S.small (not_lt.mpr h')
  obtain ⟨aux_sym_9897, aux_sym_9176⟩ := hC K F D S.aux_sym_6643 S.δ0 a _ S.small S.aux_sym_1668 hζ hs q
  obtain ⟨h_step_9228, -, -⟩ := aux_sym_9176 hq
  obtain ⟨hx0, h_step_23456⟩ := hT K F D S a z 1 hz hs
  obtain ⟨hxd, hlg, aux_sym_9871⟩ := h_step_23456 d
  obtain ⟨s', hs'⟩ := aux_sym_9871 q.1 ⟨q.2, hq⟩
  obtain ⟨-, h_step_41877⟩ := hC K F D (S.w d) (S.δ d) a _ h_step_38452 (S.ap d) hζ hs (q.1, s')
  obtain ⟨h_step_13032, h_step_39709, -⟩ := h_step_41877 hs'
  have h_step_51285 := aux_eq_lem_7927 a (algebraMap K F z) q s'
  set c := aux_sym_78 a (algebraMap K F z) q with hc
  set c' := aux_sym_78 a (algebraMap K F z) (q.1, s') with hc'
  have hem : aux_sym S.aux_sym_6643 c' = aux_sym S.aux_sym_6643 c ∧ aux_sym_2 D S.aux_sym_6643 c' = aux_sym_2 D S.aux_sym_6643 c := by
    rcases h_step_51285 with h | h
    · rw [h]; exact ⟨rfl, rfl⟩
    · refine ⟨?_, by rw [h, eq_of_valuation_derivation_lem_207]⟩
      have hA : ¬ aux_sym S.aux_sym_6643 c < 1 := by
        intro hlt
        have h_step_12620 : aux_sym (S.w d) c < 1 := by
          by_contra aux_sym_1561
          have h' := aux_mono_lem_14 (not_lt.mp aux_sym_1561)
          rw [map_one, eq_of_valuation_lem_138, eq_of_derivation_lem_456] at h'
          exact absurd hlt (not_lt.mpr h')
        have hna : ¬ aux_sym (S.w d) (aux_sym_648 c) < 1 := of_valuation_lem_8 (S.w d) c aux_sym_9897.ne h_step_12620
        rw [h] at hs'
        unfold aux_sym_644 at hs'
        rw [if_neg hna, aux_eq_lem_12396] at hs'
        exact absurd hs'.1 (ne_of_lt h_step_12620)
      have hq' := hq
      unfold aux_sym_644 at hq'
      rw [if_neg hA] at hq'
      rw [h, hq'.1]
      exact (le_antisymm (le_of_valuation_lem_58 S.aux_sym_6643 c aux_sym_9897.ne) (not_lt.mp hA)).symm
  have hnd : ¬ aux_sym_2658 D (S.w d) (S.δ d) c' ≤
      (S.w d 2 * (aux_sym (S.w d) c' * aux_sym_2 D (S.w d) c') ^ 2) ^ 2 := by
    intro hle
    have hm := aux_mono_lem_14 hle
    rw [← h_step_13032, aux_eq_lem_15220 hxd hx0 hlg, h_step_9228,
      eq_of_valuation_derivation_lem_290 D S.aux_sym_6643 S.δ0 c (eq_of_derivation_lem_389 S)] at hm
    simp only [map_pow, map_mul, eq_of_valuation_lem_138, eq_of_valuation_derivation_lem_345, eq_of_valuation_lem_32,
      eq_of_derivation_lem_456, hem.1, hem.2] at hm
    exact h_step_47722 hm
  rw [h_step_39709, auxDef_5415, if_neg hnd]
  rcases h_step_51285 with h | h
  · rw [h]
  · rw [h, eq_of_valuation_derivation_lem_241]

theorem alg_hom_le_of_derivation_lem_10 (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (q : Fin 3 × Bool)
    (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : ¬ aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) *
        aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_42453 : ∀ aux_sym_5270 : Fin 4, finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) =
      aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q)) → ∀ d,
      S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q)) -
        valuationDerivationDef_6 D (S.w d) (S.δ d) (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) <
      S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q)))) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k = aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * aux_sym_4 (S.w d) a ^ k ≤
        max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨aux_sym_5270, aux_sym_6142⟩ := eq_of_valuation_derivation_lem_324 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)
  refine ⟨valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q)), 1, one_pos, ?_, ?_⟩
  · rw [pow_one, aux_sym_9403, aux_sym_6142, eq_of_valuation_derivation_lem_150, eq_of_valuation_lem_278, eq_of_valuation_lem_272 S.aux_sym_6643 a (eq_of_valuation_lem_444 S.aux_sym_6643 hζ)]
    exact mul_comm _ _
  · refine aux_le_lem_1249 S a (fun d => max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z))
      (S.aux_sym_6643 2 * X)) _ 1 fun d => ?_
    refine ⟨valuationDerivationDef_6 D (S.w d) (S.δ d) (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q)), ?_, h_step_42453 aux_sym_5270 aux_sym_6142 d⟩
    have h1 := eq_of_valuation_derivation_lem_150 D (S.w d) (S.δ d) (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))
    rw [eq_of_valuation_lem_278, eq_of_valuation_lem_272 (S.w d) a (eq_of_valuation_lem_444 (S.w d) hζ)] at h1
    rw [pow_one, mul_comm (S.w d _), ← h1, alg_hom_of_derivation_lem_27 hC hT K F D S a z hz hs q hq h_step_47722 d]
    exact le_trans (Finset.le_sup (f := fun k => aux_sym_8363 D (S.w d) (S.δ d)
      (aux_sym_634 k (aux_sym_78 a (algebraMap K F z) q))) (Finset.mem_univ aux_sym_5270)) (le_max_left _ _)

theorem lt_of_derivation_lem_94 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (d : S.Dir)
    (h_step_42392 : S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 b - valuationDerivationDef_6 D (S.w d) S.δ0 b) < S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 b))
    (hdl : S.aux_sym_6643 (valuationDerivationDef_6 D (S.w d) S.δ0 b - valuationDerivationDef_6 D (S.w d) (S.δ d) b) <
      S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 b)) :
    S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 b - valuationDerivationDef_6 D (S.w d) (S.δ d) b) < S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 b) := by
  have h := Valuation.map_add S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 b - valuationDerivationDef_6 D (S.w d) S.δ0 b)
    (valuationDerivationDef_6 D (S.w d) S.δ0 b - valuationDerivationDef_6 D (S.w d) (S.δ d) b)
  rw [sub_add_sub_cancel] at h
  exact lt_of_le_of_lt h (max_lt h_step_42392 hdl)

def derivationDef_75 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : F :=
  aux_sym_68 D b 1 3 ^ 2 * (16 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8)) / (b 0 ^ 7 * b 2 ^ 14) -
    8 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) * aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3 / b 2 ^ 14

namespace IntermediateFieldValuationNs47

theorem eq_of_derivation_lem_477 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    aux_decl_519 D δ b - auxDef_6083 D δ b = derivationDef_75 D δ b := by
  have h0 := hb 0
  have h2 := hb 2
  have h_step_26275 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have aux_sym_3346 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h_step_1179 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h_step_51768 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h_step_49267 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h_step_22158 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [← sub_eq_zero]
  have hk : aux_decl_519 D δ b - auxDef_6083 D δ b - derivationDef_75 D δ b =
      ((
        32 * b 0 ^ 8 * b 1 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 0 ^ 8 * b 1 * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        - 16 * b 0 ^ 7 * b 1 ^ 2 * D (b 0) * δ (b 3) ^ 2
        + 32 * b 0 ^ 7 * b 1 * b 3 * D (b 0) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 7 * b 3 ^ 2 * D (b 0) * δ (b 1) ^ 2 - 16 * b 1 ^ 9 * D (b 1) * δ (b 3) ^ 2
        + 32 * b 1 ^ 9 * D (b 3) * δ (b 1) * δ (b 3)
        - 32 * b 1 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) ^ 2 + b 1 ^ 2 * b 2 ^ 8 * b 3 * D (b 3)
        - 16 * b 1 ^ 2 * b 2 ^ 7 * D (b 2) * δ (b 3) ^ 2
        + 32 * b 1 ^ 2 * b 2 ^ 7 * D (b 3) * δ (b 2) * δ (b 3)
        - 16 * b 1 ^ 2 * b 3 ^ 7 * D (b 3) * δ (b 3) ^ 2 - b 1 * b 2 ^ 8 * b 3 ^ 2 * D (b 1)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 1) * δ (b 2) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * b 3 * D (b 2) * δ (b 1) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 3) * δ (b 1) * δ (b 2)
        + 32 * b 1 * b 3 ^ 8 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 2 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 2 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 7 * b 3 ^ 2 * D (b 2) * δ (b 1) ^ 2
        ) * ((b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3)) -
          (b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))) + (
        -16 * b 0 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 0 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        - 32 * b 0 ^ 7 * b 3 * D (b 0) * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 7 * b 3 * D (b 0) * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        - 32 * b 1 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 1 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 1 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) ^ 2 - b 1 ^ 2 * b 2 ^ 8 * D (b 3) ^ 2
        + b 1 * b 2 ^ 8 * b 3 * D (b 1) * D (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 2) * δ (b 3) ^ 2
        - 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 3) * δ (b 2) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * D (b 2) * D (b 3) * δ (b 1) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 3) ^ 2 * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 2 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 2 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 2) * δ (b 3)
        - 32 * b 2 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) * δ (b 2)
        + 16 * b 2 ^ 7 * b 3 * D (b 2) * D (b 3) * δ (b 1) ^ 2
        - 16 * b 3 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        ) * ((b 0 ^ 8 + b 3 ^ 8) - (b 1 ^ 8 + b 2 ^ 8))) / (b 0 ^ 7 * b 2 ^ 14) := by
    simp only [aux_decl_519, auxDef_6083, derivationDef_75, aux_sym_3, aux_sym_14, aux_sym_68, aux_sym_246, Matrix.det_fin_three,
      Matrix.of_apply, Function.comp_apply, h_step_26275, aux_sym_3346, h_step_1179, h_step_51768, h_step_49267, h_step_22158, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hk, sub_eq_zero.mpr hD, sub_eq_zero.mpr heq]
  simp

theorem aux_eq_lem_4884 {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (aux_sym_6643 aux_sym_3055 aux_sym_2416 aux_sym_9490 : F)
    (heq : aux_sym_6643 ^ 2 + aux_sym_9490 ^ 2 = aux_sym_3055 ^ 2 + aux_sym_2416 ^ 2) :
    (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 / 2 = (aux_sym_6643 - aux_sym_3055) * (aux_sym_6643 - aux_sym_2416) + (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) * aux_sym_9490 ∧
      ((aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 / 2) ^ 2 - (aux_sym_6643 ^ 2 - aux_sym_3055 ^ 2) * (aux_sym_6643 ^ 2 - aux_sym_2416 ^ 2) =
        2 * ((aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 / 2 * aux_sym_9490 ^ 2 + (aux_sym_6643 - aux_sym_3055) * (aux_sym_6643 - aux_sym_2416) *
          ((aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) * aux_sym_9490 + aux_sym_6643 * ((aux_sym_6643 - aux_sym_3055) + (aux_sym_6643 - aux_sym_2416)))) -
          4 * (aux_sym_6643 ^ 2 * ((aux_sym_6643 - aux_sym_3055) * (aux_sym_6643 - aux_sym_2416))) := by
  have hsq : (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 =
      2 * ((aux_sym_6643 - aux_sym_3055) * (aux_sym_6643 - aux_sym_2416) + (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) * aux_sym_9490) := by
    linear_combination (-1 : F) * heq
  have h1 : (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 / 2 = (aux_sym_6643 - aux_sym_3055) * (aux_sym_6643 - aux_sym_2416) + (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) * aux_sym_9490 := by
    rw [hsq, mul_div_cancel_left₀ _ h2]
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination (-(aux_sym_9490 ^ 2)) * heq

theorem le_of_valuation_lem_438 {F : Type} [Field F] (v : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (aux_sym_6643 aux_sym_3055 aux_sym_2416 aux_sym_9490 : F) (Q : Γ) (h3 : v aux_sym_9490 = Q)
    (heq : aux_sym_6643 ^ 2 + aux_sym_9490 ^ 2 = aux_sym_3055 ^ 2 + aux_sym_2416 ^ 2) :
    v ((aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 / 2) ≤ max (v ((aux_sym_6643 - aux_sym_3055) * (aux_sym_6643 - aux_sym_2416))) (v 2 * Q ^ 2) := by
  have aux_sym_8526 := (aux_eq_lem_4884 h2 aux_sym_6643 aux_sym_3055 aux_sym_2416 aux_sym_9490 heq).1
  have hy2 : v ((aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 / 2) * v 2 = v (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 := by
    rw [← map_mul, ← map_pow, div_mul_cancel₀ _ h2]
  rcases le_or_gt (v ((aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 / 2)) (v ((aux_sym_6643 - aux_sym_3055) * (aux_sym_6643 - aux_sym_2416))) with hc | hc
  · exact le_max_of_le_left hc
  · apply le_max_of_le_right
    have hle : v ((aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 / 2) ≤ v (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) * Q := by
      have h := v.map_add ((aux_sym_6643 - aux_sym_3055) * (aux_sym_6643 - aux_sym_2416)) ((aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) * aux_sym_9490)
      rw [← aux_sym_8526, map_mul (v) (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) aux_sym_9490, h3] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hc)
      · exact h
    have aux_sym_398 : v (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ≤ v 2 * Q := by
      rcases eq_or_ne (v (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416)) 0 with h_step_19109 | h_step_19109
      · rw [h_step_19109]; exact zero_le
      · apply le_of_mul_le_mul_left _ (zero_lt_iff.mpr h_step_19109)
        calc v (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) * v (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) = v (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 :=
              (sq _).symm
          _ = v ((aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 / 2) * v 2 := hy2.symm
          _ ≤ v (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) * Q * v 2 := mul_le_mul' hle le_rfl
          _ = v (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) * (v 2 * Q) := by ac_rfl
    calc v ((aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) ^ 2 / 2) ≤ v (aux_sym_6643 + aux_sym_9490 - aux_sym_3055 - aux_sym_2416) * Q := hle
      _ ≤ v 2 * Q * Q := mul_le_mul' aux_sym_398 le_rfl
      _ = v 2 * Q ^ 2 := by rw [sq, mul_assoc]

theorem le_of_valuation_lem_470 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M : Γ)
    (h1 : v (x + y) ≤ M) (h2 : v y ≤ M) : v x ≤ M := by
  have h := v.map_sub_le h1 h2
  rwa [add_sub_cancel_right] at h

theorem le_of_valuation_lem_331 {F : Type} [Field F] (v : Valuation F Γ) (g y e aux_sym_6643 aux_sym_9490 P R : F)
    (N M : Γ) (aux_sym_799 : v 2 ≤ 1) (h_step_52449 : v (P * R) ≤ M) (h_step_14942 : v 2 * N ^ 8 ≤ M)
    (hg : v g ≤ v 2 * N ^ 8) (hy : v y ≤ M) (he : v e ≤ N ^ 4) (hw0 : v aux_sym_6643 = N ^ 4)
    (h_step_26305 : v aux_sym_9490 = N ^ 4) (hs : v (P + R) ≤ N ^ 4) :
    v (g ^ 2 - 2 * y * g + (2 * (y * aux_sym_9490 ^ 2 + P * R * (e * aux_sym_9490 + aux_sym_6643 * (P + R))) -
      4 * (aux_sym_6643 ^ 2 * (P * R)))) ≤ v 2 * (M * N ^ 8) := by
  have h_step_22137 : (N ^ 4) ^ 2 = N ^ 8 := by rw [← pow_mul]
  have aux_sym_7472 : v (e * aux_sym_9490 + aux_sym_6643 * (P + R)) ≤ N ^ 8 := by
    rw [← h_step_22137, sq]
    refine v.map_add_le ?_ ?_
    · rw [map_mul, h_step_26305]; exact mul_le_mul' he le_rfl
    · rw [map_mul, hw0]; exact mul_le_mul' le_rfl hs
  have hS : v (y * aux_sym_9490 ^ 2 + P * R * (e * aux_sym_9490 + aux_sym_6643 * (P + R))) ≤ M * N ^ 8 := by
    refine v.map_add_le ?_ ?_
    · rw [map_mul, map_pow, h_step_26305, h_step_22137]; exact mul_le_mul' hy le_rfl
    · rw [map_mul (v) (P * R)]; exact mul_le_mul' h_step_52449 aux_sym_7472
  have h4 : v (4 : F) ≤ v 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc v 2 * v 2 ≤ v 2 * 1 := mul_le_mul' le_rfl aux_sym_799
      _ = v 2 := mul_one _
  refine v.map_add_le (v.map_sub_le ?_ ?_) (v.map_sub_le ?_ ?_)
  · rw [map_pow, sq]
    calc v g * v g ≤ (v 2 * N ^ 8) * M := mul_le_mul' hg (hg.trans h_step_14942)
      _ = v 2 * (M * N ^ 8) := by ac_rfl
  · rw [map_mul, map_mul]
    calc v 2 * v y * v g ≤ v 2 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' le_rfl hy) hg
      _ ≤ 1 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' aux_sym_799 le_rfl) le_rfl
      _ = v 2 * (M * N ^ 8) := by rw [one_mul]; ac_rfl
  · rw [map_mul]; exact mul_le_mul' le_rfl hS
  · rw [map_mul, map_mul (v) (aux_sym_6643 ^ 2), map_pow, hw0, h_step_22137]
    calc v 4 * (N ^ 8 * v (P * R)) ≤ v 2 * (N ^ 8 * M) := mul_le_mul' h4 (mul_le_mul' le_rfl h_step_52449)
      _ = v 2 * (M * N ^ 8) := by ac_rfl

theorem le_of_valuation_lem_189 {F : Type} [Field F] (v : Valuation F Γ) (p X H m c0 c2 aux_sym_2937 : F)
    (N E M : Γ) (hN : 0 < N) (hc0 : v c0 = N) (aux_sym_514 : v c2 = N) (hp : v p ≤ E * N ^ 2)
    (hm : v m ≤ E * N ^ 3) (hM : M ≤ max (v aux_sym_2937 / N ^ 8) (v 2) * N ^ 8)
    (hX : v X ≤ v 2 * (M * N ^ 8)) (hH : v (4 * H) ≤ M) :
    N * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * max (v aux_sym_2937 / N ^ 8) (v 2) := by
  have hA : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14)) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, hc0, aux_sym_514]
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos (pow_pos hN 7) (pow_pos hN 14))]
    calc N ^ 9 * (v p ^ 2 * v X) = N ^ 9 * (v p * v p * v X) := by rw [sq]
      _ ≤ N ^ 9 * (E * N ^ 2 * (E * N ^ 2) * (v 2 * (M * N ^ 8))) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hp hp) hX)
      _ = v 2 * E ^ 2 * M * (N ^ 7 * N ^ 14) := by
          rw [sq E, show N ^ 7 * N ^ 14 = N ^ 9 * (N ^ 2 * (N ^ 2 * N ^ 8)) by
            simp only [← pow_add]]
          ac_rfl
  have h_step_21241 : v (8 : F) * v H = v 2 * v (4 * H) := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul, map_mul (v) 4 H, mul_assoc]
  have hB : N ^ 9 * v (8 * H * m * p / c2 ^ 14) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, aux_sym_514]
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hN 14), h_step_21241]
    calc N ^ 9 * (v 2 * v (4 * H) * v m * v p) ≤ N ^ 9 * (v 2 * M * (E * N ^ 3) * (E * N ^ 2)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) hm) hp)
      _ = v 2 * E ^ 2 * M * N ^ 14 := by
          rw [show N ^ 14 = N ^ 9 * (N ^ 3 * N ^ 2) by rw [← pow_add, ← pow_add], sq E]
          ac_rfl
  have hR : v 2 * E ^ 2 * M ≤ v 2 * E ^ 2 * max (v aux_sym_2937 / N ^ 8) (v 2) * N ^ 8 := by
    rw [mul_assoc (v 2 * E ^ 2)]
    exact mul_le_mul' le_rfl hM
  have h_step_22137 : 0 < N ^ 8 := pow_pos hN 8
  have key : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * M := by
    refine (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)).trans ?_
    rcases le_total (v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14))) (v (8 * H * m * p / c2 ^ 14)) with h | h
    · rw [max_eq_right h]; exact hB
    · rw [max_eq_left h]; exact hA
  apply le_of_mul_le_mul_left _ h_step_22137
  rw [← mul_assoc, ← pow_succ, mul_comm (N ^ 8)]
  exact key.trans hR


theorem le_of_valuation_derivation_lem_147 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (aux_sym_3246 : ∀ i, v (b i) = aux_sym_4 v b)
    (hrel : v (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ v 2 * aux_sym_4 v b ^ 8)
    (hjm : aux_sym_9735 D v δ b ≤ aux_sym_2 D v b) :
    aux_sym_4 v b * v (derivationDef_75 D δ b) ≤
      v 2 * aux_sym_2 D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / aux_sym_4 v b ^ 8) (v 2) := by
  have aux_sym_6804 : 0 < aux_sym_4 v b := by
    rw [← aux_sym_3246 0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hb 0))
  have aux_sym_799 : v (2 : F) ≤ 1 := by
    have h := v.map_add (1 : F) 1
    rwa [one_add_one_eq_two, map_one, max_self] at h
  have hw : ∀ i, v (b i ^ 4) = aux_sym_4 v b ^ 4 := fun i => by rw [map_pow, aux_sym_3246]
  have h_step_41339 : (b 0 ^ 4) ^ 2 + (b 3 ^ 4) ^ 2 = (b 1 ^ 4) ^ 2 + (b 2 ^ 4) ^ 2 := by
    simp only [← pow_mul]; exact heq
  have h_step_22137 : (aux_sym_4 v b ^ 4) ^ 2 = aux_sym_4 v b ^ 8 := by rw [← pow_mul]
  have hy := le_of_valuation_lem_438 v h2 _ _ _ _ _ (hw 3) h_step_41339
  rw [h_step_22137] at hy
  have aux_sym_8526 := (aux_eq_lem_4884 h2 _ _ _ _ h_step_41339).2
  have h_step_45439 : v (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ aux_sym_4 v b ^ 4 :=
    v.map_sub_le (v.map_sub_le (v.map_add_le (hw 0).le (hw 3).le) (hw 1).le) (hw 2).le
  have hs : v ((b 0 ^ 4 - b 1 ^ 4) + (b 0 ^ 4 - b 2 ^ 4)) ≤ aux_sym_4 v b ^ 4 :=
    v.map_add_le (v.map_sub_le (hw 0).le (hw 1).le) (v.map_sub_le (hw 0).le (hw 2).le)
  have aux_sym_7039 : v (aux_sym_68 D b 1 3) ≤ aux_sym_2 D v b * aux_sym_4 v b ^ 2 := by
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (1, 3))
  have hmi : v (aux_sym_3 D δ b 2) ≤ aux_sym_2 D v b * aux_sym_4 v b ^ 3 := by
    have h := (Finset.le_sup (f := aux_sym_6281 D v δ b) (Finset.mem_univ 2)).trans hjm
    unfold aux_sym_6281 at h
    rwa [div_le_iff₀ (pow_pos aux_sym_6804 3)] at h
  have hbe : aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8) =
      ((b 0 ^ 4) ^ 2 - (b 1 ^ 4) ^ 2) * ((b 0 ^ 4) ^ 2 - (b 2 ^ 4) ^ 2) := by
    unfold aux_sym_246; ring
  have hsplit : ∀ H y X : F,
      16 * H ^ 2 - X = (4 * H + y) ^ 2 - 2 * y * (4 * H + y) + (y ^ 2 - X) :=
    fun H y X => by ring
  have hH := le_of_valuation_lem_470 v _ _ _ (hrel.trans (le_max_right _ _)) hy
  have hM : max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4))) (v 2 * aux_sym_4 v b ^ 8) ≤
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / aux_sym_4 v b ^ 8) (v 2) * aux_sym_4 v b ^ 8 := by
    refine max_le ?_ (mul_le_mul' (le_max_right _ _) le_rfl)
    rw [← div_le_iff₀ (pow_pos aux_sym_6804 8)]
    exact le_max_left _ _
  rw [derivationDef_75, hbe, hsplit _ ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2), aux_sym_8526]
  exact le_of_valuation_lem_189 v _ _ _ _ _ _ _ _ _ _ aux_sym_6804 (aux_sym_3246 0) (aux_sym_3246 2) aux_sym_7039 hmi hM
    (le_of_valuation_lem_331 v _ _ _ _ _ _ _ _ _ aux_sym_799 (le_max_left _ _) (le_max_right _ _) hrel hy h_step_45439
      (hw 0) (hw 3) hs) hH

theorem le_of_valuation_lem_17 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M E : Γ)
    (hM : M ≠ 0) (hy : v y = M) :
    (E * max (v (x - y) / M) (v 2)) ^ 2 ≤
      max (E ^ 2 * (v (x ^ 2 - y ^ 2) / M ^ 2) ^ 2 / max (v (x ^ 2 - y ^ 2) / M ^ 2) (v 4))
        ((v 2 * E) ^ 2) := by
  by_cases hp : v (x - y) / M ≤ v 2
  · rw [max_eq_right hp, mul_comm E]
    exact le_max_right _ _
  · rw [not_le] at hp
    have hp0 : v (x - y) / M ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hp)
    have hxy : v (x - y) = v (x - y) / M * M := by rw [div_mul_cancel₀ _ hM]
    have h_step_49017 : v (2 * y) < v (x - y) := by
      rw [map_mul, hy, hxy]
      exact mul_lt_mul_of_pos_right hp (zero_lt_iff.mpr hM)
    have hsum : v (x + y) = v (x - y) := by
      have e : x + y = (x - y) + 2 * y := by ring
      rw [e]
      exact Valuation.map_add_eq_of_lt_left v h_step_49017
    have hsq : v (x ^ 2 - y ^ 2) / M ^ 2 = (v (x - y) / M) ^ 2 := by
      have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
      rw [e, map_mul, hsum, ← pow_two, div_pow]
    have h_step_4784 : v 4 ≤ (v (x - y) / M) ^ 2 := by
      rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow]
      exact pow_le_pow_left' hp.le 2
    rw [hsq, max_eq_left h_step_4784, max_eq_left hp.le, mul_div_assoc, sq ((v (x - y) / M) ^ 2),
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hp0), mul_pow]
    exact le_max_left _ _

theorem le_of_valuation_derivation_lem_301 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (aux_sym_3246 : ∀ i, v (c i) = aux_sym_4 v c) :
    (aux_sym_2 D v c ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / aux_sym_4 v c ^ 4) (v 2)) ^ 2 ≤
             max (aux_sym_7 D v c) ((v 2 * aux_sym_2 D v c ^ 2) ^ 2) ∧
      (aux_sym_2 D v c ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / aux_sym_4 v c ^ 4) (v 2)) ^ 2 ≤
        max (aux_sym_7 D v c) ((v 2 * aux_sym_2 D v c ^ 2) ^ 2) := by
  have hN : aux_sym_4 v c ≠ 0 := by
    rw [← aux_sym_3246 0]
    exact (Valuation.ne_zero_iff v).mpr (hc 0)
  have hem : aux_sym v c = 1 := by
    unfold aux_sym
    rw [aux_sym_3246 0, aux_sym_3246 1, max_self, div_self hN]
  have hpos : aux_sym_7 D v c = (aux_sym_2 D v c ^ 2) ^ 2 * (v (aux_sym_246 c) / (aux_sym_4 v c ^ 4) ^ 2) ^ 2 /
      max (v (aux_sym_246 c) / (aux_sym_4 v c ^ 4) ^ 2) (v 4) := by
    unfold aux_sym_7 aux_sym_5
    rw [hem, ← pow_mul, ← pow_mul]
    simp only [one_pow, one_mul, mul_one]
  have hx : ∀ i, v (c i ^ 4) = aux_sym_4 v c ^ 4 := fun i => by rw [map_pow, aux_sym_3246]
  have e1 : (c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2 = aux_sym_246 c := by
    unfold aux_sym_246
    ring
  have e2 : (c 2 ^ 4) ^ 2 - (c 3 ^ 4) ^ 2 = aux_sym_246 c := by
    unfold aux_sym_246
    linear_combination -heq
  rw [hpos]
  constructor
  · have h := le_of_valuation_lem_17 v (c 0 ^ 4) (c 1 ^ 4) (aux_sym_4 v c ^ 4) (aux_sym_2 D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 1)
    rwa [e1] at h
  · have h := le_of_valuation_lem_17 v (c 2 ^ 4) (c 3 ^ 4) (aux_sym_4 v c ^ 4) (aux_sym_2 D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 3)
    rwa [e2] at h

theorem finset_eq_lem_151 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem eq_of_valuation_derivation_lem_96 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (k : Fin 4) : v (aux_sym_14 D (a ∘ σ) (c ∘ σ) k) = v (aux_sym_14 D a c (σ k)) := by
  have aux_sym_8036 : ∀ i : Fin 3, σ (k.succAbove i) ≠ σ k := fun i h =>
    Fin.succAbove_ne k i (σ.injective h)
  choose τ hτ using fun i => Fin.exists_succAbove_eq (aux_sym_8036 i)
  have hinj : Function.Injective τ := by
    intro i j h
    have h' := congrArg (σ k).succAbove h
    rw [hτ, hτ] at h'
    exact Fin.succAbove_right_injective (σ.injective h')
  let h_step_45591 : Equiv.Perm (Fin 3) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  have hm : (Matrix.of fun (i j : Fin 3) => ![(a ∘ σ) (k.succAbove i),
        D ((a ∘ σ) (k.succAbove i)), (c ∘ σ) (k.succAbove i)] j) =
      (Matrix.of fun (i j : Fin 3) => ![a ((σ k).succAbove i), D (a ((σ k).succAbove i)),
        c ((σ k).succAbove i)] j).submatrix h_step_45591 id := by
    ext i j
    simp [h_step_45591, hτ]
  unfold aux_sym_14
  rw [hm, Matrix.det_permute, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign h_step_45591) with h | h <;> simp [h]

theorem eq_of_valuation_derivation_lem_211 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_4 v (b ∘ σ) = aux_sym_4 v b ∧ aux_sym_2 D v (b ∘ σ) = aux_sym_2 D v b ∧ aux_sym_9735 D v δ (b ∘ σ) = aux_sym_9735 D v δ b := by
  have hA : aux_sym_4 v (b ∘ σ) = aux_sym_4 v b := finset_eq_lem_151 (fun i => v (b i)) σ
  refine ⟨hA, ?_, ?_⟩
  · unfold aux_sym_2
    rw [hA]
    congr 1
    exact finset_eq_lem_151 (fun q : Fin 4 × Fin 4 => v (aux_sym_68 D b q.1 q.2)) (σ.prodCongr σ)
  · have h : ∀ k, aux_sym_6281 D v δ (b ∘ σ) k = aux_sym_6281 D v δ b (σ k) := by
      intro k
      simp only [aux_sym_6281, hA]
      congr 1
      show v (4 * aux_sym_14 D (b ∘ σ) ((δ ∘ b) ∘ σ) k) = v (4 * aux_sym_14 D b (δ ∘ b) (σ k))
      rw [map_mul, map_mul, eq_of_valuation_derivation_lem_96]
    unfold aux_sym_9735
    rw [show aux_sym_6281 D v δ (b ∘ σ) = fun k => aux_sym_6281 D v δ b (σ k) from funext h]
    exact finset_eq_lem_151 _ σ

theorem eq_of_valuation_lem_343 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (v x) (v y) = N) (hs : v (x ^ 8 - y ^ 8) < N ^ 8) : v x = N ∧ v y = N := by
  have key : ∀ x y : F, max (v x) (v y) = N → v (x ^ 8 - y ^ 8) < N ^ 8 → v x = N := by
    intro x y hm hs
    by_contra aux_sym_8036
    have hlt : v x < N := lt_of_le_of_ne (hm ▸ le_max_left _ _) aux_sym_8036
    have h_step_18367 : v y = N := by
      rcases max_choice (v x) (v y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hlt)
      · rw [h] at hm; exact hm
    have h_step_21241 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, h_step_18367]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h_step_21241, map_pow, h_step_18367] at hs
    exact lt_irrefl _ hs
  refine ⟨key x y hm hs, key y x (by rw [max_comm]; exact hm) ?_⟩
  rw [Valuation.map_sub_swap]; exact hs

theorem eq_of_valuation_lem_319 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h1 : aux_sym v c = 1)
    (h2 : aux_sym v (aux_sym_648 c) = 1) (hnb : aux_sym_5 v c < 1) : ∀ i, v (c i) = aux_sym_4 v c := by
  have hpos := lt_of_valuation_lem_167 v c hc
  have hA : aux_sym_4 v (aux_sym_648 c) = aux_sym_4 v c := eq_of_valuation_lem_278 v c 2
  unfold aux_sym at h1 h2
  unfold aux_sym_5 aux_sym_246 at hnb
  rw [div_eq_one_iff_eq hpos.ne'] at h1
  rw [hA, div_eq_one_iff_eq hpos.ne'] at h2
  change max (v (c 2)) (v (c 3)) = aux_sym_4 v c at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at hnb
  have hb : c 0 ^ 8 - c 1 ^ 8 = c 2 ^ 8 - c 3 ^ 8 := by linear_combination heq
  obtain ⟨e0, e1⟩ := eq_of_valuation_lem_343 v (c 0) (c 1) _ h1 hnb
  obtain ⟨e2, aux_sym_7858⟩ := eq_of_valuation_lem_343 v (c 2) (c 3) _ h2 (hb ▸ hnb)
  intro i; fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact aux_sym_7858

theorem aux_eq_lem_9058 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), aux_sym_634 k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem aux_eq_lem_5461 {F : Type} [Field F] (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    aux_sym_634 k c 0 ^ 8 + aux_sym_634 k c 3 ^ 8 = aux_sym_634 k c 1 ^ 8 + aux_sym_634 k c 2 ^ 8 := by
  fin_cases k
  · exact heq
  · change c 1 ^ 8 + c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8; exact heq.symm
  · change c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8; linear_combination -heq
  · change c 3 ^ 8 + c 0 ^ 8 = c 2 ^ 8 + c 1 ^ 8; linear_combination heq

theorem eq_of_valuation_lem_214 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    v (aux_sym_634 k c 0 ^ 4 - aux_sym_634 k c 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (aux_sym_634 k c 0 ^ 4 - aux_sym_634 k c 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4) := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inl (Valuation.map_sub_swap v (c 1 ^ 4) (c 0 ^ 4))
  · exact Or.inr rfl
  · exact Or.inr (Valuation.map_sub_swap v (c 3 ^ 4) (c 2 ^ 4))

theorem ne_zero_of_valuation_derivation_lem_33 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hc : ∀ i, c i ≠ 0) (aux_sym_3246 : ∀ i, v (c i) = aux_sym_4 v c) (hjm : aux_sym_9735 D v δ c < aux_sym_2 D v c) :
    (∀ i, (c ∘ σ) i ≠ 0) ∧ (∀ i, v ((c ∘ σ) i) = aux_sym_4 v (c ∘ σ)) ∧
      aux_sym_9735 D v δ (c ∘ σ) ≤ aux_sym_2 D v (c ∘ σ) ∧ aux_sym_4 v (c ∘ σ) = aux_sym_4 v c ∧ aux_sym_2 D v (c ∘ σ) = aux_sym_2 D v c := by
  obtain ⟨h1, h2, h3⟩ := eq_of_valuation_derivation_lem_211 D v δ c σ
  exact ⟨fun i => hc (σ i), fun i => by rw [h1]; exact aux_sym_3246 (σ i), by rw [h3, h2]; exact hjm.le,
    h1, h2⟩

theorem eq_of_derivation_lem_215 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : aux_decl_519 D δ ![b 0, b 2, b 1, b 3] = aux_decl_519 D δ b := by
  simp [aux_decl_519, aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem le_of_valuation_lem_108 {F : Type} [Field F] (v : Valuation F Γ) (b c : Fin 4 → F)
    (N E Y : Γ) (hN : 0 < N) (aux_sym_989 : v (b 0) = N) (hb2 : v (b 2) = N)
    (hP : v (b 0 ^ 4 - b 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (b 0 ^ 4 - b 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4))
    (aux_sym_9197 : (E ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2)
    (aux_sym_2752 : (E ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2) :
    E ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8) (v 2) ≤ Y := by
  have hR : v (b 0 ^ 4 - b 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub v _ _).trans (by rw [map_pow, map_pow, aux_sym_989, hb2, max_self])
  have h_step_43002 : v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8 ≤
      v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4 := by
    rw [map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add], mul_div_mul_comm]
    exact mul_le_of_le_one_right' ((div_le_one₀ (pow_pos hN 4)).mpr hR)
  have hsq : (E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2 := by
    rcases hP with h | h
    · rw [h]; exact aux_sym_9197
    · rw [h]; exact aux_sym_2752
  have hle : E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2) ≤ Y := by
    by_contra hlt
    exact absurd hsq (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le (by norm_num)))
  exact le_trans (mul_le_mul_right (max_le (le_max_of_le_left h_step_43002) (le_max_right _ _)) _) hle

theorem lt_of_valuation_derivation_lem_42 (hR : AuxNs297) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (aux_sym_3142 : v 2 < 1) (hap : aux_sym_49 2 v δ) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (aux_sym_3246 : ∀ i, v (b i) = aux_sym_4 v b)
    (hjm : aux_sym_9735 D v δ b ≤ aux_sym_2 D v b) (Y : Γ)
    (hY : aux_sym_2 D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / aux_sym_4 v b ^ 8) (v 2) ≤ Y)
    (h_step_34892 : v 2 * Y < aux_sym_4 v b * v (aux_decl_519 D δ b)) :
    v (aux_decl_519 D δ b - auxDef_6083 D δ b) < v (aux_decl_519 D δ b) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    have h_step_21241 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_21241
    norm_num at h
    linear_combination h
  have hrel := (hR K F v δ aux_sym_3142 hap).1 b heq
  have hA := eq_of_derivation_lem_477 D δ b hb heq hD
  have hB := le_of_valuation_derivation_lem_147 D v δ b h2 hb heq aux_sym_3246 hrel hjm
  rw [hA]
  by_contra aux_sym_1561
  have h1 : aux_sym_4 v b * v (aux_decl_519 D δ b) ≤ aux_sym_4 v b * v (derivationDef_75 D δ b) :=
    mul_le_mul_right (not_lt.mp aux_sym_1561) _
  have h3 : v 2 * aux_sym_2 D v b ^ 2 *
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / aux_sym_4 v b ^ 8) (v 2) ≤ v 2 * Y := by
    rw [mul_assoc]; exact mul_le_mul_right hY _
  exact lt_irrefl _ (lt_of_lt_of_le h_step_34892 (h1.trans (hB.trans h3)))

theorem alg_hom_of_derivation_lem_22 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (hB : AuxNs203 S a (algebraMap K F z) X)
    (h_step_34892 : S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : ¬ aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (aux_sym_5270 : Fin 4) (aux_sym_6142 : finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) =
      aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) :
    S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q)) - valuationDerivationDef_6 D (S.w d) S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) <
      S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨aux_sym_9897, aux_sym_9176⟩ := hC K F D S.aux_sym_6643 S.δ0 a _ S.small S.aux_sym_1668 hζ hs q
  obtain ⟨hxi, -, -⟩ := aux_sym_9176 hq
  set c := aux_sym_78 a (algebraMap K F z) q with hc
  have h_step_15944 : aux_sym S.aux_sym_6643 c = 1 := le_antisymm (le_of_valuation_lem_58 S.aux_sym_6643 c aux_sym_9897.ne) (not_lt.mp hem)
  have hq' := hq
  unfold aux_sym_644 at hq'
  rw [if_neg hem] at hq'
  obtain ⟨h_step_30052, hnb, -, hjm⟩ := hq'
  have aux_sym_3246 := eq_of_valuation_lem_319 S.aux_sym_6643 c aux_sym_9897.ne aux_sym_9897.eq h_step_15944 h_step_30052 hnb
  have hN := lt_of_valuation_lem_167 S.aux_sym_6643 c aux_sym_9897.ne
  have h_step_39427 : aux_sym_2658 D S.aux_sym_6643 S.δ0 c ≤ X ^ 2 := by rw [← hxi]; exact hB.2.2.1
  have h_step_3163 : aux_sym_7 D S.aux_sym_6643 c ≤ X ^ 2 :=
    le_trans (by unfold aux_sym_2658; exact le_max_of_le_left (le_max_right _ _)) h_step_39427
  have aux_sym_4142 : (S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c ^ 2) ^ 2 ≤ X ^ 2 := by
    have h := not_le.mp h_step_47722
    rw [h_step_15944, one_mul] at h
    exact h.le.trans h_step_39427
  obtain ⟨aux_sym_9197, aux_sym_2752⟩ := le_of_valuation_derivation_lem_301 D S.aux_sym_6643 c aux_sym_9897.ne aux_sym_9897.eq aux_sym_3246
  have h_step_50827 := aux_sym_9197.trans (max_le h_step_3163 aux_sym_4142)
  have h_step_35657 := aux_sym_2752.trans (max_le h_step_3163 aux_sym_4142)
  have h_step_40690 := aux_eq_lem_5461 c aux_sym_9897.eq aux_sym_5270
  have hPb := eq_of_valuation_lem_214 S.aux_sym_6643 c aux_sym_5270
  obtain ⟨σ, hσ⟩ := aux_eq_lem_9058 c aux_sym_5270
  generalize h_step_48490 : aux_sym_634 aux_sym_5270 c = b at aux_sym_6142 h_step_40690 hPb hσ ⊢
  subst hσ
  obtain ⟨hb, hball, h_step_28598, h_step_20824, h_step_30244⟩ := ne_zero_of_valuation_derivation_lem_33 D S.aux_sym_6643 S.δ0 c σ aux_sym_9897.ne aux_sym_3246 hjm
  have h_step_33655 := le_of_valuation_lem_108 S.aux_sym_6643 (c ∘ σ) c (aux_sym_4 S.aux_sym_6643 c) (aux_sym_2 D S.aux_sym_6643 c) X hN
    ((hball 0).trans h_step_20824) ((hball 2).trans h_step_20824) hPb h_step_50827 h_step_35657
  have hY := h_step_33655
  rw [← h_step_20824, ← h_step_30244] at hY
  have hF0 : valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (c ∘ σ) = aux_decl_519 D S.δ0 (c ∘ σ) := by
    unfold valuationDerivationDef_6; rw [if_pos (hball 0)]
  have h_step_29876 : S.aux_sym_6643 2 * X < aux_sym_4 S.aux_sym_6643 (c ∘ σ) * S.aux_sym_6643 (aux_decl_519 D S.δ0 (c ∘ σ)) := by
    rw [← hF0, ← eq_of_valuation_derivation_lem_150, ← aux_sym_6142, ← aux_sym_9403]; exact h_step_34892
  have h_step_2030 := lt_of_valuation_derivation_lem_42 hR K F D S.aux_sym_6643 S.δ0 S.small S.aux_sym_1668 (c ∘ σ) hb h_step_40690 hball h_step_28598 X
    hY h_step_29876
  rw [hF0]
  unfold valuationDerivationDef_6
  split_ifs with h1 h2
  · rw [sub_self, map_zero]
    exact zero_lt_iff.mpr fun h0 => by rw [h0, mul_zero] at h_step_29876; exact not_lt_zero' h_step_29876
  · exact h_step_2030
  · have hb' : (![(c ∘ σ) 0, (c ∘ σ) 2, (c ∘ σ) 1, (c ∘ σ) 3] : Fin 4 → F) =
        c ∘ ⇑((Equiv.swap 1 2).trans σ) := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hb2, h_step_557, h_step_566, h_step_1753, h_step_11159⟩ :=
      ne_zero_of_valuation_derivation_lem_33 D S.aux_sym_6643 S.δ0 c ((Equiv.swap 1 2).trans σ) aux_sym_9897.ne aux_sym_3246 hjm
    rw [← eq_of_derivation_lem_215 D S.δ0 (c ∘ σ), hb']
    refine lt_of_valuation_derivation_lem_42 hR K F D S.aux_sym_6643 S.δ0 S.small S.aux_sym_1668 _ hb2 ?_ h_step_557 h_step_566 X ?_ ?_
    · rw [← hb']
      change (c ∘ σ) 0 ^ 8 + (c ∘ σ) 3 ^ 8 = (c ∘ σ) 2 ^ 8 + (c ∘ σ) 1 ^ 8
      rw [h_step_40690, add_comm]
    · rw [h_step_11159, h_step_1753, ← hb']
      change aux_sym_2 D S.aux_sym_6643 c ^ 2 * max (S.aux_sym_6643 (((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4) *
        ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 1 ^ 4)) / aux_sym_4 S.aux_sym_6643 c ^ 8) (S.aux_sym_6643 2) ≤ X
      rw [mul_comm ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4)]
      exact h_step_33655
    · rw [h_step_1753, ← h_step_20824, ← hb', eq_of_derivation_lem_215]
      exact h_step_29876

theorem eq_of_valuation_lem_71 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have hd : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hs : v (c 0 ^ 8 - c 1 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    refine Valuation.map_sub_lt v ?_ ?_
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h) zero_le (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h) zero_le (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with hlt | he | hgt
  · have h_step_21241 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    have aux_sym_6589 := Valuation.map_sub_eq_of_lt_right v h_step_21241
    rw [hd, map_pow] at aux_sym_6589
    rw [max_eq_right (le_of_lt hlt), ← aux_sym_6589] at hs
    exact absurd hs (lt_irrefl _)
  · exact he
  · have h_step_21241 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)
    have aux_sym_6589 := Valuation.map_sub_eq_of_lt_left v h_step_21241
    rw [hd, map_pow] at aux_sym_6589
    rw [max_eq_left (le_of_lt hgt), ← aux_sym_6589] at hs
    exact absurd hs (lt_irrefl _)

theorem lt_of_valuation_lem_143 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) :
    v (c 0) < aux_sym_4 v c ∧ v (c 1) < aux_sym_4 v c ∧ v (c 2) = aux_sym_4 v c ∧ v (c 3) = aux_sym_4 v c := by
  have h23 := eq_of_valuation_lem_71 v c heq h
  have h4 : aux_sym_4 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := finset_eq_lem_63
  rw [max_eq_right (le_of_lt h), ← h23, max_self] at h4
  rw [← h23, max_self] at h
  refine ⟨?_, ?_, h4.symm, by rw [← h23, h4]⟩
  · rw [h4]; exact lt_of_le_of_lt (le_max_left _ _) h
  · rw [h4]; exact lt_of_le_of_lt (le_max_right _ _) h

theorem eq_of_valuation_derivation_lem_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (aux_sym_6589 : v (c 0) < aux_sym_4 v c ∧ v (c 1) < aux_sym_4 v c ∧ v (c 2) = aux_sym_4 v c ∧ v (c 3) = aux_sym_4 v c)
    (hv' : v' (c 0) < aux_sym_4 v' c ∧ v' (c 1) < aux_sym_4 v' c ∧ v' (c 2) = aux_sym_4 v' c ∧ v' (c 3) = aux_sym_4 v' c)
    (k : Fin 4) : valuationDerivationDef_6 D v' δ (aux_sym_634 k c) = valuationDerivationDef_6 D v δ (aux_sym_634 k c) := by
  obtain ⟨h0, h1, h2, h3⟩ := aux_sym_6589
  obtain ⟨h_step_51736, h_step_48525, h2', h_step_54981⟩ := hv'
  unfold valuationDerivationDef_6
  rw [eq_of_valuation_lem_278, eq_of_valuation_lem_278]
  fin_cases k <;>
    simp [aux_sym_634, aux_sym_648, h2, h3, h2', h_step_54981, ne_of_lt h0, ne_of_lt h1, ne_of_lt h_step_51736, ne_of_lt h_step_48525]

theorem alg_hom_of_derivation_lem_9 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (hB : AuxNs203 S a (algebraMap K F z) X)
    (h_step_34892 : S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : ¬ aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (aux_sym_5270 : Fin 4) (aux_sym_6142 : finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) =
      aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) :
    S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q)) - valuationDerivationDef_6 D (S.w d) S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) <
      S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨aux_sym_9897, -⟩ := hC K F D S.aux_sym_6643 S.δ0 a _ S.small S.aux_sym_1668 hζ hs q
  set c := aux_sym_78 a (algebraMap K F z) q with hc
  have hpos := lt_of_valuation_lem_167 S.aux_sym_6643 c aux_sym_9897.ne
  have hm : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < aux_sym_4 S.aux_sym_6643 c := by
    unfold aux_sym at hem
    rwa [div_lt_one₀ hpos] at hem
  have h4 : aux_sym_4 S.aux_sym_6643 c = max (max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1))) (max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3))) :=
    finset_eq_lem_63
  have hm0 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) := by
    rw [h4] at hm
    rcases lt_max_iff.mp hm with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hs0 := lt_of_valuation_lem_143 S.aux_sym_6643 c aux_sym_9897.eq hm0
  have h0 := hs0.1
  have h1 := hs0.2.1
  have h2 := hs0.2.2.1
  have h_step_23904 : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) := by
    refine lt_of_lt_of_le (max_lt ?_ ?_) (le_max_left _ _)
    · exact aux_lt_lem_159 S (by rw [h2]; exact h0) d
    · exact aux_lt_lem_159 S (by rw [h2]; exact h1) d
  rw [eq_of_valuation_derivation_lem_100 D S.aux_sym_6643 (S.w d) S.δ0 c hs0 (lt_of_valuation_lem_143 (S.w d) c aux_sym_9897.eq h_step_23904) aux_sym_5270,
    sub_self, map_zero]
  have hn := eq_of_valuation_derivation_lem_150 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 c)
  rw [← aux_sym_6142, ← aux_sym_9403] at hn
  have hp : 0 < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) := lt_of_le_of_lt zero_le h_step_34892
  rw [hn] at hp
  refine zero_lt_iff.mpr fun h_step_51736 => ?_
  rw [h_step_51736, mul_zero] at hp
  exact lt_irrefl _ hp

theorem eq_of_valuation_lem_261 {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N := by
  have hg : v g ≤ N := hmax ▸ le_max_left _ _
  by_contra aux_sym_8036
  have hlt : v g < N := lt_of_le_of_ne hg aux_sym_8036
  have hhN : v h = N := by
    rcases le_total (v g) (v h) with h1 | h1
    · rwa [max_eq_right h1] at hmax
    · rw [max_eq_left h1] at hmax; exact absurd hmax (ne_of_lt hlt)
  have h_step_21241 : v (g ^ 8) < N ^ 8 := by
    rw [map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have e : h ^ 8 = g ^ 8 - (g ^ 8 - h ^ 8) := by ring
  have hs := Valuation.map_sub v (g ^ 8) (g ^ 8 - h ^ 8)
  rw [← e, map_pow, hhN] at hs
  exact lt_irrefl _ (lt_of_le_of_lt hs (max_lt h_step_21241 hd))

theorem eq_of_valuation_lem_365 {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N ∧ v h = N :=
  ⟨eq_of_valuation_lem_261 v N g h hmax hd,
    eq_of_valuation_lem_261 v N h g (by rw [max_comm]; exact hmax)
      (by rw [Valuation.map_sub_swap]; exact hd)⟩

theorem eq_of_valuation_lem_160 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) (hN : aux_sym_4 v x ≠ 0) (h1 : aux_sym v x = 1)
    (h2 : aux_sym v (aux_sym_648 x) = 1) (hnb : aux_sym_5 v x < 1) : ∀ i, v (x i) = aux_sym_4 v x := by
  have hA : aux_sym_4 v (aux_sym_648 x) = aux_sym_4 v x := eq_of_valuation_lem_278 v x 2
  unfold aux_sym at h1 h2
  rw [hA] at h2
  rw [div_eq_one_iff_eq hN] at h1 h2
  have h2' : max (v (x 2)) (v (x 3)) = aux_sym_4 v x := h2
  unfold aux_sym_5 at hnb
  rw [div_lt_one₀ (pow_pos (zero_lt_iff.mpr hN) 8)] at hnb
  have aux_sym_5488 : v (x 2 ^ 8 - x 3 ^ 8) < aux_sym_4 v x ^ 8 := by
    have e : x 2 ^ 8 - x 3 ^ 8 = aux_sym_246 x := by unfold aux_sym_246; linear_combination (-1 : F) * heq
    rw [e]; exact hnb
  obtain ⟨a0, a1⟩ := eq_of_valuation_lem_365 v _ _ _ h1 hnb
  obtain ⟨a2, a3⟩ := eq_of_valuation_lem_365 v _ _ _ h2' aux_sym_5488
  intro i
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3

theorem aux_eq_lem_1867 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), aux_sym_634 k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem le_of_valuation_derivation_lem_389 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (x : Fin 4 → F)
    (hφ : ∀ i, v (δ' (x i) - δ (x i) - φ * D (x i)) ≤ v 2 * v (x i))
    (hN : aux_sym_4 v x ≠ 0) (h2 : v 2 ≤ 1) (hjm : aux_sym_9735 D v δ x ≤ aux_sym_2 D v x) (k : Fin 4) :
    v (aux_sym_3 D δ x k ^ 2 - aux_sym_3 D δ' x k ^ 2) ≤ v 8 * aux_sym_2 D v x ^ 2 * aux_sym_4 v x ^ 6 := by
  have hB := le_of_valuation_derivation_lem_44 D v δ δ' φ x hφ k
  have h_step_21241 : v 8 ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one' h2 3
  have hm : v (aux_sym_3 D δ x k) ≤ aux_sym_2 D v x * aux_sym_4 v x ^ 3 := by
    have h1 : aux_sym_6281 D v δ x k ≤ aux_sym_9735 D v δ x := Finset.le_sup (f := aux_sym_6281 D v δ x) (Finset.mem_univ k)
    have h3 : v (aux_sym_3 D δ x k) = aux_sym_6281 D v δ x k * aux_sym_4 v x ^ 3 := by
      unfold aux_sym_6281; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [h3]; exact mul_le_mul_left (h1.trans hjm) _
  have hd : v (aux_sym_3 D δ' x k - aux_sym_3 D δ x k) ≤ aux_sym_2 D v x * aux_sym_4 v x ^ 3 :=
    hB.trans (mul_le_of_le_one_left' h_step_21241)
  have hs : v (aux_sym_3 D δ x k + aux_sym_3 D δ' x k) ≤ aux_sym_2 D v x * aux_sym_4 v x ^ 3 := by
    have e : aux_sym_3 D δ x k + aux_sym_3 D δ' x k = 2 * aux_sym_3 D δ x k + (aux_sym_3 D δ' x k - aux_sym_3 D δ x k) := by ring
    rw [e]
    refine (Valuation.map_add v _ _).trans (max_le ?_ hd)
    rw [map_mul]; exact (mul_le_of_le_one_left' h2).trans hm
  have e : aux_sym_3 D δ x k ^ 2 - aux_sym_3 D δ' x k ^ 2 =
      (aux_sym_3 D δ x k - aux_sym_3 D δ' x k) * (aux_sym_3 D δ x k + aux_sym_3 D δ' x k) := by ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc v (aux_sym_3 D δ' x k - aux_sym_3 D δ x k) * v (aux_sym_3 D δ x k + aux_sym_3 D δ' x k)
        ≤ (v 8 * (aux_sym_2 D v x * aux_sym_4 v x ^ 3)) * (aux_sym_2 D v x * aux_sym_4 v x ^ 3) := mul_le_mul' hB hs
    _ = v 8 * aux_sym_2 D v x ^ 2 * aux_sym_4 v x ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem aux_lt_lem_771 (N E e M R : Γ) (hR : R * N ^ 7 = 1) (hM : M ≤ e * N ^ 6)
    (he : e < N * E) : M * R < E := by
  by_contra h
  replace h := not_lt.mp h
  have h1 : N * E ≤ N * (M * R) := mul_le_mul_right h N
  have h2 : N * (M * R) ≤ N * (e * N ^ 6 * R) := mul_le_mul_right (mul_le_mul_left hM R) N
  have h3 : N * (e * N ^ 6 * R) = e := by
    calc N * (e * N ^ 6 * R) = e * (R * (N ^ 6 * N)) := by ac_rfl
      _ = e := by rw [← pow_succ, hR, mul_one]
  exact lt_irrefl _ (he.trans_le (h1.trans (h2.trans h3.le)))

theorem eq_of_valuation_derivation_lem_328 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (aux_decl_519 D δ x - aux_decl_519 D δ' x) = v (aux_sym_3 D δ x 0 ^ 2 - aux_sym_3 D δ' x 0 ^ 2) * (v (x 0) ^ 7)⁻¹ := by
  have e : aux_decl_519 D δ x - aux_decl_519 D δ' x = (aux_sym_3 D δ x 0 ^ 2 - aux_sym_3 D δ' x 0 ^ 2) * (x 0 ^ 7)⁻¹ := by
    unfold aux_decl_519; ring
  rw [e, map_mul, map_inv₀, map_pow]

theorem of_valuation_derivation_lem_17 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (auxDef_6083 D δ x - auxDef_6083 D δ' x) =
      v (aux_sym_3 D δ x 2 ^ 2 - aux_sym_3 D δ' x 2 ^ 2) * (v (x 0) ^ 7 / v (x 2) ^ 14) := by
  have e : auxDef_6083 D δ x - auxDef_6083 D δ' x =
      (aux_sym_3 D δ x 2 ^ 2 - aux_sym_3 D δ' x 2 ^ 2) * (x 0 ^ 7 / x 2 ^ 14) := by
    unfold auxDef_6083; ring
  rw [e, map_mul, map_div₀, map_pow, map_pow]

theorem alg_hom_of_derivation_lem (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (hB : AuxNs203 S a (algebraMap K F z) X)
    (h_step_34892 : S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : ¬ aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (aux_sym_5270 : Fin 4) (aux_sym_6142 : finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) =
      aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) :
    S.aux_sym_6643 (valuationDerivationDef_6 D (S.w d) S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q)) - valuationDerivationDef_6 D (S.w d) (S.δ d) (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) <
      S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨aux_sym_9897, aux_sym_9176⟩ := hC K F D S.aux_sym_6643 S.δ0 a _ S.small S.aux_sym_1668 hζ hs q
  obtain ⟨hxi, -, -⟩ := aux_sym_9176 hq
  obtain ⟨φ, hφ⟩ := S.compat d
  set c := aux_sym_78 a (algebraMap K F z) q with hc
  set b := aux_sym_634 aux_sym_5270 c with hb
  have h2 : S.aux_sym_6643 2 ≤ 1 := by
    have h := S.small; simp only [Nat.cast_ofNat] at h; exact h.le
  have hφ' : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
    intro g; have h := hφ g; simp only [Nat.cast_ofNat] at h; exact h
  have hN : aux_sym_4 S.aux_sym_6643 c ≠ 0 := ne_of_gt (lt_of_valuation_lem_167 S.aux_sym_6643 c aux_sym_9897.ne)
  have hR := hq
  unfold aux_sym_644 at hR
  rw [if_neg hem] at hR
  obtain ⟨h_step_30052, hnb, -, hjm⟩ := hR
  have h_step_15944 : aux_sym S.aux_sym_6643 c = 1 := le_antisymm (le_of_valuation_lem_58 S.aux_sym_6643 c aux_sym_9897.ne) (not_lt.mp hem)
  have aux_sym_3246 := eq_of_valuation_lem_160 S.aux_sym_6643 c aux_sym_9897.eq hN h_step_15944 h_step_30052 hnb
  have hE : S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c ^ 2 < aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 b) := by
    have h_step_26472 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 b) := by
      rw [aux_sym_9403, aux_sym_6142, eq_of_valuation_derivation_lem_150, eq_of_valuation_lem_278]
    have hX : S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c ^ 2 < X := by
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [h_step_15944, one_mul] at h_step_47722
      refine lt_of_lt_of_le (not_le.mp h_step_47722) ?_
      rw [← hxi]; exact hB.2.2.1
    have h_step_21241 : S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c ^ 2 = S.aux_sym_6643 2 * (S.aux_sym_6643 2 * (S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c ^ 2)) := by
      rw [show (8 : F) = 2 * 2 * 2 by norm_num, map_mul, map_mul]; simp only [mul_assoc]
    rw [h_step_21241, ← h_step_26472]
    refine lt_of_le_of_lt ?_ h_step_34892
    exact mul_le_mul_right ((mul_le_of_le_one_left' h2).trans hX.le) _
  obtain ⟨σ, hσ⟩ := aux_eq_lem_1867 c aux_sym_5270
  rw [← hb] at hσ
  obtain ⟨h_step_20824, h_step_30244, h_step_28598⟩ := eq_of_valuation_derivation_lem_211 D S.aux_sym_6643 S.δ0 c σ
  rw [← hσ] at h_step_20824 h_step_30244 h_step_28598
  have hball : ∀ i, S.aux_sym_6643 (b i) = aux_sym_4 S.aux_sym_6643 c := by
    intro i; rw [hσ]; exact aux_sym_3246 (σ i)
  have h_step_24318 : aux_sym_4 S.aux_sym_6643 b ≠ 0 := by rw [h_step_20824]; exact hN
  have h_step_55936 : aux_sym_9735 D S.aux_sym_6643 S.δ0 b ≤ aux_sym_2 D S.aux_sym_6643 b := by rw [h_step_28598, h_step_30244]; exact hjm.le
  have h_step_35908 : aux_sym_4 S.aux_sym_6643 c ^ 7 / aux_sym_4 S.aux_sym_6643 c ^ 14 * aux_sym_4 S.aux_sym_6643 c ^ 7 = 1 := by
    rw [div_mul_eq_mul_div, ← pow_add]; exact div_self (pow_ne_zero _ hN)
  generalize S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 b) = G at hE ⊢
  unfold valuationDerivationDef_6
  split_ifs with hi1 aux_sym_3241
  · rw [eq_of_valuation_derivation_lem_328, hball 0]
    have hsq := le_of_valuation_derivation_lem_389 D S.aux_sym_6643 S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) h_step_24318 h2 h_step_55936 0
    rw [h_step_30244, h_step_20824] at hsq
    exact aux_lt_lem_771 _ _ _ _ _ (inv_mul_cancel₀ (pow_ne_zero 7 hN)) hsq hE
  · rw [of_valuation_derivation_lem_17, hball 0, hball 2]
    have hsq := le_of_valuation_derivation_lem_389 D S.aux_sym_6643 S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) h_step_24318 h2 h_step_55936 2
    rw [h_step_30244, h_step_20824] at hsq
    exact aux_lt_lem_771 _ _ _ _ _ h_step_35908 hsq hE
  · have hb' : ![b 0, b 2, b 1, b 3] = b ∘ Equiv.swap 1 2 := by
      funext i; fin_cases i <;> rfl
    obtain ⟨h_step_14239, h_step_42118, h_step_20577⟩ := eq_of_valuation_derivation_lem_211 D S.aux_sym_6643 S.δ0 b (Equiv.swap 1 2)
    rw [hb', of_valuation_derivation_lem_17]
    have hx0 : S.aux_sym_6643 ((b ∘ Equiv.swap 1 2) 0) = aux_sym_4 S.aux_sym_6643 c := hball _
    have hx2 : S.aux_sym_6643 ((b ∘ Equiv.swap 1 2) 2) = aux_sym_4 S.aux_sym_6643 c := hball _
    rw [hx0, hx2]
    have hsq := le_of_valuation_derivation_lem_389 D S.aux_sym_6643 S.δ0 (S.δ d) φ (b ∘ Equiv.swap 1 2)
      (fun i => hφ' _) (by rw [h_step_14239]; exact h_step_24318) h2 (by rw [h_step_20577, h_step_42118]; exact h_step_55936) 2
    rw [h_step_42118, h_step_14239, h_step_30244, h_step_20824] at hsq
    exact aux_lt_lem_771 _ _ _ _ _ h_step_35908 hsq hE

theorem eq_of_derivation_lem_204 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    aux_sym_3 D δ' c 2 - aux_sym_3 D δ c 2 = 4 * ((δ' (c 0) - δ (c 0) - φ * D (c 0)) * aux_sym_68 D c 1 3 -
      (δ' (c 1) - δ (c 1) - φ * D (c 1)) * aux_sym_68 D c 0 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * aux_sym_68 D c 0 1) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp [aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem eq_of_derivation_lem_808 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : aux_sym_3 D δ (aux_sym_648 c) 0 = aux_sym_3 D δ c 2 := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  unfold aux_sym_3
  congr 1
  simp [aux_sym_14, aux_sym_648, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem eq_of_valuation_lem_361 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) : v (c 2) = v (c 3) := by
  have h_step_21241 := Valuation.map_eq_of_sub_lt v h
  rw [map_pow, map_pow] at h_step_21241
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h_step_21241

theorem eq_of_valuation_lem_51 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h0 : v (c 0) < v (c 2)) (h1 : v (c 1) < v (c 2))
    (h23 : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) :
    v (c 2) = v (c 3) ∧ aux_sym_4 v c = v (c 2) := by
  have e := eq_of_valuation_lem_361 v c h23
  refine ⟨e, ?_⟩
  have h4 : aux_sym_4 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := finset_eq_lem_63
  rw [h4, ← e, max_self]
  exact max_eq_right (max_le h0.le h1.le)

theorem alg_hom_of_derivation_lem_14 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (hB : AuxNs203 S a (algebraMap K F z) X)
    (h_step_34892 : S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : ¬ aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (aux_sym_5270 : Fin 4) (aux_sym_6142 : finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) =
      aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hk : aux_sym_5270 = 0 ∨ aux_sym_5270 = 2) :
    S.aux_sym_6643 (valuationDerivationDef_6 D (S.w d) S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q)) - valuationDerivationDef_6 D (S.w d) (S.δ d) (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) <
      S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨aux_sym_9897, aux_sym_9176⟩ := hC K F D S.aux_sym_6643 S.δ0 a _ S.small S.aux_sym_1668 hζ hs q
  have hxi := (aux_sym_9176 hq).1
  have hX2 := hB.2.2.1
  set c := aux_sym_78 a (algebraMap K F z) q with hc
  have h_step_39173 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  have h_step_31538 : S.aux_sym_6643 2 ≤ 1 := h_step_39173.le
  have h_step_7190 : 0 < aux_sym_4 S.aux_sym_6643 c := lt_of_valuation_lem_167 S.aux_sym_6643 c aux_sym_9897.ne
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := h_step_7190.ne'
  have hle : ∀ i, S.aux_sym_6643 (c i) ≤ aux_sym_4 S.aux_sym_6643 c := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (c i)) (Finset.mem_univ i)
  have h_step_44168 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < aux_sym_4 S.aux_sym_6643 c := by
    have h := hem
    unfold aux_sym at h
    rwa [div_lt_one₀ h_step_7190] at h
  have h0 : S.aux_sym_6643 (c 0) < aux_sym_4 S.aux_sym_6643 c := lt_of_le_of_lt (le_max_left _ _) h_step_44168
  have h1 : S.aux_sym_6643 (c 1) < aux_sym_4 S.aux_sym_6643 c := lt_of_le_of_lt (le_max_right _ _) h_step_44168
  have h4 : aux_sym_4 S.aux_sym_6643 c = max (max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1))) (max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3))) :=
    finset_eq_lem_63
  have h_step_10407 : aux_sym_4 S.aux_sym_6643 c ≤ max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) := by
    by_contra hcon
    have h5 := max_lt h_step_44168 (not_le.mp hcon)
    rw [← h4] at h5
    exact lt_irrefl _ h5
  have h_step_44779 : S.aux_sym_6643 (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 S.aux_sym_6643 c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * aux_sym_9897.eq
    rw [e]
    exact Valuation.map_sub_lt _ (by rw [map_pow]; exact pow_lt_pow_left₀ h0 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h1 zero_le (by norm_num))
  have h_step_8410 : S.aux_sym_6643 (c 2 ^ 8 - c 3 ^ 8) < S.aux_sym_6643 (c 3 ^ 8) := by
    rcases le_max_iff.mp h_step_10407 with h | h
    · have e2 : S.aux_sym_6643 (c 2 ^ 8) = aux_sym_4 S.aux_sym_6643 c ^ 8 := by rw [map_pow, le_antisymm (hle 2) h]
      have aux_sym_7858 : S.aux_sym_6643 (c 3 ^ 8) = S.aux_sym_6643 (c 2 ^ 8) := by
        have aux_sym_10106 := Valuation.map_sub_eq_of_lt_left S.aux_sym_6643    (x := c 2 ^ 8) (y := c 2 ^ 8 - c 3 ^ 8)
          (by rw [e2]; exact h_step_44779)
        rwa [sub_sub_cancel] at aux_sym_10106
      rw [aux_sym_7858, e2]
      exact h_step_44779
    · rw [map_pow, le_antisymm (hle 3) h]
      exact h_step_44779
  have h_step_23490 := eq_of_valuation_lem_361 S.aux_sym_6643 c h_step_8410
  have aux_sym_514 : S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c := by
    rw [← h_step_23490, max_self] at h_step_10407
    exact le_antisymm (hle 2) h_step_10407
  have h_step_51736 : S.aux_sym_6643 (c 0) < S.aux_sym_6643 (c 2) := by rw [aux_sym_514]; exact h0
  have h_step_48525 : S.aux_sym_6643 (c 1) < S.aux_sym_6643 (c 2) := by rw [aux_sym_514]; exact h1
  obtain ⟨-, aux_sym_5488⟩ := eq_of_valuation_lem_51 (S.w d) c (aux_lt_lem_159 S h_step_51736 d) (aux_lt_lem_159 S h_step_48525 d) (aux_lt_lem_159 S h_step_8410 d)
  have aux_sym_6653 : S.w d (c 0) ≠ aux_sym_4 (S.w d) c := by rw [aux_sym_5488]; exact (aux_lt_lem_159 S h_step_51736 d).ne
  have hR := hq
  unfold aux_sym_644 at hR
  rw [if_pos hem] at hR
  obtain ⟨hpn, hmn⟩ := hR
  have aux_sym_7333 : S.aux_sym_6643 (c 0) ≤ aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c := by
    unfold aux_sym; rw [div_mul_cancel₀ _ aux_sym_6804]; exact le_max_left _ _
  have hM1 : S.aux_sym_6643 (c 1) ≤ aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c := by
    unfold aux_sym; rw [div_mul_cancel₀ _ aux_sym_6804]; exact le_max_right _ _
  have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D c i j) ≤ aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := fun i j => by
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_step_16741 : S.aux_sym_6643 (aux_sym_68 D c 0 1) ≤ aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
    unfold aux_sym_2030 at hpn
    rw [← div_mul_cancel₀ (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (pow_ne_zero 2 aux_sym_6804)]
    exact mul_le_mul' hpn.le le_rfl
  have hm : S.aux_sym_6643 (aux_sym_3 D S.δ0 c 2) ≤ aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
    unfold aux_sym_6281 at hmn
    rw [← div_mul_cancel₀ (S.aux_sym_6643 (aux_sym_3 D S.δ0 c 2)) (pow_ne_zero 3 aux_sym_6804)]
    exact mul_le_mul' hmn.le le_rfl
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    exact_mod_cast hφ g
  have h3 : aux_sym_4 S.aux_sym_6643 c ^ 3 = aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := pow_succ' _ 2
  have h_step_29344 : ∀ i j k, S.aux_sym_6643 (c i) ≤ aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c →
      S.aux_sym_6643 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * aux_sym_68 D c j k) ≤
        S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) := by
    intro i j k hi
    rw [map_mul]
    calc _ ≤ (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c)) * (aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl hi)) (aux_sym_7039 j k)
      _ = _ := by rw [h3]; ac_rfl
  have aux_sym_9222 : S.aux_sym_6643 ((S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * aux_sym_68 D c 0 1) ≤
      S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) := by
    rw [map_mul]
    calc _ ≤ (S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 c) * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl (hle 3))) h_step_16741
      _ = _ := by rw [h3]; ac_rfl
  have h_step_21241 : S.aux_sym_6643 8 = S.aux_sym_6643 4 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
  have h_step_6129 : S.aux_sym_6643 4 = S.aux_sym_6643 2 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
  have h_step_14486 : S.aux_sym_6643 8 ≤ 1 := by
    rw [h_step_21241, h_step_6129]
    exact mul_le_one' (mul_le_one' h_step_31538 h_step_31538) h_step_31538
  have hdm : S.aux_sym_6643 (aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) ≤
      S.aux_sym_6643 8 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) := by
    rw [eq_of_derivation_lem_204 D S.δ0 (S.δ d) φ c, map_mul, h_step_21241, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (h_step_29344 0 1 3 aux_sym_7333) (h_step_29344 1 0 3 hM1)) aux_sym_9222
  have hm' : S.aux_sym_6643 (aux_sym_3 D (S.δ d) c 2) ≤ aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
    have e : aux_sym_3 D (S.δ d) c 2 = aux_sym_3 D S.δ0 c 2 + (aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) := by ring
    rw [e]
    exact Valuation.map_add_le _ hm (le_trans hdm (mul_le_of_le_one_left' h_step_14486))
  have hsq : S.aux_sym_6643 (aux_sym_3 D S.δ0 c 2 ^ 2 - aux_sym_3 D (S.δ d) c 2 ^ 2) ≤
      S.aux_sym_6643 8 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) *
        (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) := by
    have e : aux_sym_3 D S.δ0 c 2 ^ 2 - aux_sym_3 D (S.δ d) c 2 ^ 2 =
        -(aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) * (aux_sym_3 D S.δ0 c 2 + aux_sym_3 D (S.δ d) c 2) := by ring
    rw [e, map_mul, Valuation.map_neg]
    exact mul_le_mul' hdm (Valuation.map_add_le _ hm hm')
  have aux_sym_4336 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
      aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 c)) := by
    rw [aux_sym_9403, aux_sym_6142, eq_of_valuation_derivation_lem_150, eq_of_valuation_lem_278]
  have hXE : S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 < X := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_lt_of_le (not_le.mp h_step_47722) ?_)
    rw [← hxi]
    exact hX2
  have h_step_51484 : S.aux_sym_6643 8 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) := by
    refine lt_of_le_of_lt ?_ h_step_34892
    rw [h_step_21241, h_step_6129, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact le_trans (mul_le_of_le_one_left' h_step_31538) hXE.le
  have h_step_20283 : S.aux_sym_6643 ((aux_sym_3 D S.δ0 c 2 ^ 2 - aux_sym_3 D (S.δ d) c 2 ^ 2) / c 2 ^ 7) <
      S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 c)) := by
    rw [map_div₀, map_pow, aux_sym_514, div_lt_iff₀ (pow_pos h_step_7190 7)]
    have aux_sym_10106 : aux_sym_4 S.aux_sym_6643 c ^ 6 = aux_sym_4 S.aux_sym_6643 c ^ 3 * aux_sym_4 S.aux_sym_6643 c ^ 3 := pow_add _ 3 3
    have h7 : aux_sym_4 S.aux_sym_6643 c ^ 7 = aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 6 := pow_succ' _ 6
    calc _ ≤ _ := hsq
      _ = S.aux_sym_6643 8 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 * aux_sym_4 S.aux_sym_6643 c ^ 6 := by rw [aux_sym_10106, sq]; ac_rfl
      _ < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) * aux_sym_4 S.aux_sym_6643 c ^ 6 :=
          mul_lt_mul_of_pos_right h_step_51484 (pow_pos h_step_7190 6)
      _ = _ := by rw [aux_sym_4336, h7]; ac_rfl
  rcases hk with rfl | rfl
  ·
    have h_step_2061 : aux_sym_634 0 c = c := rfl
    rw [h_step_2061] at h_step_20283 ⊢
    have h_step_54728 : S.w d (c 2) = aux_sym_4 (S.w d) c := aux_sym_5488.symm
    have f1 : ∀ δ, valuationDerivationDef_6 D (S.w d) δ c = auxDef_6083 D δ c := fun δ => by
      unfold valuationDerivationDef_6
      rw [if_neg aux_sym_6653, if_pos h_step_54728]
    rw [f1, f1]
    have e : auxDef_6083 D S.δ0 c - auxDef_6083 D (S.δ d) c =
        (c 0 / c 2) ^ 7 * ((aux_sym_3 D S.δ0 c 2 ^ 2 - aux_sym_3 D (S.δ d) c 2 ^ 2) / c 2 ^ 7) := by
      have h_step_41168 : c 2 ≠ 0 := aux_sym_9897.ne 2
      unfold auxDef_6083
      field_simp
      ring
    rw [e, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)) h_step_20283
    rw [map_div₀, div_le_one₀ (lt_of_le_of_lt zero_le h_step_51736)]
    exact h_step_51736.le
  ·
    have aux_sym_969 : aux_sym_634 2 c = aux_sym_648 c := rfl
    rw [aux_sym_969] at h_step_20283 ⊢
    have h_step_8017 : S.w d (aux_sym_648 c 0) = aux_sym_4 (S.w d) (aux_sym_648 c) := by
      have hA : aux_sym_4 (S.w d) (aux_sym_648 c) = aux_sym_4 (S.w d) c := eq_of_valuation_lem_278 (S.w d) c 2
      rw [hA]
      exact aux_sym_5488.symm
    have f1 : ∀ δ, valuationDerivationDef_6 D (S.w d) δ (aux_sym_648 c) = aux_decl_519 D δ (aux_sym_648 c) := fun δ => by
      unfold valuationDerivationDef_6
      rw [if_pos h_step_8017]
    rw [f1, f1]
    have e : aux_decl_519 D S.δ0 (aux_sym_648 c) - aux_decl_519 D (S.δ d) (aux_sym_648 c) =
        (aux_sym_3 D S.δ0 c 2 ^ 2 - aux_sym_3 D (S.δ d) c 2 ^ 2) / aux_sym_648 c 0 ^ 7 := by
      unfold aux_decl_519
      rw [eq_of_derivation_lem_808, eq_of_derivation_lem_808]
      ring
    rw [e]
    exact h_step_20283

theorem aux_lt_lem_406 {x y c : Γ} (h : x < y) (hc : c ≠ 0) : x * c < y * c := by
  by_contra h'
  have h3 : y * c ≤ x * c := not_lt.mp h'
  have h2 : y * c * c⁻¹ ≤ x * c * c⁻¹ := by gcongr
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at h2
  exact absurd h (not_lt.mpr h2)

theorem lt_of_valuation_lem_195 {F : Type} [Field F] (v : Valuation F Γ) (A P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((A * x ^ 2 + P) / B) * N)
    (h1 : v A * v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v A * v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) < v ((A * x ^ 2 + P) / B) := by
  have h_step_47838 : v B ≠ 0 := (Valuation.ne_zero_iff v).mpr hB
  have hd : (A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B = A * ((x - y) * (x + y)) / B := by
    field_simp; ring
  have hY' : v ((A * x ^ 2 + P) / B) * v B = v (A * x ^ 2 + P) := by
    rw [map_div₀, div_mul_cancel₀ _ h_step_47838]
  have hD' : v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) * v B =
      v A * (v (x - y) * v (x + y)) := by
    rw [hd, map_div₀, div_mul_cancel₀ _ h_step_47838, map_mul, map_mul]
  have hxy : v (x + y) ≤ max (v x) (v (x - y)) := by
    have e1 : x + y = x + (x - (x - y)) := by ring
    have e2 := Valuation.map_add v x (x - (x - y))
    have aux_sym_7858 := Valuation.map_sub v x (x - y)
    rw [← e1] at e2
    exact le_trans e2 (max_le (le_max_left _ _) aux_sym_7858)
  set Y := v ((A * x ^ 2 + P) / B)
  set Δ := v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B)
  set t := v (x - y)
  have key : ∀ Z : Γ, Z * v B * N ≤ M * v B → Z < Y := by
    intro Z aux_sym_5944
    have h3 : M * v B < Y * N * v B := aux_lt_lem_406 hY h_step_47838
    have h4 : Z * (v B * N) < Y * (v B * N) := by
      calc Z * (v B * N) = Z * v B * N := by rw [mul_assoc]
        _ ≤ M * v B := aux_sym_5944
        _ < Y * N * v B := h3
        _ = Y * (v B * N) := by rw [mul_assoc, mul_comm N]
    exact lt_of_mul_lt_mul_right' h4
  rcases le_or_gt (v x) t with hx | hx
  · apply key
    have : v (x + y) ≤ t := le_trans hxy (max_le hx le_rfl)
    calc Δ * v B * N = v A * (t * v (x + y)) * N := by rw [hD']
      _ ≤ v A * (t * t) * N := by gcongr
      _ = v A * t ^ 2 * N := by simp only [sq]
      _ ≤ M * v B := h1
  · have hxy' : v (x + y) ≤ v x := le_trans hxy (max_le le_rfl hx.le)
    have hΔ : Δ * v B ≤ v A * t * v x := by
      rw [hD', ← mul_assoc]; gcongr
    rcases lt_or_ge (v P) (v (A * x ^ 2)) with hP | hP
    · have hsum : v (A * x ^ 2 + P) = v (A * x ^ 2) := Valuation.map_add_eq_of_lt_left v hP
      rw [map_mul, map_pow] at hsum hP
      have hA : v A * v x ≠ 0 := by
        intro h0
        rw [sq, ← mul_assoc, h0, zero_mul] at hP
        exact absurd hP (not_lt.mpr zero_le')
      have h5 : Δ * v B < Y * v B := by
        rw [hY', hsum]
        calc Δ * v B ≤ v A * t * v x := hΔ
          _ = t * (v A * v x) := by ac_rfl
          _ < v x * (v A * v x) := aux_lt_lem_406 hx hA
          _ = v A * v x ^ 2 := by simp only [sq]; ac_rfl
      exact lt_of_mul_lt_mul_right' h5
    · rw [map_mul, map_pow] at hP
      apply key
      have aux_sym_10106 : (Δ * v B * N) ^ 2 ≤ (M * v B) ^ 2 := by
        calc (Δ * v B * N) ^ 2 = (Δ * v B) ^ 2 * N ^ 2 := by rw [mul_pow]
          _ ≤ (v A * t * v x) ^ 2 * N ^ 2 := by gcongr
          _ = v A * t ^ 2 * (v A * v x ^ 2) * N ^ 2 := by
            simp only [sq]; ac_rfl
          _ ≤ v A * t ^ 2 * v P * N ^ 2 := by gcongr
          _ ≤ M ^ 2 * v B ^ 2 := h2
          _ = (M * v B) ^ 2 := by rw [mul_pow]
      by_contra h7
      have h_step_21241 := pow_lt_pow_left₀ (not_le.mp h7) zero_le' (n := 2) (by norm_num)
      exact absurd aux_sym_10106 (not_le.mpr h_step_21241)

theorem lt_of_valuation_lem_107 {F : Type} [Field F] (v : Valuation F Γ) (P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((x ^ 2 + P) / B) * N) (h1 : v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((x ^ 2 + P) / B - (y ^ 2 + P) / B) < v ((x ^ 2 + P) / B) := by
  have h := lt_of_valuation_lem_195 v 1 P B x y N M hB (by rwa [one_mul])
    (by rwa [map_one, one_mul]) (by rwa [map_one, one_mul])
  simp only [one_mul] at h
  exact h

theorem of_derivation_lem_220 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_634 1 c) 2 =
        4 * (δ (c 1) * aux_sym_68 D c 0 2 - δ (c 0) * aux_sym_68 D c 1 2 + δ (c 2) * aux_sym_68 D c 1 0) ∧
      aux_sym_3 D δ (aux_sym_634 3 c) 0 =
        4 * (δ (c 1) * aux_sym_68 D c 0 2 - δ (c 0) * aux_sym_68 D c 1 2 + δ (c 2) * aux_sym_68 D c 1 0) := by
  constructor <;>
  · unfold aux_sym_3 aux_sym_14
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    simp [aux_sym_634, aux_sym_648, Fin.succAbove, aux_sym_68, Fin.lt_def]
    left; ring

theorem le_of_valuation_derivation_lem_41 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (T : Γ)
    (hφ : ∀ g, v (δ' g - δ g - φ * D g) ≤ v 2 * v g)
    (h0 : v (c 0) * v (aux_sym_68 D c 1 2) ≤ T) (h1 : v (c 1) * v (aux_sym_68 D c 0 2) ≤ T)
    (h2 : v (c 2) * v (aux_sym_68 D c 1 0) ≤ T) :
    v (4 * (δ (c 1) * aux_sym_68 D c 0 2 - δ (c 0) * aux_sym_68 D c 1 2 + δ (c 2) * aux_sym_68 D c 1 0) -
      4 * (δ' (c 1) * aux_sym_68 D c 0 2 - δ' (c 0) * aux_sym_68 D c 1 2 + δ' (c 2) * aux_sym_68 D c 1 0)) ≤
      v 2 ^ 3 * T := by
  have aux_sym_8526 : 4 * (δ (c 1) * aux_sym_68 D c 0 2 - δ (c 0) * aux_sym_68 D c 1 2 + δ (c 2) * aux_sym_68 D c 1 0) -
      4 * (δ' (c 1) * aux_sym_68 D c 0 2 - δ' (c 0) * aux_sym_68 D c 1 2 + δ' (c 2) * aux_sym_68 D c 1 0) =
      -(2 * 2) * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * aux_sym_68 D c 0 2 -
        (δ' (c 0) - δ (c 0) - φ * D (c 0)) * aux_sym_68 D c 1 2 +
        (δ' (c 2) - δ (c 2) - φ * D (c 2)) * aux_sym_68 D c 1 0) := by
    simp only [aux_sym_68]; ring
  have h_step_4784 : v (-(2 * 2) : F) = v 2 ^ 2 := by rw [Valuation.map_neg, map_mul, sq]
  have hb : ∀ i j k, v (c i) * v (aux_sym_68 D c j k) ≤ T →
      v ((δ' (c i) - δ (c i) - φ * D (c i)) * aux_sym_68 D c j k) ≤ v 2 * T := by
    intro i j k h
    rw [map_mul]
    calc v (δ' (c i) - δ (c i) - φ * D (c i)) * v (aux_sym_68 D c j k)
        ≤ v 2 * v (c i) * v (aux_sym_68 D c j k) := by gcongr; exact hφ (c i)
      _ = v 2 * (v (c i) * v (aux_sym_68 D c j k)) := mul_assoc _ _ _
      _ ≤ v 2 * T := by gcongr
  rw [aux_sym_8526, map_mul, h_step_4784]
  have hs := le_trans (Valuation.map_add v _ _) (max_le (le_trans (Valuation.map_sub v _ _)
      (max_le (hb 1 0 2 h1) (hb 0 1 2 h0))) (hb 2 1 0 h2))
  calc v 2 ^ 2 * _ ≤ v 2 ^ 2 * (v 2 * T) := by gcongr
    _ = v 2 ^ 3 * T := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem eq_of_valuation_lem_44 {F : Type} [Field F] (u : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : u (c 0) < aux_sym_4 u c)
    (h1 : u (c 1) < aux_sym_4 u c) : u (c 2) = aux_sym_4 u c ∧ u (c 3) = aux_sym_4 u c := by
  have hN : aux_sym_4 u c = max (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) := by
    unfold aux_sym_4; exact finset_eq_lem_63
  have h23 : max (u (c 2)) (u (c 3)) = aux_sym_4 u c := by
    rcases le_total (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) with h | h
    · rw [hN, max_eq_right h]
    · exfalso
      have := hN ▸ (max_eq_left h)
      rw [this] at h0 h1
      exact absurd (max_lt h0 h1) (lt_irrefl _)
  have aux_sym_4595 : u (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 u c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub u _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
      exact pow_lt_pow_left₀ (by assumption) zero_le' (by norm_num)
  have h_step_43621 : u (c 2) = u (c 3) := by
    by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · have hm : max (u (c 2)) (u (c 3)) = u (c 3) := max_eq_right h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 3) ^ 8 := by
        rw [Valuation.map_sub_swap, ← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at aux_sym_4595; exact lt_irrefl _ aux_sym_4595
    · have hm : max (u (c 2)) (u (c 3)) = u (c 2) := max_eq_left h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 2) ^ 8 := by
        rw [← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at aux_sym_4595; exact lt_irrefl _ aux_sym_4595
  rw [← h_step_43621, max_self] at h23
  exact ⟨h23, h_step_43621 ▸ h23⟩

theorem aux_le_lem_5508 (aux_sym_2416 em aux_sym_2 N c1 t P : Γ) (hw : aux_sym_2416 ≤ 1) (hc1 : c1 ≤ em * N)
    (h_step_19630 : c1 ≤ N) (ht : t ≤ aux_sym_2416 ^ 3 * (em * aux_sym_2 * N ^ 3)) (hP : P ≤ aux_sym_2 * (em * aux_sym_2) * N ^ 13) :
    c1 ^ 7 * t ^ 2 * N ≤ aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2) * N ^ 14 ∧
      c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ (aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2)) ^ 2 * (N ^ 14) ^ 2 := by
  have h_step_18870 : aux_sym_2416 ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have aux_sym_5848 : aux_sym_2416 ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc c1 ^ 7 * t ^ 2 * N ≤ N ^ 7 * (aux_sym_2416 ^ 3 * (em * aux_sym_2 * N ^ 3)) ^ 2 * N := by gcongr
      _ = aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2) * N ^ 14 * aux_sym_2416 ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2) * N ^ 14 * 1 := by gcongr
      _ = _ := mul_one _
  · have h_step_39693 : c1 ^ 7 ≤ em * N * N ^ 6 := by
      rw [pow_succ']; gcongr
    calc c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ em * N * N ^ 6 * (aux_sym_2416 ^ 3 * (em * aux_sym_2 * N ^ 3)) ^ 2 *
          (aux_sym_2 * (em * aux_sym_2) * N ^ 13) * N ^ 2 := by gcongr
      _ = (aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * aux_sym_2416 ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem aux_le_lem_5556 (aux_sym_2416 em aux_sym_2 N t P : Γ) (hw : aux_sym_2416 ≤ 1)
    (ht : t ≤ aux_sym_2416 ^ 3 * (em * aux_sym_2 * N ^ 3)) (hP : P ≤ (em * aux_sym_2) ^ 2 * N ^ 6) :
    t ^ 2 * N ≤ aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2) * N ^ 7 ∧
      t ^ 2 * P * N ^ 2 ≤ (aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2)) ^ 2 * (N ^ 7) ^ 2 := by
  have h_step_18870 : aux_sym_2416 ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have aux_sym_5848 : aux_sym_2416 ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc t ^ 2 * N ≤ (aux_sym_2416 ^ 3 * (em * aux_sym_2 * N ^ 3)) ^ 2 * N := by gcongr
      _ = aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2) * N ^ 7 * aux_sym_2416 ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2) * N ^ 7 * 1 := by gcongr
      _ = _ := mul_one _
  · calc t ^ 2 * P * N ^ 2
          ≤ (aux_sym_2416 ^ 3 * (em * aux_sym_2 * N ^ 3)) ^ 2 * ((em * aux_sym_2) ^ 2 * N ^ 6) * N ^ 2 := by gcongr
      _ = (aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * aux_sym_2416 ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (aux_sym_2416 * (aux_sym_2416 * (em * aux_sym_2) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem alg_hom_of_derivation_lem_18 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (hB : AuxNs203 S a (algebraMap K F z) X)
    (h_step_34892 : S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : ¬ aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (aux_sym_5270 : Fin 4) (aux_sym_6142 : finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) =
      aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hk : aux_sym_5270 = 1 ∨ aux_sym_5270 = 3) :
    S.aux_sym_6643 (valuationDerivationDef_6 D (S.w d) S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q)) - valuationDerivationDef_6 D (S.w d) (S.δ d) (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) <
      S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 (aux_sym_78 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨aux_sym_9897, aux_sym_9176⟩ := hC K F D S.aux_sym_6643 S.δ0 a _ S.small S.aux_sym_1668 hζ hs q
  obtain ⟨h_step_9228, -, -⟩ := aux_sym_9176 hq
  set c := aux_sym_78 a (algebraMap K F z) q with hc
  have aux_sym_8036 := aux_sym_9897.ne
  have hN : aux_sym_4 S.aux_sym_6643 c ≠ 0 := (lt_of_valuation_lem_167 S.aux_sym_6643 c aux_sym_8036).ne'
  have aux_sym_5848 : S.aux_sym_6643 2 ≤ 1 := by
    have h := S.small.le
    rwa [Nat.cast_ofNat] at h
  have h_step_18837 : aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c = max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) := by
    unfold aux_sym; exact div_mul_cancel₀ _ hN
  have hc0 : S.aux_sym_6643 (c 0) ≤ aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c := by rw [h_step_18837]; exact le_max_left _ _
  have hc1 : S.aux_sym_6643 (c 1) ≤ aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c := by rw [h_step_18837]; exact le_max_right _ _
  have h_step_47163 : aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c < aux_sym_4 S.aux_sym_6643 c := by
    simpa using aux_lt_lem_406 hem hN
  have h_step_14694 : S.aux_sym_6643 (c 0) < aux_sym_4 S.aux_sym_6643 c := lt_of_le_of_lt hc0 h_step_47163
  have h_step_13577 : S.aux_sym_6643 (c 1) < aux_sym_4 S.aux_sym_6643 c := lt_of_le_of_lt hc1 h_step_47163
  have h_step_7475 : ∀ i, S.aux_sym_6643 (c i) ≤ aux_sym_4 S.aux_sym_6643 c := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (c i)) (Finset.mem_univ i)
  have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D c i j) ≤ aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact h
  have h_step_27543 := hq
  unfold aux_sym_644 at h_step_27543
  rw [if_pos hem] at h_step_27543
  have h_step_45104 : S.aux_sym_6643 (aux_sym_68 D c 1 0) ≤ aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
    have h := h_step_27543.1.le
    unfold aux_sym_2030 at h
    have e : aux_sym_68 D c 1 0 = -aux_sym_68 D c 0 1 := by simp only [aux_sym_68]; ring
    rw [e, Valuation.map_neg]
    calc S.aux_sym_6643 (aux_sym_68 D c 0 1) = S.aux_sym_6643 (aux_sym_68 D c 0 1) / aux_sym_4 S.aux_sym_6643 c ^ 2 * aux_sym_4 S.aux_sym_6643 c ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hN)).symm
      _ ≤ _ := by gcongr
  have h_step_473 := eq_of_valuation_lem_44 S.aux_sym_6643 c aux_sym_9897.eq h_step_14694 h_step_13577
  have h_step_21330 : ∀ i, S.aux_sym_6643 (c i) < aux_sym_4 S.aux_sym_6643 c → S.w d (c i) < aux_sym_4 (S.w d) c := by
    intro i h
    by_contra h'
    have h2 := aux_mono_lem_14 (not_lt.mp h')
    rw [eq_of_valuation_lem_54, eq_of_valuation_lem_32, eq_of_derivation_lem_456] at h2
    exact absurd h (not_lt.mpr h2)
  have h_step_1620 := eq_of_valuation_lem_44 (S.w d) c aux_sym_9897.eq (h_step_21330 0 h_step_14694) (h_step_21330 1 h_step_13577)
  have h_step_42392 : ∀ (u : Valuation F Γ) (δ : F → F), u (c 1) < aux_sym_4 u c → u (c 3) = aux_sym_4 u c →
      valuationDerivationDef_6 D u δ (aux_sym_634 1 c) = auxDef_6083 D δ (aux_sym_634 1 c) ∧
        valuationDerivationDef_6 D u δ (aux_sym_634 3 c) = aux_decl_519 D δ (aux_sym_634 3 c) := by
    intro u δ h1 h3
    constructor
    · unfold valuationDerivationDef_6
      rw [if_neg (by rw [eq_of_valuation_lem_278, show aux_sym_634 1 c 0 = c 1 by simp [aux_sym_634]]; exact h1.ne),
        if_pos (by rw [eq_of_valuation_lem_278, show aux_sym_634 1 c 2 = c 3 by simp [aux_sym_634]]; exact h3)]
    · unfold valuationDerivationDef_6
      rw [if_pos (by rw [eq_of_valuation_lem_278, show aux_sym_634 3 c 0 = c 3 by simp [aux_sym_634]]; exact h3)]
  have h_step_37485 := fun δ => h_step_42392 S.aux_sym_6643 δ h_step_13577 h_step_473.2
  have h_step_32693 := fun δ => h_step_42392 (S.w d) δ (h_step_21330 1 h_step_13577) h_step_1620.2
  have hY : S.aux_sym_6643 2 * (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2) <
      S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 c)) * aux_sym_4 S.aux_sym_6643 c := by
    have h1 := eq_of_valuation_derivation_lem_150 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 c)
    rw [eq_of_valuation_lem_278] at h1
    rw [mul_comm (S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 c))), ← h1, ← aux_sym_6142, ← aux_sym_9403]
    refine lt_of_le_of_lt ?_ h_step_34892
    gcongr
    by_contra hX
    apply h_step_47722
    rw [← h_step_9228]
    exact le_trans hB.2.2.1 (pow_le_pow_left₀ zero_le' (not_le.mp hX).le 2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have h := hφ g
    rwa [Nat.cast_ofNat] at h
  have aux_sym_4717 := le_of_valuation_derivation_lem_41 D S.aux_sym_6643 S.δ0 (S.δ d) φ c
    (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) hφ'
    (by calc S.aux_sym_6643 (c 0) * S.aux_sym_6643 (aux_sym_68 D c 1 2)
          ≤ aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * (aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) := by gcongr; exact aux_sym_7039 1 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.aux_sym_6643 (c 1) * S.aux_sym_6643 (aux_sym_68 D c 0 2)
          ≤ aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * (aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) := by gcongr; exact aux_sym_7039 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.aux_sym_6643 (c 2) * S.aux_sym_6643 (aux_sym_68 D c 1 0)
          ≤ aux_sym_4 S.aux_sym_6643 c * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) := by gcongr; exact h_step_7475 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  rcases hk with rfl | rfl
  ·
    rw [(h_step_37485 S.δ0).1] at hY ⊢
    rw [(h_step_32693 S.δ0).1, (h_step_32693 (S.δ d)).1]
    unfold auxDef_6083 at hY ⊢
    have aux_sym_989 : aux_sym_634 1 c 0 = c 1 := by simp [aux_sym_634]
    have hb2 : aux_sym_634 1 c 2 = c 3 := by simp [aux_sym_634]
    have hB0 : aux_sym_634 1 c 2 ^ 14 ≠ 0 := pow_ne_zero _ (by rw [hb2]; exact aux_sym_8036 3)
    have hP : S.aux_sym_6643 (aux_sym_68 D (aux_sym_634 1 c) 1 3 * (aux_sym_634 1 c 2 ^ 8 * aux_sym_634 1 c 3 * aux_sym_68 D (aux_sym_634 1 c) 0 1 +
        aux_sym_246 (aux_sym_634 1 c) * aux_sym_634 1 c 0 * aux_sym_68 D (aux_sym_634 1 c) 1 3)) ≤
        aux_sym_2 D S.aux_sym_6643 c * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) * aux_sym_4 S.aux_sym_6643 c ^ 13 := by
      have e : aux_sym_68 D (aux_sym_634 1 c) 1 3 * (aux_sym_634 1 c 2 ^ 8 * aux_sym_634 1 c 3 * aux_sym_68 D (aux_sym_634 1 c) 0 1 +
          aux_sym_246 (aux_sym_634 1 c) * aux_sym_634 1 c 0 * aux_sym_68 D (aux_sym_634 1 c) 1 3) =
          aux_sym_68 D c 0 2 * (c 3 ^ 8 * c 2 * aux_sym_68 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * aux_sym_68 D c 0 2) := by
        simp [aux_sym_634, aux_sym_68, aux_sym_246]
      rw [e, map_mul]
      have hbe : S.aux_sym_6643 (c 1 ^ 8 - c 0 ^ 8) ≤ aux_sym_4 S.aux_sym_6643 c ^ 8 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow] <;>
          exact pow_le_pow_left₀ zero_le' (h_step_7475 _) 8
      have hs : S.aux_sym_6643 (c 3 ^ 8 * c 2 * aux_sym_68 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * aux_sym_68 D c 0 2) ≤
          aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 11 := by
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
        · rw [map_mul, map_mul, map_pow]
          calc S.aux_sym_6643 (c 3) ^ 8 * S.aux_sym_6643 (c 2) * S.aux_sym_6643 (aux_sym_68 D c 1 0)
              ≤ aux_sym_4 S.aux_sym_6643 c ^ 8 * aux_sym_4 S.aux_sym_6643 c * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) := by
                gcongr
                · exact h_step_7475 3
                · exact h_step_7475 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        · rw [map_mul, map_mul]
          calc S.aux_sym_6643 (c 1 ^ 8 - c 0 ^ 8) * S.aux_sym_6643 (c 1) * S.aux_sym_6643 (aux_sym_68 D c 0 2)
              ≤ aux_sym_4 S.aux_sym_6643 c ^ 8 * (aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c) * (aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) := by
                gcongr
                exact aux_sym_7039 0 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      calc S.aux_sym_6643 (aux_sym_68 D c 0 2) *
            S.aux_sym_6643 (c 3 ^ 8 * c 2 * aux_sym_68 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * aux_sym_68 D c 0 2)
          ≤ aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 11) := by
            gcongr
            exact aux_sym_7039 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (of_derivation_lem_220 D S.δ0 c).1
    have h_step_23904 := (of_derivation_lem_220 D (S.δ d) c).1
    have ht : S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 1 c) 2 - aux_sym_3 D (S.δ d) (aux_sym_634 1 c) 2) ≤
        S.aux_sym_6643 2 ^ 3 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) := by
      rw [hm, h_step_23904]; exact aux_sym_4717
    obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_le_lem_5508 (S.aux_sym_6643 2) (aux_sym S.aux_sym_6643 c) (aux_sym_2 D S.aux_sym_6643 c) (aux_sym_4 S.aux_sym_6643 c)
      (S.aux_sym_6643 (c 1)) _ _ aux_sym_5848 hc1 (h_step_7475 1) ht hP
    refine lt_of_valuation_lem_195 S.aux_sym_6643 _ _ _ _ _ (aux_sym_4 S.aux_sym_6643 c) _ hB0 hY ?_ ?_
    · rw [map_pow, map_pow, aux_sym_989, hb2, h_step_473.2]; exact aux_sym_7635
    · rw [map_pow, map_pow, aux_sym_989, hb2, h_step_473.2]; exact aux_sym_4725
  ·
    rw [(h_step_37485 S.δ0).2] at hY ⊢
    rw [(h_step_32693 S.δ0).2, (h_step_32693 (S.δ d)).2]
    unfold aux_decl_519 at hY ⊢
    have aux_sym_989 : aux_sym_634 3 c 0 = c 3 := by simp [aux_sym_634]
    have hB0 : aux_sym_634 3 c 0 ^ 7 ≠ 0 := pow_ne_zero _ (by rw [aux_sym_989]; exact aux_sym_8036 3)
    have hP : S.aux_sym_6643 (aux_sym_634 3 c 1 * aux_sym_634 3 c 2 * aux_sym_68 D (aux_sym_634 3 c) 1 3 * aux_sym_68 D (aux_sym_634 3 c) 2 3) ≤
        (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 * aux_sym_4 S.aux_sym_6643 c ^ 6 := by
      have e : aux_sym_634 3 c 1 * aux_sym_634 3 c 2 * aux_sym_68 D (aux_sym_634 3 c) 1 3 * aux_sym_68 D (aux_sym_634 3 c) 2 3 =
          c 2 * c 1 * aux_sym_68 D c 2 0 * aux_sym_68 D c 1 0 := by
        simp [aux_sym_634, aux_sym_68]
      rw [e, map_mul, map_mul, map_mul]
      calc S.aux_sym_6643 (c 2) * S.aux_sym_6643 (c 1) * S.aux_sym_6643 (aux_sym_68 D c 2 0) * S.aux_sym_6643 (aux_sym_68 D c 1 0)
          ≤ aux_sym_4 S.aux_sym_6643 c * (aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c) * (aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) *
            (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) := by
            gcongr
            · exact h_step_7475 2
            · exact aux_sym_7039 2 0
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (of_derivation_lem_220 D S.δ0 c).2
    have h_step_23904 := (of_derivation_lem_220 D (S.δ d) c).2
    have ht : S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 3 c) 0 - aux_sym_3 D (S.δ d) (aux_sym_634 3 c) 0) ≤
        S.aux_sym_6643 2 ^ 3 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) := by
      rw [hm, h_step_23904]; exact aux_sym_4717
    obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_le_lem_5556 (S.aux_sym_6643 2) (aux_sym S.aux_sym_6643 c) (aux_sym_2 D S.aux_sym_6643 c) (aux_sym_4 S.aux_sym_6643 c)
      _ _ aux_sym_5848 ht hP
    refine lt_of_valuation_lem_107 S.aux_sym_6643 _ _ _ _ (aux_sym_4 S.aux_sym_6643 c) _ hB0 hY ?_ ?_
    · rw [map_pow, aux_sym_989, h_step_473.2]; exact aux_sym_7635
    · rw [map_pow, aux_sym_989, h_step_473.2]; exact aux_sym_4725

end IntermediateFieldValuationNs47

theorem alg_hom_le_of_derivation_lem_3 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (hB : AuxNs203 S a (algebraMap K F z) X)
    (h_step_34892 : S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : ¬ aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k = aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * aux_sym_4 (S.w d) a ^ k ≤ max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X) := by
  exact alg_hom_le_of_derivation_lem_10 hC hT K F D S a z X hz hs q hq h_step_47722 aux_sym_9403 fun aux_sym_5270 aux_sym_6142 d => by
    by_cases hem : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1
    · refine lt_of_derivation_lem_94 S _ d (IntermediateFieldValuationNs47.alg_hom_of_derivation_lem_9 hR hC hT K F D S a z X hz
        hs hB h_step_34892 hmax q hq h_step_47722 aux_sym_9403 aux_sym_5270 aux_sym_6142 d hem) ?_
      by_cases hk : aux_sym_5270 = 0 ∨ aux_sym_5270 = 2
      · exact IntermediateFieldValuationNs47.alg_hom_of_derivation_lem_14 hR hC hT K F D S a z X hz hs hB h_step_34892 hmax q hq h_step_47722 aux_sym_9403
          aux_sym_5270 aux_sym_6142 d hem hk
      · have key : ∀ k : Fin 4, ¬ (k = 0 ∨ k = 2) → k = 1 ∨ k = 3 := by decide
        exact IntermediateFieldValuationNs47.alg_hom_of_derivation_lem_18 hR hC hT K F D S a z X hz hs hB            h_step_34892 hmax q hq h_step_47722 aux_sym_9403
          aux_sym_5270 aux_sym_6142 d hem (key aux_sym_5270 hk)
    · exact lt_of_derivation_lem_94 S _ d (IntermediateFieldValuationNs47.alg_hom_of_derivation_lem_22 hR hC hT K F D S a z X hz
        hs hB h_step_34892 hmax q hq h_step_47722 aux_sym_9403 aux_sym_5270 aux_sym_6142 d hem) (IntermediateFieldValuationNs47.alg_hom_of_derivation_lem hR hC hT K F D S
        a z X hz hs hB h_step_34892 hmax q hq h_step_47722 aux_sym_9403 aux_sym_5270 aux_sym_6142 d hem)

def auxDef_6183 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def aux_sym_9514 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (i : Fin 4) : F :=
  if q.1 = 2 ∧ (i = 1 ∨ i = 3) then ζ else 1

theorem aux_eq_lem_663 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (i : Fin 4) : aux_sym_78 a ζ q i = aux_sym_9514 ζ q i * a (auxDef_6183 q i) := by
  obtain ⟨j, s⟩ := q
  fin_cases j <;> cases s <;> fin_cases i <;>
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_9514, auxDef_6183]

theorem eq_of_valuation_lem_152 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) :
    v (aux_sym_78 a ζ q i) = v (a (auxDef_6183 q i)) := by
  rw [aux_eq_lem_663, map_mul]; unfold aux_sym_9514; split_ifs <;> simp [hζ]

theorem eq_of_derivation_lem_764 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    aux_sym_68 D (aux_sym_78 a ζ q) i j = aux_sym_9514 ζ q i * aux_sym_9514 ζ q j *
        aux_sym_68 D a (auxDef_6183 q i) (auxDef_6183 q j) := by
  have hu : ∀ k, D (aux_sym_9514 ζ q k) = 0 := by
    intro k; unfold aux_sym_9514; split_ifs
    · exact hD
    · simp
  simp only [aux_sym_68, aux_eq_lem_663, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem of_valuation_derivation_lem_91 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (aux_sym_6589 : v ζ = 1)
    (q : Fin 3 × Bool) (i j : Fin 4) : v (aux_sym_68 D (aux_sym_78 a ζ q) i j) =
      v (aux_sym_68 D a (auxDef_6183 q i) (auxDef_6183 q j)) := by
  rw [eq_of_derivation_lem_764 D a ζ hD, map_mul, map_mul]; unfold aux_sym_9514; split_ifs <;> simp [aux_sym_6589]

theorem aux_eq_lem_8666 (f : Fin 4 → Γ) (N : Γ) (q q' : Fin 3 × Bool)
    (h0 : f (auxDef_6183 q 0) < N) (h1 : f (auxDef_6183 q 1) < N)
    (e0 : f (auxDef_6183 q' 0) = N) (e1 : f (auxDef_6183 q' 1) = N)
    (h_step_23490 : f (auxDef_6183 q' 2) = N ∨ f (auxDef_6183 q' 3) = N) : q' = q := by
  obtain ⟨i, s⟩ := q
  obtain ⟨j, t⟩ := q'
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [auxDef_6183] at h0 h1 e0 e1 h_step_23490 ⊢ <;> rcases h_step_23490 with e | e <;> simp_all

theorem eq_of_valuation_lem_403 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hm : max (v (c 0)) (v (c 1)) < aux_sym_4 v c) :
    v (c 2) = aux_sym_4 v c ∧ v (c 3) = aux_sym_4 v c := by
  have hs : aux_sym_4 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := finset_eq_lem_63
  have h23 : max (v (c 2)) (v (c 3)) = aux_sym_4 v c := by
    rcases le_total (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
    · rw [hs, max_eq_right h]
    · rw [hs, max_eq_left h] at hm; exact absurd hm (lt_irrefl _)
  have hd : v (c 3 ^ 8 - c 2 ^ 8) < aux_sym_4 v c ^ 8 := by
    have : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination heq
    rw [this]
    apply Valuation.map_sub_lt
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le' (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le' (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h3 : v (c 3) = aux_sym_4 v c := by rw [← h23, max_eq_right h.le]
    have h_step_21241 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v h_step_21241, map_pow, h3] at hd
    exact lt_irrefl _ hd
  · exact ⟨by rw [← h23, ← h, max_self], by rw [← h23, h, max_self]⟩
  · exfalso
    have h2 : v (c 2) = aux_sym_4 v c := by rw [← h23, max_eq_left h.le]
    have h_step_21241 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h_step_21241, map_pow, h2] at hd
    exact lt_irrefl _ hd

theorem lt_of_valuation_lem_176 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) : 0 < aux_sym_4 v c :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hc))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))

theorem le_of_valuation_lem_460 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    max (v (c 0)) (v (c 1)) ≤ aux_sym_4 v c :=
  max_le (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 1))

theorem iff_of_valuation_lem_3 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : 0 < aux_sym_4 v c) : aux_sym v c < 1 ↔ max (v (c 0)) (v (c 1)) < aux_sym_4 v c := by
  unfold aux_sym; rw [div_lt_iff₀ hc, one_mul]

theorem eq_of_valuation_derivation_lem_286 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hz : ζ ^ 8 = -1) (hs : aux_sym_9970 D a)
    (q q' : Fin 3 × Bool) (hq : aux_sym v (aux_sym_78 a ζ q) < 1) (hr : aux_sym_644 D v δ (aux_sym_78 a ζ q')) :
    q' = q := by
  have aux_sym_6589 : v ζ = 1 := eq_of_valuation_lem_444 v hz
  have hN : ∀ q, aux_sym_4 v (aux_sym_78 a ζ q) = aux_sym_4 v a := eq_of_valuation_lem_272 v a aux_sym_6589
  have hpos : 0 < aux_sym_4 v a := lt_of_valuation_lem_176 v a (hs.ne 0)
  unfold aux_sym_644 at hr
  split_ifs at hr with h
  · exact eq_of_valuation_derivation_lem_307 D v a _ hz hs q' q h hq
  · obtain ⟨he, hb, -, -⟩ := hr
    have aux_sym_5010 := (iff_of_valuation_lem_3 v _ (by rw [hN]; exact hpos)).mp hq
    rw [hN] at aux_sym_5010
    set c := aux_sym_78 a ζ q' with hc
    have hm : max (v (c 0)) (v (c 1)) = aux_sym_4 v a := by
      rw [iff_of_valuation_lem_3 v c (by rw [hN]; exact hpos), hN] at h
      exact le_antisymm (by rw [← hN q']; exact le_of_valuation_lem_460 v c) (not_lt.mp h)
    have aux_sym_3145 : v (c 0) = v (c 1) := by
      by_contra aux_sym_8036
      unfold aux_sym_5 at hb
      rw [div_lt_iff₀ (pow_pos (by rw [hN]; exact hpos) 8), one_mul, hN] at hb
      rcases lt_or_gt_of_ne aux_sym_8036 with hl | hl
      · have h_step_21241 : v (c 0 ^ 8) < v (c 1 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [aux_sym_246, Valuation.map_sub_eq_of_lt_right v h_step_21241, map_pow, ← hm, max_eq_right hl.le] at hb
        exact lt_irrefl _ hb
      · have h_step_21241 : v (c 1 ^ 8) < v (c 0 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [aux_sym_246, Valuation.map_sub_eq_of_lt_left v h_step_21241, map_pow, ← hm, max_eq_left hl.le] at hb
        exact lt_irrefl _ hb
    have h_step_55367 : aux_sym_4 v (aux_sym_648 c) = aux_sym_4 v c := by simpa [aux_sym_634] using eq_of_valuation_lem_278 v c 2
    have aux_sym_7719 : max (v (c 2)) (v (c 3)) = aux_sym_4 v a := by
      unfold aux_sym at he
      rw [div_eq_one_iff_eq (ne_of_gt (by rw [h_step_55367, hN]; exact hpos)), h_step_55367, hN] at he
      simpa [aux_sym_648] using he
    have e0 : v (c 0) = aux_sym_4 v a := by rw [← hm, ← aux_sym_3145, max_self]
    have e1 : v (c 1) = aux_sym_4 v a := by rw [← aux_sym_3145]; exact e0
    refine aux_eq_lem_8666 (fun i => v (a i)) (aux_sym_4 v a) q q' ?_ ?_ ?_ ?_ ?_
    · show v (a _) < _
      rw [← eq_of_valuation_lem_152 v a aux_sym_6589]; exact lt_of_le_of_lt (le_max_left _ _) aux_sym_5010
    · show v (a _) < _
      rw [← eq_of_valuation_lem_152 v a aux_sym_6589]; exact lt_of_le_of_lt (le_max_right _ _) aux_sym_5010
    · show v (a _) = _
      rw [← eq_of_valuation_lem_152 v a aux_sym_6589]; exact e0
    · show v (a _) = _
      rw [← eq_of_valuation_lem_152 v a aux_sym_6589]; exact e1
    · show v (a _) = _ ∨ v (a _) = _
      rw [← eq_of_valuation_lem_152 v a aux_sym_6589, ← eq_of_valuation_lem_152 v a aux_sym_6589]
      rcases max_choice (v (c 2)) (v (c 3)) with h' | h'
      · left; rw [← h']; exact aux_sym_7719
      · right; rw [← h']; exact aux_sym_7719

theorem aux_le_lem_5811 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem aux_eq_lem_10401 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem eq_of_derivation_lem_193 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : aux_sym_14 D b f 0 = f 1 * aux_sym_68 D b 2 3 - f 2 * aux_sym_68 D b 1 3 + f 3 * aux_sym_68 D b 1 2 := by
  simp [aux_sym_14, Matrix.det_fin_three, aux_sym_68]; ring

theorem eq_of_derivation_lem_536 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : aux_sym_14 D b f 2 = f 0 * aux_sym_68 D b 1 3 - f 1 * aux_sym_68 D b 0 3 + f 3 * aux_sym_68 D b 0 1 := by
  simp [aux_sym_14, Matrix.det_fin_three, aux_sym_68, Fin.succAbove]; ring

theorem of_derivation_lem_120 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : aux_sym_3 D δ' b 0 - aux_sym_3 D δ b 0 =
      4 * ((δ' (b 1) - δ (b 1) - φ * D (b 1)) * aux_sym_68 D b 2 3 -
        (δ' (b 2) - δ (b 2) - φ * D (b 2)) * aux_sym_68 D b 1 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * aux_sym_68 D b 1 2) := by
  simp only [aux_sym_3, eq_of_derivation_lem_193, Function.comp]; unfold aux_sym_68; ring

theorem of_derivation_lem_167 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : aux_sym_3 D δ' b 2 - aux_sym_3 D δ b 2 =
      4 * ((δ' (b 0) - δ (b 0) - φ * D (b 0)) * aux_sym_68 D b 1 3 -
        (δ' (b 1) - δ (b 1) - φ * D (b 1)) * aux_sym_68 D b 0 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * aux_sym_68 D b 0 1) := by
  simp only [aux_sym_3, eq_of_derivation_lem_536, Function.comp]; unfold aux_sym_68; ring

theorem le_of_valuation_lem_128 {F : Type} [Field F] (v : Valuation F Γ) (x y z : F) (B : Γ)
    (hx : v x ≤ B) (hy : v y ≤ B) (hz : v z ≤ B) : v (4 * (x - y + z)) ≤ v 4 * B := by
  rw [map_mul]; exact mul_le_mul_right (Valuation.map_add_le v (Valuation.map_sub_le v hx hy) hz) _

theorem le_of_valuation_lem_110 {F : Type} [Field F] (v : Valuation F Γ) (e b p : F) (B : Γ)
    (he : v e ≤ v 2 * v b) (hb : v b * v p ≤ B) : v (e * p) ≤ v 2 * B := by
  rw [map_mul]
  calc v e * v p ≤ v 2 * v b * v p := mul_le_mul_left he _
    _ = v 2 * (v b * v p) := mul_assoc _ _ _
    _ ≤ v 2 * B := mul_le_mul_right hb _

theorem lt_of_valuation_lem_99 {F : Type} [Field F] (v : Valuation F Γ) (p m m' r : F) (t : Γ)
    (h2 : v 2 < 1) (ht : v (m' - m) ≤ t) (ha : v p * t ^ 2 < v (p * m ^ 2 + r))
    (hb : v 2 * v r < v (p * m ^ 2 + r)) :
    v ((p * m' ^ 2 + r) - (p * m ^ 2 + r)) < v (p * m ^ 2 + r) := by
  have hG : 0 < v (p * m ^ 2 + r) := lt_of_le_of_lt zero_le' hb
  have hk : (p * m' ^ 2 + r) - (p * m ^ 2 + r) = p * (m' - m) * ((m' - m) + 2 * m) := by ring
  rw [hk, map_mul, map_mul]
  rcases le_total (v (2 * m)) (v (m' - m)) with h | h
  · have h1 : v ((m' - m) + 2 * m) ≤ t := le_trans (Valuation.map_add_le v le_rfl h) ht
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * t * t :=
          mul_le_mul' (mul_le_mul_right ht _) h1
      _ = v p * t ^ 2 := by rw [mul_assoc, ← pow_two]
      _ < _ := ha
  · have h1 : v ((m' - m) + 2 * m) ≤ v (2 * m) := Valuation.map_add_le v h le_rfl
    have aux_sym_6094 : v (p * m ^ 2) ≤ max (v (p * m ^ 2 + r)) (v r) := by
      have := Valuation.map_sub v (p * m ^ 2 + r) r
      rwa [add_sub_cancel_right] at this
    have h_step_11716 : v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) < v (p * m ^ 2 + r) := by
      rcases le_total (v (p * m ^ 2 + r)) (v r) with h' | h'
      · rw [max_eq_right h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hb
      · rw [max_eq_left h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) (mul_lt_of_lt_one_left hG h2)
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * v (2 * m) * v (2 * m) :=
          mul_le_mul' (mul_le_mul_right h _) h1
      _ = v 2 * (v 2 * v (p * m ^ 2)) := by simp only [map_mul, map_pow, pow_two]; ac_rfl
      _ ≤ v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) :=
          mul_le_mul_right (mul_le_mul_right aux_sym_6094 _) _
      _ < _ := h_step_11716

def auxDef_12667 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem aux_eq_lem_11455 {F : Type} [Field F] (c : Fin 4 → F) (k i : Fin 4) :
    aux_sym_634 k c i = c (auxDef_12667 k i) := by
  fin_cases k <;> fin_cases i <;> simp [aux_sym_634, aux_sym_648, auxDef_12667]

theorem eq_of_derivation_lem_359 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (k i j : Fin 4) :
    aux_sym_68 D (aux_sym_634 k c) i j = aux_sym_68 D c (auxDef_12667 k i) (auxDef_12667 k j) := by
  simp only [aux_sym_68, aux_eq_lem_11455]

theorem lt_of_valuation_derivation_lem_21 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (h0 : v (b 0) ≤ s) (h1 : v (b 1) ≤ s) (hb2 : v (b 2) = N) (h_step_52102 : v (b 3) = N)
    (hsN : s ≤ N) (hT : ∀ i j, v (aux_sym_68 D b i j) ≤ T) (hP : N * v (aux_sym_68 D b 0 1) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (aux_sym_68 D b 0 1) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (auxDef_6083 D δ b) * N) : v (auxDef_6083 D δ' b - auxDef_6083 D δ b) < v (auxDef_6083 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have h_step_4784 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := aux_sym_3 D δ b 2
  set m' := aux_sym_3 D δ' b 2
  set R := aux_sym_68 D b 1 3 * (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1 + aux_sym_246 b * b 0 * aux_sym_68 D b 1 3)
  have e : auxDef_6083 D δ b = (b 0 ^ 7 * m ^ 2 + R) / b 2 ^ 14 := rfl
  have e' : auxDef_6083 D δ' b = (b 0 ^ 7 * m' ^ 2 + R) / b 2 ^ 14 := rfl
  have hd : auxDef_6083 D δ' b - auxDef_6083 D δ b =
      ((b 0 ^ 7 * m' ^ 2 + R) - (b 0 ^ 7 * m ^ 2 + R)) / b 2 ^ 14 := by rw [e, e', div_sub_div_same]
  have h_step_21917 : v (b 2 ^ 14) = N ^ 14 := by rw [map_pow, hb2]
  have hG : v (b 0 ^ 7 * m ^ 2 + R) = v (auxDef_6083 D δ b) * N ^ 14 := by
    rw [e, map_div₀, h_step_21917, div_mul_cancel₀ _ (pow_pos hN 14).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [of_derivation_lem_167]
    apply le_of_valuation_lem_128
    · exact le_of_valuation_lem_110 v _ _ _ _ (hc 0) (mul_le_mul' h0 (hT 1 3))
    · exact le_of_valuation_lem_110 v _ _ _ _ (hc 1) (mul_le_mul' h1 (hT 0 3))
    · exact le_of_valuation_lem_110 v _ _ _ _ (hc 3) (by rw [h_step_52102]; exact hP)
  have hlt : v 2 * X * N ^ 13 < v (b 0 ^ 7 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 13 < v (auxDef_6083 D δ b) * N * N ^ 13 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 13)
      _ = v (auxDef_6083 D δ b) * N ^ 14 := by rw [mul_assoc, ← pow_succ']
  have ha : v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 = v (b 0) ^ 7 * v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_pow, h_step_4784]; simp only [mul_pow, ← pow_mul, ← mul_assoc]
          rw [mul_assoc (v (b 0) ^ 7) (v 2 ^ 4), ← pow_add]
      _ ≤ N ^ 7 * v 2 * (X * N ^ 6) :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le' (h0.trans hsN) 7)
            (pow_le_of_le_one zero_le' h2.le (by norm_num))) hX1
      _ = v 2 * X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : v R ≤ X * N ^ 13 := by
    have hR' : R = aux_sym_68 D b 1 3 * (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1) +
        aux_sym_68 D b 1 3 * (aux_sym_246 b * b 0 * aux_sym_68 D b 1 3) := by rw [← mul_add]
    rw [hR']
    apply Valuation.map_add_le
    · rw [map_mul, map_mul, map_mul, map_pow, hb2, h_step_52102]
      calc v (aux_sym_68 D b 1 3) * (N ^ 8 * N * v (aux_sym_68 D b 0 1))
          = N ^ 9 * (v (aux_sym_68 D b 0 1) * v (aux_sym_68 D b 1 3)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 9 * (X * N ^ 4) := mul_le_mul_right (le_trans
            (mul_le_mul_right (hT 1 3) _) hX2) _
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hbe : v (aux_sym_246 b) ≤ s ^ 8 := by
        unfold aux_sym_246
        apply Valuation.map_sub_le <;> rw [map_pow]
        · exact pow_le_pow_left₀ zero_le' h0 8
        · exact pow_le_pow_left₀ zero_le' h1 8
      rw [map_mul, map_mul, map_mul]
      calc v (aux_sym_68 D b 1 3) * (v (aux_sym_246 b) * v (b 0) * v (aux_sym_68 D b 1 3))
          ≤ T * (s ^ 8 * s * T) :=
            mul_le_mul' (hT 1 3) (mul_le_mul' (mul_le_mul' hbe h0) (hT 1 3))
        _ = s ^ 7 * (s * T) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
        _ ≤ N ^ 7 * (X * N ^ 6) := mul_le_mul' (pow_le_pow_left₀ zero_le' hsN 7) hX1
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := lt_of_valuation_lem_99 v (b 0 ^ 7) m m' R _ h2 ht ha hb
  rw [hd, map_div₀, h_step_21917, e, map_div₀, h_step_21917]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 14)).mpr hc'

theorem lt_of_valuation_derivation_lem_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (aux_sym_989 : v (b 0) = N) (hb1 : v (b 1) = N) (h2s : v (b 2) ≤ s) (h3 : v (b 3) ≤ s)
    (hsN : s ≤ N) (hT : ∀ i j, v (aux_sym_68 D b i j) ≤ T) (hP : N * v (aux_sym_68 D b 2 3) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (aux_sym_68 D b 2 3) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (aux_decl_519 D δ b) * N) : v (aux_decl_519 D δ' b - aux_decl_519 D δ b) < v (aux_decl_519 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have h_step_4784 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := aux_sym_3 D δ b 0
  set m' := aux_sym_3 D δ' b 0
  set R := b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3
  have e : aux_decl_519 D δ b = (1 * m ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have e' : aux_decl_519 D δ' b = (1 * m' ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have hd : aux_decl_519 D δ' b - aux_decl_519 D δ b = ((1 * m' ^ 2 + R) - (1 * m ^ 2 + R)) / b 0 ^ 7 := by
    rw [e, e', div_sub_div_same]
  have aux_sym_8366 : v (b 0 ^ 7) = N ^ 7 := by rw [map_pow, aux_sym_989]
  have hG : v (1 * m ^ 2 + R) = v (aux_decl_519 D δ b) * N ^ 7 := by
    rw [e, map_div₀, aux_sym_8366, div_mul_cancel₀ _ (pow_pos hN 7).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [of_derivation_lem_120]
    apply le_of_valuation_lem_128
    · exact le_of_valuation_lem_110 v _ _ _ _ (hc 1) (by rw [hb1]; exact hP)
    · exact le_of_valuation_lem_110 v _ _ _ _ (hc 2) (mul_le_mul' h2s (hT 1 3))
    · exact le_of_valuation_lem_110 v _ _ _ _ (hc 3) (mul_le_mul' h3 (hT 1 2))
  have hlt : v 2 * X * N ^ 6 < v (1 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 6 < v (aux_decl_519 D δ b) * N * N ^ 6 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 6)
      _ = v (aux_decl_519 D δ b) * N ^ 7 := by rw [mul_assoc, ← pow_succ']
  have ha : v 1 * (v 4 * (v 2 * (s * T))) ^ 2 < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v 1 * (v 4 * (v 2 * (s * T))) ^ 2 = v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_one, one_mul, h_step_4784]; simp only [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      _ ≤ v 2 * (X * N ^ 6) :=
          mul_le_mul' (pow_le_of_le_one zero_le' h2.le (by norm_num)) hX1
      _ = v 2 * X * N ^ 6 := (mul_assoc _ _ _).symm
  have hR : v R ≤ X * N ^ 6 := by
    rw [map_mul, map_mul, map_mul, hb1]
    calc N * v (b 2) * v (aux_sym_68 D b 1 3) * v (aux_sym_68 D b 2 3)
          = N * v (b 2) * (v (aux_sym_68 D b 2 3) * v (aux_sym_68 D b 1 3)) := by ac_rfl
      _ ≤ N * N * (v (aux_sym_68 D b 2 3) * T) :=
          mul_le_mul' (mul_le_mul_right (h2s.trans hsN) N) (mul_le_mul_right (hT 1 3) _)
      _ ≤ N * N * (X * N ^ 4) := mul_le_mul_right hX2 _
      _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := lt_of_valuation_lem_99 v 1 m m' R _ h2 ht ha hb
  rw [hd, map_div₀, aux_sym_8366, e, map_div₀, aux_sym_8366]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 7)).mpr hc'

theorem eq_of_valuation_derivation_lem_322 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) < aux_sym_4 v b)
    (h2 : v (b 2) = aux_sym_4 v b) : valuationDerivationDef_6 D v δ b = auxDef_6083 D δ b := by
  unfold valuationDerivationDef_6; rw [if_neg h0.ne, if_pos h2]

theorem eq_of_valuation_derivation_lem_37 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) = aux_sym_4 v b) :
    valuationDerivationDef_6 D v δ b = aux_decl_519 D δ b := by
  unfold valuationDerivationDef_6; rw [if_pos h0]

theorem aux_eq_lem_5082 (x y n : Γ) : x / n * (y / n ^ 2) = x * y / n ^ 3 := by
  rw [div_mul_div_comm, ← pow_succ']

theorem alg_hom_le_of_derivation_lem_25 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (hB : AuxNs203 S a (algebraMap K F z) X)
    (h_step_34892 : S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (q : Fin 3 × Bool) (hq : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k = aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * aux_sym_4 (S.w d) a ^ k ≤ max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X) := by
  have hT' := hT K F D S a z X hz hs
  have h_step_18011 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  generalize algebraMap K F z = ζ at hT' h_step_18011 hD hB h_step_34892 hmax hno hq aux_sym_9403 ⊢
  have aux_sym_6589 : ∀ v : Valuation F Γ, v ζ = 1 := fun v => eq_of_valuation_lem_444 v h_step_18011
  have aux_sym_9897 : aux_sym_9970 D (aux_sym_78 a ζ q) := (hC K F D S.aux_sym_6643 S.δ0 a ζ S.small S.aux_sym_1668 h_step_18011 hs q).1
  have hN : ∀ v : Valuation F Γ, aux_sym_4 v (aux_sym_78 a ζ q) = aux_sym_4 v a := fun v => eq_of_valuation_lem_272 v a (aux_sym_6589 v) q
  have h_step_35146 : ∀ (v : Valuation F Γ) k, aux_sym_4 v (aux_sym_634 k (aux_sym_78 a ζ q)) = aux_sym_4 v a :=
    fun v k => by rw [eq_of_valuation_lem_278, hN]
  have hpos : ∀ v : Valuation F Γ, 0 < aux_sym_4 v a := fun v => lt_of_valuation_lem_176 v a (hs.ne 0)
  have aux_sym_4595 : ∀ v : Valuation F Γ, aux_sym v (aux_sym_78 a ζ q) < 1 →
      max (v (aux_sym_78 a ζ q 0)) (v (aux_sym_78 a ζ q 1)) < aux_sym_4 v a ∧ v (aux_sym_78 a ζ q 2) = aux_sym_4 v a ∧
        v (aux_sym_78 a ζ q 3) = aux_sym_4 v a := by
    intro v h
    have h1 := (iff_of_valuation_lem_3 v _ (by rw [hN]; exact hpos v)).mp h
    rw [hN] at h1
    obtain ⟨e2, aux_sym_7858⟩ := eq_of_valuation_lem_403 v _ aux_sym_9897.eq (by rw [hN]; exact h1)
    rw [hN] at e2 aux_sym_7858
    exact ⟨h1, e2, aux_sym_7858⟩
  obtain ⟨hm0, h_step_21075, h_step_49054⟩ := aux_sym_4595 S.aux_sym_6643 hq
  have h_step_8192 : ∀ d, aux_sym (S.w d) (aux_sym_78 a ζ q) < 1 := by
    intro d
    rw [iff_of_valuation_lem_3 _ _ (by rw [hN]; exact hpos _), hN]
    have u : S.w d (aux_sym_78 a ζ q 2) ≤ aux_sym_4 (S.w d) a := by
      rw [← hN (S.w d)]
      exact Finset.le_sup (f := fun i => S.w d (aux_sym_78 a ζ q i)) (Finset.mem_univ 2)
    have aux_sym_7933 : S.aux_sym_6643 (aux_sym_78 a ζ q 0) < S.aux_sym_6643 (aux_sym_78 a ζ q 2) := by
      rw [h_step_21075]; exact lt_of_le_of_lt (le_max_left _ _) hm0
    have l1 : S.aux_sym_6643 (aux_sym_78 a ζ q 1) < S.aux_sym_6643 (aux_sym_78 a ζ q 2) := by
      rw [h_step_21075]; exact lt_of_le_of_lt (le_max_right _ _) hm0
    exact max_lt ((aux_lt_lem_159 S aux_sym_7933 d).trans_le u) ((aux_lt_lem_159 S l1 d).trans_le u)
  set c := aux_sym_78 a ζ q with h_step_47321
  set N := aux_sym_4 S.aux_sym_6643 a with h_step_50861
  set s := max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) with h_step_2211
  set T := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c p.1 p.2) with h_step_53689
  set aux_sym_3156 := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a p.1 p.2) with h_step_40072
  have h_step_16365 : 0 < N := hpos S.aux_sym_6643
  have hsN : s ≤ N := hm0.le
  have h_step_13241 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D c i j) ≤ T := fun i j =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c p.1 p.2)) (Finset.mem_univ (i, j))
  have h_step_38225 : T ≤ aux_sym_3156 := Finset.sup_le fun p _ => by
    show S.aux_sym_6643 (aux_sym_68 D c p.1 p.2) ≤ aux_sym_3156
    rw [h_step_47321, of_valuation_derivation_lem_91 D S.aux_sym_6643 a ζ hD (aux_sym_6589 _)]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a p.1 p.2))
      (Finset.mem_univ (auxDef_6183 q p.1, auxDef_6183 q p.2))
  have hP : N * S.aux_sym_6643 (aux_sym_68 D c 0 1) ≤ s * T := by
    have aux_sym_8526 : c 2 * aux_sym_68 D c 0 1 = c 0 * aux_sym_68 D c 2 1 - c 1 * aux_sym_68 D c 2 0 := by unfold aux_sym_68; ring
    have h := congrArg S.aux_sym_6643 aux_sym_8526
    rw [map_mul, h_step_21075] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) (h_step_13241 2 1)
    · exact mul_le_mul' (le_max_right _ _) (h_step_13241 2 0)
  have h_step_15279 : S.aux_sym_6643 (aux_sym_68 D c 1 0) = S.aux_sym_6643 (aux_sym_68 D c 0 1) := by
    rw [show aux_sym_68 D c 1 0 = -aux_sym_68 D c 0 1 by unfold aux_sym_68; ring, Valuation.map_neg]
  have hex : ∃ q', aux_sym S.aux_sym_6643 (aux_sym_78 a ζ q') < 1 := ⟨q, hq⟩
  have hx0 : aux_sym_5675 D S.aux_sym_6643 S.δ0 a ζ =
      max (aux_sym_2030 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 a) (aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 ^ 2) ^ 2 := by
    rw [aux_sym_5675, dif_neg hno, dif_pos hex, eq_of_valuation_derivation_lem_307 D S.aux_sym_6643 a ζ h_step_18011 hs _ q hex.choose_spec hq]
  have h_step_54988 : max (aux_sym_2030 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 a) (aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 ^ 2) ≤ X := by
    have h := hB.2.2.1; rw [hx0] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' (h.trans_eq (by rfl))
  have aux_sym_6598 : aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c ≤ aux_sym_2030 D S.aux_sym_6643 c ∨
      aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c ≤ aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hno ⟨q, by unfold aux_sym_644; rw [if_pos hq]; exact h⟩
  have hem : aux_sym S.aux_sym_6643 c = s / N := by unfold aux_sym; rw [hN]
  have h_step_45864 : aux_sym_2 D S.aux_sym_6643 c = T / N ^ 2 := by unfold aux_sym_2; rw [hN]
  have h_step_10010 : aux_sym_2 D S.aux_sym_6643 a = aux_sym_3156 / N ^ 2 := rfl
  have hpn : aux_sym_2030 D S.aux_sym_6643 c = S.aux_sym_6643 (aux_sym_68 D c 0 1) / N ^ 2 := by unfold aux_sym_2030; rw [hN]
  have hmn : aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 = S.aux_sym_6643 (aux_sym_3 D S.δ0 c 2) / N ^ 3 := by unfold aux_sym_6281; rw [hN]
  have hu : (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 ≤
      max (aux_sym_2030 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 a) (aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 ^ 2) := by
    have h_step_50546 : aux_sym_2 D S.aux_sym_6643 c ≤ aux_sym_2 D S.aux_sym_6643 a := by
      rw [h_step_45864, h_step_10010]; exact (div_le_div_iff_of_pos_right (pow_pos h_step_16365 2)).mpr h_step_38225
    have h_step_15944 : aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c ≤ aux_sym_2 D S.aux_sym_6643 a :=
      le_trans (mul_le_of_le_one_left' hq.le) h_step_50546
    rcases aux_sym_6598 with h | h
    · exact le_trans (by rw [pow_two]; exact mul_le_mul' h h_step_15944) (le_max_left _ _)
    · exact le_trans (pow_le_pow_left₀ zero_le' h 2) (le_max_right _ _)
  have hX2 : S.aux_sym_6643 (aux_sym_68 D c 0 1) * T ≤ X * N ^ 4 := by
    have h := (le_max_left _ _).trans h_step_54988
    rw [hpn, h_step_10010, div_mul_div_comm, ← pow_add, div_le_iff₀ (pow_pos h_step_16365 _)] at h
    exact (mul_le_mul_right h_step_38225 _).trans h
  have hX1 : (s * T) ^ 2 ≤ X * N ^ 6 := by
    rw [hem, h_step_45864, hpn, hmn, aux_eq_lem_5082] at aux_sym_6598
    rcases aux_sym_6598 with h | h
    · have h' : s * T ≤ S.aux_sym_6643 (aux_sym_68 D c 0 1) * N := by
        rw [← mul_div_mul_right (S.aux_sym_6643 (aux_sym_68 D c 0 1)) (N ^ 2) h_step_16365.ne', ← pow_succ] at h
        exact (div_le_div_iff_of_pos_right (pow_pos h_step_16365 3)).mp h
      calc (s * T) ^ 2 = (s * T) * (s * T) := pow_two _
        _ ≤ (S.aux_sym_6643 (aux_sym_68 D c 0 1) * N) * (N * T) := mul_le_mul' h' (mul_le_mul_left hsN T)
        _ = N ^ 2 * (S.aux_sym_6643 (aux_sym_68 D c 0 1) * T) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 2 * (X * N ^ 4) := mul_le_mul_right hX2 _
        _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have h' : s * T ≤ S.aux_sym_6643 (aux_sym_3 D S.δ0 c 2) :=
        (div_le_div_iff_of_pos_right (pow_pos h_step_16365 3)).mp h
      have aux_sym_3668 := (le_max_right _ _).trans h_step_54988
      rw [hmn, div_pow, ← pow_mul, div_le_iff₀ (pow_pos h_step_16365 _)] at aux_sym_3668
      exact (pow_le_pow_left₀ zero_le' h' 2).trans aux_sym_3668
  have h_step_3834 : aux_sym_9748 1 = 0 := by have h := S.aux_sym_4058 1; rwa [map_one] at h
  have aux_sym_2961 : aux_sym_6360 1 = 0 := by
    have h := aux_eq_lem_10401 (x := 1) (y := 1) one_ne_zero one_ne_zero
    rw [mul_one] at h; linarith
  have h_step_44790 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have h_step_18870 : S.aux_sym_6643 4 = S.aux_sym_6643 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_step_2231 : aux_sym_6360 (S.aux_sym_6643 4) < 0 := by
    have h4 : S.aux_sym_6643 4 < 1 := by rw [h_step_18870]; exact pow_lt_one₀ zero_le' S.small two_ne_zero
    have h_step_43580 : S.aux_sym_6643 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_44790
    have h := aux_lt_lem_586 h_step_43580 one_ne_zero (by rw [S.aux_sym_4058, h_step_3834]) h4
    rw [aux_sym_2961] at h; exact h
  have aux_sym_9899 : ∀ d, finsetDef_69 D (S.w d) (S.δ d) c ≤ aux_sym_261 D (S.w d) (S.δ d) a ζ := by
    intro d
    obtain ⟨h_step_23904, h_step_17937, h_step_13891⟩ := aux_sym_4595 (S.w d) (h_step_8192 d)
    unfold aux_sym_261
    split_ifs with h1 h2
    · have aux_sym_1386 : h1.choose = q :=
        eq_of_valuation_derivation_lem_286 D (S.w d) (S.δ d) a ζ h_step_18011 hs q _ (h_step_8192 d) h1.choose_spec
      rw [aux_sym_1386]
      unfold auxDef_5415
      split_ifs with h_step_47722
      · exfalso
        obtain ⟨-, h_step_23456⟩ := hT'
        obtain ⟨h_step_3510, hlg, -⟩ := h_step_23456 d
        have hxd : aux_sym_5675 D (S.w d) (S.δ d) a ζ = aux_sym_2658 D (S.w d) (S.δ d) c := by
          rw [aux_sym_5675, dif_pos h1, aux_sym_1386]
        obtain ⟨i, h_step_38214, hi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧
            max (S.w d (c 0)) (S.w d (c 1)) = S.w d (c i) := by
          rcases max_choice (S.w d (c 0)) (S.w d (c 1)) with h | h
          · exact ⟨0, Or.inl rfl, h⟩
          · exact ⟨1, Or.inr rfl, h⟩
        obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun p : Fin 4 × Fin 4 => S.w d (aux_sym_68 D c p.1 p.2))
        have h_step_22344 : aux_sym_68 D c p.1 p.2 ≠ 0 := by
          intro h0
          have aux_sym_3145 : S.w d (aux_sym_68 D c 0 1) ≤ S.w d (aux_sym_68 D c p.1 p.2) := by
            rw [← hp]
            exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w d (aux_sym_68 D c p.1 p.2))
              (Finset.mem_univ (0, 1))
          rw [h0, map_zero] at aux_sym_3145
          exact aux_sym_9897.aux_sym_8187 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm aux_sym_3145 zero_le'))
        obtain ⟨y, hy⟩ : ∃ y, y = c i * aux_sym_68 D c p.1 p.2 / c 2 ^ 3 := ⟨_, rfl⟩
        have hy0 : y ≠ 0 := by
          rw [hy]; exact div_ne_zero (mul_ne_zero (aux_sym_9897.ne i) h_step_22344) (pow_ne_zero _ (aux_sym_9897.ne 2))
        have h_step_33282 : S.w d y = aux_sym (S.w d) c * aux_sym_2 D (S.w d) c := by
          unfold aux_sym aux_sym_2
          rw [hN, ← h_step_17937, hi, hp, aux_eq_lem_5082, hy, map_div₀, map_mul, map_pow]
        have aux_sym_8999 : S.aux_sym_6643 (c i) ≤ s := by
          rcases h_step_38214 with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have h_step_30382 : S.aux_sym_6643 y ≤ aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c := by
          rw [hem, h_step_45864, aux_eq_lem_5082, hy, map_div₀, map_mul, map_pow, h_step_21075]
          exact (div_le_div_iff_of_pos_right (pow_pos h_step_16365 3)).mpr (mul_le_mul' aux_sym_8999 (h_step_13241 _ _))
        have hA : aux_sym_5675 D (S.w d) (S.δ d) a ζ ≤ S.w d (4 * y ^ 4) := by
          rw [hxd, map_mul, map_pow, h_step_33282, show (4 : F) = 2 ^ 2 by norm_num, map_pow]
          refine h_step_47722.trans (le_of_eq ?_)
          rw [mul_pow, ← pow_mul]
        have hB0 : S.aux_sym_6643 (y ^ 4) ≤ aux_sym_5675 D S.aux_sym_6643 S.δ0 a ζ := by
          rw [hx0, map_pow]
          calc S.aux_sym_6643 y ^ 4 ≤ (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 4 := pow_le_pow_left₀ zero_le' h_step_30382 4
            _ = ((aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2) ^ 2 := by rw [← pow_mul]
            _ ≤ _ := pow_le_pow_left₀ zero_le' hu 2
        have h_step_8918 : S.aux_sym_6643 (y ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy0)
        have e1 := aux_le_lem_5811 h_step_3510 hA
        rw [S.size, map_mul, aux_eq_lem_10401 ((Valuation.ne_zero_iff _).mpr h_step_44790) h_step_8918] at e1
        have e2 := aux_le_lem_5811 h_step_8918 hB0
        linarith
      · exact le_rfl
    · rw [eq_of_valuation_derivation_lem_307 D (S.w d) a ζ h_step_18011 hs _ q h2.choose_spec (h_step_8192 d)]
    · exact absurd ⟨q, h_step_8192 d⟩ h2
  obtain ⟨aux_sym_5270, aux_sym_6142⟩ := eq_of_valuation_derivation_lem_324 D S.aux_sym_6643 S.δ0 c
  have hE : S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 c)) * N = aux_sym_261 D S.aux_sym_6643 S.δ0 a ζ := by
    rw [aux_sym_9403, aux_sym_6142, eq_of_valuation_derivation_lem_150, h_step_35146, mul_comm]
  refine ⟨valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 c), 1, one_pos, by rw [pow_one]; exact hE, ?_⟩
  refine aux_le_lem_1249 S a (fun d => max (aux_sym_261 D (S.w d) (S.δ d) a ζ) (S.aux_sym_6643 2 * X)) _ 1 fun d => ?_
  refine ⟨valuationDerivationDef_6 D (S.w d) (S.δ d) (aux_sym_634 aux_sym_5270 c), ?_, ?_⟩
  · calc S.w d (valuationDerivationDef_6 D (S.w d) (S.δ d) (aux_sym_634 aux_sym_5270 c)) * aux_sym_4 (S.w d) a ^ 1
        = aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 aux_sym_5270 c) := by rw [eq_of_valuation_derivation_lem_150, h_step_35146, pow_one, mul_comm]
      _ ≤ finsetDef_69 D (S.w d) (S.δ d) c :=
          Finset.le_sup (f := fun k => aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) (Finset.mem_univ aux_sym_5270)
      _ ≤ aux_sym_261 D (S.w d) (S.δ d) a ζ := aux_sym_9899 d
      _ ≤ _ := le_max_left _ _
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨h_step_23904, h_step_17937, h_step_13891⟩ := aux_sym_4595 (S.w d) (h_step_8192 d)
  have hg : S.aux_sym_6643 2 * X < S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 c)) * N := hE ▸ h_step_34892
  have h_step_44532 : ∀ k i j, S.aux_sym_6643 (aux_sym_68 D (aux_sym_634 k c) i j) ≤ T := fun k i j => by
    rw [eq_of_derivation_lem_359]; exact h_step_13241 _ _
  have hc0 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < aux_sym_4 v a → v (c 0) < aux_sym_4 v a :=
    fun v h => lt_of_le_of_lt (le_max_left _ _) h
  have hc1 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < aux_sym_4 v a → v (c 1) < aux_sym_4 v a :=
    fun v h => lt_of_le_of_lt (le_max_right _ _) h
  rw [Valuation.map_sub_swap]
  have hk : aux_sym_5270 = 0 ∨ aux_sym_5270 = 1 ∨ aux_sym_5270 = 2 ∨ aux_sym_5270 = 3 := by fin_cases aux_sym_5270 <;> simp
  rcases hk with rfl | rfl | rfl | rfl
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 0) < aux_sym_4 v a → v (c 2) = aux_sym_4 v a →
        valuationDerivationDef_6 D v δ (aux_sym_634 0 c) = auxDef_6083 D δ (aux_sym_634 0 c) := fun v δ h0 h2 =>
      eq_of_valuation_derivation_lem_322 D v δ _ (by rw [h_step_35146]; exact h0) (by rw [h_step_35146]; exact h2)
    rw [e0 S.aux_sym_6643 S.δ0 (hc0 _ hm0) h_step_21075] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc0 _ h_step_23904) h_step_17937]
    exact lt_of_valuation_derivation_lem_21 D S.aux_sym_6643 S.δ0 (S.δ d) φ (aux_sym_634 0 c) N s T X S.small (fun i => hφ _)
      (by show S.aux_sym_6643 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.aux_sym_6643 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.aux_sym_6643 (c 2) = N; exact h_step_21075) (by show S.aux_sym_6643 (c 3) = N; exact h_step_49054) hsN (h_step_44532 0)
      (by show N * S.aux_sym_6643 (aux_sym_68 D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.aux_sym_6643 (aux_sym_68 D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 1) < aux_sym_4 v a → v (c 3) = aux_sym_4 v a →
        valuationDerivationDef_6 D v δ (aux_sym_634 1 c) = auxDef_6083 D δ (aux_sym_634 1 c) := fun v δ h0 h2 =>
      eq_of_valuation_derivation_lem_322 D v δ _ (by rw [h_step_35146]; exact h0) (by rw [h_step_35146]; exact h2)
    rw [e0 S.aux_sym_6643 S.δ0 (hc1 _ hm0) h_step_49054] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc1 _ h_step_23904) h_step_13891]
    exact lt_of_valuation_derivation_lem_21 D S.aux_sym_6643 S.δ0 (S.δ d) φ (aux_sym_634 1 c) N s T X S.small (fun i => hφ _)
      (by show S.aux_sym_6643 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.aux_sym_6643 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.aux_sym_6643 (c 3) = N; exact h_step_49054) (by show S.aux_sym_6643 (c 2) = N; exact h_step_21075) hsN (h_step_44532 1)
      (by show N * S.aux_sym_6643 (aux_sym_68 D c 1 0) ≤ s * T; rw [h_step_15279]; exact hP) hX1
      (by show S.aux_sym_6643 (aux_sym_68 D c 1 0) * T ≤ X * N ^ 4; rw [h_step_15279]; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 2) = aux_sym_4 v a →
        valuationDerivationDef_6 D v δ (aux_sym_634 2 c) = aux_decl_519 D δ (aux_sym_634 2 c) := fun v δ h0 =>
      eq_of_valuation_derivation_lem_37 D v δ _ (by rw [h_step_35146]; exact h0)
    rw [e0 S.aux_sym_6643 S.δ0 h_step_21075] at hg ⊢
    rw [e0 (S.w d) (S.δ d) h_step_17937]
    exact lt_of_valuation_derivation_lem_22 D S.aux_sym_6643 S.δ0 (S.δ d) φ (aux_sym_634 2 c) N s T X S.small (fun i => hφ _)
      (by show S.aux_sym_6643 (c 2) = N; exact h_step_21075) (by show S.aux_sym_6643 (c 3) = N; exact h_step_49054)
      (by show S.aux_sym_6643 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.aux_sym_6643 (c 1) ≤ s; exact le_max_right _ _) hsN (h_step_44532 2)
      (by show N * S.aux_sym_6643 (aux_sym_68 D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.aux_sym_6643 (aux_sym_68 D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 3) = aux_sym_4 v a →
        valuationDerivationDef_6 D v δ (aux_sym_634 3 c) = aux_decl_519 D δ (aux_sym_634 3 c) := fun v δ h0 =>
      eq_of_valuation_derivation_lem_37 D v δ _ (by rw [h_step_35146]; exact h0)
    rw [e0 S.aux_sym_6643 S.δ0 h_step_49054] at hg ⊢
    rw [e0 (S.w d) (S.δ d) h_step_13891]
    exact lt_of_valuation_derivation_lem_22 D S.aux_sym_6643 S.δ0 (S.δ d) φ (aux_sym_634 3 c) N s T X S.small (fun i => hφ _)
      (by show S.aux_sym_6643 (c 3) = N; exact h_step_49054) (by show S.aux_sym_6643 (c 2) = N; exact h_step_21075)
      (by show S.aux_sym_6643 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.aux_sym_6643 (c 0) ≤ s; exact le_max_left _ _) hsN (h_step_44532 3)
      (by show N * S.aux_sym_6643 (aux_sym_68 D c 1 0) ≤ s * T; rw [h_step_15279]; exact hP) hX1
      (by show S.aux_sym_6643 (aux_sym_68 D c 1 0) * T ≤ X * N ^ 4; rw [h_step_15279]; exact hX2) hg

theorem eq_zero_of_derivation_lem_95 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    8 * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2)) = 0 := by
  have h := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  push_cast at h
  linear_combination h

def auxDef_11252 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F) : F :=
  4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))

def auxDef_9378 {F : Type} [Field F] (b : Fin 4 → F) : F := b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4

def auxDef_9992 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) + auxDef_9378 b * b 3 ^ 4

def auxDef_11657 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * auxDef_9378 b * b 3 ^ 4 + auxDef_9992 b * b 3 ^ 8 -
    (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * ((b 0 ^ 4 - b 1 ^ 4) * b 2 ^ 4 +
      (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4) -
    2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4

theorem aux_eq_lem_9940 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    auxDef_9378 b ^ 2 = 2 * auxDef_9992 b := by
  unfold auxDef_9992 auxDef_9378
  linear_combination (-1 : F) * hE

theorem eq_of_derivation_lem_629 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h2 : b 2 ≠ 0) (h_step_21241 : (8 : F) ≠ 0) :
    aux_decl_519 D δ b - auxDef_6083 D δ b = (aux_sym_68 D b 1 3 ^ 2 * (auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * auxDef_11252 δ b * aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) := by
  have hD := eq_zero_of_derivation_lem_95 D b hE
  have aux_sym_2947 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h h_step_21241
    · exact h
  have hI2 : b 0 ^ 7 * aux_sym_3 D δ b 2 + b 2 ^ 7 * aux_sym_3 D δ b 0 = auxDef_11252 δ b * aux_sym_68 D b 1 3 := by
    simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, aux_sym_68,
      auxDef_11252]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hE -
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * aux_sym_2947
  have hP : b 1 * b 2 ^ 7 * aux_sym_68 D b 2 3 - b 0 ^ 7 * b 3 * aux_sym_68 D b 0 1 = aux_sym_246 b * aux_sym_68 D b 1 3 := by
    simp only [aux_sym_68, aux_sym_246]
    linear_combination (-(b 1 * D (b 3))) * hE + (b 1 * b 3) * aux_sym_2947
  have hA : aux_decl_519 D δ b * b 0 ^ 7 = aux_sym_3 D δ b 0 ^ 2 + b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hB : auxDef_6083 D δ b * b 2 ^ 14 = b 0 ^ 7 * aux_sym_3 D δ b 2 ^ 2 +
      aux_sym_68 D b 1 3 * (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1 + aux_sym_246 b * b 0 * aux_sym_68 D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [eq_div_iff (by positivity)]
  linear_combination b 2 ^ 14 * hA - b 0 ^ 7 * hB + ((b 2 ^ 7 * aux_sym_3 D δ b 0 +
    auxDef_11252 δ b * aux_sym_68 D b 1 3 - b 0 ^ 7 * aux_sym_3 D δ b 2) * hI2 + aux_sym_68 D b 1 3 * b 2 ^ 8 * hP)

theorem aux_lem_8920 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8) =
      (auxDef_11252 δ b + auxDef_9992 b) ^ 2 -
        2 * (auxDef_11252 δ b + auxDef_9992 b) * auxDef_9992 b +
        2 * auxDef_11657 b := by
  have h := aux_eq_lem_9940 b hE
  unfold auxDef_11657 aux_sym_246
  unfold auxDef_9992 at h ⊢
  linear_combination (b 3 ^ 8) * h

theorem le_of_valuation_lem_466 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    w (b i) ≤ aux_sym_4 w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem le_of_valuation_lem_217 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n : Γ} {i j : ℕ}
    (hx : w x ≤ n ^ i) (hy : w y ≤ n ^ j) : w (x * y) ≤ n ^ (i + j) := by
  rw [map_mul, pow_add]; exact mul_le_mul' hx hy

theorem le_of_valuation_lem_266 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4)
    (k : ℕ) : w (b i ^ k) ≤ aux_sym_4 w b ^ k := by
  rw [map_pow]; exact pow_le_pow_left' (le_of_valuation_lem_466 w b i) k

theorem le_of_valuation_derivation_lem_178 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : aux_sym_4 w b ≠ 0) (i j : Fin 4) :
    w (aux_sym_68 D b i j) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 2 := by
  unfold aux_sym_2
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem le_of_valuation_derivation_lem_91 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hn : aux_sym_4 w b ≠ 0) (k : Fin 4) :
    w (aux_sym_3 D δ b k) ≤ aux_sym_9735 D w δ b * aux_sym_4 w b ^ 3 := by
  have h : aux_sym_6281 D w δ b k ≤ aux_sym_9735 D w δ b := Finset.le_sup (f := aux_sym_6281 D w δ b) (Finset.mem_univ k)
  unfold aux_sym_6281 at h
  calc w (aux_sym_3 D δ b k) = w (aux_sym_3 D δ b k) / aux_sym_4 w b ^ 3 * aux_sym_4 w b ^ 3 :=
        (div_mul_cancel₀ _ (pow_ne_zero _ hn)).symm
    _ ≤ aux_sym_9735 D w δ b * aux_sym_4 w b ^ 3 := mul_le_mul' h le_rfl

theorem le_of_valuation_lem_458 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (b i ^ 4 - b j ^ 4) ≤ aux_sym_4 w b ^ 4 :=
  Valuation.map_sub_le _ (le_of_valuation_lem_266 w b i 4) (le_of_valuation_lem_266 w b j 4)

theorem le_of_valuation_lem_94 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (auxDef_9378 b) ≤ aux_sym_4 w b ^ 4 :=
  Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (le_of_valuation_lem_266 w b 0 4)
    (le_of_valuation_lem_266 w b 3 4)) (le_of_valuation_lem_266 w b 1 4)) (le_of_valuation_lem_266 w b 2 4)

theorem le_of_valuation_lem_80 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (auxDef_9992 b) ≤ aux_sym_4 w b ^ 8 :=
  Valuation.map_add_le _ (le_of_valuation_lem_217 w (le_of_valuation_lem_458 w b 0 1) (le_of_valuation_lem_458 w b 0 2))
    (le_of_valuation_lem_217 w (le_of_valuation_lem_94 w b) (le_of_valuation_lem_266 w b 3 4))

theorem le_of_valuation_lem_296 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 ≤ 1) :
    w (auxDef_11657 b) ≤ aux_sym_4 w b ^ 16 := by
  have hPR := le_of_valuation_lem_217 w (le_of_valuation_lem_458 w b 0 1) (le_of_valuation_lem_458 w b 0 2)
  unfold auxDef_11657
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · exact le_of_valuation_lem_217 w (le_of_valuation_lem_217 w hPR (le_of_valuation_lem_94 w b)) (le_of_valuation_lem_266 w b 3 4)
  · exact le_of_valuation_lem_217 w (le_of_valuation_lem_80 w b) (le_of_valuation_lem_266 w b 3 8)
  · exact le_of_valuation_lem_217 w hPR (Valuation.map_add_le _
      (le_of_valuation_lem_217 w (le_of_valuation_lem_458 w b 0 1) (le_of_valuation_lem_266 w b 2 4))
      (le_of_valuation_lem_217 w (le_of_valuation_lem_458 w b 0 2) (le_of_valuation_lem_266 w b 1 4)))
  · have h := le_of_valuation_lem_217 w (le_of_valuation_lem_217 w hPR (le_of_valuation_lem_266 w b 1 4))
      (le_of_valuation_lem_266 w b 2 4)
    have e : 2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4 =
        2 * ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4) := by ring
    rw [e, map_mul]
    calc _ ≤ 1 * aux_sym_4 w b ^ (4 + 4 + 4 + 4) := mul_le_mul' h2 h
      _ = aux_sym_4 w b ^ 16 := by rw [one_mul]

theorem aux_ne_zero_lem_1152 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] (m : ℕ)
    (hm : m ≠ 0) : (m : F) ≠ 0 := by
  have h : algebraMap K F (m : K) ≠ 0 := (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  simpa using h

theorem le_of_valuation_lem_337 (hR : AuxNs297) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (auxDef_11252 δ b + auxDef_9992 b) ≤ w 2 * aux_sym_4 w b ^ 8 := by
  have h := (hR K F w δ hw hap).1 b hE
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast aux_ne_zero_lem_1152 (K := K) (F := F) 2 (by norm_num)
  have hY : auxDef_9992 b = auxDef_9378 b ^ 2 / 2 := by
    rw [aux_eq_lem_9940 b hE]; field_simp
  rw [hY]
  exact h

theorem le_of_valuation_lem_36 (hR : AuxNs297) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (auxDef_11252 δ b) ≤ aux_sym_4 w b ^ 8 := by
  have h := le_of_valuation_lem_337 hR K w δ hw hap b hE
  have e : auxDef_11252 δ b = (auxDef_11252 δ b + auxDef_9992 b) - auxDef_9992 b := by ring
  rw [e]
  exact Valuation.map_sub_le _ (le_trans h (mul_le_of_le_one_left' hw.le)) (le_of_valuation_lem_80 w b)

theorem le_of_valuation_lem_62 (hR : AuxNs297) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8)) ≤ w 2 * aux_sym_4 w b ^ 16 := by
  have he := le_of_valuation_lem_337 hR K w δ hw hap b hE
  have hY := le_of_valuation_lem_80 w b
  have aux_sym_5944 := le_of_valuation_lem_296 w b hw.le
  have h1 : w 2 ≤ 1 := hw.le
  rw [aux_lem_8920 δ b hE]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [map_pow]
    calc w (auxDef_11252 δ b + auxDef_9992 b) ^ 2 ≤ (w 2 * aux_sym_4 w b ^ 8) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 * (w 2 * aux_sym_4 w b ^ 16) := by rw [mul_pow, ← pow_mul, sq, mul_assoc]
      _ ≤ w 2 * aux_sym_4 w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul, map_mul]
    calc w 2 * w (auxDef_11252 δ b + auxDef_9992 b) * w (auxDef_9992 b)
        ≤ w 2 * (w 2 * aux_sym_4 w b ^ 8) * aux_sym_4 w b ^ 8 := mul_le_mul' (mul_le_mul' le_rfl he) hY
      _ = w 2 * (w 2 * aux_sym_4 w b ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
      _ ≤ w 2 * aux_sym_4 w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul]; exact mul_le_mul' le_rfl aux_sym_5944

theorem le_of_valuation_derivation_lem_239 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : aux_sym_4 w b ≠ 0) (h0 : w (b 0) = aux_sym_4 w b)
    (h2 : w (b 2) = aux_sym_4 w b) :
    w (aux_decl_519 D δ b - auxDef_6083 D δ b) * aux_sym_4 w b ≤ w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 := by
  set n := aux_sym_4 w b with h_step_53776
  set T := max (aux_sym_2 D w b) (aux_sym_9735 D w δ b)
  have aux_sym_989 : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have h_step_21241 : (8 : F) ≠ 0 := by exact_mod_cast aux_ne_zero_lem_1152 (K := K) (F := F) 8 (by norm_num)
  have hp := le_of_valuation_derivation_lem_178 D w b hn 1 3
  have hm := le_of_valuation_derivation_lem_91 D w δ b hn 2
  have hH := le_of_valuation_lem_36 hR K w δ hw hap b hE
  have het := le_of_valuation_lem_62 hR K w δ hw hap b hE
  have hep : aux_sym_2 D w b ≤ T := le_max_left _ _
  have hjm : aux_sym_9735 D w δ b ≤ T := le_max_right _ _
  have hnum : w (aux_sym_68 D b 1 3 ^ 2 * (auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * auxDef_11252 δ b * aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3) ≤ w 2 * T ^ 2 * n ^ 20 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_pow]
      calc w (aux_sym_68 D b 1 3) ^ 2 * w (auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8))
          ≤ (T * n ^ 2) ^ 2 * (w 2 * n ^ 16) :=
            mul_le_mul' (pow_le_pow_left' (le_trans hp (mul_le_mul' hep le_rfl)) 2) het
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [mul_pow, ← pow_mul, show n ^ 20 = n ^ (2 * 2) * n ^ 16 by rw [← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul, map_mul, map_pow, h0]
      calc w 2 * n ^ 7 * w (auxDef_11252 δ b) * w (aux_sym_3 D δ b 2) * w (aux_sym_68 D b 1 3)
          ≤ w 2 * n ^ 7 * n ^ 8 * (T * n ^ 3) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) (le_trans hm (mul_le_mul' hjm le_rfl)))
              (le_trans hp (mul_le_mul' hep le_rfl))
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [show n ^ 20 = n ^ 7 * n ^ 8 * n ^ 3 * n ^ 2 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
  rw [eq_of_derivation_lem_629 D δ b hE aux_sym_989 hb2 h_step_21241, map_div₀, map_mul, map_pow, map_pow, h0, h2] at *
  have h_step_28432 : n ^ 20 ≠ 0 := pow_ne_zero _ hn
  have key : w (aux_sym_68 D b 1 3 ^ 2 * (auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * auxDef_11252 δ b * aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3) / (n ^ 7 * n ^ 14) * n =
      w (aux_sym_68 D b 1 3 ^ 2 * (auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * auxDef_11252 δ b * aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3) / n ^ 20 := by
    rw [show n ^ 7 * n ^ 14 = n ^ 20 * n by rw [← pow_add, ← pow_succ], div_mul_eq_mul_div,
      mul_div_mul_right _ _ hn]
  rw [key, div_le_iff₀ (zero_lt_iff.mpr h_step_28432)]
  exact hnum

theorem le_of_valuation_lem_320 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) : w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * 2 * 2 := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_left' (mul_le_one' hw hw)

theorem le_of_valuation_derivation_lem_431 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : aux_sym_4 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (k : Fin 4) :
    w (aux_sym_3 D δ' b k ^ 2 - aux_sym_3 D δ b k ^ 2) ≤
      w 8 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 * aux_sym_4 w b ^ 6 := by
  set n := aux_sym_4 w b
  set T := max (aux_sym_2 D w b) (aux_sym_9735 D w δ b)
  have h_step_21241 : w 8 ≤ 1 := le_trans (le_of_valuation_lem_320 w hw) hw
  have hd := le_of_valuation_derivation_lem_44 D w δ δ' φ b h k
  have hd' : w (aux_sym_3 D δ' b k - aux_sym_3 D δ b k) ≤ w 8 * (T * n ^ 3) :=
    le_trans hd (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hm : w (aux_sym_3 D δ b k) ≤ T * n ^ 3 :=
    le_trans (le_of_valuation_derivation_lem_91 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hs : w (aux_sym_3 D δ' b k + aux_sym_3 D δ b k) ≤ T * n ^ 3 := by
    have e : aux_sym_3 D δ' b k + aux_sym_3 D δ b k = (aux_sym_3 D δ' b k - aux_sym_3 D δ b k) + 2 * aux_sym_3 D δ b k := by ring
    rw [e]
    refine Valuation.map_add_le _ (le_trans hd' (mul_le_of_le_one_left' h_step_21241)) ?_
    rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hw) hm
  have e : aux_sym_3 D δ' b k ^ 2 - aux_sym_3 D δ b k ^ 2 =
      (aux_sym_3 D δ' b k - aux_sym_3 D δ b k) * (aux_sym_3 D δ' b k + aux_sym_3 D δ b k) := by ring
  rw [e, map_mul]
  calc _ ≤ w 8 * (T * n ^ 3) * (T * n ^ 3) := mul_le_mul' hd' hs
    _ = w 8 * T ^ 2 * n ^ 6 := by
      rw [show n ^ 6 = n ^ 3 * n ^ 3 by rw [← pow_add]]
      simp only [sq, mul_comm, mul_left_comm, mul_assoc]

theorem le_of_valuation_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : aux_sym_4 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h0 : w (b 0) = aux_sym_4 w b) :
    w (aux_decl_519 D δ' b - aux_decl_519 D δ b) * aux_sym_4 w b ≤ w 8 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 := by
  have hs := le_of_valuation_derivation_lem_431 D w δ δ' φ b hw hn h 0
  have e : aux_decl_519 D δ' b - aux_decl_519 D δ b = (aux_sym_3 D δ' b 0 ^ 2 - aux_sym_3 D δ b 0 ^ 2) / b 0 ^ 7 := by
    unfold aux_decl_519; rw [div_sub_div_same]; congr 1; ring
  rw [e, map_div₀, map_pow, h0, div_mul_eq_mul_div,
    show aux_sym_4 w b ^ 7 = aux_sym_4 w b ^ 6 * aux_sym_4 w b by rw [← pow_succ], mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hs

theorem le_of_valuation_derivation_lem_55 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : aux_sym_4 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h2 : w (b 2) = aux_sym_4 w b) :
    w (auxDef_6083 D δ' b - auxDef_6083 D δ b) * aux_sym_4 w b ≤ w 8 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 := by
  have hs := le_of_valuation_derivation_lem_431 D w δ δ' φ b hw hn h 2
  have e : auxDef_6083 D δ' b - auxDef_6083 D δ b = b 0 ^ 7 * (aux_sym_3 D δ' b 2 ^ 2 - aux_sym_3 D δ b 2 ^ 2) / b 2 ^ 14 := by
    unfold auxDef_6083; rw [div_sub_div_same]; congr 1; ring
  have hb := le_of_valuation_lem_266 w b 0 7
  rw [e, map_div₀, map_mul, map_pow w (b 2), h2, div_mul_eq_mul_div,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (b 0 ^ 7) * w (aux_sym_3 D δ' b 2 ^ 2 - aux_sym_3 D δ b 2 ^ 2) * aux_sym_4 w b
      ≤ aux_sym_4 w b ^ 7 * (w 8 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 * aux_sym_4 w b ^ 6) * aux_sym_4 w b :=
        mul_le_mul' (mul_le_mul' hb hs) le_rfl
    _ = w 8 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 * aux_sym_4 w b ^ 14 := by
      rw [show aux_sym_4 w b ^ 14 = aux_sym_4 w b ^ 7 * aux_sym_4 w b ^ 6 * aux_sym_4 w b by rw [← pow_add, ← pow_succ]]
      simp only [mul_comm, mul_left_comm, mul_assoc]

def aux_sym_10595 {F : Type} (b : Fin 4 → F) : Fin 4 → F := ![b 0, b 2, b 1, b 3]

theorem eq_of_derivation_lem_783 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : aux_decl_519 D δ (aux_sym_10595 b) = aux_decl_519 D δ b := by
  simp only [aux_decl_519, aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, aux_sym_68,
    aux_sym_10595]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem eq_of_derivation_lem_561 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : aux_sym_3 D δ (aux_sym_10595 b) 2 = aux_sym_3 D δ b 1 := by
  simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, aux_sym_10595]
  simp [Fin.succAbove, Fin.lt_def]

theorem eq_of_derivation_lem_220 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h_step_21241 : (8 : F) ≠ 0) :
    b 1 ^ 7 * aux_sym_68 D b 1 3 + b 2 ^ 7 * aux_sym_68 D b 2 3 = b 0 ^ 7 * aux_sym_68 D b 0 3 := by
  have hD := eq_zero_of_derivation_lem_95 D b hE
  have aux_sym_2947 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h h_step_21241
    · exact h
  simp only [aux_sym_68]
  linear_combination (-(D (b 3))) * hE + (b 3) * aux_sym_2947

theorem of_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) (h2 : b 2 ≠ 0) (h_step_21241 : (8 : F) ≠ 0) :
    auxDef_6083 D δ (aux_sym_10595 b) - auxDef_6083 D δ b =
      (auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8)) * aux_sym_68 D b 0 3 *
        (aux_sym_68 D b 1 3 * b 1 ^ 7 - aux_sym_68 D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * auxDef_11252 δ b *
        (aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3 / b 2 ^ 14 - aux_sym_3 D δ b 1 * aux_sym_68 D b 2 3 / b 1 ^ 14) := by
  have h_step_42058 : aux_sym_10595 b 0 ^ 8 + aux_sym_10595 b 3 ^ 8 =
      aux_sym_10595 b 1 ^ 8 + aux_sym_10595 b 2 ^ 8 := by
    simp only [aux_sym_10595]; simp; linear_combination hE
  have aux_sym_5336 := eq_of_derivation_lem_629 D δ b hE h0 h2 h_step_21241
  have aux_sym_5555 := eq_of_derivation_lem_629 D δ (aux_sym_10595 b) h_step_42058 (by simpa [aux_sym_10595] using h0)
    (by simpa [aux_sym_10595] using h1) h_step_21241
  rw [eq_of_derivation_lem_783, eq_of_derivation_lem_561] at aux_sym_5555
  have hH : auxDef_11252 δ (aux_sym_10595 b) = auxDef_11252 δ b := by
    unfold auxDef_11252 aux_sym_10595
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have aux_sym_7039 : aux_sym_68 D (aux_sym_10595 b) 1 3 = aux_sym_68 D b 2 3 := by simp [aux_sym_68, aux_sym_10595]
  have hbe : aux_sym_246 (aux_sym_10595 b) = b 0 ^ 8 - b 2 ^ 8 := by simp [aux_sym_246, aux_sym_10595]
  have hb : aux_sym_10595 b 0 = b 0 ∧ aux_sym_10595 b 2 = b 1 := by simp [aux_sym_10595]
  rw [hH, aux_sym_7039, hbe, hb.1, hb.2] at aux_sym_5555
  have h_step_9506 := eq_of_derivation_lem_220 D b hE h_step_21241
  have key : auxDef_6083 D δ (aux_sym_10595 b) - auxDef_6083 D δ b =
      (aux_decl_519 D δ b - auxDef_6083 D δ b) - (aux_decl_519 D δ b - auxDef_6083 D δ (aux_sym_10595 b)) := by ring
  rw [key, aux_sym_5336, aux_sym_5555, ← sub_eq_zero]
  have e : (aux_sym_68 D b 1 3 ^ 2 * (auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8)) -
        2 * b 0 ^ 7 * auxDef_11252 δ b * aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) -
      (aux_sym_68 D b 2 3 ^ 2 * (auxDef_11252 δ b ^ 2 - (b 0 ^ 8 - b 2 ^ 8) * (b 0 ^ 8 - b 1 ^ 8)) -
        2 * b 0 ^ 7 * auxDef_11252 δ b * aux_sym_3 D δ b 1 * aux_sym_68 D b 2 3) / (b 0 ^ 7 * b 1 ^ 14) -
      ((auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8)) * aux_sym_68 D b 0 3 *
        (aux_sym_68 D b 1 3 * b 1 ^ 7 - aux_sym_68 D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * auxDef_11252 δ b * (aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3 / b 2 ^ 14 -
        aux_sym_3 D δ b 1 * aux_sym_68 D b 2 3 / b 1 ^ 14)) =
      (auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8)) *
        (aux_sym_68 D b 1 3 * b 1 ^ 7 - aux_sym_68 D b 2 3 * b 2 ^ 7) *
        (b 1 ^ 7 * aux_sym_68 D b 1 3 + b 2 ^ 7 * aux_sym_68 D b 2 3 - b 0 ^ 7 * aux_sym_68 D b 0 3) /
        (b 0 ^ 7 * b 1 ^ 14 * b 2 ^ 14) := by
    unfold aux_sym_246
    field_simp
    ring
  rw [e, h_step_9506, sub_self, mul_zero, zero_div]

theorem le_of_valuation_lem_233 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ} {j k : ℕ}
    (hn : n ≠ 0) (hy : w y = n ^ (j + k)) (hx : w x ≤ c * n ^ j) : w (x / y) * n ^ k ≤ c := by
  rw [map_div₀, hy, pow_add, div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_ne_zero _ hn),
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hx

theorem le_of_valuation_lem_163 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ}
    (hx : w x * n ≤ c) (hy : w y * n ≤ c) : w (x - y) * n ≤ c := by
  rcases le_max_iff.mp (Valuation.map_sub w x y) with h | h
  · exact le_trans (mul_le_mul' h le_rfl) hx
  · exact le_trans (mul_le_mul' h le_rfl) hy

theorem le_of_valuation_derivation_lem_16 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : aux_sym_4 w b ≠ 0) (h0 : b 0 ≠ 0)
    (h1 : w (b 1) = aux_sym_4 w b) (h2 : w (b 2) = aux_sym_4 w b) :
    w (auxDef_6083 D δ (aux_sym_10595 b) - auxDef_6083 D δ b) * aux_sym_4 w b ≤
      w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 := by
  set n := aux_sym_4 w b with h_step_53776
  set T := max (aux_sym_2 D w b) (aux_sym_9735 D w δ b)
  have hb1 : b 1 ≠ 0 := fun h => hn (by rw [← h1, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have h_step_21241 : (8 : F) ≠ 0 := by exact_mod_cast aux_ne_zero_lem_1152 (K := K) (F := F) 8 (by norm_num)
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D b i j) ≤ T * n ^ 2 := fun i j =>
    le_trans (le_of_valuation_derivation_lem_178 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : ∀ k, w (aux_sym_3 D δ b k) ≤ T * n ^ 3 := fun k =>
    le_trans (le_of_valuation_derivation_lem_91 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hH := le_of_valuation_lem_36 hR K w δ hw hap b hE
  have het := le_of_valuation_lem_62 hR K w δ hw hap b hE
  rw [of_derivation_lem_15 D δ b hE h0 hb1 hb2 h_step_21241]
  refine le_of_valuation_lem_163 w ?_ ?_
  · have e1 : w (b 1 ^ 14 * b 2 ^ 14) = n ^ (27 + 1) := by
      rw [map_mul, map_pow, map_pow, h1, h2, ← pow_add]
    have hx : w ((auxDef_11252 δ b ^ 2 - aux_sym_246 b * (b 0 ^ 8 - b 2 ^ 8)) * aux_sym_68 D b 0 3 *
        (aux_sym_68 D b 1 3 * b 1 ^ 7 - aux_sym_68 D b 2 3 * b 2 ^ 7)) ≤ w 2 * T ^ 2 * n ^ 27 := by
      have hd : w (aux_sym_68 D b 1 3 * b 1 ^ 7 - aux_sym_68 D b 2 3 * b 2 ^ 7) ≤ T * n ^ 9 := by
        refine Valuation.map_sub_le _ ?_ ?_
        · rw [map_mul, map_pow, h1, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (aux_sym_7039 1 3) le_rfl
        · rw [map_mul, map_pow, h2, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (aux_sym_7039 2 3) le_rfl
      rw [map_mul, map_mul]
      calc _ ≤ w 2 * n ^ 16 * (T * n ^ 2) * (T * n ^ 9) :=
            mul_le_mul' (mul_le_mul' het (aux_sym_7039 0 3)) hd
        _ = w 2 * T ^ 2 * n ^ 27 := by
          rw [show n ^ 27 = n ^ 16 * n ^ 2 * n ^ 9 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    simpa using le_of_valuation_lem_233 w (k := 1) hn e1 hx
  · have aux_sym_1323 : w (aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3 / b 2 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine le_of_valuation_lem_233 w (j := 5) hn (by rw [map_pow, h2]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 2) (aux_sym_7039 1 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have aux_sym_1492 : w (aux_sym_3 D δ b 1 * aux_sym_68 D b 2 3 / b 1 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine le_of_valuation_lem_233 w (j := 5) hn (by rw [map_pow, h1]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 1) (aux_sym_7039 2 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have q : w (aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3 / b 2 ^ 14 - aux_sym_3 D δ b 1 * aux_sym_68 D b 2 3 / b 1 ^ 14) * n ^ 9
        ≤ T ^ 2 := le_of_valuation_lem_163 w aux_sym_1323 aux_sym_1492
    rw [map_mul, map_mul]
    calc w 2 * w (auxDef_11252 δ b) *
          w (aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3 / b 2 ^ 14 - aux_sym_3 D δ b 1 * aux_sym_68 D b 2 3 / b 1 ^ 14) * n
        ≤ w 2 * n ^ 8 *
          w (aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3 / b 2 ^ 14 - aux_sym_3 D δ b 1 * aux_sym_68 D b 2 3 / b 1 ^ 14) * n :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) le_rfl) le_rfl
      _ = w 2 * (w (aux_sym_3 D δ b 2 * aux_sym_68 D b 1 3 / b 2 ^ 14 - aux_sym_3 D δ b 1 * aux_sym_68 D b 2 3 / b 1 ^ 14) *
          n ^ 9) := by
          rw [show n ^ 9 = n ^ 8 * n by rw [← pow_succ]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w 2 * T ^ 2 := mul_le_mul' le_rfl q

theorem eq_of_derivation_lem_558 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (d : S.Dir) (i : Fin 4)
    (h : S.w d (b i) = aux_sym_4 (S.w d) b) : S.aux_sym_6643 (b i) = aux_sym_4 S.aux_sym_6643 b := by
  refine le_antisymm (le_of_valuation_lem_466 _ b i) (Finset.sup_le fun j _ => ?_)
  by_contra hlt
  have h' := aux_lt_lem_159 S (not_le.mp hlt) d
  rw [h] at h'
  exact absurd (le_of_valuation_lem_466 (S.w d) b j) (not_le.mpr h')

theorem le_of_derivation_lem_82 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (hB : AuxNs203 S a ζ X)
    (hno : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ q)) (h_step_18919 : ¬ ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a ζ q) < 1) :
    max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 2 ≤ X := by
  have h := hB.2.2.1
  rw [aux_sym_5675, dif_neg hno, dif_neg h_step_18919] at h
  rw [show max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 =
    (max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 2) ^ 2 by rw [← pow_mul]] at h
  exact (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).mp h

def valuationDerivationDef {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (u g : F) (n B : Γ) : Prop :=
  (w (c 0) = aux_sym_4 w c → w (aux_decl_519 D δ c - u * g) * n ≤ B) ∧
  (w (c 2) = aux_sym_4 w c → w (auxDef_6083 D δ c - u * g) * n ≤ B) ∧
  (w (c 1) = aux_sym_4 w c → w (auxDef_6083 D δ (aux_sym_10595 c) - u * g) * n ≤ B)

theorem aux_eq_lem_10486 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem aux_eq_lem_4256 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  induction n with
  | zero =>
    have h := aux_eq_lem_10486 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_10486 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem aux_eq_lem_12657 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x / y) = aux_sym_6360 x - aux_sym_6360 y := by
  have h := aux_eq_lem_10486 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  linarith

theorem aux_le_lem_6561 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  by_contra hlt
  have hy : y ≠ 0 := fun h0 => hx (le_antisymm (h0 ▸ h) zero_le')
  exact absurd h (not_le.mpr (aux_lt_lem_1332 hx (not_le.mp hlt) hy))

theorem finset_eq_of_derivation_lem {K F ι : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} [Fintype ι] (S : aux_sym_348 2 K F D) (d : S.Dir) (g : ι → F) (i0 : ι)
    (h0 : g i0 ≠ 0) :
    aux_sym_6360 (Finset.univ.sup fun i => S.w d (g i)) = aux_sym_6360 (Finset.univ.sup fun i => S.aux_sym_6643 (g i)) := by
  have key : ∀ v v' : Valuation F Γ, (∀ x, aux_sym_6360 (v x) = aux_sym_6360 (v' x)) →
      aux_sym_6360 (Finset.univ.sup fun i => v (g i)) ≤ aux_sym_6360 (Finset.univ.sup fun i => v' (g i)) := by
    intro v v' aux_sym_6589
    have : Nonempty ι := ⟨i0⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (g i))
    have hi' : (Finset.univ.sup fun i => v (g i)) = v (g i) := hi
    rw [hi', aux_sym_6589]
    by_cases hgi : g i = 0
    · exfalso
      have h1 : v (g i0) ≤ Finset.univ.sup fun i => v (g i) :=
        Finset.le_sup (f := fun i => v (g i)) (Finset.mem_univ i0)
      rw [hi', hgi, map_zero] at h1
      exact (Valuation.ne_zero_iff v).mpr h0 (le_antisymm h1 zero_le')
    · exact aux_le_lem_6561 ((Valuation.ne_zero_iff v').mpr hgi)
        (Finset.le_sup (f := fun i => v' (g i)) (Finset.mem_univ i))
  exact le_antisymm (key _ _ (S.size d)) (key _ _ fun x => (S.size d x).symm)

theorem aux_eq_lem_14138 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ i, u i = 1 ∨ u i = ζ) ∧
      aux_sym_78 a ζ q = fun i => u i * a (σ i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![2, 3, 0, 1], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![0, 2, 1, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![1, 3, 0, 2], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![0, 3, 2, 1], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![2, 1, 0, 3], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩

theorem eq_of_derivation_lem_665 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (σ : Fin 4 → Fin 4) (u : Fin 4 → F) (hu : ∀ i, D (u i) = 0)
    (i j : Fin 4) :
    aux_sym_68 D (fun k => u k * a (σ k)) i j = u i * u j * aux_sym_68 D a (σ i) (σ j) := by
  simp only [aux_sym_68, Derivation.leibniz, hu, smul_eq_mul]
  ring

theorem alg_hom_le_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (q : Fin 3 × Bool) :
    aux_sym_2 D v (aux_sym_78 a (algebraMap K F z) q) ≤ aux_sym_2 D v a := by
  have aux_sym_6589 : v (algebraMap K F z) = 1 := eq_of_valuation_lem_444 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, u, hu, hc⟩ := aux_eq_lem_14138 a (algebraMap K F z) q
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp
  have hvu : ∀ i, v (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp [aux_sym_6589]
  unfold aux_sym_2
  rw [eq_of_valuation_lem_272 v a aux_sym_6589 q, div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul' (Finset.sup_le fun p _ => ?_) le_rfl
  rw [hc, eq_of_derivation_lem_665 D a σ u hD p.1 p.2, map_mul, map_mul, hvu, hvu, one_mul, one_mul]
  exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (aux_sym_68 D a p.1 p.2))
    (Finset.mem_univ (σ p.1, σ p.2))

theorem of_derivation_alg_hom_lem_3 (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hno : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_18919 : ¬ ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (d : S.Dir) (q : Fin 3 × Bool)
    (hx : aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) =
      aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (h_step_47722 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.w d 2 * (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) *
        aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2) : False := by
  obtain ⟨h_step_26379, hdir⟩ := hT K F D S a z 1 hz hs
  obtain ⟨h_step_55943, hlg, -⟩ := hdir d
  have hx0 : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
      max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 := by
    unfold aux_sym_5675; rw [dif_neg hno, dif_neg h_step_18919]
  have h_step_9666 : max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ≠ 0 := by
    intro h0; apply h_step_26379; rw [hx0, h0]; simp
  have aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) ≠ 0 := hx ▸ h_step_55943
  have hem : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) ≤ 1 := by
    unfold aux_sym
    by_cases hN : aux_sym_4 (S.w d) (aux_sym_78 a (algebraMap K F z) q) = 0
    · rw [hN, div_zero]; exact zero_le'
    · rw [div_le_iff₀ (zero_lt_iff.mpr hN), one_mul]
      exact max_le (le_of_valuation_lem_466 _ _ 0) (le_of_valuation_lem_466 _ _ 1)
  have hep := alg_hom_le_of_valuation_derivation_lem D (S.w d) a z hz q
  have hR : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.w d 2 * aux_sym_2 D (S.w d) a ^ 2) ^ 2 := by
    refine le_trans h_step_47722 ?_
    have h1 : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q)
        ≤ aux_sym_2 D (S.w d) a := by
      calc _ ≤ 1 * aux_sym_2 D (S.w d) a := mul_le_mul' hem hep
        _ = _ := one_mul _
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' h1 2)) 2
  have h_step_52994 : (S.w d 2 * aux_sym_2 D (S.w d) a ^ 2) ^ 2 ≠ 0 :=
    fun h0 => aux_sym_5944 (le_antisymm (h0 ▸ hR) zero_le')
  have h_step_30415 : S.w d 2 ≠ 0 := by intro h0; apply h_step_52994; simp [h0]
  have h_step_54753 : aux_sym_2 D (S.w d) a ≠ 0 := by intro h0; apply h_step_52994; simp [h0]
  have l1 := aux_le_lem_6561 aux_sym_5944 hR
  rw [← hx, hlg, hx0, aux_eq_lem_4256 h_step_9666,
    aux_eq_lem_4256 (mul_ne_zero h_step_30415 (pow_ne_zero _ h_step_54753)),
    aux_eq_lem_10486 h_step_30415 (pow_ne_zero _ h_step_54753), aux_eq_lem_4256 h_step_54753] at l1
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast aux_ne_zero_lem_1152 (K := K) (F := F) 2 (by norm_num)
  have hw0 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_step_3834 : aux_sym_9748 (1 : Γ) = 0 := by simpa using S.aux_sym_4058 1
  have aux_sym_4595 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_45958 : aux_sym_6360 (S.aux_sym_6643 2) < aux_sym_6360 1 :=
    aux_lt_lem_586 hw0 one_ne_zero (by rw [S.aux_sym_4058, h_step_3834]) aux_sym_4595
  have aux_sym_2961 : aux_sym_6360 (1 : Γ) = 0 := by
    have h := aux_eq_lem_10486 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h; linarith
  have hN : ∀ v : Valuation F Γ, aux_sym_4 v a ≠ 0 := fun v h0 => by
    have h1 := le_of_valuation_lem_466 v a 0
    rw [h0] at h1
    exact (Valuation.ne_zero_iff v).mpr (hs.ne 0) (le_antisymm h1 zero_le')
  have hP : ∀ v : Valuation F Γ,
      (Finset.univ.sup fun p : Fin 4 × Fin 4 => v (aux_sym_68 D a p.1 p.2)) ≠ 0 := fun v =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      (hs.aux_sym_8187 0 1 (by decide))))
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (aux_sym_68 D a p.1 p.2)) (Finset.mem_univ (0, 1))))
  have h_step_44458 : aux_sym_6360 (aux_sym_2 D (S.w d) a) = aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 a) := by
    unfold aux_sym_2
    rw [aux_eq_lem_12657 (hP _) (pow_ne_zero _ (hN _)),
      aux_eq_lem_12657 (hP _) (pow_ne_zero _ (hN _)),
      aux_eq_lem_4256 (hN _), aux_eq_lem_4256 (hN _),
      finset_eq_of_derivation_lem S d (fun p : Fin 4 × Fin 4 => aux_sym_68 D a p.1 p.2) (0, 1)
        (hs.aux_sym_8187 0 1 (by decide))]
    unfold aux_sym_4
    rw [finset_eq_of_derivation_lem S d a 0 (hs.ne 0)]
  have h_step_20981 : aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 a) ≤ aux_sym_6360 (max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a)) :=
    aux_le_lem_6561 (div_ne_zero (hP _) (pow_ne_zero _ (hN _))) (le_max_left _ _)
  rw [S.size d 2] at l1
  push_cast at l1
  linarith

theorem alg_hom_eq_of_derivation_lem_32 (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hno : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_18919 : ¬ ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (d : S.Dir) :
    ∃ q, aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) = finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) := by
  have h_step_18011 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  unfold aux_sym_261
  by_cases h : ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)
  · rw [dif_pos h]
    have hx : aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) =
        aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) h.choose) := by
      unfold aux_sym_5675; rw [dif_pos h]
    unfold auxDef_5415
    split_ifs with h_step_47722
    · exact (of_derivation_alg_hom_lem_3 hT K F D S a z hz hs hno h_step_18919 d h.choose hx h_step_47722).elim
    · exact ⟨h.choose, rfl⟩
  · rw [dif_neg h]
    split_ifs with h2
    · exact ⟨h2.choose, rfl⟩
    · exact ⟨(0, false), by simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩

theorem eq_of_valuation_lem_52 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ aux_sym w c < 1) : max (w (c 0)) (w (c 1)) = aux_sym_4 w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ aux_sym_4 w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  refine le_antisymm hle (not_lt.mp fun hlt => h ?_)
  have hN : 0 < aux_sym_4 w c := lt_of_le_of_lt zero_le' hlt
  unfold aux_sym
  exact (div_lt_iff₀ hN).mpr (by simpa using hlt)

theorem eq_of_valuation_alg_hom_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (z : K) (hz : z ^ 8 = -1)
    (h_step_18919 : ¬ ∃ q, aux_sym w (aux_sym_78 a (algebraMap K F z) q) < 1) (i j : Fin 4) (hij : i ≠ j) :
    max (w (a i)) (w (a j)) = aux_sym_4 w a := by
  have hζ : w (algebraMap K F z) = 1 := eq_of_valuation_lem_444 w (by rw [← map_pow, hz, map_neg, map_one])
  have P : ∀ q, max (w (aux_sym_78 a (algebraMap K F z) q 0)) (w (aux_sym_78 a (algebraMap K F z) q 1)) =
      aux_sym_4 w a := fun q => by
    rw [← eq_of_valuation_lem_272 w a hζ q]
    exact eq_of_valuation_lem_52 w _ fun h => h_step_18919 ⟨q, h⟩
  have h_step_25501 := P (0, false)
  have h_step_30367 := P (0, true)
  have h_step_23201 := P (1, false)
  have h_step_20701 := P (1, true)
  have h_step_17745 := P (2, false)
  have h_step_30204 := P (2, true)
  simp only [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, map_mul, hζ, one_mul, Bool.false_eq_true, ite_true, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three] at h_step_25501 h_step_30367 h_step_23201 h_step_20701 h_step_17745 h_step_30204
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first | assumption | rwa [max_comm]

theorem le_of_valuation_lem_98 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact Valuation.map_add_le _ ih (by rw [map_one])

theorem le_of_valuation_lem_106 {F : Type} [Field F] (w : Valuation F Γ) {a x c : F} (ha : w a ≤ 1)
    (hx : w x ≤ 1) (hc : w c ≤ 1) : w (a * x + c) ≤ 1 :=
  Valuation.map_add_le _ (by rw [map_mul]; exact mul_le_one' ha hx) hc

theorem lt_of_valuation_lem_20 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 : w ζ = 1 := eq_of_valuation_lem_444 w hζ
  have hx : w (ζ - 1) ≤ 1 := Valuation.map_sub_le _ h1.le (by rw [map_one])
  have hn : ∀ n : ℕ, w ((OfNat.ofNat n : ℕ) : F) ≤ 1 := fun n => le_of_valuation_lem_98 w _
  have aux_sym_10046 : w (4 : F) ≤ 1 := by simpa using hn 4
  have h_step_53357 : w (14 : F) ≤ 1 := by simpa using hn 14
  have h_step_53258 : w (28 : F) ≤ 1 := by simpa using hn 28
  have h_step_44531 : w (35 : F) ≤ 1 := by simpa using hn 35
  have c1 : w (1 : F) ≤ 1 := by rw [map_one]
  set x := ζ - 1 with hxd
  have hP : w (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) ≤ 1 :=
    le_of_valuation_lem_106 w (le_of_valuation_lem_106 w (le_of_valuation_lem_106 w (le_of_valuation_lem_106 w
      (le_of_valuation_lem_106 w (le_of_valuation_lem_106 w (le_of_valuation_lem_106 w aux_sym_10046 hx h_step_53357) hx h_step_53258) hx h_step_44531)
      hx h_step_53258) hx h_step_53357) hx aux_sym_10046) hx c1
  have e : x ^ 8 =
      -2 * (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) := by
    rw [hxd]; linear_combination hζ
  have h_step_21241 : w x ^ 8 < 1 := by
    rw [← map_pow, e, map_mul, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hw
  by_contra hc
  exact absurd h_step_21241 (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem le_of_valuation_lem_136 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : w (δ (-2) + 2) ≤ w 2 * w 2 := by
  have aux_sym_1264 := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at aux_sym_1264 hmul hpr
  have h0 : δ 0 = 0 := by
    have h := hmul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have aux_sym_1538 : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rw [one_mul, show δ 1 - 1 * δ 1 - 1 * δ 1 = -δ 1 by ring, Valuation.map_neg, map_one,
      mul_one, mul_one] at h
    exact h
  have hdm : w (δ (-1)) ≤ w 2 := by
    have h := aux_sym_1264 1 (-1)
    rw [show (1 : F) + -1 = 0 by ring, h0, Valuation.map_neg, map_one, max_self, mul_one] at h
    rw [show δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 by ring]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h) aux_sym_1538
  have h3 := hmul (-1) 2
  rw [show (-1 : F) * 2 = -2 by ring, Valuation.map_neg, map_one, one_mul] at h3
  rw [show δ (-2) + 2 = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) by ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ h3 hpr) ?_
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left hdm zero_le'

theorem alg_hom_le_of_valuation_lem_10 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (z : K)
    (hz : z ^ 8 = -1) : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2 := by
  set ζ := algebraMap K F z with h_step_2941
  have hζ : ζ ^ 8 = -1 := by rw [h_step_2941, ← map_pow, hz, map_neg, map_one]
  have h1 : w ζ = 1 := eq_of_valuation_lem_444 w hζ
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast aux_ne_zero_lem_1152 (K := K) (F := F) 2 (by norm_num)
  have h_step_51817 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have h_step_2433 := (hR K F w δ hw hap).2 ζ (lt_of_valuation_lem_20 w hw hζ)
  rw [show ζ ^ 8 - 1 = -2 by rw [hζ]; ring] at h_step_2433
  have hsq : w (ζ ^ 2 - 1) ≤ 1 :=
    Valuation.map_sub_le _ (by rw [map_pow, h1, one_pow]) (by rw [map_one])
  have hrhs : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_right' hsq
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
    · rw [Valuation.map_neg]
  have hE := h_step_2433.trans hrhs
  have h_step_6520 : w (δ (-2) / 2 + 1) ≤ w 2 := by
    have e : w (δ (-2) / 2 + 1) = w (δ (-2) + 2) / w 2 := by
      rw [← map_div₀]; congr 1; field_simp
    rw [e, div_le_iff₀ (zero_lt_iff.mpr h_step_51817)]
    exact le_of_valuation_lem_136 w δ hap
  have hmid : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    rw [show 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) by ring]
    exact Valuation.map_sub_le _ h_step_6520 hE
  rw [show 4 * δ ζ - ζ ^ 5 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) by
      linear_combination (4 * δ ζ) * hζ,
    map_mul, Valuation.map_neg, h1, one_mul]
  exact hmid

theorem alg_hom_eq_of_derivation_lem_29 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

def auxDef_6584 {F : Type} [Field F] (δ : F → F) (ζ x : F) : F :=
  δ (ζ * x) - ζ * δ x - x * δ ζ

theorem le_of_valuation_lem_81 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (ζ : F) (aux_sym_6589 : w ζ = 1) (x : F) :
    w (auxDef_6584 δ ζ x) ≤ w 2 * w x := by
  have h := hap.mul ζ x
  simp only [Nat.cast_ofNat, aux_sym_6589, one_mul] at h
  exact h

def derivationDef_79 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  -(4 * ζ * (auxDef_6584 δ ζ (b 3) * aux_sym_68 D b 1 2 + auxDef_6584 δ ζ (b 1) * aux_sym_68 D b 2 3))

def derivationDef_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  4 * ζ * (auxDef_6584 δ ζ (b 1) * aux_sym_68 D b 0 3 - auxDef_6584 δ ζ (b 3) * aux_sym_68 D b 0 1)

theorem eq_of_derivation_lem_567 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_425 ζ 2 b) 0 = -(ζ ^ 2 * aux_sym_3 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * aux_sym_68 D b 1 3) +
      derivationDef_79 D δ ζ b := by
  simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, aux_sym_68,
    derivationDef_79, auxDef_6584, aux_sym_425]
  simp [Fin.succAbove, hD]
  ring

theorem eq_of_derivation_lem_364 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_425 ζ 2 b) 2 = -(ζ ^ 2 * aux_sym_3 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * aux_sym_68 D b 1 3) +
      derivationDef_13 D δ ζ b := by
  simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, aux_sym_68,
    derivationDef_13, auxDef_6584, aux_sym_425]
  simp [Fin.succAbove, Fin.lt_def, hD]
  ring

theorem of_derivation_lem_75 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (h0 : b 0 ≠ 0) :
    aux_decl_519 D δ (aux_sym_425 ζ 2 b) - ζ ^ 4 * aux_decl_519 D δ b =
      (b 2 * aux_sym_68 D b 1 3 * (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * aux_sym_3 D δ b 0 - 2 * aux_sym_3 D δ b 0 +
          ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * aux_sym_68 D b 1 3) +
          2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * aux_sym_68 D b 1 3) - 2 * ζ ^ 4 * (b 1 * aux_sym_68 D b 2 3)) +
        2 * (-(ζ ^ 2 * aux_sym_3 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * aux_sym_68 D b 1 3)) *
          derivationDef_79 D δ ζ b + derivationDef_79 D δ ζ b ^ 2) / b 0 ^ 7 := by
  have hM := eq_of_derivation_lem_567 D δ ζ hD b
  have hc : aux_decl_519 D δ (aux_sym_425 ζ 2 b) * b 0 ^ 7 = aux_sym_3 D δ (aux_sym_425 ζ 2 b) 0 ^ 2 +
      ζ ^ 4 * b 2 * b 3 * aux_sym_68 D b 1 3 * aux_sym_68 D b 1 2 := by
    have e : aux_decl_519 D δ (aux_sym_425 ζ 2 b) = (aux_sym_3 D δ (aux_sym_425 ζ 2 b) 0 ^ 2 +
        ζ ^ 4 * b 2 * b 3 * aux_sym_68 D b 1 3 * aux_sym_68 D b 1 2) / b 0 ^ 7 := by
      unfold aux_decl_519
      congr 1
      simp [aux_sym_425, aux_sym_68, hD]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hb : aux_decl_519 D δ b * b 0 ^ 7 = aux_sym_3 D δ b 0 ^ 2 + b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h0)]
  unfold derivationDef_79 aux_sym_68 at *
  linear_combination hc - ζ ^ 4 * hb + (b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) + 2 * aux_sym_3 D δ b 0)) * hζ

theorem of_derivation_lem_170 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h2 : b 2 ≠ 0) :
    auxDef_6083 D δ (aux_sym_425 ζ 2 b) - ζ ^ 4 * auxDef_6083 D δ b =
      (aux_sym_68 D b 1 3 * (2 * aux_sym_3 D δ b 2 * b 0 ^ 8 -
               2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * aux_sym_3 D δ b 2 * b 0 ^ 8 +
               (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * aux_sym_68 D b 1 3) +
               2 * ζ ^ 4 * (aux_sym_68 D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
               2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1)) +
        b 0 ^ 7 * (2 * (-(ζ ^ 2 * aux_sym_3 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * aux_sym_68 D b 1 3)) *
          derivationDef_13 D δ ζ b + derivationDef_13 D δ ζ b ^ 2)) / b 2 ^ 14 := by
  have hM := eq_of_derivation_lem_364 D δ ζ hD b
  have hc : auxDef_6083 D δ (aux_sym_425 ζ 2 b) * b 2 ^ 14 = b 0 ^ 7 * aux_sym_3 D δ (aux_sym_425 ζ 2 b) 2 ^ 2 +
      ζ ^ 2 * aux_sym_68 D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * aux_sym_68 D b 0 3) +
        (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * aux_sym_68 D b 3 1)) := by
    have e : auxDef_6083 D δ (aux_sym_425 ζ 2 b) = (b 0 ^ 7 * aux_sym_3 D δ (aux_sym_425 ζ 2 b) 2 ^ 2 +
        ζ ^ 2 * aux_sym_68 D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * aux_sym_68 D b 0 3) +
          (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * aux_sym_68 D b 3 1))) / b 2 ^ 14 := by
      unfold auxDef_6083
      congr 1
      simp [aux_sym_425, aux_sym_68, hD, aux_sym_246]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h2)
  have hb : auxDef_6083 D δ b * b 2 ^ 14 = b 0 ^ 7 * aux_sym_3 D δ b 2 ^ 2 +
      aux_sym_68 D b 1 3 * (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1 + aux_sym_246 b * b 0 * aux_sym_68 D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h2)]
  unfold derivationDef_13 aux_sym_68 aux_sym_246 at *
  linear_combination hc - ζ ^ 4 * hb + (b 0 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 0 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)) - 2 * b 0 ^ 7 * aux_sym_3 D δ b 2 -
      ζ ^ 4 * b 3 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)))) * hζ -
    (b 0 * ζ ^ 4 * (b 1 * D (b 3) - b 3 * D (b 1)) ^ 2) * hE

theorem le_of_valuation_lem_228 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {p q : Γ}
    (hx : w x ≤ p) (hy : w y ≤ q) : w (x * y) ≤ p * q := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem le_of_valuation_lem_392 {F : Type} [Field F] (w : Valuation F Γ) {N d : F} {n c : Γ} {k : ℕ}
    (hn : n ≠ 0) (hd : w d = n ^ (k + 1)) (hN : w N ≤ c * n ^ k) : w (N / d) * n ≤ c := by
  rw [map_div₀, hd, pow_succ, div_mul_eq_mul_div, mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hN

theorem le_of_valuation_derivation_lem_313 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : aux_sym_4 w b ≠ 0) :
    (∀ k : ℕ, w (ζ ^ k) = 1) ∧ w ζ = 1 ∧ w (4 * δ ζ - ζ ^ 5) ≤ 1 ∧
      w ((4 * δ ζ - ζ ^ 5) ^ 2) ≤ w 2 ∧ w (4 * δ ζ) ≤ 1 ∧ w (4 : F) ≤ 1 ∧
      (∀ i j, w (aux_sym_68 D b i j) ≤ max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) * aux_sym_4 w b ^ 2) ∧
      (∀ k, w (aux_sym_3 D δ b k) ≤ max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) * aux_sym_4 w b ^ 3) ∧
      (∀ i j k, w (b i * aux_sym_68 D b j k) ≤ max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) * aux_sym_4 w b ^ 3) ∧
      ∀ i j k, w (auxDef_6584 δ ζ (b i) * aux_sym_68 D b j k) ≤
        w 2 * (max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) * aux_sym_4 w b ^ 3) := by
  have aux_sym_6589 : w ζ = 1 := eq_of_valuation_lem_444 w hζ
  have hz : ∀ k : ℕ, w (ζ ^ k) = 1 := fun k => by rw [map_pow, aux_sym_6589, one_pow]
  have h1 : w 2 ≤ 1 := hw.le
  have hs1 : w (4 * δ ζ - ζ ^ 5) ≤ 1 := hk.trans h1
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D b i j) ≤ max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) * aux_sym_4 w b ^ 2 := fun i j =>
    (le_of_valuation_derivation_lem_178 D w b hn i j).trans (mul_le_mul' (le_max_left _ _) le_rfl)
  refine ⟨hz, aux_sym_6589, hs1, ?_, ?_, ?_, aux_sym_7039, fun k =>
    (le_of_valuation_derivation_lem_91 D w δ b hn k).trans (mul_le_mul' (le_max_right _ _) le_rfl), ?_, ?_⟩
  · rw [map_pow, sq]
    exact (mul_le_mul' hk hs1).trans (le_of_eq (mul_one _))
  · have e : 4 * δ ζ = (4 * δ ζ - ζ ^ 5) + ζ ^ 5 := by ring
    rw [e]; exact Valuation.map_add_le _ hs1 (hz 5).le
  · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h1 h1
  · intro i j k
    refine (le_of_valuation_lem_228 w (le_of_valuation_lem_466 w b i) (aux_sym_7039 j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
  · intro i j k
    refine (le_of_valuation_lem_228 w ((le_of_valuation_lem_81 w δ hap ζ aux_sym_6589 (b i)).trans
      (mul_le_mul' le_rfl (le_of_valuation_lem_466 w b i))) (aux_sym_7039 j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem le_of_valuation_derivation_lem_311 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hn : aux_sym_4 w b ≠ 0) (h0 : w (b 0) = aux_sym_4 w b) :
    w (aux_decl_519 D δ (aux_sym_425 ζ 2 b) - ζ ^ 4 * aux_decl_519 D δ b) * aux_sym_4 w b ≤
      w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 := by
  have aux_sym_989 : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  obtain ⟨hz, aux_sym_6589, hs1, aux_sym_4074, h4, h_step_16828, -, hmi, aux_sym_6233, hE⟩ :=
    le_of_valuation_derivation_lem_313 D w δ hw hap ζ hζ hk b hn
  rw [of_derivation_lem_75 D δ ζ hζ hD b aux_sym_989]
  set n := aux_sym_4 w b
  set T := max (aux_sym_2 D w b) (aux_sym_9735 D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (derivationDef_79 D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold derivationDef_79
    rw [Valuation.map_neg]
    exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w h_step_16828 aux_sym_6589.le)
      (Valuation.map_add_le _ (hE 3 1 2) (hE 1 2 3))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * aux_sym_3 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * aux_sym_68 D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (le_of_valuation_lem_228 w (hz 2).le (hmi 0)).trans (le_of_eq (one_mul _))
    · exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w aux_sym_6589.le h4) (aux_sym_6233 2 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have hQ : w (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * aux_sym_3 D δ b 0 - 2 * aux_sym_3 D δ b 0 +
      ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * aux_sym_68 D b 1 3) +
      2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * aux_sym_68 D b 1 3) - 2 * ζ ^ 4 * (b 1 * aux_sym_68 D b 2 3)) ≤
      w 2 * (T * n ^ 3) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w le_rfl (hz 3).le) hs1)
        (hmi 0)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact le_of_valuation_lem_228 w le_rfl (hmi 0)
    · exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w (hz 2).le aux_sym_4074) (aux_sym_6233 2 1 3)).trans
        (le_of_eq (by rw [one_mul]))
    · exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w le_rfl (hz 7).le) hs1)
        (aux_sym_6233 2 1 3)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w le_rfl (hz 4).le) (aux_sym_6233 1 2 3)).trans
        (le_of_eq (by rw [mul_one]))
  refine le_of_valuation_lem_392 w (k := 6) hn (by rw [map_pow, h0]) ?_
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · exact (le_of_valuation_lem_228 w (aux_sym_6233 2 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
          le_of_valuation_lem_228 w (le_of_valuation_lem_228 w le_rfl hG) hR
      _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  · rw [map_pow]
    calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
      _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
          rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem le_of_valuation_derivation_lem_176 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (h_step_53876 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : aux_sym_4 w b ≠ 0)
    (h2 : w (b 2) = aux_sym_4 w b) :
    w (auxDef_6083 D δ (aux_sym_425 ζ 2 b) - ζ ^ 4 * auxDef_6083 D δ b) * aux_sym_4 w b ≤
      w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 := by
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  obtain ⟨hz, aux_sym_6589, hs1, aux_sym_4074, h4, h_step_16828, aux_sym_7039, hmi, aux_sym_6233, hE⟩ :=
    le_of_valuation_derivation_lem_313 D w δ hw hap ζ hζ hk b hn
  rw [of_derivation_lem_170 D δ ζ hζ hD b h_step_53876 hb2]
  have h_step_38512 := le_of_valuation_lem_266 w b
  have hle := le_of_valuation_lem_466 w b
  set n := aux_sym_4 w b
  set T := max (aux_sym_2 D w b) (aux_sym_9735 D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (derivationDef_13 D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold derivationDef_13
    exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w h_step_16828 aux_sym_6589.le)
      (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * aux_sym_3 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * aux_sym_68 D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (le_of_valuation_lem_228 w (hz 2).le (hmi 2)).trans (le_of_eq (one_mul _))
    · exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w aux_sym_6589.le h4) (aux_sym_6233 0 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have h_step_54421 : w (2 * (-(ζ ^ 2 * aux_sym_3 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * aux_sym_68 D b 1 3)) *
      derivationDef_13 D δ ζ b + derivationDef_13 D δ ζ b ^ 2) ≤ w 2 * T ^ 2 * n ^ 6 := by
    refine Valuation.map_add_le _ ?_ ?_
    · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
            le_of_valuation_lem_228 w (le_of_valuation_lem_228 w le_rfl hG) hR
        _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    · rw [map_pow]
      calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
        _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
            rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h_step_53984 : w (b 3 ^ 8 - b 2 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (h_step_38512 3 8) (h_step_38512 2 8)
  have hQ : w (2 * aux_sym_3 D δ b 2 * b 0 ^ 8 -
      2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * aux_sym_3 D δ b 2 * b 0 ^ 8 +
      (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * aux_sym_68 D b 1 3) +
      2 * ζ ^ 4 * (aux_sym_68 D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
      2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1)) ≤ w 2 * (T * n ^ 11) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w le_rfl (hmi 2)) (h_step_38512 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w
        (le_of_valuation_lem_228 w le_rfl (hz 3).le) hs1) (hmi 2)) (h_step_38512 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · have hf : w (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) ≤ w 2 :=
        Valuation.map_add_le _ ((le_of_valuation_lem_228 w (hz 2).le aux_sym_4074).trans (le_of_eq (one_mul _)))
          ((le_of_valuation_lem_228 w (le_of_valuation_lem_228 w le_rfl (hz 7).le) hs1).trans
            (le_of_eq (by rw [mul_one, mul_one])))
      exact (le_of_valuation_lem_228 w hf (le_of_valuation_lem_228 w (h_step_38512 0 9) (aux_sym_7039 1 3))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w le_rfl (hz 4).le) (le_of_valuation_lem_228 w
        (le_of_valuation_lem_228 w (aux_sym_7039 1 3) (hle 0)) h_step_53984)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · exact (le_of_valuation_lem_228 w (le_of_valuation_lem_228 w le_rfl (hz 4).le) (le_of_valuation_lem_228 w
        (le_of_valuation_lem_228 w (h_step_38512 2 8) (hle 3)) (aux_sym_7039 0 1))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
  refine le_of_valuation_lem_392 w (k := 13) hn (by rw [map_pow, h2]) ?_
  refine Valuation.map_add_le _ ?_ ?_
  · exact (le_of_valuation_lem_228 w (aux_sym_7039 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · exact (le_of_valuation_lem_228 w (h_step_38512 0 7) h_step_54421).trans (le_of_eq (by
      rw [mul_comm (n ^ 7), mul_assoc (w 2 * T ^ 2), ← pow_add]))

theorem alg_hom_le_of_valuation_derivation_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : aux_sym_4 w b ≠ 0) :
    (w (b 0) = aux_sym_4 w b → w (aux_decl_519 D δ (aux_sym_425 (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * aux_decl_519 D δ b) * aux_sym_4 w b ≤
      w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = aux_sym_4 w b →
      w (auxDef_6083 D δ (aux_sym_425 (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * auxDef_6083 D δ b) * aux_sym_4 w b ≤
        w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  exact ⟨fun h0 => le_of_valuation_derivation_lem_311 D w δ hw hap _ hζ (alg_hom_eq_of_derivation_lem_29 D z) hk b hn h0,
    fun hE h2 => le_of_valuation_derivation_lem_176 D w δ hw hap _ hζ (alg_hom_eq_of_derivation_lem_29 D z) hk b hE hn h2⟩

theorem alg_hom_eq_of_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem alg_hom_of_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    aux_sym_3 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 0 =
      -algebraMap K F z * aux_sym_3 D δ b 0 +
        algebraMap K F z ^ 5 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) +
        (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
            b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)) := by
  simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem alg_hom_of_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    aux_sym_3 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 2 =
      -algebraMap K F z *
          (aux_sym_3 D δ b 2 + algebraMap K F z ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
            b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) := by
  simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem aux_lem_23759 {F : Type} [Field F] (z aux_sym_8407 aux_sym_6691 aux_sym_5404 d1 d2 d3 m0 eps e : F)
    (hz : z ^ 8 = -1) :
    (-z * m0 + z ^ 5 * aux_sym_6691 * (aux_sym_8407 * d3 - aux_sym_5404 * d1) + (aux_sym_6691 * eps + 4 * e) * (aux_sym_8407 * d3 - aux_sym_5404 * d1)) ^ 2
    + aux_sym_5404 * (z * aux_sym_6691) * (aux_sym_5404 * d1 - aux_sym_8407 * d3) * (z * aux_sym_6691 * d1 - aux_sym_8407 * (z * d2)) =
      z ^ 7 * (z ^ 11 * (
        m0 ^ 2 + aux_sym_8407 * aux_sym_6691 * (aux_sym_8407 * d3 - aux_sym_5404 * d1) * (aux_sym_6691 * d3 - aux_sym_5404 * d2)) +
        2 * (z ^ 11 * (-(z ^ 4 * aux_sym_6691 * (aux_sym_8407 * d3 - aux_sym_5404 * d1) * m0) - aux_sym_8407 * aux_sym_6691 * (aux_sym_8407 * d3 -
        aux_sym_5404 * d1) * (aux_sym_6691 * d3 - aux_sym_5404 * d2))) - z * (((aux_sym_6691 * eps + 4 * e) * (aux_sym_8407 * d3 -
        aux_sym_5404 * d1)) * (2 * (-z * m0 + z ^ 5 * aux_sym_6691 * (aux_sym_8407 * d3 - aux_sym_5404 * d1)) + (aux_sym_6691 * eps +
        4 * e) * (aux_sym_8407 * d3 - aux_sym_5404 * d1)))) := by
  linear_combination (
    aux_sym_8407 ^ 2*aux_sym_6691 ^ 2*d3 ^ 2*eps ^ 2 + 2*aux_sym_8407 ^ 2*aux_sym_6691 ^ 2*d3 ^ 2*eps*z ^ 5 +
    aux_sym_8407 ^ 2*aux_sym_6691 ^ 2*d3 ^ 2*z ^ 10 - aux_sym_8407 ^ 2*aux_sym_6691*aux_sym_5404*d2*d3*z ^ 10 + aux_sym_8407 ^ 2*aux_sym_6691*aux_sym_5404*d2*d3*z ^ 2 +
    8*aux_sym_8407 ^ 2*aux_sym_6691*d3 ^ 2*e*eps + 8*aux_sym_8407 ^ 2*aux_sym_6691*d3 ^ 2*e*z ^ 5 + 16*aux_sym_8407 ^ 2*d3 ^ 2*e ^ 2 -
    2*aux_sym_8407*aux_sym_6691 ^ 2*aux_sym_5404*d1*d3*eps ^ 2 - 4*aux_sym_8407*aux_sym_6691 ^ 2*aux_sym_5404*d1*d3*eps*z ^ 5 - aux_sym_8407*aux_sym_6691 ^ 2*aux_sym_5404*d1*d3*z ^ 10 -
    aux_sym_8407*aux_sym_6691 ^ 2*aux_sym_5404*d1*d3*z ^ 2 + aux_sym_8407*aux_sym_6691*aux_sym_5404 ^ 2*d1*d2*z ^ 10 - aux_sym_8407*aux_sym_6691*aux_sym_5404 ^ 2*d1*d2*z ^ 2 -
    16*aux_sym_8407*aux_sym_6691*aux_sym_5404*d1*d3*e*eps - 16*aux_sym_8407*aux_sym_6691*aux_sym_5404*d1*d3*e*z ^ 5 - 2*aux_sym_8407*aux_sym_6691*d3*eps*m0*z +
    2*aux_sym_8407*aux_sym_6691*d3*m0*z ^ 14 - 2*aux_sym_8407*aux_sym_6691*d3*m0*z ^ 6 - 32*aux_sym_8407*aux_sym_5404*d1*d3*e ^ 2 - 8*aux_sym_8407*d3*e*m0*z +
    aux_sym_6691 ^ 2*aux_sym_5404 ^ 2*d1 ^ 2*eps ^ 2 + 2*aux_sym_6691 ^ 2*aux_sym_5404 ^ 2*d1 ^ 2*eps*z ^ 5 + aux_sym_6691 ^ 2*aux_sym_5404 ^ 2*d1 ^ 2*z ^ 2
    + 8*aux_sym_6691*aux_sym_5404 ^ 2*d1 ^ 2*e*eps + 8*aux_sym_6691*aux_sym_5404 ^ 2*d1 ^ 2*e*z ^ 5 + 2*aux_sym_6691*aux_sym_5404*d1*eps*m0*z -
    2*aux_sym_6691*aux_sym_5404*d1*m0*z ^ 14 + 2*aux_sym_6691*aux_sym_5404*d1*m0*z ^ 6 + 16*aux_sym_5404 ^ 2*d1 ^ 2*e ^ 2 + 8*aux_sym_5404*d1*e*m0*z -
    m0 ^ 2*z ^ 10 + m0 ^ 2*z ^ 2) * hz

theorem aux_lem_15524 {F : Type} [Field F] (z aux_sym_3389 aux_sym_8407 aux_sym_6691 aux_sym_5404 d0 d1 d3 aux_sym_1112 eps e : F)
    (hz : z ^ 8 = -1) (hE : aux_sym_3389 ^ 8 + aux_sym_5404 ^ 8 = aux_sym_8407 ^ 8 + aux_sym_6691 ^ 8) :
    (z * aux_sym_3389) ^ 7 * (-z * (aux_sym_1112 + z ^ 4 * aux_sym_3389 * (aux_sym_8407 * d3 - aux_sym_5404 * d1)) + -((aux_sym_3389 * eps +
    4 * e) * (aux_sym_8407 * d3 - aux_sym_5404 * d1))) ^ 2 + (aux_sym_5404 * d1 - aux_sym_8407 * d3) * ((z * aux_sym_6691) ^ 8 * aux_sym_8407 * (z * aux_sym_3389 * d3
    - aux_sym_5404 * (z * d0)) + ((z * aux_sym_3389) ^ 8 - aux_sym_5404 ^ 8) * (z * aux_sym_3389) * (aux_sym_5404 * d1 - aux_sym_8407 * d3)) =
      z ^ 14 * (z ^ 11 * (
        aux_sym_3389 ^ 7 * aux_sym_1112 ^ 2 + (aux_sym_8407 * d3 - aux_sym_5404 * d1) * (aux_sym_6691 ^ 8 * aux_sym_5404 * (aux_sym_3389 * d1 - aux_sym_8407 * d0) + (aux_sym_3389 ^ 8 -
        aux_sym_8407 ^ 8) * aux_sym_3389 * (aux_sym_8407 * d3 - aux_sym_5404 * d1))) +
        2 * (z ^ 11 * (z ^ 4 * aux_sym_3389 ^ 8 * (aux_sym_8407 * d3 - aux_sym_5404 * d1) * aux_sym_1112 - (aux_sym_3389 ^ 8 -
        aux_sym_8407 ^ 8) * aux_sym_3389 * (aux_sym_8407 * d3 - aux_sym_5404 * d1) ^ 2 - aux_sym_6691 ^ 8 * aux_sym_5404 * (aux_sym_3389 * d1 - aux_sym_8407 * d0) * (aux_sym_8407 * d3 -
        aux_sym_5404 * d1))) - z * aux_sym_3389 ^ 7 * (-((aux_sym_3389 * eps + 4 * e) * (aux_sym_8407 * d3 - aux_sym_5404 * d1)) * (2 * (-z * (aux_sym_1112
        + z ^ 4 * aux_sym_3389 * (aux_sym_8407 * d3 - aux_sym_5404 * d1))) + -((aux_sym_3389 * eps + 4 * e) * (aux_sym_8407 * d3 - aux_sym_5404 * d1))))) := by
  linear_combination (
    -z*(-aux_sym_3389 ^ 9*aux_sym_8407 ^ 2*d3 ^ 2*eps ^ 2*z ^ 6 - 2*aux_sym_3389 ^ 9*aux_sym_8407 ^ 2*d3 ^ 2*eps*z ^ 11 -
    aux_sym_3389 ^ 9*aux_sym_8407 ^ 2*d3 ^ 2*z ^ 16 - aux_sym_3389 ^ 9*aux_sym_8407 ^ 2*d3 ^ 2 + 2*aux_sym_3389 ^ 9*aux_sym_8407*aux_sym_5404*d1*d3*eps ^ 2*z ^ 6 +
    4*aux_sym_3389 ^ 9*aux_sym_8407*aux_sym_5404*d1*d3*eps*z ^ 11 + 2*aux_sym_3389 ^ 9*aux_sym_8407*aux_sym_5404*d1*d3*z ^ 16 + 2*aux_sym_3389 ^ 9*aux_sym_8407*aux_sym_5404*d1*d3 -
    aux_sym_3389 ^ 9*aux_sym_5404 ^ 2*d1 ^ 2*eps ^ 2*z ^ 6 - 2*aux_sym_3389 ^ 9*aux_sym_5404 ^ 2*d1 ^ 2*eps*z ^ 11 -
    aux_sym_3389 ^ 9*aux_sym_5404 ^ 2*d1 ^ 2*z ^ 16 - aux_sym_3389 ^ 9*aux_sym_5404 ^ 2*d1 ^ 2 - 8*aux_sym_3389 ^ 8*aux_sym_8407 ^ 2*d3 ^ 2*e*eps*z ^ 6 -
    8*aux_sym_3389 ^ 8*aux_sym_8407 ^ 2*d3 ^ 2*e*z ^ 11 + 16*aux_sym_3389 ^ 8*aux_sym_8407*aux_sym_5404*d1*d3*e*eps*z ^ 6 +
    16*aux_sym_3389 ^ 8*aux_sym_8407*aux_sym_5404*d1*d3*e*z ^ 11 - 2*aux_sym_3389 ^ 8*aux_sym_8407*d3*eps*aux_sym_1112*z ^ 7 + 2*aux_sym_3389 ^ 8*aux_sym_8407*d3*aux_sym_1112*z ^ 20 -
    2*aux_sym_3389 ^ 8*aux_sym_8407*d3*aux_sym_1112*z ^ 12 - 8*aux_sym_3389 ^ 8*aux_sym_5404 ^ 2*d1 ^ 2*e*eps*z ^ 6 -
    8*aux_sym_3389 ^ 8*aux_sym_5404 ^ 2*d1 ^ 2*e*z ^ 11 + 2*aux_sym_3389 ^ 8*aux_sym_5404*d1*eps*aux_sym_1112*z ^ 7 - 2*aux_sym_3389 ^ 8*aux_sym_5404*d1*aux_sym_1112*z ^ 20 +
    2*aux_sym_3389 ^ 8*aux_sym_5404*d1*aux_sym_1112*z ^ 12 - 16*aux_sym_3389 ^ 7*aux_sym_8407 ^ 2*d3 ^ 2*e ^ 2*z ^ 6 +
    32*aux_sym_3389 ^ 7*aux_sym_8407*aux_sym_5404*d1*d3*e ^ 2*z ^ 6 - 8*aux_sym_3389 ^ 7*aux_sym_8407*d3*e*aux_sym_1112*z ^ 7 -
    16*aux_sym_3389 ^ 7*aux_sym_5404 ^ 2*d1 ^ 2*e ^ 2*z ^ 6 + 8*aux_sym_3389 ^ 7*aux_sym_5404*d1*e*aux_sym_1112*z ^ 7 + aux_sym_3389 ^ 7*aux_sym_1112 ^ 2*z ^ 16 -
    aux_sym_3389 ^ 7*aux_sym_1112 ^ 2*z ^ 8 + aux_sym_3389*aux_sym_8407 ^ 10*d3 ^ 2*z ^ 16 - aux_sym_3389*aux_sym_8407 ^ 10*d3 ^ 2*z ^ 8 + aux_sym_3389*aux_sym_8407 ^ 10*d3 ^ 2
    - 2*aux_sym_3389*aux_sym_8407 ^ 9*aux_sym_5404*d1*d3*z ^ 16 + 2*aux_sym_3389*aux_sym_8407 ^ 9*aux_sym_5404*d1*d3*z ^ 8 - 2*aux_sym_3389*aux_sym_8407 ^ 9*aux_sym_5404*d1*d3 +
    aux_sym_3389*aux_sym_8407 ^ 8*aux_sym_5404 ^ 2*d1 ^ 2*z ^ 16 - aux_sym_3389*aux_sym_8407 ^ 8*aux_sym_5404 ^ 2*d1 ^ 2*z ^ 8 + aux_sym_3389*aux_sym_8407 ^ 8*aux_sym_5404 ^ 2*d1 ^ 2 +
    aux_sym_3389*aux_sym_8407 ^ 2*aux_sym_6691 ^ 8*d3 ^ 2 - aux_sym_3389*aux_sym_8407*aux_sym_6691 ^ 8*aux_sym_5404*d1*d3*z ^ 16 + aux_sym_3389*aux_sym_8407*aux_sym_6691 ^ 8*aux_sym_5404*d1*d3*z ^ 8 -
    2*aux_sym_3389*aux_sym_8407*aux_sym_6691 ^ 8*aux_sym_5404*d1*d3 + aux_sym_3389*aux_sym_6691 ^ 8*aux_sym_5404 ^ 2*d1 ^ 2*z ^ 16 - aux_sym_3389*aux_sym_6691 ^ 8*aux_sym_5404 ^ 2*d1 ^ 2*z ^ 8 +
    aux_sym_3389*aux_sym_6691 ^ 8*aux_sym_5404 ^ 2*d1 ^ 2 + aux_sym_8407 ^ 2*aux_sym_6691 ^ 8*aux_sym_5404*d0*d3*z ^ 16 - aux_sym_8407 ^ 2*aux_sym_6691 ^ 8*aux_sym_5404*d0*d3*z ^ 8 -
    aux_sym_8407*aux_sym_6691 ^ 8*aux_sym_5404 ^ 2*d0*d1*z ^ 16 + aux_sym_8407*aux_sym_6691 ^ 8*aux_sym_5404 ^ 2*d0*d1*z ^ 8)) * hz +
    (-aux_sym_3389*z*(aux_sym_8407*d3 - aux_sym_5404*d1) ^ 2) * hE

theorem le_of_valuation_lem_361 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {A B : Γ}
    (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem le_of_valuation_lem_286 {F : Type} [Field F] (w : Valuation F Γ) {z aux_sym_8407 aux_sym_6691 p q m0 eps e : F}
    {n T : Γ} (hz : w z = 1) (h1 : w aux_sym_8407 ≤ n) (hb2 : w aux_sym_6691 ≤ n) (hp : w p ≤ T * n ^ 2)
    (hq : w q ≤ T * n ^ 2) (hm : w m0 ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n)
    (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (-(z ^ 4 * aux_sym_6691 * p * m0) - aux_sym_8407 * aux_sym_6691 * p * q)) - z * (((aux_sym_6691 * eps +
      4 * e) * p) * (2 * (-z * m0 + z ^ 5 * aux_sym_6691 * p) + (aux_sym_6691 * eps + 4 * e) * p))) ≤
      w 2 * T ^ 2 * n ^ 6 := by
  have aux_sym_6646 : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hr : w (aux_sym_6691 * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' hb2 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w ((aux_sym_6691 * eps + 4 * e) * p) ≤ w 2 * T * n ^ 3 := by
    calc _ ≤ w 2 * n * (T * n ^ 2) := le_of_valuation_lem_361 w hr hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (-z * m0 + z ^ 5 * aux_sym_6691 * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, Valuation.map_neg, hz, one_mul]; exact hm
    · rw [map_mul, map_mul, aux_sym_6646, one_mul]
      calc _ ≤ n * (T * n ^ 2) := mul_le_mul' hb2 hp
        _ = T * n ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * m0 + z ^ 5 * aux_sym_6691 * p) + (aux_sym_6691 * eps + 4 * e) * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h2) hM
    · calc _ ≤ w 2 * T * n ^ 3 := hE
        _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, aux_sym_6646, one_mul]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg, map_mul, map_mul, map_mul, aux_sym_6646, one_mul]
      calc _ ≤ n * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' hb2 hp) hm
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' h1 hb2) hp) hq
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, hz, one_mul]
    calc _ ≤ w 2 * T * n ^ 3 * (T * n ^ 3) := le_of_valuation_lem_361 w hE hS
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem le_of_valuation_lem_143 {F : Type} [Field F] (w : Valuation F Γ)
    {z aux_sym_3389 aux_sym_8407 aux_sym_6691 aux_sym_5404 p r aux_sym_1112 eps e : F} {n T : Γ} (hz : w z = 1) (h0 : w aux_sym_3389 ≤ n) (h1 : w aux_sym_8407 ≤ n)
    (hb2 : w aux_sym_6691 ≤ n) (h3 : w aux_sym_5404 ≤ n) (hp : w p ≤ T * n ^ 2) (hr : w r ≤ T * n ^ 2)
    (hm : w aux_sym_1112 ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n) (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (z ^ 4 * aux_sym_3389 ^ 8 * p * aux_sym_1112 - (aux_sym_3389 ^ 8 - aux_sym_8407 ^ 8) * aux_sym_3389 * p ^ 2 -
      aux_sym_6691 ^ 8 * aux_sym_5404 * r * p)) - z * aux_sym_3389 ^ 7 * (-((aux_sym_3389 * eps + 4 * e) * p) * (2 * (-z * (aux_sym_1112 +
      z ^ 4 * aux_sym_3389 * p)) + -((aux_sym_3389 * eps + 4 * e) * p)))) ≤
      w 2 * T ^ 2 * n ^ 13 := by
  have aux_sym_6646 : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have h_step_38512 : ∀ {x : F} (k : ℕ), w x ≤ n → w (x ^ k) ≤ n ^ k := fun k hx => by
    rw [map_pow]; exact pow_le_pow_left' hx k
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have h_step_12771 : w (aux_sym_3389 * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' h0 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w (-((aux_sym_3389 * eps + 4 * e) * p)) ≤ w 2 * T * n ^ 3 := by
    rw [Valuation.map_neg]
    calc _ ≤ w 2 * n * (T * n ^ 2) := le_of_valuation_lem_361 w h_step_12771 hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (2 * (-z * (aux_sym_1112 + z ^ 4 * aux_sym_3389 * p))) ≤ T * n ^ 3 := by
    rw [map_mul]
    refine le_trans (mul_le_of_le_one_left' h2) ?_
    rw [map_mul, Valuation.map_neg, hz, one_mul]
    refine Valuation.map_add_le _ hm ?_
    rw [map_mul, map_mul, aux_sym_6646, one_mul]
    calc _ ≤ n * (T * n ^ 2) := mul_le_mul' h0 hp
      _ = T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * (aux_sym_1112 + z ^ 4 * aux_sym_3389 * p)) + -((aux_sym_3389 * eps + 4 * e) * p)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ hM ?_
    calc _ ≤ w 2 * T * n ^ 3 := hE
      _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, aux_sym_6646, one_mul]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · rw [map_mul, map_mul, map_mul, aux_sym_6646, one_mul]
      calc _ ≤ n ^ 8 * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' (h_step_38512 8 h0) hp) hm
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · have hbe : w (aux_sym_3389 ^ 8 - aux_sym_8407 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (h_step_38512 8 h0) (h_step_38512 8 h1)
      rw [map_mul, map_mul, map_pow w p]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left' hp 2)
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (h_step_38512 8 hb2) h3) hr) hp
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, map_mul, hz, one_mul]
    calc _ ≤ n ^ 7 * (w 2 * T * n ^ 3 * (T * n ^ 3)) :=
          mul_le_mul' (h_step_38512 7 h0) (le_of_valuation_lem_361 w hE hS)
      _ = w 2 * T ^ 2 * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem alg_hom_le_of_valuation_derivation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : aux_sym_4 w b ≠ 0) :
    (w (b 0) = aux_sym_4 w b → w (aux_decl_519 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * aux_decl_519 D δ b) * aux_sym_4 w b ≤
      w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = aux_sym_4 w b →
      w (auxDef_6083 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * auxDef_6083 D δ b) * aux_sym_4 w b ≤
        w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) := by
  have h_step_40277 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aux_sym_6080 : w (algebraMap K F z) = 1 := eq_of_valuation_lem_444 w h_step_40277
  have h_step_18726 : algebraMap K F z ≠ 0 := by
    intro h; rw [h, map_zero] at aux_sym_6080; exact zero_ne_one aux_sym_6080
  have h2 : w 2 ≤ 1 := hw.le
  have hb : ∀ i, w (b i) ≤ aux_sym_4 w b := le_of_valuation_lem_466 w b
  have hP : ∀ i j, w (aux_sym_68 D b i j) ≤ max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) * aux_sym_4 w b ^ 2 := fun i j =>
    le_trans (le_of_valuation_derivation_lem_178 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hM : ∀ k, w (aux_sym_3 D δ b k) ≤ max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) * aux_sym_4 w b ^ 3 := fun k =>
    le_trans (le_of_valuation_derivation_lem_91 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have he : ∀ i, w (δ (algebraMap K F z * b i) - algebraMap K F z * δ (b i) -
      b i * δ (algebraMap K F z)) ≤ w 2 * aux_sym_4 w b := by
    intro i
    have h := hap.mul (algebraMap K F z) (b i)
    simp only [Nat.cast_ofNat] at h
    rw [aux_sym_6080, one_mul] at h
    exact le_trans h (mul_le_mul' le_rfl (hb i))
  constructor
  · intro h0
    have aux_sym_989 : b 0 ≠ 0 := by
      intro h; rw [h, map_zero] at h0; exact hn h0.symm
    have hA : aux_decl_519 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 0) ^ 7 =
        (-(algebraMap K F z) * aux_sym_3 D δ b 0 + (algebraMap K F z) ^ 5 * b 2 * (b 1 * D (b 3) -
        b 3 * D (b 1)) + (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) ^ 2 +
        b 3 * ((algebraMap K F z) * b 2) * (b 3 * D (b 1) -
        b 1 * D (b 3)) * ((algebraMap K F z) * b 2 * D (b 1) -
        b 1 * ((algebraMap K F z) * D (b 2))) := by
      simp only [aux_decl_519, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 7 (mul_ne_zero h_step_18726 aux_sym_989)), alg_hom_of_derivation_lem_28]
      simp only [aux_sym_68, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, alg_hom_eq_of_derivation_lem_15]
    have hB : aux_decl_519 D δ b * b 0 ^ 7 =
        aux_sym_3 D δ b 0 ^ 2 + b 1 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 * D (b 3) - b 3 * D (b 2)) := by
      unfold aux_decl_519 aux_sym_68; exact div_mul_cancel₀ _ (pow_ne_zero 7 aux_sym_989)
    have aux_sym_8526 := aux_lem_23759 (algebraMap K F z) (b 1) (b 2) (b 3) (D (b 1)) (D (b 2))
      (D (b 3)) (aux_sym_3 D δ b 0) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) - b 2 * δ (algebraMap K F z)) h_step_40277
    have hY : aux_decl_519 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * aux_decl_519 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * (-((algebraMap K F z) ^ 4 * b 2 * aux_sym_68 D b 1 3 * aux_sym_3 D δ b 0)
        - b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3)) -
        (algebraMap K F z) * (((b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * aux_sym_68 D b 1 3) * (2 * (-(algebraMap K F z) * aux_sym_3 D δ b 0 +
        (algebraMap K F z) ^ 5 * b 2 * aux_sym_68 D b 1 3) + (b 2 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * aux_sym_68 D b 1 3))) / b 0 ^ 7 := by
      rw [eq_div_iff (pow_ne_zero 7 aux_sym_989)]
      refine mul_left_cancel₀ (pow_ne_zero 7 h_step_18726) ?_
      simp only [aux_sym_68]
      linear_combination hA + aux_sym_8526 - algebraMap K F z ^ 18 * hB
    rw [hY]
    have aux_sym_7917 := le_of_valuation_lem_286 w aux_sym_6080 (hb 1) (hb 2) (hP 1 3) (hP 2 3) (hM 0) hk (he 2) h2
    have e1 : w (b 0 ^ 7) = aux_sym_4 w b ^ (6 + 1) := by rw [map_pow, h0]
    simpa using le_of_valuation_lem_233 w (k := 1) hn e1 aux_sym_7917
  · intro hE h2b
    have hb2 : b 2 ≠ 0 := by
      intro h; rw [h, map_zero] at h2b; exact hn h2b.symm
    have hA : auxDef_6083 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 2) ^ 14 =
        ((algebraMap K F z) * b 0) ^ 7 * (-(algebraMap K F z) * (aux_sym_3 D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)))) ^ 2 + (b 3 * D (b 1) -
        b 1 * D (b 3)) * (((algebraMap K F z) * b 2) ^ 8 * b 1 * ((algebraMap K F z) * b 0 * D (b 3)
        - b 3 * ((algebraMap K F z) * D (b 0))) + (((algebraMap K F z) * b 0) ^ 8 -
        b 3 ^ 8) * ((algebraMap K F z) * b 0) * (b 3 * D (b 1) - b 1 * D (b 3))) := by
      simp only [auxDef_6083, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 14 (mul_ne_zero h_step_18726 hb2)), alg_hom_of_derivation_lem_10]
      simp only [aux_sym_68, aux_sym_246, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, alg_hom_eq_of_derivation_lem_15]
    have hB : auxDef_6083 D δ b * b 2 ^ 14 =
        b 0 ^ 7 * aux_sym_3 D δ b 2 ^ 2 + (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 ^ 8 * b 3 * (b 0 * D (b 1) - b 1 * D (b 0)) +
            (b 0 ^ 8 - b 1 ^ 8) * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) := by
      unfold auxDef_6083 aux_sym_68 aux_sym_246; exact div_mul_cancel₀ _ (pow_ne_zero 14 hb2)
    have aux_sym_8526 := aux_lem_15524 (algebraMap K F z) (b 0) (b 1) (b 2) (b 3) (D (b 0)) (D (b 1))
      (D (b 3)) (aux_sym_3 D δ b 2) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) - b 0 * δ (algebraMap K F z)) h_step_40277 hE
    have hY : auxDef_6083 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * auxDef_6083 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * ((algebraMap K F z) ^ 4 * b 0 ^ 8 * aux_sym_68 D b 1 3 * aux_sym_3 D δ b 2
        - (b 0 ^ 8 - b 1 ^ 8) * b 0 * aux_sym_68 D b 1 3 ^ 2 - b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1 * aux_sym_68 D b 1 3))
        - (algebraMap K F z) * b 0 ^ 7 * (-((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * aux_sym_68 D b 1 3) * (2 * (-(algebraMap K F z) * (aux_sym_3 D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * aux_sym_68 D b 1 3)) + -((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * aux_sym_68 D b 1 3)))) / b 2 ^ 14 := by
      rw [eq_div_iff (pow_ne_zero 14 hb2)]
      refine mul_left_cancel₀ (pow_ne_zero 14 h_step_18726) ?_
      simp only [aux_sym_68]
      linear_combination hA + aux_sym_8526 - algebraMap K F z ^ 25 * hB
    rw [hY]
    have aux_sym_7917 := le_of_valuation_lem_143 w aux_sym_6080 (hb 0) (hb 1) (hb 2) (hb 3) (hP 1 3) (hP 0 1) (hM 2) hk
      (he 0) h2
    have e1 : w (b 2 ^ 14) = aux_sym_4 w b ^ (13 + 1) := by rw [map_pow, h2b]
    simpa using le_of_valuation_lem_233 w (k := 1) hn e1 aux_sym_7917

theorem eq_of_derivation_lem_405 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y : Fin 4 → F) (k : Fin 4) :
    aux_sym_14 D a y k = y (k.succAbove 0) * aux_sym_68 D a (k.succAbove 1) (k.succAbove 2)
      - y (k.succAbove 1) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 2)
      + y (k.succAbove 2) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 1) := by
  simp only [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply]
  simp
  ring

theorem eq_of_valuation_lem_179 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : x ^ 8 = -1) :
    w x = 1 := by
  have : w x ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  exact ((pow_eq_one_iff).mp this).resolve_right (by norm_num)

theorem finset_eq_lem_6 {ι : Type} [Fintype ι] (f g : ι → Γ) (σ : Equiv.Perm ι)
    (h : ∀ i, f i = g (σ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by rw [h i]; exact Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem le_of_valuation_lem_87 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (ζ : F) (hζ : w ζ = 1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have e := hap.mul ζ x
  rw [show 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) by
    ring]
  have h_step_18870 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  apply Valuation.map_add_le
  · rw [map_mul, hζ, one_mul] at *
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' h_step_18870 (e.trans (mul_le_mul_left hw.le _))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]
    exact (mul_le_mul_right h4 _).trans (by rw [mul_one])

theorem eq_of_valuation_derivation_lem_336 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b c u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i x, D (u i * x) = u i * D x)
    (hc : ∀ i, c i = u i * b (σ i)) :
    aux_sym_4 w c = aux_sym_4 w b ∧ aux_sym_2 D w c = aux_sym_2 D w b ∧ ∀ i j, w (aux_sym_68 D c i j) = w (aux_sym_68 D b (σ i) (σ j)) := by
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D c i j) = w (aux_sym_68 D b (σ i) (σ j)) := by
    intro i j
    have : aux_sym_68 D c i j = u i * u j * aux_sym_68 D b (σ i) (σ j) := by simp only [aux_sym_68, hc, hD]; ring
    rw [this, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : aux_sym_4 w c = aux_sym_4 w b := by
    unfold aux_sym_4
    exact finset_eq_lem_6 _ _ σ fun i => by rw [hc, map_mul, hu, one_mul]
  refine ⟨hnA, ?_, aux_sym_7039⟩
  unfold aux_sym_2
  rw [hnA]
  congr 1
  exact finset_eq_lem_6 _ _ (Equiv.prodCongr σ σ) fun q => aux_sym_7039 q.1 q.2

theorem le_of_valuation_derivation_lem_386 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b c u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (hn : aux_sym_4 w b ≠ 0) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i x, D (u i * x) = u i * D x) (hc : ∀ i, c i = u i * b (σ i))
    (ht : ∀ i, w (4 * (δ (c i) - u i * δ (b (σ i)))) ≤ w (b (σ i)))
    (h_step_2030 : ∀ k, ∃ (k' : Fin 4) (v : F), w v = 1 ∧
      aux_sym_14 D c (fun i => u i * δ (b (σ i))) k = v * aux_sym_14 D b (δ ∘ b) k') :
    aux_sym_9735 D w δ c ≤ max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) := by
  obtain ⟨hnA, -, aux_sym_7039⟩ := eq_of_valuation_derivation_lem_336 D w b c u σ hu hD hc
  have hN2 : aux_sym_4 w b ^ 2 ≠ 0 := pow_ne_zero _ hn
  have aux_sym_4271 : aux_sym_4 w b ^ 3 ≠ 0 := pow_ne_zero _ hn
  have h_step_10465 : ∀ i j, w (aux_sym_68 D c i j) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 2 := by
    intro i j
    rw [aux_sym_7039, aux_sym_2, div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (σ i, σ j))
  have aux_sym_6026 : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h_step_39758 : ∀ k', w (aux_sym_3 D δ b k') ≤ aux_sym_9735 D w δ b * aux_sym_4 w b ^ 3 := by
    intro k'
    have : aux_sym_6281 D w δ b k' ≤ aux_sym_9735 D w δ b := Finset.le_sup (f := aux_sym_6281 D w δ b) (Finset.mem_univ k')
    calc w (aux_sym_3 D δ b k') = aux_sym_6281 D w δ b k' * aux_sym_4 w b ^ 3 := by rw [aux_sym_6281, div_mul_cancel₀ _ aux_sym_4271]
      _ ≤ _ := mul_le_mul_left this _
  unfold aux_sym_9735
  refine Finset.sup_le fun k _ => ?_
  rw [aux_sym_6281, hnA]
  refine div_le_of_le_mul₀ zero_le zero_le ?_
  have hsplit : aux_sym_3 D δ c k = 4 * aux_sym_14 D c (fun i => u i * δ (b (σ i))) k +
      (4 * (δ (c (k.succAbove 0)) - u (k.succAbove 0) * δ (b (σ (k.succAbove 0))))
          * aux_sym_68 D c (k.succAbove 1) (k.succAbove 2)
        - 4 * (δ (c (k.succAbove 1)) - u (k.succAbove 1) * δ (b (σ (k.succAbove 1))))
          * aux_sym_68 D c (k.succAbove 0) (k.succAbove 2)
        + 4 * (δ (c (k.succAbove 2)) - u (k.succAbove 2) * δ (b (σ (k.succAbove 2))))
          * aux_sym_68 D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [aux_sym_3, eq_of_derivation_lem_405, Function.comp_apply]
    ring
  obtain ⟨k', v, aux_sym_6589, hk'⟩ := h_step_2030 k
  rw [hsplit]
  apply Valuation.map_add_le
  · rw [hk', show (4 : F) * (v * aux_sym_14 D b (δ ∘ b) k') = v * aux_sym_3 D δ b k' by rw [aux_sym_3]; ring,
      map_mul, aux_sym_6589, one_mul]
    exact (h_step_39758 k').trans (mul_le_mul_left (le_max_right _ _) _)
  · have h_step_12338 : ∀ i j l, w (4 * (δ (c i) - u i * δ (b (σ i))) * aux_sym_68 D c j l) ≤
        max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) * aux_sym_4 w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc w (4 * (δ (c i) - u i * δ (b (σ i)))) * w (aux_sym_68 D c j l)
            ≤ aux_sym_4 w b * (aux_sym_2 D w b * aux_sym_4 w b ^ 2) := mul_le_mul' ((ht i).trans (aux_sym_6026 _)) (h_step_10465 j l)
        _ = aux_sym_2 D w b * aux_sym_4 w b ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (h_step_12338 _ _ _) (h_step_12338 _ _ _)) (h_step_12338 _ _ _)

theorem alg_hom_le_of_valuation_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : aux_sym_4 w b ≠ 0) :
    aux_sym_2 D w (aux_sym_425 (algebraMap K F z) 2 b) = aux_sym_2 D w b ∧ aux_sym_9735 D w δ (aux_sym_425 (algebraMap K F z) 2 b) ≤ max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ∧
    aux_sym_2 D w ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] = aux_sym_2 D w b ∧ aux_sym_9735 D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] ≤ max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) := by
  have h_step_18011 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ1 : w (algebraMap K F z) = 1 := eq_of_valuation_lem_179 w _ h_step_18011
  have h_step_19052 : ∀ x, D (algebraMap K F z * x) = algebraMap K F z * D x := by
    intro x
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h4 : w (4 * δ (algebraMap K F z)) ≤ 1 := by
    rw [show 4 * δ (algebraMap K F z) = (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      + algebraMap K F z ^ 5 by ring]
    apply Valuation.map_add_le
    · exact hk.trans hw.le
    · rw [map_pow, hζ1, one_pow]
  have h_step_12493 := le_of_valuation_lem_87 w δ hw hap _ hζ1 h4
  have hu1 : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hu2 : ∀ i, w (![algebraMap K F z, 1, algebraMap K F z, 1] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hD1 : ∀ i x, D (![1, algebraMap K F z, 1, algebraMap K F z] i * x) =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * D x := by
    intro i x; fin_cases i <;> simp [h_step_19052]
  have aux_sym_8433 : ∀ i x, D (![algebraMap K F z, 1, algebraMap K F z, 1] i * x) =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * D x := by
    intro i x; fin_cases i <;> simp [h_step_19052]
  have hc1 : ∀ i, aux_sym_425 (algebraMap K F z) 2 b i =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [aux_sym_425, Equiv.swap_apply_of_ne_of_ne]
  have aux_sym_514 : ∀ i, ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] i =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hsa : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 ∧ Fin.succAbove (2 : Fin 4) 0 = 0 ∧
      Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧
      Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  obtain ⟨-, h_step_54719, -⟩ := eq_of_valuation_derivation_lem_336 D w b _ _ _ hu1 hD1 hc1
  obtain ⟨-, h_step_55665, -⟩ := eq_of_valuation_derivation_lem_336 D w b _ _ _ hu2 aux_sym_8433 aux_sym_514
  refine ⟨h_step_54719, ?_, h_step_55665, ?_⟩
  · refine le_of_valuation_derivation_lem_386 D w δ b _ _ _ hn hu1 hD1 hc1 ?_ ?_
    · intro i; rw [hc1]; fin_cases i <;> simp <;> simpa using h_step_12493 _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [eq_of_derivation_lem_405, aux_sym_68, aux_sym_425, h_step_19052, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [eq_of_derivation_lem_405, aux_sym_68, aux_sym_425, h_step_19052, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [eq_of_derivation_lem_405, aux_sym_68, aux_sym_425, h_step_19052, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [eq_of_derivation_lem_405, aux_sym_68, aux_sym_425, h_step_19052, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
  · refine le_of_valuation_derivation_lem_386 D w δ b _ _ _ hn hu2 aux_sym_8433 aux_sym_514 ?_ ?_
    · intro i; rw [aux_sym_514]; fin_cases i <;> simp <;> simpa using h_step_12493 _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [eq_of_derivation_lem_405, aux_sym_68,  h_step_19052, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [eq_of_derivation_lem_405, aux_sym_68,  h_step_19052, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [eq_of_derivation_lem_405, aux_sym_68,  h_step_19052, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [eq_of_derivation_lem_405, aux_sym_68,  h_step_19052, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring

theorem finset_eq_lem_19 {α : Type} [Fintype α] (e : α ≃ α) (f : α → Γ) :
    Finset.univ.sup (fun x => f (e x)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun x _ => Finset.le_sup (f := f) (Finset.mem_univ (e x))
  · refine Finset.sup_le fun x _ => ?_
    have h := Finset.le_sup (f := fun x => f (e x)) (Finset.mem_univ (e.symm x))
    simpa using h

theorem eq_of_valuation_derivation_lem_97 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i)) (hm : ∀ k, w (aux_sym_3 D δ b k) = w (aux_sym_3 D δ c (σ k))) :
    aux_sym_4 w b = aux_sym_4 w c ∧ aux_sym_2 D w b = aux_sym_2 D w c ∧ aux_sym_9735 D w δ b = aux_sym_9735 D w δ c := by
  have hn : aux_sym_4 w b = aux_sym_4 w c := by
    unfold aux_sym_4
    simp only [hb]
    exact finset_eq_lem_19 σ (fun i => w (c i))
  refine ⟨hn, ?_, ?_⟩
  · unfold aux_sym_2
    rw [hn]
    congr 1
    simp only [aux_sym_68, hb]
    exact finset_eq_lem_19 (σ.prodCongr σ) (fun q => w (aux_sym_68 D c q.1 q.2))
  · unfold aux_sym_9735 aux_sym_6281
    simp only [hm, hn]
    exact finset_eq_lem_19 σ (fun k => w (aux_sym_3 D δ c k) / aux_sym_4 w c ^ 3)

theorem eq_of_valuation_derivation_lem_82 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (k l : Fin 4)
    (h : aux_sym_14 D b (δ ∘ b) k = aux_sym_14 D c (δ ∘ c) l ∨ aux_sym_14 D b (δ ∘ b) k = -aux_sym_14 D c (δ ∘ c) l) :
    w (aux_sym_3 D δ b k) = w (aux_sym_3 D δ c l) := by
  rcases h with h | h <;> simp [aux_sym_3, h]

theorem eq_of_valuation_derivation_lem_313 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i))
    (hm : ∀ k, aux_sym_14 D b (δ ∘ b) k = aux_sym_14 D c (δ ∘ c) (σ k) ∨
      aux_sym_14 D b (δ ∘ b) k = -aux_sym_14 D c (δ ∘ c) (σ k)) :
    aux_sym_4 w b = aux_sym_4 w c ∧ aux_sym_2 D w b = aux_sym_2 D w c ∧ aux_sym_9735 D w δ b = aux_sym_9735 D w δ c :=
  eq_of_valuation_derivation_lem_97 D w δ b c σ hb fun k => eq_of_valuation_derivation_lem_82 D w δ b c k (σ k) (hm k)

theorem aux_sym_2260 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, aux_sym_4 w (aux_sym_634 k c) = aux_sym_4 w c ∧ aux_sym_2 D w (aux_sym_634 k c) = aux_sym_2 D w c ∧
      aux_sym_9735 D w δ (aux_sym_634 k c) = aux_sym_9735 D w δ c) ∧
    aux_sym_4 w (aux_sym_10595 c) = aux_sym_4 w c ∧ aux_sym_2 D w (aux_sym_10595 c) = aux_sym_2 D w c ∧
      aux_sym_9735 D w δ (aux_sym_10595 c) = aux_sym_9735 D w δ c := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · simp [aux_sym_634]
    · refine eq_of_valuation_derivation_lem_313 D w δ _ c ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [aux_sym_14, Matrix.det_fin_three, aux_sym_634, aux_sym_648, Fin.succAbove] <;> ring1)
        | (right; simp [aux_sym_14, Matrix.det_fin_three, aux_sym_634, aux_sym_648, Fin.succAbove] <;> ring1)
    · refine eq_of_valuation_derivation_lem_313 D w δ _ c ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [aux_sym_14, Matrix.det_fin_three, aux_sym_634, aux_sym_648, Fin.succAbove] <;> ring1)
        | (right; simp [minor, Matrix.det_fin_three, aux_sym_634, aux_sym_648, Fin.succAbove] <;> ring1)
    · refine eq_of_valuation_derivation_lem_313 D w δ _ c ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [aux_sym_14, Matrix.det_fin_three, aux_sym_634, aux_sym_648, Fin.succAbove] <;> ring1)
        | (right; simp [aux_sym_14, Matrix.det_fin_three, aux_sym_634, aux_sym_648, Fin.succAbove] <;> ring1)
  · refine eq_of_valuation_derivation_lem_313 D w δ _ c ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      (fun i => by fin_cases i <;> rfl) fun k => ?_
    fin_cases k <;>
      first
      | (left; simp [aux_sym_14, Matrix.det_fin_three, aux_sym_10595, Fin.succAbove] <;> ring1)
      | (right; simp [aux_sym_14, Matrix.det_fin_three, aux_sym_10595, Fin.succAbove] <;> ring1)

theorem aux_eq_lem_7809 {F : Type} (b : Fin 4 → F) : aux_sym_10595 (aux_sym_10595 b) = b := by
  funext i; fin_cases i <;> rfl

theorem aux_lem_18772 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    aux_sym_10595 b 0 ^ 8 + aux_sym_10595 b 3 ^ 8 =
      aux_sym_10595 b 1 ^ 8 + aux_sym_10595 b 2 ^ 8 := by
  simp only [aux_sym_10595]; simp; linear_combination hE


theorem of_valuation_derivation_lem_25 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hb : ∀ i, b i ≠ 0) (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = aux_sym_4 w b) :
    valuationDerivationDef D w δ b 1 (valuationDerivationDef_6 D w δ b) (aux_sym_4 w b) (w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) ∧
    valuationDerivationDef D w δ (aux_sym_10595 b) 1 (valuationDerivationDef_6 D w δ b) (aux_sym_4 w b) (w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) := by
  obtain ⟨hnA, hep, hjm⟩ := (aux_sym_2260 D w δ b).2
  have hn : aux_sym_4 w b ≠ 0 := by
    intro h
    have k := le_of_valuation_lem_466 w b 0
    rw [h] at k
    exact hb 0 ((Valuation.zero_iff w).mp (le_antisymm k zero_le'))
  have h_step_42058 := aux_lem_18772 b hE
  have h_step_16396 : w (b 0) = aux_sym_4 w b → w (b 2) = aux_sym_4 w b →
      w (auxDef_6083 D δ b - aux_decl_519 D δ b) * aux_sym_4 w b ≤ w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 := by
    intro h0 h2
    rw [Valuation.map_sub_swap]
    exact le_of_valuation_derivation_lem_239 hR D w δ hw hap b hE hn h0 h2
  have h_step_52545 : w (b 0) = aux_sym_4 w b → w (b 1) = aux_sym_4 w b →
      w (auxDef_6083 D δ (aux_sym_10595 b) - aux_decl_519 D δ b) * aux_sym_4 w b ≤
        w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 := by
    intro h0 h1
    have k := le_of_valuation_derivation_lem_239 hR D w δ hw hap (aux_sym_10595 b) h_step_42058 (by rwa [hnA])
      (by rw [hnA]; exact h0) (by rw [hnA]; exact h1)
    rw [hnA, hep, hjm, eq_of_derivation_lem_783, Valuation.map_sub_swap] at k
    exact k
  have h_step_33672 : w (b 1) = aux_sym_4 w b → w (b 2) = aux_sym_4 w b →
      w (auxDef_6083 D δ (aux_sym_10595 b) - auxDef_6083 D δ b) * aux_sym_4 w b ≤
        w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 :=
    fun h1 h2 => le_of_valuation_derivation_lem_16 hR D w δ hw hap b hE hn (hb 0) h1 h2
  have hF : ∀ x : F, w (x - x) * aux_sym_4 w b ≤ w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 := by
    intro x; rw [sub_self, map_zero, zero_mul]; exact zero_le'
  unfold valuationDerivationDef valuationDerivationDef_6
  rw [show (![b 0, b 2, b 1, b 3] : Fin 4 → F) = aux_sym_10595 b from rfl, hnA,
    eq_of_derivation_lem_783, aux_eq_lem_7809]
  simp only [one_mul]
  by_cases h0 : w (b 0) = aux_sym_4 w b
  · rw [if_pos h0]
    exact ⟨⟨fun _ => hF _, fun h2 => h_step_16396 h0 h2, fun h1 => h_step_52545 h0 h1⟩,
      ⟨fun _ => hF _, fun h1 => h_step_52545 h0 h1, fun h2 => h_step_16396 h0 h2⟩⟩
  · rw [if_neg h0]
    by_cases h2 : w (b 2) = aux_sym_4 w b
    · rw [if_pos h2]
      exact ⟨⟨fun h => absurd h h0, fun _ => hF _, fun h1 => h_step_33672 h1 h2⟩,
        ⟨fun h => absurd h h0, fun h1 => h_step_33672 h1 h2, fun _ => hF _⟩⟩
    · rw [if_neg h2]
      exact ⟨⟨fun h => absurd h h0, fun h => absurd h h2, fun _ => hF _⟩,
        ⟨fun h => absurd h h0, fun _ => hF _, fun h => absurd h h2⟩⟩

theorem le_of_valuation_lem_450 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (hu : w u = 1) (h1 : w (x - u * y) * n ≤ c) (h2 : w (y - z) * n ≤ c) :
    w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - u * y) - u * (z - y) := by ring
  rw [e]
  refine le_of_valuation_lem_163 w h1 ?_
  rw [map_mul, hu, one_mul, Valuation.map_sub_swap]
  exact h2

theorem le_of_valuation_lem_253 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (h1 : w (x - y) * n ≤ c) (h2 : w (y - u * z) * n ≤ c) : w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - y) - (u * z - y) := by ring
  rw [e]
  refine le_of_valuation_lem_163 w h1 ?_
  rw [Valuation.map_sub_swap]
  exact h2

theorem of_valuation_derivation_lem_14 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (b c : Fin 4 → F) (u : F) (hu : w u = 1)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = aux_sym_4 w b)
    (h_step_7328 : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc0 : c 0 ≠ 0) (hnc : aux_sym_4 w c = aux_sym_4 w b)
    (e0 : w (c 0) = w (b 0)) (e1 : w (c 1) = w (b 3)) (e2 : w (c 2) = w (b 2))
    (hT : max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ≤ max (aux_sym_2 D w b) (aux_sym_9735 D w δ b))
    (hA : w (b 0) = aux_sym_4 w b →
      w (aux_decl_519 D δ c - u * aux_decl_519 D δ b) * aux_sym_4 w b ≤ w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2)
    (hB : w (b 2) = aux_sym_4 w b →
      w (auxDef_6083 D δ c - u * auxDef_6083 D δ b) * aux_sym_4 w b ≤ w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) :
    valuationDerivationDef D w δ c u (valuationDerivationDef_6 D w δ b) (aux_sym_4 w b) (w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) := by
  have hn : aux_sym_4 w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ le_of_valuation_lem_466 w b 0) zero_le'))
  have h_step_13241 : w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 ≤ w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2 :=
    mul_le_mul' le_rfl (pow_le_pow_left' hT 2)
  obtain ⟨-, hsn, aux_sym_7598, hsj⟩ := aux_sym_2260 D w δ c
  have s0 : aux_sym_10595 c 0 = c 0 := by simp [aux_sym_10595]
  have s2 : aux_sym_10595 c 2 = c 1 := by simp [aux_sym_10595]
  have h_step_47734 : aux_sym_10595 c 0 ^ 8 + aux_sym_10595 c 3 ^ 8 =
      aux_sym_10595 c 1 ^ 8 + aux_sym_10595 c 2 ^ 8 := by
    simp only [aux_sym_10595, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination h_step_7328
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · rw [hnc, e0] at h0
    have hF : valuationDerivationDef_6 D w δ b = aux_decl_519 D δ b := by unfold valuationDerivationDef_6; rw [if_pos h0]
    rw [hF]
    exact hA h0
  · rw [hnc, e2] at h2
    by_cases h0 : w (b 0) = aux_sym_4 w b
    · have hF : valuationDerivationDef_6 D w δ b = aux_decl_519 D δ b := by unfold valuationDerivationDef_6; rw [if_pos h0]
      rw [hF]
      refine le_of_valuation_lem_450 w hu (hB h2) ?_
      rw [Valuation.map_sub_swap]
      exact le_of_valuation_derivation_lem_239 hR D w δ hw hap b                  hE hn h0 h2
    · have hF : valuationDerivationDef_6 D w δ b = auxDef_6083 D δ b := by unfold valuationDerivationDef_6; rw [if_neg h0, if_pos h2]
      rw [hF]
      exact hB h2
  · rw [hnc, e1] at h1
    by_cases h0 : w (b 0) = aux_sym_4 w b
    · have hF : valuationDerivationDef_6 D w δ b = aux_decl_519 D δ b := by unfold valuationDerivationDef_6; rw [if_pos h0]
      rw [hF]
      have k := le_of_valuation_derivation_lem_239 hR D w δ hw hap                (aux_sym_10595 c) h_step_47734
        (by rw [hsn, hnc]; exact hn) (by rw [s0,       hsn, hnc, e0]; exact h0)
        (by rw [s2, hsn, hnc, e1]; exact h1)
      rw [eq_of_derivation_lem_783, hsn, aux_sym_7598, hsj, hnc]             at k
      refine le_of_valuation_lem_253 w ?_ (hA h0)
      rw [Valuation.map_sub_swap]
      exact le_trans k h_step_13241
    · have hx : ∀ i : Fin 4, i ≠ 0 → w (b i) = aux_sym_4 w b := fun i hi => by
        have h := h3 0 i (Ne.symm hi)
        rcases max_choice (w (b 0)) (w (b i)) with hm | hm
        · rw [hm] at h; exact absurd h h0
        · rw [hm] at h; exact h
      have h2 := hx 2 (by decide)
      have hF : valuationDerivationDef_6 D w δ b = auxDef_6083 D δ b := by unfold valuationDerivationDef_6; rw [if_neg h0, if_pos h2]
      rw [hF]
      have k := le_of_valuation_derivation_lem_16 hR D w δ hw hap c h_step_7328 (by rw [hnc]; exact hn) hc0
        (by rw [e1, hnc]; exact h1) (by rw [e2, hnc]; exact h2)
      rw [hnc] at k
      exact le_of_valuation_lem_253 w (le_trans k h_step_13241) (hB h2)

theorem alg_hom_of_valuation_derivation_lem_2 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (z : K) (hz : z ^ 8 = -1) (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = aux_sym_4 w b) :
    valuationDerivationDef D w δ (aux_sym_425 (algebraMap K F z) 2 b) (algebraMap K F z ^ 4) (valuationDerivationDef_6 D w δ b) (aux_sym_4 w b)
      (w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) ∧
    valuationDerivationDef D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] (algebraMap K F z ^ 11) (valuationDerivationDef_6 D w δ b) (aux_sym_4 w b)
      (w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 := eq_of_valuation_lem_444 w hζ
  have aux_sym_4691 : algebraMap K F z ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have hn : aux_sym_4 w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ le_of_valuation_lem_466 w b 0) zero_le'))
  have h_step_14865 : w (algebraMap K F z ^ 4) = 1 := by rw [map_pow, hw1, one_pow]
  have h_step_3543 : w (algebraMap K F z ^ 11) = 1 := by rw [map_pow, hw1, one_pow]
  obtain ⟨hD1, aux_sym_8433⟩ := alg_hom_le_of_valuation_derivation_lem_16 D w δ hw hap z hz hk b hn
  obtain ⟨aux_sym_4735, aux_sym_2947⟩ := alg_hom_le_of_valuation_derivation_lem_9 D w δ hw hap z hz hk b hn
  obtain ⟨aux_sym_2568, aux_sym_4641, aux_sym_9959, aux_sym_6735⟩ := alg_hom_le_of_valuation_derivation_lem_7 D w δ hw hap z hz hk b hn
  refine ⟨of_valuation_derivation_lem_14 hR D w δ hw hap b _ _ h_step_14865 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [aux_sym_2568]; exact max_le (le_max_left _ _) aux_sym_4641) hD1 (aux_sym_8433 hE),
    of_valuation_derivation_lem_14 hR D w δ hw hap b _ _ h_step_3543 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [aux_sym_9959]; exact max_le (le_max_left _ _) aux_sym_6735) aux_sym_4735 (aux_sym_2947 hE)⟩
  · simp only [aux_sym_425, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hE + (b 1 ^ 8 - b 3 ^ 8) * hζ
  · simpa [aux_sym_425] using hb 0
  · simp [aux_sym_4, finset_eq_lem_63, aux_sym_425, hw1, max_comm, max_left_comm]
  · simp [aux_sym_425]
  · simp [aux_sym_425, hw1]
  · simp [aux_sym_425]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hE + (b 0 ^ 8 - b 2 ^ 8) * hζ
  · simpa using mul_ne_zero aux_sym_4691 (hb 0)
  · simp [aux_sym_4, finset_eq_lem_63, hw1, max_comm, max_left_comm]
  · simp [hw1]
  · simp
  · simp [hw1]

theorem eq_of_valuation_lem_346 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ aux_sym_4 w c)
    (h2 : w (c 2) ≠ aux_sym_4 w c) : w (c 1) = aux_sym_4 w c := by
  by_contra h1
  have aux_sym_7933 := lt_of_le_of_ne (le_of_valuation_lem_466 w c 0) h0
  have l1 := lt_of_le_of_ne (le_of_valuation_lem_466 w c 1) h1
  have aux_sym_1247 := lt_of_le_of_ne (le_of_valuation_lem_466 w c 2) h2
  have aux_sym_2187 : ¬ w (c 3) < aux_sym_4 w c := fun aux_sym_2187 => by
    have e : aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
      finset_eq_lem_63 (b := fun i => w (c i))
    have h : aux_sym_4 w c < aux_sym_4 w c := by
      calc aux_sym_4 w c = _ := e
        _ < aux_sym_4 w c := max_lt (max_lt aux_sym_7933 l1) (max_lt aux_sym_1247 aux_sym_2187)
    exact lt_irrefl _ h
  have h3 := le_antisymm (le_of_valuation_lem_466 w c 3) (not_lt.mp aux_sym_2187)
  have hlt : w (c 3 ^ 8) < aux_sym_4 w c ^ 8 := by
    have aux_sym_7858 : c 3 ^ 8 = (c 1 ^ 8 + c 2 ^ 8) - c 0 ^ 8 := by rw [← hE]; ring
    rw [aux_sym_7858]
    refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ aux_sym_1247 zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ aux_sym_7933 zero_le' (by norm_num)
  rw [map_pow, h3] at hlt
  exact lt_irrefl _ hlt

theorem le_of_valuation_lem_401 {F : Type} [Field F] (w : Valuation F Γ) {u g X Y : F} {n B : Γ}
    (hu : w u = 1) (hY : w (Y - u * g) * n ≤ B) (hX : w (X - Y) * n ≤ B) :
    w (g - u⁻¹ * X) * n ≤ B := by
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
  have e : g - u⁻¹ * X = u⁻¹ * ((u * g - Y) - (X - Y)) := by
    rw [show u * g - Y - (X - Y) = u * g - X by ring, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hu0, one_mul]
  rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
  exact le_of_valuation_lem_163 w (by rwa [Valuation.map_sub_swap]) hX

theorem le_of_valuation_lem_353 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) {s t : Γ}
    (h : s ≤ t) : w 8 * s ^ 2 ≤ w 2 * t ^ 2 :=
  mul_le_mul' (le_of_valuation_lem_320 w hw) (pow_le_pow_left' h 2)

theorem le_of_derivation_lem_133 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a b c : Fin 4 → F) (u : F) (hu0 : S.aux_sym_6643 u = 1) (hud : ∀ d, S.w d u = 1)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc : ∀ i, c i ≠ 0)
    (aux_sym_1930 : aux_sym_4 S.aux_sym_6643 c = aux_sym_4 S.aux_sym_6643 a) (hnd : ∀ d, aux_sym_4 (S.w d) c = aux_sym_4 (S.w d) a)
    (hT : max (aux_sym_2 D S.aux_sym_6643 c) (aux_sym_9735 D S.aux_sym_6643 S.δ0 c) ≤ max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a))
    (hW : valuationDerivationDef D S.aux_sym_6643 S.δ0 c u (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 b) (aux_sym_4 S.aux_sym_6643 a)
      (S.aux_sym_6643 2 * max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 2)) (d : S.Dir) :
    ∃ H : F, S.w d H * aux_sym_4 (S.w d) a = aux_sym_8363 D (S.w d) (S.δ d) c ∧
      S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 b - H) * aux_sym_4 S.aux_sym_6643 a ≤ S.aux_sym_6643 2 * max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 2 := by
  have hw : S.aux_sym_6643 2 ≤ 1 := le_of_lt (by simpa using S.small)
  have hnc : aux_sym_4 S.aux_sym_6643 c ≠ 0 := by
    intro h
    have h' := le_of_valuation_lem_466 S.aux_sym_6643 c 0
    rw [h] at h'
    exact hc 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le'))
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ x : Fin 4 → F, ∀ i,
      S.aux_sym_6643 (S.δ d (x i) - S.δ0 (x i) - φ * D (x i)) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 (x i) := fun x i => by
    have h := hφ (x i)
    rwa [Nat.cast_ofNat] at h
  have h_step_23329 := le_of_valuation_lem_353 S.aux_sym_6643 hw hT
  refine ⟨u⁻¹ * valuationDerivationDef_6 D (S.w d) (S.δ d) c, ?_, ?_⟩
  · rw [eq_of_valuation_derivation_lem_150, hnd d, map_mul, map_inv₀, hud d, inv_one, one_mul, mul_comm]
  obtain ⟨hA, hB, hC⟩ := hW
  by_cases h0 : S.w d (c 0) = aux_sym_4 (S.w d) c
  · have e : valuationDerivationDef_6 D (S.w d) (S.δ d) c = aux_decl_519 D (S.δ d) c := by unfold valuationDerivationDef_6; rw [if_pos h0]
    have m0 := eq_of_derivation_lem_558 S c d 0 h0
    rw [e]
    refine le_of_valuation_lem_401 S.aux_sym_6643 hu0 (hA m0) ?_
    have h := le_of_valuation_derivation_lem_11 D S.aux_sym_6643 S.δ0 (S.δ d) φ c hw hnc (hφ'        c) m0
    rw [aux_sym_1930] at h
    exact le_trans h h_step_23329
  by_cases h2 : S.w d (c 2) = aux_sym_4 (S.w d) c
  · have e : valuationDerivationDef_6 D (S.w d) (S.δ d) c = auxDef_6083 D (S.δ d) c := by
      unfold valuationDerivationDef_6; rw [if_neg h0, if_pos h2]
    have aux_sym_1112 := eq_of_derivation_lem_558 S c d 2 h2
    rw [e]
    refine le_of_valuation_lem_401 S.aux_sym_6643 hu0 (hB aux_sym_1112) ?_
    have h := le_of_valuation_derivation_lem_55 D S.aux_sym_6643 S.δ0 (S.δ d) φ c hw hnc (hφ' c) aux_sym_1112
    rw [aux_sym_1930] at h
    exact le_trans h h_step_23329
  have h1 := eq_of_valuation_lem_346 (S.w d) c hE h0 h2
  have e : valuationDerivationDef_6 D (S.w d) (S.δ d) c = auxDef_6083 D (S.δ d) (aux_sym_10595 c) := by
    unfold valuationDerivationDef_6; rw [if_neg h0, if_neg h2]; rfl
  have m1 := eq_of_derivation_lem_558 S c d 1 h1
  rw [e]
  refine le_of_valuation_lem_401 S.aux_sym_6643 hu0 (hC m1) ?_
  obtain ⟨-, h_step_26991, h_step_14682, h_step_6433⟩ := aux_sym_2260 D S.aux_sym_6643 S.δ0 c
  have h_step_44146 : aux_sym_4 S.aux_sym_6643 (aux_sym_10595 c) ≠ 0 := by rw [h_step_26991]; exact hnc
  have h_step_11073 : S.aux_sym_6643 (aux_sym_10595 c 2) = aux_sym_4 S.aux_sym_6643 (aux_sym_10595 c) := by rw [h_step_26991]; exact m1
  have h := le_of_valuation_derivation_lem_55 D S.aux_sym_6643 S.δ0 (S.δ d) φ (aux_sym_10595 c) hw h_step_44146
    (hφ' (aux_sym_10595 c)) h_step_11073
  rw [h_step_26991, h_step_14682, h_step_6433, aux_sym_1930] at h
  exact le_trans h h_step_23329

theorem aux_eq_lem_5017 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (s : Bool) (aux_sym_5270 : Fin 4) :
    (∃ k, aux_sym_634 k (aux_sym_78 a ζ (0, s)) = aux_sym_634 aux_sym_5270 a) ∧
    (∃ k, aux_sym_634 k (aux_sym_78 a ζ (1, s)) = aux_sym_10595 (aux_sym_634 aux_sym_5270 a)) ∧
    ∃ k, aux_sym_634 k (aux_sym_78 a ζ (2, s)) = aux_sym_425 ζ 2 (aux_sym_634 aux_sym_5270 a) ∨
      aux_sym_634 k (aux_sym_78 a ζ (2, s)) = ![ζ * aux_sym_634 aux_sym_5270 a 0, aux_sym_634 aux_sym_5270 a 3, ζ * aux_sym_634 aux_sym_5270 a 2, aux_sym_634 aux_sym_5270 a 1] := by
  cases s <;> fin_cases aux_sym_5270
  · refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [aux_sym_634, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10595]
  · refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [aux_sym_634, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10595]
  · refine ⟨⟨2, ?_⟩, ⟨1, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [aux_sym_634, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10595]
  · refine ⟨⟨3, ?_⟩, ⟨3, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [aux_sym_634, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10595]
  · refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [aux_sym_634, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10595]
  · refine ⟨⟨3, ?_⟩, ⟨0, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [aux_sym_634, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10595]
  · refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [aux_sym_634, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10595]
  · refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [aux_sym_634, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10595]

theorem aux_eq_lem_16351 {F : Type} (a : Fin 4 → F) (aux_sym_5270 : Fin 4) :
    ∃ π : Fin 4 → Fin 4, Function.Injective π ∧ ∀ i, aux_sym_634 aux_sym_5270 a i = a (π i) := by
  fin_cases aux_sym_5270
  · exact ⟨![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![1, 0, 3, 2], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![3, 2, 1, 0], by decide, fun i => by fin_cases i <;> rfl⟩

theorem valuation_alg_hom_ne_zero_of_derivation_lem (hR : AuxNs297) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (h3 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (q : Fin 3 × Bool) (aux_sym_5270 : Fin 4) :
    ∃ (c : Fin 4 → F) (m : ℕ), (∃ k, c = aux_sym_634 k (aux_sym_78 a (algebraMap K F z) q)) ∧
      c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 ∧ (∀ i, c i ≠ 0) ∧
      (∀ v : Valuation F Γ, aux_sym_4 v c = aux_sym_4 v a) ∧
      max (aux_sym_2 D S.aux_sym_6643 c) (aux_sym_9735 D S.aux_sym_6643 S.δ0 c) ≤ max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ∧
      valuationDerivationDef D S.aux_sym_6643 S.δ0 c (algebraMap K F z ^ m) (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 a)) (aux_sym_4 S.aux_sym_6643 a)
        (S.aux_sym_6643 2 * max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 2) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aux_sym_4691 : algebraMap K F z ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have hw : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have hap : aux_sym_49 2 S.aux_sym_6643 S.δ0 := S.aux_sym_1668
  obtain ⟨π, hπi, hπ⟩ := aux_eq_lem_16351 a aux_sym_5270
  set b := aux_sym_634 aux_sym_5270 a with h_step_48490
  have h_step_36039 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    have := hs.eq
    fin_cases aux_sym_5270 <;> simp [h_step_48490, aux_sym_634, aux_sym_648] <;>
      first | linear_combination this | linear_combination -this
  have aux_sym_989 : ∀ i, b i ≠ 0 := fun i => by rw [hπ i]; exact hs.ne _
  have hG := aux_sym_2260 D S.aux_sym_6643 S.δ0 a
  obtain ⟨hnb, h_step_42796, h_step_13812⟩ := hG.1 aux_sym_5270
  have h_step_44875 : ∀ v : Valuation F Γ, aux_sym_4 v b = aux_sym_4 v a := fun v => eq_of_valuation_lem_278 v a aux_sym_5270
  have h_step_52102 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (b i)) (S.aux_sym_6643 (b j)) = aux_sym_4 S.aux_sym_6643 b := by
    intro i j hij
    rw [hπ i, hπ j, hnb]
    exact h3 _ _ (hπi.ne hij)
  have hn : aux_sym_4 S.aux_sym_6643 b ≠ 0 := by
    intro h0
    have h1 : S.aux_sym_6643 (b 0) ≤ aux_sym_4 S.aux_sym_6643 b :=
      Finset.le_sup (f := fun i => S.aux_sym_6643 (b i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at h1
    exact aux_sym_989 0 h1
  have h_step_44532 : max (aux_sym_2 D S.aux_sym_6643 b) (aux_sym_9735 D S.aux_sym_6643 S.δ0 b) = max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) := by
    rw [h_step_42796, h_step_13812]
  obtain ⟨i, s⟩ := q
  obtain ⟨⟨aux_sym_5336, aux_sym_6640⟩, ⟨aux_sym_5555, aux_sym_969⟩, ⟨aux_sym_3657, aux_sym_9068⟩⟩ := aux_eq_lem_5017 (algebraMap K F z) a s aux_sym_5270
  fin_cases i
  ·
    have hH := (of_valuation_derivation_lem_25 hR D S.aux_sym_6643 S.δ0 hw hap b h_step_36039 aux_sym_989 h_step_52102).1
    refine ⟨b, 0, ⟨aux_sym_5336, aux_sym_6640.symm⟩, h_step_36039, aux_sym_989, h_step_44875, le_of_eq h_step_44532, ?_⟩
    rw [pow_zero, ← hnb, ← h_step_44532]
    exact hH
  ·
    have hH := (of_valuation_derivation_lem_25 hR D S.aux_sym_6643 S.δ0 hw hap b h_step_36039 aux_sym_989 h_step_52102).2
    have hG' := aux_sym_2260 D S.aux_sym_6643 S.δ0 b
    refine ⟨aux_sym_10595 b, 0, ⟨aux_sym_5555, aux_sym_969.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [aux_sym_10595, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      linear_combination h_step_36039
    · intro i; fin_cases i <;> simp [aux_sym_10595, aux_sym_989]
    · intro v; rw [(aux_sym_2260 D v S.δ0 b).2.1, h_step_44875]
    · rw [hG'.2.2.1, hG'.2.2.2, h_step_44532]
    · rw [pow_zero, ← hnb, ← h_step_44532]
      exact hH
  ·
    have hk := alg_hom_le_of_valuation_lem_10 hR S.aux_sym_6643 S.δ0 hw hap z hz
    have hI := alg_hom_of_valuation_derivation_lem_2 hR D S.aux_sym_6643 S.δ0 hw hap z hz hk b h_step_36039 aux_sym_989 h_step_52102
    have hF := alg_hom_le_of_valuation_derivation_lem_7 D S.aux_sym_6643 S.δ0 hw hap z hz hk b hn
    rcases aux_sym_9068 with aux_sym_9068 | aux_sym_9068
    · refine ⟨aux_sym_425 (algebraMap K F z) 2 b, 4, ⟨aux_sym_3657, aux_sym_9068.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [aux_sym_425, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 1 ^ 8 - b 3 ^ 8) * hζ + h_step_36039
      · intro i; fin_cases i <;> simp [aux_sym_425, aux_sym_989, aux_sym_4691]
      · intro v
        rw [← h_step_44875 v]
        simp [aux_sym_425, aux_sym_4, finset_eq_lem_63, eq_of_valuation_lem_444 v hζ, max_comm, max_left_comm]
      · rw [hF.1, ← h_step_44532]; exact max_le (le_max_left _ _) hF.2.1
      · rw [← hnb, ← h_step_44532]; exact hI.1
    · refine ⟨![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1], 11, ⟨aux_sym_3657, aux_sym_9068.symm⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 0 ^ 8 - b 2 ^ 8) * hζ - h_step_36039
      · intro i; fin_cases i <;> simp [aux_sym_989, aux_sym_4691]
      · intro v
        rw [← h_step_44875 v]
        simp [aux_sym_4, finset_eq_lem_63, eq_of_valuation_lem_444 v hζ, max_comm, max_left_comm]
      · rw [hF.2.2.1, ← h_step_44532]; exact max_le (le_max_left _ _) hF.2.2.2
      · rw [← hnb, ← h_step_44532]; exact hI.2

theorem alg_hom_le_of_derivation_lem_4 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (hB : AuxNs203 S a (algebraMap K F z) X)
    (h_step_34892 : S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_18919 : ¬ ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1)
    (aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 a) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k = aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * aux_sym_4 (S.w d) a ^ k ≤ max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h3 := eq_of_valuation_alg_hom_lem_3 S.aux_sym_6643 a hs.ne z hz h_step_18919
  obtain ⟨aux_sym_5270, aux_sym_6142⟩ := eq_of_valuation_derivation_lem_324 D S.aux_sym_6643 S.δ0 a
  have hg0 : S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 a)) * aux_sym_4 S.aux_sym_6643 a = aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) := by
    rw [aux_sym_9403, aux_sym_6142, eq_of_valuation_derivation_lem_150, eq_of_valuation_lem_278, mul_comm]
  refine ⟨valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 a), 1, one_pos, by rw [pow_one]; exact hg0, ?_⟩
  have h_step_1003 := le_of_derivation_lem_82 S a _ X hB hno h_step_18919
  refine aux_le_lem_1249 S a (fun d => max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X)) _ 1 ?_
  intro d
  obtain ⟨q, hq⟩ := alg_hom_eq_of_derivation_lem_32 hC hT K F D S a z hz hs hno h_step_18919 d
  obtain ⟨c, m, ⟨k, rfl⟩, hE, hc, h_step_48919, hT', hW⟩ := valuation_alg_hom_ne_zero_of_derivation_lem hR K F D S a z hz hs h3 q aux_sym_5270
  have hu : ∀ v : Valuation F Γ, v (algebraMap K F z ^ m) = 1 := fun v => by
    rw [map_pow, eq_of_valuation_lem_444 v hζ, one_pow]
  obtain ⟨H, h_step_6656, h_step_43708⟩ := le_of_derivation_lem_133 S a (aux_sym_634 aux_sym_5270 a) _ _ (hu _) (fun _ => hu _) hE hc (h_step_48919 _)
    (fun _ => h_step_48919 _) hT' hW d
  refine ⟨H, ?_, ?_⟩
  · rw [pow_one, h_step_6656, hq]
    refine le_trans ?_ (le_max_left _ _)
    unfold finsetDef_69
    exact Finset.le_sup (f := fun k => aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k (aux_sym_78 a (algebraMap K F z) q)))
      (Finset.mem_univ k)
  · have h1 : S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 a) - H) * aux_sym_4 S.aux_sym_6643 a <
        S.aux_sym_6643 (valuationDerivationDef_6 D S.aux_sym_6643 S.δ0 (aux_sym_634 aux_sym_5270 a)) * aux_sym_4 S.aux_sym_6643 a :=
      calc _ ≤ _ := h_step_43708
        _ ≤ S.aux_sym_6643 2 * X := mul_le_mul' le_rfl h_step_1003
        _ < _ := by rw [hg0]; exact h_step_34892
    exact lt_of_mul_lt_mul_right' h1

theorem aux_sym_198 : AuxNs297 → Choice → auxDef_34 → ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ),
    z ^ 8 = -1 → aux_sym_9970 D a → AuxNs203 S a (algebraMap K F z) X →
    S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) →
    (∀ d, aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) →
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.aux_sym_6643 g * aux_sym_4 S.aux_sym_6643 a ^ k = aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * aux_sym_4 (S.w d) a ^ k ≤ max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X) := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB h_step_34892 hmax
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  by_cases h_step_12408 : ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)
  · obtain ⟨q, hq⟩ := h_step_12408
    have aux_sym_9403 := ((hC K F D S.aux_sym_6643 S.δ0 a _ S.small S.aux_sym_1668 hζ hs q).2 hq).2.1
    by_cases h_step_47722 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2
    · rw [auxDef_5415, if_pos h_step_47722] at aux_sym_9403
      exact alg_hom_le_of_derivation_lem_23 hR hC hT K F D S a z X hz hs hB h_step_34892 hmax q hq h_step_47722 aux_sym_9403
    · rw [auxDef_5415, if_neg h_step_47722] at aux_sym_9403
      exact alg_hom_le_of_derivation_lem_3 hR hC hT K F D S a z X hz hs hB h_step_34892 hmax q hq h_step_47722 aux_sym_9403
  · by_cases h2 : ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1
    · have aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) h2.choose) := by
        rw [aux_sym_261, dif_neg h_step_12408, dif_pos h2]
      exact alg_hom_le_of_derivation_lem_25 hR hC hT K F D S a z X hz hs hB h_step_34892 hmax h_step_12408 h2.choose h2.choose_spec aux_sym_9403
    · have aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 a := by
        rw [aux_sym_261, dif_neg h_step_12408, dif_neg h2]
      exact alg_hom_le_of_derivation_lem_4 hR hC hT K F D S a z X hz hs hB h_step_34892 hmax h_step_12408 h2 aux_sym_9403

end AuxNs1521

theorem AuxNs1521 : AuxStruct28 auxDef_11537 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB h_step_34892 hmax
  obtain ⟨g, k, hk, hg, hd⟩ := AuxNs1521.aux_sym_198 hR hC hT K F D S a z X hz hs hB h_step_34892 hmax
  have aux_sym_1338 : aux_sym_9748 (S.aux_sym_6643 2 * X) = 0 := by
    have h2 : aux_sym_9748 (S.aux_sym_6643 2) = 0 := S.aux_sym_4058 2
    have hX : aux_sym_9748 X = 0 := hB.2.1
    by_cases h : S.aux_sym_6643 2 = 0
    · simp [h, aux_sym_9748]
    · have hm : S.aux_sym_6643 2 * X ≠ 0 := mul_ne_zero h hB.1
      unfold aux_sym_9748 at h2 hX ⊢
      rw [dif_neg h] at h2
      rw [dif_neg hB.1] at hX
      rw [dif_neg hm]
      have : WithZero.unzero hm = WithZero.unzero h * WithZero.unzero hB.1 := by
        apply WithZero.coe_injective; simp
      rw [this, toAdd_mul]
      simp only [ofLex_add, Prod.snd_add, neg_add] at *
      omega
  rw [← hg] at h_step_34892 hmax ⊢
  exact AuxNs1521.eq_of_derivation_lem_116 S a hs.ne _ _ g k hk aux_sym_1338 h_step_34892 hmax hd

end aux_sym_5167.aux_sym_4461
