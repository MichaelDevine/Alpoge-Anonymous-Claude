import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace ValuationDerivationNs9

theorem aux_sym_2123 (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    conv_lhs => rw [← WithZero.coe_unzero h]
    rfl

theorem aux_eq_lem_8246 (r : ℝ) (n : ℤ) :
    aux_sym_6360 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold aux_sym_6360
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem aux_eq_lem_14510 (r : ℝ) (n : ℤ) :
    aux_sym_9748 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold aux_sym_9748
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem aux_iff_lem_1424 : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, aux_sym_9748 γ = 0 → φ γ = γ) ∧
    ∀ a b : Γ, aux_sym_6360 a = aux_sym_6360 b → (a = 0 ↔ b = 0) → φ a = φ b := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    have hxy' := Multiplicative.toAdd_le.mpr hxy
    rw [← Multiplicative.toAdd_le]
    show (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)) : ℝ ×ₗ ℤ) ≤
      toLex ((ofLex (Multiplicative.toAdd y)).1, (0 : ℤ))
    rw [Prod.Lex.toLex_le_toLex']
    exact ⟨Prod.Lex.monotone_fst (Multiplicative.toAdd x) (Multiplicative.toAdd y) hxy',
      fun _ => le_rfl⟩
  have aux_sym_1068 : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_⟩
  · rcases aux_sym_2123 γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [aux_eq_lem_14510] at hγ
      have hn : n = 0 := by omega
      rw [aux_sym_1068, hn]
  · rcases aux_sym_2123 a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases aux_sym_2123 b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [aux_eq_lem_8246, aux_eq_lem_8246] at hab
        rw [aux_sym_1068, aux_sym_1068, hab]

theorem of_derivation_lem_270 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 ∧ S.aux_sym_6643 2 < 1 ∧
      ∀ v : Fin 4 → F, aux_sym_6 D S.aux_sym_6643 v < aux_sym_2 D S.aux_sym_6643 v → aux_sym_6 D (S.w d) v < aux_sym_2 D (S.w d) v := by
  obtain ⟨φ, h_step_32964, h_step_39543, h_step_29361⟩ := aux_iff_lem_1424
  have hw : ∀ g, φ (S.w d g) = S.aux_sym_6643 g := by
    intro g
    rw [h_step_29361 (S.w d g) (S.aux_sym_6643 g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact h_step_39543 _ (S.aux_sym_4058 g)
  have h2 : S.w d 2 = S.aux_sym_6643 2 := by
    have hc := S.const d 2
    rw [map_ofNat] at hc
    rw [← h_step_39543 _ hc, hw]
  have hs : S.aux_sym_6643 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  refine ⟨h2 ▸ hs, hs, fun v aux_sym_6589 => ?_⟩
  have aux_sym_989 : (⊥ : Γ) = 0 := rfl
  have hbot : φ ⊥ = ⊥ := by rw [aux_sym_989, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => h_step_32964.map_sup x y
  have hnA : φ (aux_sym_4 (S.w d) v) = aux_sym_4 S.aux_sym_6643 v := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_4
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (v i)
  have hpp : ∀ i j, φ (pp D (S.w d) v i j) = pp D S.aux_sym_6643 v i j := by
    intro i j
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (aux_sym_2 D (S.w d) v) = aux_sym_2 D S.aux_sym_6643 v := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (aux_sym_6 D (S.w d) v) = aux_sym_6 D S.aux_sym_6643 v := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [hsup, hpp, hpp]
  by_contra h
  have hle := h_step_32964 (not_lt.mp h)
  rw [hep, hnn] at hle
  exact absurd aux_sym_6589 (not_lt.mpr hle)

theorem of_derivation_lem_133 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_4775 D δ' g h - aux_sym_4775 D δ g h =
      ((δ' g - δ g - φ * D g) / g * aux_sym_165 D h - (δ' h - δ h - φ * D h) / h * aux_sym_165 D g) / 2 := by
  unfold aux_sym_4775 symbol aux_sym_165
  rw [← sub_div]
  congr 1
  field_simp
  ring

theorem le_of_derivation_lem_76 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (d : S.Dir) (g h : F) :
    S.aux_sym_6643 (aux_sym_4775 D (S.δ d) g h - aux_sym_4775 D S.δ0 g h) ≤ max (S.aux_sym_6643 (aux_sym_165 D g)) (S.aux_sym_6643 (aux_sym_165 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  by_cases hg : g = 0
  · simp [hg, aux_sym_4775, symbol]
  by_cases hh : h = 0
  · simp [hh, aux_sym_4775, symbol]
  by_cases h2 : (2 : F) = 0
  · rw [of_derivation_lem_133 K F D S.δ0 (S.δ d) φ g h hg hh, h2, div_zero, map_zero]
    exact zero_le
  have aux_sym_5848 : 0 < S.aux_sym_6643 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
  have he : ∀ x : F, x ≠ 0 → S.aux_sym_6643 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.aux_sym_6643 2 := by
    intro x hx
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact hφ x
  rw [of_derivation_lem_133 K F D S.δ0 (S.δ d) φ g h hg hh, map_div₀, div_le_iff₀ aux_sym_5848]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he g hg) (le_max_right _ _)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he h hh) (le_max_left _ _)

theorem aux_iff_lem_2095 : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → aux_sym_6360 x = aux_sym_6360 y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → aux_sym_6360 x = aux_sym_6360 y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ), aux_sym_6360 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold aux_sym_6360
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem prod_eq_of_valuation_derivation_lem_6 {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) (X : F) :
    ρ (aux_sym_2 D w v) = ρ (aux_sym_2 D w' v) ∧
      ρ (w ((∏ i, v i) * X ^ 7) / aux_sym_4 w v ^ 4) = ρ (w' ((∏ i, v i) * X ^ 7) / aux_sym_4 w' v ^ 4) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (aux_sym_4 w v) = ρ (aux_sym_4 w' v) := by
    unfold aux_sym_4; rw [hsup, hsup]; congr 1; funext i; exact hw _
  refine ⟨?_, ?_⟩
  · unfold aux_sym_2; rw [hsup, hsup]; congr 1; funext c
    simp only [Function.comp, pp, map_div₀, map_pow, hn, hw]
  · rw [map_div₀, map_div₀, map_pow, map_pow, hn, hw]

theorem prod_le_of_valuation_derivation_lem_3 {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (X : F)
    (h : w X ≤ max (w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 2 / v 3)))) :
    w ((∏ i, v i) * X ^ 7) / aux_sym_4 w v ^ 4 ≤ aux_sym_2 D w v := by
  have hn : ∀ i, w (v i) ≤ aux_sym_4 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hpe : ∀ i j, pp D w v i j ≤ aux_sym_2 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  by_cases hN : aux_sym_4 w v = 0
  · rw [hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have hN2 : (0 : Γ) < aux_sym_4 w v ^ 2 := pow_pos (zero_lt_iff.2 hN) 2
  have hq : ∀ a b, w (v a) * w (v b) / aux_sym_4 w v ^ 2 ≤ 1 := fun a b =>
    (div_le_one₀ hN2).2 (by rw [sq]; exact mul_le_mul' (hn a) (hn b))
  have h4 : aux_sym_4 w v ^ 4 = aux_sym_4 w v ^ 2 * aux_sym_4 w v ^ 2 := by rw [← pow_add]
  rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  rcases le_total (w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 2 / v 3))) with h1 | h1
  · rw [max_eq_right h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / aux_sym_4 w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (aux_sym_165 D (v 2 / v 3)) ^ 7 / aux_sym_4 w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 2 3 * (w (v 0) * w (v 1) / aux_sym_4 w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 2 3 * 1 := mul_le_mul_right (hq 0 1) _
      _ ≤ aux_sym_2 D w v := by rw [mul_one]; exact hpe 2 3
  · rw [max_eq_left h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / aux_sym_4 w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (aux_sym_165 D (v 1 / v 3)) ^ 7 / aux_sym_4 w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 1 3 * (w (v 0) * w (v 2) / aux_sym_4 w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 1 3 * 1 := mul_le_mul_right (hq 0 2) _
      _ ≤ aux_sym_2 D w v := by rw [mul_one]; exact hpe 1 3

theorem eq_of_derivation_lem_516 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    aux_sym_6360 (max (aux_sym_2 D (S.w d) v) (aux_sym_7353 D (S.w d) (S.δ d) v)) = aux_sym_6360 (max (aux_sym_2 D S.aux_sym_6643 v) (aux_sym_7353 D S.aux_sym_6643 S.δ0 v)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := aux_iff_lem_2095
  apply hlg
  have hw : ∀ g, ρ (S.w d g) = ρ (S.aux_sym_6643 g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have hw0 : ∀ g, ρ (S.aux_sym_6643 g) = ρ (S.aux_sym_6643 g) := fun _ => rfl
  set aux_sym_2679 := aux_sym_4775 D S.δ0 (v 1 / v 3) (v 2 / v 3) with h_step_54353
  set h_step_52653 := aux_sym_4775 D (S.δ d) (v 1 / v 3) (v 2 / v 3) with h_step_37235
  have h_step_4516 : aux_sym_7353 D (S.w d) (S.δ d) v = S.w d ((∏ i, v i) * h_step_52653 ^ 7) / aux_sym_4 (S.w d) v ^ 4 := rfl
  have hj0 : aux_sym_7353 D S.aux_sym_6643 S.δ0 v = S.aux_sym_6643 ((∏ i, v i) * aux_sym_2679 ^ 7) / aux_sym_4 S.aux_sym_6643 v ^ 4 := rfl
  obtain ⟨he, h_step_30343⟩ := prod_eq_of_valuation_derivation_lem_6 D ρ hm (S.w d) S.aux_sym_6643 hw v h_step_52653
  rw [hm.map_max, hm.map_max, he, h_step_4516, h_step_30343, hj0]
  have hB : S.aux_sym_6643 (h_step_52653 - aux_sym_2679) ≤ max (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (aux_sym_165 D (v 2 / v 3))) :=
    le_of_derivation_lem_76 K F D S d (v 1 / v 3) (v 2 / v 3)
  by_cases hc : max (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (aux_sym_165 D (v 2 / v 3))) < S.aux_sym_6643 aux_sym_2679
  · have hx : S.aux_sym_6643 h_step_52653 = S.aux_sym_6643 aux_sym_2679 := by
      have := Valuation.map_add_eq_of_lt_left S.aux_sym_6643 (lt_of_le_of_lt hB hc)
      rwa [add_sub_cancel] at this
    rw [map_mul, map_mul, map_pow, map_pow, hx]
  · push Not at hc
    have hd : S.aux_sym_6643 h_step_52653 ≤ max (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (aux_sym_165 D (v 2 / v 3))) := by
      have := Valuation.map_add S.aux_sym_6643 aux_sym_2679 (h_step_52653 - aux_sym_2679)
      rw [add_sub_cancel] at this
      exact this.trans (max_le hc hB)
    rw [max_eq_left (hm (prod_le_of_valuation_derivation_lem_3 D S.aux_sym_6643 v h_step_52653 hd)),
      max_eq_left (hm (prod_le_of_valuation_derivation_lem_3 D S.aux_sym_6643 v aux_sym_2679 hc))]

theorem aux_eq_lem_7395 (γ : Γ) (n : ℕ) (hn : n ≠ 0) : aux_sym_6360 (γ ^ n) = n * aux_sym_6360 γ := by
  by_cases h : γ = 0
  · subst h; simp [aux_sym_6360, zero_pow hn]
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [← WithZero.coe_pow]
    simp [aux_sym_6360, toAdd_pow]

theorem aux_eq_lem_7276 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_6360 (max a b) = max (aux_sym_6360 a) (aux_sym_6360 b) := by
  have key : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → x ≤ y → aux_sym_6360 x ≤ aux_sym_6360 y := by
    intro x y hx hy hxy
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    simp only [aux_sym_6360, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (key a b ha hb h)]
  · rw [max_eq_left h, max_eq_left (key b a hb ha h)]

theorem finset_eq_lem_61 (f : Fin 4 → Γ) (hf : ∀ k, f k ≠ 0) :
    aux_sym_6360 (Finset.univ.sup f) = max (aux_sym_6360 (f 0)) (max (aux_sym_6360 (f 1)) (max (aux_sym_6360 (f 2)) (aux_sym_6360 (f 3)))) := by
  have hs : Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k <;> simp
    · simp only [max_le_iff]
      exact ⟨Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _),
        Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _)⟩
  have aux_sym_8036 : ∀ a b : Γ, a ≠ 0 → max a b ≠ 0 := fun a b ha h =>
    ha (le_antisymm (h ▸ le_max_left a b) zero_le')
  rw [hs, aux_eq_lem_7276 (hf 0) (aux_sym_8036 _ _ (hf 1)), aux_eq_lem_7276 (hf 1) (aux_sym_8036 _ _ (hf 2)),
    aux_eq_lem_7276 (hf 2) (hf 3)]

theorem aux_sym_8937 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem eq_of_valuation_derivation_lem_332 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [aux_sym_8937]; rfl
  unfold aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem ne_zero_of_valuation_derivation_lem_25 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) : aux_sym_2 D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.aux_sym_8187
  have hij : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hom : aux_sym_165 D (u i / u j) ≠ 0 := div_ne_zero h hij
  have hnA : aux_sym_4 w u ≠ 0 := by
    intro h0
    have : w (u 0) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_antisymm this zero_le')
  have hpp : pp D w u i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hnA)
    exact (Valuation.ne_zero_iff w).mpr
      (mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ hom))
  intro h0
  have : pp D w u i j ≤ aux_sym_2 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  rw [h0] at this
  exact hpp (le_antisymm this zero_le')

theorem finset_of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k =>
        max (aux_sym_2 D w (u ∘ Equiv.swap 0 k)) (aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) := by
  simp only [eq_of_valuation_derivation_lem_332]
  rw [show (fun k : Fin 4 => max (aux_sym_2 D w u) (aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k))) =
      (fun _ : Fin 4 => aux_sym_2 D w u) ⊔ (fun k : Fin 4 => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) from rfl,
    Finset.sup_sup, Finset.sup_const Finset.univ_nonempty]

theorem eq_of_derivation_lem_797 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (aux_sym_5944 : ¬ auxDef_5698 D (S.w d) u) :
    aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) = aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u) := by
  have h_step_1054 : ¬ auxDef_5698 D S.aux_sym_6643 u := by
    rintro ⟨i, hi⟩
    apply aux_sym_5944
    refine ⟨i, ?_⟩
    have h1 : aux_sym_6 D S.aux_sym_6643 (aux_sym_7863 i u) < aux_sym_2 D S.aux_sym_6643 (aux_sym_7863 i u) := by
      rw [show aux_sym_7863 i u = u ∘ Equiv.swap 1 i.succ from rfl, eq_of_valuation_derivation_lem_332]; exact hi
    have h2 := (of_derivation_lem_270 K F D S d).2.2 _ h1
    rwa [show aux_sym_7863 i u = u ∘ Equiv.swap 1 i.succ from rfl, eq_of_valuation_derivation_lem_332] at h2
  have aux_sym_8036 : ∀ (w : Valuation F Γ) (δ : F → F) (k : Fin 4),
      max (aux_sym_2 D w (u ∘ Equiv.swap 0 k)) (aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ≠ 0 := by
    intro w δ k h
    rw [eq_of_valuation_derivation_lem_332] at h
    exact ne_zero_of_valuation_derivation_lem_25 D w u hu (le_antisymm (h ▸ le_max_left _ _) zero_le')
  unfold aux_sym_5734
  rw [dif_neg aux_sym_5944, dif_neg h_step_1054, aux_eq_lem_7395 _ _ (by norm_num),
    aux_eq_lem_7395 _ _ (by norm_num), finset_of_valuation_derivation_lem_4, finset_of_valuation_derivation_lem_4,
    finset_eq_lem_61 _ (aux_sym_8036 _ _), finset_eq_lem_61 _ (aux_sym_8036 _ _)]
  simp only [eq_of_derivation_lem_516 K F D S d]

def expDef_12 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (aux_sym_6360 γ)

theorem aux_eq_lem_6771 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [aux_sym_6360]

theorem aux_eq_lem_3224 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [aux_sym_9748]

theorem exp_eq_lem_64 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    expDef_12 (x : Γ) = Real.exp (ofLex (Multiplicative.toAdd x)).1 := by
  simp [expDef_12, aux_eq_lem_6771]

theorem aux_eq_zero_lem_1706 : expDef_12 0 = 0 := by simp [expDef_12]

theorem aux_le_lem_3278 (γ : Γ) : 0 ≤ expDef_12 γ := by
  unfold expDef_12; split_ifs <;> positivity

theorem aux_lt_lem_371 {γ : Γ} (h : γ ≠ 0) : 0 < expDef_12 γ := by
  simp [expDef_12, h, Real.exp_pos]

theorem aux_eq_lem_7683 (a b : Γ) :
    expDef_12 (a * b) = expDef_12 a * expDef_12 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [expDef_12]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [expDef_12]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [exp_eq_lem_64, toAdd_mul, ofLex_add, Prod.fst_add, Real.exp_add]

theorem aux_eq_lem_15317 : expDef_12 1 = 1 := by
  rw [← WithZero.coe_one, exp_eq_lem_64]
  simp

theorem aux_eq_lem_4284 (a : Γ) : expDef_12 a⁻¹ = (expDef_12 a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [expDef_12]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  simp only [exp_eq_lem_64, toAdd_inv, ofLex_neg, Prod.fst_neg, Real.exp_neg]

theorem aux_eq_lem_8433 (a b : Γ) :
    expDef_12 (a / b) = expDef_12 a / expDef_12 b := by
  rw [div_eq_mul_inv, aux_eq_lem_7683, aux_eq_lem_4284, div_eq_mul_inv]

theorem aux_eq_lem_14656 (a : Γ) (n : ℕ) : expDef_12 (a ^ n) = expDef_12 a ^ n := by
  induction n with
  | zero => simp [aux_eq_lem_15317]
  | succ n ih => rw [pow_succ, aux_eq_lem_7683, ih, pow_succ]

theorem aux_mono_lem_81 : Monotone expDef_12 := by
  intro a b h
  rcases eq_or_ne a 0 with rfl | ha
  · rw [aux_eq_zero_lem_1706]; exact aux_le_lem_3278 b
  have hb : b ≠ 0 := by
    rintro rfl; exact ha (le_antisymm h zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [exp_eq_lem_64, exp_eq_lem_64]
  exact Real.exp_le_exp.2 (Prod.Lex.monotone_fst _ _ (WithZero.coe_le_coe.1 h))

theorem aux_eq_lem_13404 (a b : Γ) :
    expDef_12 (max a b) = max (expDef_12 a) (expDef_12 b) :=
  aux_mono_lem_81.map_max

theorem aux_eq_lem_3236 (a b : Γ) :
    expDef_12 (min a b) = min (expDef_12 a) (expDef_12 b) :=
  aux_mono_lem_81.map_min

theorem aux_lt_lem_501 {a b : Γ} (h : a < b) (ho : aux_sym_9748 a = aux_sym_9748 b) :
    expDef_12 a < expDef_12 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [aux_eq_zero_lem_1706]; exact aux_lt_lem_371 hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [aux_eq_lem_3224, aux_eq_lem_3224, neg_inj] at ho
  rw [exp_eq_lem_64, exp_eq_lem_64]
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.1 h
  rcases Prod.Lex.lt_iff.1 hxy with h1 | ⟨-, h2⟩
  · exact Real.exp_lt_exp.2 h1
  · exact absurd ho (ne_of_lt h2)

theorem log_eq_lem_110 (a : Γ) : aux_sym_6360 a = Real.log (expDef_12 a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [aux_sym_6360, expDef_12]
  · simp [expDef_12, ha]

theorem finset_eq_lem_75 {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → Γ)
    (h : ∀ i, expDef_12 (f i) = expDef_12 (g i)) :
    expDef_12 (Finset.univ.sup f) = expDef_12 (Finset.univ.sup g) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
  apply le_antisymm
  · rw [hi, h i]
    exact aux_mono_lem_81 (Finset.le_sup (f := g) (Finset.mem_univ i))
  · rw [hj, ← h j]
    exact aux_mono_lem_81 (Finset.le_sup (f := f) (Finset.mem_univ j))

theorem eq_of_derivation_lem_497 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) :
    expDef_12 (S.w d g) = expDef_12 (S.aux_sym_6643 g) := by
  by_cases hg : g = 0
  · simp [hg]
  · have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h2 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    simp only [expDef_12, if_neg h1, if_neg h2, S.size d g]

theorem lt_of_derivation_lem_91 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) {g h : F} (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) :
    expDef_12 (S.aux_sym_6643 g) < expDef_12 (S.aux_sym_6643 h) :=
  aux_lt_lem_501 hgh ((S.aux_sym_4058 g).trans (S.aux_sym_4058 h).symm)

theorem eq_of_valuation_lem_123 {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, expDef_12 (w g) = expDef_12 (w' g))
    (u : Fin 4 → F) : expDef_12 (aux_sym_4 w u) = expDef_12 (aux_sym_4 w' u) :=
  finset_eq_lem_75 _ _ fun i => hw (u i)

theorem eq_of_valuation_derivation_lem_196 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, expDef_12 (w g) = expDef_12 (w' g))
    (u : Fin 4 → F) (i j : Fin 4) :
    expDef_12 (pp D w u i j) = expDef_12 (pp D w' u i j) := by
  unfold pp
  rw [aux_eq_lem_8433, aux_eq_lem_8433, aux_eq_lem_14656, aux_eq_lem_14656, hw,
    eq_of_valuation_lem_123 w w' hw]

theorem eq_of_valuation_derivation_lem_219 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, expDef_12 (w g) = expDef_12 (w' g))
    (u : Fin 4 → F) : expDef_12 (aux_sym_2 D w u) = expDef_12 (aux_sym_2 D w' u) :=
  finset_eq_lem_75 _ _ fun c => eq_of_valuation_derivation_lem_196 D w w' hw u c.1 c.2

theorem eq_of_valuation_derivation_lem_306 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, expDef_12 (w g) = expDef_12 (w' g))
    (u : Fin 4 → F) : expDef_12 (aux_sym_6 D w u) = expDef_12 (aux_sym_6 D w' u) := by
  unfold aux_sym_6
  rw [aux_eq_lem_13404, aux_eq_lem_13404, eq_of_valuation_derivation_lem_196 D w w' hw, eq_of_valuation_derivation_lem_196 D w w' hw]

theorem eq_of_valuation_lem_42 {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, expDef_12 (w g) = expDef_12 (w' g))
    (u : Fin 4 → F) : expDef_12 (aux_sym_43 w u) = expDef_12 (aux_sym_43 w' u) := by
  unfold aux_sym_43
  simp only [aux_eq_lem_8433, aux_eq_lem_3236, aux_eq_lem_13404, hw, eq_of_valuation_lem_123 w w' hw]

theorem prod_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h : aux_sym_7087 D w u) :
    expDef_12 (aux_sym_5278 D w δ u) =
      max (max ((expDef_12 (aux_sym_2 D w u) * expDef_12 (aux_sym_6 D w u)) ^ 7)
        (((expDef_12 (w (u 0 + u 1)) / expDef_12 (aux_sym_4 w u)) ^ 7 *
          expDef_12 (aux_sym_2 D w u) ^ 2 / expDef_12 (aux_sym_43 w u) ^ 5) ^ 7))
      (max ((expDef_12 (aux_sym_43 w u) * expDef_12 (aux_sym_2 D w u)) ^ 6 *
          (expDef_12 (w (∏ i, u i)) * expDef_12 (w (aux_sym_8883 D δ u)) ^ 7 *
            expDef_12 (aux_sym_4 w u) ^ 3) ^ 8)
        ((expDef_12 (w (∏ i, u i)) * expDef_12 (w (aux_sym_8883 D δ u)) ^ 7 *
            expDef_12 (aux_sym_4 w u) ^ 3) ^ 14)) := by
  simp only [aux_sym_5278, aux_sym_6248, if_pos h, map_mul, map_pow, aux_eq_lem_13404, aux_eq_lem_7683,
    aux_eq_lem_14656, aux_eq_lem_8433]

theorem of_derivation_lem_181 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) :
    (u 0 + u 1) * aux_sym_165 D ((u 0 + u 1) / u 3) =
      u 0 * aux_sym_165 D (u 0 / u 1) + (u 0 + u 1) * aux_sym_165 D (u 1 / u 3) := by
  simp only [aux_sym_165, Derivation.leibniz_div, smul_eq_mul, map_add]
  field_simp
  ring

theorem eq_of_derivation_lem_698 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) (hs : u 0 + u 1 + u 2 + u 3 = 0) :
    (u 0 + u 1) * aux_sym_165 D ((u 0 + u 1) / u 3) = -(u 2 * aux_sym_165 D (u 2 / u 3)) := by
  have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hs
  rw [e] at hb ⊢
  simp only [aux_sym_165, Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem aux_le_lem_6182 (E n s t Y : ℝ) (hn : 0 ≤ n) (h_step_23960 : n ≤ E) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (aux_sym_799 : t ≤ 1) (hY : 0 ≤ Y) (h_step_9368 : Y ≤ max (t ^ 7 * s * E) n) :
    max ((s * E) ^ 6 * Y ^ 8) (Y ^ 14) ≤ max ((E * n) ^ 7) ((t ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
  have hE : 0 ≤ E := hn.trans h_step_23960
  rcases le_max_iff.1 h_step_9368 with h | h
  · have h_step_1224 : t ^ 56 ≤ t ^ 49 := pow_le_pow_of_le_one ht aux_sym_799 (by norm_num)
    have h_step_13662 : t ^ 98 ≤ t ^ 49 := pow_le_pow_of_le_one ht aux_sym_799 (by norm_num)
    refine le_max_of_le_right (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (s * E) ^ 6 * (t ^ 7 * s * E) ^ 8 := by gcongr
        _ = t ^ 56 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
    · calc Y ^ 14 ≤ (t ^ 7 * s * E) ^ 14 := by gcongr
        _ = t ^ 98 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
  · refine le_max_of_le_left (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (1 * E) ^ 6 * n ^ 8 := by gcongr
        _ = E ^ 6 * n * n ^ 7 := by ring
        _ ≤ E ^ 6 * E * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring
    · calc Y ^ 14 ≤ n ^ 14 := by gcongr
        _ = n ^ 7 * n ^ 7 := by ring
        _ ≤ E ^ 7 * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring

theorem aux_le_lem_6514 (a1 a3 m N B E n h_step_44176 h_step_39433 δ : ℝ) (hm : 0 < m) (hN : 0 < N) (hB : 0 < B)
    (hmN : a1 * a3 = m * N) (h_step_49527 : 0 ≤ h_step_44176) (aux_sym_6035 : 0 ≤ δ)
    (hδ : δ ≤ B / (a1 * a3) * max h_step_44176 h_step_39433) (h13 : m * N * h_step_44176 ^ 7 ≤ E * N ^ 2)
    (hq : (B * h_step_39433) ^ 7 ≤ max ((B * h_step_44176) ^ 7) (m ^ 5 * N ^ 2 * n)) :
    (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 ≤ max ((B / m) ^ 7 * (m / N) * E) n := by
  rw [hmN] at hδ ⊢
  have hX : 0 ≤ max h_step_44176 h_step_39433 := le_max_of_le_left h_step_49527
  have k : 0 < m ^ 5 * N ^ 2 := by positivity
  have aux_sym_6716 : (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (B * max h_step_44176 h_step_39433) ^ 7 / (m ^ 5 * N ^ 2) := by
    calc (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (m * N) ^ 2 * (B / (m * N) * max h_step_44176 h_step_39433) ^ 7 * N ^ 3 := by
          gcongr
      _ = (B * max h_step_44176 h_step_39433) ^ 7 / (m ^ 5 * N ^ 2) := by field_simp
  have h_step_14754 : (B * h_step_44176) ^ 7 ≤ B ^ 7 * (E * N / m) := by
    rw [mul_pow]
    gcongr
    rw [le_div_iff₀ hm]
    exact le_of_mul_le_mul_right (by linarith) hN
  have hBX : (B * max h_step_44176 h_step_39433) ^ 7 ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total h_step_44176 h_step_39433 with h | h
    · rw [max_eq_right h]; exact hq.trans (max_le_max h_step_14754 le_rfl)
    · rw [max_eq_left h]; exact le_max_of_le_left h_step_14754
  calc _ ≤ (B * max h_step_44176 h_step_39433) ^ 7 / (m ^ 5 * N ^ 2) := aux_sym_6716
    _ ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) / (m ^ 5 * N ^ 2) := by gcongr
    _ = max (B ^ 7 * (E * N / m) / (m ^ 5 * N ^ 2)) (m ^ 5 * N ^ 2 * n / (m ^ 5 * N ^ 2)) :=
        (max_div_div_right k.le _ _).symm
    _ = max ((B / m) ^ 7 * (m / N) * E) n := by
        congr 1
        · field_simp
        · field_simp

theorem eq_of_valuation_lem_477 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_4 w u = max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)

theorem aux_eq_lem_14509 (A B C aux_sym_3415 aux_sym_8376 : ℝ)
    (h : aux_sym_3415 = aux_sym_8376 ∨ (max (C * aux_sym_3415 ^ 8) (aux_sym_3415 ^ 14) ≤ max A B ∧ max (C * aux_sym_8376 ^ 8) (aux_sym_8376 ^ 14) ≤ max A B)) :
    max (max A B) (max (C * aux_sym_8376 ^ 8) (aux_sym_8376 ^ 14)) = max (max A B) (max (C * aux_sym_3415 ^ 8) (aux_sym_3415 ^ 14)) := by
  rcases h with rfl | ⟨h0, hd⟩
  · rfl
  · rw [max_eq_left h0, max_eq_left hd]

theorem aux_le_lem_10606 (a0 a1 a2 a3 B E n s N P h_step_20464 h_step_44176 h_step_27088 h_step_39433 J δ aux_sym_6612 aux_sym_3555 : ℝ)
    (ha0 : a0 = a1) (aux_sym_2090 : a2 = a3) (h1 : 0 < a1) (h3 : 0 < a3) (hB : 0 < B)
    (hN : N = max a1 a3) (hs : s = min a1 a3 / max a1 a3) (hP : P = (a1 * a3) ^ 2)
    (h13 : a1 * a3 * h_step_44176 ^ 7 / N ^ 2 ≤ E) (aux_sym_3145 : a0 * a1 * h_step_20464 ^ 7 / N ^ 2 ≤ n)
    (h23 : a2 * a3 * h_step_27088 ^ 7 / N ^ 2 ≤ n) (hn : 0 ≤ n) (h_step_23960 : n ≤ E)
    (hB1 : B ≤ a1) (aux_sym_8842 : B ≤ a3) (h_step_49527 : 0 ≤ h_step_44176) (h_step_45046 : 0 ≤ h_step_39433)
    (aux_sym_1386 : B * h_step_39433 ≤ max (a0 * h_step_20464) (B * h_step_44176)) (aux_sym_5010 : B * h_step_39433 = a2 * h_step_27088)
    (aux_sym_5952 : J ≤ max h_step_44176 h_step_39433) (hδ : δ = B * J / (a1 * a3))
    (hr0 : aux_sym_6612 ≤ δ) (hrd : aux_sym_3555 ≤ δ) (h_step_19245 : 0 ≤ aux_sym_6612) (h_step_51551 : 0 ≤ aux_sym_3555) :
    max ((s * E) ^ 6 * (P * aux_sym_6612 ^ 7 * N ^ 3) ^ 8) ((P * aux_sym_6612 ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) ∧
      max ((s * E) ^ 6 * (P * aux_sym_3555 ^ 7 * N ^ 3) ^ 8) ((P * aux_sym_3555 ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) := by
  rw [ha0] at aux_sym_3145 aux_sym_1386
  rw [aux_sym_2090] at h23 aux_sym_5010
  set m := min a1 a3 with h_step_11530
  have hm : 0 < m := lt_min h1 h3
  have h_step_7190 : 0 < N := by rw [hN]; exact lt_max_of_lt_left h1
  have hmN : a1 * a3 = m * N := by
    rw [hN, h_step_11530]
    rcases le_total a1 a3 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [← hN] at hs
  have aux_sym_6035 : 0 ≤ δ := h_step_19245.trans hr0
  have aux_sym_5513 : δ ≤ B / (a1 * a3) * max h_step_44176 h_step_39433 := by
    rw [hδ]
    calc B * J / (a1 * a3) ≤ B * max h_step_44176 h_step_39433 / (a1 * a3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_5952 hB.le) (by positivity)
      _ = B / (a1 * a3) * max h_step_44176 h_step_39433 := by ring
  have hN2 : 0 < N ^ 2 := by positivity
  rw [div_le_iff₀ hN2] at h13 aux_sym_3145 h23
  have h_step_14754 : m * N * h_step_44176 ^ 7 ≤ E * N ^ 2 := by rw [← hmN]; exact h13
  have hq : (B * h_step_39433) ^ 7 ≤ max ((B * h_step_44176) ^ 7) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total a1 a3 with h | h
    · have hm1 : m = a1 := min_eq_left h
      rcases le_max_iff.1 aux_sym_1386 with h' | h'
      · apply le_max_of_le_right
        calc (B * h_step_39433) ^ 7 ≤ (a1 * h_step_20464) ^ 7 := by gcongr
          _ = a1 ^ 5 * (a1 * a1 * h_step_20464 ^ 7) := by ring
          _ ≤ a1 ^ 5 * (n * N ^ 2) := by gcongr
          _ = m ^ 5 * N ^ 2 * n := by rw [hm1]; ring
      · exact le_max_of_le_left (by gcongr)
    · have aux_sym_1236 : m = a3 := min_eq_right h
      apply le_max_of_le_right
      rw [aux_sym_5010]
      calc (a3 * h_step_27088) ^ 7 = a3 ^ 5 * (a3 * a3 * h_step_27088 ^ 7) := by ring
        _ ≤ a3 ^ 5 * (n * N ^ 2) := by gcongr
        _ = m ^ 5 * N ^ 2 * n := by rw [aux_sym_1236]; ring
  have h_step_53674 := aux_le_lem_6514 a1 a3 m N B E n h_step_44176 h_step_39433 δ hm h_step_7190 hB hmN h_step_49527 aux_sym_6035 aux_sym_5513
    h_step_14754 hq
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one h_step_7190, hN]; exact min_le_max
  have aux_sym_799 : B / m ≤ 1 := by rw [div_le_one hm]; exact le_min hB1 aux_sym_8842
  have hT : (B / N) ^ 7 * E ^ 2 / s ^ 5 = (B / m) ^ 7 * s ^ 2 * E ^ 2 := by
    rw [hs]; field_simp
  rw [hT]
  have key : ∀ r, 0 ≤ r → r ≤ δ →
      max ((s * E) ^ 6 * (P * r ^ 7 * N ^ 3) ^ 8) ((P * r ^ 7 * N ^ 3) ^ 14) ≤
      max ((E * n) ^ 7) (((B / m) ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
    intro r hr h_step_11070
    apply aux_le_lem_6182 E n s (B / m) _ hn h_step_23960 hs0 hs1 (by positivity) aux_sym_799 (by rw [hP]; positivity)
    calc P * r ^ 7 * N ^ 3 ≤ (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 := by rw [hP]; gcongr
      _ ≤ _ := h_step_53674
      _ = max ((B / m) ^ 7 * s * E) n := by rw [hs]
  exact ⟨key aux_sym_6612 h_step_19245 hr0, key aux_sym_3555 h_step_51551 hrd⟩

theorem eq_of_derivation_lem_615 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_step_18726 : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) (h_step_43703 : aux_sym_6 D (S.w d) u < aux_sym_2 D (S.w d) u) (aux_sym_6804 : aux_sym_7087 D S.aux_sym_6643 u) :
    aux_sym_6360 (aux_sym_5278 D (S.w d) (S.δ d) u) = aux_sym_6360 (aux_sym_5278 D S.aux_sym_6643 S.δ0 u) := by
  classical
  have hw : ∀ g, expDef_12 (S.w d g) = expDef_12 (S.aux_sym_6643 g) := eq_of_derivation_lem_497 S d
  have aux_sym_8036 := hu.ne
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨-, hb1, h_step_52102⟩ := aux_sym_6804
  have h_step_3918 : aux_sym_7087 D (S.w d) u := by
    refine ⟨h_step_43703, ?_, ?_⟩
    · by_contra hc
      have h1 := aux_mono_lem_81 (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (lt_of_derivation_lem_91 S hb1) (not_lt.2 h1)
    · by_contra hc
      have h1 := aux_mono_lem_81 (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (lt_of_derivation_lem_91 S h_step_52102) (not_lt.2 h1)
  have h_step_39727 : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1) := by
    have h : u 0 = (u 0 + u 1) + -(u 1) := by ring
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h_step_23490 : S.aux_sym_6643 (u 2) = S.aux_sym_6643 (u 3) := by
    have h : u 2 = -(u 0 + u 1) + -(u 3) := by linear_combination hsum
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  rw [log_eq_lem_110, log_eq_lem_110]
  congr 1
  rw [prod_of_valuation_derivation_lem_2 D _ _ _ h_step_3918, prod_of_valuation_derivation_lem_2 D _ _ _ ⟨h_step_18726, hb1, h_step_52102⟩,
    eq_of_valuation_derivation_lem_219 D _ _ hw, eq_of_valuation_derivation_lem_306 D _ _ hw, eq_of_valuation_lem_42 _ _ hw, eq_of_valuation_lem_123 _ _ hw]
  simp only [hw]
  apply aux_eq_lem_14509
  set aux_sym_1282 := aux_sym_8883 D (S.δ d) u with h_step_4516
  set aux_sym_3336 := aux_sym_8883 D S.δ0 u with hj0
  by_cases hlt : S.aux_sym_6643 (aux_sym_1282 - aux_sym_3336) < S.aux_sym_6643 aux_sym_3336
  · left
    have h : S.aux_sym_6643 aux_sym_1282 = S.aux_sym_6643 aux_sym_3336 := by
      have e : aux_sym_1282 = aux_sym_3336 + (aux_sym_1282 - aux_sym_3336) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ hlt]
    rw [h]
  right
  rw [not_lt] at hlt
  have h_step_53974 : S.aux_sym_6643 aux_sym_1282 ≤ S.aux_sym_6643 (aux_sym_1282 - aux_sym_3336) := by
    have e : aux_sym_1282 = aux_sym_3336 + (aux_sym_1282 - aux_sym_3336) := by ring
    calc S.aux_sym_6643 aux_sym_1282 = S.aux_sym_6643 (aux_sym_3336 + (aux_sym_1282 - aux_sym_3336)) := by rw [← e]
      _ ≤ max (S.aux_sym_6643 aux_sym_3336) (S.aux_sym_6643 (aux_sym_1282 - aux_sym_3336)) := Valuation.map_add _ _ _
      _ = S.aux_sym_6643 (aux_sym_1282 - aux_sym_3336) := max_eq_right hlt
  have hr0 := aux_mono_lem_81 hlt
  have hrd := aux_mono_lem_81 h_step_53974
  have h_step_34372 := aux_mono_lem_81 (le_of_derivation_lem_76 K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
  rw [aux_eq_lem_13404] at h_step_34372
  have hdiff : aux_sym_1282 - aux_sym_3336 = (u 0 + u 1) * (aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
      aux_sym_4775 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) / (u 1 * u 3) := by
    rw [h_step_4516, hj0]; unfold aux_sym_8883; ring
  have h_step_47924 : expDef_12 (S.aux_sym_6643 (aux_sym_1282 - aux_sym_3336)) = expDef_12 (S.aux_sym_6643 (u 0 + u 1)) *
      expDef_12 (S.aux_sym_6643 (aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        aux_sym_4775 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3))) /
      (expDef_12 (S.aux_sym_6643 (u 1)) * expDef_12 (S.aux_sym_6643 (u 3))) := by
    rw [hdiff, map_div₀, map_mul, map_mul, aux_eq_lem_8433, aux_eq_lem_7683, aux_eq_lem_7683]
  have aux_sym_1386 := aux_mono_lem_81 (Valuation.map_add S.aux_sym_6643 (u 0 * aux_sym_165 D (u 0 / u 1))
    ((u 0 + u 1) * aux_sym_165 D (u 1 / u 3)))
  rw [← of_derivation_lem_181 D u (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 3) hbe] at aux_sym_1386
  simp only [map_mul, aux_eq_lem_13404, aux_eq_lem_7683] at aux_sym_1386
  have aux_sym_5010 := congrArg (fun z => expDef_12 (S.aux_sym_6643 z))
    (eq_of_derivation_lem_698 D u (aux_sym_8036 2) (aux_sym_8036 3) hbe hsum)
  simp only [map_mul, Valuation.map_neg, aux_eq_lem_7683] at aux_sym_5010
  have hpp : ∀ i j, expDef_12 (pp D S.aux_sym_6643 u i j) = expDef_12 (S.aux_sym_6643 (u i)) *
      expDef_12 (S.aux_sym_6643 (u j)) * expDef_12 (S.aux_sym_6643 (aux_sym_165 D (u i / u j))) ^ 7 /
        expDef_12 (aux_sym_4 S.aux_sym_6643 u) ^ 2 := by
    intro i j
    unfold pp
    simp only [map_mul, map_pow, aux_eq_lem_8433, aux_eq_lem_7683, aux_eq_lem_14656]
  have h13 : expDef_12 (pp D S.aux_sym_6643 u 1 3) ≤ expDef_12 (aux_sym_2 D S.aux_sym_6643 u) :=
    aux_mono_lem_81 (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4))))
  have aux_sym_3145 : expDef_12 (pp D S.aux_sym_6643 u 0 1) ≤ expDef_12 (aux_sym_6 D S.aux_sym_6643 u) :=
    aux_mono_lem_81 (le_max_left _ _)
  have h23 : expDef_12 (pp D S.aux_sym_6643 u 2 3) ≤ expDef_12 (aux_sym_6 D S.aux_sym_6643 u) :=
    aux_mono_lem_81 (le_max_right _ _)
  rw [hpp] at h13 aux_sym_3145 h23
  have h_step_34140 : expDef_12 (aux_sym_4 S.aux_sym_6643 u) =
      max (expDef_12 (S.aux_sym_6643 (u 1))) (expDef_12 (S.aux_sym_6643 (u 3))) := by
    rw [eq_of_valuation_lem_477, aux_eq_lem_13404, aux_eq_lem_13404, aux_eq_lem_13404, h_step_39727, h_step_23490,
      max_self, max_self]
  have aux_sym_4750 : expDef_12 (aux_sym_43 S.aux_sym_6643 u) = min (expDef_12 (S.aux_sym_6643 (u 1)))
      (expDef_12 (S.aux_sym_6643 (u 3))) /
        max (expDef_12 (S.aux_sym_6643 (u 1))) (expDef_12 (S.aux_sym_6643 (u 3))) := by
    unfold aux_sym_43
    rw [aux_eq_lem_8433, aux_eq_lem_3236, aux_eq_lem_13404, aux_eq_lem_13404, h_step_39727, h_step_23490,
      max_self, max_self, h_step_34140]
  have h_step_22719 : expDef_12 (S.aux_sym_6643 (∏ i, u i)) =
      (expDef_12 (S.aux_sym_6643 (u 1)) * expDef_12 (S.aux_sym_6643 (u 3))) ^ 2 := by
    rw [Fin.prod_univ_four]
    simp only [map_mul, aux_eq_lem_7683]
    rw [h_step_39727, h_step_23490]
    ring
  have hpos : ∀ g, g ≠ 0 → 0 < expDef_12 (S.aux_sym_6643 g) :=
    fun g hg => aux_lt_lem_371 ((Valuation.ne_zero_iff _).2 hg)
  exact aux_le_lem_10606 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [h_step_39727]) (by rw [h_step_23490])
    (hpos _ (aux_sym_8036 1)) (hpos _ (aux_sym_8036 3)) (hpos _ hbe) h_step_34140 aux_sym_4750 h_step_22719 h13 aux_sym_3145 h23
    (aux_le_lem_3278 _) (aux_mono_lem_81 h_step_18726.le) (aux_mono_lem_81 hb1.le)
    (aux_mono_lem_81 h_step_52102.le) (aux_le_lem_3278 _) (aux_le_lem_3278 _) aux_sym_1386 aux_sym_5010 h_step_34372 h_step_47924
    hr0 hrd (aux_le_lem_3278 _) (aux_le_lem_3278 _)

theorem aux_sym_8691 (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    exact (WithZero.coe_unzero h).symm

theorem aux_eq_lem_7347 (r : ℝ) (n : ℤ) :
    aux_sym_6360 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold aux_sym_6360
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem aux_eq_lem_16487 (r : ℝ) (n : ℤ) :
    aux_sym_9748 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem aux_iff_lem_74 : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, aux_sym_9748 γ = 0 → φ γ = γ) ∧
    (∀ a b : Γ, aux_sym_6360 a = aux_sym_6360 b → (a = 0 ↔ b = 0) → φ a = φ b) ∧ ∀ γ, aux_sym_6360 (φ γ) = aux_sym_6360 γ := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) ≤ Multiplicative.ofAdd (toLex (_, (0 : ℤ)))
    rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex']
    have h1 : (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1 :=
      Prod.Lex.monotone_fst_ofLex (Multiplicative.toAdd_le.mpr hxy)
    exact ⟨h1, fun _ => le_rfl⟩
  have aux_sym_1068 : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_,
    fun γ => ?_⟩
  · rcases aux_sym_8691 γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [aux_eq_lem_16487] at hγ
      have hn : n = 0 := by omega
      rw [aux_sym_1068, hn]
  · rcases aux_sym_8691 a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases aux_sym_8691 b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [aux_eq_lem_7347, aux_eq_lem_7347] at hab
        rw [aux_sym_1068, aux_sym_1068, hab]
  · rcases aux_sym_8691 γ with h | ⟨r, n, rfl⟩
    · rw [h, map_zero]
    · rw [aux_sym_1068, aux_eq_lem_7347, aux_eq_lem_7347]

theorem aux_le_lem_3258 {a b : Γ} (h : a ≤ b) (c : Γ) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' h le_rfl

theorem aux_lem_20255 (e n b s j : Γ) (hn : n ≤ e) (hs : s ≤ 1) (hs0 : s ≠ 0) (hb : s ≤ b)
    (hj : j ≤ max (s * e) n) :
    max (max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7)) (max ((s * e) ^ 6 * j ^ 8) (j ^ 14)) =
      max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7) := by
  have h5 : s ^ 5 ≠ 0 := pow_ne_zero 5 hs0
  have ht : (s * e) ^ 14 ≤ (b ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
    have h2 : (s * e) ^ 2 = s ^ 7 * e ^ 2 / s ^ 5 := by
      rw [eq_div_iff h5]
      rw [mul_pow, mul_right_comm, ← pow_add]
    have h3 : (s * e) ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
      rw [h2]
      exact aux_le_lem_3258 (mul_le_mul' (pow_le_pow_left' hb 7) le_rfl) _
    calc (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left' h3 7
  have hr : n ^ 14 ≤ (e * n) ^ 7 := by
    calc n ^ 14 = n ^ 7 * n ^ 7 := by rw [← pow_add]
      _ ≤ e ^ 7 * n ^ 7 := mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
      _ = (e * n) ^ 7 := by rw [mul_pow]
  apply max_eq_left
  rcases le_total (s * e) n with aux_sym_7598 | aux_sym_7598
  · rw [max_eq_right aux_sym_7598] at hj
    have aux_sym_10106 : (s * e) ^ 6 * n ^ 8 ≤ (e * n) ^ 7 := by
      calc (s * e) ^ 6 * n ^ 8 = s ^ 6 * (e ^ 6 * n * n ^ 7) := by
            rw [mul_pow, show (8 : ℕ) = 1 + 7 from rfl, pow_add, pow_one]
            simp only [mul_assoc]
        _ ≤ 1 * (e ^ 6 * e * n ^ 7) :=
            mul_le_mul' ((pow_le_pow_left' hs 6).trans (one_pow 6).le)
              (mul_le_mul' (mul_le_mul' le_rfl hn) le_rfl)
        _ = (e * n) ^ 7 := by rw [one_mul, ← pow_succ, mul_pow]
    refine max_le ?_ ?_
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' hj 8)).trans aux_sym_10106)
    · exact le_max_of_le_left ((pow_le_pow_left' hj 14).trans hr)
  · rw [max_eq_left aux_sym_7598] at hj
    refine max_le ?_ ?_
    · refine le_max_of_le_right (le_trans ?_ ht)
      calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hj 8)
        _ = (s * e) ^ 14 := by rw [← pow_add]
    · exact le_max_of_le_right ((pow_le_pow_left' hj 14).trans ht)

theorem ne_zero_of_valuation_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (h0 : w (u 0) = aux_sym_4 w u)
    (hN : ¬ (w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3))) :
    aux_sym_43 w u = max (w (u 2)) (w (u 3)) / aux_sym_4 w u ∧ aux_sym_43 w u ≤ 1 ∧ aux_sym_43 w u ≠ 0 ∧
      aux_sym_43 w u ≤ w (u 0 + u 1) / aux_sym_4 w u := by
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have aux_sym_6804 : aux_sym_4 w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hM : max (w (u 2)) (w (u 3)) ≤ aux_sym_4 w u := max_le (hle 2) (hle 3)
  have h_step_42554 : w (u 1) ≤ w (u 0) := by rw [h0]; exact hle 1
  have aux_sym_9897 : aux_sym_43 w u = max (w (u 2)) (w (u 3)) / aux_sym_4 w u := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [max_eq_left h_step_42554, h0, min_eq_right hM]
  have h2 : u 2 = -(u 0 + u 1) - u 3 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hbe : max (w (u 2)) (w (u 3)) ≤ w (u 0 + u 1) := by
    by_cases h3 : w (u 3) ≤ w (u 0 + u 1)
    · refine max_le ?_ h3
      rw [h2]
      refine (Valuation.map_sub w _ _).trans (max_le ?_ h3)
      rw [Valuation.map_neg]
    · have h1 : w (u 1) ≤ w (u 0 + u 1) := by
        by_contra h1
        exact hN ⟨lt_of_not_ge h1, lt_of_not_ge h3⟩
      have h_step_44196 : w (u 0) ≤ w (u 0 + u 1) := by
        have := Valuation.map_sub w (u 0 + u 1) (u 1)
        rw [add_sub_cancel_right] at this
        exact this.trans (max_le le_rfl h1)
      rw [h0] at h_step_44196
      exact hM.trans h_step_44196
  have aux_sym_7333 : max (w (u 2)) (w (u 3)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hu.ne 2)))
      (le_max_left _ _)).ne'
  refine ⟨aux_sym_9897, ?_, ?_, ?_⟩
  · rw [aux_sym_9897]
    exact (aux_le_lem_3258 hM _).trans (div_self aux_sym_6804).le
  · rw [aux_sym_9897]
    exact div_ne_zero aux_sym_7333 aux_sym_6804
  · rw [aux_sym_9897]
    exact aux_le_lem_3258 hbe _

theorem prod_le_of_valuation_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (h0 : w (u 0) = aux_sym_4 w u)
    (aux_sym_9897 : aux_sym_43 w u = max (w (u 2)) (w (u 3)) / aux_sym_4 w u) (x : F)
    (hx : w x ≤ max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) :
    w ((∏ i, u i) * x ^ 7) / aux_sym_4 w u ^ 4 ≤ max (aux_sym_43 w u * aux_sym_2 D w u) (aux_sym_6 D w u) := by
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have aux_sym_6804 : aux_sym_4 w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have aux_sym_9796 : aux_sym_4 w u ^ 4 = aux_sym_4 w u * aux_sym_4 w u ^ 3 := by rw [pow_succ']
  have aux_sym_4271 : aux_sym_4 w u ^ 3 = aux_sym_4 w u * aux_sym_4 w u ^ 2 := by rw [pow_succ']
  have aux_sym_8200 : w ((∏ i, u i) * x ^ 7) =
      aux_sym_4 w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 := by
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0]
  rcases le_max_iff.mp hx with hx | hx
  · have hpp : pp D w u 1 3 ≤ aux_sym_2 D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have hL : w ((∏ i, u i) * x ^ 7) / aux_sym_4 w u ^ 4 =
        w (u 2) * (w (u 1) * w (u 3) * w x ^ 7) / aux_sym_4 w u ^ 3 := by
      rw [aux_sym_8200, aux_sym_9796, show aux_sym_4 w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        aux_sym_4 w u * (w (u 2) * (w (u 1) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ aux_sym_6804]
    have hR : aux_sym_43 w u * pp D w u 1 3 = max (w (u 2)) (w (u 3)) *
        (w (u 1) * w (u 3) * w (aux_sym_165 D (u 1 / u 3)) ^ 7) / aux_sym_4 w u ^ 3 := by
      unfold aux_sym_5167.aux_sym_6426.pp
      rw [aux_sym_9897, div_mul_div_comm, ← aux_sym_4271, map_mul, map_mul, map_pow]
    refine le_max_of_le_left ?_
    calc w ((∏ i, u i) * x ^ 7) / aux_sym_4 w u ^ 4 ≤ aux_sym_43 w u * pp D w u 1 3 := by
          rw [hL, hR]
          exact aux_le_lem_3258
            (mul_le_mul' (le_max_left _ _) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _
      _ ≤ aux_sym_43 w u * aux_sym_2 D w u := mul_le_mul' le_rfl hpp
  · have hL : w ((∏ i, u i) * x ^ 7) / aux_sym_4 w u ^ 4 =
        w (u 1) * (w (u 2) * w (u 3) * w x ^ 7) / aux_sym_4 w u ^ 3 := by
      rw [aux_sym_8200, aux_sym_9796, show aux_sym_4 w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        aux_sym_4 w u * (w (u 1) * (w (u 2) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ aux_sym_6804]
    have hR : pp D w u 2 3 = aux_sym_4 w u *
        (w (u 2) * w (u 3) * w (aux_sym_165 D (u 2 / u 3)) ^ 7) / aux_sym_4 w u ^ 3 := by
      unfold aux_sym_5167.aux_sym_6426.pp
      rw [aux_sym_4271, mul_div_mul_left _ _ aux_sym_6804, map_mul, map_mul, map_pow]
    refine le_max_of_le_right (le_trans ?_ (le_max_right _ _))
    rw [hL, hR]
    exact aux_le_lem_3258
      (mul_le_mul' (hle 1) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _

theorem eq_of_derivation_lem_182 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_step_18726 : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) (h_step_43703 : aux_sym_6 D (S.w d) u < aux_sym_2 D (S.w d) u) (h_step_3918 : ¬ aux_sym_7087 D (S.w d) u) (hd : S.w d (u 0) = aux_sym_4 (S.w d) u) :
    aux_sym_6360 (aux_sym_5278 D (S.w d) (S.δ d) u) = aux_sym_6360 (aux_sym_5278 D S.aux_sym_6643 S.δ0 u) := by
  obtain ⟨φ, h_step_32964, h_step_39543, h_step_29361, h_step_17419⟩ := aux_iff_lem_74
  have hw : ∀ g, φ (S.w d g) = S.aux_sym_6643 g := by
    intro g
    rw [h_step_29361 (S.w d g) (S.aux_sym_6643 g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact h_step_39543 _ (S.aux_sym_4058 g)
  have aux_sym_989 : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le'
  have hbot : φ ⊥ = ⊥ := by rw [aux_sym_989, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => h_step_32964.map_sup x y
  have hnA : φ (aux_sym_4 (S.w d) u) = aux_sym_4 S.aux_sym_6643 u := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_4
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (u i)
  have hpp : ∀ i j, φ (pp D (S.w d) u i j) = pp D S.aux_sym_6643 u i j := by
    intro i j
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (aux_sym_2 D (S.w d) u) = aux_sym_2 D S.aux_sym_6643 u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (aux_sym_6 D (S.w d) u) = aux_sym_6 D S.aux_sym_6643 u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [h_step_32964.map_max, hpp, hpp]
  have aux_sym_9897 : φ (aux_sym_43 (S.w d) u) = aux_sym_43 S.aux_sym_6643 u := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [map_div₀, h_step_32964.map_min, h_step_32964.map_max, h_step_32964.map_max, hw, hw, hw, hw, hnA]
  have aux_sym_6653 : S.aux_sym_6643 (u 0) = aux_sym_4 S.aux_sym_6643 u := by rw [← hw, ← hnA, hd]
  have hlt : ∀ g h, S.aux_sym_6643 g < S.aux_sym_6643 h → S.w d g < S.w d h := by
    intro g h hgh
    by_contra hc
    have := h_step_32964 (not_lt.mp hc)
    rw [hw, hw] at this
    exact absurd hgh (not_lt.mpr this)
  have aux_sym_6804 : ¬ (S.aux_sym_6643 (u 0 + u 1) < S.aux_sym_6643 (u 1) ∧ S.aux_sym_6643 (u 0 + u 1) < S.aux_sym_6643 (u 3)) :=
    fun h => h_step_3918 ⟨h_step_43703, hlt _ _ h.1, hlt _ _ h.2⟩
  have h_step_50798 : aux_sym_6248 D (S.w d) (S.δ d) u = aux_sym_7353 D (S.w d) (S.δ d) u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248; rw [if_neg h_step_3918, if_pos hd]
  have h_step_45127 : aux_sym_6248 D S.aux_sym_6643 S.δ0 u = aux_sym_7353 D S.aux_sym_6643 S.δ0 u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248; rw [if_neg (fun h => aux_sym_6804 ⟨h.2.1, h.2.2⟩), if_pos aux_sym_6653]
  obtain ⟨aux_sym_5860, h_step_27322⟩ : ∃ aux_sym_5860, aux_sym_5860 = S.aux_sym_6643 ((∏ i, u i) *
      aux_sym_4775 D (S.δ d) (u 1 / u 3) (u 2 / u 3) ^ 7) / aux_sym_4 S.aux_sym_6643 u ^ 4 := ⟨_, rfl⟩
  obtain ⟨aux_sym_9461, h_step_35628⟩ : ∃ aux_sym_9461, aux_sym_9461 = S.aux_sym_6643 ((∏ i, u i) *
      aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3) ^ 7) / aux_sym_4 S.aux_sym_6643 u ^ 4 := ⟨_, rfl⟩
  have hjk : φ (aux_sym_7353 D (S.w d) (S.δ d) u) = aux_sym_5860 := by
    rw [h_step_27322]; unfold aux_sym_5167.aux_sym_6426.aux_sym_7353; rw [map_div₀, map_pow, hw, hnA]
  have h_step_33938 : aux_sym_7353 D S.aux_sym_6643 S.δ0 u = aux_sym_9461 := by rw [h_step_35628]; rfl
  have hz : ∀ (w : Valuation F Γ) (δ : F → F), aux_sym_5278 D w δ u =
      max (max ((aux_sym_2 D w u * aux_sym_6 D w u) ^ 7)
        (((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7))
      (max ((aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * aux_sym_6248 D w δ u ^ 8) (aux_sym_6248 D w δ u ^ 14)) := fun _ _ => rfl
  have key : φ (aux_sym_5278 D (S.w d) (S.δ d) u) = aux_sym_5278 D S.aux_sym_6643 S.δ0 u := by
    rw [hz, hz, h_step_50798, h_step_45127, h_step_33938]
    simp only [h_step_32964.map_max, map_mul, map_pow, map_div₀, hep, hnn, aux_sym_9897, hw, hnA, hjk]
    obtain ⟨h_step_48665, hs1, hsn, aux_sym_8090⟩ := ne_zero_of_valuation_derivation_lem_11 D S.aux_sym_6643 u hu aux_sym_6653 aux_sym_6804
    have hnle : aux_sym_6 D S.aux_sym_6643 u ≤ aux_sym_2 D S.aux_sym_6643 u := h_step_18726.le
    have hB := le_of_derivation_lem_76 K F D S d (u 1 / u 3) (u 2 / u 3)
    have hsplit : aux_sym_4775 D (S.δ d) (u 1 / u 3) (u 2 / u 3) = aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3) +
        (aux_sym_4775 D (S.δ d) (u 1 / u 3) (u 2 / u 3) - aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by ring
    by_cases hgt : max (S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) (S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3))) <
        S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3))
    · have heq : S.aux_sym_6643 (aux_sym_4775 D (S.δ d) (u 1 / u 3) (u 2 / u 3)) =
          S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by
        rw [hsplit]
        exact Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hB hgt)
      rw [h_step_27322, h_step_35628, map_mul, map_mul, map_pow, map_pow, heq]
    · have h_step_34619 := not_lt.mp hgt
      have h_step_27260 : S.aux_sym_6643 (aux_sym_4775 D (S.δ d) (u 1 / u 3) (u 2 / u 3)) ≤
          max (S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) (S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3))) := by
        rw [hsplit]
        exact (Valuation.map_add _ _ _).trans (max_le h_step_34619 hB)
      have aux_sym_1012 := h_step_27322 ▸ prod_le_of_valuation_derivation_lem_6 D S.aux_sym_6643 u hu aux_sym_6653 h_step_48665 _ h_step_27260
      have h_step_37854 := h_step_35628 ▸ prod_le_of_valuation_derivation_lem_6 D S.aux_sym_6643 u hu aux_sym_6653 h_step_48665 _ h_step_34619
      rw [aux_lem_20255 _ _ _ _ _ hnle hs1 hsn aux_sym_8090 aux_sym_1012,
        aux_lem_20255 _ _ _ _ _ hnle hs1 hsn aux_sym_8090 h_step_37854]
  rw [← h_step_17419, key]

theorem aux_eq_lem_15821 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [aux_sym_6360]

theorem aux_eq_lem_8172 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [aux_sym_9748]

theorem aux_eq_lem_15599 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, aux_eq_lem_15821, aux_eq_lem_15821, aux_eq_lem_15821, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem aux_eq_lem_5284 (x : Γ) : aux_sym_6360 x⁻¹ = -aux_sym_6360 x := by
  by_cases hx : x = 0
  · simp [hx, aux_sym_6360]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, aux_eq_lem_15821, aux_eq_lem_15821, toAdd_inv, ofLex_neg, Prod.fst_neg]

theorem aux_eq_lem_7325 (x : Γ) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  by_cases hx : x = 0
  · rcases n with _ | n
    · rw [pow_zero, ← WithZero.coe_one, aux_eq_lem_15821]
      simp
    · simp [hx, aux_sym_6360]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_pow, aux_eq_lem_15821, aux_eq_lem_15821, toAdd_pow]
  simp [nsmul_eq_mul]

theorem aux_le_lem_9797 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [aux_eq_lem_15821, aux_eq_lem_15821]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h))

theorem aux_lt_lem_1004 {x y : Γ} (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  by_contra h'
  linarith [aux_le_lem_9797 hy (not_lt.1 h')]

theorem aux_eq_lem_4220 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : aux_sym_9748 x = aux_sym_9748 y)
    (h : aux_sym_6360 x = aux_sym_6360 y) : x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [aux_eq_lem_15821, aux_eq_lem_15821] at h
  rw [aux_eq_lem_8172, aux_eq_lem_8172, neg_inj] at ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h ho

theorem aux_eq_lem_6185 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (max x y) = max (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (aux_le_lem_9797 hx h)]
  · rw [max_eq_left h, max_eq_left (aux_le_lem_9797 hy h)]

theorem aux_eq_lem_15045 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (min x y) = min (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (aux_le_lem_9797 hx h)]
  · rw [min_eq_right h, min_eq_right (aux_le_lem_9797 hy h)]

def auxDef_8462 (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ aux_sym_6360 x = aux_sym_6360 y

theorem aux_lem_23593 {x x' y y' : Γ} (h : auxDef_8462 x x') (k : auxDef_8462 y y') :
    auxDef_8462 (x * y) (x' * y') := by
  refine ⟨by simp [mul_eq_zero, h.1, k.1], ?_⟩
  by_cases hx : x = 0
  · simp [hx, h.1.1 hx]
  by_cases hy : y = 0
  · simp [hy, k.1.1 hy]
  rw [aux_eq_lem_15599 hx hy, aux_eq_lem_15599 (fun e => hx (h.1.2 e)) (fun e => hy (k.1.2 e)),
    h.2, k.2]

theorem aux_lem_23417 {x x' : Γ} (h : auxDef_8462 x x') : auxDef_8462 x⁻¹ x'⁻¹ :=
  ⟨by simp [h.1], by rw [aux_eq_lem_5284, aux_eq_lem_5284, h.2]⟩

theorem aux_lem_11648 {x x' y y' : Γ} (h : auxDef_8462 x x') (k : auxDef_8462 y y') :
    auxDef_8462 (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact aux_lem_23593 h (aux_lem_23417 k)

theorem aux_lem_23661 {x x' : Γ} (h : auxDef_8462 x x') (n : ℕ) :
    auxDef_8462 (x ^ n) (x' ^ n) :=
  ⟨by simp [pow_eq_zero_iff', h.1], by rw [aux_eq_lem_7325, aux_eq_lem_7325, h.2]⟩

theorem aux_lem_7254 {x x' y y' : Γ} (h : auxDef_8462 x x') (k : auxDef_8462 y y') :
    auxDef_8462 (max x y) (max x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, max_eq_right (zero_le : (0 : Γ) ≤ y), max_eq_right (zero_le : (0 : Γ) ≤ y')]
    exact k
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, max_eq_left (zero_le : (0 : Γ) ≤ x), max_eq_left (zero_le : (0 : Γ) ≤ x')]
    exact h
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx') (le_max_left _ _))
  · rw [aux_eq_lem_6185 hx hy, aux_eq_lem_6185 hx' hy', h.2, k.2]

theorem aux_lem_24304 {x x' y y' : Γ} (h : auxDef_8462 x x') (k : auxDef_8462 y y') :
    auxDef_8462 (min x y) (min x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, min_eq_left (zero_le : (0 : Γ) ≤ y), min_eq_left (zero_le : (0 : Γ) ≤ y')]
    exact ⟨Iff.rfl, rfl⟩
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, min_eq_right (zero_le : (0 : Γ) ≤ x), min_eq_right (zero_le : (0 : Γ) ≤ x')]
    exact ⟨Iff.rfl, rfl⟩
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [aux_eq_lem_15045 hx hy, aux_eq_lem_15045 hx' hy', h.2, k.2]

theorem of_finset_lem_328 {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, auxDef_8462 (f i) (g i)) : auxDef_8462 (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact aux_lem_7254 (h a) ih


theorem of_valuation_lem_15 {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, aux_sym_6360 (v1 g) = aux_sym_6360 (v2 g)) (g : F) :
    auxDef_8462 (v1 g) (v2 g) :=
  ⟨by simp, hl g⟩

theorem of_valuation_lem_41 {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, aux_sym_6360 (v1 g) = aux_sym_6360 (v2 g)) (a : Fin 4 → F) :
    auxDef_8462 (aux_sym_4 v1 a) (aux_sym_4 v2 a) :=
  of_finset_lem_328 _ _ _ fun _ => of_valuation_lem_15 hl _

theorem of_valuation_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, aux_sym_6360 (v1 g) = aux_sym_6360 (v2 g)) (u : Fin 4 → F) :
    auxDef_8462 (aux_sym_2 D v1 u) (aux_sym_2 D v2 u) := by
  unfold aux_sym_2
  exact of_finset_lem_328 _ _ _ fun c => by
    unfold pp
    exact aux_lem_11648 (of_valuation_lem_15 hl _) (aux_lem_23661 (of_valuation_lem_41 hl _) 2)

theorem of_valuation_derivation_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, aux_sym_6360 (v1 g) = aux_sym_6360 (v2 g)) (u : Fin 4 → F) :
    auxDef_8462 (aux_sym_6 D v1 u) (aux_sym_6 D v2 u) := by
  unfold aux_sym_6 pp
  exact aux_lem_7254
    (aux_lem_11648 (of_valuation_lem_15 hl _) (aux_lem_23661 (of_valuation_lem_41 hl _) 2))
    (aux_lem_11648 (of_valuation_lem_15 hl _) (aux_lem_23661 (of_valuation_lem_41 hl _) 2))

theorem of_valuation_lem_2 {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, aux_sym_6360 (v1 g) = aux_sym_6360 (v2 g)) (u : Fin 4 → F) :
    auxDef_8462 (aux_sym_43 v1 u) (aux_sym_43 v2 u) := by
  unfold aux_sym_43
  exact aux_lem_11648 (aux_lem_24304 (aux_lem_7254 (of_valuation_lem_15 hl _)
    (of_valuation_lem_15 hl _)) (aux_lem_7254 (of_valuation_lem_15 hl _) (of_valuation_lem_15 hl _)))
    (of_valuation_lem_41 hl _)

def valuationProdDef_2 {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  w ((∏ i, aux_sym_648 u i) * m ^ 7) / aux_sym_4 w (aux_sym_648 u) ^ 4

def valuationDerivationDef_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  max (max ((aux_sym_2 D w u * aux_sym_6 D w u) ^ 7)
      (((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7))
    (max ((aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * valuationProdDef_2 u w m ^ 8) (valuationProdDef_2 u w m ^ 14))

theorem eq_of_valuation_derivation_lem_221 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F) (hN : ¬ aux_sym_7087 D w u)
    (h0 : w (u 0) ≠ aux_sym_4 w u) :
    aux_sym_5278 D w δ u = valuationDerivationDef_4 D u w (aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1)) := by
  simp only [aux_sym_5278, aux_sym_6248, hN, h0, ↓reduceIte]
  rfl

theorem of_valuation_derivation_lem_82 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, aux_sym_6360 (v1 g) = aux_sym_6360 (v2 g)) (u : Fin 4 → F)
    (m : F) : auxDef_8462 (valuationDerivationDef_4 D u v1 m) (valuationDerivationDef_4 D u v2 m) := by
  have aux_sym_5952 : auxDef_8462 (valuationProdDef_2 u v1 m) (valuationProdDef_2 u v2 m) :=
    aux_lem_11648 (of_valuation_lem_15 hl _) (aux_lem_23661 (of_valuation_lem_41 hl _) 4)
  have he := of_valuation_derivation_lem_28 D hl u
  have hs := of_valuation_lem_2 hl u
  exact aux_lem_7254 (aux_lem_7254 (aux_lem_23661 (aux_lem_23593 he
    (of_valuation_derivation_lem_26 D hl u)) 7) (aux_lem_23661 (aux_lem_11648 (aux_lem_23593
    (aux_lem_23661 (aux_lem_11648 (of_valuation_lem_15 hl _) (of_valuation_lem_41 hl _)) 7)
    (aux_lem_23661 he 2)) (aux_lem_23661 hs 5)) 7))
    (aux_lem_7254 (aux_lem_23593 (aux_lem_23661 (aux_lem_23593 hs he) 6)
    (aux_lem_23661 aux_sym_5952 8)) (aux_lem_23661 aux_sym_5952 14))

theorem eq_of_valuation_derivation_lem_237 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m = w m') :
    valuationDerivationDef_4 D u w m = valuationDerivationDef_4 D u w m' := by
  simp only [valuationDerivationDef_4, valuationProdDef_2, map_mul, map_pow, h]



theorem le_of_valuation_lem_363 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ aux_sym_4 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem lt_of_valuation_lem_71 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < aux_sym_4 w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu 0)) (le_of_valuation_lem_363 w u 0)

theorem eq_of_valuation_lem_28 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : aux_sym_4 w (aux_sym_648 u) = aux_sym_4 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> exact le_of_valuation_lem_363 w u _
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact le_of_valuation_lem_363 w (aux_sym_648 u) 2
    · exact le_of_valuation_lem_363 w (aux_sym_648 u) 3
    · exact le_of_valuation_lem_363 w (aux_sym_648 u) 0
    · exact le_of_valuation_lem_363 w (aux_sym_648 u) 1

theorem prod_eq_lem_75 {F : Type} [Field F]
    (u : Fin 4 → F) : ∏ i, aux_sym_648 u i = u 0 * u 1 * u 2 * u 3 := by
  rw [Fin.prod_univ_four]
  show u 2 * u 3 * u 0 * u 1 = _
  ring

theorem le_of_valuation_derivation_lem_149 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    valuationProdDef_2 u w (aux_sym_165 D (u 3 / u 1)) ≤ aux_sym_43 w u * aux_sym_2 D w u := by
  have hn := lt_of_valuation_lem_71 w u hu
  have hp : pp D w u 3 1 ≤ aux_sym_2 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (3, 1))
  have key : valuationProdDef_2 u w (aux_sym_165 D (u 3 / u 1)) =
      w (u 0) * w (u 2) / aux_sym_4 w u ^ 2 * pp D w u 3 1 := by
    unfold valuationProdDef_2 pp
    rw [eq_of_valuation_lem_28]
    rw [prod_eq_lem_75]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  refine mul_le_mul' ?_ hp
  unfold aux_sym_43
  have h1 : w (u 0) * w (u 2) / aux_sym_4 w u ≤ max (w (u 0)) (w (u 1)) := by
    rw [div_le_iff₀ hn]
    exact mul_le_mul' (le_max_left _ _) (le_of_valuation_lem_363 w u 2)
  have h2 : w (u 0) * w (u 2) / aux_sym_4 w u ≤ max (w (u 2)) (w (u 3)) := by
    rw [div_le_iff₀ hn, mul_comm (w (u 0))]
    exact mul_le_mul' (le_max_left _ _) (le_of_valuation_lem_363 w u 0)
  calc w (u 0) * w (u 2) / aux_sym_4 w u ^ 2 = w (u 0) * w (u 2) / aux_sym_4 w u / aux_sym_4 w u := by
        rw [pow_two, div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (le_min h1 h2) zero_le

theorem le_of_valuation_derivation_lem_201 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    valuationProdDef_2 u w (aux_sym_165 D (u 0 / u 1)) ≤ aux_sym_6 D w u := by
  have hn := lt_of_valuation_lem_71 w u hu
  have key : valuationProdDef_2 u w (aux_sym_165 D (u 0 / u 1)) =
      w (u 2) * w (u 3) / aux_sym_4 w u ^ 2 * pp D w u 0 1 := by
    unfold valuationProdDef_2 pp
    rw [eq_of_valuation_lem_28]
    rw [prod_eq_lem_75]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  have h : w (u 2) * w (u 3) / aux_sym_4 w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), pow_two]
    exact mul_le_mul' (le_of_valuation_lem_363 w u 2) (le_of_valuation_lem_363 w u 3)
  exact (mul_le_of_le_one_left' h).trans (le_max_left _ _)

theorem le_of_valuation_lem_22 {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m ≤ w m') :
    valuationProdDef_2 u w m ≤ valuationProdDef_2 u w m' := by
  unfold valuationProdDef_2
  simp only [map_mul, map_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_right (pow_le_pow_left' h 7) _) zero_le

theorem le_of_valuation_derivation_lem_337 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) :
    aux_sym_43 w u ≤ w (u 0 + u 1) / aux_sym_4 w u := by
  unfold aux_sym_43
  apply div_le_div_of_nonneg_right _ zero_le
  rcases hb with h | h
  · apply min_le_of_left_le
    refine max_le ?_ h
    have e : w (u 0) = w ((u 0 + u 1) - u 1) := by congr 1; ring
    rw [e]
    exact Valuation.map_sub_le w le_rfl h
  · apply min_le_of_right_le
    refine max_le ?_ h
    have hs := hu.eq
    simp only [Fin.sum_univ_four] at hs
    have e : w (u 2) = w (-(u 0 + u 1) - u 3) := by congr 1; linear_combination hs
    rw [e]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]) h

theorem lt_of_valuation_lem_163 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < aux_sym_43 w u := by
  unfold aux_sym_43
  refine zero_lt_iff.2 (div_ne_zero ?_ (lt_of_valuation_lem_71 w u hu).ne')
  rcases min_choice (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with e | e <;> rw [e]
  · exact ((Valuation.pos_iff w).2 (hu 0)).trans_le (le_max_left _ _) |>.ne'
  · exact ((Valuation.pos_iff w).2 (hu 2)).trans_le (le_max_left _ _) |>.ne'

theorem le_of_valuation_lem_20 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : aux_sym_43 w u ≤ 1 := by
  unfold aux_sym_43
  rw [div_le_one₀ (lt_of_valuation_lem_71 w u hu)]
  exact min_le_of_left_le (max_le (le_of_valuation_lem_363 w u 0) (le_of_valuation_lem_363 w u 1))

theorem eq_of_valuation_derivation_lem_335 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (hz : aux_sym_6 D w u < aux_sym_2 D w u) (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) (m : F)
    (hm : valuationProdDef_2 u w m ≤ aux_sym_43 w u * aux_sym_2 D w u ∨ valuationProdDef_2 u w m ≤ aux_sym_6 D w u) :
    valuationDerivationDef_4 D u w m = max ((aux_sym_2 D w u * aux_sym_6 D w u) ^ 7)
      (((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7) := by
  unfold valuationDerivationDef_4
  apply max_eq_left
  have hs1 := le_of_valuation_lem_20 w u hu.ne
  have hs0 := lt_of_valuation_lem_163 w u hu.ne
  have hst := le_of_valuation_derivation_lem_337 D w u hu hb
  have hNe := hz.le
  generalize valuationProdDef_2 u w m = j at hm ⊢
  generalize aux_sym_43 w u = s at *
  generalize aux_sym_2 D w u = e at *
  generalize aux_sym_6 D w u = N at *
  generalize w (u 0 + u 1) / aux_sym_4 w u = t at *
  rcases hm with h | h
  · have key : (s * e) ^ 14 ≤ (t ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
      rw [show (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 by rw [← pow_mul]]
      apply pow_le_pow_left'
      rw [le_div_iff₀ (pow_pos hs0 5), mul_pow, mul_right_comm, ← pow_add]
      exact mul_le_mul' (pow_le_pow_left' hst 7) le_rfl
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
          mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (s * e) ^ 14 := by rw [← pow_add]
        _ ≤ _ := key.trans (le_max_right _ _)
    · exact (pow_le_pow_left' h 14).trans (key.trans (le_max_right _ _))
  · have aux_sym_5336 : e ^ 6 * N ^ 8 ≤ (e * N) ^ 7 :=
      calc e ^ 6 * N ^ 8 = e ^ 6 * N ^ 7 * N := by rw [pow_succ N 7, mul_assoc]
        _ ≤ e ^ 6 * N ^ 7 * e := mul_le_mul_right hNe _
        _ = (e * N) ^ 7 := by rw [mul_pow, pow_succ e 6]; simp only [mul_comm, mul_assoc]
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ e ^ 6 * N ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_of_le_one_left' hs1) 6) (pow_le_pow_left' h 8)
        _ ≤ _ := aux_sym_5336.trans (le_max_left _ _)
    · calc j ^ 14 ≤ N ^ 14 := pow_le_pow_left' h 14
        _ = N ^ 6 * N ^ 8 := by rw [← pow_add]
        _ ≤ e ^ 6 * N ^ 8 := mul_le_mul_left (pow_le_pow_left' hNe 6) _
        _ ≤ _ := aux_sym_5336.trans (le_max_left _ _)


theorem lt_of_derivation_lem_44 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (d : S.Dir) {a b : F} (h : S.aux_sym_6643 a < S.aux_sym_6643 b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa using (Valuation.pos_iff (S.w d)).2 hb
  have ha0 : S.aux_sym_6643 a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have aux_sym_989 : S.aux_sym_6643 b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  apply aux_lt_lem_1004 ((Valuation.ne_zero_iff _).2 hb)
  rw [S.size, S.size]
  refine lt_of_le_of_ne (aux_le_lem_9797 ha0 h.le) fun e => h.ne ?_
  exact aux_eq_lem_4220 ha0 aux_sym_989 (by rw [S.aux_sym_4058, S.aux_sym_4058]) e

theorem eq_of_derivation_lem_43 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_step_18726 : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) (h_step_43703 : aux_sym_6 D (S.w d) u < aux_sym_2 D (S.w d) u) (h_step_3918 : ¬ aux_sym_7087 D (S.w d) u) (h0 : S.aux_sym_6643 (u 0) ≠ aux_sym_4 S.aux_sym_6643 u) :
    aux_sym_6360 (aux_sym_5278 D (S.w d) (S.δ d) u) = aux_sym_6360 (aux_sym_5278 D S.aux_sym_6643 S.δ0 u) := by
  have aux_sym_8036 := hu.ne
  have hl : ∀ g, aux_sym_6360 (S.w d g) = aux_sym_6360 (S.aux_sym_6643 g) := S.size d
  have aux_sym_6804 : ¬ aux_sym_7087 D S.aux_sym_6643 u := by
    rintro ⟨_, h1, h3⟩
    exact h_step_3918 ⟨h_step_43703, lt_of_derivation_lem_44 D S d h1, lt_of_derivation_lem_44 D S d h3⟩
  have aux_sym_6653 : S.w d (u 0) ≠ aux_sym_4 (S.w d) u := by
    intro e
    apply h0
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.aux_sym_6643 (u i))
    have hk' : aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u k) := hk
    have hlg : aux_sym_6360 (S.aux_sym_6643 (u 0)) = aux_sym_6360 (aux_sym_4 S.aux_sym_6643 u) := by
      rw [← hl, e]
      exact (of_valuation_lem_41 hl u).2
    refine aux_eq_lem_4220 ((Valuation.ne_zero_iff _).2 (aux_sym_8036 0)) ?_ ?_ hlg
    · rw [hk']
      exact (Valuation.ne_zero_iff _).2 (aux_sym_8036 k)
    · rw [hk', S.aux_sym_4058, S.aux_sym_4058]
  rw [eq_of_valuation_derivation_lem_221 D u (S.w d) (S.δ d) h_step_3918 aux_sym_6653, eq_of_valuation_derivation_lem_221 D u S.aux_sym_6643 S.δ0 aux_sym_6804 h0]
  have h_step_43278 := le_of_derivation_lem_76 K F D S d (u 3 / u 1) (u 0 / u 1)
  generalize aux_sym_4775 D (S.δ d) (u 3 / u 1) (u 0 / u 1) = M' at h_step_43278 ⊢
  generalize aux_sym_4775 D S.δ0 (u 3 / u 1) (u 0 / u 1) = M at h_step_43278 ⊢
  have aux_sym_5944 : valuationDerivationDef_4 D u S.aux_sym_6643 M' = valuationDerivationDef_4 D u S.aux_sym_6643 M := by
    by_cases h_step_24407 : S.aux_sym_6643 M' = S.aux_sym_6643 M
    · exact eq_of_valuation_derivation_lem_237 D u S.aux_sym_6643 h_step_24407
    have hmax : S.aux_sym_6643 M' ≤ max (S.aux_sym_6643 (aux_sym_165 D (u 3 / u 1))) (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1))) ∧
        S.aux_sym_6643 M ≤ max (S.aux_sym_6643 (aux_sym_165 D (u 3 / u 1))) (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1))) := by
      rcases lt_or_gt_of_ne h_step_24407 with h | h
      · have e : S.aux_sym_6643 (M' - M) = S.aux_sym_6643 M := Valuation.map_sub_eq_of_lt_right S.aux_sym_6643 h
        rw [e] at h_step_43278
        exact ⟨h.le.trans h_step_43278, h_step_43278⟩
      · have e : S.aux_sym_6643 (M' - M) = S.aux_sym_6643 M' := Valuation.map_sub_eq_of_lt_left S.aux_sym_6643 h
        rw [e] at h_step_43278
        exact ⟨h_step_43278, h.le.trans h_step_43278⟩
    have hb : S.aux_sym_6643 (u 1) ≤ S.aux_sym_6643 (u 0 + u 1) ∨ S.aux_sym_6643 (u 3) ≤ S.aux_sym_6643 (u 0 + u 1) := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      exact aux_sym_6804 ⟨h_step_18726, hc.1, hc.2⟩
    have hm : ∀ m, S.aux_sym_6643 m ≤ max (S.aux_sym_6643 (aux_sym_165 D (u 3 / u 1))) (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1))) →
        valuationProdDef_2 u S.aux_sym_6643 m ≤ aux_sym_43 S.aux_sym_6643 u * aux_sym_2 D S.aux_sym_6643 u ∨ valuationProdDef_2 u S.aux_sym_6643 m ≤ aux_sym_6 D S.aux_sym_6643 u := by
      intro m hm
      rcases le_max_iff.1 hm with h | h
      · exact Or.inl ((le_of_valuation_lem_22 u S.aux_sym_6643 h).trans (le_of_valuation_derivation_lem_149 D S.aux_sym_6643 u aux_sym_8036))
      · exact Or.inr ((le_of_valuation_lem_22 u S.aux_sym_6643 h).trans (le_of_valuation_derivation_lem_201 D S.aux_sym_6643 u aux_sym_8036))
    rw [eq_of_valuation_derivation_lem_335 D S.aux_sym_6643 u hu h_step_18726 hb M' (hm _ hmax.1),
      eq_of_valuation_derivation_lem_335 D S.aux_sym_6643 u hu h_step_18726 hb M (hm _ hmax.2)]
  rw [← aux_sym_5944]
  exact (of_valuation_derivation_lem_82 D hl u M').2

theorem eq_of_derivation_lem_673 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_165 D (a / b) = D a / a - D b / b := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_valuation_lem_293 {F : Type} [Field F] (w : Valuation F Γ) (a b x y : F) :
    w (a * b * (x - y) ^ 7) = w (b * a * (y - x) ^ 7) := by
  rw [show b * a * (y - x) ^ 7 = -(a * b * (x - y) ^ 7) by ring, Valuation.map_neg]

theorem aux_le_lem_10452 (m a b c x A : Γ) (hm : m ≠ 0) (hb : b ≤ m) (hc : c ≤ m)
    (h : m * x ≤ c * A) : a * b * x ^ 7 ≤ a * c * A ^ 7 := by
  have h7 : (m * x) ^ 7 ≤ (c * A) ^ 7 := pow_le_pow_left' h 7
  have hk : b * c ^ 6 ≤ m ^ 7 := by
    calc b * c ^ 6 ≤ m * m ^ 6 := mul_le_mul' hb (pow_le_pow_left' hc 6)
      _ = m ^ 7 := by rw [pow_succ' m 6]
  have h_step_7688 : m ^ 7 * (a * b * x ^ 7) ≤ m ^ 7 * (a * c * A ^ 7) := by
    calc m ^ 7 * (a * b * x ^ 7) = a * b * (m * x) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ a * b * (c * A) ^ 7 := mul_le_mul' le_rfl h7
      _ = (b * c ^ 6) * (a * c * A ^ 7) := by
        rw [mul_pow, pow_succ c 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ m ^ 7 * (a * c * A ^ 7) := mul_le_mul' hk le_rfl
  have h_step_18030 : m ^ 7 ≠ 0 := pow_ne_zero _ hm
  calc a * b * x ^ 7 = (m ^ 7)⁻¹ * (m ^ 7 * (a * b * x ^ 7)) := (inv_mul_cancel_left₀ h_step_18030 _).symm
    _ ≤ (m ^ 7)⁻¹ * (m ^ 7 * (a * c * A ^ 7)) := mul_le_mul' le_rfl h_step_7688
    _ = a * c * A ^ 7 := inv_mul_cancel_left₀ h_step_18030 _

theorem le_of_valuation_lem_186 {F : Type} [Field F] (w : Valuation F Γ) (m P Q : Γ)
    (a b c e la lb lc le : F) (hm : w (a + b) = m) (hm0 : m ≠ 0) (ha : w a ≤ m) (hb : w b ≤ m)
    (hc : w c ≤ m) (he : w e ≤ m) (hs : c + e = -(a + b))
    (hl : a * la + b * lb + c * lc + e * le = 0)
    (hP : w (a * b * (la - lb) ^ 7) = P) (hQ : w (c * e * (lc - le) ^ 7) = Q) :
    w (a * c * (la - lc) ^ 7) ≤ max P Q := by
  have aux_sym_8526 : (a + b) * (la - lc) = -(b * (lb - la) + e * (le - lc)) := by
    linear_combination hl - lc * hs
  have hx : m * w (la - lc) ≤ max (w b * w (la - lb)) (w e * w (lc - le)) := by
    rw [← hm, ← Valuation.map_mul, aux_sym_8526, Valuation.map_neg]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_sub_swap w lb la,
      Valuation.map_sub_swap w le lc]
  rw [← hP, ← hQ]
  simp only [Valuation.map_mul, Valuation.map_pow]
  rcases le_max_iff.mp hx with h | h
  · exact le_max_of_le_left (aux_le_lem_10452 m (w a) (w c) (w b) _ _ hm0 hc hb h)
  · refine le_max_of_le_right ?_
    calc w a * w c * w (la - lc) ^ 7 = w c * w a * w (la - lc) ^ 7 := by ac_rfl
      _ ≤ _ := aux_le_lem_10452 m (w c) (w a) (w e) _ _ hm0 ha he h

theorem le_of_valuation_lem_444 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ aux_sym_4 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem lt_of_valuation_derivation_lem_88 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (hz : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) : w (u 0 + u 1) < aux_sym_4 w u := by
  have hle : w (u 0 + u 1) ≤ aux_sym_4 w u :=
    (Valuation.map_add _ _ _).trans (max_le (le_of_valuation_lem_444 w u 0) (le_of_valuation_lem_444 w u 1))
  rcases lt_or_eq_of_le hle with h | hm
  · exact h
  exfalso
  refine (not_le.mpr hz) ?_
  have hm0 : aux_sym_4 w u ≠ 0 := by
    rw [← hm]; exact (Valuation.ne_zero_iff w).mpr (hu.off 0 1 (by decide))
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have hul : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hu.ne i)
  have hl : u 0 * (D (u 0) / u 0) + u 1 * (D (u 1) / u 1) + u 2 * (D (u 2) / u 2) +
      u 3 * (D (u 3) / u 3) = 0 := by rw [hul, hul, hul, hul]; exact hD
  have h_step_13929 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have h_step_25247 : u 3 + u 2 = -(u 0 + u 1) := by linear_combination h4
  have h_step_25548 : w (u 1 + u 0) = aux_sym_4 w u := by rw [add_comm]; exact hm
  have hb := le_of_valuation_lem_444 w u
  have hpp : ∀ i j, aux_sym_5167.aux_sym_6426.pp D w u i j =
      w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / aux_sym_4 w u ^ 2 := by
    intro i j
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [eq_of_derivation_lem_673 D (hu.ne i) (hu.ne j)]
  have key : ∀ i j, w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) ≤
      max (w (u 0 * u 1 * (D (u 0) / u 0 - D (u 1) / u 1) ^ 7))
        (w (u 2 * u 3 * (D (u 2) / u 2 - D (u 3) / u 3) ^ 7)) := by
    have h_step_27493 := le_of_valuation_lem_186 w _ _ _ (u 0) (u 1) (u 2) (u 3)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 2) / u 2) (D (u 3) / u 3) hm hm0 (hb 0) (hb 1)
      (hb 2) (hb 3) h_step_13929 hl rfl rfl
    have h_step_28172 := le_of_valuation_lem_186 w _ _ _ (u 0) (u 1) (u 3) (u 2)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 3) / u 3) (D (u 2) / u 2) hm hm0 (hb 0) (hb 1)
      (hb 3) (hb 2) h_step_25247 (by linear_combination hl) rfl (eq_of_valuation_lem_293 w _ _ _ _)
    have aux_sym_6260 := le_of_valuation_lem_186 w _ _ _ (u 1) (u 0) (u 2) (u 3)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 2) / u 2) (D (u 3) / u 3) h_step_25548 hm0 (hb 1) (hb 0)
      (hb 2) (hb 3) (by linear_combination h4) (by linear_combination hl)
      (eq_of_valuation_lem_293 w _ _ _ _) rfl
    have h_step_37315 := le_of_valuation_lem_186 w _ _ _ (u 1) (u 0) (u 3) (u 2)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 3) / u 3) (D (u 2) / u 2) h_step_25548 hm0 (hb 1) (hb 0)
      (hb 3) (hb 2) (by linear_combination h4) (by linear_combination hl)
      (eq_of_valuation_lem_293 w _ _ _ _) (eq_of_valuation_lem_293 w _ _ _ _)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (simp only [sub_self]; simp)
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact (eq_of_valuation_lem_293 w _ _ _ _).le.trans (le_max_left _ _)
      | exact (eq_of_valuation_lem_293 w _ _ _ _).le.trans (le_max_right _ _)
      | exact h_step_27493 | exact h_step_28172 | exact aux_sym_6260 | exact h_step_37315
      | exact (eq_of_valuation_lem_293 w _ _ _ _).le.trans h_step_27493
      | exact (eq_of_valuation_lem_293 w _ _ _ _).le.trans h_step_28172
      | exact (eq_of_valuation_lem_293 w _ _ _ _).le.trans aux_sym_6260
      | exact (eq_of_valuation_lem_293 w _ _ _ _).le.trans h_step_37315
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2 aux_sym_5167.aux_sym_6426.aux_sym_6
  refine Finset.sup_le fun c _ => ?_
  have aux_sym_2075 : ∀ x y : Γ, x ≤ y → x / aux_sym_4 w u ^ 2 ≤ y / aux_sym_4 w u ^ 2 := fun x y h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  rw [hpp, hpp, hpp]
  rcases le_max_iff.mp (key c.1 c.2) with h | h
  · exact le_max_of_le_left (aux_sym_2075 _ _ h)
  · exact le_max_of_le_right (aux_sym_2075 _ _ h)

theorem aux_lt_lem_169 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem aux_lt_lem_793 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : aux_sym_9748 x = 0) (hy0 : aux_sym_9748 y = 0)
    (h : x < y) : aux_sym_6360 x < aux_sym_6360 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hx0 hy0
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · rw [hx0, hy0] at h; exact absurd h (lt_irrefl _)

theorem eq_of_derivation_lem_134 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_step_18726 : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) (h_step_43703 : aux_sym_6 D (S.w d) u < aux_sym_2 D (S.w d) u) (h_step_3918 : ¬ aux_sym_7087 D (S.w d) u) (h0 : S.aux_sym_6643 (u 0) = aux_sym_4 S.aux_sym_6643 u) (hd : S.w d (u 0) ≠ aux_sym_4 (S.w d) u) :
    aux_sym_6360 (aux_sym_5278 D (S.w d) (S.δ d) u) = aux_sym_6360 (aux_sym_5278 D S.aux_sym_6643 S.δ0 u) := by
  exfalso
  apply h_step_3918
  have aux_sym_8036 : ∀ (v : Valuation F Γ) {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun v g hg => (Valuation.ne_zero_iff v).mpr hg
  have aux_sym_989 := lt_of_valuation_derivation_lem_88 D S.aux_sym_6643 u hu h_step_18726
  have aux_sym_7917 := lt_of_valuation_derivation_lem_88 D (S.w d) u hu h_step_43703
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have h1 : S.aux_sym_6643 (u 1) = aux_sym_4 S.aux_sym_6643 u := by
    have hlt : S.aux_sym_6643 (u 0 + u 1) < S.aux_sym_6643 (-u 0) := by rw [Valuation.map_neg, h0]; exact aux_sym_989
    have := Valuation.map_add_eq_of_lt_right S.aux_sym_6643 hlt
    rw [show u 0 + u 1 + -u 0 = u 1 by ring, Valuation.map_neg] at this
    rw [this, h0]
  have aux_sym_6653 : S.w d (u 0) < aux_sym_4 (S.w d) u := lt_of_le_of_ne (le_of_valuation_lem_444 _ u 0) hd
  have aux_sym_1538 : S.w d (u 1) < aux_sym_4 (S.w d) u := by
    refine lt_of_le_of_ne (le_of_valuation_lem_444 _ u 1) fun h_step_26893 => ?_
    have := Valuation.map_add_eq_of_lt_right (S.w d) (aux_sym_6653.trans_eq h_step_26893.symm)
    exact absurd (this.trans h_step_26893) (ne_of_lt aux_sym_7917)
  have h23 : S.w d (u 2 + u 3) < aux_sym_4 (S.w d) u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]; exact aux_sym_7917
  have h3 : S.w d (u 3) = aux_sym_4 (S.w d) u := by
    by_contra h3
    have h_step_54981 : S.w d (u 3) < aux_sym_4 (S.w d) u := lt_of_le_of_ne (le_of_valuation_lem_444 _ u 3) h3
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    change aux_sym_4 (S.w d) u = S.w d (u k) at hk
    fin_cases k
    · exact absurd hk (ne_of_gt aux_sym_6653)
    · exact absurd hk (ne_of_gt aux_sym_1538)
    · have := Valuation.map_add_eq_of_lt_left (S.w d) (h_step_54981.trans_eq hk)
      exact absurd (this.trans hk.symm) (ne_of_lt h23)
    · exact absurd hk (ne_of_gt h_step_54981)
  refine ⟨h_step_43703, ?_, h3 ▸ aux_sym_7917⟩
  apply aux_lt_lem_169 (aux_sym_8036 _ (hu.off 0 1 (by decide))) (aux_sym_8036 _ (hu.ne 1))
  rw [S.size, S.size]
  apply aux_lt_lem_793 (aux_sym_8036 _ (hu.off 0 1 (by decide))) (aux_sym_8036 _ (hu.ne 1)) (S.aux_sym_4058 _) (S.aux_sym_4058 _)
  rw [h1]
  exact aux_sym_989

theorem aux_eq_lem_9844 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [aux_sym_6360]

theorem aux_eq_lem_5358 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [aux_sym_9748]

def expDef_40 : Γ →*₀ ℝ where
  toFun γ := if γ = 0 then 0 else Real.exp (aux_sym_6360 γ)
  map_zero' := by simp
  map_one' := by
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [one_ne_zero, ↓reduceIte, h1, aux_eq_lem_9844]
    simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← WithZero.coe_mul]
    simp only [WithZero.coe_ne_zero, ↓reduceIte, aux_eq_lem_9844, toAdd_mul, ofLex_add,
      Prod.fst_add, Real.exp_add]

theorem exp_eq_lem_20 {a : Γ} (ha : a ≠ 0) : expDef_40 a = Real.exp (aux_sym_6360 a) := by
  simp [expDef_40, ha]

theorem aux_iff_lem_563 {a : Γ} : expDef_40 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    rw [exp_eq_lem_20 ha] at h
    exact (Real.exp_pos _).ne' h
  · rintro rfl
    simp

theorem aux_le_lem_2544 (a : Γ) : 0 ≤ expDef_40 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [exp_eq_lem_20 ha]
    exact (Real.exp_pos _).le

theorem aux_mono_lem_120 : Monotone expDef_40 := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using aux_le_lem_2544 b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [exp_eq_lem_20 ha, exp_eq_lem_20 hb]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [aux_eq_lem_9844, aux_eq_lem_9844]
  apply Real.exp_le_exp.mpr
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y :=
    Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hab)
  exact (Prod.Lex.le_iff'.mp h2).1

theorem aux_eq_lem_12069 {a b : Γ} (h : aux_sym_6360 a = aux_sym_6360 b) (hz : a = 0 ↔ b = 0) :
    expDef_40 a = expDef_40 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hz.mp rfl]
  · rw [exp_eq_lem_20 ha, exp_eq_lem_20 (fun hb => ha (hz.mpr hb)), h]

theorem aux_eq_lem_14641 {a b : Γ} (h : expDef_40 a = expDef_40 b) : aux_sym_6360 a = aux_sym_6360 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 0 := aux_iff_lem_563.mp (by rw [← h]; simp)
    rw [hb]
  have hb : b ≠ 0 := fun hb => ha (aux_iff_lem_563.mp (by rw [h, hb]; simp))
  rw [exp_eq_lem_20 ha, exp_eq_lem_20 hb] at h
  exact Real.exp_injective h

theorem aux_eq_lem_7408 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0)
    (h : expDef_40 a = expDef_40 b) : a = b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact (aux_iff_lem_563.mp (by rw [← h]; simp)).symm
  have aux_sym_989 : b ≠ 0 := fun hb => ha0 (aux_iff_lem_563.mp (by rw [h, hb]; simp))
  have hl := aux_eq_lem_14641 h
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp aux_sym_989
  rw [aux_eq_lem_9844, aux_eq_lem_9844] at hl
  rw [aux_eq_lem_5358] at ha hb
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem aux_eq_lem_13014 (a b : Γ) :
    expDef_40 (max a b) = max (expDef_40 a) (expDef_40 b) :=
  aux_mono_lem_120.map_max

theorem aux_eq_lem_4389 (a b : Γ) :
    expDef_40 (min a b) = min (expDef_40 a) (expDef_40 b) :=
  aux_mono_lem_120.map_min

theorem finset_eq_lem_76 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (max (f 0) (f 1)) (f 2)) (f 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨⟨Finset.le_sup (f := f) (Finset.mem_univ 0),
      Finset.le_sup (f := f) (Finset.mem_univ 1)⟩,
      Finset.le_sup (f := f) (Finset.mem_univ 2)⟩, Finset.le_sup (f := f) (Finset.mem_univ 3)⟩

def aux_sym_5251 {F : Type} [Field F] (w : Valuation F Γ) (x : F) : ℝ := expDef_40 (w x)

theorem eq_of_valuation_lem_168 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    aux_sym_5251 w (x * y) = aux_sym_5251 w x * aux_sym_5251 w y := by
  simp [aux_sym_5251]

theorem eq_of_valuation_lem_459 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    aux_sym_5251 w (x / y) = aux_sym_5251 w x / aux_sym_5251 w y := by
  simp [aux_sym_5251, map_div₀]

theorem eq_of_valuation_lem_244 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    aux_sym_5251 w x⁻¹ = (aux_sym_5251 w x)⁻¹ := by
  simp [aux_sym_5251, map_inv₀]

theorem eq_of_valuation_lem_341 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (n : ℕ) :
    aux_sym_5251 w (x ^ n) = aux_sym_5251 w x ^ n := by
  simp [aux_sym_5251]

theorem eq_of_valuation_lem_392 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    aux_sym_5251 w (-x) = aux_sym_5251 w x := by
  simp [aux_sym_5251]

theorem eq_of_valuation_lem_135 {F : Type} [Field F] (w : Valuation F Γ) : aux_sym_5251 w 1 = 1 := by
  simp [aux_sym_5251]

theorem le_of_valuation_lem_414 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    0 ≤ aux_sym_5251 w x := aux_le_lem_2544 _

theorem lt_of_valuation_lem_145 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    0 < aux_sym_5251 w x := by
  refine lt_of_le_of_ne (le_of_valuation_lem_414 w x) (fun h => hx ?_)
  exact (Valuation.zero_iff w).mp (aux_iff_lem_563.mp h.symm)

theorem le_of_valuation_lem_170 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {c : Γ} (h : w x ≤ c) :
    aux_sym_5251 w x ≤ expDef_40 c := aux_mono_lem_120 h

theorem le_of_valuation_lem_95 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    aux_sym_5251 w (x + y) ≤ max (aux_sym_5251 w x) (aux_sym_5251 w y) := by
  unfold aux_sym_5251
  rw [← aux_eq_lem_13014]
  exact aux_mono_lem_120 (w.map_add x y)

theorem le_of_valuation_lem_196 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    aux_sym_5251 w (x - y) ≤ max (aux_sym_5251 w x) (aux_sym_5251 w y) := by
  rw [sub_eq_add_neg, ← eq_of_valuation_lem_392 w y]
  exact le_of_valuation_lem_95 w x (-y)

theorem le_of_valuation_lem_485 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    aux_sym_5251 w x ≤ max (aux_sym_5251 w (x - y)) (aux_sym_5251 w y) := by
  have := le_of_valuation_lem_95 w (x - y) y
  rwa [sub_add_cancel] at this

theorem le_of_valuation_lem_121 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) (g h : F) :
    aux_sym_5251 w (δ (g + h) - δ g - δ h) ≤
      aux_sym_5251 w 2 * max (aux_sym_5251 w g) (aux_sym_5251 w h) := by
  have := aux_mono_lem_120 (hδ.add g h)
  simpa [aux_sym_5251, aux_eq_lem_13014] using this

theorem le_of_valuation_lem_452 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) (g h : F) :
    aux_sym_5251 w (δ (g * h) - g * δ h - h * δ g) ≤
      aux_sym_5251 w 2 * (aux_sym_5251 w g * aux_sym_5251 w h) := by
  have := aux_mono_lem_120 (hδ.mul g h)
  simpa [aux_sym_5251] using this

theorem eq_zero_of_valuation_lem_22 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)

theorem le_of_valuation_lem_218 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) : aux_sym_5251 w (δ 1) ≤ aux_sym_5251 w 2 := by
  have := le_of_valuation_lem_452 hδ 1 1
  simp only [eq_of_valuation_lem_135, one_mul, mul_one] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, eq_of_valuation_lem_392] at this

theorem le_of_valuation_lem_115 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) : aux_sym_5251 w (δ (-1)) ≤ aux_sym_5251 w 2 := by
  have h1 := le_of_valuation_lem_121 hδ 1 (-1)
  rw [add_neg_cancel, eq_zero_of_valuation_lem_22 hδ, eq_of_valuation_lem_392, eq_of_valuation_lem_135, max_self, mul_one] at h1
  have h2 := le_of_valuation_lem_485 w (δ (-1)) (-(0 - δ 1 - δ (-1)))
  rw [show δ (-1) - -(0 - δ 1 - δ (-1)) = -δ 1 by ring, eq_of_valuation_lem_392, eq_of_valuation_lem_392] at h2
  exact h2.trans (max_le (le_of_valuation_lem_218 hδ) h1)

theorem le_of_valuation_lem_235 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) {x : F} {c : ℝ}
    (h : aux_sym_5251 w x ≤ aux_sym_5251 w 2 * c) : aux_sym_5251 w (x / 2) ≤ c := by
  rw [eq_of_valuation_lem_459, div_le_iff₀ (lt_of_valuation_lem_145 w h2)]
  linarith

theorem le_of_valuation_derivation_lem_335 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g h h' : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    aux_sym_5251 w (aux_sym_4775 D δ g (h * h') - aux_sym_4775 D δ g h - aux_sym_4775 D δ g h') ≤ aux_sym_5251 w (aux_sym_165 D g) := by
  have e : aux_sym_4775 D δ g (h * h') - aux_sym_4775 D δ g h - aux_sym_4775 D δ g h' =
      (-(δ (h * h') - h * δ h' - h' * δ h) * (D g / g) / (h * h')) / 2 := by
    unfold aux_sym_4775 symbol
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply le_of_valuation_lem_235 w h2
  rw [eq_of_valuation_lem_459, eq_of_valuation_lem_168, eq_of_valuation_lem_392, eq_of_valuation_lem_168,
    div_le_iff₀ (mul_pos (lt_of_valuation_lem_145 w hh) (lt_of_valuation_lem_145 w hh'))]
  have := le_of_valuation_lem_452 hδ h h'
  have hn := le_of_valuation_lem_414 w (aux_sym_165 D g)
  unfold aux_sym_165 at hn ⊢
  nlinarith [le_of_valuation_lem_414 w (D g / g)]

theorem le_of_valuation_derivation_lem_370 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    aux_sym_5251 w (aux_sym_4775 D δ g (-1)) ≤ aux_sym_5251 w (aux_sym_165 D g) := by
  have e : aux_sym_4775 D δ g (-1) = δ (-1) * (D g / g) / 2 := by
    unfold aux_sym_4775 symbol
    rw [map_neg, D.map_one_eq_zero]
    field_simp
    ring
  rw [e]
  apply le_of_valuation_lem_235 w h2
  rw [eq_of_valuation_lem_168]
  unfold aux_sym_165
  exact mul_le_mul_of_nonneg_right (le_of_valuation_lem_115 hδ) (le_of_valuation_lem_414 _ _)

theorem le_of_valuation_derivation_lem_298 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_5251 w (aux_sym_4775 D δ g (-h) - aux_sym_4775 D δ g h) ≤ aux_sym_5251 w (aux_sym_165 D g) := by
  have h1 := le_of_valuation_derivation_lem_335 D hδ h2 hg (neg_ne_zero.mpr one_ne_zero) hh
  rw [neg_one_mul] at h1
  have h3 := le_of_valuation_lem_95 w (aux_sym_4775 D δ g (-h) - aux_sym_4775 D δ g (-1) - aux_sym_4775 D δ g h) (aux_sym_4775 D δ g (-1))
  rw [show aux_sym_4775 D δ g (-h) - aux_sym_4775 D δ g (-1) - aux_sym_4775 D δ g h + aux_sym_4775 D δ g (-1) =
    aux_sym_4775 D δ g (-h) - aux_sym_4775 D δ g h by ring] at h3
  exact h3.trans (max_le h1 (le_of_valuation_derivation_lem_370 D hδ h2 hg))

theorem eq_zero_of_derivation_lem_43 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : aux_sym_4775 D δ g g = 0 := by
  unfold aux_sym_4775 symbol
  simp

theorem le_of_valuation_derivation_lem_401 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_5251 w (aux_sym_4775 D δ g⁻¹ h + aux_sym_4775 D δ g h) ≤ aux_sym_5251 w (aux_sym_165 D h) := by
  have e : aux_sym_4775 D δ g⁻¹ h + aux_sym_4775 D δ g h =
      (δ 1 - (δ (g * g⁻¹) - g * δ g⁻¹ - g⁻¹ * δ g)) * (D h / h) / 2 := by
    rw [mul_inv_cancel₀ hg]
    unfold aux_sym_4775 symbol
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply le_of_valuation_lem_235 w h2
  rw [eq_of_valuation_lem_168]
  unfold aux_sym_165
  apply mul_le_mul_of_nonneg_right _ (le_of_valuation_lem_414 _ _)
  have hm := le_of_valuation_lem_452 hδ g g⁻¹
  have hgg : aux_sym_5251 w g * aux_sym_5251 w g⁻¹ = 1 := by
    rw [← eq_of_valuation_lem_168, mul_inv_cancel₀ hg, eq_of_valuation_lem_135]
  rw [hgg, mul_one] at hm
  exact (le_of_valuation_lem_196 w _ _).trans (max_le (le_of_valuation_lem_218 hδ) hm)

theorem le_of_valuation_derivation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (h_step_23650 : 1 + h ≠ 0) :
    aux_sym_5251 w ((1 + h) * aux_sym_4775 D δ g (1 + h) - h * aux_sym_4775 D δ g h) ≤
      max 1 (aux_sym_5251 w h) * aux_sym_5251 w (aux_sym_165 D g) := by
  have e : (1 + h) * aux_sym_4775 D δ g (1 + h) - h * aux_sym_4775 D δ g h =
      -((δ (1 + h) - δ 1 - δ h) + δ 1) * (D g / g) / 2 := by
    unfold aux_sym_4775 symbol
    rw [map_add, D.map_one_eq_zero, zero_add]
    field_simp
    ring
  rw [e]
  apply le_of_valuation_lem_235 w h2
  rw [eq_of_valuation_lem_168, eq_of_valuation_lem_392]
  unfold aux_sym_165
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (le_of_valuation_lem_414 _ _)
  have ha := le_of_valuation_lem_121 hδ 1 h
  rw [eq_of_valuation_lem_135] at ha
  have h1 := le_of_valuation_lem_218 hδ
  have h2p := le_of_valuation_lem_414 w 2
  refine (le_of_valuation_lem_95 w _ _).trans (max_le ha ?_)
  nlinarith [le_max_left 1 (aux_sym_5251 w h)]

theorem eq_of_valuation_derivation_lem_289 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : F) :
    aux_sym_5251 w (aux_sym_165 D x) = aux_sym_5251 w (D x) / aux_sym_5251 w x := by
  unfold aux_sym_165
  rw [eq_of_valuation_lem_459]

theorem eq_of_derivation_lem_125 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_valuation_derivation_lem_257 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    aux_sym_5251 w (aux_sym_165 D x⁻¹) = aux_sym_5251 w (aux_sym_165 D x) := by
  have e : aux_sym_165 D x⁻¹ = -aux_sym_165 D x := by
    unfold aux_sym_165
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
  rw [e, eq_of_valuation_lem_392]

theorem le_of_valuation_derivation_lem_391 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_5251 w (aux_sym_165 D (x * y)) ≤ max (aux_sym_5251 w (aux_sym_165 D x)) (aux_sym_5251 w (aux_sym_165 D y)) := by
  have e : aux_sym_165 D (x * y) = aux_sym_165 D x + aux_sym_165 D y := by
    unfold aux_sym_165
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact le_of_valuation_lem_95 w _ _

theorem eq_of_valuation_derivation_lem_89 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {c : F} (h : aux_sym_5251 w (1 + c) = aux_sym_5251 w c) :
    aux_sym_5251 w (aux_sym_165 D (1 + c)) = aux_sym_5251 w (aux_sym_165 D c) := by
  rw [eq_of_valuation_derivation_lem_289, eq_of_valuation_derivation_lem_289, h, map_add, D.map_one_eq_zero, zero_add]

theorem le_of_valuation_derivation_lem_197 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {U h : F}
    (hU : U ≠ 0) (hh : h ≠ 0) (hk : 1 + h ≠ 0)
    (aux_sym_9572 : aux_sym_5251 w (aux_sym_4775 D δ' U (-(1 + h)) - aux_sym_4775 D δ U (-(1 + h))) ≤
      max (aux_sym_5251 w (aux_sym_165 D U)) (aux_sym_5251 w (aux_sym_165 D (-(1 + h)))))
    (h_step_3492 : aux_sym_5251 w h = 1) (hrk : aux_sym_5251 w (1 + h) = 1) :
    aux_sym_5251 w (-(1 + h) * aux_sym_4775 D δ' U (-(1 + h)) + h * aux_sym_4775 D δ U h) ≤
      max (aux_sym_5251 w (aux_sym_165 D U)) (aux_sym_5251 w (aux_sym_165 D h)) := by
  have h_step_31561 : aux_sym_5251 w (aux_sym_165 D (-(1 + h))) = aux_sym_5251 w (aux_sym_165 D h) := by
    rw [eq_of_derivation_lem_125, eq_of_valuation_derivation_lem_89 D w (hrk.trans h_step_3492.symm)]
  rw [h_step_31561] at aux_sym_9572
  have e : -(1 + h) * aux_sym_4775 D δ' U (-(1 + h)) + h * aux_sym_4775 D δ U h =
      -(1 + h) * (aux_sym_4775 D δ' U (-(1 + h)) - aux_sym_4775 D δ U (-(1 + h))) +
      (-(1 + h) * (aux_sym_4775 D δ U (-(1 + h)) - aux_sym_4775 D δ U (1 + h))) +
      -((1 + h) * aux_sym_4775 D δ U (1 + h) - h * aux_sym_4775 D δ U h) := by ring
  rw [e]
  have t2 := le_of_valuation_derivation_lem_298 D hδ h2 hU hk
  have aux_sym_9222 := le_of_valuation_derivation_lem_13 D hδ h2 hU hh hk
  rw [h_step_3492, max_self, one_mul] at aux_sym_9222
  refine (le_of_valuation_lem_95 w _ _).trans (max_le ((le_of_valuation_lem_95 w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [eq_of_valuation_lem_168, eq_of_valuation_lem_392, hrk, one_mul]
    exact aux_sym_9572
  · rw [eq_of_valuation_lem_168, eq_of_valuation_lem_392, hrk, one_mul]
    exact t2.trans (le_max_left _ _)
  · rw [eq_of_valuation_lem_392]
    exact aux_sym_9222.trans (le_max_left _ _)

theorem le_of_valuation_derivation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {U b : F}
    (hU : U ≠ 0) (hb : b ≠ 0) (hA : 1 + -(b * U⁻¹) ≠ 0)
    (aux_sym_9572 : aux_sym_5251 w (aux_sym_4775 D δ' U b - aux_sym_4775 D δ U b) ≤
      max (aux_sym_5251 w (aux_sym_165 D U)) (aux_sym_5251 w (aux_sym_165 D b)))
    (aux_sym_9763 : aux_sym_5251 w b = aux_sym_5251 w U) (h_step_11615 : aux_sym_5251 w (1 + -(b * U⁻¹)) ≤ 1) :
    aux_sym_5251 w (b * aux_sym_4775 D δ' U b - U * (1 + -(b * U⁻¹)) * aux_sym_4775 D δ U⁻¹ (-(1 + -(b * U⁻¹)))) ≤
      aux_sym_5251 w U * max (aux_sym_5251 w (aux_sym_165 D U)) (aux_sym_5251 w (aux_sym_165 D b)) := by
  set V := U⁻¹ with hV
  set m := -(b * V) with hm
  set A := 1 + m with h_step_53407
  have hV0 : V ≠ 0 := inv_ne_zero hU
  have h_step_35645 : b * V ≠ 0 := mul_ne_zero hb hV0
  have hm0 : m ≠ 0 := neg_ne_zero.mpr h_step_35645
  have h_step_11437 := lt_of_valuation_lem_145 w hU
  have hrm : aux_sym_5251 w m = 1 := by
    rw [hm, eq_of_valuation_lem_392, eq_of_valuation_lem_168, hV, eq_of_valuation_lem_244, aux_sym_9763]
    field_simp
  have h_step_34864 : aux_sym_5251 w (aux_sym_165 D V) = aux_sym_5251 w (aux_sym_165 D U) := eq_of_valuation_derivation_lem_257 D w hU
  have e : b * aux_sym_4775 D δ' U b - U * A * aux_sym_4775 D δ V (-A) =
      b * (aux_sym_4775 D δ' U b - aux_sym_4775 D δ U b) + b * (aux_sym_4775 D δ V b + aux_sym_4775 D δ U b) +
      b * ((aux_sym_4775 D δ V (-(b * V)) - aux_sym_4775 D δ V (b * V)) +
        (aux_sym_4775 D δ V (b * V) - aux_sym_4775 D δ V b - aux_sym_4775 D δ V V) + aux_sym_4775 D δ V V) -
      U * (A * aux_sym_4775 D δ V A - m * aux_sym_4775 D δ V m) + U * A * (-(aux_sym_4775 D δ V (-A) - aux_sym_4775 D δ V A)) := by
    have h_step_14736 : U * m = -b := by rw [hm, hV]; field_simp
    rw [h_step_53407, ← hm]
    linear_combination (-(aux_sym_4775 D δ V m)) * h_step_14736
  rw [e]
  have aux_sym_8421 := le_of_valuation_derivation_lem_401 D hδ h2 hU hb
  have h_step_54058 := le_of_valuation_derivation_lem_298 D hδ h2 hV0 h_step_35645
  have h_step_2571 := le_of_valuation_derivation_lem_335 D hδ h2 hV0 hb hV0
  have aux_sym_7625 := le_of_valuation_derivation_lem_13 D hδ h2 hV0 hm0 hA
  have aux_sym_1493 := le_of_valuation_derivation_lem_298 D hδ h2 hV0 hA
  rw [hrm, max_self, one_mul] at aux_sym_7625
  rw [eq_zero_of_derivation_lem_43] at h_step_2571 ⊢
  rw [h_step_34864] at h_step_54058 h_step_2571 aux_sym_7625 aux_sym_1493
  set M := max (aux_sym_5251 w (aux_sym_165 D U)) (aux_sym_5251 w (aux_sym_165 D b))
  have hM1 : aux_sym_5251 w (aux_sym_165 D U) ≤ M := le_max_left _ _
  have hM2 : aux_sym_5251 w (aux_sym_165 D b) ≤ M := le_max_right _ _
  have h_step_28705 : 0 ≤ M := (le_of_valuation_lem_414 _ _).trans hM1
  have aux_sym_4813 : aux_sym_5251 w ((aux_sym_4775 D δ V (-(b * V)) - aux_sym_4775 D δ V (b * V)) +
      (aux_sym_4775 D δ V (b * V) - aux_sym_4775 D δ V b - 0) + 0) ≤ M := by
    rw [add_zero]
    refine (le_of_valuation_lem_95 w _ _).trans (max_le (h_step_54058.trans hM1) ?_)
    rw [sub_zero]
    simpa using h_step_2571.trans hM1
  refine (le_of_valuation_lem_95 w _ _).trans (max_le ((le_of_valuation_lem_196 w _ _).trans (max_le
    ((le_of_valuation_lem_95 w _ _).trans (max_le ((le_of_valuation_lem_95 w _ _).trans
      (max_le ?_ ?_)) ?_)) ?_)) ?_)
  · rw [eq_of_valuation_lem_168, aux_sym_9763]
    exact mul_le_mul_of_nonneg_left aux_sym_9572 h_step_11437.le
  · rw [eq_of_valuation_lem_168, aux_sym_9763]
    exact mul_le_mul_of_nonneg_left (aux_sym_8421.trans hM2) h_step_11437.le
  · rw [eq_of_valuation_lem_168, aux_sym_9763]
    exact mul_le_mul_of_nonneg_left aux_sym_4813 h_step_11437.le
  · rw [eq_of_valuation_lem_168]
    exact mul_le_mul_of_nonneg_left (aux_sym_7625.trans hM1) h_step_11437.le
  · rw [eq_of_valuation_lem_168, eq_of_valuation_lem_168, eq_of_valuation_lem_392]
    calc aux_sym_5251 w U * aux_sym_5251 w A * aux_sym_5251 w (aux_sym_4775 D δ V (-A) - aux_sym_4775 D δ V A)
        ≤ aux_sym_5251 w U * 1 * M := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h_step_11615 h_step_11437.le) (aux_sym_1493.trans hM1)
            (le_of_valuation_lem_414 _ _) (by positivity)
      _ = aux_sym_5251 w U * M := by ring

theorem le_of_valuation_lem_252 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    aux_sym_5251 w x ≤ max (aux_sym_5251 w (x + y)) (aux_sym_5251 w y) := by
  have := le_of_valuation_lem_196 w (x + y) y
  rwa [add_sub_cancel_right] at this

theorem eq_of_valuation_lem_237 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    expDef_40 (aux_sym_4 w v) = max (max (max (aux_sym_5251 w (v 0)) (aux_sym_5251 w (v 1)))
      (aux_sym_5251 w (v 2))) (aux_sym_5251 w (v 3)) := by
  unfold aux_sym_4
  rw [finset_eq_lem_76]
  simp only [aux_eq_lem_13014, aux_sym_5251]

theorem eq_of_finset_lem_296 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (h : ∀ i, expDef_40 (f i) = expDef_40 (g i)) :
    expDef_40 (s.sup f) = expDef_40 (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, h_step_9107⟩ := Finset.exists_mem_eq_sup s hs g
  apply le_antisymm
  · rw [hfi, h i]
    exact aux_mono_lem_120 (Finset.le_sup hi)
  · rw [h_step_9107, ← h j]
    exact aux_mono_lem_120 (Finset.le_sup hj)

theorem of_valuation_derivation_lem_66 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    expDef_40 (aux_sym_5167.aux_sym_6426.pp D w u i j) =
      aux_sym_5251 w (u i * u j * aux_sym_165 D (u i / u j) ^ 7) / expDef_40 (aux_sym_4 w u) ^ 2 := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [map_div₀, map_pow]
  rfl

theorem eq_of_valuation_lem_422 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    expDef_40 (aux_sym_43 w u) = min (max (aux_sym_5251 w (u 0)) (aux_sym_5251 w (u 1)))
      (max (aux_sym_5251 w (u 2)) (aux_sym_5251 w (u 3))) / expDef_40 (aux_sym_4 w u) := by
  unfold aux_sym_43
  rw [map_div₀, aux_eq_lem_4389, aux_eq_lem_13014, aux_eq_lem_13014]
  rfl

def auxDef_7807 (e n b N s j : ℝ) : ℝ :=
  max (max ((e * n) ^ 7) (((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7))
    (max ((s * e) ^ 6 * j ^ 8) (j ^ 14))

theorem eq_of_valuation_derivation_lem_43 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u) = auxDef_7807 (expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u))
      (expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6 D w u)) (aux_sym_5251 w (u 0 + u 1))
      (expDef_40 (aux_sym_4 w u)) (expDef_40 (aux_sym_43 w u))
      (expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u)) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5278 auxDef_7807
  simp only [aux_eq_lem_13014, map_mul, map_pow, map_div₀]
  rfl

theorem aux_eq_lem_6131 {e n b N s j j' : ℝ} (he : 0 ≤ e) (hn : 0 ≤ n) (aux_sym_8036 : n ≤ e) (hs : 0 < s)
    (hb : b / N = s) (hj : 0 ≤ j) (hj' : 0 ≤ j')
    (h1 : j ≤ max j' (max (s * e) n)) (h2 : j' ≤ max j (max (s * e) n)) :
    auxDef_7807 e n b N s j = auxDef_7807 e n b N s j' := by
  have aux_sym_799 : ((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7 = (s * e) ^ 14 := by
    rw [hb]
    field_simp
  have aux_sym_7598 : 0 ≤ s * e := mul_nonneg hs.le he
  have key : ∀ x, 0 ≤ x → x ≤ max (s * e) n →
      max ((s * e) ^ 6 * x ^ 8) (x ^ 14) ≤ max ((e * n) ^ 7) ((s * e) ^ 14) := by
    intro x hx hxm
    rcases le_total (s * e) n with hc | hc
    · rw [max_eq_right hc] at hxm
      have h_step_24143 : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn aux_sym_8036 7) (pow_nonneg hn 7)
      refine le_max_of_le_left (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ n ^ 6 * n ^ 8 :=
              mul_le_mul (pow_le_pow_left₀ aux_sym_7598 hc 6) (pow_le_pow_left₀ hx hxm 8)
                (pow_nonneg hx 8) (pow_nonneg hn 6)
          _ = n ^ 14 := by ring
          _ ≤ _ := h_step_24143
      · exact (pow_le_pow_left₀ hx hxm 14).trans h_step_24143
    · rw [max_eq_left hc] at hxm
      refine le_max_of_le_right (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxm 8) (pow_nonneg aux_sym_7598 6)
          _ = (s * e) ^ 14 := by ring
      · exact pow_le_pow_left₀ hx hxm 14
  unfold auxDef_7807
  rw [aux_sym_799]
  by_cases hjm : j ≤ max (s * e) n
  · by_cases h_step_22342 : j' ≤ max (s * e) n
    · rw [max_eq_left (key j hj hjm), max_eq_left (key j' hj' h_step_22342)]
    · exact absurd (h2.trans (max_le hjm le_rfl)) h_step_22342
  · have hj1 : j ≤ j' := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h hjm
    have h_step_22342 : ¬ j' ≤ max (s * e) n := fun h => hjm (hj1.trans h)
    have hj2 : j' ≤ j := by
      rcases le_max_iff.mp h2 with h | h
      · exact h
      · exact absurd h h_step_22342
    rw [le_antisymm hj1 hj2]

theorem aux_le_lem_10333 {P N x z E M : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h1 : x ≤ max z E) (h2 : z ≤ max x E) (hM : P * E ^ 7 * N ^ 3 ≤ M) :
    P * x ^ 7 * N ^ 3 ≤ max (P * z ^ 7 * N ^ 3) M ∧
      P * z ^ 7 * N ^ 3 ≤ max (P * x ^ 7 * N ^ 3) M := by
  have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → P * a ^ 7 * N ^ 3 ≤ P * b ^ 7 * N ^ 3 := by
    intro a b ha hab
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 7) hP)
      (pow_nonneg hN 3)
  constructor
  · rcases le_total z E with h | h
    · rw [max_eq_right h] at h1
      exact le_max_of_le_right ((mono x E hx h1).trans hM)
    · rw [max_eq_left h] at h1
      exact le_max_of_le_left (mono x z hx h1)
  · rcases le_total x E with h | h
    · rw [max_eq_right h] at h2
      exact le_max_of_le_right ((mono z E hz h2).trans hM)
    · rw [max_eq_left h] at h2
      exact le_max_of_le_left (mono z x hz h2)

theorem eq_zero_of_derivation_lem_65 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (u : Fin 4 → F) : aux_sym_9748 (aux_sym_4 S.aux_sym_6643 u) = 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.aux_sym_6643 (u i))
  unfold aux_sym_4
  rw [hk]
  exact S.aux_sym_4058 _

theorem prod_eq_lem_69 {F : Type} [Field F] (u : Fin 4 → F) :
    (∏ i, aux_sym_648 u i) = ∏ i, u i := by
  simp [aux_sym_648, Fin.prod_univ_four]
  ring

theorem eq_of_valuation_lem_395 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    expDef_40 (aux_sym_4 w (aux_sym_648 u)) = expDef_40 (aux_sym_4 w u) := by
  rw [eq_of_valuation_lem_237, eq_of_valuation_lem_237]
  simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_antisymm <;> refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]

theorem aux_eq_lem_9697 (a N M : ℝ) (ha : a ≠ 0) : a / N * M / a = M / N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · field_simp

theorem eq_of_derivation_lem_120 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_step_18726 : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) (h_step_43703 : aux_sym_6 D (S.w d) u < aux_sym_2 D (S.w d) u) (h_step_3918 : aux_sym_7087 D (S.w d) u) (aux_sym_6804 : ¬ aux_sym_7087 D S.aux_sym_6643 u) :
    aux_sym_6360 (aux_sym_5278 D (S.w d) (S.δ d) u) = aux_sym_6360 (aux_sym_5278 D S.aux_sym_6643 S.δ0 u) := by
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have aux_sym_2965 : ∀ g, aux_sym_5251 (S.w d) g = aux_sym_5251 S.aux_sym_6643 g := fun g =>
    aux_eq_lem_12069 (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])
  have hnA : expDef_40 (aux_sym_4 (S.w d) u) = expDef_40 (aux_sym_4 S.aux_sym_6643 u) := by
    rw [eq_of_valuation_lem_237, eq_of_valuation_lem_237]
    simp only [aux_sym_2965]
  have hpp : ∀ i j, expDef_40 (aux_sym_5167.aux_sym_6426.pp D (S.w d) u i j) =
      expDef_40 (aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u i j) := by
    intro i j
    rw [of_valuation_derivation_lem_66, of_valuation_derivation_lem_66, aux_sym_2965, hnA]
  have hep : expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) u) =
      expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u) :=
    eq_of_finset_lem_296 _ Finset.univ_nonempty _ _ (fun c => hpp c.1 c.2)
  have hnn : expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6 D (S.w d) u) =
      expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 u) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [aux_eq_lem_13014, aux_eq_lem_13014, hpp, hpp]
  have aux_sym_9897 : expDef_40 (aux_sym_43 (S.w d) u) = expDef_40 (aux_sym_43 S.aux_sym_6643 u) := by
    rw [eq_of_valuation_lem_422, eq_of_valuation_lem_422]
    simp only [aux_sym_2965, hnA]
  have h_step_50798 : expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6248 D (S.w d) (S.δ d) u) =
      aux_sym_5251 S.aux_sym_6643 ((∏ i, u i) * aux_sym_5167.aux_sym_6426.aux_sym_8883 D (S.δ d) u ^ 7) *
        expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 3 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    simp only [h_step_3918, ↓reduceIte]
    rw [map_mul, map_pow, hnA]
    exact congrArg (· * _) (aux_sym_2965 _)
  apply aux_eq_lem_14641
  rw [eq_of_valuation_derivation_lem_43, eq_of_valuation_derivation_lem_43, hep, hnn, aux_sym_2965, hnA, aux_sym_9897, h_step_50798]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have aux_sym_8036 := hu.ne
  have aux_sym_3145 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_39727 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact h_step_3918.2.1),
      Valuation.map_neg]
  have h_step_23490 : S.w d (u 2) = S.w d (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact h_step_3918.2.2), Valuation.map_neg]
  have h_step_52790 : aux_sym_5251 S.aux_sym_6643 (u 0) = aux_sym_5251 S.aux_sym_6643 (u 1) := by
    rw [← aux_sym_2965 (u 0), ← aux_sym_2965 (u 1)]
    unfold aux_sym_5251
    rw [h_step_39727]
  have h_step_48503 : aux_sym_5251 S.aux_sym_6643 (u 2) = aux_sym_5251 S.aux_sym_6643 (u 3) := by
    rw [← aux_sym_2965 (u 2), ← aux_sym_2965 (u 3)]
    unfold aux_sym_5251
    rw [h_step_23490]
  have hb1 : aux_sym_5251 S.aux_sym_6643 (u 0 + u 1) ≤ aux_sym_5251 S.aux_sym_6643 (u 1) := by
    rw [← aux_sym_2965 (u 0 + u 1), ← aux_sym_2965 (u 1)]
    exact aux_mono_lem_120 h_step_3918.2.1.le
  have h_step_52102 : aux_sym_5251 S.aux_sym_6643 (u 0 + u 1) ≤ aux_sym_5251 S.aux_sym_6643 (u 3) := by
    rw [← aux_sym_2965 (u 0 + u 1), ← aux_sym_2965 (u 3)]
    exact aux_mono_lem_120 h_step_3918.2.2.le
  have h_step_36623 : aux_sym_5251 S.aux_sym_6643 (u 1) ≤ aux_sym_5251 S.aux_sym_6643 (u 0 + u 1) ∨
      aux_sym_5251 S.aux_sym_6643 (u 3) ≤ aux_sym_5251 S.aux_sym_6643 (u 0 + u 1) := by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    apply aux_sym_6804
    refine ⟨h_step_18726, ?_, ?_⟩
    · by_contra h
      rw [not_lt] at h
      exact absurd (aux_mono_lem_120 h) (not_le.mpr hc.1)
    · by_contra h
      rw [not_lt] at h
      exact absurd (aux_mono_lem_120 h) (not_le.mpr hc.2)
  have hN := eq_of_valuation_lem_237 S.aux_sym_6643 u
  have hs := eq_of_valuation_lem_422 S.aux_sym_6643 u
  have hne' : expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 u) ≤ expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u) :=
    aux_mono_lem_120 h_step_18726.le
  have h_step_39048 : expDef_40 (aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u 1 3) ≤
      expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u) :=
    aux_mono_lem_120 (Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u c.1 c.2)
      (Finset.mem_univ (1, 3)))
  have h_step_13305 : expDef_40 (aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u 2 3) ≤
      expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 u) :=
    aux_mono_lem_120 (le_max_right _ _)
  have h_step_16741 : expDef_40 (aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u 0 1) ≤
      expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 u) :=
    aux_mono_lem_120 (le_max_left _ _)
  have hP : aux_sym_5251 S.aux_sym_6643 (∏ i, u i) = aux_sym_5251 S.aux_sym_6643 (u 0) * aux_sym_5251 S.aux_sym_6643 (u 1) *
      aux_sym_5251 S.aux_sym_6643 (u 2) * aux_sym_5251 S.aux_sym_6643 (u 3) := by
    rw [Fin.prod_univ_four, eq_of_valuation_lem_168, eq_of_valuation_lem_168, eq_of_valuation_lem_168]
  have hpos : ∀ i, 0 < aux_sym_5251 S.aux_sym_6643 (u i) := fun i => lt_of_valuation_lem_145 _ (aux_sym_8036 i)
  have hβ := lt_of_valuation_lem_145 S.aux_sym_6643 aux_sym_3145
  rw [eq_of_valuation_lem_168, eq_of_valuation_lem_341]
  have hu0 := aux_sym_8036 0
  have hu1 := aux_sym_8036 1
  have hu2 := aux_sym_8036 2
  have hu3 := aux_sym_8036 3
  have h_step_7190 : 0 < expDef_40 (aux_sym_4 S.aux_sym_6643 u) := by
    rw [hN]
    exact lt_max_of_lt_right (hpos 3)
  have h_step_2910 : expDef_40 (aux_sym_4 S.aux_sym_6643 u) ≠ 0 := h_step_7190.ne'
  have h_step_15770 : 0 < expDef_40 (aux_sym_43 S.aux_sym_6643 u) := by
    rw [hs]
    exact div_pos (lt_min (lt_max_of_lt_left (hpos 0)) (lt_max_of_lt_left (hpos 2))) h_step_7190
  have he0 := aux_le_lem_2544 (aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u)
  have aux_sym_1930 := aux_le_lem_2544 (aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 u)
  have hP0 := le_of_valuation_lem_414 S.aux_sym_6643 (∏ i, u i)
  have h_step_51960 : expDef_40 (aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u 1 3) = aux_sym_5251 S.aux_sym_6643 (u 1) *
      aux_sym_5251 S.aux_sym_6643 (u 3) * aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 7 /
        expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 2 := by
    rw [of_valuation_derivation_lem_66, eq_of_valuation_lem_168, eq_of_valuation_lem_168, eq_of_valuation_lem_341]
  have h_step_46931 : expDef_40 (aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u 2 3) = aux_sym_5251 S.aux_sym_6643 (u 2) *
      aux_sym_5251 S.aux_sym_6643 (u 3) * aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3)) ^ 7 /
        expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 2 := by
    rw [of_valuation_derivation_lem_66, eq_of_valuation_lem_168, eq_of_valuation_lem_168, eq_of_valuation_lem_341]
  have h_step_869 : expDef_40 (aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 u 0 1) = aux_sym_5251 S.aux_sym_6643 (u 0) *
      aux_sym_5251 S.aux_sym_6643 (u 1) * aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1)) ^ 7 /
        expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 2 := by
    rw [of_valuation_derivation_lem_66, eq_of_valuation_lem_168, eq_of_valuation_lem_168, eq_of_valuation_lem_341]
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero hu1 hu3
  by_cases hc : S.aux_sym_6643 (u 0) = aux_sym_4 S.aux_sym_6643 u
  ·
    have h_step_45127 : expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6248 D S.aux_sym_6643 S.δ0 u) = aux_sym_5251 S.aux_sym_6643 (∏ i, u i) *
        aux_sym_5251 S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 /
          expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 4 := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6248 aux_sym_5167.aux_sym_6426.aux_sym_7353
      simp only [aux_sym_6804, hc, ↓reduceIte]
      rw [map_div₀, map_pow]
      change aux_sym_5251 S.aux_sym_6643 _ / _ = _
      rw [eq_of_valuation_lem_168, eq_of_valuation_lem_341]
    rw [h_step_45127]
    have h_step_46613 : aux_sym_5251 S.aux_sym_6643 (u 0) = expDef_40 (aux_sym_4 S.aux_sym_6643 u) := congrArg expDef_40 hc
    have h_step_26817 : aux_sym_5251 S.aux_sym_6643 (u 1) = expDef_40 (aux_sym_4 S.aux_sym_6643 u) := h_step_52790 ▸ h_step_46613
    have h_step_40186 : aux_sym_5251 S.aux_sym_6643 (u 3) ≤ expDef_40 (aux_sym_4 S.aux_sym_6643 u) := by
      rw [hN]
      exact le_max_right _ _
    have h_step_49435 : aux_sym_5251 S.aux_sym_6643 (u 0 + u 1) = aux_sym_5251 S.aux_sym_6643 (u 3) := by
      refine le_antisymm h_step_52102 ?_
      rcases h_step_36623 with h' | h'
      · linarith
      · exact h'
    have hh : u 2 / u 3 ≠ 0 := div_ne_zero hu2 hu3
    have aux_sym_8738 : (u 0 + u 1) / u 3 = -(1 + u 2 / u 3) := by
      field_simp
      linear_combination hsum
    have hk : 1 + u 2 / u 3 ≠ 0 := by
      intro h0
      apply div_ne_zero aux_sym_3145 hu3
      rw [aux_sym_8738, h0, neg_zero]
    have h_step_3492 : aux_sym_5251 S.aux_sym_6643 (u 2 / u 3) = 1 := by
      rw [eq_of_valuation_lem_459, h_step_48503]
      exact div_self (hpos 3).ne'
    have hrk : aux_sym_5251 S.aux_sym_6643 (1 + u 2 / u 3) = 1 := by
      have e : 1 + u 2 / u 3 = -((u 0 + u 1) / u 3) := by rw [aux_sym_8738, neg_neg]
      rw [e, eq_of_valuation_lem_392, eq_of_valuation_lem_459, h_step_49435]
      exact div_self (hpos 3).ne'
    have aux_sym_9572 : aux_sym_5251 S.aux_sym_6643 (aux_sym_4775 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) -
        aux_sym_4775 D S.δ0 (u 1 / u 3) (-(1 + u 2 / u 3))) ≤ max (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)))
          (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (-(1 + u 2 / u 3)))) := by
      have := aux_mono_lem_120 (le_of_derivation_lem_76 K F D S d (u 1 / u 3) (-(1 + u 2 / u 3)))
      rwa [aux_eq_lem_13014] at this
    have aux_sym_1028 := le_of_valuation_derivation_lem_197 D S.aux_sym_1668 h2 hU hh hk aux_sym_9572 h_step_3492 hrk
    have aux_sym_4936 : aux_sym_5167.aux_sym_6426.aux_sym_8883 D (S.δ d) u =
        -(1 + u 2 / u 3) * aux_sym_4775 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) / u 1 := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_8883
      rw [← aux_sym_8738]
      field_simp
    have hXZ : aux_sym_5167.aux_sym_6426.aux_sym_8883 D (S.δ d) u + u 2 / u 3 * aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1 =
        (-(1 + u 2 / u 3) * aux_sym_4775 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) +
          u 2 / u 3 * aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) / u 1 := by
      rw [aux_sym_4936]
      ring
    set X := aux_sym_5167.aux_sym_6426.aux_sym_8883 D (S.δ d) u
    set Z := u 2 / u 3 * aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1
    set E := max (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3))) /
      expDef_40 (aux_sym_4 S.aux_sym_6643 u)
    have h_step_41366 : aux_sym_5251 S.aux_sym_6643 (X + Z) ≤ E := by
      rw [hXZ, eq_of_valuation_lem_459, h_step_26817]
      exact div_le_div_of_nonneg_right aux_sym_1028 h_step_7190.le
    have hx : aux_sym_5251 S.aux_sym_6643 X ≤ max (aux_sym_5251 S.aux_sym_6643 Z) E := by
      refine (le_of_valuation_lem_252 S.aux_sym_6643 X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl h_step_41366
    have hz : aux_sym_5251 S.aux_sym_6643 Z ≤ max (aux_sym_5251 S.aux_sym_6643 X) E := by
      refine (le_of_valuation_lem_252 S.aux_sym_6643 Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl h_step_41366
    have rZ : aux_sym_5251 S.aux_sym_6643 Z = aux_sym_5251 S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) /
        expDef_40 (aux_sym_4 S.aux_sym_6643 u) := by
      simp only [Z]
      rw [eq_of_valuation_lem_459, eq_of_valuation_lem_168, h_step_3492, one_mul, h_step_26817]
    have hB : aux_sym_5251 S.aux_sym_6643 (∏ i, u i) *
        aux_sym_5251 S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 / expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 4 =
        aux_sym_5251 S.aux_sym_6643 (∏ i, u i) * aux_sym_5251 S.aux_sym_6643 Z ^ 7 *
          expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 3 := by
      rw [rZ]
      field_simp
    have h_step_4308 : 0 ≤ E := div_nonneg ((le_of_valuation_lem_414 _ _).trans (le_max_left _ _)) h_step_7190.le
    have hMb : aux_sym_5251 S.aux_sym_6643 (∏ i, u i) * E ^ 7 * expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 3 ≤
        max (expDef_40 (aux_sym_43 S.aux_sym_6643 u) * expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u))
          (expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 u)) := by
      simp only [E]
      rcases le_total (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) h_step_13305)
        rw [h_step_46931, hP, h_step_46613, h_step_26817, h_step_48503]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left h_step_39048 h_step_15770.le))
        rw [h_step_51960, hP, hs, h_step_46613, h_step_26817, h_step_48503, max_self, max_self, min_eq_right h_step_40186]
        field_simp
    have cl := aux_le_lem_10333 hP0 h_step_7190.le (le_of_valuation_lem_414 _ _) (le_of_valuation_lem_414 _ _)
      hx hz hMb
    rw [hB]
    have h_step_20824 : aux_sym_5251 S.aux_sym_6643 (u 0 + u 1) / expDef_40 (aux_sym_4 S.aux_sym_6643 u) =
        expDef_40 (aux_sym_43 S.aux_sym_6643 u) := by
      rw [hs, h_step_52790, h_step_48503, max_self, max_self, h_step_26817, min_eq_right h_step_40186, h_step_49435]
    exact aux_eq_lem_6131 he0 aux_sym_1930 hne' h_step_15770 h_step_20824 
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (le_of_valuation_lem_414 _ _) 7))
        (pow_nonneg h_step_7190.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (le_of_valuation_lem_414 _ _) 7))
        (pow_nonneg h_step_7190.le 3)) cl.1 cl.2
  ·
    have h_step_45127 : expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6248 D S.aux_sym_6643 S.δ0 u) = aux_sym_5251 S.aux_sym_6643 (∏ i, u i) *
        aux_sym_5251 S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 /
          expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 4 := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6248 aux_sym_5167.aux_sym_6426.aux_sym_7353
      simp only [aux_sym_6804, hc, ↓reduceIte]
      rw [map_div₀, map_pow, eq_of_valuation_lem_395]
      change aux_sym_5251 S.aux_sym_6643 _ / _ = _
      rw [prod_eq_lem_69, eq_of_valuation_lem_168, eq_of_valuation_lem_341]
      rfl
    rw [h_step_45127]
    have h_step_29548 : aux_sym_5251 S.aux_sym_6643 (u 1) ≠ 0 := (hpos 1).ne'
    have h_step_46613 : aux_sym_5251 S.aux_sym_6643 (u 0) ≠ expDef_40 (aux_sym_4 S.aux_sym_6643 u) := fun h =>
      hc (aux_eq_lem_7408 (S.aux_sym_4058 _) (eq_zero_of_derivation_lem_65 S u) h)
    have hN' : expDef_40 (aux_sym_4 S.aux_sym_6643 u) =
        max (aux_sym_5251 S.aux_sym_6643 (u 1)) (aux_sym_5251 S.aux_sym_6643 (u 3)) := by
      rw [hN, h_step_52790, h_step_48503]
      simp only [max_self, max_assoc]
    have h_step_6252 : aux_sym_5251 S.aux_sym_6643 (u 1) ≤ aux_sym_5251 S.aux_sym_6643 (u 3) := by
      by_contra h
      rw [not_le] at h
      apply h_step_46613
      rw [hN', h_step_52790, max_eq_left h.le]
    have h_step_40186 : aux_sym_5251 S.aux_sym_6643 (u 3) = expDef_40 (aux_sym_4 S.aux_sym_6643 u) := by
      rw [hN', max_eq_right h_step_6252]
    have h_step_40923 : aux_sym_5251 S.aux_sym_6643 (u 1) < aux_sym_5251 S.aux_sym_6643 (u 3) := by
      refine lt_of_le_of_ne h_step_6252 (fun h => h_step_46613 ?_)
      rw [h_step_52790, h, h_step_40186]
    have h_step_10953 : aux_sym_5251 S.aux_sym_6643 (u 0 + u 1) = aux_sym_5251 S.aux_sym_6643 (u 1) := by
      refine le_antisymm hb1 ?_
      rcases h_step_36623 with h' | h'
      · exact h'
      · linarith
    have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero aux_sym_3145 hu3
    have aux_sym_7858 : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) = -(u 0 / u 1) := by
      field_simp
      ring
    have e2 : -(1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) = u 0 / u 1 := by
      rw [aux_sym_7858, neg_neg]
    have aux_sym_10544 : (u 1 / u 3)⁻¹ = u 3 / u 1 := inv_div _ _
    have hA : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) ≠ 0 := by
      rw [aux_sym_7858]
      exact neg_ne_zero.mpr (div_ne_zero hu0 hu1)
    have aux_sym_9763 : aux_sym_5251 S.aux_sym_6643 ((u 0 + u 1) / u 3) = aux_sym_5251 S.aux_sym_6643 (u 1 / u 3) := by
      rw [eq_of_valuation_lem_459, eq_of_valuation_lem_459, h_step_10953]
    have h_step_11615 : aux_sym_5251 S.aux_sym_6643 (1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) ≤ 1 := by
      rw [aux_sym_7858, eq_of_valuation_lem_392, eq_of_valuation_lem_459, h_step_52790, div_self (hpos 1).ne']
    have aux_sym_9572 : aux_sym_5251 S.aux_sym_6643 (aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        aux_sym_4775 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ max (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)))
          (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D ((u 0 + u 1) / u 3))) := by
      have := aux_mono_lem_120 (le_of_derivation_lem_76 K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
      rwa [aux_eq_lem_13014] at this
    have aux_sym_1028 := le_of_valuation_derivation_lem_8 D S.aux_sym_1668 h2 hU hb hA aux_sym_9572 aux_sym_9763 h_step_11615
    rw [e2, aux_sym_7858, aux_sym_10544] at aux_sym_1028
    have h_step_55938 : aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D ((u 0 + u 1) / u 3)) ≤
        max (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1))) := by
      have eg : (u 0 + u 1) / u 3 = u 1 / u 3 * (1 + u 0 / u 1) := by
        field_simp
        ring
      have hg : 1 + u 0 / u 1 ≠ 0 := by
        intro h0
        apply hb
        rw [eg, h0, mul_zero]
      have h_step_47391 : aux_sym_5251 S.aux_sym_6643 (1 + u 0 / u 1) = aux_sym_5251 S.aux_sym_6643 (u 0 / u 1) := by
        have e : 1 + u 0 / u 1 = (u 0 + u 1) / u 1 := by rw [add_div, div_self hu1, add_comm]
        rw [e, eq_of_valuation_lem_459, eq_of_valuation_lem_459, h_step_10953, h_step_52790]
      rw [eg]
      exact (le_of_valuation_derivation_lem_391 D _ hU hg).trans
        (max_le_max le_rfl (le_of_eq (eq_of_valuation_derivation_lem_89 D _ h_step_47391)))
    have aux_sym_4936 : aux_sym_5167.aux_sym_6426.aux_sym_8883 D (S.δ d) u =
        (u 0 + u 1) / u 3 * aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_8883
      field_simp
    have hXZ : aux_sym_5167.aux_sym_6426.aux_sym_8883 D (S.δ d) u + u 0 / u 3 * aux_sym_4775 D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1 =
        ((u 0 + u 1) / u 3 * aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
          u 1 / u 3 * -(u 0 / u 1) * aux_sym_4775 D S.δ0 (u 3 / u 1) (u 0 / u 1)) / u 1 := by
      rw [aux_sym_4936]
      field_simp
      ring
    set X := aux_sym_5167.aux_sym_6426.aux_sym_8883 D (S.δ d) u
    set Z := u 0 / u 3 * aux_sym_4775 D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1
    set E := max (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1))) /
      expDef_40 (aux_sym_4 S.aux_sym_6643 u)
    have h_step_41366 : aux_sym_5251 S.aux_sym_6643 (X + Z) ≤ E := by
      rw [hXZ, eq_of_valuation_lem_459]
      refine (div_le_div_of_nonneg_right (aux_sym_1028.trans (mul_le_mul_of_nonneg_left
        (max_le (le_max_left _ _) h_step_55938) (le_of_valuation_lem_414 _ _))) (hpos 1).le).trans (le_of_eq ?_)
      simp only [E]
      rw [eq_of_valuation_lem_459, h_step_40186]
      exact aux_eq_lem_9697 _ _ _ h_step_29548
    have hx : aux_sym_5251 S.aux_sym_6643 X ≤ max (aux_sym_5251 S.aux_sym_6643 Z) E := by
      refine (le_of_valuation_lem_252 S.aux_sym_6643 X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl h_step_41366
    have hz : aux_sym_5251 S.aux_sym_6643 Z ≤ max (aux_sym_5251 S.aux_sym_6643 X) E := by
      refine (le_of_valuation_lem_252 S.aux_sym_6643 Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl h_step_41366
    have rZ : aux_sym_5251 S.aux_sym_6643 Z = aux_sym_5251 S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 3 / u 1) (u 0 / u 1)) /
        expDef_40 (aux_sym_4 S.aux_sym_6643 u) := by
      simp only [Z]
      rw [eq_of_valuation_lem_459, eq_of_valuation_lem_168, eq_of_valuation_lem_459, h_step_52790, h_step_40186]
      field_simp
    have hB : aux_sym_5251 S.aux_sym_6643 (∏ i, u i) *
        aux_sym_5251 S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 / expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 4 =
        aux_sym_5251 S.aux_sym_6643 (∏ i, u i) * aux_sym_5251 S.aux_sym_6643 Z ^ 7 *
          expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 3 := by
      rw [rZ]
      field_simp
    have h_step_4308 : 0 ≤ E := div_nonneg ((le_of_valuation_lem_414 _ _).trans (le_max_left _ _)) h_step_7190.le
    have hsa : expDef_40 (aux_sym_43 S.aux_sym_6643 u) =
        aux_sym_5251 S.aux_sym_6643 (u 1) / expDef_40 (aux_sym_4 S.aux_sym_6643 u) := by
      rw [hs, h_step_52790, h_step_48503, max_self, max_self, min_eq_left h_step_6252]
    have hMb : aux_sym_5251 S.aux_sym_6643 (∏ i, u i) * E ^ 7 * expDef_40 (aux_sym_4 S.aux_sym_6643 u) ^ 3 ≤
        max (expDef_40 (aux_sym_43 S.aux_sym_6643 u) * expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u))
          (expDef_40 (aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 u)) := by
      simp only [E]
      rcases le_total (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) (aux_sym_5251 S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) h_step_16741)
        rw [h_step_869, hP, h_step_52790, h_step_48503, ← h_step_40186]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left h_step_39048 h_step_15770.le))
        rw [h_step_51960, hP, hsa, h_step_52790, h_step_48503, ← h_step_40186]
        field_simp
    have cl := aux_le_lem_10333 hP0 h_step_7190.le (le_of_valuation_lem_414 _ _) (le_of_valuation_lem_414 _ _)
      hx hz hMb
    rw [hB]
    have h_step_20824 : aux_sym_5251 S.aux_sym_6643 (u 0 + u 1) / expDef_40 (aux_sym_4 S.aux_sym_6643 u) =
        expDef_40 (aux_sym_43 S.aux_sym_6643 u) := by
      rw [hsa, h_step_10953]
    exact aux_eq_lem_6131 he0 aux_sym_1930 hne' h_step_15770 h_step_20824
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (le_of_valuation_lem_414 _ _) 7))
        (pow_nonneg h_step_7190.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (le_of_valuation_lem_414 _ _) 7))
        (pow_nonneg h_step_7190.le 3)) cl.1 cl.2

namespace AuxNs4338

theorem aux_sym_9759 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem eq_of_valuation_lem_306 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [aux_sym_9759]; rfl
  unfold aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem aux_lem_17142 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_derivation_lem_318 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g h : F) : aux_sym_4775 D δ g h = - aux_sym_4775 D δ h g := by
  unfold aux_sym_4775 symbol
  rw [mul_comm h g]
  ring

theorem eq_zero_of_derivation_lem_58 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g : F) : aux_sym_4775 D δ g g = 0 := by
  unfold aux_sym_4775 symbol
  simp

theorem eq_zero_of_valuation_lem_29 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h
  have h' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  linear_combination -h'

theorem le_of_valuation_lem_210 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, mul_one, mul_one, Nat.cast_ofNat] at h
  exact h

theorem le_of_valuation_lem_56 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hδ.add 1 (-1)
  have e : δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) := by
    rw [add_neg_cancel, eq_zero_of_valuation_lem_29 w δ hδ]; ring
  rw [e, Valuation.map_neg, Valuation.map_neg, Valuation.map_one, max_self, mul_one,
    Nat.cast_ofNat] at h
  have e2 : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e2]
  exact (Valuation.map_sub w _ _).trans (max_le h (le_of_valuation_lem_210 w δ hδ))

theorem le_of_valuation_lem_169 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : aux_sym_49 2 w δ) (y : F) : w (δ (-y) + δ y) ≤ w 2 * w y := by
  have h := hδ.mul (-1) y
  have e : δ (-1 * y) - -1 * δ y - y * δ (-1) = δ (-y) + δ y - y * δ (-1) := by
    rw [neg_one_mul]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, one_mul, Nat.cast_ofNat] at h
  have h2 : w (y * δ (-1)) ≤ w 2 * w y := by
    rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul_left (le_of_valuation_lem_56 w δ hδ) _
  have e2 : δ (-y) + δ y = (δ (-y) + δ y - y * δ (-1)) + y * δ (-1) := by ring
  rw [e2]
  exact (Valuation.map_add w _ _).trans (max_le h h2)

theorem le_of_valuation_derivation_lem_322 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (g y : F)
    (hg : g ≠ 0) (hy : y ≠ 0) :
    w (aux_sym_4775 D δ g (-y) - aux_sym_4775 D δ g y) ≤ w (aux_sym_165 D g) ∧ w (aux_sym_4775 D δ g 1) ≤ w (aux_sym_165 D g) := by
  have aux_sym_5848 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hwy : (0 : Γ) < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  constructor
  · have key : 2 * y * (aux_sym_4775 D δ g (-y) - aux_sym_4775 D δ g y) = (δ (-y) + δ y) * aux_sym_165 D g := by
      unfold aux_sym_4775 symbol aux_sym_165
      rw [map_neg]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul] at hk
    have hle : w 2 * w y * w (aux_sym_4775 D δ g (-y) - aux_sym_4775 D δ g y) ≤ w 2 * w y * w (aux_sym_165 D g) := by
      rw [hk]
      exact mul_le_mul_left (le_of_valuation_lem_169 w δ hδ y) _
    exact (mul_le_mul_iff_right₀ (mul_pos aux_sym_5848 hwy)).1 hle
  · have key : 2 * aux_sym_4775 D δ g 1 = -(δ 1) * aux_sym_165 D g := by
      unfold aux_sym_4775 symbol aux_sym_165
      rw [Derivation.map_one_eq_zero]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg] at hk
    have hle : w 2 * w (aux_sym_4775 D δ g 1) ≤ w 2 * w (aux_sym_165 D g) := by
      rw [hk]
      exact mul_le_mul_left (le_of_valuation_lem_210 w δ hδ) _
    exact (mul_le_mul_iff_right₀ aux_sym_5848).1 hle

theorem le_of_valuation_derivation_lem_116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) :
    w ((1 + h) * aux_sym_4775 D δ g (1 + h) - h * aux_sym_4775 D δ g h) ≤ max 1 (w h) * w (aux_sym_165 D g) := by
  have hD : D (1 + h) = D h := by simp
  have aux_sym_8526 : (1 + h) * aux_sym_4775 D δ g (1 + h) - h * aux_sym_4775 D δ g h =
      -((δ (1 + h) - δ h) * aux_sym_165 D g) / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [hD]
    field_simp
    ring
  have aux_sym_5848 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have aux_sym_1538 : w (δ 1) ≤ w (2 : F) := by
    have hm := hδ.mul 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one, one_mul]; ring
    rw [e, Valuation.map_neg] at hm
    simpa using hm
  have hda : w (δ (1 + h) - δ 1 - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have ha := hδ.add 1 h
    simpa using ha
  have hdiff : w (δ (1 + h) - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have e : δ (1 + h) - δ h = δ 1 + (δ (1 + h) - δ 1 - δ h) := by ring
    rw [e]
    refine le_trans (Valuation.map_add w _ _) (max_le ?_ hda)
    exact le_trans aux_sym_1538 (le_mul_of_one_le_right' (le_max_left _ _))
  rw [aux_sym_8526, Valuation.map_div, Valuation.map_neg, Valuation.map_mul]
  rw [div_le_iff₀ (zero_lt_iff.mpr aux_sym_5848)]
  calc w (δ (1 + h) - δ h) * w (aux_sym_165 D g) ≤ w (2 : F) * max 1 (w h) * w (aux_sym_165 D g) :=
        by gcongr
    _ = max 1 (w h) * w (aux_sym_165 D g) * w 2 := by rw [mul_assoc, mul_comm]

theorem le_of_valuation_derivation_lem_155 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (g x y : F)
    (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (aux_sym_4775 D δ g (x * y) - aux_sym_4775 D δ g x - aux_sym_4775 D δ g y) ≤ w (aux_sym_165 D g) := by
  have hE := hδ.mul x y
  have hcast : ((2 : ℕ) : F) = 2 := by norm_num
  rw [hcast] at hE
  have key : aux_sym_4775 D δ g (x * y) - aux_sym_4775 D δ g x - aux_sym_4775 D δ g y =
      -((δ (x * y) - x * δ y - y * δ x) / (x * y)) * aux_sym_165 D g / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, map_div₀, map_mul, Valuation.map_neg, map_div₀, map_mul]
  have h_step_14473 : w 2 ≠ 0 := by simpa using h2
  have hxw : w x ≠ 0 := by simpa using hx
  have hyw : w y ≠ 0 := by simpa using hy
  have hb : w 2 * (w x * w y) ≠ 0 := mul_ne_zero h_step_14473 (mul_ne_zero hxw hyw)
  have hle : w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) ≤ 1 :=
    (div_le_one₀ (zero_lt_iff.mpr hb)).mpr hE
  calc w (δ (x * y) - x * δ y - y * δ x) / (w x * w y) * w (aux_sym_165 D g) / w 2
      = w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) * w (aux_sym_165 D g) := by
        field_simp
    _ ≤ 1 * w (aux_sym_165 D g) := by gcongr
    _ = w (aux_sym_165 D g) := one_mul _

theorem eq_of_valuation_lem_472 {F : Type} [Field F] (w : Valuation F Γ) (A B : F) (e : Γ)
    (h : w (A - B) ≤ e) : max (w A) e = max (w B) e := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc w A = w ((A - B) + B) := by rw [sub_add_cancel]
      _ ≤ max (w (A - B)) (w B) := w.map_add _ _
      _ ≤ max (w B) e := max_le (h.trans (le_max_right _ _)) (le_max_left _ _)
  · refine max_le ?_ (le_max_right _ _)
    calc w B = w (A - (A - B)) := by rw [sub_sub_cancel]
      _ ≤ max (w A) (w (A - B)) := w.map_sub _ _
      _ ≤ max (w A) e := max_le (le_max_left _ _) (h.trans (le_max_right _ _))

theorem aux_eq_lem_1331 (P x y e E : Γ) (hxy : max x e = max y e) (hP : P * e ^ 7 ≤ E) :
    max E (P * x ^ 7) = max E (P * y ^ 7) := by
  have hm : Monotone fun z : Γ => P * z ^ 7 :=
    fun a b hab => by
      dsimp only; rw [mul_comm P, mul_comm P]; exact mul_le_mul_left (pow_le_pow_left' hab 7) P
  have key : ∀ z : Γ, max E (P * z ^ 7) = max E (P * max z e ^ 7) := by
    intro z
    rw [show P * max z e ^ 7 = max (P * z ^ 7) (P * e ^ 7) from hm.map_max,
      max_comm (P * z ^ 7), ← max_assoc, max_eq_left hP]
  rw [key x, key y, hxy]

theorem le_of_valuation_derivation_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (g t : F)
    (hg : g ≠ 0) (aux_sym_9449 : t ≠ 0) (ht : w t < 1) (h1t : 1 - t ≠ 0) :
    w ((1 - t) * aux_sym_4775 D δ g ((-1) * (g * (1 - t))) + t * aux_sym_4775 D δ g (g * t)) ≤ w (aux_sym_165 D g) := by
  have hwt : w t ≤ 1 := ht.le
  have h_step_44617 : w (1 - t) ≤ 1 := by
    calc w (1 - t) ≤ max (w 1) (w t) := w.map_sub _ _
      _ ≤ 1 := by rw [w.map_one]; exact max_le le_rfl hwt
  obtain ⟨hA1, hA2⟩ := le_of_valuation_derivation_lem_322 D w δ hδ h2 g 1 hg one_ne_zero
  have a3 : w (aux_sym_4775 D δ g (-1)) ≤ w (aux_sym_165 D g) := by
    have := w.map_add_le hA1 hA2
    rwa [sub_add_cancel] at this
  have a1 := le_of_valuation_derivation_lem_155 D w δ hδ h2 g (-1) (g * (1 - t)) hg (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero hg h1t)
  have a2 := le_of_valuation_derivation_lem_155 D w δ hδ h2 g g (1 - t) hg hg h1t
  have aux_sym_6438 := le_of_valuation_derivation_lem_116 D w δ hδ h2 g (-t) hg (neg_ne_zero.mpr aux_sym_9449)
    (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, Valuation.map_neg, max_eq_left hwt, one_mul] at aux_sym_6438
  have aux_sym_6135 := (le_of_valuation_derivation_lem_322 D w δ hδ h2 g t hg aux_sym_9449).1
  have aux_sym_1912 := le_of_valuation_derivation_lem_155 D w δ hδ h2 g g t hg hg aux_sym_9449
  have hE : (1 - t) * aux_sym_4775 D δ g ((-1) * (g * (1 - t))) + t * aux_sym_4775 D δ g (g * t) =
      (1 - t) * ((aux_sym_4775 D δ g ((-1) * (g * (1 - t))) - aux_sym_4775 D δ g (-1) - aux_sym_4775 D δ g (g * (1 - t)))
        + (aux_sym_4775 D δ g (g * (1 - t)) - aux_sym_4775 D δ g g - aux_sym_4775 D δ g (1 - t)) + aux_sym_4775 D δ g (-1))
      + ((1 - t) * aux_sym_4775 D δ g (1 - t) - -t * aux_sym_4775 D δ g (-t))
      - t * (aux_sym_4775 D δ g (-t) - aux_sym_4775 D δ g t) + t * (aux_sym_4775 D δ g (g * t) - aux_sym_4775 D δ g g - aux_sym_4775 D δ g t) := by
    rw [eq_zero_of_derivation_lem_58]; ring
  rw [hE]
  refine w.map_add_le (w.map_sub_le (w.map_add_le ?_ aux_sym_6438) ?_) ?_
  · rw [w.map_mul]
    exact (mul_le_of_le_one_left' h_step_44617).trans (w.map_add_le (w.map_add_le a1 a2) a3)
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans aux_sym_6135
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans aux_sym_1912

theorem eq_of_valuation_derivation_lem_311 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (hN : aux_sym_7087 D w v) (h3 : w (v 3) = aux_sym_4 w v) :
    max (aux_sym_2 D w v) (aux_sym_7353 D w δ (v ∘ Equiv.swap 0 2)) = max (aux_sym_2 D w v) (aux_sym_6248 D w δ v) := by
  have aux_sym_8036 := aux_sym_6589.ne
  have aux_sym_10642 := aux_sym_8036 0
  have hv1 := aux_sym_8036 1
  have aux_sym_3543 := aux_sym_8036 2
  have h_step_38136 := aux_sym_8036 3
  have h_step_38790 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (aux_sym_8036 3)
  have h_step_25092 : 0 < w (v 3) := zero_lt_iff.mpr h_step_38790
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]; exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have aux_sym_989 : v 0 + v 1 ≠ 0 := aux_sym_6589.off 0 1 (by decide)
  have hg : v 1 / v 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have aux_sym_9449 : (v 0 + v 1) / v 1 ≠ 0 := div_ne_zero aux_sym_989 (aux_sym_8036 1)
  have hwt : w ((v 0 + v 1) / v 1) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 1)))).mpr hN.2.1
  have h1t : w (1 - (v 0 + v 1) / v 1) = 1 := w.map_one_sub_of_lt hwt
  have h_step_3573 : 1 - (v 0 + v 1) / v 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1t; exact zero_ne_one h1t
  have hy : v 0 / v 3 = (-1) * (v 1 / v 3 * (1 - (v 0 + v 1) / v 1)) := by
    field_simp; ring
  have hh : (v 0 + v 1) / v 3 = v 1 / v 3 * ((v 0 + v 1) / v 1) := by
    field_simp
  have h_step_1806 := le_of_valuation_derivation_lem_84 D w δ hδ h2 (v 1 / v 3) ((v 0 + v 1) / v 1) hg aux_sym_9449 hwt h_step_3573
  rw [← hy, ← hh] at h_step_1806
  have hmax := eq_of_valuation_lem_472 w ((1 - (v 0 + v 1) / v 1) * aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3))
    (-((v 0 + v 1) / v 1 * aux_sym_4775 D δ (v 1 / v 3) ((v 0 + v 1) / v 3))) (w (aux_sym_165 D (v 1 / v 3)))
    (by rwa [sub_neg_eq_add])
  rw [w.map_mul, h1t, one_mul, Valuation.map_neg] at hmax
  have e1 : (v ∘ Equiv.swap 0 2) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 0 2) 2 = v 0 := by simp
  have aux_sym_7858 : (v ∘ Equiv.swap 0 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have aux_sym_8200 : ∏ i, (v ∘ Equiv.swap 0 2) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 2) v
  have hjk : aux_sym_7353 D w δ (v ∘ Equiv.swap 0 2) =
      w ((∏ i, v i) / v 3 ^ 4) * w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    unfold aux_sym_7353
    rw [aux_sym_8200, aux_sym_9759, ← h3, e1, e2, aux_sym_7858, w.map_mul, w.map_div, w.map_pow, w.map_pow,
      mul_div_right_comm]
  have hjs : aux_sym_6248 D w δ v = w ((∏ i, v i) / v 3 ^ 4) *
      w ((v 0 + v 1) / v 1 * aux_sym_4775 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
    unfold aux_sym_6248 aux_sym_8883
    rw [ite_cond_eq_true _ _ (eq_true hN), ← h3, ← w.map_pow (v 3), ← w.map_mul, ← w.map_pow,
      ← w.map_mul]
    congr 1
    field_simp
  have hP : w ((∏ i, v i) / v 3 ^ 4) * w (aux_sym_165 D (v 1 / v 3)) ^ 7 ≤ aux_sym_2 D w v := by
    have aux_sym_8526 : (∏ i, v i) / v 3 ^ 4 * aux_sym_165 D (v 1 / v 3) ^ 7 =
        (v 0 / v 3) * (v 2 / v 3) * (v 1 * v 3 * aux_sym_165 D (v 1 / v 3) ^ 7 / v 3 ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    have h0 : w (v 0 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ h_step_25092).mpr (hle 0)
    have h2' : w (v 2 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ h_step_25092).mpr (hle 2)
    calc w ((∏ i, v i) / v 3 ^ 4) * w (aux_sym_165 D (v 1 / v 3)) ^ 7
        = w (v 0 / v 3) * w (v 2 / v 3) * pp D w v 1 3 := by
          unfold pp
          rw [← h3, ← w.map_pow, ← w.map_mul, aux_sym_8526, w.map_mul, w.map_mul,
            w.map_div (v 1 * v 3 * aux_sym_165 D (v 1 / v 3) ^ 7), w.map_pow]
      _ ≤ pp D w v 1 3 := mul_le_of_le_one_left' (mul_le_one' h0 h2')
      _ ≤ aux_sym_2 D w v := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
          (Finset.mem_univ (1, 3))
  rw [hjk, hjs]
  exact aux_eq_lem_1331 _ _ _ _ _ hmax hP

theorem le_of_valuation_derivation_lem_255 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (aux_sym_4775 D δ g (-(1 + h))) ≤ max (w h * w (aux_sym_4775 D δ g h)) (w (aux_sym_165 D g)) := by
  obtain ⟨hA, -⟩ := le_of_valuation_derivation_lem_322 D w δ hδ h2 g (1 + h) hg h1
  have hB := le_of_valuation_derivation_lem_116 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hy : w (1 + h) = 1 := w.map_one_add_of_lt hlt
  have h_step_22707 : w (aux_sym_4775 D δ g (1 + h)) ≤ max (w h * w (aux_sym_4775 D δ g h)) (w (aux_sym_165 D g)) := by
    have e : (1 + h) * aux_sym_4775 D δ g (1 + h) =
        ((1 + h) * aux_sym_4775 D δ g (1 + h) - h * aux_sym_4775 D δ g h) + h * aux_sym_4775 D δ g h := by ring
    have hm := w.map_add ((1 + h) * aux_sym_4775 D δ g (1 + h) - h * aux_sym_4775 D δ g h) (h * aux_sym_4775 D δ g h)
    rw [← e, w.map_mul, hy, one_mul, w.map_mul h] at hm
    exact hm.trans (max_le (hB.trans (le_max_right _ _)) (le_max_left _ _))
  have e2 : aux_sym_4775 D δ g (-(1 + h)) =
      (aux_sym_4775 D δ g (-(1 + h)) - aux_sym_4775 D δ g (1 + h)) + aux_sym_4775 D δ g (1 + h) := by ring
  rw [e2]
  exact (w.map_add _ _).trans (max_le (hA.trans (le_max_right _ _)) h_step_22707)

theorem le_of_valuation_derivation_lem_246 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (hN : aux_sym_7087 D w v) (h3 : w (v 3) = aux_sym_4 w v) :
    aux_sym_7353 D w δ v ≤ max (aux_sym_2 D w v) (aux_sym_6248 D w δ v) := by
  have aux_sym_8036 := aux_sym_6589.ne
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using aux_sym_6589.eq
  have hle : ∀ i, w (v i) ≤ aux_sym_4 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hn : aux_sym_4 w v ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (aux_sym_8036 3)
  have hpos : ∀ k : ℕ, 0 < aux_sym_4 w v ^ k := fun k => zero_lt_iff.2 (pow_ne_zero k hn)
  have aux_sym_989 : v 0 + v 1 ≠ 0 := aux_sym_6589.off 0 1 (by decide)
  set h := (v 0 + v 1) / v 3 with h_step_45035
  set g := v 1 / v 3 with h_step_29048
  have hh : h ≠ 0 := div_ne_zero aux_sym_989 (aux_sym_8036 3)
  have hg : g ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have heq : v 2 / v 3 = -(1 + h) := by
    rw [h_step_45035]; field_simp [aux_sym_8036 3]; linear_combination hsum
  have h1 : 1 + h ≠ 0 := by
    intro h0; apply div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3); rw [heq, h0, neg_zero]
  have hlt : w h < 1 := by
    rw [h_step_45035, w.map_div, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (aux_sym_8036 3)))]
    exact hN.2.2
  have aux_sym_5952 := le_of_valuation_derivation_lem_255 D w δ hδ h2 g h hg hh h1 hlt
  set P := ∏ i, v i with h_step_33787
  unfold aux_sym_7353
  rw [← h_step_29048, heq, div_le_iff₀ (hpos 4)]
  rcases le_max_iff.1 aux_sym_5952 with h_step_6214 | h_step_29992
  ·
    have aux_sym_7117 : aux_sym_8883 D δ v = h * aux_sym_4775 D δ g h / v 1 := by
      unfold aux_sym_8883; rw [← h_step_29048, h_step_45035]; ring
    have hjs : aux_sym_6248 D w δ v = w (P * (h * aux_sym_4775 D δ g h / v 1) ^ 7) * aux_sym_4 w v ^ 3 := by
      unfold aux_sym_6248; rw [if_pos hN, aux_sym_7117]
    have e1 : P * (h * aux_sym_4775 D δ g h) ^ 7 = P * (h * aux_sym_4775 D δ g h / v 1) ^ 7 * v 1 ^ 7 := by
      field_simp [aux_sym_8036 1]
    calc w (P * aux_sym_4775 D δ g (-(1 + h)) ^ 7) = w P * w (aux_sym_4775 D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * (w h * w (aux_sym_4775 D δ g h)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le h_step_6214 7) _
      _ = w (P * (h * aux_sym_4775 D δ g h / v 1) ^ 7) * w (v 1) ^ 7 := by
          rw [← w.map_mul h, ← w.map_pow, ← w.map_mul, e1, w.map_mul, w.map_pow]
      _ ≤ w (P * (h * aux_sym_4775 D δ g h / v 1) ^ 7) * aux_sym_4 w v ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le (hle 1) 7) _
      _ = aux_sym_6248 D w δ v * aux_sym_4 w v ^ 4 := by rw [hjs, mul_assoc, ← pow_add]
      _ ≤ max (aux_sym_2 D w v) (aux_sym_6248 D w δ v) * aux_sym_4 w v ^ 4 := mul_le_mul_left (le_max_right _ _) _
  ·
    have hpp : pp D w v 1 3 ≤ aux_sym_2 D w v :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
    have aux_sym_755 : pp D w v 1 3 * aux_sym_4 w v ^ 4 = w (v 1) * w (v 3) * w (aux_sym_165 D g) ^ 7 * aux_sym_4 w v ^ 2 := by
      unfold pp
      rw [← h_step_29048, w.map_mul, w.map_mul, w.map_pow, div_mul_eq_mul_div, mul_div_assoc]
      have : aux_sym_4 w v ^ 4 / aux_sym_4 w v ^ 2 = aux_sym_4 w v ^ 2 := by
        rw [div_eq_iff (pow_ne_zero 2 hn), ← pow_add]
      rw [this]
    calc w (P * aux_sym_4775 D δ g (-(1 + h)) ^ 7) = w P * w (aux_sym_4775 D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * w (aux_sym_165 D g) ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le h_step_29992 7) _
      _ = w (v 1) * w (v 3) * w (aux_sym_165 D g) ^ 7 * (w (v 0) * w (v 2)) := by
          rw [h_step_33787, Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]; ac_rfl
      _ ≤ w (v 1) * w (v 3) * w (aux_sym_165 D g) ^ 7 * (aux_sym_4 w v * aux_sym_4 w v) :=
          mul_le_mul_right (mul_le_mul' (hle 0) (hle 2)) _
      _ = pp D w v 1 3 * aux_sym_4 w v ^ 4 := by rw [aux_sym_755, sq]
      _ ≤ max (aux_sym_2 D w v) (aux_sym_6248 D w δ v) * aux_sym_4 w v ^ 4 :=
          mul_le_mul_left (hpp.trans (le_max_left _ _)) _

theorem le_of_valuation_lem_398 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h1 : w (x - y) ≤ M) (h2 : w y ≤ M) : w x ≤ M := by
  have := w.map_add_le h1 h2
  simpa using this

theorem le_of_valuation_lem_41 {F : Type} [Field F] (w : Valuation F Γ) {a b c : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) (hc : w c ≤ M) : w (a + b + c) ≤ M :=
  w.map_add_le (w.map_add_le ha hb) hc

theorem le_of_valuation_lem_415 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).mpr hy
  rw [map_div₀, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ w y * (w y)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hy'

theorem le_of_valuation_lem_34 {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (hc : w c ≤ 1) :
    w (x * c) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_right' hc

theorem le_of_valuation_lem_421 {F : Type} [Field F] (w : Valuation F Γ) (P x y : F)
    (h : w x ≤ w y) : w (P * x ^ 7) ≤ w (P * y ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]
  gcongr

theorem le_of_valuation_derivation_lem_172 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (aux_sym_4775 D δ g (-(1 + h))) ≤ max (w (h * aux_sym_4775 D δ g h)) (w (aux_sym_165 D g)) := by
  have hA := (le_of_valuation_derivation_lem_322 D w δ hδ h2 g (1 + h) hg h1).1
  have hB := le_of_valuation_derivation_lem_116 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hu : w (1 + h) = 1 := Valuation.map_one_add_of_lt w hlt
  have e1 : w (aux_sym_4775 D δ g (1 + h)) ≤ max (w (h * aux_sym_4775 D δ g h)) (w (aux_sym_165 D g)) := by
    have := le_of_valuation_lem_398 w (x := (1 + h) * aux_sym_4775 D δ g (1 + h)) (y := h * aux_sym_4775 D δ g h)
      (hB.trans (le_max_right _ _)) (le_max_left _ _)
    rwa [map_mul, hu, one_mul] at this
  exact le_of_valuation_lem_398 w (hA.trans (le_max_right _ _)) e1

theorem le_of_valuation_derivation_lem_45 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (ht : w (h / g) < 1) :
    w (aux_sym_4775 D δ h (-(g * (1 - h / g)))) ≤ max (w (aux_sym_4775 D δ g h)) (w (aux_sym_165 D h)) := by
  set M := max (w (aux_sym_4775 D δ g h)) (w (aux_sym_165 D h)) with h_step_20107
  set t := h / g with h_step_40009
  have hM : w (aux_sym_165 D h) ≤ M := le_max_right _ _
  have aux_sym_5952 : w (aux_sym_4775 D δ h g) ≤ M := by
    rw [eq_of_derivation_lem_318, Valuation.map_neg]
    exact le_max_left _ _
  have aux_sym_9449 : t ≠ 0 := div_ne_zero hh hg
  have hnt : w (-t) < 1 := by rwa [Valuation.map_neg]
  have hu : w (1 + -t) = 1 := Valuation.map_one_add_of_lt w hnt
  have h1t : 1 + -t ≠ 0 := by
    intro e
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have h_step_6279 : 1 - t ≠ 0 := by rwa [sub_eq_add_neg]
  have h_step_7240 : w (aux_sym_4775 D δ h g⁻¹) ≤ M := by
    have c := le_of_valuation_derivation_lem_155 D w δ hδ h2 h g g⁻¹ hh hg (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg] at c
    have a1 := (le_of_valuation_derivation_lem_322 D w δ hδ h2 h 1 hh one_ne_zero).2
    have e : aux_sym_4775 D δ h g⁻¹ =
        aux_sym_4775 D δ h 1 - aux_sym_4775 D δ h g - (aux_sym_4775 D δ h 1 - aux_sym_4775 D δ h g - aux_sym_4775 D δ h g⁻¹) := by ring
    rw [e]
    exact w.map_sub_le (w.map_sub_le (a1.trans hM) aux_sym_5952) (c.trans hM)
  have eT : w (aux_sym_4775 D δ h t) ≤ M := by
    have c := le_of_valuation_derivation_lem_155 D w δ hδ h2 h h g⁻¹ hh hh (inv_ne_zero hg)
    rw [eq_zero_of_derivation_lem_58, sub_zero, ← div_eq_mul_inv] at c
    exact le_of_valuation_lem_398 w (c.trans hM) h_step_7240
  have h_step_25646 : w (aux_sym_4775 D δ h (-t)) ≤ M :=
    le_of_valuation_lem_398 w (((le_of_valuation_derivation_lem_322 D w δ hδ h2 h t hh aux_sym_9449).1).trans hM) eT
  have h_step_49085 : w (aux_sym_4775 D δ h (1 + -t)) ≤ M := by
    have b := le_of_valuation_derivation_lem_116 D w δ hδ h2 h (-t) hh (neg_ne_zero.mpr aux_sym_9449) h1t
    rw [max_eq_left hnt.le, one_mul] at b
    have hy : w (-t * aux_sym_4775 D δ h (-t)) ≤ M := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' hnt.le).trans h_step_25646
    have := le_of_valuation_lem_398 w (b.trans hM) hy
    rwa [map_mul, hu, one_mul] at this
  have h_step_37178 : w (aux_sym_4775 D δ h (g * (1 - t))) ≤ M := by
    have c := le_of_valuation_derivation_lem_155 D w δ hδ h2 h g (1 - t) hh hg h_step_6279
    have e : aux_sym_4775 D δ h (g * (1 - t)) = (aux_sym_4775 D δ h (g * (1 - t)) - aux_sym_4775 D δ h g - aux_sym_4775 D δ h (1 - t)) +
        aux_sym_4775 D δ h g + aux_sym_4775 D δ h (1 - t) := by ring
    rw [e]
    refine le_of_valuation_lem_41 w (c.trans hM) aux_sym_5952 ?_
    rwa [sub_eq_add_neg]
  exact le_of_valuation_lem_398 w
    (((le_of_valuation_derivation_lem_322 D w δ hδ h2 h (g * (1 - t)) hh (mul_ne_zero hg h_step_6279)).1).trans hM) h_step_37178

theorem le_of_valuation_derivation_lem_48 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (hN : aux_sym_7087 D w v) (h3 : w (v 3) = aux_sym_4 w v) :
    aux_sym_7353 D w δ (v ∘ Equiv.swap 0 1) ≤ max (aux_sym_2 D w v) (aux_sym_6248 D w δ v) := by
  have h_step_38790 : v 3 ≠ 0 := aux_sym_6589.ne 3
  have h_step_42554 : v 1 ≠ 0 := aux_sym_6589.ne 1
  have h_step_44196 : v 0 ≠ 0 := aux_sym_6589.ne 0
  have h_step_41701 : v 2 ≠ 0 := aux_sym_6589.ne 2
  have aux_sym_989 : v 0 + v 1 ≠ 0 := aux_sym_6589.off 0 1 (by decide)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using aux_sym_6589.eq
  have hN' := hN
  unfold aux_sym_7087 at hN'
  obtain ⟨-, hb1, h_step_52102⟩ := hN'
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have q0 : w (v 0 / v 3) ≤ 1 := le_of_valuation_lem_415 w h_step_38790 (hle 0)
  have aux_sym_1323 : w (v 1 / v 3) ≤ 1 := le_of_valuation_lem_415 w h_step_38790 (hle 1)
  have aux_sym_1492 : w (v 2 / v 3) ≤ 1 := le_of_valuation_lem_415 w h_step_38790 (hle 2)
  have hep : ∀ i j, pp D w v i j ≤ aux_sym_2 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j = w (v i * v j * aux_sym_165 D (v i / v j) ^ 7 / v 3 ^ 2) := by
    intro i j
    unfold pp
    rw [← h3, ← map_pow, ← map_div₀]
  set P : F := v 0 * v 1 * v 2 * v 3 / v 3 ^ 4 with hP
  set h : F := (v 0 + v 1) / v 3 with h_step_41166
  set g : F := v 1 / v 3 with h_step_45057
  have aux_sym_8602 : h ≠ 0 := div_ne_zero aux_sym_989 h_step_38790
  have hg0 : g ≠ 0 := div_ne_zero h_step_42554 h_step_38790
  have h_step_53483 : w h < 1 := by
    rw [h_step_41166, map_div₀]
    have h_step_38136 : (0 : Γ) < w (v 3) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr h_step_38790
    exact (div_lt_one₀ h_step_38136).mpr h_step_52102
  have aux_sym_3877 : w (h / g) < 1 := by
    have e : h / g = (v 0 + v 1) / v 1 := by
      rw [h_step_41166, h_step_45057]
      field_simp
    rw [e, map_div₀]
    have hv1 : (0 : Γ) < w (v 1) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr h_step_42554
    exact (div_lt_one₀ hv1).mpr hb1
  have hk : v 2 / v 3 = -(1 + h) := by
    have e : v 2 = -(v 3 + (v 0 + v 1)) := by linear_combination hsum
    rw [e, h_step_41166, neg_div, add_div, div_self h_step_38790]
  have hg' : v 0 / v 3 = -(g * (1 - h / g)) := by
    rw [h_step_41166, h_step_45057]
    field_simp
    ring
  have h_step_13140 : 1 + h ≠ 0 := by
    rw [← neg_ne_zero, ← hk]
    exact div_ne_zero h_step_41701 h_step_38790
  have hX : w (aux_sym_4775 D δ (v 0 / v 3) (v 2 / v 3)) ≤
      max (w (h * aux_sym_4775 D δ g h)) (max (w (D h)) (w (aux_sym_165 D (v 0 / v 3)))) := by
    have s1 := le_of_valuation_derivation_lem_172 D w δ hδ h2 (v 0 / v 3) h (div_ne_zero h_step_44196 h_step_38790) aux_sym_8602 h_step_13140 h_step_53483
    rw [← hk] at s1
    have s2 := le_of_valuation_derivation_lem_45 D w δ hδ h2 g h hg0 aux_sym_8602 aux_sym_3877
    rw [← hg'] at s2
    have aux_sym_7098 : w (h * aux_sym_4775 D δ (v 0 / v 3) h) ≤ max (w (h * aux_sym_4775 D δ g h)) (w (D h)) := by
      have aux_sym_1682 : D h = h * aux_sym_165 D h := by
        unfold aux_sym_165
        field_simp
      rw [map_mul, eq_of_derivation_lem_318, Valuation.map_neg, aux_sym_1682, map_mul, map_mul]
      rcases le_max_iff.mp s2 with c | c
      · exact le_max_of_le_left (by gcongr)
      · exact le_max_of_le_right (by gcongr)
    refine s1.trans (max_le ?_ (le_max_of_le_right (le_max_right _ _)))
    exact aux_sym_7098.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
  have h_step_39816 : w (D h) ≤
      max (w (v 0 / v 3 * aux_sym_165 D (v 0 / v 3))) (w (v 1 / v 3 * aux_sym_165 D (v 1 / v 3))) := by
    have e : D h = v 0 / v 3 * aux_sym_165 D (v 0 / v 3) + v 1 / v 3 * aux_sym_165 D (v 1 / v 3) := by
      unfold aux_sym_165
      rw [h_step_41166, add_div, map_add]
      field_simp
    rw [e]
    exact w.map_add _ _
  have hjk : aux_sym_7353 D w δ (v ∘ Equiv.swap 0 1) = w (P * aux_sym_4775 D δ (v 0 / v 3) (v 2 / v 3) ^ 7) := by
    have s0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
    have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
    have aux_sym_7098 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
    unfold aux_sym_7353
    rw [aux_sym_9759, ← h3, ← map_pow, ← map_div₀]
    simp only [Function.comp_apply, s0, s1, s2, aux_sym_7098, Fin.prod_univ_four]
    congr 1
    rw [hP]
    field_simp
  have hjs : aux_sym_6248 D w δ v = w (v 0 * v 1 * v 2 * v 3 * aux_sym_8883 D δ v ^ 7 * v 3 ^ 3) := by
    unfold aux_sym_6248
    simp only [hN, ↓reduceIte]
    rw [← h3, ← map_pow, ← map_mul, Fin.prod_univ_four]
  rw [hjk, hjs]
  have c1 : w (P * (h * aux_sym_4775 D δ g h) ^ 7) ≤ w (v 0 * v 1 * v 2 * v 3 * aux_sym_8883 D δ v ^ 7 * v 3 ^ 3) := by
    have e : P * (h * aux_sym_4775 D δ g h) ^ 7 =
        v 0 * v 1 * v 2 * v 3 * aux_sym_8883 D δ v ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 7 := by
      unfold aux_sym_8883
      rw [hP, h_step_41166, h_step_45057]
      field_simp
    rw [e]
    exact le_of_valuation_lem_34 w _ _ (by rw [map_pow]; exact pow_le_one' aux_sym_1323 7)
  have aux_sym_10146 : w (P * aux_sym_165 D (v 0 / v 3) ^ 7) ≤ aux_sym_2 D w v := by
    have e : P * aux_sym_165 D (v 0 / v 3) ^ 7 =
        v 0 * v 3 * aux_sym_165 D (v 0 / v 3) ^ 7 / v 3 ^ 2 * (v 1 / v 3 * (v 2 / v 3)) := by
      rw [hP]
      field_simp
    rw [e]
    refine (le_of_valuation_lem_34 w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul]
    exact mul_le_one' aux_sym_1323 aux_sym_1492
  have h_step_47305 : w (P * (v 0 / v 3 * aux_sym_165 D (v 0 / v 3)) ^ 7) ≤ aux_sym_2 D w v := by
    have e : P * (v 0 / v 3 * aux_sym_165 D (v 0 / v 3)) ^ 7 =
        v 0 * v 3 * aux_sym_165 D (v 0 / v 3) ^ 7 / v 3 ^ 2 *
          (v 1 / v 3 * (v 2 / v 3) * (v 0 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (le_of_valuation_lem_34 w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' aux_sym_1323 aux_sym_1492) (pow_le_one' q0 7)
  have h_step_38433 : w (P * (v 1 / v 3 * aux_sym_165 D (v 1 / v 3)) ^ 7) ≤ aux_sym_2 D w v := by
    have e : P * (v 1 / v 3 * aux_sym_165 D (v 1 / v 3)) ^ 7 =
        v 1 * v 3 * aux_sym_165 D (v 1 / v 3) ^ 7 / v 3 ^ 2 *
          (v 0 / v 3 * (v 2 / v 3) * (v 1 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (le_of_valuation_lem_34 w _ _ ?_).trans ((hpp 1 3).symm.le.trans (hep 1 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' q0 aux_sym_1492) (pow_le_one' aux_sym_1323 7)
  rcases le_max_iff.mp hX with c | c
  · exact le_max_of_le_right ((le_of_valuation_lem_421 w P _ _ c).trans c1)
  rcases le_max_iff.mp c with c | c
  · rcases le_max_iff.mp (c.trans h_step_39816) with c' | c'
    · exact le_max_of_le_left ((le_of_valuation_lem_421 w P _ _ c').trans h_step_47305)
    · exact le_max_of_le_left ((le_of_valuation_lem_421 w P _ _ c').trans h_step_38433)
  · exact le_max_of_le_left ((le_of_valuation_lem_421 w P _ _ c).trans aux_sym_10146)

theorem le_of_valuation_derivation_lem_421 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) (g k x r : F) (hg : g ≠ 0) (hk : k ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (hxr : x * r = 1) :
    w (aux_sym_4775 D δ (g * r) (k * r) - (aux_sym_4775 D δ g k - aux_sym_4775 D δ g x - aux_sym_4775 D δ x k)) ≤
      max (max (w (aux_sym_165 D (g * r))) (w (aux_sym_165 D k))) (max (w (aux_sym_165 D r)) (w (aux_sym_165 D g))) := by
  have hgr : g * r ≠ 0 := mul_ne_zero hg hr
  have e1 := le_of_valuation_derivation_lem_155 D w δ hδ h2 (g * r) k r hgr hk hr
  have e2 := le_of_valuation_derivation_lem_155 D w δ hδ h2 k g r hk hg hr
  have aux_sym_7858 := le_of_valuation_derivation_lem_155 D w δ hδ h2 r g r hr hg hr
  have aux_sym_755 := le_of_valuation_derivation_lem_155 D w δ hδ h2 g x r hg hx hr
  have aux_sym_6595 := le_of_valuation_derivation_lem_155 D w δ hδ h2 k x r hk hx hr
  have aux_sym_6438 := (le_of_valuation_derivation_lem_322 D w δ hδ h2 g 1 hg one_ne_zero).2
  have aux_sym_6135 := (le_of_valuation_derivation_lem_322 D w δ hδ h2 k 1 hk one_ne_zero).2
  rw [hxr] at aux_sym_755 aux_sym_6595
  have key : aux_sym_4775 D δ (g * r) (k * r) - (aux_sym_4775 D δ g k - aux_sym_4775 D δ g x - aux_sym_4775 D δ x k) =
      (aux_sym_4775 D δ (g * r) (k * r) - aux_sym_4775 D δ (g * r) k - aux_sym_4775 D δ (g * r) r)
      - (aux_sym_4775 D δ k (g * r) - aux_sym_4775 D δ k g - aux_sym_4775 D δ k r)
      + (aux_sym_4775 D δ k 1 - aux_sym_4775 D δ k x - aux_sym_4775 D δ k r)
      - (aux_sym_4775 D δ r (g * r) - aux_sym_4775 D δ r g - aux_sym_4775 D δ r r)
      - (aux_sym_4775 D δ g 1 - aux_sym_4775 D δ g x - aux_sym_4775 D δ g r) + aux_sym_4775 D δ g 1 - aux_sym_4775 D δ k 1 := by
    have s1 := eq_of_derivation_lem_318 D δ (g * r) k
    have s2 := eq_of_derivation_lem_318 D δ (g * r) r
    have aux_sym_7098 := eq_of_derivation_lem_318 D δ k g
    have aux_sym_9858 := eq_of_derivation_lem_318 D δ k x
    have aux_sym_4813 := eq_zero_of_derivation_lem_58 D δ r
    have aux_sym_2697 := eq_of_derivation_lem_318 D δ r g
    linear_combination s1 + s2 - aux_sym_2697 - aux_sym_7098 + aux_sym_9858 - aux_sym_4813
  rw [key]
  refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le
    (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact e1.trans (le_max_of_le_left (le_max_left _ _))
  · exact e2.trans (le_max_of_le_left (le_max_right _ _))
  · exact aux_sym_6595.trans (le_max_of_le_left (le_max_right _ _))
  · exact aux_sym_7858.trans (le_max_of_le_right (le_max_left _ _))
  · exact aux_sym_755.trans (le_max_of_le_right (le_max_right _ _))
  · exact aux_sym_6438.trans (le_max_of_le_right (le_max_right _ _))
  · exact aux_sym_6135.trans (le_max_of_le_left (le_max_right _ _))

theorem aux_le_lem_1758 (X Y N : Γ) (hN : N ≠ 0) (hY : Y ≤ N ^ 2) :
    X * Y / N ^ 4 ≤ X / N ^ 2 := by
  calc X * Y / N ^ 4 ≤ X * N ^ 2 / N ^ 4 := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' le_rfl hY) le_rfl
    _ = X / N ^ 2 := by
        rw [show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_right _ _ (pow_ne_zero 2 hN)]

theorem prod_le_of_valuation_derivation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v)
    (i j a b : Fin 4) (hp : ∏ l, v l = v i * v j * (v a * v b)) :
    w (∏ l, v l) * w (aux_sym_165 D (v i / v j)) ^ 7 / aux_sym_4 w v ^ 4 ≤ aux_sym_2 D w v := by
  have hle : ∀ l, w (v l) ≤ aux_sym_4 w v := fun l =>
    Finset.le_sup (f := fun l => w (v l)) (Finset.mem_univ l)
  have hN : aux_sym_4 w v ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact aux_sym_6589.ne 0 ((Valuation.zero_iff w).1 (le_antisymm h0 zero_le))
  have hab : w (v a * v b) ≤ aux_sym_4 w v ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul' (hle a) (hle b)
  have h1 : w (∏ l, v l) * w (aux_sym_165 D (v i / v j)) ^ 7 / aux_sym_4 w v ^ 4 ≤ pp D w v i j := by
    unfold pp
    have hq : w (∏ l, v l) * w (aux_sym_165 D (v i / v j)) ^ 7 =
        w (v i * v j * aux_sym_165 D (v i / v j) ^ 7) * w (v a * v b) := by
      rw [hp]
      simp only [map_mul, map_pow]
      ac_rfl
    rw [hq]
    exact aux_le_lem_1758 _ _ _ hN hab
  exact h1.trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
    (Finset.mem_univ (i, j)))

theorem le_of_valuation_derivation_lem_88 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) :
    aux_sym_7353 D w δ (v ∘ Equiv.swap 0 3) ≤ max (aux_sym_2 D w v) (max (aux_sym_7353 D w δ v)
      (max (aux_sym_7353 D w δ (v ∘ Equiv.swap 0 1)) (aux_sym_7353 D w δ (v ∘ Equiv.swap 0 2)))) := by
  have aux_sym_8036 := aux_sym_6589.ne
  have h0 := aux_sym_8036 0
  have h3 := aux_sym_8036 3
  have e1 : v 1 / v 0 = v 1 / v 3 * (v 3 / v 0) := by field_simp
  have e2 : v 2 / v 0 = v 2 / v 3 * (v 3 / v 0) := by field_simp
  have hxr : v 0 / v 3 * (v 3 / v 0) = 1 := by field_simp
  have hS := le_of_valuation_derivation_lem_421 D w δ hδ h2 (v 1 / v 3) (v 2 / v 3) (v 0 / v 3) (v 3 / v 0)
    (div_ne_zero (aux_sym_8036 1) h3) (div_ne_zero (aux_sym_8036 2) h3) (div_ne_zero h0 h3) (div_ne_zero h3 h0) hxr
  rw [← e1, ← e2] at hS
  set A := w (∏ l, v l)
  set N := aux_sym_4 w v
  let f : Γ → Γ := fun t => A * t ^ 7 / N ^ 4
  have hf : Monotone f := fun s t hst => by
    simp only [f, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hst 7)) le_rfl
  have hjk : ∀ (σ : Perm (Fin 4)) (y : F),
      aux_sym_4775 D δ ((v ∘ σ) 1 / (v ∘ σ) 3) ((v ∘ σ) 2 / (v ∘ σ) 3) = y →
      aux_sym_7353 D w δ (v ∘ σ) = f (w y) := by
    intro σ y hy
    unfold aux_sym_7353
    rw [hy, aux_sym_9759, map_mul, map_pow]
    simp only [f, A, N]
    rw [show ∏ i, (v ∘ σ) i = ∏ i, v i from Equiv.prod_comp σ v]
  have aux_sym_725 := hjk (Equiv.swap 0 3) (aux_sym_4775 D δ (v 1 / v 0) (v 2 / v 0)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have aux_sym_3336 := hjk 1 (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3)) (by simp)
  have aux_sym_7167 := hjk (Equiv.swap 0 1) (aux_sym_4775 D δ (v 0 / v 3) (v 2 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have aux_sym_4350 := hjk (Equiv.swap 0 2) (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  simp only [Perm.coe_one, Function.comp_id] at aux_sym_3336
  rw [aux_sym_725, aux_sym_3336, aux_sym_7167, aux_sym_4350]
  set T := aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3) - aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3) -
    aux_sym_4775 D δ (v 0 / v 3) (v 2 / v 3)
  have aux_sym_5952 : w (aux_sym_4775 D δ (v 1 / v 0) (v 2 / v 0)) ≤
      max (max (max (w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3))) (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3))))
        (w (aux_sym_4775 D δ (v 0 / v 3) (v 2 / v 3))))
      (max (max (w (aux_sym_165 D (v 1 / v 0))) (w (aux_sym_165 D (v 2 / v 3))))
        (max (w (aux_sym_165 D (v 3 / v 0))) (w (aux_sym_165 D (v 1 / v 3))))) := by
    calc w (aux_sym_4775 D δ (v 1 / v 0) (v 2 / v 0))
        = w (T + (aux_sym_4775 D δ (v 1 / v 0) (v 2 / v 0) - T)) := by ring_nf
      _ ≤ max (w T) (w (aux_sym_4775 D δ (v 1 / v 0) (v 2 / v 0) - T)) := w.map_add _ _
      _ ≤ _ := max_le_max ((w.map_sub _ _).trans (max_le_max (w.map_sub _ _) le_rfl)) hS
  refine (hf aux_sym_5952).trans ?_
  simp only [hf.map_max]
  have hep : ∀ (i j a b : Fin 4), ∏ l, v l = v i * v j * (v a * v b) →
      f (w (aux_sym_165 D (v i / v j))) ≤ aux_sym_2 D w v := fun i j a b hp =>
    prod_le_of_valuation_derivation_lem_9 D w v aux_sym_6589 i j a b hp
  have aux_sym_8200 := Fin.prod_univ_four v
  refine max_le (max_le (max_le ?_ ?_) ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_left (hep 1 0 2 3 (by rw [aux_sym_8200]; ring))
  · exact le_max_of_le_left (hep 2 3 0 1 (by rw [aux_sym_8200]; ring))
  · exact le_max_of_le_left (hep 3 0 1 2 (by rw [aux_sym_8200]; ring))
  · exact le_max_of_le_left (hep 1 3 0 2 (by rw [aux_sym_8200]; ring))

theorem aux_eq_lem_15193 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [aux_sym_6360]

theorem aux_le_lem_9089 {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha) hab)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [aux_eq_lem_15193, aux_eq_lem_15193]
  exact Prod.Lex.monotone_fst_ofLex (WithZero.coe_le_coe.mp hab)

theorem aux_eq_lem_4421 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, aux_eq_lem_15193, aux_eq_lem_15193, aux_eq_lem_15193]
  rfl

theorem aux_eq_lem_14128 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, aux_eq_lem_15193]
    rfl
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_4421 (pow_ne_zero n ha) ha, ih]
    push_cast; ring

theorem le_of_valuation_derivation_lem_156 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (hN : aux_sym_7087 D w v) :
    aux_sym_5278 D w δ v ≤ max (aux_sym_2 D w v) (aux_sym_6248 D w δ v) ^ 14 := by
  set e := aux_sym_2 D w v
  set j := aux_sym_6248 D w δ v
  set M := max e j
  have hA : aux_sym_4 w v ≠ 0 := by
    have h0 : w (v 0) ≠ 0 := (map_ne_zero w).mpr (aux_sym_6589.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0)
      (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)))
  have hle : ∀ i, w (v i) ≤ aux_sym_4 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hs1 : aux_sym_43 w v ≤ 1 := by
    unfold aux_sym_43
    rw [div_eq_mul_inv, ← mul_inv_cancel₀ hA]
    exact mul_le_mul_left (le_trans (min_le_left _ _) (max_le (hle 0) (hle 1))) _
  have hbs : w (v 0 + v 1) / aux_sym_4 w v ≤ aux_sym_43 w v := by
    unfold aux_sym_43
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left (le_min ?_ ?_) _
    · exact le_trans hN.2.1.le (le_max_right _ _)
    · exact le_trans hN.2.2.le (le_max_right _ _)
  have h_step_29685 : e ≤ M := le_max_left _ _
  have h_step_27819 : j ≤ M := le_max_right _ _
  have h_step_40366 : aux_sym_6 D w v ≤ M := le_trans hN.1.le h_step_29685
  have aux_sym_7598 : aux_sym_43 w v * e ≤ M := le_trans (mul_le_of_le_one_left' hs1) h_step_29685
  have h_step_24143 : M ^ 14 = (M ^ 2) ^ 7 := by rw [← pow_mul]
  have h2 : (w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * e ^ 2 / aux_sym_43 w v ^ 5 ≤ M ^ 2 := by
    by_cases hs0 : aux_sym_43 w v = 0
    · simp [hs0]
    · calc (w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * e ^ 2 / aux_sym_43 w v ^ 5
            ≤ aux_sym_43 w v ^ 7 * e ^ 2 / aux_sym_43 w v ^ 5 := by
              rw [div_eq_mul_inv, div_eq_mul_inv (aux_sym_43 w v ^ 7 * e ^ 2)]
              exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hbs 7) _) _
        _ = (aux_sym_43 w v * e) ^ 2 := by
              rw [div_eq_mul_inv, show aux_sym_43 w v ^ 7 = aux_sym_43 w v ^ 2 * aux_sym_43 w v ^ 5 by rw [← pow_add],
                mul_pow]
              calc aux_sym_43 w v ^ 2 * aux_sym_43 w v ^ 5 * e ^ 2 * (aux_sym_43 w v ^ 5)⁻¹
                  = aux_sym_43 w v ^ 2 * e ^ 2 * (aux_sym_43 w v ^ 5 * (aux_sym_43 w v ^ 5)⁻¹) := by ac_rfl
                _ = aux_sym_43 w v ^ 2 * e ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 5 hs0), mul_one]
        _ ≤ M ^ 2 := pow_le_pow_left' aux_sym_7598 2
  unfold aux_sym_5278
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [h_step_24143]; exact pow_le_pow_left' ((mul_le_mul' h_step_29685 h_step_40366).trans_eq (pow_two M).symm) 7
  · rw [h_step_24143]; exact pow_le_pow_left' h2 7
  · calc (aux_sym_43 w v * e) ^ 6 * j ^ 8 ≤ M ^ 6 * M ^ 8 :=
          mul_le_mul' (pow_le_pow_left' aux_sym_7598 6) (pow_le_pow_left' h_step_27819 8)
      _ = M ^ 14 := by rw [← pow_add]
  · exact pow_le_pow_left' h_step_27819 14

theorem eq_of_valuation_derivation_lem_75 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (hN : aux_sym_7087 D w v)
    (hn : aux_sym_6 D w v ≠ 0) (hl : aux_sym_6360 (aux_sym_6 D w v) = aux_sym_6360 (aux_sym_2 D w v)) :
    aux_sym_6360 (aux_sym_5278 D w δ v) = aux_sym_6360 (max (aux_sym_2 D w v) (aux_sym_6248 D w δ v) ^ 14) := by
  have he : aux_sym_2 D w v ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hN.1)
  have h1 : (aux_sym_2 D w v * aux_sym_6 D w v) ^ 7 ≤ aux_sym_5278 D w δ v := by
    unfold aux_sym_5278; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h4 : aux_sym_6248 D w δ v ^ 14 ≤ aux_sym_5278 D w δ v := by
    unfold aux_sym_5278; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h_step_4934 : (aux_sym_2 D w v * aux_sym_6 D w v) ^ 7 ≠ 0 := pow_ne_zero 7 (mul_ne_zero he hn)
  have hz : aux_sym_5278 D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_step_4934) h1)
  apply le_antisymm (aux_le_lem_9089 hz (le_of_valuation_derivation_lem_156 D w δ v aux_sym_6589 hN))
  rcases le_total (aux_sym_6248 D w δ v) (aux_sym_2 D w v) with h_step_48618 | h_step_54970
  · rw [max_eq_left h_step_48618]
    calc aux_sym_6360 (aux_sym_2 D w v ^ 14) = aux_sym_6360 ((aux_sym_2 D w v * aux_sym_6 D w v) ^ 7) := by
          rw [aux_eq_lem_14128 he, aux_eq_lem_14128 (mul_ne_zero he hn),
            aux_eq_lem_4421 he hn, hl]
          push_cast; ring
      _ ≤ aux_sym_6360 (aux_sym_5278 D w δ v) := aux_le_lem_9089 h_step_4934 h1
  · rw [max_eq_right h_step_54970]
    have hj : aux_sym_6248 D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr he) h_step_54970)
    exact aux_le_lem_9089 (pow_ne_zero 14 hj) h4

theorem aux_iff_lem_1334 : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → aux_sym_6360 x = aux_sym_6360 y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → aux_sym_6360 x = aux_sym_6360 y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ),
      aux_sym_6360 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold aux_sym_6360
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem eq_of_valuation_derivation_lem_309 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) :
    ρ (aux_sym_2 D w v) = ρ (aux_sym_2 D w' v) ∧ ρ (aux_sym_6 D w v) = ρ (aux_sym_6 D w' v) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (aux_sym_4 w v) = ρ (aux_sym_4 w' v) := by
    unfold aux_sym_4; rw [hsup, hsup]; congr 1; funext i; exact hw _
  have hp : ∀ a b, ρ (pp D w v a b) = ρ (pp D w' v a b) := by
    intro a b
    simp only [pp, map_div₀, map_pow, hn, hw]
  refine ⟨?_, ?_⟩
  · unfold aux_sym_2; rw [hsup, hsup]; congr 1; funext c
    exact hp c.1 c.2
  · unfold aux_sym_6; rw [hm.map_max, hm.map_max, hp, hp]

theorem ne_zero_of_valuation_derivation_lem_36 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) :
    aux_sym_6 D w v ≤ aux_sym_2 D w v ∧ aux_sym_2 D w v ≠ 0 := by
  have hpe : ∀ a b, pp D w v a b ≤ aux_sym_2 D w v := fun a b =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  refine ⟨max_le (hpe 0 1) (hpe 2 3), ?_⟩
  obtain ⟨a, b, hab⟩ := aux_sym_6589.aux_sym_8187
  have hx : v a / v b ≠ 0 := div_ne_zero (aux_sym_6589.ne a) (aux_sym_6589.ne b)
  have hom : aux_sym_165 D (v a / v b) ≠ 0 := div_ne_zero hab hx
  have hnA : aux_sym_4 w v ≠ 0 := by
    have h1 : w (v 0) ≤ aux_sym_4 w v := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
    have h2 : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_6589.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h2) h1)
  have hpp : pp D w v a b ≠ 0 := by
    unfold pp
    refine div_ne_zero ((Valuation.ne_zero_iff w).2 ?_) (pow_ne_zero _ hnA)
    exact mul_ne_zero (mul_ne_zero (aux_sym_6589.ne a) (aux_sym_6589.ne b)) (pow_ne_zero _ hom)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hpp) (hpe a b))

theorem ne_zero_of_derivation_lem (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (i : Fin 3)
    (h0 : ¬ auxDef_5698 D S.aux_sym_6643 u) :
    aux_sym_6 D (S.w d) (aux_sym_7863 i u) ≠ 0 ∧ aux_sym_6360 (aux_sym_6 D (S.w d) (aux_sym_7863 i u)) = aux_sym_6360 (aux_sym_2 D (S.w d) (aux_sym_7863 i u)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := aux_iff_lem_1334
  have hw : ∀ g, ρ (S.w d g) = ρ (S.aux_sym_6643 g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (aux_sym_7863 i u) := aux_lem_17142 hu (Equiv.swap 1 i.succ)
  obtain ⟨h_step_35814, h_step_10306⟩ := ne_zero_of_valuation_derivation_lem_36 D S.aux_sym_6643 (aux_sym_7863 i u) aux_sym_6589
  have hep : aux_sym_2 D S.aux_sym_6643 (aux_sym_7863 i u) = aux_sym_2 D S.aux_sym_6643 u := eq_of_valuation_lem_306 D S.aux_sym_6643 u (Equiv.swap 1 i.succ)
  have h_step_55077 : aux_sym_6 D S.aux_sym_6643 (aux_sym_7863 i u) = aux_sym_2 D S.aux_sym_6643 (aux_sym_7863 i u) := by
    refine le_antisymm h_step_35814 ?_
    rw [hep]
    exact not_lt.1 fun h => h0 ⟨i, h⟩
  obtain ⟨he, hn⟩ := eq_of_valuation_derivation_lem_309 D ρ hm (S.w d) S.aux_sym_6643 hw (aux_sym_7863 i u)
  have h_step_10896 : ρ (aux_sym_6 D (S.w d) (aux_sym_7863 i u)) = ρ (aux_sym_2 D (S.w d) (aux_sym_7863 i u)) := by
    rw [hn, h_step_55077, he]
  refine ⟨?_, hlg _ _ h_step_10896⟩
  refine (map_ne_zero ρ).1 ?_
  rw [hn, h_step_55077]
  exact (map_ne_zero ρ).2 h_step_10306

theorem aux_ne_lem_161 :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ i : Fin 3,
      ((((a = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 0)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 2))) ∨
      (((a = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 2)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 0)))) := by
  intro a b c d hab hac aux_sym_5150 hbc aux_sym_7917 hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl aux_sym_5150
    | exact absurd rfl hbc | exact absurd rfl aux_sym_7917 | exact absurd rfl hcd
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

theorem eq_of_derivation_lem_107 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : aux_sym_165 D x⁻¹ = -aux_sym_165 D x := by
  by_cases hx : x = 0
  · subst hx; simp [aux_sym_165]
  · unfold aux_sym_165
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem eq_of_valuation_derivation_lem_79 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  congr 1
  rw [← inv_div (u i) (u j), eq_of_derivation_lem_107, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem eq_of_valuation_derivation_lem_71 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    aux_sym_6 D w (u ∘ ρ) = max (pp D w u (ρ 0) (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
  have hp : ∀ i j, pp D w (u ∘ ρ) i j = pp D w u (ρ i) (ρ j) := by
    intro i j; unfold pp; rw [aux_sym_9759]; rfl
  unfold aux_sym_6; rw [hp, hp]

theorem of_valuation_derivation_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (h0 : ¬ auxDef_5698 D w u) (π : Perm (Fin 4)) :
    ¬ auxDef_5698 D w (u ∘ π) := by
  rintro ⟨i, hi⟩
  apply h0
  have hT : aux_sym_7863 i (u ∘ π) = u ∘ ⇑(π * Equiv.swap (1 : Fin 4) i.succ) := by
    unfold aux_sym_7863; rfl
  rw [hT, eq_of_valuation_derivation_lem_71, eq_of_valuation_lem_306] at hi
  set σ := π * Equiv.swap (1 : Fin 4) i.succ
  have aux_sym_8036 : ∀ x y : Fin 4, x ≠ y → σ x ≠ σ y := fun x y h e => h (σ.injective e)
  obtain ⟨j, hj⟩ := aux_ne_lem_161 (σ 0) (σ 1) (σ 2) (σ 3) (aux_sym_8036 _ _ (by decide))
    (aux_sym_8036 _ _ (by decide)) (aux_sym_8036 _ _ (by decide)) (aux_sym_8036 _ _ (by decide)) (aux_sym_8036 _ _ (by decide))
    (aux_sym_8036 _ _ (by decide))
  refine ⟨j, ?_⟩
  have hT' : aux_sym_7863 j u = u ∘ ⇑(Equiv.swap (1 : Fin 4) j.succ) := rfl
  rw [hT', eq_of_valuation_derivation_lem_71]
  refine lt_of_eq_of_lt ?_ hi
  set τ := Equiv.swap (1 : Fin 4) j.succ
  have h_step_21469 := eq_of_valuation_derivation_lem_79 D w u (τ 1) (τ 0)
  have h_step_12501 := eq_of_valuation_derivation_lem_79 D w u (τ 3) (τ 2)
  rcases hj with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;>
    rw [h1.1, h1.2, h2.1, h2.2]
  · rw [h_step_12501]
  · rw [h_step_21469]
  · rw [h_step_21469, h_step_12501]
  · rw [max_comm]
  · rw [h_step_21469, max_comm]
  · rw [h_step_12501, max_comm]
  · rw [h_step_21469, h_step_12501, max_comm]

theorem eq_of_valuation_derivation_lem_187 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (hN : aux_sym_7087 D w v) :
    w (v 0) = w (v 1) ∧ w (v 2) = w (v 3) ∧ (w (v 3) = aux_sym_4 w v ∨ w (v 1) = aux_sym_4 w v) ∧
      aux_sym_7087 D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∧
      aux_sym_6 D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = aux_sym_6 D w v := by
  have hs : v 0 + v 1 + (v 2 + v 3) = 0 := by
    have := aux_sym_6589.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  obtain ⟨hnn, h1, h3⟩ := hN
  have e0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w h1
    rwa [add_sub_cancel_right] at this
  have h_step_54981 : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
  have e2 : w (v 2) = w (v 3) := by
    have := Valuation.map_sub_eq_of_lt_right w h_step_54981
    have aux_sym_3543 : -(v 0 + v 1) - v 3 = v 2 := by linear_combination -hs
    rwa [aux_sym_3543] at this
  have hA : aux_sym_4 w v = max (w (v 1)) (w (v 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact (show w (v 0) ≤ _ from e0.le.trans (le_max_left _ _))
      · exact (show w (v 1) ≤ _ from le_max_left _ _)
      · exact (show w (v 2) ≤ _ from e2.le.trans (le_max_right _ _))
      · exact (show w (v 3) ≤ _ from le_max_right _ _)
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have s0 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have aux_sym_7098 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  have hp : ∀ (σ : Perm (Fin 4)) i j, pp D w (v ∘ ⇑σ) i j = pp D w v (σ i) (σ j) := by
    intro σ i j; unfold pp; rw [aux_sym_9759]; rfl
  have hn : aux_sym_6 D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = aux_sym_6 D w v := by
    unfold aux_sym_6
    rw [hp, hp, s0, s1, s2, aux_sym_7098, max_comm]
  have hb : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  refine ⟨e0, e2, ?_, ⟨?_, ?_, ?_⟩, hn⟩
  · rcases le_total (w (v 1)) (w (v 3)) with h | h
    · left; rw [hA, max_eq_right h]
    · right; rw [hA, max_eq_left h]
  · rw [hn, eq_of_valuation_lem_306]; exact hnn
  · simp only [Function.comp_apply, s0, s1]
    rw [hb, Valuation.map_neg]; exact h3
  · simp only [Function.comp_apply, s0, s1, aux_sym_7098]
    rw [hb, Valuation.map_neg]; exact h1

theorem aux_le_lem_7281 {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  have hb : b ≠ 0 := by
    intro hb; rw [hb] at hab; exact ha (le_antisymm hab zero_le')
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  unfold aux_sym_6360
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp hab
  have h2 : toLex (ofLex (Multiplicative.toAdd x)) ≤ toLex (ofLex (Multiplicative.toAdd y)) := h1
  rcases Prod.Lex.toLex_le_toLex.mp h2 with h | h
  · exact h.le
  · exact h.1.le

theorem aux_eq_lem_7110 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  unfold aux_sym_6360
  rw [← WithZero.coe_pow, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_pow]
  rw [← nsmul_eq_mul]
  rfl

theorem ne_zero_of_valuation_derivation_lem_31 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (hx : aux_sym_5167.aux_sym_6426.aux_sym_9970 D x) : aux_sym_2 D w x ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hx.aux_sym_8187
  have hn : aux_sym_4 w x ≠ 0 := by
    intro h
    have h0 : w (x 0) ≤ aux_sym_4 w x :=
      Finset.le_sup (f := fun i => w (x i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact ((Valuation.ne_zero_iff w).mpr (hx.ne 0)) (le_antisymm h0 zero_le')
  have hpp : pp D w x i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hn)
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero (mul_ne_zero (hx.ne i) (hx.ne j)) (pow_ne_zero _ ?_)
    unfold aux_sym_165
    exact div_ne_zero hij (div_ne_zero (hx.ne i) (hx.ne j))
  intro h
  apply hpp
  apply le_antisymm _ zero_le'
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w x c.1 c.2) (Finset.mem_univ (i, j))

theorem finset_le_lem_2 (e0 e1 : Γ) (aux_sym_1305 f1 : Fin 4 → Γ) (he : e1 ≠ 0)
    (h : ∀ k, aux_sym_6360 (max e0 (aux_sym_1305 k)) = aux_sym_6360 (max e1 (f1 k))) :
    aux_sym_6360 (max e0 (Finset.univ.sup aux_sym_1305)) ≤ aux_sym_6360 (max e1 (Finset.univ.sup f1)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty aux_sym_1305
  rw [hk, h k]
  refine aux_le_lem_7281 ?_ (max_le_max le_rfl (Finset.le_sup (Finset.mem_univ k)))
  intro h0
  exact he (le_antisymm (h0 ▸ le_max_left e1 (f1 k)) zero_le')

theorem finset_of_derivation_lem (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (d : S.Dir) (x : Fin 4 → F) (hx : aux_sym_5167.aux_sym_6426.aux_sym_9970 D x) :
    aux_sym_6360 (max (aux_sym_2 D (S.w d) x) (Finset.univ.sup fun k => aux_sym_7353 D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k)) ^ 14) =
      aux_sym_6360 (max (aux_sym_2 D S.aux_sym_6643 x) (Finset.univ.sup fun k => aux_sym_7353 D S.aux_sym_6643 S.δ0 (x ∘ Equiv.swap 0 k)) ^ 14) := by
  have hC : ∀ k, aux_sym_6360 (max (aux_sym_2 D (S.w d) x) (aux_sym_7353 D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k))) =
      aux_sym_6360 (max (aux_sym_2 D S.aux_sym_6643 x) (aux_sym_7353 D S.aux_sym_6643 S.δ0 (x ∘ Equiv.swap 0 k))) := by
    intro k
    have := eq_of_derivation_lem_516 K F D S d (x ∘ Equiv.swap 0 k)
    rwa [eq_of_valuation_lem_306, eq_of_valuation_lem_306] at this
  have hd := ne_zero_of_valuation_derivation_lem_31 D (S.w d) x hx
  have h0 := ne_zero_of_valuation_derivation_lem_31 D S.aux_sym_6643 x hx
  have hM : ∀ (e : Γ) (f : Fin 4 → Γ), e ≠ 0 → max e (Finset.univ.sup f) ≠ 0 := by
    intro e f he h
    exact he (le_antisymm (h ▸ le_max_left e (Finset.univ.sup f)) zero_le')
  rw [aux_eq_lem_7110 (hM _ _ hd), aux_eq_lem_7110 (hM _ _ h0)]
  congr 1
  exact le_antisymm (finset_le_lem_2 _ _ _ _ h0 hC)
    (finset_le_lem_2 _ _ _ _ hd fun k => (hC k).symm)

theorem finset_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (hN : aux_sym_7087 D w v) (h3 : w (v 3) = aux_sym_4 w v) :
    max (aux_sym_2 D w v) (aux_sym_6248 D w δ v) =
      max (aux_sym_2 D w v) (Finset.univ.sup fun k => aux_sym_7353 D w δ (v ∘ Equiv.swap 0 k)) := by
  have hD := eq_of_valuation_derivation_lem_311 D w δ hδ h2 v aux_sym_6589 hN h3
  have h_step_4308 := le_of_valuation_derivation_lem_246 D w δ hδ h2 v aux_sym_6589 hN h3
  have aux_sym_4735 := le_of_valuation_derivation_lem_48 D w δ hδ h2 v aux_sym_6589 hN h3
  have hF := le_of_valuation_derivation_lem_88 D w δ hδ h2 v aux_sym_6589
  have h_step_31538 : aux_sym_7353 D w δ (v ∘ Equiv.swap 0 2) ≤ max (aux_sym_2 D w v) (aux_sym_6248 D w δ v) := by
    rw [← hD]; exact le_max_right _ _
  apply le_antisymm
  · rw [← hD]
    exact max_le_max le_rfl
      (Finset.le_sup (f := fun k => aux_sym_7353 D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    fin_cases k
    · show aux_sym_7353 D w δ (v ∘ ⇑(Equiv.swap (0 : Fin 4) 0)) ≤ _
      rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
      exact h_step_4308
    · exact aux_sym_4735
    · exact h_step_31538
    · exact hF.trans (max_le (le_max_left _ _) (max_le h_step_4308 (max_le aux_sym_4735 h_step_31538)))

end AuxNs4338

theorem AuxNs4338 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : aux_sym_6 D (S.w d) (aux_sym_7863 i u) < aux_sym_2 D (S.w d) u) (h0 : ¬ auxDef_5698 D S.aux_sym_6643 u) (hN : aux_sym_7087 D (S.w d) (aux_sym_7863 i u)) :
    aux_sym_6360 (aux_sym_5278 D (S.w d) (S.δ d) (aux_sym_7863 i u)) = aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u) := by
  obtain ⟨h_step_38452, h_step_41701, -⟩ := of_derivation_lem_270 K F D S d
  have h2 : (2 : F) ≠ 0 := by
    intro h
    apply (two_ne_zero : (2 : K) ≠ 0)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h
  have hS0 := hS K F D u hu S.aux_sym_6643 S.δ0 q0 h_step_41701 S.aux_sym_1668 aux_sym_2439
  have key : ∀ (x : Fin 4 → F) (π : Perm (Fin 4)), x = u ∘ π → aux_sym_5167.aux_sym_6426.aux_sym_9970 D x →
      aux_sym_7087 D (S.w d) x → S.w d (x 3) = aux_sym_4 (S.w d) x → aux_sym_6 D (S.w d) x ≠ 0 →
      aux_sym_6360 (aux_sym_6 D (S.w d) x) = aux_sym_6360 (aux_sym_2 D (S.w d) x) →
      aux_sym_6360 (aux_sym_5278 D (S.w d) (S.δ d) x) = aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u) := by
    intro x π h_step_53621 hx h_step_21100 h3 hn hl
    rw [AuxNs4338.eq_of_valuation_derivation_lem_75 D (S.w d) (S.δ d) x hx h_step_21100 hn hl,
      AuxNs4338.finset_of_valuation_derivation_lem_3 D (S.w d) (S.δ d) (S.ap d) h2 x hx h_step_21100 h3,
      AuxNs4338.finset_of_derivation_lem K F D S d x hx, ← hS0.2.1 π, ← h_step_53621, aux_sym_5734, dif_neg]
    rw [h_step_53621]
    exact AuxNs4338.of_valuation_derivation_lem_24 D S.aux_sym_6643 u h0 π
  have aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (aux_sym_7863 i u) := AuxNs4338.aux_lem_17142 hu (Equiv.swap 1 i.succ)
  obtain ⟨hn, hl⟩ := AuxNs4338.ne_zero_of_derivation_lem K F D S d u hu i h0
  obtain ⟨-, -, h31, h_step_36861, h_step_31268⟩ := AuxNs4338.eq_of_valuation_derivation_lem_187 D (S.w d) (aux_sym_7863 i u) aux_sym_6589 hN
  rcases h31 with h3 | h1
  · exact key (aux_sym_7863 i u) (Equiv.swap 1 i.succ) rfl aux_sym_6589 hN h3 hn hl
  · have h_step_18722 := AuxNs4338.aux_lem_17142 aux_sym_6589 (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have h_step_54617 := hS K F D _ aux_sym_6589 (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) (hq d)
    have h_step_25520 := hS K F D _ h_step_18722 (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) (hq d)
    have h_step_17063 : aux_sym_5278 D (S.w d) (S.δ d) (aux_sym_7863 i u ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) =
        aux_sym_5278 D (S.w d) (S.δ d) (aux_sym_7863 i u) := by
      rw [← h_step_25520.2.2 h_step_36861.1, h_step_54617.2.1, h_step_54617.2.2 hN.1]
    rw [← h_step_17063]
    refine key _ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)).trans (Equiv.swap 1 i.succ)) rfl h_step_18722 h_step_36861 ?_
      (by rwa [h_step_31268]) (by rw [h_step_31268, AuxNs4338.eq_of_valuation_lem_306]; exact hl)
    rw [AuxNs4338.aux_sym_9759]
    have h_step_36236 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
    show S.w d (aux_sym_7863 i u ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3)) = _
    rw [h_step_36236]
    exact h1

theorem aux_eq_lem_8715 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [aux_sym_6360]

theorem aux_eq_lem_12247 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, aux_eq_lem_8715, aux_eq_lem_8715, aux_eq_lem_8715]
  rfl

theorem aux_le_lem_9526 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe] at h
  rw [aux_eq_lem_8715, aux_eq_lem_8715]
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).mp h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

theorem aux_le_lem_4542 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_step_25904 : aux_sym_9748 a = 0) (h_step_55938 : aux_sym_9748 b = 0)
    (h : aux_sym_6360 a ≤ aux_sym_6360 b) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h_step_25904 h_step_55938
  rw [aux_eq_lem_8715, aux_eq_lem_8715] at h
  rw [WithZero.coe_le_coe]
  show Multiplicative.toAdd x ≤ Multiplicative.toAdd y
  rw [Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [h_step_25904, h_step_55938]⟩

theorem aux_eq_zero_lem_904 : aux_sym_6360 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, aux_eq_lem_8715]
  rfl

theorem aux_eq_lem_777 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_eq_zero_lem_904]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_12247 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem aux_eq_lem_9928 {a : Γ} (ha : a ≠ 0) : aux_sym_6360 a⁻¹ = - aux_sym_6360 a := by
  have h := aux_eq_lem_12247 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 := aux_eq_zero_lem_904
  linarith

theorem aux_eq_lem_5613 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_6360 (max a b) = max (aux_sym_6360 a) (aux_sym_6360 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (aux_le_lem_9526 ha h)]
  · rw [max_eq_left h, max_eq_left (aux_le_lem_9526 hb h)]

theorem aux_iff_lem_102 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ aux_sym_6360 a = aux_sym_6360 a')
    (h' : (b = 0 ↔ b' = 0) ∧ aux_sym_6360 b = aux_sym_6360 b') :
    (a * b = 0 ↔ a' * b' = 0) ∧ aux_sym_6360 (a * b) = aux_sym_6360 (a' * b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simp [hb, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  refine ⟨by simp [ha, hb, ha', hb'], ?_⟩
  rw [aux_eq_lem_12247 ha hb, aux_eq_lem_12247 ha' hb', h.2, h'.2]

theorem aux_iff_lem_248 {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ aux_sym_6360 a = aux_sym_6360 a') :
    (a⁻¹ = 0 ↔ a'⁻¹ = 0) ∧ aux_sym_6360 a⁻¹ = aux_sym_6360 a'⁻¹ := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  refine ⟨by simp [ha, ha'], ?_⟩
  rw [aux_eq_lem_9928 ha, aux_eq_lem_9928 ha', h.2]

theorem aux_iff_lem_1131 {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ aux_sym_6360 a = aux_sym_6360 a') (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ aux_sym_6360 (a ^ n) = aux_sym_6360 (a' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact aux_iff_lem_102 ih h

theorem aux_iff_lem_1481 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ aux_sym_6360 a = aux_sym_6360 a')
    (h' : (b = 0 ↔ b' = 0) ∧ aux_sym_6360 b = aux_sym_6360 b') :
    (max a b = 0 ↔ max a' b' = 0) ∧ aux_sym_6360 (max a b) = aux_sym_6360 (max a' b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simpa [ha, this] using h'
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simpa [hb, this] using h
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  have hm : max a b ≠ 0 := fun e => ha (le_antisymm (e ▸ le_max_left a b) zero_le)
  have hm' : max a' b' ≠ 0 := fun e => ha' (le_antisymm (e ▸ le_max_left a' b') zero_le)
  refine ⟨by simp [hm, hm'], ?_⟩
  rw [aux_eq_lem_5613 ha hb, aux_eq_lem_5613 ha' hb', h.2, h'.2]

theorem iff_of_finset_lem_60 {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ f' i = 0) ∧ aux_sym_6360 (f i) = aux_sym_6360 (f' i)) :
    (s.sup f = 0 ↔ s.sup f' = 0) ∧ aux_sym_6360 (s.sup f) = aux_sym_6360 (s.sup f') := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact aux_iff_lem_1481 (h a) ih

def auxDef_10387 {F : Type} [Field F] (δ : F → F) (g : F) : F := δ g / (2 * g)

def derivationDef_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : F :=
  (auxDef_10387 δ x - auxDef_10387 δ c) * (aux_sym_165 D y - aux_sym_165 D c) -
    (auxDef_10387 δ y - auxDef_10387 δ c) * (aux_sym_165 D x - aux_sym_165 D c)

def valuationProdDef {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (γ : Γ) : Γ :=
  w (∏ i, u i) * γ ^ 7 / aux_sym_4 w u ^ 4

theorem mono_of_valuation_lem {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    Monotone (valuationProdDef w u) := by
  intro a b h
  unfold valuationProdDef
  gcongr
  exact zero_le

theorem eq_of_derivation_lem_679 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_4775 D δ g h = auxDef_10387 δ g * aux_sym_165 D h - auxDef_10387 δ h * aux_sym_165 D g := by
  unfold aux_sym_4775 symbol aux_sym_165 auxDef_10387
  field_simp

theorem eq_of_derivation_lem_242 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) : aux_sym_165 D (x / c) = aux_sym_165 D x - aux_sym_165 D c := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem le_of_valuation_lem_12 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (auxDef_10387 δ (g * h) - auxDef_10387 δ g - auxDef_10387 δ h) ≤ 1 := by
  have e : auxDef_10387 δ (g * h) - auxDef_10387 δ g - auxDef_10387 δ h =
      (δ (g * h) - g * δ h - h * δ g) / (2 * (g * h)) := by
    unfold auxDef_10387
    field_simp
    ring
  have hm := hδ.mul g h
  simp only [Nat.cast_ofNat] at hm
  rw [e, map_div₀, map_mul, map_mul]
  have hpos : w 2 * (w g * w h) ≠ 0 := by simp [h2, hg, hh]
  rw [div_le_one₀ (zero_lt_iff.mpr hpos)]
  exact hm

theorem le_of_valuation_lem_223 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) : w (auxDef_10387 δ 1) ≤ 1 := by
  have hm := hδ.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at hm
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rw [e, Valuation.map_neg] at hm
  unfold auxDef_10387
  rw [mul_one, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simp [h2]))]
  exact hm

theorem le_of_valuation_lem_370 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) :
    w (auxDef_10387 δ (x / c) - (auxDef_10387 δ x - auxDef_10387 δ c)) ≤ 1 := by
  have h1 := le_of_valuation_lem_12 w δ hδ h2 hx (inv_ne_zero hc)
  have h3 := le_of_valuation_lem_12 w δ hδ h2 hc (inv_ne_zero hc)
  have h4 := le_of_valuation_lem_223 w δ hδ h2
  rw [mul_inv_cancel₀ hc] at h3
  have e : auxDef_10387 δ (x / c) - (auxDef_10387 δ x - auxDef_10387 δ c) =
      (auxDef_10387 δ (x * c⁻¹) - auxDef_10387 δ x - auxDef_10387 δ c⁻¹) -
        (auxDef_10387 δ 1 - auxDef_10387 δ c - auxDef_10387 δ c⁻¹) + auxDef_10387 δ 1 := by
    rw [div_eq_mul_inv]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h1 h3) h4

theorem le_of_valuation_derivation_lem_400 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {x y c : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) :
    w (aux_sym_4775 D δ (x / c) (y / c) - derivationDef_28 D δ x y c) ≤
      max (w (aux_sym_165 D (x / c))) (w (aux_sym_165 D (y / c))) := by
  have e : aux_sym_4775 D δ (x / c) (y / c) - derivationDef_28 D δ x y c =
      (auxDef_10387 δ (x / c) - (auxDef_10387 δ x - auxDef_10387 δ c)) * aux_sym_165 D (y / c) -
        (auxDef_10387 δ (y / c) - (auxDef_10387 δ y - auxDef_10387 δ c)) * aux_sym_165 D (x / c) := by
    rw [eq_of_derivation_lem_679 D δ h2 (div_ne_zero hx hc) (div_ne_zero hy hc), derivationDef_28,
      eq_of_derivation_lem_242 D hx hc, eq_of_derivation_lem_242 D hy hc]
    ring
  rw [e]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul]
    refine le_max_of_le_right ?_
    calc _ ≤ 1 * w (aux_sym_165 D (y / c)) := mul_le_mul_left (le_of_valuation_lem_370 w δ hδ h2 hx hc) _
      _ = _ := one_mul _
  · rw [map_mul]
    refine le_max_of_le_left ?_
    calc _ ≤ 1 * w (aux_sym_165 D (x / c)) := mul_le_mul_left (le_of_valuation_lem_370 w δ hδ h2 hy hc) _
      _ = _ := one_mul _

theorem of_derivation_lem_199 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem aux_sym_9846 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem eq_of_valuation_derivation_lem_293 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [aux_sym_9846]; rfl
  unfold aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem le_of_valuation_lem_51 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ aux_sym_4 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem aux_le_lem_705 {a b c e : Γ} (h1 : a ≤ max b e) (h2 : b ≤ max c e) : a ≤ max c e :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem le_of_valuation_lem_135 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {γ α m e : Γ}
    (h : γ ≤ max α m) (hm : valuationProdDef w u m ≤ e) :
    valuationProdDef w u γ ≤ max (valuationProdDef w u α) e := by
  refine (mono_of_valuation_lem w u h).trans ?_
  rw [(mono_of_valuation_lem w u).map_max]
  exact max_le_max le_rfl hm

theorem le_of_valuation_derivation_lem_159 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) {x y : Fin 4} (hxy : x ≠ y) :
    valuationProdDef w u (w (aux_sym_165 D (u x / u y))) ≤ aux_sym_2 D w u := by
  have hN : aux_sym_4 w u ≠ 0 := fun h => hu 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ le_of_valuation_lem_51 w u 0) zero_le))
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩
  have h_step_12352 : w (∏ i ∈ (Finset.univ.erase x).erase y, u i) ≤ aux_sym_4 w u ^ 2 := by
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => le_of_valuation_lem_51 w u i
  have aux_sym_8200 : ∏ i, u i = u x * (u y * ∏ i ∈ (Finset.univ.erase x).erase y, u i) := by
    rw [Finset.mul_prod_erase _ u hy, Finset.mul_prod_erase _ u (Finset.mem_univ x)]
  have h4 : aux_sym_4 w u ^ 4 = aux_sym_4 w u ^ 2 * aux_sym_4 w u ^ 2 := by rw [← pow_add]
  calc valuationProdDef w u (w (aux_sym_165 D (u x / u y)))
      ≤ w (u x) * w (u y) * w (aux_sym_165 D (u x / u y)) ^ 7 * aux_sym_4 w u ^ 2 / (aux_sym_4 w u ^ 2 * aux_sym_4 w u ^ 2) := by
        unfold valuationProdDef
        rw [aux_sym_8200, map_mul, map_mul, ← h4]
        refine div_le_div_of_nonneg_right ?_ zero_le
        calc w (u x) * (w (u y) * w (∏ i ∈ (Finset.univ.erase x).erase y, u i)) *
              w (aux_sym_165 D (u x / u y)) ^ 7
            ≤ w (u x) * (w (u y) * aux_sym_4 w u ^ 2) * w (aux_sym_165 D (u x / u y)) ^ 7 :=
              mul_le_mul_left (mul_le_mul_right (mul_le_mul_right h_step_12352 _) _) _
          _ = _ := by ac_rfl
    _ = pp D w u x y := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
        unfold pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ aux_sym_2 D w u :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))

theorem of_valuation_derivation_lem_33 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_7353 D w δ (u ∘ σ) =
      valuationProdDef w u (w (aux_sym_4775 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))) := by
  unfold aux_sym_7353 valuationProdDef
  rw [aux_sym_9846, map_mul, map_pow]
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hp]
  rfl

theorem le_of_valuation_derivation_lem_68 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) {x y c : Fin 4} (hxc : x ≠ c) (hyc : y ≠ c) :
    valuationProdDef w u (w (aux_sym_4775 D δ (u x / u c) (u y / u c))) ≤
        max (valuationProdDef w u (w (derivationDef_28 D δ (u x) (u y) (u c)))) (aux_sym_2 D w u) ∧
      valuationProdDef w u (w (derivationDef_28 D δ (u x) (u y) (u c))) ≤
        max (valuationProdDef w u (w (aux_sym_4775 D δ (u x / u c) (u y / u c)))) (aux_sym_2 D w u) := by
  have h := le_of_valuation_derivation_lem_400 D w δ hδ h2 (hu x) (hu y) (hu c)
  have hm : valuationProdDef w u (max (w (aux_sym_165 D (u x / u c))) (w (aux_sym_165 D (u y / u c)))) ≤ aux_sym_2 D w u := by
    rw [(mono_of_valuation_lem w u).map_max]
    exact max_le (le_of_valuation_derivation_lem_159 D w u hu hxc) (le_of_valuation_derivation_lem_159 D w u hu hyc)
  constructor
  · refine le_of_valuation_lem_135 w u ?_ hm
    have e : aux_sym_4775 D δ (u x / u c) (u y / u c) = derivationDef_28 D δ (u x) (u y) (u c) +
        (aux_sym_4775 D δ (u x / u c) (u y / u c) - derivationDef_28 D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le_max le_rfl h)
  · refine le_of_valuation_lem_135 w u ?_ hm
    have e : derivationDef_28 D δ (u x) (u y) (u c) = aux_sym_4775 D δ (u x / u c) (u y / u c) -
        (aux_sym_4775 D δ (u x / u c) (u y / u c) - derivationDef_28 D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl h)

theorem le_of_valuation_derivation_lem_339 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : AuxNs411) (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (w : Valuation F Γ) (δ q : F → F) (h_step_14473 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (h2 : (2 : F) ≠ 0) (σ : Perm (Fin 4)) {a e c : Fin 4} (ha : σ 0 = a) (h1 : σ 1 = 0)
    (he : σ 2 = e) (hc : σ 3 = c) (hu0 : w (u 0) = aux_sym_4 w u) (huc : w (u c) = aux_sym_4 w u) :
    valuationProdDef w u (w (derivationDef_28 D δ (u 0) (u e) (u c))) ≤
      max (valuationProdDef w u (w (derivationDef_28 D δ (u a) (u e) (u c)))) (aux_sym_2 D w u) := by
  have hc3 : w ((u ∘ σ) 3) = aux_sym_4 w (u ∘ σ) := by
    rw [aux_sym_9846]
    show w (u (σ 3)) = _
    rw [hc]
    exact huc
  have hk := (hK K F D (u ∘ σ) (of_derivation_lem_199 hu σ) w δ q h_step_14473 hδ hq hc3).1
  simp only [Function.comp_apply, ha, h1, he, hc] at hk
  have aux_sym_8036 := hu.ne
  have hac : a ≠ c := by rw [← ha, ← hc]; exact σ.injective.ne (by decide)
  have aux_sym_7728 : e ≠ c := by rw [← he, ← hc]; exact σ.injective.ne (by decide)
  have h_step_28244 : (0 : Fin 4) ≠ c := by rw [← h1, ← hc]; exact σ.injective.ne (by decide)
  have hA := le_of_valuation_derivation_lem_400 D w δ hδ h2 (aux_sym_8036 0) (aux_sym_8036 e) (aux_sym_8036 c)
  have hB := le_of_valuation_derivation_lem_400 D w δ hδ h2 (aux_sym_8036 a) (aux_sym_8036 e) (aux_sym_8036 c)
  have e1 : u 0 * derivationDef_28 D δ (u 0) (u e) (u c) =
      (u 0 * aux_sym_4775 D δ (u 0 / u c) (u e / u c) + u a * aux_sym_4775 D δ (u a / u c) (u e / u c)) -
        u a * derivationDef_28 D δ (u a) (u e) (u c) -
        u a * (aux_sym_4775 D δ (u a / u c) (u e / u c) - derivationDef_28 D δ (u a) (u e) (u c)) -
        u 0 * (aux_sym_4775 D δ (u 0 / u c) (u e / u c) - derivationDef_28 D δ (u 0) (u e) (u c)) := by ring
  have hN : aux_sym_4 w u ≠ 0 := by rw [← hu0]; exact (map_ne_zero w).mpr (aux_sym_8036 0)
  have aux_sym_10627 : w (u a) ≤ aux_sym_4 w u := le_of_valuation_lem_51 w u a
  have key : aux_sym_4 w u * w (derivationDef_28 D δ (u 0) (u e) (u c)) ≤
      aux_sym_4 w u * max (w (derivationDef_28 D δ (u a) (u e) (u c)))
        (max (max (w (aux_sym_165 D (u 0 / u c))) (w (aux_sym_165 D (u e / u c)))) (w (aux_sym_165 D (u a / u c)))) := by
    rw [← hu0, ← map_mul, e1, hu0]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · refine hk.trans ?_
      rw [map_mul, huc]
      exact mul_le_mul_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) _
    · rw [map_mul]
      exact (mul_le_mul_left aux_sym_10627 _).trans (mul_le_mul_right (le_max_left _ _) _)
    · rw [map_mul]
      refine (mul_le_mul_left aux_sym_10627 _).trans (mul_le_mul_right ?_ _)
      refine hB.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_right _ _)
      · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    · rw [map_mul, hu0]
      exact mul_le_mul_right (hA.trans (le_max_of_le_right (le_max_left _ _))) _
  have aux_sym_4918 := (mul_le_mul_iff_of_pos_left (zero_lt_iff.mpr hN)).mp key
  refine le_of_valuation_lem_135 w u aux_sym_4918 ?_
  rw [(mono_of_valuation_lem w u).map_max, (mono_of_valuation_lem w u).map_max]
  exact max_le (max_le (le_of_valuation_derivation_lem_159 D w u aux_sym_8036 h_step_28244) (le_of_valuation_derivation_lem_159 D w u aux_sym_8036 aux_sym_7728))
    (le_of_valuation_derivation_lem_159 D w u aux_sym_8036 hac)

theorem eq_of_derivation_lem_331 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : derivationDef_28 D δ y c x = derivationDef_28 D δ x y c := by
  unfold derivationDef_28; ring

theorem ne_zero_of_valuation_derivation_lem_39 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (hu0 : w (u 0) = aux_sym_4 w u) :
    ∃ c, c ≠ 0 ∧ w (u c) = aux_sym_4 w u := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ c, c ≠ 0 → w (u c) < aux_sym_4 w u :=
    fun c hc => lt_of_le_of_ne (le_of_valuation_lem_51 w u c) (hcon c hc)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
  have h' : w (u 0) < aux_sym_4 w u := by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hlt 1 (by decide)) (hlt 2 (by decide)))
      (hlt 3 (by decide))
  exact h'.ne hu0

theorem le_of_valuation_lem_389 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {e : Γ}
    {P X Y Z : F} (h : P = X + Y + Z) (hP : valuationProdDef w u (w P) ≤ e)
    (hX : valuationProdDef w u (w X) ≤ e) (hY : valuationProdDef w u (w Y) ≤ e) :
    valuationProdDef w u (w Z) ≤ e := by
  have aux_sym_3994 : Z = P - X - Y := by rw [h]; ring
  have hw : w Z ≤ max (max (w P) (w X)) (w Y) := by
    rw [aux_sym_3994]
    exact (Valuation.map_sub _ _ _).trans (max_le_max (Valuation.map_sub _ _ _) le_rfl)
  refine (mono_of_valuation_lem w u hw).trans ?_
  rw [(mono_of_valuation_lem w u).map_max, (mono_of_valuation_lem w u).map_max]
  exact max_le (max_le hP hX) hY

theorem le_of_valuation_derivation_lem_413 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : AuxNs411) (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (w : Valuation F Γ) (δ q : F → F) (h_step_14473 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = aux_sym_4 w u) :
    valuationProdDef w u (w (derivationDef_28 D δ (u 0) (u 2) (u 3))) ≤
        max (valuationProdDef w u (w (derivationDef_28 D δ (u 1) (u 2) (u 3)))) (aux_sym_2 D w u) ∧
      valuationProdDef w u (w (derivationDef_28 D δ (u 1) (u 0) (u 3))) ≤
        max (valuationProdDef w u (w (derivationDef_28 D δ (u 1) (u 2) (u 3)))) (aux_sym_2 D w u) ∧
      valuationProdDef w u (w (derivationDef_28 D δ (u 1) (u 2) (u 0))) ≤
        max (valuationProdDef w u (w (derivationDef_28 D δ (u 1) (u 2) (u 3)))) (aux_sym_2 D w u) := by
  have hsum : derivationDef_28 D δ (u 1) (u 2) (u 3) = derivationDef_28 D δ (u 0) (u 2) (u 3) +
      derivationDef_28 D δ (u 1) (u 0) (u 3) + derivationDef_28 D δ (u 1) (u 2) (u 0) := by
    unfold derivationDef_28; ring
  have hP : valuationProdDef w u (w (derivationDef_28 D δ (u 1) (u 2) (u 3))) ≤
      max (valuationProdDef w u (w (derivationDef_28 D δ (u 1) (u 2) (u 3)))) (aux_sym_2 D w u) :=
    le_max_left _ _
  obtain ⟨c, hc0, huc⟩ := ne_zero_of_valuation_derivation_lem_39 w u hu hu0
  fin_cases c
  · exact absurd rfl hc0
  · have aux_sym_5555 := le_of_valuation_derivation_lem_339 hK D u hu w δ q h_step_14473 hδ hq h2
      (Equiv.ofBijective ![2, 0, 3, 1] (by decide)) (a := 2) (e := 3) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have aux_sym_3657 := le_of_valuation_derivation_lem_339 hK D u hu w δ q h_step_14473 hδ hq h2
      (Equiv.ofBijective ![3, 0, 2, 1] (by decide)) (a := 3) (e := 2) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have e1 : derivationDef_28 D δ (u 0) (u 3) (u 1) = derivationDef_28 D δ (u 1) (u 0) (u 3) := by
      unfold derivationDef_28; ring
    have e2 : derivationDef_28 D δ (u 2) (u 3) (u 1) = derivationDef_28 D δ (u 1) (u 2) (u 3) := by
      unfold derivationDef_28; ring
    have aux_sym_7858 : derivationDef_28 D δ (u 0) (u 2) (u 1) = - derivationDef_28 D δ (u 1) (u 2) (u 0) := by
      unfold derivationDef_28; ring
    have aux_sym_755 : derivationDef_28 D δ (u 3) (u 2) (u 1) = - derivationDef_28 D δ (u 1) (u 2) (u 3) := by
      unfold derivationDef_28; ring
    rw [e1, e2] at aux_sym_5555
    rw [aux_sym_7858, aux_sym_755] at aux_sym_3657
    simp only [Valuation.map_neg] at aux_sym_3657
    exact ⟨le_of_valuation_lem_389 w u (by linear_combination hsum) hP aux_sym_5555 aux_sym_3657, aux_sym_5555, aux_sym_3657⟩
  · have aux_sym_5336 := le_of_valuation_derivation_lem_339 hK D u hu w δ q h_step_14473 hδ hq h2
      (Equiv.ofBijective ![1, 0, 3, 2] (by decide)) (a := 1) (e := 3) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have aux_sym_3657 := le_of_valuation_derivation_lem_339 hK D u hu w δ q h_step_14473 hδ hq h2
      (Equiv.ofBijective ![3, 0, 1, 2] (by decide)) (a := 3) (e := 1) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have e1 : derivationDef_28 D δ (u 0) (u 3) (u 2) = - derivationDef_28 D δ (u 0) (u 2) (u 3) := by
      unfold derivationDef_28; ring
    have e2 : derivationDef_28 D δ (u 1) (u 3) (u 2) = - derivationDef_28 D δ (u 1) (u 2) (u 3) := by
      unfold derivationDef_28; ring
    have aux_sym_7858 : derivationDef_28 D δ (u 0) (u 1) (u 2) = derivationDef_28 D δ (u 1) (u 2) (u 0) := by
      unfold derivationDef_28; ring
    have aux_sym_755 : derivationDef_28 D δ (u 3) (u 1) (u 2) = derivationDef_28 D δ (u 1) (u 2) (u 3) := by
      unfold derivationDef_28; ring
    rw [e1, e2] at aux_sym_5336
    rw [aux_sym_7858, aux_sym_755] at aux_sym_3657
    simp only [Valuation.map_neg] at aux_sym_5336
    exact ⟨aux_sym_5336, le_of_valuation_lem_389 w u (by linear_combination hsum) hP aux_sym_5336 aux_sym_3657, aux_sym_3657⟩
  · have aux_sym_5336 := le_of_valuation_derivation_lem_339 hK D u hu w δ q h_step_14473 hδ hq h2
      (Equiv.ofBijective ![1, 0, 2, 3] (by decide)) (a := 1) (e := 2) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have aux_sym_5555 := le_of_valuation_derivation_lem_339 hK D u hu w δ q h_step_14473 hδ hq h2
      (Equiv.ofBijective ![2, 0, 1, 3] (by decide)) (a := 2) (e := 1) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have e1 : derivationDef_28 D δ (u 0) (u 1) (u 3) = - derivationDef_28 D δ (u 1) (u 0) (u 3) := by
      unfold derivationDef_28; ring
    have e2 : derivationDef_28 D δ (u 2) (u 1) (u 3) = - derivationDef_28 D δ (u 1) (u 2) (u 3) := by
      unfold derivationDef_28; ring
    rw [e1, e2] at aux_sym_5555
    simp only [Valuation.map_neg] at aux_sym_5555
    exact ⟨aux_sym_5336, aux_sym_5555, le_of_valuation_lem_389 w u (by linear_combination hsum) hP aux_sym_5336 aux_sym_5555⟩

theorem finset_of_valuation_derivation_lem_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (hK : AuxNs411) (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (w : Valuation F Γ) (δ q : F → F) (h_step_14473 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = aux_sym_4 w u) (i : Fin 3) :
    max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) =
      max (aux_sym_2 D w u) (aux_sym_7353 D w δ (aux_sym_7863 i u)) := by
  obtain ⟨p1, p2, aux_sym_838⟩ := le_of_valuation_derivation_lem_413 hK D u hu w δ q h_step_14473 hδ hq h2 hu0
  have aux_sym_8036 := hu.ne
  set B := valuationProdDef w u (w (derivationDef_28 D δ (u 1) (u 2) (u 3))) with h_step_18648
  set E := aux_sym_2 D w u
  have aux_sym_5952 : aux_sym_7353 D w δ (aux_sym_7863 i u) ≤ max B E ∧ B ≤ max (aux_sym_7353 D w δ (aux_sym_7863 i u)) E := by
    have ht : aux_sym_7863 i u = u ∘ Equiv.swap 1 i.succ := rfl
    rw [ht, of_valuation_derivation_lem_33]
    fin_cases i
    · have e1 : (Equiv.swap (1 : Fin 4) 1) 1 = 1 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 1) 2 = 2 := rfl
      have aux_sym_7858 : (Equiv.swap (1 : Fin 4) 1) 3 = 3 := rfl
      show valuationProdDef w u (w (aux_sym_4775 D δ (u ((Equiv.swap (1 : Fin 4) 1) 1) /
          u ((Equiv.swap (1 : Fin 4) 1) 3))
        (u ((Equiv.swap (1 : Fin 4) 1) 2) / u ((Equiv.swap (1 : Fin 4) 1) 3)))) ≤ max B E ∧ _
      rw [e1, e2, aux_sym_7858]
      have := le_of_valuation_derivation_lem_68 D w δ hδ h2 u aux_sym_8036 (x := 1) (y := 2) (c := 3) (by decide) (by decide)
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := rfl
      have aux_sym_7858 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := rfl
      show valuationProdDef w u (w (aux_sym_4775 D δ (u ((Equiv.swap (1 : Fin 4) 2) 1) /
          u ((Equiv.swap (1 : Fin 4) 2) 3))
        (u ((Equiv.swap (1 : Fin 4) 2) 2) / u ((Equiv.swap (1 : Fin 4) 2) 3)))) ≤ max B E ∧ _
      rw [e1, e2, aux_sym_7858]
      have := le_of_valuation_derivation_lem_68 D w δ hδ h2 u aux_sym_8036 (x := 2) (y := 1) (c := 3) (by decide) (by decide)
      have e : derivationDef_28 D δ (u 2) (u 1) (u 3) = - derivationDef_28 D δ (u 1) (u 2) (u 3) := by
        unfold derivationDef_28; ring
      rw [e, Valuation.map_neg] at this
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := rfl
      have aux_sym_7858 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := rfl
      show valuationProdDef w u (w (aux_sym_4775 D δ (u ((Equiv.swap (1 : Fin 4) 3) 1) /
          u ((Equiv.swap (1 : Fin 4) 3) 3))
        (u ((Equiv.swap (1 : Fin 4) 3) 2) / u ((Equiv.swap (1 : Fin 4) 3) 3)))) ≤ max B E ∧ _
      rw [e1, e2, aux_sym_7858]
      have := le_of_valuation_derivation_lem_68 D w δ hδ h2 u aux_sym_8036 (x := 3) (y := 2) (c := 1) (by decide) (by decide)
      have e : derivationDef_28 D δ (u 3) (u 2) (u 1) = - derivationDef_28 D δ (u 1) (u 2) (u 3) := by
        unfold derivationDef_28; ring
      rw [e, Valuation.map_neg] at this
      exact this
  have hT : ∀ k, aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k) ≤ max B E := by
    intro k
    rw [of_valuation_derivation_lem_33]
    fin_cases k
    · have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
      have aux_sym_7858 : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
      show valuationProdDef w u (w (aux_sym_4775 D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
          u ((Equiv.swap (0 : Fin 4) 0) 3))
        (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3)))) ≤ max B E
      rw [e1, e2, aux_sym_7858]
      exact (le_of_valuation_derivation_lem_68 D w δ hδ h2 u aux_sym_8036 (x := 1) (y := 2) (c := 3) (by decide) (by decide)).1
    · have e1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := rfl
      have aux_sym_7858 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := rfl
      show valuationProdDef w u (w (aux_sym_4775 D δ (u ((Equiv.swap (0 : Fin 4) 1) 1) /
          u ((Equiv.swap (0 : Fin 4) 1) 3))
        (u ((Equiv.swap (0 : Fin 4) 1) 2) / u ((Equiv.swap (0 : Fin 4) 1) 3)))) ≤ max B E
      rw [e1, e2, aux_sym_7858]
      exact aux_le_lem_705
        (le_of_valuation_derivation_lem_68 D w δ hδ h2 u aux_sym_8036 (x := 0) (y := 2) (c := 3) (by decide) (by decide)).1 p1
    · have e1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := rfl
      have aux_sym_7858 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := rfl
      show valuationProdDef w u (w (aux_sym_4775 D δ (u ((Equiv.swap (0 : Fin 4) 2) 1) /
          u ((Equiv.swap (0 : Fin 4) 2) 3))
        (u ((Equiv.swap (0 : Fin 4) 2) 2) / u ((Equiv.swap (0 : Fin 4) 2) 3)))) ≤ max B E
      rw [e1, e2, aux_sym_7858]
      exact aux_le_lem_705
        (le_of_valuation_derivation_lem_68 D w δ hδ h2 u aux_sym_8036 (x := 1) (y := 0) (c := 3) (by decide) (by decide)).1 p2
    · have e1 : (Equiv.swap (0 : Fin 4) 3) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 3) 2 = 2 := rfl
      have aux_sym_7858 : (Equiv.swap (0 : Fin 4) 3) 3 = 0 := rfl
      show valuationProdDef w u (w (aux_sym_4775 D δ (u ((Equiv.swap (0 : Fin 4) 3) 1) /
          u ((Equiv.swap (0 : Fin 4) 3) 3))
        (u ((Equiv.swap (0 : Fin 4) 3) 2) / u ((Equiv.swap (0 : Fin 4) 3) 3)))) ≤ max B E
      rw [e1, e2, aux_sym_7858]
      exact aux_le_lem_705
        (le_of_valuation_derivation_lem_68 D w δ hδ h2 u aux_sym_8036 (x := 1) (y := 2) (c := 0) (by decide) (by decide)).1 aux_sym_838
  have aux_sym_4786 : B ≤ max (aux_sym_7353 D w δ (u ∘ Equiv.swap 0 0)) E := by
    rw [of_valuation_derivation_lem_33]
    have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
    have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
    have aux_sym_7858 : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
    show B ≤ max (valuationProdDef w u (w (aux_sym_4775 D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
        u ((Equiv.swap (0 : Fin 4) 0) 3))
      (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3))))) E
    rw [e1, e2, aux_sym_7858]
    exact (le_of_valuation_derivation_lem_68 D w δ hδ h2 u aux_sym_8036 (x := 1) (y := 2) (c := 3) (by decide) (by decide)).2
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    rw [max_comm]
    exact aux_le_lem_705 (hT k) aux_sym_5952.2
  · refine max_le (le_max_left _ _) ?_
    have h1 := aux_le_lem_705 aux_sym_5952.1 aux_sym_4786
    refine h1.trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0))

theorem aux_iff_lem_1429 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ aux_sym_6360 a = aux_sym_6360 a')
    (h' : (b = 0 ↔ b' = 0) ∧ aux_sym_6360 b = aux_sym_6360 b') :
    (a / b = 0 ↔ a' / b' = 0) ∧ aux_sym_6360 (a / b) = aux_sym_6360 (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact aux_iff_lem_102 h (aux_iff_lem_248 h')

theorem iff_of_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) :
    (S.w d g = 0 ↔ S.aux_sym_6643 g = 0) ∧ aux_sym_6360 (S.w d g) = aux_sym_6360 (S.aux_sym_6643 g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem iff_of_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    ((aux_sym_2 D (S.w d) u = 0 ↔ aux_sym_2 D S.aux_sym_6643 u = 0) ∧ aux_sym_6360 (aux_sym_2 D (S.w d) u) = aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 u)) ∧
      ((aux_sym_6 D (S.w d) u = 0 ↔ aux_sym_6 D S.aux_sym_6643 u = 0) ∧ aux_sym_6360 (aux_sym_6 D (S.w d) u) = aux_sym_6360 (aux_sym_6 D S.aux_sym_6643 u)) := by
  have hA : (aux_sym_4 (S.w d) u = 0 ↔ aux_sym_4 S.aux_sym_6643 u = 0) ∧ aux_sym_6360 (aux_sym_4 (S.w d) u) = aux_sym_6360 (aux_sym_4 S.aux_sym_6643 u) :=
    iff_of_finset_lem_60 _ _ _ fun i => iff_of_derivation_lem_11 S d (u i)
  have hp : ∀ i j, (pp D (S.w d) u i j = 0 ↔ pp D S.aux_sym_6643 u i j = 0) ∧
      aux_sym_6360 (pp D (S.w d) u i j) = aux_sym_6360 (pp D S.aux_sym_6643 u i j) := by
    intro i j
    unfold pp
    exact aux_iff_lem_1429 (iff_of_derivation_lem_11 S d _) (aux_iff_lem_1131 hA 2)
  unfold aux_sym_2 aux_sym_6
  exact ⟨iff_of_finset_lem_60 _ _ _ fun c => hp c.1 c.2, aux_iff_lem_1481 (hp 0 1) (hp 2 3)⟩

theorem le_of_valuation_derivation_lem_129 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : aux_sym_6 D w u ≤ aux_sym_2 D w u := by
  unfold aux_sym_6
  exact max_le
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (2, 3)))

theorem ne_zero_of_valuation_derivation_lem_21 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) : aux_sym_2 D w u ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hu.aux_sym_8187
  have aux_sym_8036 := hu.ne
  have hN : aux_sym_4 w u ≠ 0 := fun h => aux_sym_8036 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ le_of_valuation_lem_51 w u 0) zero_le))
  intro h
  have hle : pp D w u a b ≤ aux_sym_2 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  rw [h] at hle
  have h0 : pp D w u a b = 0 := le_antisymm hle zero_le
  unfold pp at h0
  rcases div_eq_zero_iff.mp h0 with h1 | h1
  · rw [map_eq_zero] at h1
    have hom : aux_sym_165 D (u a / u b) ≠ 0 := div_ne_zero hab (div_ne_zero (aux_sym_8036 a) (aux_sym_8036 b))
    exact mul_ne_zero (mul_ne_zero (aux_sym_8036 a) (aux_sym_8036 b)) (pow_ne_zero 7 hom) h1
  · exact pow_ne_zero 2 hN h1

theorem eq_of_derivation_lem_467 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : aux_sym_6 D (S.w d) (aux_sym_7863 i u) < aux_sym_2 D (S.w d) u) (h0 : ¬ auxDef_5698 D S.aux_sym_6643 u) (hN : ¬ aux_sym_7087 D (S.w d) (aux_sym_7863 i u))
    (hd : S.w d (aux_sym_7863 i u 0) = aux_sym_4 (S.w d) (aux_sym_7863 i u)) :
    aux_sym_6360 (aux_sym_5278 D (S.w d) (S.δ d) (aux_sym_7863 i u)) = aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u) := by
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hK : AuxNs411 := hA.2.2.1
  have aux_sym_8036 := hu.ne
  have h_step_46404 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have aux_sym_10642 : aux_sym_7863 i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have h_step_46342 : ∀ w : Valuation F Γ, aux_sym_2 D w (aux_sym_7863 i u) = aux_sym_2 D w u :=
    fun w => eq_of_valuation_derivation_lem_293 D w u _
  have h_step_33297 : ∀ w : Valuation F Γ, aux_sym_4 w (aux_sym_7863 i u) = aux_sym_4 w u := fun w => aux_sym_9846 w u _
  have hd' : S.w d (u 0) = aux_sym_4 (S.w d) u := by rw [← h_step_33297, ← hd, aux_sym_10642]
  have hu0 : S.aux_sym_6643 (u 0) = aux_sym_4 S.aux_sym_6643 u := by
    apply le_antisymm (le_of_valuation_lem_51 _ u 0)
    refine Finset.sup_le fun j _ => ?_
    have hj : S.w d (u j) ≤ S.w d (u 0) := (le_of_valuation_lem_51 _ u j).trans hd'.ge
    have hl := aux_le_lem_9526 ((_root_.map_ne_zero _).mpr (aux_sym_8036 j)) hj
    rw [S.size, S.size] at hl
    exact aux_le_lem_4542 ((_root_.map_ne_zero _).mpr (aux_sym_8036 j))
      ((_root_.map_ne_zero _).mpr (aux_sym_8036 0))
      (S.aux_sym_4058 _) (S.aux_sym_4058 _) hl
  have hP := finset_of_valuation_derivation_lem_2 hK D u hu S.aux_sym_6643 S.δ0 q0 h_step_46404 S.aux_sym_1668 aux_sym_2439 h2 hu0 i
  have h_step_10213 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u =
      max (aux_sym_2 D S.aux_sym_6643 (aux_sym_7863 i u)) (aux_sym_7353 D S.aux_sym_6643 S.δ0 (aux_sym_7863 i u)) ^ 14 := by
    unfold aux_sym_5734
    rw [dif_neg h0, hP, h_step_46342]
  have aux_sym_4750 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (aux_sym_7863 i u) := of_derivation_lem_199 hu _
  have h_step_4308 : aux_sym_2 D S.aux_sym_6643 (aux_sym_7863 i u) ≠ 0 := ne_zero_of_valuation_derivation_lem_21 D S.aux_sym_6643 _ aux_sym_4750
  have h_step_10526 : aux_sym_6 D S.aux_sym_6643 (aux_sym_7863 i u) = aux_sym_2 D S.aux_sym_6643 (aux_sym_7863 i u) := by
    refine le_antisymm (le_of_valuation_derivation_lem_129 D _ _) ?_
    rw [h_step_46342]
    exact not_lt.mp fun h => h0 ⟨i, h⟩
  obtain ⟨h_step_42209, hNe⟩ := iff_of_derivation_lem_3 D S d (aux_sym_7863 i u)
  have h_step_24047 : aux_sym_2 D (S.w d) (aux_sym_7863 i u) ≠ 0 := fun h => h_step_4308 (h_step_42209.1.mp h)
  have h_step_3918 : aux_sym_6 D (S.w d) (aux_sym_7863 i u) ≠ 0 := fun h => h_step_4308 (h_step_10526 ▸ hNe.1.mp h)
  have h_step_5943 : aux_sym_6360 (aux_sym_6 D (S.w d) (aux_sym_7863 i u)) = aux_sym_6360 (aux_sym_2 D (S.w d) (aux_sym_7863 i u)) := by
    rw [hNe.2, h_step_42209.2, h_step_10526]
  have hC := eq_of_derivation_lem_516 K F D S d (aux_sym_7863 i u)
  have hjs : aux_sym_6248 D (S.w d) (S.δ d) (aux_sym_7863 i u) = aux_sym_7353 D (S.w d) (S.δ d) (aux_sym_7863 i u) := by
    unfold aux_sym_6248
    rw [if_neg hN, if_pos hd]
  set v := aux_sym_7863 i u with h_step_46596
  set E := aux_sym_2 D (S.w d) v with h_step_41183
  set J := aux_sym_7353 D (S.w d) (S.δ d) v with h_step_5234
  set M := max E J with h_step_20107
  set s := aux_sym_43 (S.w d) v with h_step_2211
  have h_step_34140 : aux_sym_4 (S.w d) v ≠ 0 := by
    rw [h_step_33297, ← hd']; exact (_root_.map_ne_zero _).mpr (aux_sym_8036 0)
  have hs1 : s ≤ 1 := by
    rw [h_step_2211, aux_sym_43, div_le_one₀ (zero_lt_iff.mpr h_step_34140)]
    exact min_le_left _ _ |>.trans (max_le (le_of_valuation_lem_51 _ v 0) (le_of_valuation_lem_51 _ v 1))
  have hs0 : s ≠ 0 := by
    rw [h_step_2211, aux_sym_43]
    refine div_ne_zero ?_ h_step_34140
    refine ne_of_gt (lt_min ?_ ?_)
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (aux_sym_4750.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (aux_sym_4750.ne 2)))
  have hx : S.w d (v 0 + v 1) / aux_sym_4 (S.w d) v ≤ s := by
    rw [h_step_2211, aux_sym_43]
    refine div_le_div_of_nonneg_right (le_min (Valuation.map_add _ _ _) ?_) zero_le
    have hs := aux_sym_4750.eq
    rw [Fin.sum_univ_four] at hs
    have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add _ _ _
  have h_step_45233 : E ≤ M := le_max_left _ _
  have h_step_6228 : J ≤ M := le_max_right _ _
  have aux_sym_10764 : aux_sym_5278 D (S.w d) (S.δ d) v ≤ M ^ 14 := by
    unfold aux_sym_5278
    rw [hjs]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · calc (aux_sym_2 D (S.w d) v * aux_sym_6 D (S.w d) v) ^ 7 ≤ (M * M) ^ 7 :=
            pow_le_pow_left' (mul_le_mul' h_step_45233 ((le_of_valuation_derivation_lem_129 D _ v).trans h_step_45233)) 7
        _ = M ^ 14 := by rw [← pow_two, ← pow_mul]
    · have h1 : (S.w d (v 0 + v 1) / aux_sym_4 (S.w d) v) ^ 7 ≤ s ^ 5 := by
        calc (S.w d (v 0 + v 1) / aux_sym_4 (S.w d) v) ^ 7 ≤ s ^ 7 := pow_le_pow_left' hx 7
          _ = s ^ 5 * s ^ 2 := by rw [← pow_add]
          _ ≤ s ^ 5 := mul_le_of_le_one_right' (pow_le_one' hs1 2)
      have h2' : (S.w d (v 0 + v 1) / aux_sym_4 (S.w d) v) ^ 7 * E ^ 2 / s ^ 5 ≤ M ^ 2 := by
        rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 5 hs0)), mul_comm (M ^ 2)]
        exact mul_le_mul' h1 (pow_le_pow_left' h_step_45233 2)
      calc ((S.w d (v 0 + v 1) / aux_sym_4 (S.w d) v) ^ 7 * aux_sym_2 D (S.w d) v ^ 2 / s ^ 5) ^ 7
          ≤ (M ^ 2) ^ 7 := pow_le_pow_left' h2' 7
        _ = M ^ 14 := by rw [← pow_mul]
    · calc (s * aux_sym_2 D (S.w d) v) ^ 6 * J ^ 8 ≤ M ^ 6 * M ^ 8 :=
            mul_le_mul' (pow_le_pow_left' ((mul_le_of_le_one_left' hs1).trans h_step_45233) 6)
              (pow_le_pow_left' h_step_6228 8)
        _ = M ^ 14 := by rw [← pow_add]
    · exact pow_le_pow_left' h_step_6228 14
  have h_step_46416 : (E * aux_sym_6 D (S.w d) v) ^ 7 ≤ aux_sym_5278 D (S.w d) (S.δ d) v := by
    unfold aux_sym_5278
    exact le_max_of_le_left (le_max_left _ _)
  have h_step_41976 : J ^ 14 ≤ aux_sym_5278 D (S.w d) (S.δ d) v := by
    unfold aux_sym_5278
    rw [hjs]
    exact le_max_of_le_right (le_max_right _ _)
  have h_step_29946 : E * aux_sym_6 D (S.w d) v ≠ 0 := mul_ne_zero h_step_24047 h_step_3918
  have h_step_18726 : aux_sym_5278 D (S.w d) (S.δ d) v ≠ 0 := fun h =>
    pow_ne_zero 7 h_step_29946 (le_antisymm (h ▸ h_step_46416) zero_le)
  have aux_sym_7333 : M ≠ 0 := fun h => h_step_24047 (le_antisymm (h ▸ h_step_45233) zero_le)
  have h_step_39427 : aux_sym_6360 (aux_sym_5278 D (S.w d) (S.δ d) v) = 14 * aux_sym_6360 M := by
    have hu1 := aux_le_lem_9526 h_step_18726 aux_sym_10764
    have aux_sym_2961 := aux_le_lem_9526 (pow_ne_zero 7 h_step_29946) h_step_46416
    rw [aux_eq_lem_777 aux_sym_7333] at hu1
    rw [aux_eq_lem_777 h_step_29946, aux_eq_lem_12247 h_step_24047 h_step_3918, h_step_5943] at aux_sym_2961
    push_cast at hu1 aux_sym_2961
    by_cases aux_sym_5952 : J = 0
    · have h_step_33883 : M = E := by rw [h_step_20107, aux_sym_5952]; exact max_eq_left zero_le
      rw [h_step_33883] at hu1 ⊢
      linarith
    · have aux_sym_7560 := aux_le_lem_9526 (pow_ne_zero 14 aux_sym_5952) h_step_41976
      rw [aux_eq_lem_777 aux_sym_5952] at aux_sym_7560
      push_cast at aux_sym_7560
      rw [h_step_20107, aux_eq_lem_5613 h_step_24047 aux_sym_5952] at hu1 ⊢
      rcases le_total (aux_sym_6360 E) (aux_sym_6360 J) with h | h
      · rw [max_eq_right h] at hu1 ⊢; linarith
      · rw [max_eq_left h] at hu1 ⊢; linarith
  have h_step_47355 : max (aux_sym_2 D S.aux_sym_6643 v) (aux_sym_7353 D S.aux_sym_6643 S.δ0 v) ≠ 0 := fun h =>
    h_step_4308 (le_antisymm (h ▸ le_max_left _ _) zero_le)
  rw [h_step_39427, h_step_10213, aux_eq_lem_777 h_step_47355, ← hC]
  push_cast
  ring


def auxDef_2753 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def auxDef_3488 (γ : Γ) : Γ := if γ = 0 then 0 else auxDef_2753 (aux_sym_6360 γ)

theorem aux_eq_lem_7978 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [aux_sym_6360]

theorem aux_eq_lem_5220 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [aux_sym_9748]

theorem aux_eq_lem_12619 (r : ℝ) : aux_sym_6360 (auxDef_2753 r) = r := by
  simp [auxDef_2753, aux_eq_lem_7978]

theorem aux_ne_zero_lem_952 (r : ℝ) : auxDef_2753 r ≠ 0 := by
  simp [auxDef_2753]

theorem aux_eq_lem_10010 (r s : ℝ) :
    auxDef_2753 (r + s) = auxDef_2753 r * auxDef_2753 s := by
  simp only [auxDef_2753, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem aux_le_lem_10645 {r s : ℝ} (h : r ≤ s) : auxDef_2753 r ≤ auxDef_2753 s := by
  simp only [auxDef_2753, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases h.lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.2 (Or.inl (by simpa using h))).le
  · subst h; exact le_rfl

theorem aux_eq_lem_1890 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [aux_eq_lem_7978, toAdd_mul]
  rfl

theorem aux_le_lem_2572 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [aux_eq_lem_7978]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem aux_eq_lem_6181 {a : Γ} (ha : a ≠ 0) (h0 : aux_sym_9748 a = 0) : a = auxDef_2753 (aux_sym_6360 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [aux_eq_lem_5220] at h0
  simp only [auxDef_2753, aux_eq_lem_7978, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · simp; omega

theorem aux_eq_zero_lem_1918 : auxDef_3488 0 = 0 := by simp [auxDef_3488]

theorem aux_eq_lem_407 {a : Γ} (ha : a ≠ 0) : auxDef_3488 a = auxDef_2753 (aux_sym_6360 a) := by
  simp [auxDef_3488, ha]

theorem aux_eq_lem_8076 (a : Γ) : aux_sym_6360 (auxDef_3488 a) = aux_sym_6360 a := by
  by_cases ha : a = 0
  · simp [ha, aux_eq_zero_lem_1918]
  · rw [aux_eq_lem_407 ha, aux_eq_lem_12619]

theorem aux_eq_lem_1312 {a : Γ} (h0 : aux_sym_9748 a = 0) : auxDef_3488 a = a := by
  by_cases ha : a = 0
  · simp [ha, aux_eq_zero_lem_1918]
  · rw [aux_eq_lem_407 ha, ← aux_eq_lem_6181 ha h0]

def auxDef_12651 : Γ →*₀ Γ where
  toFun := auxDef_3488
  map_zero' := aux_eq_zero_lem_1918
  map_one' := by
    rw [aux_eq_lem_407 one_ne_zero]
    have : aux_sym_6360 (1 : Γ) = 0 := by
      have h := aux_eq_lem_1890 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
      rw [one_mul] at h; linarith
    rw [this]; rfl
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha, aux_eq_zero_lem_1918]
    by_cases hb : b = 0
    · simp [hb, aux_eq_zero_lem_1918]
    rw [aux_eq_lem_407 ha, aux_eq_lem_407 hb, aux_eq_lem_407 (mul_ne_zero ha hb),
      aux_eq_lem_1890 ha hb, aux_eq_lem_10010]

theorem aux_eq_lem_11029 (a : Γ) : auxDef_12651 a = auxDef_3488 a := rfl

theorem aux_mono_lem_53 : Monotone auxDef_3488 := by
  intro a b h
  by_cases ha : a = 0
  · simp [ha, aux_eq_zero_lem_1918]
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rw [aux_eq_lem_407 ha, aux_eq_lem_407 hb]
  exact aux_le_lem_10645 (aux_le_lem_2572 ha h)

theorem aux_eq_lem_7412 (a b : Γ) :
    auxDef_3488 (max a b) = max (auxDef_3488 a) (auxDef_3488 b) :=
  aux_mono_lem_53.map_max

theorem aux_eq_lem_14202 (a b : Γ) :
    auxDef_3488 (min a b) = min (auxDef_3488 a) (auxDef_3488 b) :=
  aux_mono_lem_53.map_min

theorem aux_eq_lem_16518 (a b : Γ) :
    auxDef_3488 (a / b) = auxDef_3488 a / auxDef_3488 b :=
  map_div₀ auxDef_12651 a b

theorem aux_eq_lem_4775 (a b : Γ) :
    auxDef_3488 (a * b) = auxDef_3488 a * auxDef_3488 b :=
  map_mul auxDef_12651 a b

theorem aux_eq_lem_4059 (a : Γ) (n : ℕ) : auxDef_3488 (a ^ n) = auxDef_3488 a ^ n :=
  map_pow auxDef_12651 a n

theorem eq_of_finset_lem_271 {ι : Type} (s : Finset ι) (f : ι → Γ) :
    auxDef_3488 (s.sup f) = s.sup fun i => auxDef_3488 (f i) :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder _ aux_mono_lem_53 (by
    show auxDef_3488 ⊥ = ⊥
    exact aux_eq_zero_lem_1918)

theorem aux_eq_lem_7323 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : aux_sym_6360 a = aux_sym_6360 b) :
    auxDef_3488 a = auxDef_3488 b := by
  rw [aux_eq_lem_407 ha, aux_eq_lem_407 hb, h]

theorem eq_of_derivation_lem_548 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) : auxDef_3488 (S.w d g) = S.aux_sym_6643 g := by
  by_cases hg : g = 0
  · simp [hg, aux_eq_zero_lem_1918]
  have h1 : S.w d g ≠ 0 := by simpa using hg
  have h2 : S.aux_sym_6643 g ≠ 0 := by simpa using hg
  rw [aux_eq_lem_407 h1, S.size d g, ← aux_eq_lem_6181 h2 (S.aux_sym_4058 g)]

theorem eq_of_derivation_lem_245 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (g : F) : auxDef_3488 (S.aux_sym_6643 g) = S.aux_sym_6643 g :=
  aux_eq_lem_1312 (S.aux_sym_4058 g)

theorem eq_of_valuation_lem_320 {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, auxDef_3488 (w' g) = w g) (v : Fin 4 → F) : auxDef_3488 (aux_sym_4 w' v) = aux_sym_4 w v := by
  unfold aux_sym_4; rw [eq_of_finset_lem_271]; simp only [hw]

theorem eq_of_valuation_derivation_lem_68 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, auxDef_3488 (w' g) = w g) (v : Fin 4 → F) (i j : Fin 4) :
    auxDef_3488 (pp D w' v i j) = pp D w v i j := by
  unfold pp; rw [aux_eq_lem_16518, aux_eq_lem_4059, hw, eq_of_valuation_lem_320 hw]

theorem eq_of_valuation_derivation_lem_51 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, auxDef_3488 (w' g) = w g) (v : Fin 4 → F) :
    auxDef_3488 (aux_sym_2 D w' v) = aux_sym_2 D w v := by
  unfold aux_sym_2; rw [eq_of_finset_lem_271]; simp only [eq_of_valuation_derivation_lem_68 D hw]

theorem eq_of_valuation_derivation_lem_337 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, auxDef_3488 (w' g) = w g) (v : Fin 4 → F) :
    auxDef_3488 (aux_sym_6 D w' v) = aux_sym_6 D w v := by
  unfold aux_sym_6; rw [aux_eq_lem_7412, eq_of_valuation_derivation_lem_68 D hw, eq_of_valuation_derivation_lem_68 D hw]

theorem eq_of_valuation_lem_471 {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, auxDef_3488 (w' g) = w g) (v : Fin 4 → F) : auxDef_3488 (aux_sym_43 w' v) = aux_sym_43 w v := by
  unfold aux_sym_43
  rw [aux_eq_lem_16518, aux_eq_lem_14202, aux_eq_lem_7412, aux_eq_lem_7412,
    eq_of_valuation_lem_320 hw]
  simp only [hw]

theorem eq_of_valuation_derivation_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, auxDef_3488 (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    auxDef_3488 (aux_sym_7353 D w' δ v) = aux_sym_7353 D w δ v := by
  unfold aux_sym_7353; rw [aux_eq_lem_16518, aux_eq_lem_4059, hw, eq_of_valuation_lem_320 hw]

theorem eq_of_valuation_derivation_lem_204 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, auxDef_3488 (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    auxDef_3488 (aux_sym_5278 D w' δ v) = max (max ((aux_sym_2 D w v * aux_sym_6 D w v) ^ 7)
      (((w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5) ^ 7))
      (max ((aux_sym_43 w v * aux_sym_2 D w v) ^ 6 * auxDef_3488 (aux_sym_6248 D w' δ v) ^ 8)
        (auxDef_3488 (aux_sym_6248 D w' δ v) ^ 14)) := by
  unfold aux_sym_5278
  simp only [aux_eq_lem_7412, aux_eq_lem_4059, aux_eq_lem_4775, aux_eq_lem_16518,
    eq_of_valuation_derivation_lem_51 D hw, eq_of_valuation_derivation_lem_337 D hw, eq_of_valuation_lem_471 hw, eq_of_valuation_lem_320 hw, hw]

theorem aux_le_lem_682 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := by gcongr

theorem aux_le_lem_7926 {a b c : Γ} (h : b ≤ c) : b * a ≤ c * a := by gcongr

theorem eq_of_derivation_lem_562 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

def derivationDef_27 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y : F) : F := δ x / x * (D y / y) - δ y / y * (D x / x)

def derivationDef_117 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y z : F) : F :=
  (derivationDef_27 D δ x y + derivationDef_27 D δ y z + derivationDef_27 D δ z x) / 2

theorem le_of_valuation_lem_374 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : aux_sym_49 2 w δ) {x z : F} (hz : z ≠ 0) :
    w (δ x - x / z * δ z - z * δ (x / z)) ≤ w 2 * w x := by
  have h := ha.mul (x / z) z
  rw [div_mul_cancel₀ x hz, ← map_mul, div_mul_cancel₀ x hz, Nat.cast_ofNat] at h
  exact h

theorem le_of_valuation_derivation_lem_87 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {x y z : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (aux_sym_4775 D δ (x / z) (y / z) - derivationDef_117 D δ x y z) ≤
      max (w (aux_sym_165 D (x / z))) (w (aux_sym_165 D (y / z))) := by
  set ex := δ x - x / z * δ z - z * δ (x / z) with hex
  set aux_sym_5223 := δ y - y / z * δ z - z * δ (y / z) with h_step_38403
  have key : aux_sym_4775 D δ (x / z) (y / z) - derivationDef_117 D δ x y z =
      (aux_sym_5223 / y * aux_sym_165 D (x / z) - ex / x * aux_sym_165 D (y / z)) / 2 := by
    rw [eq_of_derivation_lem_562 D hx hz, eq_of_derivation_lem_562 D hy hz, hex, h_step_38403]
    unfold aux_sym_4775 symbol derivationDef_117 derivationDef_27 aux_sym_165
    rw [Derivation.leibniz_div, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring
  have aux_sym_5848 : w 2 ≠ 0 := by simpa using h2
  have aux_sym_3409 : w (ex / x) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hx))]; exact le_of_valuation_lem_374 ha hz
  have h_step_41716 : w (aux_sym_5223 / y) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hy))]; exact le_of_valuation_lem_374 ha hz
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848)]
  refine (Valuation.map_sub _ _ _).trans ?_
  rw [map_mul, map_mul]
  refine max_le ?_ ?_
  · calc w (aux_sym_5223 / y) * w (aux_sym_165 D (x / z)) ≤ w 2 * w (aux_sym_165 D (x / z)) := aux_le_lem_7926 h_step_41716
      _ ≤ max (w (aux_sym_165 D (x / z))) (w (aux_sym_165 D (y / z))) * w 2 := by
        rw [mul_comm]; exact aux_le_lem_7926 (le_max_left _ _)
  · calc w (ex / x) * w (aux_sym_165 D (y / z)) ≤ w 2 * w (aux_sym_165 D (y / z)) := aux_le_lem_7926 aux_sym_3409
      _ ≤ max (w (aux_sym_165 D (x / z))) (w (aux_sym_165 D (y / z))) * w 2 := by
        rw [mul_comm]; exact aux_le_lem_7926 (le_max_right _ _)

theorem eq_zero_of_valuation_lem_30 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have h := ha.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  simpa using h

theorem le_of_valuation_lem_48 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : aux_sym_49 2 w δ) (a0 a1 a2 a3 : F) (hs : a0 + a1 + a2 + a3 = 0) (N : Γ)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2 : w a2 ≤ N) (h3 : w a3 ≤ N) :
    w (δ a0 + δ a1 + δ a2 + δ a3) ≤ w 2 * N := by
  have e1 := ha.add a0 a1
  have e2 := ha.add (a0 + a1) a2
  have aux_sym_7858 := ha.add (a0 + a1 + a2) a3
  rw [hs, eq_zero_of_valuation_lem_30 ha] at aux_sym_7858
  have s1 : w (a0 + a1) ≤ N := Valuation.map_add_le _ h0 h1
  have s2 : w (a0 + a1 + a2) ≤ N := Valuation.map_add_le _ s1 h2
  have aux_sym_8407 : w (δ (a0 + a1) - δ a0 - δ a1) ≤ w 2 * N := e1.trans (aux_le_lem_682 (max_le h0 h1))
  have aux_sym_6691 : w (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) ≤ w 2 * N :=
    e2.trans (aux_le_lem_682 (max_le s1 h2))
  have aux_sym_5404 : w (0 - δ (a0 + a1 + a2) - δ a3) ≤ w 2 * N := aux_sym_7858.trans (aux_le_lem_682 (max_le s2 h3))
  have : δ a0 + δ a1 + δ a2 + δ a3 = -((0 - δ (a0 + a1 + a2) - δ a3) +
      (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) + (δ (a0 + a1) - δ a0 - δ a1)) := by ring
  rw [this, Valuation.map_neg]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ aux_sym_5404 aux_sym_6691) aux_sym_8407

def auxDef_13553 {F : Type} [Field F] (e o : Fin 4 → F) (p q r : Fin 4) : F :=
  ((e p * o q - e q * o p) + (e q * o r - e r * o q) + (e r * o p - e p * o r)) / 2

theorem of_derivation_lem_93 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (p q r : Fin 4) :
    derivationDef_117 D δ (a p) (a q) (a r) =
      auxDef_13553 (fun i => δ (a i) / a i) (fun i => D (a i) / a i) p q r := rfl

theorem aux_lem_26902 {F : Type} [Field F] (a e o : Fin 4 → F)
    (hS : a 0 + a 1 + a 2 + a 3 = 0) (hO : a 0 * o 0 + a 1 * o 1 + a 2 * o 2 + a 3 * o 3 = 0) :
    let s := a 0 * e 0 + a 1 * e 1 + a 2 * e 2 + a 3 * e 3
    let T := auxDef_13553 e o
    a 0 * T 0 2 3 + a 1 * T 1 2 3 = s * (o 2 - o 3) / 2 ∧
    a 0 * T 1 0 3 + a 2 * T 1 2 3 = s * (o 3 - o 1) / 2 ∧
    a 2 * T 0 2 3 - a 1 * T 1 0 3 = s * (o 3 - o 0) / 2 ∧
    a 3 * T 0 2 3 - a 1 * T 1 2 0 = s * (o 0 - o 2) / 2 ∧
    a 3 * T 1 0 3 - a 2 * T 1 2 0 = s * (o 1 - o 0) / 2 := by
  intro s T
  simp only [s, T, auxDef_13553]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e 2 * o 3 - e 3 * o 2) / 2 * hS - (e 2 - e 3) / 2 * hO
  · linear_combination (e 3 * o 1 - e 1 * o 3) / 2 * hS - (e 3 - e 1) / 2 * hO
  · linear_combination (e 3 * o 0 - e 0 * o 3) / 2 * hS - (e 3 - e 0) / 2 * hO
  · linear_combination (e 0 * o 2 - e 2 * o 0) / 2 * hS - (e 0 - e 2) / 2 * hO
  · linear_combination (e 1 * o 0 - e 0 * o 1) / 2 * hS - (e 1 - e 0) / 2 * hO

theorem le_of_valuation_lem_393 {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0)
    {am b aux_sym_5356 aux_sym_2464 s c : F} {N Ω : Γ} (hN : N ≠ 0) (hm : w am = N) (hb : w b ≤ N)
    (hs : w s ≤ w 2 * N) (hc : w c ≤ Ω) (h : am * aux_sym_5356 = b * aux_sym_2464 + s * c / 2) :
    w aux_sym_5356 ≤ max (w aux_sym_2464) Ω := by
  have aux_sym_5848 : w 2 ≠ 0 := by simpa using h2
  have e1 : w (s * c / 2) ≤ N * Ω := by
    rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848)]
    calc w s * w c ≤ (w 2 * N) * Ω := by gcongr
      _ = N * Ω * w 2 := by rw [mul_assoc, mul_comm]
  have e2 : N * w aux_sym_5356 ≤ N * max (w aux_sym_2464) Ω := by
    rw [← hm, ← map_mul, h, hm]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (aux_le_lem_7926 hb).trans (aux_le_lem_682 (le_max_left _ _))
    · exact e1.trans (aux_le_lem_682 (le_max_right _ _))
  calc w aux_sym_5356 = N⁻¹ * (N * w aux_sym_5356) := by rw [inv_mul_cancel_left₀ hN]
    _ ≤ N⁻¹ * (N * max (w aux_sym_2464) Ω) := aux_le_lem_682 e2
    _ = max (w aux_sym_2464) Ω := by rw [inv_mul_cancel_left₀ hN]

theorem aux_le_lem_5600 {P N E Ω x y : Γ} (h_step_54887 : P * Ω ^ 7 / N ≤ E) (h : x ≤ max y Ω) :
    P * x ^ 7 / N ≤ max (P * y ^ 7 / N) E := by
  have hm : Monotone fun t : Γ => P * t ^ 7 / N := by
    intro a b hab
    simp only
    gcongr <;> simp
  calc P * x ^ 7 / N ≤ P * (max y Ω) ^ 7 / N := hm h
    _ = max (P * y ^ 7 / N) (P * Ω ^ 7 / N) := hm.map_max
    _ ≤ max (P * y ^ 7 / N) E := max_le_max le_rfl h_step_54887

theorem finset_eq_lem_103 {P N E Ω aux_sym_8124 : Γ} (j : Fin 4 → Γ) (h_step_54887 : P * Ω ^ 7 / N ≤ E)
    (h1 : ∀ k, j k ≤ max aux_sym_8124 Ω) (h2 : ∃ m, aux_sym_8124 ≤ max (j m) Ω) :
    max E (P * aux_sym_8124 ^ 7 / N) = max E (Finset.univ.sup fun k => P * j k ^ 7 / N) := by
  obtain ⟨m, hm⟩ := h2
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    refine (aux_le_lem_5600 h_step_54887 hm).trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => P * j k ^ 7 / N) (Finset.mem_univ m))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    refine (aux_le_lem_5600 h_step_54887 (h1 k)).trans (max_le (le_max_right _ _) (le_max_left _ _))

theorem aux_le_lem_6983 {a b c Ω : Γ} (h1 : a ≤ max b Ω) (h2 : b ≤ max c Ω) : a ≤ max c Ω :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem aux_sym_6394 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem prod_eq_of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_7353 D w δ (u ∘ σ) = w (∏ i, u i) * w (aux_sym_4775 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 7 /
      aux_sym_4 w u ^ 4 := by
  unfold aux_sym_7353
  rw [aux_sym_6394, map_mul, map_pow]
  simp only [Function.comp, Equiv.prod_comp σ u]

theorem ne_zero_of_valuation_lem_17 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (aux_sym_8036 : ∀ i, u i ≠ 0) : aux_sym_4 w u ≠ 0 := by
  have h : w (u 0) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  intro h0; rw [h0] at h
  exact (by simpa using aux_sym_8036 0 : w (u 0) ≠ 0) (le_antisymm h (by simp))

theorem le_of_valuation_lem_317 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem finset_prod_le_of_valuation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) :
    w (∏ i, u i) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2))) ^ 7 /
      aux_sym_4 w u ^ 4 ≤ aux_sym_2 D w u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2))
  rw [hc]
  obtain ⟨x, y⟩ := c
  simp only
  by_cases hxy : x = y
  · subst hxy
    simp [aux_sym_165, div_self (aux_sym_8036 x)]
  have hN := ne_zero_of_valuation_lem_17 w u aux_sym_8036
  have hpp : pp D w u x y ≤ aux_sym_2 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))
  refine le_trans ?_ hpp
  unfold pp
  have aux_sym_8200 : w (∏ i, u i) ≤ w (u x) * w (u y) * aux_sym_4 w u ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) u
        (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
      map_mul, map_mul, ← mul_assoc]
    refine aux_le_lem_682 ?_
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => le_of_valuation_lem_317 w u i
  have hN2 : aux_sym_4 w u ^ 2 ≠ 0 := pow_ne_zero _ hN
  rw [map_mul, map_mul, map_pow,
    div_le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN)) (zero_lt_iff.2 hN2)]
  calc w (∏ i, u i) * w (aux_sym_165 D (u x / u y)) ^ 7 * aux_sym_4 w u ^ 2
      ≤ w (u x) * w (u y) * aux_sym_4 w u ^ 2 * w (aux_sym_165 D (u x / u y)) ^ 7 * aux_sym_4 w u ^ 2 := by
        gcongr
    _ = w (u x) * w (u y) * w (aux_sym_165 D (u x / u y)) ^ 7 * aux_sym_4 w u ^ 4 := by
        rw [show aux_sym_4 w u ^ 4 = aux_sym_4 w u ^ 2 * aux_sym_4 w u ^ 2 by rw [← pow_add]]
        ac_rfl

theorem finset_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (i : Fin 3) (hm : w (aux_sym_7863 i u 2) = aux_sym_4 w u) :
    max (aux_sym_2 D w u) (aux_sym_7353 D w δ (aux_sym_648 (aux_sym_7863 i u))) =
      max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) := by
  have aux_sym_8036 := hu.ne
  have hN := ne_zero_of_valuation_lem_17 w u aux_sym_8036
  set Ω := Finset.univ.sup fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2)) with h_step_54887
  have aux_sym_4595 := finset_prod_le_of_valuation_lem_3 D w u aux_sym_8036
  rw [← h_step_54887] at aux_sym_4595
  have hS : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  set e : Fin 4 → F := fun i => δ (u i) / u i with he
  set o : Fin 4 → F := fun i => D (u i) / u i with ho
  have hO : u 0 * o 0 + u 1 * o 1 + u 2 * o 2 + u 3 * o 3 = 0 := by
    simp only [ho, mul_div_cancel₀ _ (aux_sym_8036 _)]; exact hDs
  have hs : w (u 0 * e 0 + u 1 * e 1 + u 2 * e 2 + u 3 * e 3) ≤ w 2 * aux_sym_4 w u := by
    simp only [he, mul_div_cancel₀ _ (aux_sym_8036 _)]
    exact le_of_valuation_lem_48 ha _ _ _ _ hS _ (le_of_valuation_lem_317 w u 0) (le_of_valuation_lem_317 w u 1)
      (le_of_valuation_lem_317 w u 2) (le_of_valuation_lem_317 w u 3)
  have hc := aux_lem_26902 u e o hS hO
  simp only at hc
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩ := hc
  have h_step_49880 : ∀ p q, w (o p - o q) ≤ Ω := fun p q => by
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2)))
      (Finset.mem_univ (p, q))
    rw [eq_of_derivation_lem_562 D (aux_sym_8036 p) (aux_sym_8036 q)] at this
    exact this
  have key : ∀ p q r, w (aux_sym_4775 D δ (u p / u r) (u q / u r)) ≤ max (w (auxDef_13553 e o p q r)) Ω ∧
      w (auxDef_13553 e o p q r) ≤ max (w (aux_sym_4775 D δ (u p / u r) (u q / u r))) Ω := by
    intro p q r
    have hb : w (aux_sym_4775 D δ (u p / u r) (u q / u r) - auxDef_13553 e o p q r) ≤ Ω :=
      (le_of_valuation_derivation_lem_87 D ha h2 (aux_sym_8036 p) (aux_sym_8036 q) (aux_sym_8036 r)).trans (max_le
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2)))
          (Finset.mem_univ (p, r)))
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2)))
          (Finset.mem_univ (q, r))))
    constructor
    · calc w (aux_sym_4775 D δ (u p / u r) (u q / u r))
          = w (auxDef_13553 e o p q r +
              (aux_sym_4775 D δ (u p / u r) (u q / u r) - auxDef_13553 e o p q r)) := by
            rw [add_sub_cancel]
        _ ≤ _ := (Valuation.map_add _ _ _).trans (max_le_max le_rfl hb)
    · calc w (auxDef_13553 e o p q r)
          = w (aux_sym_4775 D δ (u p / u r) (u q / u r) -
              (aux_sym_4775 D δ (u p / u r) (u q / u r) - auxDef_13553 e o p q r)) := by
            rw [sub_sub_cancel]
        _ ≤ _ := (Valuation.map_sub _ _ _).trans (max_le_max le_rfl hb)
  have hl : ∀ k, w (u k) ≤ aux_sym_4 w u := le_of_valuation_lem_317 w u
  have hln : ∀ k, w (-u k) ≤ aux_sym_4 w u := fun k => by rw [Valuation.map_neg]; exact hl k
  set j : Fin 4 → Γ := fun k => w (aux_sym_4775 D δ (u ((Equiv.swap 0 k) 1) / u ((Equiv.swap 0 k) 3))
    (u ((Equiv.swap 0 k) 2) / u ((Equiv.swap 0 k) 3))) with hj
  have hsup : (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k => w (∏ i, u i) * j k ^ 7 / aux_sym_4 w u ^ 4 := by
    congr 1; funext k; rw [prod_eq_of_valuation_derivation_lem_4]
  rw [hsup]
  have aux_sym_3336 : j 0 = w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) := by simp [hj]
  have aux_sym_7167 : j 1 = w (aux_sym_4775 D δ (u 0 / u 3) (u 2 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have aux_sym_4350 : j 2 = w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have aux_sym_725 : j 3 = w (aux_sym_4775 D δ (u 1 / u 0) (u 2 / u 0)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have aux_sym_9983 : auxDef_13553 e o 3 0 1 = -auxDef_13553 e o 1 0 3 := by
    unfold auxDef_13553; ring
  have aux_sym_7890 : auxDef_13553 e o 3 0 2 = auxDef_13553 e o 0 2 3 := by
    unfold auxDef_13553; ring
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · have hm' : w (u 2) = aux_sym_4 w u := by simpa [aux_sym_7863] using hm
    have hA : aux_sym_648 (aux_sym_7863 0 u) =
        u ∘ ⇑((Equiv.swap (0 : Fin 4) 2     * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
      funext x; fin_cases x <;> simp [aux_sym_648, aux_sym_7863, Equiv.swap_apply_of_ne_of_ne]
    have h_step_46070 : aux_sym_7353 D w δ (aux_sym_648 (aux_sym_7863 0 u)) =
        w (∏ i, u i) * w (aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / aux_sym_4 w u ^ 4 := by
      rw [hA, prod_eq_of_valuation_derivation_lem_4]; rfl
    rw [h_step_46070]
    have t0 := le_of_valuation_lem_393 (aux_sym_5356 := auxDef_13553  e o 1 2 3) (aux_sym_2464 := auxDef_13553 e o 1 0 3)
      h2 hN hm' (hln 0) hs (h_step_49880 3 1) (by linear_combination c2)
    have t1 := le_of_valuation_lem_393 (aux_sym_5356 := auxDef_13553  e o 0 2 3) (aux_sym_2464 := auxDef_13553 e o 1 0 3)
      h2 hN hm' (hl 1) hs (h_step_49880 3 0) (by linear_combination aux_sym_10146)
    have aux_sym_9222 := le_of_valuation_lem_393 (aux_sym_5356 := auxDef_13553 e o 1 2 0) (aux_sym_2464 := auxDef_13553 e o 1 0 3)
      h2 hN hm' (hl 3) hs (h_step_49880 0 1) (by linear_combination -aux_sym_4544)
    have aux_sym_5822 := key 3 0 1
    rw [aux_sym_9983, Valuation.map_neg] at aux_sym_5822
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [aux_sym_3336]; exact aux_le_lem_6983 (aux_le_lem_6983 (key 1 2 3).1 t0) aux_sym_5822.2
      · rw [aux_sym_7167]; exact aux_le_lem_6983 (aux_le_lem_6983 (key 0 2 3).1 t1) aux_sym_5822.2
      · rw [aux_sym_4350]; exact aux_le_lem_6983 (key 1 0 3).1 aux_sym_5822.2
      · rw [aux_sym_725]; exact aux_le_lem_6983 (aux_le_lem_6983 (key 1 2 0).1 aux_sym_9222) aux_sym_5822.2
    refine finset_eq_lem_103 j aux_sym_4595 (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    · rw [aux_sym_4350]; exact aux_le_lem_6983 aux_sym_5822.1 (key 1 0 3).2
  · have hm' : w (u 1) = aux_sym_4 w u := by simpa [aux_sym_7863] using hm
    have hA : aux_sym_648 (aux_sym_7863 1 u) = u ∘ ⇑((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3 *
        Equiv.swap (3 : Fin 4) 2 : Perm     (Fin 4))) := by
      funext x; fin_cases x <;> simp [aux_sym_648, aux_sym_7863, Equiv.swap_apply_of_ne_of_ne]
    have h_step_46070 : aux_sym_7353 D w δ (aux_sym_648 (aux_sym_7863 1 u)) =
        w (∏ i, u i) * w (aux_sym_4775 D δ (u 3 / u 2) (u 0 / u 2)) ^ 7 / aux_sym_4 w u ^ 4 := by
      rw [hA, prod_eq_of_valuation_derivation_lem_4]; rfl
    rw [h_step_46070]
    have t0 := le_of_valuation_lem_393 (aux_sym_5356 := auxDef_13553  e o 1 2 3) (aux_sym_2464 := auxDef_13553 e o 0 2 3)
      h2 hN hm' (hln 0) hs (h_step_49880 2 3) (by linear_combination c1)
    have t2 := le_of_valuation_lem_393 (aux_sym_5356 := auxDef_13553  e o 1 0 3) (aux_sym_2464 := auxDef_13553 e o 0 2 3)
      h2 hN hm' (hl 2) hs (h_step_49880 0 3) (by linear_combination -aux_sym_10146)
    have aux_sym_9222 := le_of_valuation_lem_393 (aux_sym_5356 := auxDef_13553 e o 1 2 0) (aux_sym_2464 := auxDef_13553 e o 0 2 3)
      h2 hN hm' (hl 3) hs (h_step_49880 2 0) (by linear_combination -aux_sym_10046)
    have aux_sym_5822 := key 3 0 2
    rw [aux_sym_7890] at aux_sym_5822
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (aux_sym_4775 D δ (u 3 / u 2) (u 0 / u 2))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [aux_sym_3336]; exact aux_le_lem_6983 (aux_le_lem_6983 (key 1 2 3).1 t0) aux_sym_5822.2
      · rw [aux_sym_7167]; exact aux_le_lem_6983 (key 0 2 3).1 aux_sym_5822.2
      · rw [aux_sym_4350]; exact aux_le_lem_6983 (aux_le_lem_6983 (key 1 0 3).1 t2) aux_sym_5822.2
      · rw [aux_sym_725]; exact aux_le_lem_6983 (aux_le_lem_6983 (key 1 2 0).1 aux_sym_9222) aux_sym_5822.2
    refine finset_eq_lem_103 j aux_sym_4595 (fun k => h1 k (by fin_cases k <;> simp)) ⟨1, ?_⟩
    rw [aux_sym_7167]; exact aux_le_lem_6983 aux_sym_5822.1 (key 0 2 3).2
  · have hm' : w (u 2) = aux_sym_4 w u := by simpa [aux_sym_7863, Equiv.swap_apply_of_ne_of_ne] using hm
    have hA : aux_sym_648 (aux_sym_7863 2 u) = u ∘ ⇑(Equiv.swap (0 : Fin 4) 2) := by
      funext x; fin_cases x <;> simp [aux_sym_648, aux_sym_7863, Equiv.swap_apply_of_ne_of_ne]
    have h_step_46070 : aux_sym_7353 D w δ (aux_sym_648 (aux_sym_7863 2 u)) =
        w (∏ i, u i) * w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / aux_sym_4 w u ^ 4 := by
      rw [hA, prod_eq_of_valuation_derivation_lem_4]; rfl
    rw [h_step_46070]
    have t0 := le_of_valuation_lem_393 (aux_sym_5356 := auxDef_13553  e o 1 2 3) (aux_sym_2464 := auxDef_13553 e o 1 0 3)
      h2 hN hm' (hln 0) hs (h_step_49880 3 1) (by linear_combination c2)
    have t1 := le_of_valuation_lem_393 (aux_sym_5356 := auxDef_13553  e o 0 2 3) (aux_sym_2464 := auxDef_13553 e o 1 0 3)
      h2 hN hm' (hl 1) hs (h_step_49880 3 0) (by linear_combination aux_sym_10146)
    have aux_sym_9222 := le_of_valuation_lem_393 (aux_sym_5356 := auxDef_13553 e o 1 2 0) (aux_sym_2464 := auxDef_13553 e o 1 0 3)
      h2 hN hm' (hl 3) hs (h_step_49880 0 1) (by linear_combination -aux_sym_4544)
    have aux_sym_5822 := key 1 0 3
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [aux_sym_3336]; exact aux_le_lem_6983 (aux_le_lem_6983 (key 1 2 3).1 t0) aux_sym_5822.2
      · rw [aux_sym_7167]; exact aux_le_lem_6983 (aux_le_lem_6983 (key 0 2 3).1 t1) aux_sym_5822.2
      · rw [aux_sym_4350]; exact le_max_left _ _
      · rw [aux_sym_725]; exact aux_le_lem_6983 (aux_le_lem_6983 (key 1 2 0).1 aux_sym_9222) aux_sym_5822.2
    refine finset_eq_lem_103 j aux_sym_4595 (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    rw [aux_sym_4350]; exact le_max_left _ _

theorem eq_of_valuation_derivation_lem_151 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (y * x * aux_sym_165 D (y / x) ^ 7) = w (x * y * aux_sym_165 D (x / y) ^ 7) := by
  rw [eq_of_derivation_lem_562 D hy hx, eq_of_derivation_lem_562 D hx hy,
    show aux_sym_165 D y - aux_sym_165 D x = -(aux_sym_165 D x - aux_sym_165 D y) by ring, mul_comm y x, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num]
  simp only [neg_one_mul, mul_neg, Valuation.map_neg]

theorem le_of_valuation_derivation_lem_124 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x0 x1 aux_sym_9368 aux_sym_9616 : F) (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : aux_sym_9368 ≠ 0) (h3 : aux_sym_9616 ≠ 0)
    (hs : x0 + x1 + aux_sym_9368 + aux_sym_9616 = 0) (hD : D x0 + D x1 + D aux_sym_9368 + D aux_sym_9616 = 0) (N : Γ) (hN : N ≠ 0)
    (hb : w (x0 + x1) = N) (l1 : w x1 ≤ N) (aux_sym_1247 : w aux_sym_9368 ≤ N) (aux_sym_2187 : w aux_sym_9616 ≤ N) :
    w (x0 * aux_sym_9368 * aux_sym_165 D (x0 / aux_sym_9368) ^ 7) ≤
      max (w (x0 * x1 * aux_sym_165 D (x0 / x1) ^ 7)) (w (aux_sym_9368 * aux_sym_9616 * aux_sym_165 D (aux_sym_9368 / aux_sym_9616) ^ 7)) := by
  rw [eq_of_derivation_lem_562 D h0 h2, eq_of_derivation_lem_562 D h0 h1, eq_of_derivation_lem_562 D h2 h3]
  have key : (x0 + x1) * (aux_sym_165 D x0 - aux_sym_165 D aux_sym_9368) =
      x1 * (aux_sym_165 D x0 - aux_sym_165 D x1) + aux_sym_9616 * (aux_sym_165 D aux_sym_9368 - aux_sym_165 D aux_sym_9616) := by
    unfold aux_sym_165
    have aux_sym_7858 : aux_sym_9616 = -(x0 + x1 + aux_sym_9368) := by linear_combination hs
    have aux_sym_1682 : D aux_sym_9616 = -(D x0 + D x1 + D aux_sym_9368) := by linear_combination hD
    rw [aux_sym_1682]
    field_simp
    rw [aux_sym_7858]
    ring
  set A := w x1 * w (aux_sym_165 D x0 - aux_sym_165 D x1)
  set B := w aux_sym_9616 * w (aux_sym_165 D aux_sym_9368 - aux_sym_165 D aux_sym_9616)
  have hk : N * w (aux_sym_165 D x0 - aux_sym_165 D aux_sym_9368) ≤ max A B := by
    rw [← hb, ← map_mul, key]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [map_mul, map_mul]
  have h_step_5530 : N ^ 7 * w (aux_sym_165 D x0 - aux_sym_165 D aux_sym_9368) ^ 7 ≤ max (A ^ 7) (B ^ 7) := by
    rw [← mul_pow, ← (pow_left_mono 7).map_max]
    exact pow_le_pow_left' hk 7
  have hA : w x0 * w aux_sym_9368 * A ^ 7 ≤ N ^ 7 * (w x0 * w x1 * w (aux_sym_165 D x0 - aux_sym_165 D x1) ^ 7) := by
    have : w aux_sym_9368 * w x1 ^ 6 ≤ N ^ 7 := by
      calc w aux_sym_9368 * w x1 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w aux_sym_9368 * A ^ 7 = (w aux_sym_9368 * w x1 ^ 6) * (w x0 * w x1 * w (aux_sym_165 D x0 - aux_sym_165 D x1) ^ 7) := by
          simp only [A, mul_pow]; rw [show w x1 ^ 7 = w x1 ^ 6 * w x1 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have hB : w x0 * w aux_sym_9368 * B ^ 7 ≤ N ^ 7 * (w aux_sym_9368 * w aux_sym_9616 * w (aux_sym_165 D aux_sym_9368 - aux_sym_165 D aux_sym_9616) ^ 7) := by
    have : w x0 * w aux_sym_9616 ^ 6 ≤ N ^ 7 := by
      have aux_sym_7933 : w x0 ≤ N := by
        have : x0 = (x0 + x1) - x1 := by ring
        rw [this]; exact Valuation.map_sub_le _ hb.le l1
      calc w x0 * w aux_sym_9616 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w aux_sym_9368 * B ^ 7 = (w x0 * w aux_sym_9616 ^ 6) * (w aux_sym_9368 * w aux_sym_9616 * w (aux_sym_165 D aux_sym_9368 - aux_sym_165 D aux_sym_9616) ^ 7) := by
          simp only [B, mul_pow]; rw [show w aux_sym_9616 ^ 7 = w aux_sym_9616 ^ 6 * w aux_sym_9616 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have aux_sym_8366 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  simp only [map_mul, map_pow]
  have main : N ^ 7 * (w x0 * w aux_sym_9368 * w (aux_sym_165 D x0 - aux_sym_165 D aux_sym_9368) ^ 7) ≤
      N ^ 7 * max (w x0 * w x1 * w (aux_sym_165 D x0 - aux_sym_165 D x1) ^ 7)
        (w aux_sym_9368 * w aux_sym_9616 * w (aux_sym_165 D aux_sym_9368 - aux_sym_165 D aux_sym_9616) ^ 7) := by
    calc N ^ 7 * (w x0 * w aux_sym_9368 * w (aux_sym_165 D x0 - aux_sym_165 D aux_sym_9368) ^ 7)
        = w x0 * w aux_sym_9368 * (N ^ 7 * w (aux_sym_165 D x0 - aux_sym_165 D aux_sym_9368) ^ 7) := by ac_rfl
      _ ≤ w x0 * w aux_sym_9368 * max (A ^ 7) (B ^ 7) := aux_le_lem_682 h_step_5530
      _ = max (w x0 * w aux_sym_9368 * A ^ 7) (w x0 * w aux_sym_9368 * B ^ 7) :=
          (show Monotone fun t : Γ => w x0 * w aux_sym_9368 * t from fun a b h => aux_le_lem_682 h).map_max
      _ ≤ _ := by
        rw [(show Monotone fun t : Γ => N ^ 7 * t from fun a b h => aux_le_lem_682 h).map_max]
        exact max_le_max hA hB
  calc _ = (N ^ 7)⁻¹ * (N ^ 7 * (w x0 * w aux_sym_9368 * w (aux_sym_165 D x0 - aux_sym_165 D aux_sym_9368) ^ 7)) := by
        rw [inv_mul_cancel_left₀ aux_sym_8366]
    _ ≤ (N ^ 7)⁻¹ * (N ^ 7 * max (w x0 * w x1 * w (aux_sym_165 D x0 - aux_sym_165 D x1) ^ 7)
          (w aux_sym_9368 * w aux_sym_9616 * w (aux_sym_165 D aux_sym_9368 - aux_sym_165 D aux_sym_9616) ^ 7)) := aux_le_lem_682 main
    _ = _ := by rw [inv_mul_cancel_left₀ aux_sym_8366]

theorem lt_of_valuation_derivation_lem_31 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (h : aux_sym_6 D w v < aux_sym_2 D w v) :
    w (v 0 + v 1) < aux_sym_4 w v := by
  by_contra hc
  rw [not_lt] at hc
  have aux_sym_8036 := aux_sym_6589.ne
  have hN := ne_zero_of_valuation_lem_17 w v aux_sym_8036
  have hb : w (v 0 + v 1) = aux_sym_4 w v :=
    le_antisymm (Valuation.map_add_le _ (le_of_valuation_lem_317 w v 0) (le_of_valuation_lem_317 w v 1)) hc
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := aux_sym_6589.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have hl := le_of_valuation_lem_317 w v
  set W : Fin 4 → Fin 4 → Γ := fun i j => w (v i * v j * aux_sym_165 D (v i / v j) ^ 7) with hW
  set M := max (W 0 1) (W 2 3) with hM
  have aux_sym_4960 : ∀ i j, W j i = W i j := fun i j => eq_of_valuation_derivation_lem_151 D w (aux_sym_8036 i) (aux_sym_8036 j)
  have hd : ∀ i, W i i ≤ M := fun i => by
    simp [W, div_self (aux_sym_8036 i), aux_sym_165]
  have h_step_39727 : W 0 1 ≤ M := le_max_left _ _
  have h_step_23490 : W 2 3 ≤ M := le_max_right _ _
  have h_step_3269 : W 0 2 ≤ M :=
    le_of_valuation_derivation_lem_124 D w _ _ _ _ (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 2) (aux_sym_8036 3) hS hDs _ hN hb
    (hl 1) (hl 2) (hl 3)
  have h_step_9971 : W 0 3 ≤ M := by
    have := le_of_valuation_derivation_lem_124 D w _ _ _ _ (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 3) (aux_sym_8036 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb (hl 1) (hl 3) (hl 2)
    rwa [show w (v 3 * v 2 * aux_sym_165 D (v 3 / v 2) ^ 7) = W 2 3 from aux_sym_4960 2 3] at this
  have hb' : w (v 1 + v 0) = aux_sym_4 w v := by rw [add_comm]; exact hb
  have h_step_50904 : W 1 2 ≤ M := by
    have := le_of_valuation_derivation_lem_124 D w _ _ _ _ (aux_sym_8036 1) (aux_sym_8036 0) (aux_sym_8036 2) (aux_sym_8036 3) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 2) (hl 3)
    rwa [show w (v 1 * v 0 * aux_sym_165 D (v 1 / v 0) ^ 7) = W 0 1 from aux_sym_4960 0 1] at this
  have h_step_12742 : W 1 3 ≤ M := by
    have := le_of_valuation_derivation_lem_124 D w _ _ _ _ (aux_sym_8036 1) (aux_sym_8036 0) (aux_sym_8036 3) (aux_sym_8036 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 3) (hl 2)
    rwa [show w (v 1 * v 0 * aux_sym_165 D (v 1 / v 0) ^ 7) = W 0 1 from aux_sym_4960 0 1,
      show w (v 3 * v 2 * aux_sym_165 D (v 3 / v 2) ^ 7) = W 2 3 from aux_sym_4960 2 3] at this
  have all : ∀ i j, W i j ≤ M := by
    intro i j
    have aux_sym_9493 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    obtain rfl | rfl | rfl | rfl := aux_sym_9493 i
    all_goals obtain rfl | rfl | rfl | rfl := aux_sym_9493 j
    exacts [hd 0, h_step_39727, h_step_3269, h_step_9971, (aux_sym_4960 0 1).symm ▸ h_step_39727, hd 1, h_step_50904, h_step_12742, (aux_sym_4960 0 2) ▸ h_step_3269,
      (aux_sym_4960 1 2) ▸ h_step_50904, hd 2, h_step_23490, (aux_sym_4960 0 3) ▸ h_step_9971, (aux_sym_4960 1 3) ▸ h_step_12742, (aux_sym_4960 2 3).symm ▸ h_step_23490, hd 3]
  have hep : aux_sym_2 D w v ≤ aux_sym_6 D w v := by
    unfold aux_sym_2
    refine Finset.sup_le fun c _ => ?_
    unfold aux_sym_6 pp
    have hmono : Monotone fun t : Γ => t / aux_sym_4 w v ^ 2 := fun a b h => by
      simp only; gcongr <;> simp
    rw [← hmono.map_max]
    exact hmono (all c.1 c.2)
  exact lt_irrefl _ (h.trans_le hep)

theorem aux_le_lem_10563 {N m x a c : Γ} (hN : N ≠ 0) (hmN : m ≤ N) (hx : x ≤ m)
    (hc : N * c ≤ x * a) : N * (N * N * c ^ 7) ≤ m * (x * N * a ^ 7) := by
  have e1 : N * (N * N * c ^ 7) = N ^ 3 * c ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e2 : (N * c) ^ 7 = N ^ 4 * (N ^ 3 * c ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_add]
  have aux_sym_7858 : (x * a) ^ 7 = x ^ 6 * (x * a ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
  have aux_sym_755 : N ^ 5 * m * (x * a ^ 7) = N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [show N ^ 5 = N ^ 4 * N from pow_succ _ _]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have aux_sym_10106 : x ^ 6 ≤ N ^ 5 * m := by
    refine (pow_le_pow_left' hx 6).trans ?_
    rw [pow_succ]
    exact aux_le_lem_7926 (pow_le_pow_left' hmN 5)
  have key : N ^ 4 * (N ^ 3 * c ^ 7) ≤ N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [← e2, ← aux_sym_755]
    exact (pow_le_pow_left' hc 7).trans (aux_sym_7858.le.trans (aux_le_lem_7926 aux_sym_10106))
  have aux_sym_9796 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  rw [e1]
  calc N ^ 3 * c ^ 7 = (N ^ 4)⁻¹ * (N ^ 4 * (N ^ 3 * c ^ 7)) := by rw [inv_mul_cancel_left₀ aux_sym_9796]
    _ ≤ (N ^ 4)⁻¹ * (N ^ 4 * (m * (x * N * a ^ 7))) := aux_le_lem_682      key
    _ = m * (x * N * a ^ 7) := by rw [inv_mul_cancel_left₀ aux_sym_9796]

theorem eq_of_valuation_derivation_lem_65 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v) (h2 : w (v 2) = aux_sym_4 w v)
    (h3 : w (v 3) = aux_sym_4 w v) (hep : aux_sym_2 D w v ≠ 0) (hz : ¬ aux_sym_6 D w v < aux_sym_2 D w v) : aux_sym_43 w v = 1 := by
  have aux_sym_8036 := aux_sym_6589.ne
  have hN := ne_zero_of_valuation_lem_17 w v aux_sym_8036
  set N := aux_sym_4 w v with h_step_50861
  have hl := le_of_valuation_lem_317 w v
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := aux_sym_6589.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have aux_sym_3145 : max (w (v 0)) (w (v 1)) = N := by
    by_contra hm
    set m := max (w (v 0)) (w (v 1)) with h_step_20199
    have h_step_52370 : m < N := lt_of_le_of_ne (max_le (hl 0) (hl 1)) hm
    have m0 : w (v 0) ≤ m := le_max_left _ _
    have m1 : w (v 1) ≤ m := le_max_right _ _
    set a := w (aux_sym_165 D (v 0) - aux_sym_165 D (v 3))
    set b := w (aux_sym_165 D (v 1) - aux_sym_165 D (v 3))
    set c := w (aux_sym_165 D (v 2) - aux_sym_165 D (v 3))
    have h_step_24976 : w (v 0 * v 1 * aux_sym_165 D (v 0 / v 1) ^ 7) ≤ w (v 0) * w (v 1) * max a b ^ 7 := by
      rw [eq_of_derivation_lem_562 D (aux_sym_8036 0) (aux_sym_8036 1), map_mul, map_mul, map_pow,
        show aux_sym_165 D (v 0) - aux_sym_165 D (v 1) = (aux_sym_165 D (v 0) - aux_sym_165 D (v 3)) - (aux_sym_165 D (v 1) - aux_sym_165 D (v 3)) by
          ring]
      gcongr
      exact Valuation.map_sub _ _ _
    have h_step_55230 : w (v 0 * v 3 * aux_sym_165 D (v 0 / v 3) ^ 7) = w (v 0) * N * a ^ 7 := by
      rw [eq_of_derivation_lem_562 D (aux_sym_8036 0) (aux_sym_8036 3), map_mul, map_mul, map_pow, h3]
    have h_step_23225 : w (v 1 * v 3 * aux_sym_165 D (v 1 / v 3) ^ 7) = w (v 1) * N * b ^ 7 := by
      rw [eq_of_derivation_lem_562 D (aux_sym_8036 1) (aux_sym_8036 3), map_mul, map_mul, map_pow, h3]
    have h_step_21076 : w (v 2 * v 3 * aux_sym_165 D (v 2 / v 3) ^ 7) = N * N * c ^ 7 := by
      rw [eq_of_derivation_lem_562 D (aux_sym_8036 2) (aux_sym_8036 3), map_mul, map_mul, map_pow, h2, h3]
    have aux_sym_5118 : v 2 * (aux_sym_165 D (v 2) - aux_sym_165 D (v 3)) =
        -(v 0 * (aux_sym_165 D (v 0) - aux_sym_165 D (v 3))) - v 1 * (aux_sym_165 D (v 1) - aux_sym_165 D (v 3)) := by
      unfold aux_sym_165
      have h_step_32283 : v 3 * (D (v 3) / v 3) = D (v 3) := mul_div_cancel₀ _ (aux_sym_8036 3)
      rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ (aux_sym_8036 2), mul_div_cancel₀ _ (aux_sym_8036 0),
        mul_div_cancel₀ _ (aux_sym_8036 1)]
      linear_combination hDs - (D (v 3) / v 3) * hS + h_step_32283
    have hc : N * c ≤ max (w (v 0) * a) (w (v 1) * b) := by
      rw [← h2, ← map_mul, aux_sym_5118]
      refine (Valuation.map_sub _ _ _).trans ?_
      rw [Valuation.map_neg, map_mul, map_mul]
    set X := max (w (v 0 * v 3 * aux_sym_165 D (v 0 / v 3) ^ 7)) (w (v 1 * v 3 * aux_sym_165 D (v 1 / v 3) ^ 7))
    have A : N * w (v 0 * v 1 * aux_sym_165 D (v 0 / v 1) ^ 7) ≤ m * X := by
      refine (aux_le_lem_682 h_step_24976).trans ?_
      rw [(pow_left_mono 7).map_max, (show Monotone fun t : Γ => w (v 0) * w (v 1) * t from
        fun x y h => aux_le_lem_682 h).map_max,
        (show Monotone fun t : Γ => N * t from fun x y h => aux_le_lem_682 h).map_max,
        (show Monotone fun t : Γ => m * t from fun x y h => aux_le_lem_682 h).map_max, h_step_55230, h_step_23225]
      refine max_le_max ?_ ?_
      · calc N * (w (v 0) * w (v 1) * a ^ 7) = w (v 1) * (w (v 0) * N * a ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 0) * N * a ^ 7) := aux_le_lem_7926 m1
      · calc N * (w (v 0) * w (v 1) * b ^ 7) = w (v 0) * (w (v 1) * N * b ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 1) * N * b ^ 7) := aux_le_lem_7926 m0
    have B : N * w (v 2 * v 3 * aux_sym_165 D (v 2 / v 3) ^ 7) ≤ m * X := by
      rw [h_step_21076]
      rcases le_max_iff.1 hc with h | h
      · refine (aux_le_lem_10563 hN h_step_52370.le m0 h).trans (aux_le_lem_682 ?_)
        rw [← h_step_55230]; exact le_max_left _ _
      · refine (aux_le_lem_10563 hN h_step_52370.le m1 h).trans (aux_le_lem_682 ?_)
        rw [← h_step_23225]; exact le_max_right _ _
    have hX : X ≤ aux_sym_2 D w v * N ^ 2 := by
      have h_step_54770 : pp D w v 0 3 ≤ aux_sym_2 D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (0, 3))
      have h_step_28134 : pp D w v 1 3 ≤ aux_sym_2 D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
      unfold pp at h_step_54770 h_step_28134
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN))] at h_step_54770 h_step_28134
      exact max_le h_step_54770 h_step_28134
    have hnn : N * (aux_sym_6 D w v * N ^ 2) ≤ m * (aux_sym_2 D w v * N ^ 2) := by
      unfold aux_sym_6 pp
      rw [show max (w (v 0 * v 1 * aux_sym_165 D (v 0 / v 1) ^ 7) / aux_sym_4 w v ^ 2)
          (w (v 2 * v 3 * aux_sym_165 D (v 2 / v 3) ^ 7) / aux_sym_4 w v ^ 2) * N ^ 2 =
          max (w (v 0 * v 1 * aux_sym_165 D (v 0 / v 1) ^ 7)) (w (v 2 * v 3 * aux_sym_165 D (v 2 / v 3) ^ 7)) by
        rw [(show Monotone fun t : Γ => t * N ^ 2 from fun x y h => aux_le_lem_7926 h).map_max,
          div_mul_cancel₀ _ (pow_ne_zero _ hN), div_mul_cancel₀ _ (pow_ne_zero _ hN)]]
      rw [(show Monotone fun t : Γ => N * t from fun x y h => aux_le_lem_682 h).map_max]
      exact (max_le A B).trans (aux_le_lem_682 hX)
    have hle : aux_sym_2 D w v ≤ aux_sym_6 D w v := not_lt.1 hz
    have aux_sym_2947 : aux_sym_2 D w v * N ^ 2 ≠ 0 := mul_ne_zero hep (pow_ne_zero _ hN)
    have : N * (aux_sym_2 D w v * N ^ 2) ≤ m * (aux_sym_2 D w v * N ^ 2) :=
      (aux_le_lem_682 (aux_le_lem_7926 hle)).trans hnn
    have h_step_10881 : N ≤ m := by
      calc N = N * (aux_sym_2 D w v * N ^ 2) * (aux_sym_2 D w v * N ^ 2)⁻¹ := by rw [mul_inv_cancel_right₀ aux_sym_2947]
        _ ≤ m * (aux_sym_2 D w v * N ^ 2) * (aux_sym_2 D w v * N ^ 2)⁻¹ := aux_le_lem_7926 this
        _ = m := by rw [mul_inv_cancel_right₀ aux_sym_2947]
    exact absurd h_step_52370 (not_lt.2 h_step_10881)
  unfold aux_sym_43
  rw [aux_sym_3145, h2, h3, max_self, min_self, div_self hN]

theorem of_derivation_lem_267 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_valuation_derivation_lem_255 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [aux_sym_6394]; rfl
  unfold aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem aux_eq_lem_11610 {F : Type} (x : Fin 4 → F) :
    aux_sym_648 x = x ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
  funext j; fin_cases j <;> simp [aux_sym_648, Equiv.swap_apply_of_ne_of_ne]

theorem ne_zero_of_valuation_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) : aux_sym_2 D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.aux_sym_8187
  have aux_sym_8036 := hu.ne
  have hp : pp D w u i j ≠ 0 := by
    unfold pp
    have hom : aux_sym_165 D (u i / u j) ≠ 0 := by
      unfold aux_sym_165; exact div_ne_zero h (div_ne_zero (aux_sym_8036 i) (aux_sym_8036 j))
    have : w (u i * u j * aux_sym_165 D (u i / u j) ^ 7) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (aux_sym_8036 i) (aux_sym_8036 j)) (pow_ne_zero 7 hom)
    exact div_ne_zero this (pow_ne_zero _ (ne_zero_of_valuation_lem_17 w u aux_sym_8036))
  have hle : pp D w u i j ≤ aux_sym_2 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h0; rw [h0] at hle; exact hp (le_antisymm hle (by simp))

theorem eq_of_valuation_lem_132 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ k, w (v k) = aux_sym_4 w v := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => w (v i)
  exact ⟨k, hk.symm⟩

theorem eq_of_valuation_lem_143 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x = N) (hy : w y ≤ N) (hs : w (x + y) < N) : w y = N := by
  by_contra h
  have hlt : w y < w x := hx ▸ lt_of_le_of_ne hy h
  rw [add_comm, Valuation.map_add_eq_of_lt_right w hlt, hx] at hs
  exact lt_irrefl _ hs

theorem aux_eq_lem_4377 (a : Γ) : auxDef_3488 (auxDef_3488 a) = auxDef_3488 a := by
  by_cases ha : a = 0
  · simp [ha, aux_eq_zero_lem_1918]
  rw [aux_eq_lem_407 ha, aux_eq_lem_407 (aux_ne_zero_lem_952 _), aux_eq_lem_12619]

theorem aux_lem_4738 (E X B A : Γ) (hBA : B / A ≤ 1) :
    max (max ((E * E) ^ 7) (((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7))
      (max ((1 * E) ^ 6 * X ^ 8) (X ^ 14)) =
      max E X ^ 14 := by
  have hm : max E X ^ 14 = max (E ^ 14) (X ^ 14) := (pow_left_mono 14).map_max
  have e1 : (E * E) ^ 7 = E ^ 14 := by rw [← pow_two, ← pow_mul]
  have t1 : ((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7 ≤ E ^ 14 := by
    rw [one_pow, div_one, show E ^ 14 = (E ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    calc (B / A) ^ 7 * E ^ 2 ≤ 1 * E ^ 2 := aux_le_lem_7926 (pow_le_one' hBA 7)
      _ = E ^ 2 := one_mul _
  have t2 : (1 * E) ^ 6 * X ^ 8 ≤ max E X ^ 14 := by
    rw [one_mul, show max E X ^ 14 = max E X ^ 6 * max E X ^ 8 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 6) (pow_le_pow_left' (le_max_right _ _) 8)
  rw [e1]
  apply le_antisymm
  · rw [hm] at t2 ⊢
    exact max_le (max_le (le_max_left _ _) (t1.trans (le_max_left _ _)))
      (max_le t2 (le_max_right _ _))
  · rw [hm]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

theorem eq_of_derivation_lem_412 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : aux_sym_6 D (S.w d) (aux_sym_7863 i u) < aux_sym_2 D (S.w d) u) (h0 : ¬ auxDef_5698 D S.aux_sym_6643 u) (hN : ¬ aux_sym_7087 D (S.w d) (aux_sym_7863 i u))
    (hd : S.w d (aux_sym_7863 i u 0) ≠ aux_sym_4 (S.w d) (aux_sym_7863 i u)) :
    aux_sym_6360 (aux_sym_5278 D (S.w d) (S.δ d) (aux_sym_7863 i u)) = aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u) := by
  set v := aux_sym_7863 i u with h_step_46596
  have hσ : v = u ∘ ⇑(Equiv.swap (1 : Fin 4) i.succ) := rfl
  have aux_sym_4750 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D v := of_derivation_lem_267 hu _
  have h_step_15702 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have h_step_40688 := eq_of_derivation_lem_548 S d
  have hw0 := eq_of_derivation_lem_245 S
  have h_step_50639 : ∀ w : Valuation F Γ, aux_sym_2 D w v = aux_sym_2 D w u := fun w => by
    rw [hσ, eq_of_valuation_derivation_lem_255]
  have h_step_3512 : ∀ w : Valuation F Γ, aux_sym_4 w v = aux_sym_4 w u := fun w => by
    rw [hσ, aux_sym_6394]
  have hE : aux_sym_2 D S.aux_sym_6643 u ≠ 0 := ne_zero_of_valuation_derivation_lem_28 D S.aux_sym_6643 u hu
  have hjs : aux_sym_6248 D (S.w d) (S.δ d) v = aux_sym_7353 D (S.w d) (S.δ d) (aux_sym_648 v) := by
    unfold aux_sym_6248; simp only [hN, hd, ite_false]
  have h_step_18726 : ¬ aux_sym_6 D S.aux_sym_6643 v < aux_sym_2 D S.aux_sym_6643 v := by
    rw [h_step_50639]; exact fun h => h0 ⟨i, h⟩
  have h_step_43703 : aux_sym_6 D (S.w d) v < aux_sym_2 D (S.w d) v := by rw [h_step_50639]; exact hi
  have h_step_18214 : aux_sym_6 D S.aux_sym_6643 v ≤ aux_sym_2 D S.aux_sym_6643 v := by
    rw [← eq_of_valuation_derivation_lem_337 D h_step_40688, ← eq_of_valuation_derivation_lem_51 D h_step_40688]
    exact aux_mono_lem_53 h_step_43703.le
  have h_step_55487 : aux_sym_6 D S.aux_sym_6643 v = aux_sym_2 D S.aux_sym_6643 v := le_antisymm h_step_18214 (not_lt.1 h_step_18726)
  have hb := lt_of_valuation_derivation_lem_31 D (S.w d) v aux_sym_4750 h_step_43703
  have hl := le_of_valuation_lem_317 (S.w d) v
  have aux_sym_10642 : S.w d (v 0) < aux_sym_4 (S.w d) v := lt_of_le_of_ne (hl 0) hd
  have hv1 : S.w d (v 1) < aux_sym_4 (S.w d) v := by
    rw [show v 1 = (v 0 + v 1) - v 0 by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb aux_sym_10642)
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := aux_sym_4750.eq; rwa [Fin.sum_univ_four] at this
  have h23 : S.w d (v 2 + v 3) < aux_sym_4 (S.w d) v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hS, Valuation.map_neg]; exact hb
  have h_step_21273 : S.w d (v 2) = aux_sym_4 (S.w d) v ∧ S.w d (v 3) = aux_sym_4 (S.w d) v := by
    obtain ⟨k, hk⟩ := eq_of_valuation_lem_132 (S.w d) v
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    · exact absurd hk (ne_of_lt aux_sym_10642)
    · exact absurd hk (ne_of_lt hv1)
    · exact ⟨hk, eq_of_valuation_lem_143 _ hk (hl 3) h23⟩
    · exact ⟨eq_of_valuation_lem_143 _ hk (hl 2) (by rwa [add_comm] at h23), hk⟩
  have aux_sym_3543 : S.aux_sym_6643 (v 2) = aux_sym_4 S.aux_sym_6643 v := by rw [← h_step_40688, h_step_21273.1, eq_of_valuation_lem_320 h_step_40688]
  have h_step_38136 : S.aux_sym_6643 (v 3) = aux_sym_4 S.aux_sym_6643 v := by rw [← h_step_40688, h_step_21273.2, eq_of_valuation_lem_320 h_step_40688]
  have aux_sym_9897 : aux_sym_43 S.aux_sym_6643 v = 1 :=
    eq_of_valuation_derivation_lem_65 D S.aux_sym_6643 v aux_sym_4750 aux_sym_3543 h_step_38136 (by rw [h_step_50639]; exact hE) h_step_18726
  have hBA : S.aux_sym_6643 (v 0 + v 1) / aux_sym_4 S.aux_sym_6643 v ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (ne_zero_of_valuation_lem_17 _ v aux_sym_4750.ne)), one_mul]
    exact Valuation.map_add_le _ (le_of_valuation_lem_317 _ v 0) (le_of_valuation_lem_317 _ v 1)
  have aux_sym_5944 : auxDef_3488 (aux_sym_5278 D (S.w d) (S.δ d) v) =
      max (aux_sym_2 D S.aux_sym_6643 u) (auxDef_3488 (aux_sym_7353 D (S.w d) (S.δ d) (aux_sym_648 v))) ^ 14 := by
    rw [eq_of_valuation_derivation_lem_204 D h_step_40688, hjs, aux_sym_9897, h_step_55487, h_step_50639 S.aux_sym_6643]
    exact aux_lem_4738 _ _ _ _ hBA
  have h_step_30052 : ∀ w : Valuation F Γ, aux_sym_2 D w (aux_sym_648 v) = aux_sym_2 D w u := fun w => by
    rw [aux_eq_lem_11610, eq_of_valuation_derivation_lem_255, h_step_50639]
  have hC := eq_of_derivation_lem_516 K F D S d (aux_sym_648 v)
  rw [h_step_30052, h_step_30052] at hC
  have h_step_53187 : max (aux_sym_2 D S.aux_sym_6643 u) (auxDef_3488 (aux_sym_7353 D (S.w d) (S.δ d) (aux_sym_648 v))) =
      max (aux_sym_2 D S.aux_sym_6643 u) (aux_sym_7353 D S.aux_sym_6643 S.δ0 (aux_sym_648 v)) := by
    have l : auxDef_3488 (max (aux_sym_2 D (S.w d) u) (aux_sym_7353 D (S.w d) (S.δ d) (aux_sym_648 v))) =
        max (aux_sym_2 D S.aux_sym_6643 u) (auxDef_3488 (aux_sym_7353 D (S.w d) (S.δ d) (aux_sym_648 v))) := by
      rw [aux_eq_lem_7412, eq_of_valuation_derivation_lem_51 D h_step_40688]
    have r : auxDef_3488 (max (aux_sym_2 D S.aux_sym_6643 u) (aux_sym_7353 D S.aux_sym_6643 S.δ0 (aux_sym_648 v))) =
        max (aux_sym_2 D S.aux_sym_6643 u) (aux_sym_7353 D S.aux_sym_6643 S.δ0 (aux_sym_648 v)) := by
      rw [aux_eq_lem_7412, eq_of_valuation_derivation_lem_51 D hw0, eq_of_valuation_derivation_lem_84 D hw0]
    rw [← l, ← r]
    refine aux_eq_lem_7323 ?_ ?_ hC
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (ne_zero_of_valuation_derivation_lem_28 D _ u hu)) (le_max_left _ _))
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hE) (le_max_left _ _))
  have aux_sym_3668 : S.aux_sym_6643 (aux_sym_7863 i u 2) = aux_sym_4 S.aux_sym_6643 u := by rw [← h_step_3512]; exact aux_sym_3543
  have aux_sym_5952 := finset_of_valuation_derivation_lem D S.aux_sym_1668 h_step_15702 u hu i aux_sym_3668
  have h_step_10213 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u =
      max (aux_sym_2 D S.aux_sym_6643 u) (Finset.univ.sup fun k => aux_sym_7353 D S.aux_sym_6643 S.δ0 (u ∘ Equiv.swap 0 k)) ^ 14 := by
    unfold aux_sym_5734; simp only [h0, dif_neg, not_false_eq_true]
  rw [← aux_eq_lem_8076 (aux_sym_5278 D (S.w d) (S.δ d) v), aux_sym_5944, h_step_53187, h_step_46596, aux_sym_5952, h_step_10213]

theorem aux_lem_9629 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem aux_sym_7268 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem eq_of_valuation_derivation_lem_301 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [aux_sym_7268]; rfl
  unfold aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

end ValuationDerivationNs9

theorem AuxNs979 : auxDef_6589 := by
  intro hA hS K F _ _ _ _ _ D u hu S q0 q hB aux_sym_2439 hq d
  obtain ⟨h_step_38452, h_step_41701, hnn⟩ := ValuationDerivationNs9.of_derivation_lem_270 K F D S d
  have hSd := hS K F D u hu (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) (hq d)
  have hS0 := hS K F D u hu S.aux_sym_6643 S.δ0 q0 h_step_41701 S.aux_sym_1668 aux_sym_2439
  by_cases h_step_1054 : auxDef_5698 D S.aux_sym_6643 u
  · obtain ⟨i, hi⟩ := h_step_1054
    have aux_sym_4750 := ValuationDerivationNs9.aux_lem_9629 hu (Equiv.swap 1 i.succ)
    have h_step_18726 : aux_sym_6 D S.aux_sym_6643 (aux_sym_7863 i u) < aux_sym_2 D S.aux_sym_6643 (aux_sym_7863 i u) := by
      rw [show aux_sym_7863 i u = u ∘ Equiv.swap 1 i.succ from rfl, ValuationDerivationNs9.eq_of_valuation_derivation_lem_301]; exact hi
    have h_step_43703 := hnn _ h_step_18726
    have h_step_29834 : aux_sym_5734 D (S.w d) (S.δ d) u = aux_sym_5278 D (S.w d) (S.δ d) (aux_sym_7863 i u) := by
      rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ aux_sym_4750 (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) (hq d)).2.2 h_step_43703
    have h_step_12408 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_5278 D S.aux_sym_6643 S.δ0 (aux_sym_7863 i u) := by
      rw [← hS0.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ aux_sym_4750 S.aux_sym_6643 S.δ0 q0 h_step_41701 S.aux_sym_1668 aux_sym_2439).2.2 h_step_18726
    rw [h_step_29834, h_step_12408]
    by_cases aux_sym_6804 : aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i u)
    · exact ValuationDerivationNs9.eq_of_derivation_lem_615 hA hS K F D _ aux_sym_4750 S q0 q hB aux_sym_2439 hq d h_step_18726 h_step_43703 aux_sym_6804
    by_cases h_step_3918 : aux_sym_7087 D (S.w d) (aux_sym_7863 i u)
    · exact ValuationDerivationNs9.eq_of_derivation_lem_120 hA hS K F D _ aux_sym_4750 S q0 q hB aux_sym_2439 hq d h_step_18726 h_step_43703 h_step_3918 aux_sym_6804
    by_cases hd : S.w d (aux_sym_7863 i u 0) = aux_sym_4 (S.w d) (aux_sym_7863 i u)
    · exact ValuationDerivationNs9.eq_of_derivation_lem_182 hA hS K F D _ aux_sym_4750 S q0 q hB aux_sym_2439 hq d h_step_18726 h_step_43703 h_step_3918 hd
    by_cases h0 : S.aux_sym_6643 (aux_sym_7863 i u 0) = aux_sym_4 S.aux_sym_6643 (aux_sym_7863 i u)
    · exact ValuationDerivationNs9.eq_of_derivation_lem_134 hA hS K F D _ aux_sym_4750 S q0 q hB aux_sym_2439 hq d h_step_18726 h_step_43703 h_step_3918 h0 hd
    · exact ValuationDerivationNs9.eq_of_derivation_lem_43 hA hS K F D _ aux_sym_4750 S q0 q hB aux_sym_2439 hq d h_step_18726 h_step_43703 h_step_3918 h0
  · by_cases h_step_38057 : auxDef_5698 D (S.w d) u
    · obtain ⟨i, hi⟩ := h_step_38057
      have aux_sym_4750 := ValuationDerivationNs9.aux_lem_9629 hu (Equiv.swap 1 i.succ)
      have h_step_43703 : aux_sym_6 D (S.w d) (aux_sym_7863 i u) < aux_sym_2 D (S.w d) (aux_sym_7863 i u) := by
        rw [show aux_sym_7863 i u = u ∘ Equiv.swap 1 i.succ from rfl, ValuationDerivationNs9.eq_of_valuation_derivation_lem_301]; exact hi
      have h_step_29834 : aux_sym_5734 D (S.w d) (S.δ d) u = aux_sym_5278 D (S.w d) (S.δ d) (aux_sym_7863 i u) := by
        rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
        exact (hS K F D _ aux_sym_4750 (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) (hq d)).2.2 h_step_43703
      rw [h_step_29834]
      by_cases hN : aux_sym_7087 D (S.w d) (aux_sym_7863 i u)
      · exact ValuationDerivationNs9.AuxNs4338 hA hS K F D u hu S q0 q hB aux_sym_2439 hq d i hi h_step_1054 hN
      by_cases hd : S.w d (aux_sym_7863 i u 0) = aux_sym_4 (S.w d) (aux_sym_7863 i u)
      · exact ValuationDerivationNs9.eq_of_derivation_lem_467 hA hS K F D u hu S q0 q hB aux_sym_2439 hq d i hi h_step_1054 hN hd
      · exact ValuationDerivationNs9.eq_of_derivation_lem_412 hA hS K F D u hu S q0 q hB aux_sym_2439 hq d i hi h_step_1054 hN hd
    · exact ValuationDerivationNs9.eq_of_derivation_lem_797 hA hS K F D u hu S q0 q hB aux_sym_2439 hq d h_step_38057

end aux_sym_5167.aux_sym_6426
