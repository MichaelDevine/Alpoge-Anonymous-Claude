import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace ValuationDerivationNs11

theorem le_of_valuation_lem_394 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x y : F) :
    aux_sym_344 w u (x + y) ≤ max (aux_sym_344 w u x) (aux_sym_344 w u y) := by
  have key : ∀ a b : F, w a ≤ w b → aux_sym_344 w u a ≤ aux_sym_344 w u b := by
    intro a b h
    simp only [aux_sym_344, map_pow, map_div₀, map_mul]
    gcongr
    all_goals exact zero_le
  rcases le_total (w x) (w y) with h | h
  · exact (key _ _ ((w.map_add x y).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add x y).trans (max_le le_rfl h))).trans (le_max_left _ _)

def auxDef_2165 : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply ofLex.injective
    ext <;> simp

theorem aux_eq_lem_4982 (x : ℝ ×ₗ ℤ) : auxDef_2165 x = toLex ((ofLex x).1, 0) := rfl

def auxDef_11202 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative auxDef_2165)

theorem aux_mono_lem_5 : Monotone auxDef_11202 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      rw [auxDef_11202, WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_le_coe]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := h
      show auxDef_2165 (Multiplicative.toAdd a) ≤ auxDef_2165 (Multiplicative.toAdd b)
      rw [Prod.Lex.le_iff] at h' ⊢
      simp only [aux_eq_lem_4982, ofLex_toLex]
      rcases h' with h' | ⟨h', -⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h', le_rfl⟩

theorem aux_eq_lem_10774 (x y : Γ) (h0 : x = 0 ↔ y = 0) (hl : aux_sym_6360 x = aux_sym_6360 y) (ho : aux_sym_9748 y = 0) :
    auxDef_11202 x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [map_zero]; exact (h0.mp rfl).symm
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (by simp)
    | coe b =>
      rw [auxDef_11202, WithZero.map'_coe, WithZero.coe_inj]
      simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
        neg_eq_zero] at hl ho
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      show ofLex (auxDef_2165 (Multiplicative.toAdd a)) = ofLex (Multiplicative.toAdd b)
      rw [aux_eq_lem_4982, ofLex_toLex]
      ext
      · exact hl
      · exact ho.symm

theorem eq_of_derivation_lem_181 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) : auxDef_11202 (S.w d g) = S.aux_sym_6643 g :=
  aux_eq_lem_10774 _ _ (by simp) (S.size d g) (S.aux_sym_4058 g)

theorem of_derivation_lem_269 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) : aux_sym_7087 D S.aux_sym_6643 v → aux_sym_7087 D (S.w d) v := by
  have aux_sym_6589 : ∀ g, auxDef_11202 (S.w d g) = S.aux_sym_6643 g := eq_of_derivation_lem_181 S d
  have hm : Monotone auxDef_11202 := aux_mono_lem_5
  have hA : auxDef_11202 (aux_sym_4 (S.w d) v) = aux_sym_4 S.aux_sym_6643 v := by
    unfold aux_sym_4
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, aux_sym_6589]
  have hp : ∀ i j, auxDef_11202 (aux_sym_5167.aux_sym_6426.pp D (S.w d) v i j) =
      aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 v i j := by
    intro i j
    simp only [aux_sym_5167.aux_sym_6426.pp, map_div₀, map_pow, aux_sym_6589, hA]
  have he : auxDef_11202 (aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) v) = aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 v := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, hp]
  have hn : auxDef_11202 (aux_sym_5167.aux_sym_6426.aux_sym_6 D (S.w d) v) = aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 v := by
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_6, hm.map_max, hp]
  have lt : ∀ a b : Γ, auxDef_11202 a < auxDef_11202 b → a < b :=
    fun a b h => lt_of_not_ge fun h' => h.not_ge (hm h')
  rintro ⟨h1, h2, h3⟩
  refine ⟨lt _ _ ?_, lt _ _ ?_, lt _ _ ?_⟩
  · rw [hn, he]; exact h1
  · rw [aux_sym_6589, aux_sym_6589]; exact h2
  · rw [aux_sym_6589, aux_sym_6589]; exact h3

theorem aux_eq_lem_7789 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = (x : Γ) ∧ aux_sym_6360 γ = (ofLex (Multiplicative.toAdd x)).1 ∧
      aux_sym_9748 γ = -(ofLex (Multiplicative.toAdd x)).2 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  refine ⟨x, rfl, ?_, ?_⟩
  · simp [aux_sym_6360, WithZero.coe_ne_zero]
  · simp [aux_sym_9748, WithZero.coe_ne_zero]

theorem aux_le_lem_7722 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : γ ≤ δ) : aux_sym_6360 γ ≤ aux_sym_6360 δ := by
  obtain ⟨x, rfl, hx, -⟩ := aux_eq_lem_7789 γ hγ
  obtain ⟨y, rfl, hy, -⟩ := aux_eq_lem_7789 δ hδ
  rw [hx, hy]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp h
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := Multiplicative.toAdd_le.mpr h1
  rcases Prod.Lex.le_iff.mp h2 with h3 | ⟨h3, -⟩
  · exact h3.le
  · exact h3.le

theorem aux_le_lem_9624 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : aux_sym_6360 γ ≤ aux_sym_6360 δ)
    (h_step_48187 : aux_sym_9748 γ = 0) (h_step_13172 : aux_sym_9748 δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl, hx, hxo⟩ := aux_eq_lem_7789 γ hγ
  obtain ⟨y, rfl, hy, hyo⟩ := aux_eq_lem_7789 δ hδ
  rw [hx, hy] at h
  rw [hxo] at h_step_48187
  rw [hyo] at h_step_13172
  apply WithZero.coe_le_coe.mpr
  apply Multiplicative.toAdd_le.mp
  apply Prod.Lex.le_iff.mpr
  rcases h.lt_or_eq with h3 | h3
  · exact Or.inl h3
  · exact Or.inr ⟨h3, by omega⟩

theorem eq_of_derivation_lem_333 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (i : Fin 4) : S.w d (v i) = aux_sym_4 (S.w d) v → S.aux_sym_6643 (v i) = aux_sym_4 S.aux_sym_6643 v := by
  intro h
  apply le_antisymm
  · exact Finset.le_sup (f := fun j => S.aux_sym_6643 (v j)) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro j _
    have hj : S.w d (v j) ≤ aux_sym_4 (S.w d) v :=
      Finset.le_sup (f := fun j => S.w d (v j)) (Finset.mem_univ j)
    rw [← h] at hj
    by_cases h_step_20349 : v j = 0
    · simp [h_step_20349]
    have h_step_41242 : v i ≠ 0 := by
      intro h0
      apply h_step_20349
      rw [h0, map_zero] at hj
      exact (S.w d).zero_iff.mp (le_antisymm hj zero_le)
    have hdj : S.w d (v j) ≠ 0 := (S.w d).ne_zero_iff.mpr h_step_20349
    have hdi : S.w d (v i) ≠ 0 := (S.w d).ne_zero_iff.mpr h_step_41242
    have hl := aux_le_lem_7722 hdj hdi hj
    rw [S.size, S.size] at hl
    exact aux_le_lem_9624 ((S.aux_sym_6643).ne_zero_iff.mpr h_step_20349) ((S.aux_sym_6643).ne_zero_iff.mpr h_step_41242) hl
      (S.aux_sym_4058 _) (S.aux_sym_4058 _)

theorem eq_of_valuation_lem_282 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : aux_sym_4 w (u ∘ τ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem eq_of_valuation_derivation_lem_315 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, eq_of_valuation_lem_282, Function.comp]

theorem eq_of_valuation_derivation_lem_42 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ τ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_315]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [eq_of_valuation_derivation_lem_315] using this

theorem eq_of_derivation_lem_608 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : aux_sym_165 D x⁻¹ = -aux_sym_165 D x := by
  by_cases hx : x = 0
  · simp [aux_sym_165, hx]
  · simp only [aux_sym_165, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem eq_of_valuation_derivation_lem_111 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], eq_of_derivation_lem_608,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem aux_sym_8348 (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem of_valuation_derivation_lem_29 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    auxDef_5698 D w (u ∘ τ) → auxDef_5698 D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with h_step_44124
  have hρ : aux_sym_7863 i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [aux_sym_7863, ρ]
  have h_step_22640 : ρ 0 = 0 := by
    simp only [h_step_44124, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have aux_sym_8036 : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := h_step_22640 ▸ aux_sym_8036 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, eq_of_valuation_derivation_lem_42] at hi
  have e1 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_6, eq_of_valuation_derivation_lem_315, h_step_22640]
  have e2 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : aux_sym_7863 j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_6, eq_of_valuation_derivation_lem_315, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have aux_sym_7858 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 j u) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases aux_sym_8348 (ρ 1) (ρ 2) (ρ 3) h1 (h_step_22640 ▸ aux_sym_8036 2 0 (by decide))
      (h_step_22640 ▸ aux_sym_8036 3 0 (by decide)) (aux_sym_8036 1 2 (by decide)) (aux_sym_8036 1 3 (by decide))
      (aux_sym_8036 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, eq_of_valuation_derivation_lem_111 D w u (swap 1 (ρ 1) 3)]
  rw [aux_sym_7858]
  exact hi

theorem le_of_valuation_derivation_lem_183 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (aux_sym_4775 D δ (-x) (-y)) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have aux_sym_6035 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, aux_sym_6035, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with aux_sym_5187
  have key : aux_sym_4775 D δ (-x) (-y) = aux_sym_4775 D δ x y + ((e2 / y) * aux_sym_165 D x - (e1 / x) * aux_sym_165 D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [aux_sym_5187]; ring
    simp only [aux_sym_4775, symbol, aux_sym_165, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (aux_sym_165 D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (aux_sym_165 D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem le_of_derivation_lem_142 (hA : aux_sym_9507) (hS : auxDef_180) (hN : auxDef_8159) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ aux_sym_7087 D (S.w d) (aux_sym_7863 i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = aux_sym_4 (S.w d) (u ∘ σ))
    (h_step_48525 : (∀ i, ¬ aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i (u ∘ σ)))) (h2' : S.aux_sym_6643 ((u ∘ σ) 0) = aux_sym_4 S.aux_sym_6643 (u ∘ σ))
    (hz : ¬ auxDef_5698 D S.aux_sym_6643 u) :
    aux_sym_344 S.aux_sym_6643 u ((aux_sym_260 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (aux_sym_260 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have h_step_2653 := hS K F D u hu S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439
  have h_step_34140 : aux_sym_4 S.aux_sym_6643 (u ∘ σ) = aux_sym_4 S.aux_sym_6643 u := eq_of_valuation_lem_282 _ _ _
  have aux_sym_6080 : ¬ auxDef_5698 D S.aux_sym_6643 (u ∘ σ) := fun h => hz (of_valuation_derivation_lem_29 D S.aux_sym_6643 u σ hσ h)
  have h_step_10213 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D S.aux_sym_6643 S.δ0 u = (max (aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 (u ∘ σ))
      (Finset.univ.sup fun k => aux_sym_7353 D S.aux_sym_6643 S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← h_step_2653.2.1 σ]
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_5734, aux_sym_6080, ↓reduceDIte]
  set v := u ∘ σ with aux_sym_6589
  set M := max (aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 v) (Finset.univ.sup fun k => aux_sym_7353 D S.aux_sym_6643 S.δ0 (v ∘ swap 0 k))
    with hM
  set w := S.aux_sym_6643 with hw
  set N := aux_sym_4 w u with hN
  have h_step_49562 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have aux_sym_10642 : v 0 = u 0 := by simp [aux_sym_6589, hσ]
  have hw0 : w (v 0) = N := h2'.trans h_step_34140
  have aux_sym_6804 : N ≠ 0 := by rw [← hw0]; simpa using h_step_49562 0
  have h_step_7190 : 0 < N := zero_lt_iff.mpr aux_sym_6804
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    h_step_34140 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have aux_sym_8200 : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have h_step_20804 : P = N * w (v 1) * w (v 2) * w (v 3) := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0]
  set x := v 1 / v 3 with hx
  set y := v 2 / v 3 with hy
  have hx0 : x ≠ 0 := div_ne_zero (h_step_49562 1) (h_step_49562 3)
  have hy0 : y ≠ 0 := div_ne_zero (h_step_49562 2) (h_step_49562 3)
  set s := max (w (aux_sym_4775 D S.δ0 x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) with hs
  have aux_sym_2646 : P * w (aux_sym_4775 D S.δ0 x y) ^ 7 / N ^ 4 ≤ M := by
    have e : aux_sym_7353 D w S.δ0 v = P * w (aux_sym_4775 D S.δ0 x y) ^ 7 / N ^ 4 := by
      simp only [aux_sym_7353, map_mul, map_pow, h_step_34140, hP, hx, hy]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => aux_sym_7353 D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have tom : ∀ a b : Fin 4, (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) →
      P * w (aux_sym_165 D (v a / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro a b hab
    have hep : pp D w v a 3 ≤ M := by
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, 3))
    refine le_trans ?_ hep
    have h_step_8803 : pp D w v a 3 = w (v a) * w (v 3) * w (aux_sym_165 D (v a / v 3)) ^ 7 / N ^ 2 := by
      simp only [pp, map_mul, map_pow, h_step_34140]
    rw [h_step_8803, h_step_20804]
    have e : N * w (v 1) * w (v 2) * w (v 3) = N * w (v a) * w (v b) * w (v 3) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [mul_assoc N, mul_comm (w (v 1)), ← mul_assoc N]
    rw [e]
    have e2 : N * w (v a) * w (v b) * w (v 3) * w (aux_sym_165 D (v a / v 3)) ^ 7 / N ^ 4 =
        w (v a) * w (v 3) * w (aux_sym_165 D (v a / v 3)) ^ 7 / N ^ 2 * (w (v b) / N) := by
      field_simp
    rw [e2]
    calc _ ≤ w (v a) * w (v 3) * w (aux_sym_165 D (v a / v 3)) ^ 7 / N ^ 2 * 1 := by
          gcongr
          exact (div_le_iff₀ h_step_7190).2 (by simpa using hle b)
      _ = _ := mul_one _
  have aux_sym_4382 : P * w (aux_sym_165 D x) ^ 7 / N ^ 4 ≤ M := tom 1 2 (Or.inl ⟨rfl, rfl⟩)
  have ty : P * w (aux_sym_165 D y) ^ 7 / N ^ 4 ≤ M := tom 2 1 (Or.inr ⟨rfl, rfl⟩)
  have aux_sym_7758 : P * s ^ 7 / N ^ 4 ≤ M := by
    have hc : s = w (aux_sym_4775 D S.δ0 x y) ∨ s = w (aux_sym_165 D x) ∨ s = w (aux_sym_165 D y) := by
      rcases max_choice (w (aux_sym_4775 D S.δ0 x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) with h | h
      · exact Or.inl (hs.trans h)
      · rcases max_choice (w (aux_sym_165 D x)) (w (aux_sym_165 D y)) with h' | h'
        · exact Or.inr (Or.inl ((hs.trans h).trans h'))
        · exact Or.inr (Or.inr ((hs.trans h).trans h'))
    rcases hc with e | e | e <;> rw [e] <;> assumption
  have aux_sym_2965 : size D w S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ s := by
    have h_step_51348 : ∀ z : F, aux_sym_165 D (-z) = aux_sym_165 D z := fun z => by simp [aux_sym_165, neg_div_neg_eq]
    rw [neg_div, neg_div]
    unfold size
    rw [h_step_51348, h_step_51348]
    exact max_le (le_of_valuation_derivation_lem_183 D w S.δ0 (by simpa using S.aux_sym_1668) two x y hx0 hy0)
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have hU := hA.2.2.2 K F D u hu S q0 q hB aux_sym_2439 hq d (-v 1 / v 3) (-v 2 / v 3)
    (div_ne_zero (neg_ne_zero.mpr (h_step_49562 1)) (h_step_49562 3))
    (div_ne_zero (neg_ne_zero.mpr (h_step_49562 2)) (h_step_49562 3))
  have hXY : w (aux_sym_260 D S.δ0 q0 v - aux_sym_260 D (S.δ d) (q d) v) ≤ w 2 * s ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le aux_sym_2965 2))
  rw [h_step_10213]
  unfold aux_sym_344
  rw [← sub_div, aux_sym_10642, aux_sym_8200]
  have aux_sym_7858 : w ((∏ i, v i) ^ 2 * ((aux_sym_260 D S.δ0 q0 v - aux_sym_260 D (S.δ d) (q d) v) / u 0) ^ 7 / u 0) =
      P ^ 2 * w (aux_sym_260 D S.δ0 q0 v - aux_sym_260 D (S.δ d) (q d) v) ^ 7 / N ^ 8 := by
    rw [← aux_sym_10642]
    simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    field_simp
  rw [aux_sym_7858]
  have aux_sym_755 : P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8 = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
    field_simp
  calc (P ^ 2 * w (aux_sym_260 D S.δ0 q0 v - aux_sym_260 D (S.δ d) (q d) v) ^ 7 / N ^ 8) ^ 7
      ≤ (P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8) ^ 7 :=
        pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
          (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hXY 7)) zero_le) 7
    _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [aux_sym_755, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le aux_sym_7758 14)

theorem eq_of_derivation_lem_317 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : aux_sym_165 D (g * h) = aux_sym_165 D g + aux_sym_165 D h := by
  simp only [aux_sym_165, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  simp only [aux_sym_165, Derivation.map_neg, neg_div_neg_eq]

theorem eq_of_valuation_derivation_lem_127 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (aux_sym_165 D (b / a)) = w (aux_sym_165 D (a / b)) := by
  have e := eq_of_derivation_lem_317 D (div_ne_zero ha hb) (div_ne_zero hb ha)
  rw [show a / b * (b / a) = 1 by field_simp] at e
  have e1 : aux_sym_165 D (1 : F) = 0 := by simp [aux_sym_165]
  rw [e1] at e
  have : aux_sym_165 D (b / a) = - aux_sym_165 D (a / b) := by linear_combination -e
  rw [this, Valuation.map_neg]

theorem eq_of_derivation_lem_510 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    aux_sym_165 D (x / y) = aux_sym_165 D (x / z) - aux_sym_165 D (y / z) := by
  have e := eq_of_derivation_lem_317 D (div_ne_zero hx hy) (div_ne_zero hy hz)
  rw [show x / y * (y / z) = x / z by field_simp] at e
  rw [e]; ring

theorem le_of_valuation_lem_100 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a b c d : F) (ha : w a ≤ w 2) (hb : w b ≤ w 2) :
    w ((a * c + b * d) / 2) ≤ max (w c) (w d) := by
  have aux_sym_5848 : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [map_div₀, div_le_iff₀ aux_sym_5848]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) ha
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) hb

theorem eq_zero_of_valuation_lem_27 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at h
  linear_combination -h

theorem le_of_valuation_lem_30 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) {A : F} (hA : A ≠ 0) : w ((δ (-A) + δ A) / A) ≤ w 2 := by
  have h := hap.add A (-A)
  rw [add_neg_cancel, eq_zero_of_valuation_lem_27 w δ hap, Valuation.map_neg, max_self,
    Nat.cast_ofNat] at h
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  rw [map_div₀, div_le_iff₀ hA']
  rw [show (0 : F) - δ A - δ (-A) = -(δ (-A) + δ A) by ring, Valuation.map_neg] at h
  exact h

theorem le_of_valuation_derivation_lem_62 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (aux_sym_4775 D δ (-A) (-B)) ≤ max (w (aux_sym_4775 D δ A B)) (max (w (aux_sym_165 D A)) (w (aux_sym_165 D B))) := by
  have key : aux_sym_4775 D δ (-A) (-B) = aux_sym_4775 D δ A B +
      ((-((δ (-A) + δ A) / A)) * aux_sym_165 D B + ((δ (-B) + δ B) / B) * aux_sym_165 D A) / 2 := by
    simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  refine (le_of_valuation_lem_100 w h2 _ _ _ _ ?_ (le_of_valuation_lem_30 w δ hap hB)).trans ?_
  · rw [Valuation.map_neg]; exact le_of_valuation_lem_30 w δ hap hA
  · rw [max_comm]

theorem eq_of_derivation_lem_745 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B : F) : aux_sym_4775 D δ B A = - aux_sym_4775 D δ A B := by
  simp only [aux_sym_4775, symbol]
  ring

theorem le_of_valuation_derivation_lem_266 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0)
    {A B : F} (hA : A ≠ 0) (hB : B ≠ 0) :
    w (aux_sym_4775 D δ (A / B) B⁻¹ + aux_sym_4775 D δ A B) ≤ max (w (aux_sym_165 D B)) (w (aux_sym_165 D (A / B))) := by
  have key : aux_sym_4775 D δ (A / B) B⁻¹ + aux_sym_4775 D δ A B =
      (((δ A - A / B * δ B - B * δ (A / B)) / A) * aux_sym_165 D B +
        (-(B * δ B⁻¹ + B⁻¹ * δ B)) * aux_sym_165 D (A / B)) / 2 := by
    simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.leibniz_div, Derivation.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [key]
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  refine le_of_valuation_lem_100 w h2 _ _ _ _ ?_ ?_
  · have h := hap.mul (A / B) B
    rw [div_mul_cancel₀ A hB, Nat.cast_ofNat, ← Valuation.map_mul, div_mul_cancel₀ A hB] at h
    rw [map_div₀, div_le_iff₀ hA']
    exact h
  · have h := hap.mul B B⁻¹
    rw [mul_inv_cancel₀ hB, Nat.cast_ofNat, ← Valuation.map_mul, mul_inv_cancel₀ hB,
      Valuation.map_one, mul_one] at h
    have h1 := hap.mul 1 1
    rw [mul_one, Nat.cast_ofNat, Valuation.map_one, mul_one, mul_one, one_mul] at h1
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
    rw [Valuation.map_neg, show B * δ B⁻¹ + B⁻¹ * δ B = δ 1 - (δ 1 - B * δ B⁻¹ - B⁻¹ * δ B) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le h1 h)

theorem le_of_valuation_derivation_lem_189 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (aux_sym_4775 D δ (x / y) (z / y)) ≤
      max (w (aux_sym_4775 D δ (x / z) (y / z))) (max (w (aux_sym_165 D (y / z))) (w (aux_sym_165 D (x / y)))) := by
  have h := le_of_valuation_derivation_lem_266 D w δ hap h2 (div_ne_zero hx hz) (div_ne_zero hy hz)
  rw [show x / z / (y / z) = x / y by field_simp, inv_div] at h
  rw [show aux_sym_4775 D δ (x / y) (z / y) = (aux_sym_4775 D δ (x / y) (z / y) + aux_sym_4775 D δ (x / z) (y / z)) -
    aux_sym_4775 D δ (x / z) (y / z) by ring]
  refine (Valuation.map_sub w _ _).trans ?_
  rw [max_comm]
  exact max_le_max le_rfl h

theorem aux_ne_zero_lem_151 : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

theorem le_of_valuation_derivation_lem_85 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0)
    (t : Fin 4 → F) (aux_sym_8036 : ∀ i, t i ≠ 0) (a b c : Fin 4)
    (habc : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
      (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1)) :
    size D w δ (-t a / t c) (-t b / t c) ≤ max (w (aux_sym_4775 D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (aux_sym_165 D (t 1 / t 2))) (w (aux_sym_165 D (t 1 / t 3)))) (w (aux_sym_165 D (t 2 / t 3)))) := by
  have hn := le_of_valuation_derivation_lem_62 D w δ hap h2 (div_ne_zero (aux_sym_8036 a) (aux_sym_8036 c))
    (div_ne_zero (aux_sym_8036 b) (aux_sym_8036 c))
  have hs : size D w δ (-t a / t c) (-t b / t c) ≤ max (w (aux_sym_4775 D δ (t a / t c) (t b / t c)))
      (max (w (aux_sym_165 D (t a / t c))) (w (aux_sym_165 D (t b / t c)))) := by
    unfold size
    rw [neg_div, neg_div, eq_of_derivation_lem_113, eq_of_derivation_lem_113]
    exact max_le hn (le_max_right _ _)
  refine hs.trans ?_
  have h_step_49911 := eq_of_valuation_derivation_lem_127 D w (aux_sym_8036 1) (aux_sym_8036 2)
  have h_step_41408 := eq_of_valuation_derivation_lem_127 D w (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_49662 := eq_of_valuation_derivation_lem_127 D w (aux_sym_8036 2) (aux_sym_8036 3)
  have s := fun i j => congrArg w (eq_of_derivation_lem_745 D δ (t i / t 3) (t j / t 3))
  have s2 := fun i j => congrArg w (eq_of_derivation_lem_745 D δ (t i / t 2) (t j / t 2))
  have s1 := fun i j => congrArg w (eq_of_derivation_lem_745 D δ (t i / t 1) (t j / t 1))
  have h_step_32339 := le_of_valuation_derivation_lem_189 D w δ hap h2 (aux_sym_8036 1) (aux_sym_8036 2) (aux_sym_8036 3)
  have h_step_8626 := le_of_valuation_derivation_lem_189 D w δ hap h2 (aux_sym_8036 2) (aux_sym_8036 1) (aux_sym_8036 3)
  simp only [Valuation.map_neg] at s s2 s1
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2]
    (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [h_step_49662]
    refine max_le (h_step_32339.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s2 1 3, h_step_49662]
    refine max_le (h_step_32339.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at h_step_8626
    rw [h_step_49911] at h_step_8626
    rw [h_step_49911, h_step_41408]
    refine max_le (h_step_8626.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at h_step_8626
    rw [h_step_49911] at h_step_8626
    rw [s1 2 3, h_step_49911, h_step_41408]
    refine max_le (h_step_8626.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem eq_of_valuation_lem_95 {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : aux_sym_4 w (t ∘ π) = aux_sym_4 w t := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((t ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem eq_of_valuation_derivation_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (t ∘ π) i j = pp D w t (π i) (π j) := by
  unfold pp
  rw [eq_of_valuation_lem_95]
  rfl

theorem eq_of_valuation_derivation_lem_148 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (t ∘ π) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w t := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  simp only [eq_of_valuation_derivation_lem_20]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using this

theorem eq_of_valuation_derivation_lem_80 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) {i j : Fin 4} (hi : t i ≠ 0) (hj : t j ≠ 0) :
    pp D w t i j = pp D w t j i := by
  unfold pp
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_mul,
    Valuation.map_mul, Valuation.map_pow, eq_of_valuation_derivation_lem_127 D w hj hi, mul_comm (w (t i))]

theorem of_valuation_derivation_lem_85 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (aux_sym_8036 : ∀ i, t i ≠ 0)
    (π : Equiv.Perm (Fin 4)) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (h23 : (π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) : aux_sym_7087 D w t → aux_sym_7087 D w (t ∘ π) := by
  rintro ⟨hn, hb1, h_step_52102⟩
  have hnn : aux_sym_6 D w (t ∘ π) = aux_sym_6 D w t := by
    unfold aux_sym_6
    rw [eq_of_valuation_derivation_lem_20, eq_of_valuation_derivation_lem_20, h0, h1]
    rcases h23 with ⟨e2, aux_sym_7858⟩ | ⟨e2, aux_sym_7858⟩
    · rw [e2, aux_sym_7858]
    · rw [e2, aux_sym_7858, eq_of_valuation_derivation_lem_80 D w t (aux_sym_8036 3) (aux_sym_8036 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnn, eq_of_valuation_derivation_lem_148]; exact hn
  · simp only [Function.comp_apply, h0, h1]; exact hb1
  · simp only [Function.comp_apply, h0, h1]
    rcases h23 with ⟨_, aux_sym_7858⟩ | ⟨_, aux_sym_7858⟩
    · rw [aux_sym_7858]; exact h_step_52102
    · rw [aux_sym_7858]
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_right w h_step_52102]
      exact h_step_52102

theorem ne_zero_of_valuation_derivation_lem_32 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (aux_sym_8036 : ∀ i, t i ≠ 0)
    (h0 : w (t 0) = aux_sym_4 w t) (h_step_42453 : ¬ aux_sym_7087 D w t) (h_step_45960 : aux_sym_6 D w t < aux_sym_5167.aux_sym_6426.aux_sym_2 D w t) :
    aux_sym_43 w t ≤ w (t 0 + t 1) / aux_sym_4 w t ∧ aux_sym_43 w t ≠ 0 := by
  have pos : ∀ i, 0 < w (t i) := fun i => (Valuation.pos_iff w).2 (aux_sym_8036 i)
  have hn : 0 < aux_sym_4 w t := h0 ▸ pos 0
  have le : ∀ i, w (t i) ≤ aux_sym_4 w t := fun i =>
    Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)
  unfold aux_sym_43
  refine ⟨?_, div_ne_zero ?_ hn.ne'⟩
  · apply div_le_div_of_nonneg_right _ zero_le
    have hc : w (t 1) ≤ w (t 0 + t 1) ∨ w (t 3) ≤ w (t 0 + t 1) := by
      by_contra hc
      simp only [not_or, not_le] at hc
      exact h_step_42453 ⟨h_step_45960, hc.1, hc.2⟩
    rcases hc with hc | hc
    · refine (min_le_left _ _).trans ((max_le (le 0) (le 1)).trans ?_)
      rw [← h0]
      have e : t 0 = (t 0 + t 1) - t 1 := by ring
      rw [e]
      exact (Valuation.map_sub w _ _).trans (max_le le_rfl hc) |>.trans_eq (by rw [← e])
    · refine (min_le_right _ _).trans (max_le ?_ hc)
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact (Valuation.map_add w _ _).trans (max_le le_rfl hc)
  · exact (lt_min (lt_max_of_lt_left (pos 0)) (lt_max_of_lt_left (pos 2))).ne'

theorem prod_le_of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (X : F) (hs : ∑ i, t i = 0)
    (aux_sym_8036 : ∀ i, t i ≠ 0) (h0 : w (t 0) = aux_sym_4 w t) (h_step_42453 : ¬ aux_sym_7087 D w t)
    (h_step_45960 : aux_sym_6 D w t < aux_sym_5167.aux_sym_6426.aux_sym_2 D w t)
    (hX : w X ≤ w 2 * max (w (aux_sym_4775 D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (aux_sym_165 D (t 1 / t 2))) (w (aux_sym_165 D (t 1 / t 3)))) (w (aux_sym_165 D (t 2 / t 3)))) ^ 2) :
    w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ t := by
  have hT : t 0 ≠ 0 := aux_sym_8036 0
  have hn : 0 < w (t 0) := (Valuation.pos_iff w).2 hT
  have le : ∀ i, w (t i) ≤ w (t 0) := fun i =>
    (Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)).trans_eq h0.symm
  have gen : ∀ f : F, w X ≤ w 2 * w f ^ 2 →
      w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ t →
      w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ t := by
    intro f hf hz
    have e : w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ≤
        w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) := by
      rw [show (2 : F) ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) =
        (∏ i, t i) ^ 2 * (2 * f ^ 2 / t 0) ^ 7 / t 0 by ring]
      simp only [map_mul, map_div₀, map_pow]
      gcongr
    calc _ ≤ w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) ^ 7 :=
          pow_le_pow_left₀ zero_le e 7
      _ = w 2 ^ 49 * w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 := by
          rw [map_mul, map_pow, mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul' le_rfl hz
  obtain ⟨aux_sym_9897, h_step_48665⟩ := ne_zero_of_valuation_derivation_lem_32 D w t hs aux_sym_8036 h0 h_step_42453 h_step_45960
  have h_step_45594 : 0 < aux_sym_43 w t ^ 5 := pow_pos (zero_lt_iff.2 h_step_48665) 5
  have aux_sym_10725 : (aux_sym_5167.aux_sym_6426.aux_sym_2 D w t * aux_sym_6 D w t) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ t := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278; exact le_max_of_le_left (le_max_left _ _)
  have aux_sym_8426 : ((w (t 0 + t 1) / aux_sym_4 w t) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w t ^ 2 / aux_sym_43 w t ^ 5) ^ 7 ≤
      aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ t := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278; exact le_max_of_le_left (le_max_right _ _)
  have aux_sym_7910 : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ t ^ 14 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ t := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278; exact le_max_of_le_right (le_max_right _ _)
  have A2 : aux_sym_5167.aux_sym_6426.aux_sym_2 D w t ^ 2 * aux_sym_43 w t ^ 2 ≤
      (w (t 0 + t 1) / aux_sym_4 w t) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w t ^ 2 / aux_sym_43 w t ^ 5 := by
    rw [le_div_iff₀ h_step_45594]
    calc aux_sym_5167.aux_sym_6426.aux_sym_2 D w t ^ 2 * aux_sym_43 w t ^ 2 * aux_sym_43 w t ^ 5
        = aux_sym_5167.aux_sym_6426.aux_sym_2 D w t ^ 2 * aux_sym_43 w t ^ 7 := by rw [mul_assoc, ← pow_add]
      _ ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w t ^ 2 * (w (t 0 + t 1) / aux_sym_4 w t) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le aux_sym_9897 7)
      _ = _ := mul_comm _ _
  have h_step_31757 : ∀ i j, pp D w t i j = w (t i * t j * aux_sym_165 D (t i / t j) ^ 7 / t 0 ^ 2) := by
    intro i j
    unfold pp
    rw [← h0, map_div₀, map_pow]
  have hpp : ∀ i j, w (t i * t j * aux_sym_165 D (t i / t j) ^ 7 / t 0 ^ 2) ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w t := by
    intro i j
    rw [← h_step_31757]
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2) (Finset.mem_univ (i, j))
  have h_step_49400 : ∀ i, i = 2 ∨ i = 3 → w (t i) / w (t 0) ≤ aux_sym_43 w t := by
    intro i hi
    unfold aux_sym_43
    rw [← h0]
    refine div_le_div_of_nonneg_right (le_min ((le i).trans (le_max_left _ _)) ?_) zero_le
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have cross : ∀ i j k, i ≠ 0 → (k = 2 ∨ k = 3) →
      (∏ i, t i) ^ 2 * (aux_sym_165 D (t i / t j) ^ 2 / t 0) ^ 7 / t 0 =
        (t i * t j * aux_sym_165 D (t i / t j) ^ 7 / t 0 ^ 2) ^ 2 * (t k / t 0) ^ 2 →
      w ((∏ i, t i) ^ 2 * (aux_sym_165 D (t i / t j) ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤
        aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ t := by
    intro i j k _ hk e
    refine le_trans ?_ aux_sym_8426
    apply pow_le_pow_left₀ zero_le _ 7
    rw [e, map_mul, map_pow, map_pow, map_div₀ w (t k)]
    exact (mul_le_mul' (pow_le_pow_left₀ zero_le (hpp i j) 2)
      (pow_le_pow_left₀ zero_le (h_step_49400 k hk) 2)).trans A2
  rcases max_choice (w (aux_sym_4775 D δ (t 1 / t 3) (t 2 / t 3)))
    (max (max (w (aux_sym_165 D (t 1 / t 2))) (w (aux_sym_165 D (t 1 / t 3)))) (w (aux_sym_165 D (t 2 / t 3))))
    with hm | hm <;> rw [hm] at hX
  · refine gen _ hX (le_trans (le_of_eq ?_) aux_sym_7910)
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248 at ⊢
    simp only [h_step_42453, h0, ↓reduceIte]
    unfold aux_sym_7353
    rw [← h0, show (∏ i, t i) ^ 2 * (aux_sym_4775 D δ (t 1 / t 3) (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      ((∏ i, t i) * aux_sym_4775 D δ (t 1 / t 3) (t 2 / t 3) ^ 7 / t 0 ^ 4) ^ 2 by field_simp]
    simp only [map_pow, map_div₀, map_mul, ← pow_mul, Nat.reduceMul]
  rcases max_choice (max (w (aux_sym_165 D (t 1 / t 2))) (w (aux_sym_165 D (t 1 / t 3)))) (w (aux_sym_165 D (t 2 / t 3)))
    with aux_sym_3668 | aux_sym_3668 <;> rw [aux_sym_3668] at hX
  · rcases max_choice (w (aux_sym_165 D (t 1 / t 2))) (w (aux_sym_165 D (t 1 / t 3))) with aux_sym_1236 | aux_sym_1236 <;>
      rw [aux_sym_1236] at hX
    · refine gen _ hX (cross 1 2 3 (by decide) (Or.inr rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
    · refine gen _ hX (cross 1 3 2 (by decide) (Or.inl rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
  · refine gen _ hX (le_trans ?_ aux_sym_10725)
    apply pow_le_pow_left₀ zero_le _ 7
    rw [show (∏ i, t i) ^ 2 * (aux_sym_165 D (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      (t 2 * t 3 * aux_sym_165 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * (t 1 / t 0) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp]
    rw [map_mul, map_pow, map_pow, map_div₀ w (t 1)]
    have h1 : (w (t 1) / w (t 0)) ^ 2 ≤ 1 := pow_le_one₀ zero_le ((div_le_one₀ hn).2 (le 1))
    have hnn : w (t 2 * t 3 * aux_sym_165 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ≤ aux_sym_6 D w t := by
      rw [← h_step_31757]
      unfold aux_sym_6
      exact le_max_right _ _
    calc _ ≤ w (t 2 * t 3 * aux_sym_165 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * 1 := mul_le_mul' le_rfl h1
      _ = w (t 2 * t 3 * aux_sym_165 D (t 2 / t 3) ^ 7 / t 0 ^ 2) *
          w (t 2 * t 3 * aux_sym_165 D (t 2 / t 3) ^ 7 / t 0 ^ 2) := by rw [mul_one, sq]
      _ ≤ _ := mul_le_mul' (hpp 2 3) hnn

theorem le_of_derivation_lem_44 (hA : aux_sym_9507) (hS : auxDef_180) (hN : auxDef_8159) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ aux_sym_7087 D (S.w d) (aux_sym_7863 i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = aux_sym_4 (S.w d) (u ∘ σ))
    (h_step_48525 : (∀ i, ¬ aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i (u ∘ σ)))) (h2' : S.aux_sym_6643 ((u ∘ σ) 0) = aux_sym_4 S.aux_sym_6643 (u ∘ σ))
    (hz : auxDef_5698 D S.aux_sym_6643 u) :
    aux_sym_344 S.aux_sym_6643 u ((aux_sym_260 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (aux_sym_260 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have h_step_15702 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hap := S.aux_sym_1668
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5734
  rw [dite_cond_eq_true (eq_true hz)]
  obtain ⟨t, ht⟩ : ∃ t, t = aux_sym_7863 hz.choose u := ⟨_, rfl⟩
  have hspec : aux_sym_6 D S.aux_sym_6643 t < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u := ht ▸ hz.choose_spec
  rw [← ht]
  set τ := Equiv.swap (1 : Fin 4) hz.choose.succ with hτ
  have htu : t = u ∘ τ := ht
  have h_step_31128 : τ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero hz.choose).symm
  have aux_sym_9449 : t 0 = u 0 := by rw [htu, Function.comp_apply, h_step_31128]
  have aux_sym_8200 : ∏ i, t i = ∏ i, u i := by rw [htu]; exact Equiv.prod_comp τ u
  have hsum : ∑ i, t i = 0 := by
    rw [htu]
    exact (Equiv.sum_comp τ u).trans hu.eq
  have htne : ∀ j, t j ≠ 0 := fun j => by rw [htu]; exact hu.ne _
  have h0t : S.aux_sym_6643 (t 0) = aux_sym_4 S.aux_sym_6643 t := by
    rw [htu, eq_of_valuation_lem_95, Function.comp_apply, h_step_31128]
    simpa [hσ, eq_of_valuation_lem_95] using h2'
  have h_step_45960 : aux_sym_6 D S.aux_sym_6643 t < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 t := by
    rw [htu, eq_of_valuation_derivation_lem_148]
    rw [htu] at hspec
    exact hspec
  set ρ := σ.trans τ with hρ
  have aux_sym_6589 : u ∘ σ = t ∘ ρ := by
    funext k
    simp [htu, hρ, hτ, Equiv.swap_apply_self]
  have h_step_22640 : ρ 0 = 0 := by simp [hρ, hσ, h_step_31128]
  have hinj : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have hcases := aux_ne_zero_lem_151 (ρ 1) (ρ 2) (ρ 3)
    (fun e => absurd (h_step_22640.trans e.symm) (hinj 0 1 (by decide)))
    (fun e => absurd (h_step_22640.trans e.symm) (hinj 0 2 (by decide)))
    (fun e => absurd (h_step_22640.trans e.symm) (hinj 0 3 (by decide)))
    (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  have h_step_42453 : ¬ aux_sym_7087 D S.aux_sym_6643 t := by
    intro hN
    have key : ∀ j : Fin 3, (ρ (Equiv.swap 1 j.succ 1) = 1) →
        ((ρ (Equiv.swap 1 j.succ 2) = 2 ∧ ρ (Equiv.swap 1 j.succ 3) = 3) ∨
          (ρ (Equiv.swap 1 j.succ 2) = 3 ∧ ρ (Equiv.swap 1 j.succ 3) = 2)) → False := by
      intro j e1 h_step_23490
      apply h_step_48525 j
      have e : aux_sym_7863 j (u ∘ σ) = t ∘ ((Equiv.swap 1 j.succ).trans ρ) := by
        rw [aux_sym_6589]; rfl
      rw [e]
      refine of_valuation_derivation_lem_85 D S.aux_sym_6643 t hsum htne _ ?_ e1 h_step_23490 hN
      show ρ (Equiv.swap 1 j.succ 0) = 0
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm, h_step_22640]
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact key 0 (by simpa using a) (Or.inl ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inl ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 0 (by simpa using a) (Or.inr ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inr ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inr ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inl ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
  have hsize := le_of_valuation_derivation_lem_85 D S.aux_sym_6643 S.δ0 hap h_step_15702 t htne (ρ 1) (ρ 2) (ρ 3) hcases
  have hg : -(u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hh' : -(u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hU := hA.2.2.2 K F D u hu S q0 q hB aux_sym_2439 hq d _ _ hg hh'
  have hX : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 (u ∘ σ) - aux_sym_260 D (S.δ d) (q d) (u ∘ σ)) ≤ S.aux_sym_6643 2 *
      max (S.aux_sym_6643 (aux_sym_4775 D S.δ0 (t 1 / t 3) (t 2 / t 3))) (max (max (S.aux_sym_6643 (aux_sym_165 D (t 1 / t 2)))
        (S.aux_sym_6643 (aux_sym_165 D (t 1 / t 3)))) (S.aux_sym_6643 (aux_sym_165 D (t 2 / t 3)))) ^ 2 := by
    unfold aux_sym_260
    rw [Valuation.map_sub_swap]
    refine hU.trans ?_
    rw [aux_sym_6589]
    gcongr
    exact hsize
  have hs := prod_le_of_valuation_derivation_lem_4 D S.aux_sym_6643 S.δ0 t _ hsum htne h0t h_step_42453 h_step_45960 hX
  rw [aux_sym_8200, aux_sym_9449] at hs
  have e : (u ∘ σ) 0 = u 0 := by simp [hσ]
  unfold aux_sym_344
  rw [e, ← sub_div]
  exact hs

theorem eq_of_valuation_lem_446 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (τ : Perm (Fin 4)) : aux_sym_4 w (a ∘ τ) = aux_sym_4 w a := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((a ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem eq_of_derivation_lem_445 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_165 D (b / a) = -aux_sym_165 D (a / b) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  have hy : b / a ≠ 0 := div_ne_zero hb ha
  have hxy : a / b * (b / a) = 1 := by field_simp
  have h := D.leibniz (a / b) (b / a)
  rw [hxy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold aux_sym_165
  generalize a / b = x at *
  generalize b / a = y at *
  calc D y / y = x * D y := by rw [div_eq_iff hy]; linear_combination (-D y) * hxy
    _ = -(y * D x) := by linear_combination -h
    _ = -(D x / x) := by rw [neg_inj, eq_div_iff hx]; linear_combination (D x) * hxy

theorem eq_of_valuation_derivation_lem_67 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i j : Fin 4) : pp D w a i j = pp D w a j i := by
  unfold pp
  rw [eq_of_derivation_lem_445 D (a i) (a j) (ha i) (ha j), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem eq_of_valuation_derivation_lem_260 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4))
    (i j : Fin 4) : pp D w (a ∘ τ) i j = pp D w a (τ i) (τ j) := by
  simp only [pp, Function.comp_apply, eq_of_valuation_lem_446]

theorem eq_of_valuation_derivation_lem_238 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (a ∘ τ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w a := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_260]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [eq_of_valuation_derivation_lem_260] using this

theorem aux_ne_zero_lem_62 :
    ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    ∀ i : Fin 3,
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (0 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (0 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (1 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (1 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (2 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (2 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 2))) := by
  decide

theorem of_valuation_derivation_lem_67 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu0 : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (hσ : σ 0 = 0) (hz : ¬ auxDef_5698 D w u) : ¬ auxDef_5698 D w (u ∘ σ) := by
  rintro ⟨i, hi⟩
  apply hz
  have h_step_30879 : ∀ k, σ k = ![0, σ 1, σ 2, σ 3] k := by
    intro k; fin_cases k <;> simp [hσ]
  have aux_sym_8036 : ∀ k, k ≠ 0 → σ k ≠ 0 := fun k hk h => hk (σ.injective (h.trans hσ.symm))
  have hdi : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l aux_sym_8910 h => aux_sym_8910 (σ.injective h)
  rw [eq_of_valuation_derivation_lem_238] at hi
  have key := aux_ne_zero_lem_62 (σ 1) (σ 2) (σ 3) (aux_sym_8036 1 (by decide)) (aux_sym_8036 2 (by decide))
    (aux_sym_8036 3 (by decide)) (hdi 1 2 (by decide)) (hdi 1 3 (by decide)) (hdi 2 3 (by decide)) i
  simp only [← h_step_30879] at key
  rcases key with ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ <;>
  [refine ⟨0, lt_of_eq_of_lt ?_ hi⟩; refine ⟨1, lt_of_eq_of_lt ?_ hi⟩;
    refine ⟨2, lt_of_eq_of_lt ?_ hi⟩] <;>
  · simp only [aux_sym_5167.aux_sym_6426.aux_sym_6, aux_sym_7863]
    rw [eq_of_valuation_derivation_lem_260 D w (u ∘ σ), eq_of_valuation_derivation_lem_260 D w (u ∘ σ),
      eq_of_valuation_derivation_lem_260 D w u σ, eq_of_valuation_derivation_lem_260 D w u σ, eq_of_valuation_derivation_lem_260 D w u,
      eq_of_valuation_derivation_lem_260 D w u]
    rw [e0, e1]
    rcases he with ⟨e2, aux_sym_7858⟩ | ⟨e2, aux_sym_7858⟩
    · rw [e2, aux_sym_7858]
    · rw [e2, aux_sym_7858]
      congr 1
      exact eq_of_valuation_derivation_lem_67 D w u hu0 _ _

theorem le_of_valuation_derivation_lem_160 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    size D w δ (-a) (-b) ≤ max (w (aux_sym_4775 D δ a b)) (max (w (aux_sym_165 D a)) (w (aux_sym_165 D b))) := by
  have hom : ∀ x : F, aux_sym_165 D (-x) = aux_sym_165 D x := fun x => by simp [aux_sym_165, neg_div_neg_eq]
  have h0 : δ 0 = 0 := by
    have := hδ.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have he : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / x) ≤ w 2 := fun x hx => by
    have := hδ.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx))]
    have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
    rwa [e, Valuation.map_neg]
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  by_cases h2 : (2 : F) = 0
  · simp [aux_sym_4775, h2]
  have key : aux_sym_4775 D δ (-a) (-b) = aux_sym_4775 D δ a b +
      ((δ (-b) + δ b) / b * aux_sym_165 D a - (δ (-a) + δ a) / a * aux_sym_165 D b) / 2 := by
    simp only [aux_sym_4775, symbol, aux_sym_165, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848)]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w 2 * w (aux_sym_165 D a) := by gcongr; exact he b hb
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w 2 * w (aux_sym_165 D b) := by gcongr; exact he a ha
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_right _ _

theorem le_of_derivation_lem_14 (hA : aux_sym_9507) (hS : auxDef_180) (hN : auxDef_8159) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ aux_sym_7087 D (S.w d) (aux_sym_7863 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < aux_sym_4 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = aux_sym_4 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = aux_sym_4 (S.w d) (u ∘ σ))
    (h_step_48525 : (∀ i, ¬ aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i (u ∘ σ)))) (h_step_51736 : S.aux_sym_6643 ((u ∘ σ) 0) < aux_sym_4 S.aux_sym_6643 (u ∘ σ)) (h2' : S.aux_sym_6643 ((u ∘ σ) 2) = aux_sym_4 S.aux_sym_6643 (u ∘ σ)) (h_step_54981 : S.aux_sym_6643 ((u ∘ σ) 3) = aux_sym_4 S.aux_sym_6643 (u ∘ σ))
    (hz : ¬ auxDef_5698 D S.aux_sym_6643 u) :
    aux_sym_344 S.aux_sym_6643 u (((u ∘ σ) 0 * aux_sym_260 D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3) * aux_sym_9676 D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * aux_sym_260 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3) * aux_sym_9676 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have aux_sym_8036 : ∀ i, u i ≠ 0 := hu.ne
  have aux_sym_10642 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have h_step_1262 : S.aux_sym_6643 ((u ∘ σ) 0) = S.aux_sym_6643 (u 0) := by rw [aux_sym_10642]
  have hN : aux_sym_4 S.aux_sym_6643 (u ∘ σ) = aux_sym_4 S.aux_sym_6643 u := eq_of_valuation_lem_446 _ _ _
  rw [hN] at h_step_51736 h2' h_step_54981
  have h_step_37854 : S.aux_sym_6643 (u 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (aux_sym_8036 0)
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by rw [← h_step_54981]; exact (Valuation.ne_zero_iff _).2 (aux_sym_8036 _)
  have hAN : S.aux_sym_6643 (u 0) ≤ aux_sym_4 S.aux_sym_6643 u := by rw [← h_step_1262]; exact h_step_51736.le
  have hV1 : S.aux_sym_6643 ((u ∘ σ) 1) ≤ aux_sym_4 S.aux_sym_6643 u := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.aux_sym_6643 ((u ∘ σ) i)) (Finset.mem_univ 1)
  have hx1 : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (aux_sym_8036 _) (aux_sym_8036 _)
  have hx0 : (u ∘ σ) 0 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (aux_sym_8036 _) (aux_sym_8036 _)
  have c1 : ((u ∘ σ) ∘ Equiv.swap 0 2) 1 = (u ∘ σ) 1 := by
    simp [swap_apply_of_ne_of_ne]
  have c2 : ((u ∘ σ) ∘ Equiv.swap 0 2) 2 = (u ∘ σ) 0 := by simp
  have aux_sym_10146 : ((u ∘ σ) ∘ Equiv.swap 0 2) 3 = (u ∘ σ) 3 := by
    simp [swap_apply_of_ne_of_ne]
  have h_step_28323 : ∀ δ qq : F → F, aux_sym_260 D δ qq ((u ∘ σ) ∘ Equiv.swap 0 2) =
      aux_sym_198 D δ qq (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3)) := by
    intro δ qq
    simp only [aux_sym_260]
    rw [c1, c2, aux_sym_10146, neg_div, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB aux_sym_2439 hq d (-((u ∘ σ) 1 / (u ∘ σ) 3))
    (-((u ∘ σ) 0 / (u ∘ σ) 3)) (neg_ne_zero.2 hx1) (neg_ne_zero.2 hx0)
  have aux_sym_2965 := le_of_valuation_derivation_lem_160 D S.aux_sym_6643 S.δ0 S.aux_sym_1668 _ _ hx1 hx0
  rw [h_step_28323, h_step_28323]
  have e : ∀ X Y C : F,
      ((u ∘ σ) 0 * X / (u ∘ σ) 2 ^ 2 + C) - ((u ∘ σ) 0 * Y / (u ∘ σ) 2 ^ 2 + C)
      = (u ∘ σ) 0 * (-(Y - X)) / (u ∘ σ) 2 ^ 2 := by intros; ring
  rw [e]
  have h_step_10213 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_5734 D S.aux_sym_6643 S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439).2.1 σ).symm
  have aux_sym_6080 := of_valuation_derivation_lem_67 D S.aux_sym_6643 u aux_sym_8036 σ hσ hz
  rw [h_step_10213]
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5734
  simp only [aux_sym_6080, ↓reduceDIte]
  have aux_sym_8200 : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hP : S.aux_sym_6643 (∏ i, u i) = S.aux_sym_6643 (u 0) * S.aux_sym_6643 ((u ∘ σ) 1) * aux_sym_4 S.aux_sym_6643 u * aux_sym_4 S.aux_sym_6643 u := by
    rw [aux_sym_8200, map_prod]
    simp only [Fin.prod_univ_four]
    rw [h_step_1262, h2', h_step_54981]
  have hjk : aux_sym_7353 D S.aux_sym_6643 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) = S.aux_sym_6643 (∏ i, u i) *
      S.aux_sym_6643 (aux_sym_4775 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 /
      aux_sym_4 S.aux_sym_6643 u ^ 4 := by
    unfold aux_sym_7353
    have hp2 : ∏ i, ((u ∘ σ) ∘ Equiv.swap 0 2) i = ∏ i, u i :=
      (Equiv.prod_comp _ _).trans (Equiv.prod_comp _ _)
    rw [hp2, eq_of_valuation_lem_446, hN, map_mul, map_pow, c1, c2, aux_sym_10146]
  have h_step_10161 : pp D S.aux_sym_6643 (u ∘ σ) 1 3 = S.aux_sym_6643 ((u ∘ σ) 1) * aux_sym_4 S.aux_sym_6643 u *
      S.aux_sym_6643 (aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / aux_sym_4 S.aux_sym_6643 u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, h_step_54981, hN]
  have h_step_16226 : pp D S.aux_sym_6643 (u ∘ σ) 0 3 = S.aux_sym_6643 (u 0) * aux_sym_4 S.aux_sym_6643 u *
      S.aux_sym_6643 (aux_sym_165 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / aux_sym_4 S.aux_sym_6643 u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, h_step_54981, hN, h_step_1262]
  unfold aux_sym_344
  simp only [map_pow, map_mul, map_div₀, Valuation.map_neg]
  rw [h_step_1262, h2']
  set M := max (aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 (u ∘ σ))
    (Finset.univ.sup fun k => aux_sym_7353 D S.aux_sym_6643 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) with hM
  set A := S.aux_sym_6643 (u 0) with hA'
  set N := aux_sym_4 S.aux_sym_6643 u with hN'
  set P := S.aux_sym_6643 (∏ i, u i) with hP'
  set s := size D S.aux_sym_6643 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3))
    with hs'
  set aux_sym_9435 := S.aux_sym_6643 ((u ∘ σ) 1) with hV1'
  have h_step_7190 : (0 : Γ) < N := zero_lt_iff.2 aux_sym_6804
  have h_step_29914 : A / N ≤ 1 := (div_le_one₀ h_step_7190).2 hAN
  have h_step_52783 : aux_sym_9435 / N ≤ 1 := (div_le_one₀ h_step_7190).2 hV1
  have hK : P * A ^ 3 * s ^ 7 / N ^ 7 ≤ M := by
    rcases le_max_iff.1 aux_sym_2965 with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.aux_sym_6643 (aux_sym_4775 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7
            / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (P * S.aux_sym_6643 (aux_sym_4775 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4)
            * (A / N) ^ 3 := by field_simp
        _ ≤ P * S.aux_sym_6643 (aux_sym_4775 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le h_step_29914)
        _ = aux_sym_7353 D S.aux_sym_6643 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) := hjk.symm
        _ ≤ M := le_max_of_le_right (Finset.le_sup
            (f := fun k => aux_sym_7353 D S.aux_sym_6643 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
    rcases le_max_iff.1 hs with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.aux_sym_6643 (aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (aux_sym_9435 * N * S.aux_sym_6643 (aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2) * (A / N) ^ 4 := by
            rw [hP]; field_simp
        _ ≤ aux_sym_9435 * N * S.aux_sym_6643 (aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le h_step_29914)
        _ = pp D S.aux_sym_6643 (u ∘ σ) 1 3 := h_step_10161.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 (u ∘ σ) c.1 c.2) (Finset.mem_univ (1, 3)))
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.aux_sym_6643 (aux_sym_165 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (A * N * S.aux_sym_6643 (aux_sym_165 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2) *
            ((A / N) ^ 3 * (aux_sym_9435 / N)) := by
            rw [hP]; field_simp
        _ ≤ A * N * S.aux_sym_6643 (aux_sym_165 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (mul_le_one' (pow_le_one₀ zero_le h_step_29914) h_step_52783)
        _ = pp D S.aux_sym_6643 (u ∘ σ) 0 3 := h_step_16226.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 (u ∘ σ) c.1 c.2) (Finset.mem_univ (0, 3)))
  calc (P ^ 2 * (A * S.aux_sym_6643 (aux_sym_198 D (S.δ d) (q d) (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3)) - aux_sym_198 D S.δ0 q0 (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3))) / N ^ 2) ^ 7 / A) ^ 7
      ≤ (P ^ 2 * (A * (S.aux_sym_6643 2 * s ^ 2) / N ^ 2) ^ 7 / A) ^ 7 := by
            gcongr; all_goals exact zero_le
    _ = (S.aux_sym_6643 2 ^ 7 * (P * A ^ 3 * s ^ 7 / N ^ 7) ^ 2) ^ 7 := by
        congr 1; field_simp
    _ ≤ (S.aux_sym_6643 2 ^ 7 * M ^ 2) ^ 7 := by gcongr
    _ = S.aux_sym_6643 2 ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem eq_of_valuation_lem_10 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (π : Perm (Fin 4)) : aux_sym_4 w (a ∘ π) = aux_sym_4 w a := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem eq_of_valuation_derivation_lem_314 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) (i j : Fin 4) :
    aux_sym_5167.aux_sym_6426.pp D w (a ∘ π) i j = aux_sym_5167.aux_sym_6426.pp D w a (π i) (π j) := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [eq_of_valuation_lem_10]
  rfl

theorem eq_of_valuation_derivation_lem_180 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (a ∘ π) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w a := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_314]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have e : aux_sym_5167.aux_sym_6426.pp D w a c.1 c.2 =
        aux_sym_5167.aux_sym_6426.pp D w (a ∘ π) (π.symm c.1) (π.symm c.2) := by
      rw [eq_of_valuation_derivation_lem_314, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))

theorem eq_of_derivation_lem_671 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  unfold aux_sym_165
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_407 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_valuation_derivation_lem_229 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    aux_sym_5167.aux_sym_6426.pp D w a i j = aux_sym_5167.aux_sym_6426.pp D w a j i := by
  unfold aux_sym_5167.aux_sym_6426.pp
  have e : a j / a i = (a i / a j)⁻¹ := (inv_div _ _).symm
  rw [e, eq_of_derivation_lem_671 D _ (div_ne_zero (ha i) (ha j)), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem of_derivation_lem_164 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {a : Fin 4 → F} (h : aux_sym_5167.aux_sym_6426.aux_sym_9970 D a) (π : Perm (Fin 4)) : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (a ∘ π) :=
  ⟨by rw [← h.eq]; exact Equiv.sum_comp π a, fun i => h.ne _,
    fun i j hij => h.off _ _ (π.injective.ne hij),
    by obtain ⟨i, j, hij⟩ := h.aux_sym_8187; exact ⟨π.symm i, π.symm j, by simpa using hij⟩⟩

theorem aux_lt_lem_871 (P : Fin 4 → Fin 4 → Γ) (hP : ∀ i j, P i j = P j i)
    (ρ : Perm (Fin 4)) (h0 : ρ 0 = 0) (E : Γ) (h : max (P (ρ 0) (ρ 1)) (P (ρ 2) (ρ 3)) < E) :
    max (P 0 1) (P 2 3) < E ∨ max (P 2 0) (P 1 3) < E ∨ max (P 0 3) (P 2 1) < E := by
  have d1 : ρ 1 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d2 : ρ 2 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d3 : ρ 3 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have aux_sym_8050 : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
  have h_step_5417 : ρ 1 ≠ ρ 3 := ρ.injective.ne (by decide)
  have h_step_24309 : ρ 2 ≠ ρ 3 := ρ.injective.ne (by decide)
  rw [h0, max_lt_iff] at h
  obtain ⟨ha, hb⟩ := h
  simp only [max_lt_iff]
  generalize ρ 1 = x at *
  generalize ρ 2 = y at *
  generalize ρ 3 = z at *
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [hP 1 0, hP 2 0, hP 3 2, hP 3 1, hP 2 1]

theorem eq_zero_of_valuation_lem_33 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub,
      Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h0, h1, ?_⟩
  have h := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one, zero_sub,
    Nat.cast_ofNat] at h
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact h

theorem le_of_valuation_lem_59 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) (a : F) : w (δ (-a) + δ a) ≤ w 2 * w a := by
  have hm := (eq_zero_of_valuation_lem_33 hδ).2.2
  have h : w (δ (-a) + δ a - a * δ (-1)) ≤ w 2 * w a := by
    have h' := hδ.mul (-1) a
    simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul, sub_neg_eq_add,
      Nat.cast_ofNat] at h'
    exact h'
  have e : δ (-a) + δ a = (δ (-a) + δ a - a * δ (-1)) + a * δ (-1) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le h ?_)
  rw [Valuation.map_mul, mul_comm]
  exact mul_le_mul_left hm _

theorem le_of_valuation_lem_418 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) (a : F) (ha : a ≠ 0) : w (a⁻¹ * δ a + a * δ a⁻¹) ≤ w 2 := by
  have h1 := (eq_zero_of_valuation_lem_33 hδ).2.1
  have hw : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have h : w (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) ≤ w 2 := by
    have h' := hδ.mul a⁻¹ a
    simp only [inv_mul_cancel₀ ha, map_inv₀, inv_mul_cancel₀ hw, mul_one, Nat.cast_ofNat] at h'
    exact h'
  have e : a⁻¹ * δ a + a * δ a⁻¹ = δ 1 - (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le h1 h)

theorem le_of_valuation_lem_366 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) (a b : F) (ha : a ≠ 0) :
    w (δ b - b / a * δ a - a * δ (b / a)) ≤ w 2 * w b := by
  have h' := hδ.mul (b / a) a
  rw [← Valuation.map_mul, div_mul_cancel₀ b ha] at h'
  simp only [Nat.cast_ofNat] at h'
  exact h'

theorem eq_of_derivation_lem_600 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g := by
  unfold aux_sym_4775 symbol
  ring

theorem le_of_valuation_derivation_lem_345 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (aux_sym_4775 D δ (-a) (-b) - aux_sym_4775 D δ a b) ≤ max (w (aux_sym_165 D a)) (w (aux_sym_165 D b)) := by
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 : w ((δ (-a) + δ a) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwa)]; exact le_of_valuation_lem_59 hδ a
  have e2 : w ((δ (-b) + δ b) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact le_of_valuation_lem_59 hδ b
  have key : aux_sym_4775 D δ (-a) (-b) - aux_sym_4775 D δ a b =
      ((δ (-b) + δ b) / b * aux_sym_165 D a - (δ (-a) + δ a) / a * aux_sym_165 D b) / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165
    simp only [map_neg]
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e1 (le_max_right _ _)

theorem le_of_valuation_derivation_lem_217 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (aux_sym_4775 D δ a⁻¹ (b / a) + aux_sym_4775 D δ a b) ≤ max (w (aux_sym_165 D a)) (w (aux_sym_165 D b)) := by
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 := le_of_valuation_lem_418 hδ a ha
  have e2 : w ((δ b - b / a * δ a - a * δ (b / a)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact le_of_valuation_lem_366 hδ a b ha
  have key : aux_sym_4775 D δ a⁻¹ (b / a) + aux_sym_4775 D δ a b =
      ((a⁻¹ * δ a + a * δ a⁻¹) * (aux_sym_165 D b - aux_sym_165 D a) -
        (δ b - b / a * δ a - a * δ (b / a)) / b * aux_sym_165 D a) / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [Derivation.leibniz_inv, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    generalize δ (b / a) = t1
    generalize δ a⁻¹ = t2
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' e1 ((Valuation.map_sub _ _ _).trans (max_comm _ _).le)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)

theorem aux_le_lem_2994 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem eq_of_valuation_lem_483 {F : Type} [Field F] (w : Valuation F Γ) (a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) : w (a1 * a3 * Z) / w a2 ^ 2 = w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a1 * a3 * Z / a2 ^ 2 = a1 / a2 * (a3 / a2) * Z by
    ring, map_mul, map_mul, map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem eq_of_valuation_lem_222 {F : Type} [Field F] (w : Valuation F Γ) (a0 a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    w (a0 * a1 * a2 * a3 * Z) / w a2 ^ 4 = w (a0 / a2) * w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a0 * a1 * a2 * a3 * Z / a2 ^ 4 =
    a0 / a2 * (a1 / a2) * (a3 / a2) * Z by field_simp, map_mul, map_mul, map_mul,
    map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem eq_of_valuation_derivation_lem_218 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (a0 a1 a2 a3 : F)
    (hb : ∏ i, b i = a0 * a1 * a2 * a3) (hn : aux_sym_4 w b = w a2) (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    aux_sym_7353 D w δ b = w (a0 / a2) * w (a1 / a2) * w (aux_sym_4775 D δ (b 1 / b 3) (b 2 / b 3)) ^ 7 := by
  unfold aux_sym_7353
  rw [hb, hn, eq_of_valuation_lem_222 w _ _ _ _ _ h2 h32, map_pow]

theorem aux_eq_lem_3386 {F : Type} (b : Fin 4 → F) :
    aux_sym_648 b = b ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) := by
  funext k
  fin_cases k <;> rfl

theorem le_of_valuation_derivation_lem_422 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) :
    ((w (a 0 + a 1) / aux_sym_4 w a) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w a ^ 2 / aux_sym_43 w a ^ 5) ^ 7 ≤
      aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ a ∧ aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ a ^ 14 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ a := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
  exact ⟨le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_right _ _)⟩

theorem aux_le_lem_6800 (aux_sym_6612 r1 μ β E A B aux_sym_1681 J R : Γ) (hμ : μ ≠ 0)
    (h0 : aux_sym_6612 ≤ 1) (h1 : r1 ≤ 1) (h_step_18758 : aux_sym_6612 ≤ μ) (h_step_29418 : r1 ≤ μ) (hβ : μ ≤ β)
    (hA : r1 * A ^ 7 ≤ E) (hB : aux_sym_6612 * B ^ 7 ≤ E) (aux_sym_5952 : J ≤ max aux_sym_1681 (max A B))
    (hR1 : (β ^ 7 * E ^ 2 / μ ^ 5) ^ 7 ≤ R) (h_step_2433 : (aux_sym_6612 * r1 * aux_sym_1681 ^ 7) ^ 14 ≤ R) :
    (aux_sym_6612 ^ 8 * r1 ^ 2 * max J (max A B) ^ 14) ^ 7 ≤ R := by
  have hp : ∀ x : Γ, (x ^ 7) ^ 2 = x ^ 14 := fun x => by rw [← pow_mul]
  have h_step_21241 : aux_sym_6612 ^ 8 ≤ aux_sym_6612 ^ 2 := by
    rw [show aux_sym_6612 ^ 8 = aux_sym_6612 ^ 2 * aux_sym_6612 ^ 6 by rw [← pow_add]]
    exact mul_le_of_le_one_right' (pow_le_one' h0 6)
  have aux_sym_5944 : max J (max A B) ≤ max aux_sym_1681 (max A B) := max_le aux_sym_5952 (le_max_right _ _)
  have h_step_53620 : μ ^ 2 * E ^ 2 ≤ β ^ 7 * E ^ 2 / μ ^ 5 := by
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hμ)), mul_right_comm, ← pow_add]
    exact mul_le_mul_left (pow_le_pow_left' hβ 7) _
  have key : aux_sym_6612 ^ 8 * r1 ^ 2 * max J (max A B) ^ 14 ≤
      max (β ^ 7 * E ^ 2 / μ ^ 5) ((aux_sym_6612 * r1 * aux_sym_1681 ^ 7) ^ 2) := by
    refine (mul_le_mul_right (pow_le_pow_left' aux_sym_5944 14) _).trans ?_
    rcases max_choice aux_sym_1681 (max A B) with h | h <;> rw [h]
    · refine le_max_of_le_right ?_
      rw [mul_pow, mul_pow, hp]
      exact mul_le_mul_left (mul_le_mul_left h_step_21241 _) _
    · refine le_max_of_le_left (le_trans ?_ h_step_53620)
      rcases max_choice A B with h' | h' <;> rw [h']
      · calc aux_sym_6612 ^ 8 * r1 ^ 2 * A ^ 14 = aux_sym_6612 ^ 8 * (r1 * A ^ 7) ^ 2 := by
              rw [mul_assoc, mul_pow, hp]
          _ ≤ μ ^ 2 * E ^ 2 :=
              mul_le_mul' (h_step_21241.trans (pow_le_pow_left' h_step_18758 2)) (pow_le_pow_left' hA 2)
      · calc aux_sym_6612 ^ 8 * r1 ^ 2 * B ^ 14 = (aux_sym_6612 ^ 6 * r1 ^ 2) * (aux_sym_6612 * B ^ 7) ^ 2 := by
              rw [mul_pow, hp, show aux_sym_6612 ^ 8 = aux_sym_6612 ^ 6 * aux_sym_6612 ^ 2 by rw [← pow_add]]; ac_rfl
          _ ≤ μ ^ 2 * E ^ 2 := by
              refine mul_le_mul' ?_ (pow_le_pow_left' hB 2)
              exact (mul_le_of_le_one_left' (pow_le_one' h0 6)).trans (pow_le_pow_left' h_step_29418 2)
  rcases max_choice (β ^ 7 * E ^ 2 / μ ^ 5) ((aux_sym_6612 * r1 * aux_sym_1681 ^ 7) ^ 2) with h | h <;> rw [h] at key
  · exact (pow_le_pow_left' key 7).trans hR1
  · calc _ ≤ ((aux_sym_6612 * r1 * aux_sym_1681 ^ 7) ^ 2) ^ 7 := pow_le_pow_left' key 7
      _ = (aux_sym_6612 * r1 * aux_sym_1681 ^ 7) ^ 14 := by rw [← pow_mul]
      _ ≤ R := h_step_2433

theorem le_of_valuation_derivation_lem_269 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v a : Fin 4 → F) (R aux_sym_1681 J : Γ)
    (aux_sym_6589 : ∀ i, v i ≠ 0) (h_step_41092 : w (v 0) ≤ w (v 2)) (h_step_40022 : w (v 1) ≤ w (v 2))
    (h_step_27707 : w (v 3) = w (v 2)) (hna : aux_sym_4 w a = w (v 2))
    (hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w a = aux_sym_5167.aux_sym_6426.aux_sym_2 D w v) (h_step_48919 : aux_sym_4 w v = w (v 2))
    (hm0 : w (v 0) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hm1 : w (v 1) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hbe : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≤ w (a 0 + a 1))
    (hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ a = w (v 0 / v 2) * w (v 1 / v 2) * aux_sym_1681 ^ 7)
    (aux_sym_5952 : J ≤ max aux_sym_1681 (max (w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 0 / v 3)))))
    (hR : R = aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ a) :
    (w (v 0 / v 2) ^ 8 * w (v 1 / v 2) ^ 2 *
      max J (max (w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 0 / v 3)))) ^ 14) ^ 7 ≤ R := by
  have hnz : w (v 2) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_6589 2)
  have h_step_51707 : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≠ 0 := by
    intro h; rw [h] at hm0
    exact (Valuation.ne_zero_iff w).2 (aux_sym_6589 0) (le_antisymm hm0 zero_le)
  have aux_sym_9897 : aux_sym_43 w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / w (v 2) := by
    rw [aux_sym_43, hna]
  have hr0 : w (v 0 / v 2) = w (v 0) / w (v 2) := map_div₀ _ _ _
  have hr1 : w (v 1 / v 2) = w (v 1) / w (v 2) := map_div₀ _ _ _
  have h_step_51960 : aux_sym_5167.aux_sym_6426.pp D w v 1 3 = w (v 1 / v 2) * w (aux_sym_165 D (v 1 / v 3)) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.pp; rw [h_step_48919, eq_of_valuation_lem_483 w _ _ _ _ (aux_sym_6589 2) h_step_27707, map_pow]
  have h_step_46834 : aux_sym_5167.aux_sym_6426.pp D w v 0 3 = w (v 0 / v 2) * w (aux_sym_165 D (v 0 / v 3)) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.pp; rw [h_step_48919, eq_of_valuation_lem_483 w _ _ _ _ (aux_sym_6589 2) h_step_27707, map_pow]
  have hE : ∀ i j, aux_sym_5167.aux_sym_6426.pp D w v i j ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w a := fun i j => by
    rw [hep]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w v c.1 c.2)
      (Finset.mem_univ (i, j))
  have hz := le_of_valuation_derivation_lem_422 D w δ a
  refine aux_le_lem_6800 _ _ (aux_sym_43 w a) (w (a 0 + a 1) / aux_sym_4 w a) (aux_sym_5167.aux_sym_6426.aux_sym_2 D w a) _ _ aux_sym_1681 J R
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ aux_sym_5952 ?_ ?_
  · rw [aux_sym_9897]; exact div_ne_zero h_step_51707 hnz
  · rw [hr0, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact h_step_41092
  · rw [hr1, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact h_step_40022
  · rw [hr0, aux_sym_9897]; exact aux_le_lem_2994 hm0
  · rw [hr1, aux_sym_9897]; exact aux_le_lem_2994 hm1
  · rw [aux_sym_9897, hna]; exact aux_le_lem_2994 hbe
  · rw [← h_step_51960]; exact hE 1 3
  · rw [← h_step_46834]; exact hE 0 3
  · rw [hR]; exact hz.1
  · rw [hR, ← hjs]; exact hz.2

theorem le_of_derivation_lem_58 (hA : aux_sym_9507) (hS : auxDef_180) (hN : auxDef_8159) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ aux_sym_7087 D (S.w d) (aux_sym_7863 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < aux_sym_4 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = aux_sym_4 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = aux_sym_4 (S.w d) (u ∘ σ))
    (h_step_48525 : (∀ i, ¬ aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i (u ∘ σ)))) (h_step_51736 : S.aux_sym_6643 ((u ∘ σ) 0) < aux_sym_4 S.aux_sym_6643 (u ∘ σ)) (h2' : S.aux_sym_6643 ((u ∘ σ) 2) = aux_sym_4 S.aux_sym_6643 (u ∘ σ)) (h_step_54981 : S.aux_sym_6643 ((u ∘ σ) 3) = aux_sym_4 S.aux_sym_6643 (u ∘ σ))
    (hz : auxDef_5698 D S.aux_sym_6643 u) :
    aux_sym_344 S.aux_sym_6643 u (((u ∘ σ) 0 * aux_sym_260 D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3) * aux_sym_9676 D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * aux_sym_260 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3) * aux_sym_9676 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have aux_sym_4595 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have aux_sym_6589 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) := of_derivation_lem_164 hu σ
  have h_step_9813 := (hS K F D u hu S.aux_sym_6643 S.δ0 q0 aux_sym_4595 S.aux_sym_1668 aux_sym_2439).2.1
  have h_step_33388 : aux_sym_5734 D S.aux_sym_6643 S.δ0 (u ∘ σ) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := h_step_9813 σ
  have h_step_10213 : ∀ τ : Perm (Fin 4), aux_sym_5734 D S.aux_sym_6643 S.δ0 ((u ∘ σ) ∘ τ) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u :=
    fun τ => h_step_9813 (τ.trans σ)
  have h_step_50960 : aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u = aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 (u ∘ σ) :=
    (eq_of_valuation_derivation_lem_180 D S.aux_sym_6643 u σ).symm
  have aux_sym_8200 : ∏ i, u i = (u ∘ σ) 0 * (u ∘ σ) 1 * (u ∘ σ) 2 * (u ∘ σ) 3 := by
    rw [← Equiv.prod_comp σ u]; exact Fin.prod_univ_four _
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  obtain ⟨i, hi⟩ := hz
  have h_step_28093 : aux_sym_7863 i u = (u ∘ σ) ∘ ⇑((Equiv.swap 1 i.succ).trans σ.symm) := by
    funext x; simp [aux_sym_7863]
  rw [h_step_28093, h_step_50960] at hi
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 at hi
  simp only [eq_of_valuation_derivation_lem_314 D S.aux_sym_6643 (u ∘ σ) ((Equiv.swap 1 i.succ).trans σ.symm)] at hi
  have h_step_22640 : ((Equiv.swap 1 i.succ).trans σ.symm) 0 = 0 := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm,
      Equiv.symm_apply_eq, hσ]
  have hcases := aux_lt_lem_871 (aux_sym_5167.aux_sym_6426.pp D S.aux_sym_6643 (u ∘ σ))
    (eq_of_valuation_derivation_lem_229 D S.aux_sym_6643 (u ∘ σ) aux_sym_6589.ne) _ h_step_22640 _ hi
  clear hi h_step_28093 h_step_22640
  generalize u ∘ σ = v at *
  have aux_sym_8036 := aux_sym_6589.ne
  have h_step_15702 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).2 two_ne_zero
  have h_step_48919 : aux_sym_4 S.aux_sym_6643 v = S.aux_sym_6643 (v 2) := h2'.symm
  have h_step_27707 : S.aux_sym_6643 (v 3) = S.aux_sym_6643 (v 2) := h_step_54981.trans h2'.symm
  have hnz : S.aux_sym_6643 (v 2) ≠ 0 := (Valuation.ne_zero_iff _).2 (aux_sym_8036 2)
  have hle : ∀ k, S.aux_sym_6643 (v k) ≤ S.aux_sym_6643 (v 2) := fun k => by
    rw [← h_step_48919]; exact Finset.le_sup (f := fun i => S.aux_sym_6643 (v i)) (Finset.mem_univ k)
  have hx0 : S.aux_sym_6643 (v 0) < S.aux_sym_6643 (v 2) := by rw [← h_step_48919]; exact h_step_51736
  have s1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have aux_sym_7098 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hhf : ∀ δ qq, aux_sym_260 D δ qq (v ∘ Equiv.swap 0 2) =
      aux_sym_198 D δ qq (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ qq; simp only [aux_sym_260, Function.comp_apply, s1, s2, aux_sym_7098, neg_div]
  have h_step_7479 : v 1 / v 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_35178 : v 0 / v 3 ≠ 0 := div_ne_zero (aux_sym_8036 0) (aux_sym_8036 3)
  have h_step_3475 := hA.2.2.2 K F D u hu S q0 q hB aux_sym_2439 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.2 h_step_7479) (neg_ne_zero.2 h_step_35178)
  rw [hhf, hhf]
  generalize aux_sym_198 D S.δ0 q0 (-(v 1 / v 3)) (-(v 0 / v 3)) = H0 at h_step_3475 ⊢
  generalize aux_sym_198 D (S.δ d) (q d) (-(v 1 / v 3)) (-(v 0 / v 3)) = aux_sym_8701 at h_step_3475 ⊢
  generalize aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2 = c
  have aux_sym_2965 : size D S.aux_sym_6643 S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      max (S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (aux_sym_165 D (v 0 / v 3)))) := by
    simp only [size, eq_of_derivation_lem_407]
  have hY : S.aux_sym_6643 (H0 - aux_sym_8701) ≤ S.aux_sym_6643 2 * (max (S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (aux_sym_165 D (v 0 / v 3))))) ^ 2 := by
    rw [Valuation.map_sub_swap, ← aux_sym_2965]; exact h_step_3475
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z, Z = max (S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (aux_sym_165 D (v 0 / v 3)))) := ⟨_, rfl⟩
  rw [← aux_sym_5944] at hY
  have hX : (∏ i, u i) ^ 2 * ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * aux_sym_8701 / v 2 ^ 2 + c)) ^ 7 / u 0 =
      (v 0 / v 2) ^ 8 * (v 1 / v 2) ^ 2 * (v 3 / v 2) ^ 2 * (H0 - aux_sym_8701) ^ 7 := by
    have := aux_sym_8036 0; have := aux_sym_8036 1; have := aux_sym_8036 2; have := aux_sym_8036 3
    rw [aux_sym_8200, hu0, show (v 0 * H0 / v 2 ^ 2 + c) - (v 0 * aux_sym_8701 / v 2 ^ 2 + c) =
      v 0 * (H0 - aux_sym_8701) / v 2 ^ 2 by ring]
    field_simp
  have h_step_12490 : S.aux_sym_6643 (v 3 / v 2) = 1 := by rw [map_div₀, h_step_27707, div_self hnz]
  have h_step_13830 : aux_sym_344 S.aux_sym_6643 u ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * aux_sym_8701 / v 2 ^ 2 + c)) ≤
      S.aux_sym_6643 2 ^ 49 * (S.aux_sym_6643 (v 0 / v 2) ^ 8 * S.aux_sym_6643 (v 1 / v 2) ^ 2 * Z ^ 14) ^ 7 := by
    unfold aux_sym_344
    rw [hX, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h_step_12490, one_pow,
      mul_one]
    calc _ ≤ (S.aux_sym_6643 (v 0 / v 2) ^ 8 * S.aux_sym_6643 (v 1 / v 2) ^ 2 * (S.aux_sym_6643 2 * Z ^ 2) ^ 7) ^ 7 := by
          gcongr
      _ = _ := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]; ac_rfl
  refine h_step_13830.trans (mul_le_mul_right ?_ _)
  rw [aux_sym_5944]
  have h_step_6853 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
      max (S.aux_sym_6643 (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 0 / v 3)))
        (max (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (aux_sym_165 D (v 0 / v 3)))) := by
    have e := le_of_valuation_derivation_lem_345 D S.aux_sym_1668 (v 1 / v 3) (v 0 / v 3) h_step_7479 h_step_35178 h_step_15702
    rw [show aux_sym_4775 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      (aux_sym_4775 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) - aux_sym_4775 D S.δ0 (v 1 / v 3) (v 0 / v 3)) +
        aux_sym_4775 D S.δ0 (v 1 / v 3) (v 0 / v 3) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
  rcases hcases with hc | hc | hc
  ·
    have h_step_55853 : ¬ aux_sym_5167.aux_sym_6426.aux_sym_7087 D S.aux_sym_6643 v := by
      have h := h_step_48525 0
      rwa [show aux_sym_7863 0 v = v by funext x; simp [aux_sym_7863]] at h
    have hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 v < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 v := hc
    have hR := (hS K F D v aux_sym_6589 S.aux_sym_6643 S.δ0 q0 aux_sym_4595 S.aux_sym_1668 aux_sym_2439).2.2 hnn
    have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D S.aux_sym_6643 S.δ0 v = S.aux_sym_6643 (v 0 / v 2) * S.aux_sym_6643 (v 1 / v 2) *
        S.aux_sym_6643 (aux_sym_4775 D S.δ0 (v 3 / v 1) (v 0 / v 1)) ^ 7 := by
      rw [aux_sym_5167.aux_sym_6426.aux_sym_6248, if_neg h_step_55853, if_neg (ne_of_lt h_step_51736),
        eq_of_valuation_derivation_lem_218 D S.aux_sym_6643 S.δ0 (aux_sym_648 v) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (aux_sym_8036 2) h_step_27707]
      · rfl
      · rw [Fin.prod_univ_four]; show v 2 * v 3 * v 0 * v 1 = _; ring
      · rw [aux_eq_lem_3386, eq_of_valuation_lem_10, h_step_48919]
    have aux_sym_5952 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.aux_sym_6643 (aux_sym_4775 D S.δ0 (v 3 / v 1) (v 0 / v 1)))
          (max (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (aux_sym_165 D (v 0 / v 3)))) := by
      have e := le_of_valuation_derivation_lem_217 D S.aux_sym_1668 (v 1 / v 3) (v 0 / v 3) h_step_7479 h_step_35178 h_step_15702
      have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
      have e2 : v 0 / v 3 / (v 1 / v 3) = v 0 / v 1 := by
        rw [div_div_div_cancel_right₀ (aux_sym_8036 3)]
      rw [e1, e2] at e
      refine h_step_6853.trans (max_le ?_ (le_max_right _ _))
      rw [show aux_sym_4775 D S.δ0 (v 1 / v 3) (v 0 / v 3) =
        (aux_sym_4775 D S.δ0 (v 3 / v 1) (v 0 / v 1) + aux_sym_4775 D S.δ0 (v 1 / v 3) (v 0 / v 3)) -
          aux_sym_4775 D S.δ0 (v 3 / v 1) (v 0 / v 1) by ring]
      refine (Valuation.map_sub _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
    have hbe : min (max (S.aux_sym_6643 (v 0)) (S.aux_sym_6643 (v 1))) (max (S.aux_sym_6643 (v 2)) (S.aux_sym_6643 (v 3))) ≤
        S.aux_sym_6643 (v 0 + v 1) := by
      refine (min_le_left _ _).trans ?_
      have hN : ¬ (S.aux_sym_6643 (v 0 + v 1) < S.aux_sym_6643 (v 1) ∧ S.aux_sym_6643 (v 0 + v 1) < S.aux_sym_6643 (v 3)) :=
        fun h => h_step_55853 (by unfold aux_sym_5167.aux_sym_6426.aux_sym_7087; exact ⟨hnn, h⟩)
      rcases not_and_or.1 hN with h | h
      · rw [not_lt] at h
        refine max_le ?_ h
        have e : v 0 = (v 0 + v 1) - v 1 := by ring
        exact (congrArg S.aux_sym_6643 e).trans_le ((Valuation.map_sub _ _ _).trans (max_le le_rfl h))
      · rw [not_lt, h_step_27707] at h
        exact max_le ((hle 0).trans h) ((hle 1).trans h)
    rw [← h_step_33388, hR]
    exact le_of_valuation_derivation_lem_269 D S.aux_sym_6643 S.δ0 v v _ _ _ aux_sym_8036 hx0.le (hle 1) h_step_27707 h_step_48919 rfl h_step_48919
      (le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _)))
      (le_min (le_max_right _ _) ((hle 1).trans (le_max_left _ _))) hbe hjs aux_sym_5952 rfl
  ·
    obtain ⟨τ, t0, t1, t2, aux_sym_9222⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1 ∧ τ 3 = 3 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 2 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 0 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 1 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 3 := by simp [aux_sym_9222]
    have hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 (v ∘ τ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 (v ∘ τ) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      rw [eq_of_valuation_derivation_lem_314, eq_of_valuation_derivation_lem_314, eq_of_valuation_derivation_lem_180, t0, t1, t2, aux_sym_9222]; exact hc
    have hR := (hS K F D (v ∘ τ) (of_derivation_lem_164 aux_sym_6589 τ) S.aux_sym_6643 S.δ0 q0 aux_sym_4595 S.aux_sym_1668 aux_sym_2439).2.2 hnn
    have hsum : S.aux_sym_6643 ((v ∘ τ) 0 + (v ∘ τ) 1) = S.aux_sym_6643 (v 2) := by
      rw [a0, a1]; exact Valuation.map_add_eq_of_lt_left S.aux_sym_6643 hx0
    have h_step_55853 : ¬ aux_sym_5167.aux_sym_6426.aux_sym_7087 D S.aux_sym_6643 (v ∘ τ) := by
      intro hN
      unfold aux_sym_5167.aux_sym_6426.aux_sym_7087 at hN
      have h := hN.2.1
      rw [hsum, a1] at h
      exact absurd h (not_lt.2 hx0.le)
    have hna : aux_sym_4 S.aux_sym_6643 (v ∘ τ) = S.aux_sym_6643 (v 2) := by rw [eq_of_valuation_lem_10, h_step_48919]
    have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D S.aux_sym_6643 S.δ0 (v ∘ τ) = S.aux_sym_6643 (v 0 / v 2) * S.aux_sym_6643 (v 1 / v 2) *
        S.aux_sym_6643 (aux_sym_4775 D S.δ0 (v 0 / v 3) (v 1 / v 3)) ^ 7 := by
      rw [aux_sym_5167.aux_sym_6426.aux_sym_6248, if_neg h_step_55853, if_pos (by rw [a0, hna]),
        eq_of_valuation_derivation_lem_218 D S.aux_sym_6643 S.δ0 (v ∘ τ) (v 0) (v 1) (v 2) (v 3) ?_ hna (aux_sym_8036 2) h_step_27707, a1, a2, a3]
      rw [show ∏ i, (v ∘ τ) i = ∏ i, v (τ i) from rfl, Equiv.prod_comp τ v, Fin.prod_univ_four]
    have aux_sym_5952 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.aux_sym_6643 (aux_sym_4775 D S.δ0 (v 0 / v 3) (v 1 / v 3)))
          (max (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (aux_sym_165 D (v 0 / v 3)))) := by
      rwa [eq_of_derivation_lem_600 D S.δ0 (v 0 / v 3), Valuation.map_neg]
    rw [← h_step_10213 τ, hR]
    refine le_of_valuation_derivation_lem_269 D S.aux_sym_6643 S.δ0 v (v ∘ τ) _ _ _ aux_sym_8036 hx0.le (hle 1) h_step_27707 hna
      (eq_of_valuation_derivation_lem_180 D S.aux_sym_6643 v τ) h_step_48919 ?_ ?_ ?_ hjs aux_sym_5952 rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_right _ _) ((hle 0).trans (h_step_27707 ▸ le_max_right _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (le_max_left _ _)) (le_max_left _ _)
    · rw [hsum, a0, a1]
      exact (min_le_left _ _).trans (max_le le_rfl (hle 0))
  ·
    obtain ⟨τ, t0, t1, t2, aux_sym_9222⟩ : ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ τ 1 = 3 ∧ τ 2 = 2 ∧ τ 3 = 1 :=
      ⟨Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 0 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 3 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 2 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 1 := by simp [aux_sym_9222]
    have hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D S.aux_sym_6643 (v ∘ τ) < aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 (v ∘ τ) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      rw [eq_of_valuation_derivation_lem_314, eq_of_valuation_derivation_lem_314, eq_of_valuation_derivation_lem_180, t0, t1, t2, aux_sym_9222]; exact hc
    have hR := (hS K F D (v ∘ τ) (of_derivation_lem_164 aux_sym_6589 τ) S.aux_sym_6643 S.δ0 q0 aux_sym_4595 S.aux_sym_1668 aux_sym_2439).2.2 hnn
    have hsum : S.aux_sym_6643 ((v ∘ τ) 0 + (v ∘ τ) 1) = S.aux_sym_6643 (v 2) := by
      rw [a0, a1, Valuation.map_add_eq_of_lt_right S.aux_sym_6643
        (show S.aux_sym_6643 (v 0) < S.aux_sym_6643 (v 3) by rw [h_step_27707]; exact hx0), h_step_27707]
    have h_step_55853 : ¬ aux_sym_5167.aux_sym_6426.aux_sym_7087 D S.aux_sym_6643 (v ∘ τ) := by
      intro hN
      unfold aux_sym_5167.aux_sym_6426.aux_sym_7087 at hN
      have h := hN.2.1
      rw [hsum, a1, h_step_27707] at h
      exact lt_irrefl _ h
    have hna : aux_sym_4 S.aux_sym_6643 (v ∘ τ) = S.aux_sym_6643 (v 2) := by rw [eq_of_valuation_lem_10, h_step_48919]
    have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D S.aux_sym_6643 S.δ0 (v ∘ τ) = S.aux_sym_6643 (v 0 / v 2) * S.aux_sym_6643 (v 1 / v 2) *
        S.aux_sym_6643 (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
      rw [aux_sym_5167.aux_sym_6426.aux_sym_6248, if_neg h_step_55853, if_neg (by rw [a0, hna]; exact ne_of_lt hx0),
        eq_of_valuation_derivation_lem_218 D S.aux_sym_6643 S.δ0 (aux_sym_648 (v ∘ τ)) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (aux_sym_8036 2) h_step_27707]
      · show _ * _ * S.aux_sym_6643 (aux_sym_4775 D S.δ0 ((v ∘ τ) 3 / (v ∘ τ) 1) ((v ∘ τ) 0 / (v ∘ τ) 1)) ^ 7 = _
        rw [a0, a1, a3]
      · rw [Fin.prod_univ_four]
        show (v ∘ τ) 2 * (v ∘ τ) 3 * (v ∘ τ) 0 * (v ∘ τ) 1 = _
        rw [a0, a1, a2, a3]; ring
      · rw [aux_eq_lem_3386, eq_of_valuation_lem_10, hna]
    rw [← h_step_10213 τ, hR]
    refine le_of_valuation_derivation_lem_269 D S.aux_sym_6643 S.δ0 v (v ∘ τ) _ _ _ aux_sym_8036 hx0.le (hle 1) h_step_27707 hna
      (eq_of_valuation_derivation_lem_180 D S.aux_sym_6643 v τ) h_step_48919 ?_ ?_ ?_ hjs (h_step_6853) rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (h_step_27707 ▸ le_max_right _ _)) (le_max_right _ _)
    · rw [hsum, a0, a1, h_step_27707]
      exact (min_le_left _ _).trans (max_le (hle 0) le_rfl)

theorem eq_of_valuation_lem_452 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : aux_sym_4 w (u ∘ τ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem eq_of_valuation_derivation_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, eq_of_valuation_lem_452, Function.comp]

theorem eq_of_valuation_derivation_lem_243 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ τ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_14]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [eq_of_valuation_derivation_lem_14] using this

theorem eq_of_derivation_lem_667 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : aux_sym_165 D x⁻¹ = -aux_sym_165 D x := by
  by_cases hx : x = 0
  · simp [aux_sym_165, hx]
  · simp only [aux_sym_165, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem eq_of_valuation_derivation_lem_353 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], eq_of_derivation_lem_667,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem aux_sym_6558 (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem of_valuation_derivation_lem_21 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    auxDef_5698 D w (u ∘ τ) → auxDef_5698 D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with h_step_44124
  have hρ : aux_sym_7863 i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [aux_sym_7863, ρ]
  have h_step_22640 : ρ 0 = 0 := by
    simp only [h_step_44124, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have aux_sym_8036 : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := h_step_22640 ▸ aux_sym_8036 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, eq_of_valuation_derivation_lem_243] at hi
  have e1 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_6, eq_of_valuation_derivation_lem_14, h_step_22640]
  have e2 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : aux_sym_7863 j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_6, eq_of_valuation_derivation_lem_14, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have aux_sym_7858 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 j u) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases aux_sym_6558 (ρ 1) (ρ 2) (ρ 3) h1 (h_step_22640 ▸ aux_sym_8036 2 0 (by decide))
      (h_step_22640 ▸ aux_sym_8036 3 0 (by decide)) (aux_sym_8036 1 2 (by decide)) (aux_sym_8036 1 3 (by decide))
      (aux_sym_8036 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, eq_of_valuation_derivation_lem_353 D w u (swap 1 (ρ 1) 3)]
  rw [aux_sym_7858]
  exact hi

theorem le_of_valuation_derivation_lem_323 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (aux_sym_4775 D δ (-x) (-y)) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have aux_sym_6035 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, aux_sym_6035, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with aux_sym_5187
  have key : aux_sym_4775 D δ (-x) (-y) = aux_sym_4775 D δ x y + ((e2 / y) * aux_sym_165 D x - (e1 / x) * aux_sym_165 D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [aux_sym_5187]; ring
    simp only [aux_sym_4775, symbol, aux_sym_165, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (aux_sym_165 D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (aux_sym_165 D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem of_derivation_lem_60 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (π : Perm (Fin 4)) : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ π) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp π u
  ne i := hu.ne (π i)
  off i j hij := hu.off (π i) (π j) (π.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem eq_of_derivation_lem_152 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  unfold aux_sym_198 aux_sym_4775 symbol
  ring

theorem eq_of_derivation_lem_464 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g := by
  unfold aux_sym_4775 symbol
  ring

theorem eq_of_derivation_lem_259 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  simp only [aux_sym_165, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_251 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    (g h : F) : w (aux_sym_198 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hr : ∀ z : F, w (q z / z ^ 2) ≤ 1 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have hz' : 0 < w z ^ 2 := by
        have : w z ≠ 0 := by simpa using hz
        exact pow_pos (zero_lt_iff.mpr this) 2
      rw [Valuation.map_div, map_pow, div_le_iff₀ hz', one_mul]
      exact hq z
  have sj : w (aux_sym_4775 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have sg : w (aux_sym_165 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have sh : w (aux_sym_165 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  have t1 : w (aux_sym_4775 D δ g h ^ 2) ≤ size D w δ g h ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le sj 2
  have t2 : ∀ a b : F, w (aux_sym_165 D b) ≤ size D w δ g h →
      w (q a / a ^ 2 * aux_sym_165 D b ^ 2) ≤ size D w δ g h ^ 2 := by
    intro a b hb
    rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hr a) (pow_le_pow_left₀ zero_le hb 2)
      _ = _ := one_mul _
  have aux_sym_8421 : w (aux_sym_165 D g * aux_sym_165 D h) ≤ size D w δ g h ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' sg sh
  unfold aux_sym_198
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le t1 (t2 g h sh))) (t2 h g sg))) aux_sym_8421)


theorem le_of_derivation_lem_5 (hA : aux_sym_9507) (hS : auxDef_180) (hN : auxDef_8159) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ aux_sym_7087 D (S.w d) (aux_sym_7863 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < aux_sym_4 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = aux_sym_4 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = aux_sym_4 (S.w d) (u ∘ σ))
    (h_step_48525 : (∀ i, ¬ aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i (u ∘ σ)))) (h_step_51736 : S.aux_sym_6643 ((u ∘ σ) 0) = aux_sym_4 S.aux_sym_6643 (u ∘ σ)) (h2' : S.aux_sym_6643 ((u ∘ σ) 2) = aux_sym_4 S.aux_sym_6643 (u ∘ σ)) (h_step_54981 : S.aux_sym_6643 ((u ∘ σ) 3) = aux_sym_4 S.aux_sym_6643 (u ∘ σ))
    (hz : ¬ auxDef_5698 D S.aux_sym_6643 u) :
    aux_sym_344 S.aux_sym_6643 u ((aux_sym_260 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * aux_sym_260 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3) * aux_sym_9676 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have h_step_2653 := hS K F D u hu S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439
  have h_step_34140 : aux_sym_4 S.aux_sym_6643 (u ∘ σ) = aux_sym_4 S.aux_sym_6643 u := eq_of_valuation_lem_452 _ _ _
  have aux_sym_6080 : ¬ auxDef_5698 D S.aux_sym_6643 (u ∘ σ) := fun h => hz (of_valuation_derivation_lem_21 D S.aux_sym_6643 u σ hσ h)
  have h_step_10213 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D S.aux_sym_6643 S.δ0 u = (max (aux_sym_5167.aux_sym_6426.aux_sym_2 D S.aux_sym_6643 (u ∘ σ))
      (Finset.univ.sup fun k => aux_sym_7353 D S.aux_sym_6643 S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← h_step_2653.2.1 σ]
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_5734, aux_sym_6080, ↓reduceDIte]
  set τ : Perm (Fin 4) := (swap 0 2).trans ((swap 0 1).trans σ) with hτ
  have h_step_45768 : aux_sym_4 S.aux_sym_6643 (u ∘ τ) = aux_sym_4 S.aux_sym_6643 u := eq_of_valuation_lem_452 _ _ _
  set v := u ∘ σ with aux_sym_6589
  have c0 : (u ∘ τ) 0 = v 2 := by simp [hτ, aux_sym_6589, swap_apply_def]
  have c1 : (u ∘ τ) 1 = v 0 := by simp [hτ, aux_sym_6589, swap_apply_def]
  have c2 : (u ∘ τ) 2 = v 1 := by simp [hτ, aux_sym_6589, swap_apply_def]
  have aux_sym_10146 : (u ∘ τ) 3 = v 3 := by simp [hτ, aux_sym_6589, swap_apply_def]
  set w := S.aux_sym_6643 with hw
  set N := aux_sym_4 w u with hN
  have h_step_49562 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have aux_sym_10642 : v 0 = u 0 := by simp [aux_sym_6589, hσ]
  have hw0 : w (v 0) = N := h_step_51736.trans h_step_34140
  have aux_sym_5848 : w (v 2) = N := h2'.trans h_step_34140
  have h_step_26305 : w (v 3) = N := h_step_54981.trans h_step_34140
  have aux_sym_6804 : N ≠ 0 := by rw [← hw0]; simpa using h_step_49562 0
  have h_step_7190 : 0 < N := zero_lt_iff.mpr aux_sym_6804
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    h_step_34140 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have aux_sym_8200 : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have aux_sym_2418 : P = N * w (v 1) * N * N := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0, aux_sym_5848, h_step_26305]
  have ha0 : v 1 / v 3 ≠ 0 := div_ne_zero (h_step_49562 1) (h_step_49562 3)
  have aux_sym_989 : v 0 / v 3 ≠ 0 := div_ne_zero (h_step_49562 0) (h_step_49562 3)
  set s := max (max (w (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 0 / v 3))) (w (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 2 / v 3))))
    (max (w (aux_sym_165 D (v 1 / v 3))) (max (w (aux_sym_165 D (v 0 / v 3))) (w (aux_sym_165 D (v 2 / v 3))))) with hs
  set M := max (aux_sym_5167.aux_sym_6426.aux_sym_2 D w v) (Finset.univ.sup fun k => aux_sym_7353 D w S.δ0 (v ∘ swap 0 k))
    with hM
  have h_step_55893 : w (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ≤ s := le_max_of_le_left (le_max_left _ _)
  have h_step_11734 : w (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ≤ s := le_max_of_le_left (le_max_right _ _)
  have aux_sym_6198 : w (aux_sym_165 D (v 1 / v 3)) ≤ s := le_max_of_le_right (le_max_left _ _)
  have aux_sym_6682 : w (aux_sym_165 D (v 0 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have sc : w (aux_sym_165 D (v 2 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_step_53470 : w (v 1) / N ≤ 1 := (div_le_iff₀ h_step_7190).2 (by simpa using hle 1)
  have aux_sym_4930 : ∀ i j, pp D w v i j ≤ M := fun i j => le_trans
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j)))
    (le_max_left _ _)
  have ta : P * w (aux_sym_165 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : pp D w v 1 3 = P * w (aux_sym_165 D (v 1 / v 3)) ^ 7 / N ^ 4 := by
      simp only [pp, map_mul, map_pow, h_step_34140, h_step_26305, aux_sym_2418]
      field_simp
    exact e ▸ aux_sym_4930 1 3
  have aux_sym_10779 : ∀ i : Fin 4, w (v i) = N → P * w (aux_sym_165 D (v i / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro i hi
    have e : P * w (aux_sym_165 D (v i / v 3)) ^ 7 / N ^ 4 = pp D w v i 3 * (w (v 1) / N) := by
      simp only [pp, map_mul, map_pow, h_step_34140, h_step_26305, hi, aux_sym_2418]
      field_simp
    rw [e]
    calc _ ≤ pp D w v i 3 * 1 := mul_le_mul' le_rfl h_step_53470
      _ ≤ M := by rw [mul_one]; exact aux_sym_4930 i 3
  have tb := aux_sym_10779 0 hw0
  have aux_sym_6077 := aux_sym_10779 2 aux_sym_5848
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have aux_sym_7098 : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have h_step_20272 : P * w (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : aux_sym_7353 D w S.δ0 (v ∘ swap 0 2) =
        P * w (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 := by
      simp only [aux_sym_7353, map_mul, map_pow, eq_of_valuation_lem_452, h_step_34140, Function.comp_apply, s1, s2, aux_sym_7098,
        Equiv.prod_comp, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup (f := fun k => aux_sym_7353 D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 2)
  have h_step_18937 : P * w (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : aux_sym_7353 D w S.δ0 v = P * w (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      simp only [aux_sym_7353, map_mul, map_pow, h_step_34140, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => aux_sym_7353 D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have hmax : ∀ x y : Γ, P * x ^ 7 / N ^ 4 ≤ M → P * y ^ 7 / N ^ 4 ≤ M →
      P * (max x y) ^ 7 / N ^ 4 ≤ M := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have aux_sym_7758 : P * s ^ 7 / N ^ 4 ≤ M :=
    hmax _ _ (hmax _ _ h_step_20272 h_step_18937) (hmax _ _ ta (hmax _ _ tb aux_sym_6077))
  have h_step_51348 : ∀ z : F, aux_sym_165 D (-z) = aux_sym_165 D z := fun z => by simp [aux_sym_165, neg_div_neg_eq]
  have h_step_46768 : size D w S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) ≤ s := by
    unfold size
    rw [h_step_51348, h_step_51348]
    exact max_le ((le_of_valuation_derivation_lem_323 D w S.δ0 (by simpa using S.aux_sym_1668) two _ _ ha0 aux_sym_989).trans
      (max_le h_step_55893 (max_le aux_sym_6198 aux_sym_6682))) (max_le aux_sym_6198 aux_sym_6682)
  have h_step_46259 : ∀ δ q, aux_sym_260 D δ q v = aux_sym_198 D δ q (-(v 1 / v 3)) (-(v 2 / v 3)) := by
    intro δ q
    simp only [aux_sym_260, neg_div]
  have h_step_28942 : ∀ δ q, aux_sym_260 D δ q (v ∘ swap 0 2) = aux_sym_198 D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ q
    simp only [aux_sym_260, Function.comp_apply, s1, s2, aux_sym_7098, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB aux_sym_2439 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.mpr ha0) (neg_ne_zero.mpr aux_sym_989)
  have h_step_14542 : w (aux_sym_260 D (S.δ d) (q d) (v ∘ swap 0 2) - aux_sym_260 D S.δ0 q0 (v ∘ swap 0 2)) ≤ w 2 * s ^ 2 := by
    rw [h_step_28942, h_step_28942]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h_step_46768 2))
  have hB0 : w (aux_sym_260 D S.δ0 q0 (v ∘ swap 0 2)) ≤ s ^ 2 := by
    rw [h_step_28942]
    exact (le_of_valuation_derivation_lem_251 D w S.δ0 q0 aux_sym_2439.bound _ _).trans (pow_le_pow_left₀ zero_le h_step_46768 2)
  have t1 : ((swap 0 1 : Perm (Fin 4))) 1 = 0 := by decide
  have t2 : ((swap 0 1 : Perm (Fin 4))) 2 = 2 := by decide
  have aux_sym_9222 : ((swap 0 1 : Perm (Fin 4))) 3 = 3 := by decide
  have aux_sym_5822 : aux_sym_260 D S.δ0 q0 (u ∘ τ) = aux_sym_260 D S.δ0 q0 (v ∘ swap 0 2) := by
    rw [h_step_28942]
    unfold aux_sym_260
    rw [c1, c2, aux_sym_10146, neg_div, neg_div]
    exact eq_of_derivation_lem_152 D _ _ _ _
  have aux_sym_878 : aux_sym_260 D S.δ0 q0 ((u ∘ τ) ∘ swap 0 1) = aux_sym_260 D S.δ0 q0 v := by
    rw [h_step_46259]
    unfold aux_sym_260
    simp only [Function.comp_apply, t1, t2, aux_sym_9222]
    rw [← Function.comp_apply (f := u) (g := τ), ← Function.comp_apply (f := u) (g := τ),
      ← Function.comp_apply (f := u) (g := τ), c0, c2, aux_sym_10146, neg_div, neg_div]
    exact eq_of_derivation_lem_152 D _ _ _ _
  have hK := hA.2.2.1 K F D (u ∘ τ) (of_derivation_lem_60 D u hu τ) w S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439
  have h_step_13488 : w ((u ∘ τ) 3) = aux_sym_4 w (u ∘ τ) := by rw [aux_sym_10146, h_step_45768, h_step_26305]
  have hK' := (hK h_step_13488).2
  rw [aux_sym_5822, aux_sym_878, c0, c1, c2, aux_sym_10146] at hK'
  have h_step_37818 : size D w S.δ0 (v 0 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [eq_of_derivation_lem_464, Valuation.map_neg]
    exact max_le h_step_55893 (max_le aux_sym_6682 aux_sym_6198)
  have h_step_23655 : size D w S.δ0 (v 2 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [eq_of_derivation_lem_464, Valuation.map_neg]
    exact max_le h_step_11734 (max_le sc aux_sym_6198)
  have hKs : max (max (w (v 0) * size D w S.δ0 (v 0 / v 3) (v 1 / v 3))
      (w (v 2) * size D w S.δ0 (v 2 / v 3) (v 1 / v 3))) (w (v 3 * aux_sym_165 D (v 1 / v 3))) ≤ N * s := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [hw0]; exact mul_le_mul' le_rfl h_step_37818
    · rw [aux_sym_5848]; exact mul_le_mul' le_rfl h_step_23655
    · rw [map_mul, h_step_26305]; exact mul_le_mul' le_rfl aux_sym_6198
  have h_step_33515 := hK'.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hKs 2))
  have hG : aux_sym_9676 D (u ∘ τ) - aux_sym_9676 D v = 2 * (aux_sym_165 D (v 1) - aux_sym_165 D (v 0)) := by
    unfold aux_sym_9676
    rw [c0, c1, c2, aux_sym_10146, eq_of_derivation_lem_259 D _ _ (h_step_49562 2) (h_step_49562 0),
      eq_of_derivation_lem_259 D _ _ (h_step_49562 1) (h_step_49562 3), eq_of_derivation_lem_259 D _ _ (h_step_49562 0) (h_step_49562 1),
      eq_of_derivation_lem_259 D _ _ (h_step_49562 2) (h_step_49562 3)]
    ring
  have hL : w (aux_sym_165 D (v 1) - aux_sym_165 D (v 0)) ≤ s := by
    have e : aux_sym_165 D (v 1) - aux_sym_165 D (v 0) = aux_sym_165 D (v 1 / v 3) - aux_sym_165 D (v 0 / v 3) := by
      rw [eq_of_derivation_lem_259 D _ _ (h_step_49562 1) (h_step_49562 3), eq_of_derivation_lem_259 D _ _ (h_step_49562 0) (h_step_49562 3)]
      ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le aux_sym_6198 aux_sym_6682)
  have final : ∀ Y : F, w Y ≤ w 2 * s ^ 2 / N → aux_sym_344 w u Y ≤ w 2 ^ 49 * aux_sym_5167.aux_sym_6426.aux_sym_5734 D w S.δ0 u := by
    intro Y hY
    rw [h_step_10213]
    unfold aux_sym_344
    rw [aux_sym_8200, ← aux_sym_10642]
    have aux_sym_7858 : w ((∏ i, v i) ^ 2 * Y ^ 7 / v 0) = P ^ 2 * w Y ^ 7 / N := by
      simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    rw [aux_sym_7858]
    have aux_sym_755 : P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
      field_simp
    calc (P ^ 2 * w Y ^ 7 / N) ^ 7 ≤ (P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N) ^ 7 :=
          pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
            (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hY 7)) zero_le) 7
      _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [aux_sym_755, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le aux_sym_7758 14)
  refine final _ ?_
  have aux_sym_8526 : aux_sym_260 D S.δ0 q0 v / v 0 - (v 0 * aux_sym_260 D (S.δ d) (q d) (v ∘ swap 0 2) / v 2 ^ 2 +
      aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2) =
      (v 0 ^ 2 * aux_sym_260 D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * aux_sym_260 D S.δ0 q0 v -
        v 2 * v 0 * aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D (u ∘ τ)) / (v 0 * v 2 ^ 2) -
      (aux_sym_260 D (S.δ d) (q d) (v ∘ swap 0 2) - aux_sym_260 D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2 -
      2 * v 0 * aux_sym_260 D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2 +
      aux_sym_165 D (v 1 / v 3) * (aux_sym_9676 D (u ∘ τ) - aux_sym_9676 D v) / v 2 := by
    have := h_step_49562 0
    have := h_step_49562 2
    field_simp
    ring
  rw [aux_sym_8526]
  have aux_sym_5336 : w ((v 0 ^ 2 * aux_sym_260 D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * aux_sym_260 D S.δ0 q0 v -
      v 2 * v 0 * aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D (u ∘ τ)) / (v 0 * v 2 ^ 2)) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, aux_sym_5848]
    calc _ ≤ w 2 * (N * s) ^ 2 / (N * N ^ 2) := div_le_div_of_nonneg_right h_step_33515 zero_le
      _ = _ := by field_simp
  have aux_sym_5555 : w ((aux_sym_260 D (S.δ d) (q d) (v ∘ swap 0 2) - aux_sym_260 D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2)
      ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, aux_sym_5848]
    calc _ ≤ w 2 * s ^ 2 * N / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' h_step_14542 le_rfl) zero_le
      _ = _ := by field_simp
  have aux_sym_3657 : w (2 * v 0 * aux_sym_260 D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, hw0, aux_sym_5848]
    calc _ ≤ w 2 * N * s ^ 2 / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' le_rfl hB0) zero_le
      _ = _ := by field_simp
  have aux_sym_9236 : w (aux_sym_165 D (v 1 / v 3) * (aux_sym_9676 D (u ∘ τ) - aux_sym_9676 D v) / v 2) ≤ w 2 * s ^ 2 / N := by
    rw [hG, Valuation.map_div, map_mul, map_mul, aux_sym_5848]
    calc _ ≤ s * (w 2 * s) / N :=
          div_le_div_of_nonneg_right (mul_le_mul' aux_sym_6198 (mul_le_mul' le_rfl hL)) zero_le
      _ = _ := by field_simp
  exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le aux_sym_5336 aux_sym_5555)) aux_sym_3657)) aux_sym_9236)

theorem eq_of_derivation_lem_42 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z * y := ⟨x / y, by field_simp⟩
  have hz : z ≠ 0 := by rintro rfl; simp at hx
  rw [mul_div_cancel_right₀ z hy]
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_486 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_537 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  unfold aux_sym_198 aux_sym_4775 symbol
  ring

theorem eq_of_derivation_lem_83 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : aux_sym_4775 D δ h g = -aux_sym_4775 D δ g h := by
  unfold aux_sym_4775 symbol
  ring

theorem le_of_valuation_derivation_lem_234 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ)
    (h2 : w 2 ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (aux_sym_4775 D δ (-x) (-y)) ≤ max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D x)) (w (aux_sym_165 D y))) := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).mp (le_antisymm h zero_le)
    linear_combination -h'
  have hex : ∀ g : F, g ≠ 0 → w ((δ (-g) + δ g) / (2 * g)) ≤ 1 := by
    intro g hg
    have h := hδ.add g (-g)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
    have hw : 0 < w 2 * w g :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h2 ((Valuation.ne_zero_iff w).mpr hg)))
    rw [map_div₀, map_mul, div_le_one₀ hw]
    calc w (δ (-g) + δ g) = w (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := by simpa using h
  have aux_sym_8526 : aux_sym_4775 D δ (-x) (-y) = aux_sym_4775 D δ x y - (δ (-x) + δ x) / (2 * x) * aux_sym_165 D y +
      (δ (-y) + δ y) / (2 * y) * aux_sym_165 D x := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [map_neg D x, map_neg D y]
    field_simp
    ring
  rw [aux_sym_8526]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le (le_max_left _ _) ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex x hx)).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex y hy)).trans (le_max_of_le_right (le_max_left _ _))

theorem le_of_valuation_derivation_lem_92 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (aux_sym_198 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have aux_sym_1386 : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (lt_of_le_of_ne zero_le
      (Ne.symm (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hx))))]
    exact hq x
  have a1 : w (aux_sym_4775 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have a2 : w (aux_sym_165 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have a3 : w (aux_sym_165 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold aux_sym_198
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le a1 2
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (aux_sym_1386 g hg)).trans (pow_le_pow_left₀ zero_le a3 2)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (aux_sym_1386 h hh)).trans (pow_le_pow_left₀ zero_le a2 2)
  · rw [map_mul, sq]; exact mul_le_mul' a2 a3

theorem eq_of_valuation_lem_216 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Perm (Fin 4)) : aux_sym_4 w (u ∘ π) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem eq_of_valuation_derivation_lem_206 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ π) i j = pp D w u (π i) (π j) := by
  unfold pp
  rw [eq_of_valuation_lem_216]
  rfl

theorem eq_of_valuation_derivation_lem_341 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    aux_sym_2 D w (u ∘ π) = aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_206]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [eq_of_valuation_derivation_lem_206] using this

theorem eq_of_valuation_derivation_lem_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [eq_of_derivation_lem_42 D (hu i) (hu j), eq_of_derivation_lem_42 D (hu j) (hu i),
    show u j * u i * (aux_sym_165 D (u j) - aux_sym_165 D (u i)) ^ 7 =
      -(u i * u j * (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem of_derivation_lem_64 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {u : Fin 4 → F} (hu : aux_sym_9970 D u) (π : Perm (Fin 4)) :
    aux_sym_9970 D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans hu.eq
  ne i := hu.ne _
  off i j h := hu.off _ _ (π.injective.ne h)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem lt_of_valuation_derivation_lem_60 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0)
    (ρ : Perm (Fin 4)) (hρ : ρ 0 = 0) (X : Γ) (h : aux_sym_6 D w (v ∘ ρ) < X) :
    (pp D w v 0 1 < X ∧ pp D w v 2 3 < X) ∨ (pp D w v 0 2 < X ∧ pp D w v 1 3 < X) ∨
      (pp D w v 0 3 < X ∧ pp D w v 1 2 < X) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 at h
  rw [max_lt_iff, eq_of_valuation_derivation_lem_206, eq_of_valuation_derivation_lem_206, hρ] at h
  have key : ∀ x y z : Fin 4, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      (x = 1 ∧ (y = 2 ∧ z = 3 ∨ y = 3 ∧ z = 2)) ∨ (x = 2 ∧ (y = 1 ∧ z = 3 ∨ y = 3 ∧ z = 1)) ∨
      (x = 3 ∧ (y = 1 ∧ z = 2 ∨ y = 2 ∧ z = 1)) := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  have hi : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b hab => ρ.injective.ne hab
  have n0 : ∀ a : Fin 4, a ≠ 0 → ρ a ≠ 0 := fun a ha => by rw [← hρ]; exact hi a 0 ha
  have s := eq_of_valuation_derivation_lem_34 D w v aux_sym_6589
  rcases key (ρ 1) (ρ 2) (ρ 3) (n0 1 (by simp)) (n0 2 (by simp)) (n0 3 (by simp))
    (hi 1 2 (by simp)) (hi 1 3 (by simp)) (hi 2 3 (by simp)) with
    ⟨e1, ⟨e2, aux_sym_7858⟩ | ⟨e2, aux_sym_7858⟩⟩ | ⟨e1, ⟨e2, aux_sym_7858⟩ | ⟨e2, aux_sym_7858⟩⟩ | ⟨e1, ⟨e2, aux_sym_7858⟩ | ⟨e2, aux_sym_7858⟩⟩ <;>
    rw [e1, e2, aux_sym_7858] at h
  · exact Or.inl h
  · exact Or.inl ⟨h.1, by rw [s]; exact h.2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl ⟨h.1, by rw [s]; exact h.2⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr ⟨h.1, by rw [s]; exact h.2⟩)

theorem le_of_valuation_derivation_lem_20 (hS : auxDef_180) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (b : Fin 4 → F) (hb : aux_sym_9970 D b)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (hz : aux_sym_6 D w b < aux_sym_2 D w b) (h0 : w (b 0) = aux_sym_4 w b) (aux_sym_3145 : w (b 0 + b 1) = aux_sym_4 w b)
    (h23 : max (w (b 2)) (w (b 3)) = aux_sym_4 w b) :
    aux_sym_2 D w b ^ 14 ≤ aux_sym_5734 D w δ b ∧ aux_sym_7353 D w δ b ^ 14 ≤ aux_sym_5734 D w δ b := by
  have aux_sym_8036 : aux_sym_4 w b ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hb.ne 0)
  have h1 : w (b 1) ≤ aux_sym_4 w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  have aux_sym_9897 : aux_sym_43 w b = 1 := by
    unfold aux_sym_43; rw [h0, max_eq_left h1, h23, min_self, div_self aux_sym_8036]
  have h_step_42453 : ¬ aux_sym_7087 D w b := fun h => absurd h.2.1 (by rw [aux_sym_3145]; exact not_lt.mpr h1)
  have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ b = aux_sym_7353 D w δ b := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248; rw [if_neg h_step_42453, if_pos h0]
  rw [(hS K F D b hb w δ q h2 hδ hq).2.2 hz]
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
  rw [hjs, aux_sym_9897, aux_sym_3145, div_self aux_sym_8036]
  simp only [one_pow, one_mul, div_one]
  constructor
  · refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
    rw [← pow_mul]
  · exact le_max_of_le_right (le_max_right _ _)

theorem prod_le_of_valuation_lem_3 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (aux_sym_10642 : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (i j : Fin 4) (e c : F) (R : Γ)
    (aux_sym_8200 : (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c) (hc : w c ≤ 1)
    (hR : (w (v i * v j * e ^ 7) / T ^ 2) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w (v i * v j * e ^ 7) / w (v 0) ^ 2) ^ 2 * w c := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = (v i * v j * e ^ 7 / v 0 ^ 2) ^ 2 * c := by
      rw [aux_sym_8200]; field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1]
  refine le_trans ?_ hR
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' hc) 7

theorem prod_le_of_valuation_lem {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (aux_sym_10642 : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (e : F) (R : Γ)
    (hR : (w ((∏ k, v k) * e ^ 7) / T ^ 4) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w ((∏ k, v k) * e ^ 7) / w (v 0) ^ 4) ^ 2 := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = ((∏ k, v k) * e ^ 7 / v 0 ^ 4) ^ 2 := by
      field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1, ← pow_mul]
  exact hR

theorem aux_le_lem_10326 (W T R a b : Γ) (hab : a ≤ b)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  refine le_trans ?_ hb
  refine pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (mul_le_mul_right
    (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le hab 2)
    zero_le) 7) _) zero_le) 7

theorem aux_le_lem_8373 (W T R a b : Γ) (ha : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) :
    (W ^ 2 * (max a b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem le_of_derivation_lem_120 (hA : aux_sym_9507) (hS : auxDef_180) (hN : auxDef_8159) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ aux_sym_7087 D (S.w d) (aux_sym_7863 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < aux_sym_4 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = aux_sym_4 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = aux_sym_4 (S.w d) (u ∘ σ))
    (h_step_48525 : (∀ i, ¬ aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i (u ∘ σ)))) (h_step_51736 : S.aux_sym_6643 ((u ∘ σ) 0) = aux_sym_4 S.aux_sym_6643 (u ∘ σ)) (h2' : S.aux_sym_6643 ((u ∘ σ) 2) = aux_sym_4 S.aux_sym_6643 (u ∘ σ)) (h_step_54981 : S.aux_sym_6643 ((u ∘ σ) 3) = aux_sym_4 S.aux_sym_6643 (u ∘ σ))
    (hz : auxDef_5698 D S.aux_sym_6643 u) :
    aux_sym_344 S.aux_sym_6643 u ((aux_sym_260 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * aux_sym_260 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3) * aux_sym_9676 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_21213 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have aux_sym_6589 : aux_sym_9970 D (u ∘ σ) := of_derivation_lem_64 D hu σ
  have h_step_13458 := hS K F D u hu S.aux_sym_6643 S.δ0 q0 aux_sym_5848 S.aux_sym_1668 aux_sym_2439
  have h_step_33388 : aux_sym_5734 D S.aux_sym_6643 S.δ0 (u ∘ σ) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := h_step_13458.2.1 σ
  have h_step_46342 : aux_sym_2 D S.aux_sym_6643 (u ∘ σ) = aux_sym_2 D S.aux_sym_6643 u := eq_of_valuation_derivation_lem_341 D S.aux_sym_6643 u σ
  have h_step_13830 : ∀ E, aux_sym_344 S.aux_sym_6643 u E =
      (S.aux_sym_6643 (∏ i, (u ∘ σ) i) ^ 2 * S.aux_sym_6643 E ^ 7 / S.aux_sym_6643 ((u ∘ σ) 0)) ^ 7 := by
    intro E
    have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    have h0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
    unfold aux_sym_344
    rw [hp, h0, map_div₀, map_mul, map_pow, map_pow]
  have h_step_39427 : ∃ ρ : Perm (Fin 4), ρ 0 = 0 ∧ aux_sym_6 D S.aux_sym_6643 ((u ∘ σ) ∘ ρ) < aux_sym_2 D S.aux_sym_6643 (u ∘ σ) := by
    obtain ⟨i, hi⟩ := hz
    refine ⟨σ.symm * Equiv.swap 1 i.succ, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp)
        (Fin.succ_ne_zero i).symm, Equiv.symm_apply_eq, hσ]
    · have e : (u ∘ σ) ∘ ⇑(σ.symm * Equiv.swap 1 i.succ) = aux_sym_7863 i u := by
        funext j; simp [aux_sym_7863]
      rw [e, h_step_46342]; exact hi
  rw [h_step_13830, ← h_step_33388]
  clear h_step_13830 h_step_33388 h_step_46342 hz
  set v := u ∘ σ with h_step_35170
  clear_value v
  have h_step_49562 := aux_sym_6589.ne
  have h_step_54617 := hS K F D v aux_sym_6589 S.aux_sym_6643 S.δ0 q0 aux_sym_5848 S.aux_sym_1668 aux_sym_2439
  have h_step_19529 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have aux_sym_6059 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_step_13790 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_step_6698 : Equiv.swap (0 : Fin 4) 2 0 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  simp only [aux_sym_260, aux_sym_9676, Function.comp_apply, h_step_19529, aux_sym_6059, h_step_13790]
  set T := aux_sym_4 S.aux_sym_6643 v with hT
  have h_step_9666 : T ≠ 0 := by rw [← h_step_51736]; exact (Valuation.ne_zero_iff _).mpr (h_step_49562 0)
  have h_step_41466 : 0 < T := lt_of_le_of_ne zero_le (Ne.symm h_step_9666)
  have hv1 : S.aux_sym_6643 (v 1) ≤ T := Finset.le_sup (f := fun i => S.aux_sym_6643 (v i)) (Finset.mem_univ 1)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by have := aux_sym_6589.eq; rwa [Fin.sum_univ_four] at this
  set π : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2 with hπ
  have p0 : π 0 = 2 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p1 : π 1 = 0 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p2 : π 2 = 1 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have aux_sym_838 : π 3 = 3 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have ha : aux_sym_9970 D (v ∘ π) := of_derivation_lem_64 D aux_sym_6589 π
  have aux_sym_8664 : S.aux_sym_6643 ((v ∘ π) 3) = aux_sym_4 S.aux_sym_6643 (v ∘ π) := by
    rw [eq_of_valuation_lem_216, Function.comp_apply, aux_sym_838]; exact h_step_54981
  have h_step_39547 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_step_46085 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_step_36297 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_step_55772 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  obtain ⟨hK0, hK1⟩ := hA.2.2.1 K F D (v ∘ π) ha S.aux_sym_6643 S.δ0 q0 aux_sym_5848 S.aux_sym_1668 aux_sym_2439 aux_sym_8664
  simp only [aux_sym_260, aux_sym_9676, Function.comp_apply, p0, p1, p2, aux_sym_838, h_step_39547, h_step_46085, h_step_36297, h_step_55772] at hK0 hK1
  rw [eq_of_derivation_lem_537 D S.δ0 q0 (-v 0 / v 3),
    eq_of_derivation_lem_537 D S.δ0 q0 (-v 2 / v 3)] at hK1
  have h_step_48573 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (h_step_49562 1)) (h_step_49562 3)
  have h_step_29933 : -v 0 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (h_step_49562 0)) (h_step_49562 3)
  have hU := hA.2.2.2 K F D u hu S q0 q hB aux_sym_2439 hq d (-v 1 / v 3) (-v 0 / v 3) h_step_48573 h_step_29933
  have hBs := le_of_valuation_derivation_lem_92 D S.aux_sym_6643 S.δ0 q0 aux_sym_2439.bound h_step_48573 h_step_29933
  have aux_sym_8526 : aux_sym_198 D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) / v 0 -
      (v 0 * aux_sym_198 D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2 +
        aux_sym_165 D (v 1 / v 3) * (aux_sym_165 D (v 0 / v 1) + aux_sym_165 D (v 2 / v 3)) / v 2) =
      (v 0 ^ 2 * aux_sym_198 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * aux_sym_198 D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * aux_sym_165 D (v 1 / v 3) * (aux_sym_165 D (v 2 / v 0) + aux_sym_165 D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (aux_sym_198 D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        aux_sym_198 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * aux_sym_198 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (aux_sym_165 D (v 1 / v 3) * aux_sym_165 D (v 1 / v 0) / v 2) := by
    have aux_sym_10642 := h_step_49562 0
    have h_step_44883 := h_step_49562 1
    have aux_sym_3543 := h_step_49562 2
    have h_step_38136 := h_step_49562 3
    rw [eq_of_derivation_lem_42 D (h_step_49562 1) (h_step_49562 3), eq_of_derivation_lem_42 D (h_step_49562 0) (h_step_49562 1),
      eq_of_derivation_lem_42 D (h_step_49562 2) (h_step_49562 3), eq_of_derivation_lem_42 D (h_step_49562 2) (h_step_49562 0),
      eq_of_derivation_lem_42 D (h_step_49562 1) (h_step_49562 0)]
    field_simp
    ring
  rw [aux_sym_8526, h_step_51736]
  set s1 := size D S.aux_sym_6643 S.δ0 (v 0 / v 3) (v 1 / v 3) with hs1
  set s2 := size D S.aux_sym_6643 S.δ0 (v 2 / v 3) (v 1 / v 3) with aux_sym_4074
  set aux_sym_9243 := size D S.aux_sym_6643 S.δ0 (-v 1 / v 3) (-v 0 / v 3) with h_step_35208
  set Y := max (max s1 s2) (max aux_sym_9243 (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 0)))) with hY
  have h_step_29840 : S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3)) ≤ s1 := le_max_of_le_right (le_max_right _ _)
  have h_step_36620 : S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3)) ≤ Y := h_step_29840.trans (le_max_of_le_left (le_max_left _ _))
  have h_step_16327 : aux_sym_9243 ≤ Y := le_max_of_le_right (le_max_left _ _)
  have h_step_55558 : S.aux_sym_6643 (aux_sym_165 D (v 1 / v 0)) ≤ Y := le_max_of_le_right (le_max_right _ _)
  have hG : S.aux_sym_6643 ((v 0 ^ 2 * aux_sym_198 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * aux_sym_198 D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * aux_sym_165 D (v 1 / v 3) * (aux_sym_165 D (v 2 / v 0) + aux_sym_165 D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (aux_sym_198 D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        aux_sym_198 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * aux_sym_198 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (aux_sym_165 D (v 1 / v 3) * aux_sym_165 D (v 1 / v 0) / v 2)) ≤ S.aux_sym_6643 2 * (Y ^ 2 / T) := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · have hM : max (max (S.aux_sym_6643 (v 0) * s1) (S.aux_sym_6643 (v 2) * s2))
          (S.aux_sym_6643 (v 3 * aux_sym_165 D (v 1 / v 3))) ≤ T * Y := by
        rw [map_mul, h_step_51736, h2', h_step_54981]
        refine max_le (max_le ?_ ?_) ?_
        · exact mul_le_mul_right (le_max_of_le_left (le_max_left _ _)) T
        · exact mul_le_mul_right (le_max_of_le_left (le_max_right _ _)) T
        · exact mul_le_mul_right h_step_36620 T
      rw [map_div₀, map_mul, map_pow, h_step_51736, h2']
      calc _ ≤ S.aux_sym_6643 2 * (T * Y) ^ 2 / (T * T ^ 2) :=
            div_le_div_of_nonneg_right (hK1.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le hM 2) _)) zero_le
        _ = S.aux_sym_6643 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_div₀, map_mul, map_pow, h_step_51736, h2']
      calc _ ≤ T * (S.aux_sym_6643 2 * Y ^ 2) / T ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_right (hU.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le h_step_16327 2) _)) T) zero_le
        _ = S.aux_sym_6643 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, map_pow, h_step_51736, h2']
      calc _ ≤ S.aux_sym_6643 2 * (T * Y ^ 2 / T ^ 2) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul_right
              (hBs.trans (pow_le_pow_left₀ zero_le h_step_16327 2)) T) zero_le) _
        _ = S.aux_sym_6643 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, h2']
      calc _ ≤ S.aux_sym_6643 2 * (Y * Y / T) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul' h_step_36620 h_step_55558) zero_le) _
        _ = S.aux_sym_6643 2 * (Y ^ 2 / T) := by rw [sq]
  refine le_trans (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hG 7) _) zero_le) 7) ?_
  have h_step_48599 : (S.aux_sym_6643 (∏ i, v i) ^ 2 * (S.aux_sym_6643 2 * (Y ^ 2 / T)) ^ 7 / T) ^ 7 =
      S.aux_sym_6643 2 ^ 49 * (S.aux_sym_6643 (∏ i, v i) ^ 2 * (Y ^ 2 / T) ^ 7 / T) ^ 7 := by field_simp; try ring
  rw [h_step_48599]
  refine mul_le_mul_right ?_ _
  set aux_sym_6704 := aux_sym_4775 D S.δ0 (v 0 / v 3) (v 1 / v 3) with hJ1
  set aux_sym_2033 := aux_sym_4775 D S.δ0 (v 2 / v 3) (v 1 / v 3) with hJ2
  have hpp := eq_of_valuation_derivation_lem_34 D S.aux_sym_6643 v h_step_49562
  obtain ⟨ρ, hρ, h_step_54577⟩ := h_step_39427
  have h_step_12206 := lt_of_valuation_derivation_lem_60 D S.aux_sym_6643 v h_step_49562 ρ hρ _ h_step_54577
  have h_step_45893 : ∀ π' : Perm (Fin 4), aux_sym_5734 D S.aux_sym_6643 S.δ0 (v ∘ π') = aux_sym_5734 D S.aux_sym_6643 S.δ0 v := h_step_54617.2.1
  have h_step_13250 : ∀ x : F, (-x) ^ 7 = -x ^ 7 := fun x => Odd.neg_pow ⟨3, by norm_num⟩ x
  have h_step_10213 : aux_sym_2 D S.aux_sym_6643 v ^ 14 ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 v ∧
      ((S.aux_sym_6643 ((∏ i, v i) * aux_sym_6704 ^ 7) / T ^ 4) ^ 14 ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 v ∨
        (S.aux_sym_6643 ((∏ i, v i) * aux_sym_2033 ^ 7) / T ^ 4) ^ 14 ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 v) := by
    rcases h_step_12206 with aux_sym_5944 | aux_sym_5944 | aux_sym_5944
    ·
      have hs : S.aux_sym_6643 (v 0 + v 1) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h_step_51736) hv1)) ?_
        by_contra hlt
        rw [not_le] at hlt
        have h_step_51954 : S.aux_sym_6643 (v 1) = T := by
          by_contra aux_sym_8036
          have h_step_13577 : S.aux_sym_6643 (v 1) < S.aux_sym_6643 (v 0) := by rw [h_step_51736]; exact lt_of_le_of_ne hv1 aux_sym_8036
          rw [Valuation.map_add_eq_of_lt_left S.aux_sym_6643 h_step_13577, h_step_51736] at hlt
          exact lt_irrefl _ hlt
        apply h_step_48525 0
        have aux_sym_4369 : aux_sym_7863 0 v = v := by funext j; simp [aux_sym_7863]
        rw [aux_sym_4369]
        refine ⟨?_, by rw [h_step_51954]; exact hlt, by rw [h_step_54981]; exact hlt⟩
        unfold aux_sym_5167.aux_sym_6426.aux_sym_6; exact max_lt aux_sym_5944.1 aux_sym_5944.2
      obtain ⟨hep, hjk⟩ := le_of_valuation_derivation_lem_20 hS D v aux_sym_6589 S.aux_sym_6643 S.δ0 q0 aux_sym_5848 S.aux_sym_1668 aux_sym_2439
        (by unfold aux_sym_5167.aux_sym_6426.aux_sym_6; exact max_lt aux_sym_5944.1 aux_sym_5944.2) h_step_51736 hs
        (by rw [h2', h_step_54981, max_self])
      refine ⟨hep, Or.inr ?_⟩
      have e : aux_sym_7353 D S.aux_sym_6643 S.δ0 v = S.aux_sym_6643 ((∏ i, v i) * aux_sym_2033 ^ 7) / T ^ 4 := by
        unfold aux_sym_7353
        rw [eq_of_derivation_lem_83, h_step_13250, mul_neg, Valuation.map_neg]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 2 1 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 2 2 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have aux_sym_7098 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hs : S.aux_sym_6643 (v 0 + v 2) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h_step_51736)
          (le_of_eq h2'))) ?_
        by_contra hlt
        rw [not_le] at hlt
        apply h_step_48525 1
        have aux_sym_4369 : aux_sym_7863 1 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 2) := rfl
        rw [aux_sym_4369]
        refine ⟨?_, ?_, ?_⟩
        · unfold aux_sym_5167.aux_sym_6426.aux_sym_6
          rw [eq_of_valuation_derivation_lem_206, eq_of_valuation_derivation_lem_206, eq_of_valuation_derivation_lem_341, s0, s1', s2', aux_sym_7098]
          exact max_lt aux_sym_5944.1 aux_sym_5944.2
        · simp only [Function.comp_apply, s0, s1']; rw [h2']; exact hlt
        · simp only [Function.comp_apply, s0, s1', aux_sym_7098]; rw [h_step_54981]; exact hlt
      obtain ⟨hep, hjk⟩ := le_of_valuation_derivation_lem_20 hS D (v ∘ π) ha S.aux_sym_6643 S.δ0 q0 aux_sym_5848 S.aux_sym_1668 aux_sym_2439
        (by
          unfold aux_sym_5167.aux_sym_6426.aux_sym_6
          rw [eq_of_valuation_derivation_lem_206, eq_of_valuation_derivation_lem_206, eq_of_valuation_derivation_lem_341, p0, p1, p2, aux_sym_838,
            hpp 2 0]
          exact max_lt aux_sym_5944.1 aux_sym_5944.2)
        (by rw [eq_of_valuation_lem_216, Function.comp_apply, p0]; exact h2')
        (by simp only [Function.comp_apply, p0, p1]; rw [eq_of_valuation_lem_216, add_comm]; exact hs)
        (by simp only [Function.comp_apply, p2, aux_sym_838]; rw [eq_of_valuation_lem_216, h_step_54981]
            exact max_eq_right hv1)
      rw [eq_of_valuation_derivation_lem_341, h_step_45893] at hep
      rw [h_step_45893] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : aux_sym_7353 D S.aux_sym_6643 S.δ0 (v ∘ π) = S.aux_sym_6643 ((∏ i, v i) * aux_sym_6704 ^ 7) / T ^ 4 := by
        unfold aux_sym_7353
        simp only [Function.comp_apply, p1, p2, aux_sym_838]
        rw [eq_of_valuation_lem_216, Equiv.prod_comp π v]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 3 1 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 3 2 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have aux_sym_7098 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have h_step_46467 : v 1 + v 2 = -(v 0 + v 3) := by linear_combination hsum
      have hs : S.aux_sym_6643 (v 0 + v 3) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h_step_51736)
          (le_of_eq h_step_54981))) ?_
        by_contra hlt
        rw [not_le] at hlt
        have h_step_51954 : S.aux_sym_6643 (v 1) = T := by
          by_contra aux_sym_8036
          have h_step_13577 : S.aux_sym_6643 (v 1) < S.aux_sym_6643 (v 2) := by rw [h2']; exact lt_of_le_of_ne hv1 aux_sym_8036
          have := Valuation.map_add_eq_of_lt_right S.aux_sym_6643 h_step_13577
          rw [h_step_46467, Valuation.map_neg, h2'] at this
          rw [this] at hlt
          exact lt_irrefl _ hlt
        apply h_step_48525 2
        have aux_sym_4369 : aux_sym_7863 2 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 3) := rfl
        rw [aux_sym_4369]
        refine ⟨?_, ?_, ?_⟩
        · unfold aux_sym_5167.aux_sym_6426.aux_sym_6
          rw [eq_of_valuation_derivation_lem_206, eq_of_valuation_derivation_lem_206, eq_of_valuation_derivation_lem_341, s0, s1', s2', aux_sym_7098,
            hpp 2 1]
          exact max_lt aux_sym_5944.1 aux_sym_5944.2
        · simp only [Function.comp_apply, s0, s1']; rw [h_step_54981]; exact hlt
        · simp only [Function.comp_apply, s0, s1', aux_sym_7098]; rw [h_step_51954]; exact hlt
      have hs' : S.aux_sym_6643 (v 2 + v 1) = T := by
        rw [add_comm, h_step_46467, Valuation.map_neg, hs]
      obtain ⟨hep, hjk⟩ := le_of_valuation_derivation_lem_20 hS D (v ∘ Equiv.swap 0 2)
        (of_derivation_lem_64 D aux_sym_6589 _) S.aux_sym_6643 S.δ0 q0 aux_sym_5848 S.aux_sym_1668 aux_sym_2439
        (by
          unfold aux_sym_5167.aux_sym_6426.aux_sym_6
          rw [eq_of_valuation_derivation_lem_206, eq_of_valuation_derivation_lem_206, eq_of_valuation_derivation_lem_341, h_step_6698, h_step_19529, aux_sym_6059, h_step_13790,
            hpp 2 1]
          exact max_lt aux_sym_5944.2 aux_sym_5944.1)
        (by rw [eq_of_valuation_lem_216, Function.comp_apply, h_step_6698]; exact h2')
        (by simp only [Function.comp_apply, h_step_6698, h_step_19529]; rw [eq_of_valuation_lem_216]; exact hs')
        (by simp only [Function.comp_apply, aux_sym_6059, h_step_13790]; rw [eq_of_valuation_lem_216, h_step_51736, h_step_54981, max_self])
      rw [eq_of_valuation_derivation_lem_341, h_step_45893] at hep
      rw [h_step_45893] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : aux_sym_7353 D S.aux_sym_6643 S.δ0 (v ∘ Equiv.swap 0 2) = S.aux_sym_6643 ((∏ i, v i) * aux_sym_6704 ^ 7) / T ^ 4 := by
        unfold aux_sym_7353
        simp only [Function.comp_apply, h_step_19529, aux_sym_6059, h_step_13790]
        rw [eq_of_valuation_lem_216, Equiv.prod_comp, eq_of_derivation_lem_83, h_step_13250, mul_neg,
          Valuation.map_neg]
      rw [← e]; exact hjk
  obtain ⟨hep, hjk⟩ := h_step_10213
  have aux_sym_10642 := h_step_49562 0
  have h_step_39343 : ∀ (i j : Fin 4) (c : F), (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c →
      S.aux_sym_6643 c ≤ 1 → (S.aux_sym_6643 (∏ i, v i) ^ 2 * (S.aux_sym_6643 (aux_sym_165 D (v i / v j)) ^ 2 / T) ^ 7 / T) ^ 7 ≤
        aux_sym_5734 D S.aux_sym_6643 S.δ0 v := fun i j c hp hc =>
    prod_le_of_valuation_lem_3 S.aux_sym_6643 v aux_sym_10642 T h_step_51736 i j _ c _ hp hc (le_trans (pow_le_pow_left₀ zero_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 v c.1 c.2)
        (Finset.mem_univ (i, j))) 14) hep)
  have hsq : ∀ x : F, S.aux_sym_6643 x ≤ 1 → S.aux_sym_6643 (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have aux_sym_10082 := h_step_39343 1 3 ((v 2 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h2', h_step_51736, div_self h_step_9666]))
  have h_step_34605 := h_step_39343 0 3 ((v 1 * v 2 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by
      rw [map_div₀, map_mul, map_pow, h2', h_step_51736, div_le_one₀ (lt_of_le_of_ne zero_le
        (Ne.symm (pow_ne_zero 2 h_step_9666)))]
      exact (mul_le_mul_left hv1 T).trans (le_of_eq (sq T).symm)))
  have aux_sym_5159 := h_step_39343 2 3 ((v 1 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h_step_51736, div_le_one₀ h_step_41466]; exact hv1))
  have aux_sym_8560 := h_step_39343 1 0 ((v 2 * v 3 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, map_mul, map_pow, h2', h_step_54981, h_step_51736, ← sq,
      div_self (pow_ne_zero 2 h_step_9666)]))
  have aux_sym_7426 := aux_le_lem_10326 (S.aux_sym_6643 (∏ i, v i)) T (aux_sym_5734 D S.aux_sym_6643 S.δ0 v)
  have aux_sym_5889 := aux_le_lem_8373 (S.aux_sym_6643 (∏ i, v i)) T (aux_sym_5734 D S.aux_sym_6643 S.δ0 v)
  have h_step_40698 : S.aux_sym_6643 (v 0 * aux_sym_6704 + v 2 * aux_sym_2033) ≤ S.aux_sym_6643 (v 3 * aux_sym_165 D (v 1 / v 3)) := hK0
  have h_step_35099 : S.aux_sym_6643 aux_sym_6704 ≤ max (S.aux_sym_6643 aux_sym_2033) (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) := by
    have h : S.aux_sym_6643 (v 0 * aux_sym_6704) ≤ max (S.aux_sym_6643 (v 3 * aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (v 2 * aux_sym_2033)) := by
      rw [show v 0 * aux_sym_6704 = (v 0 * aux_sym_6704 + v 2 * aux_sym_2033) - v 2 * aux_sym_2033 by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max h_step_40698 le_rfl)
    rw [map_mul, map_mul, map_mul, h_step_51736, h2', h_step_54981] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ h_step_41466).mp h'
  have h_step_12588 : S.aux_sym_6643 aux_sym_2033 ≤ max (S.aux_sym_6643 aux_sym_6704) (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) := by
    have h : S.aux_sym_6643 (v 2 * aux_sym_2033) ≤ max (S.aux_sym_6643 (v 3 * aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (v 0 * aux_sym_6704)) := by
      rw [show v 2 * aux_sym_2033 = (v 0 * aux_sym_6704 + v 2 * aux_sym_2033) - v 0 * aux_sym_6704 by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max h_step_40698 le_rfl)
    rw [map_mul, map_mul, map_mul, h_step_51736, h2', h_step_54981] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ h_step_41466).mp h'
  have aux_sym_5761 : (S.aux_sym_6643 (∏ i, v i) ^ 2 * (S.aux_sym_6643 aux_sym_6704 ^ 2 / T) ^ 7 / T) ^ 7 ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 v ∧
      (S.aux_sym_6643 (∏ i, v i) ^ 2 * (S.aux_sym_6643 aux_sym_2033 ^ 2 / T) ^ 7 / T) ^ 7 ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 v := by
    rcases hjk with h | h
    · have g1 := prod_le_of_valuation_lem S.aux_sym_6643 v aux_sym_10642 T h_step_51736 aux_sym_6704 _ h
      exact ⟨g1, aux_sym_7426 _ _ h_step_12588 (aux_sym_5889 _ _ g1 aux_sym_10082)⟩
    · have g2 := prod_le_of_valuation_lem S.aux_sym_6643 v aux_sym_10642 T h_step_51736 aux_sym_2033 _ h
      exact ⟨aux_sym_7426 _ _ h_step_35099 (aux_sym_5889 _ _ g2 aux_sym_10082), g2⟩
  have aux_sym_10728 : (S.aux_sym_6643 (∏ i, v i) ^ 2 * (s1 ^ 2 / T) ^ 7 / T) ^ 7 ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 v :=
    aux_sym_5889 _ _ aux_sym_5761.1 (aux_sym_5889 _ _ h_step_34605 aux_sym_10082)
  have aux_sym_7856 : (S.aux_sym_6643 (∏ i, v i) ^ 2 * (s2 ^ 2 / T) ^ 7 / T) ^ 7 ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 v :=
    aux_sym_5889 _ _ aux_sym_5761.2 (aux_sym_5889 _ _ aux_sym_5159 aux_sym_10082)
  have h_step_44096 : (S.aux_sym_6643 (∏ i, v i) ^ 2 * (aux_sym_9243 ^ 2 / T) ^ 7 / T) ^ 7 ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 v := by
    have aux_sym_7858 : aux_sym_9243 = max (S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (aux_sym_165 D (v 0 / v 3)))) := by
      rw [h_step_35208]; unfold size
      rw [neg_div, neg_div, eq_of_derivation_lem_486, eq_of_derivation_lem_486]
    have hj := le_of_valuation_derivation_lem_234 D S.aux_sym_6643 S.δ0 S.aux_sym_1668 h_step_21213 (div_ne_zero (h_step_49562 1) (h_step_49562 3))
      (div_ne_zero (h_step_49562 0) (h_step_49562 3))
    rw [eq_of_derivation_lem_83 D S.δ0 (v 0 / v 3) (v 1 / v 3), Valuation.map_neg] at hj
    rw [aux_sym_7858]
    exact aux_sym_5889 _ _ (aux_sym_7426 _ _ hj (aux_sym_5889 _ _ aux_sym_5761.1 (aux_sym_5889 _ _ aux_sym_10082 h_step_34605))) (aux_sym_5889 _ _ aux_sym_10082 h_step_34605)
  exact aux_sym_5889 _ _ (aux_sym_5889 _ _ aux_sym_10728 aux_sym_7856) (aux_sym_5889 _ _ h_step_44096 aux_sym_8560)

theorem of_derivation_lem_150 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (σ : Perm (Fin 4)) (hu : aux_sym_9970 D u) : aux_sym_9970 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j h := hu.off (σ i) (σ j) fun e => h (σ.injective e)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem le_of_valuation_derivation_lem_29 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0)
    (h2 : (2 : F) ≠ 0) : w (aux_sym_4775 D δ (-g) h) ≤ max (w (aux_sym_4775 D δ g h)) (w (aux_sym_165 D h)) := by
  have h0 : δ 0 = 0 := by simpa using hδ.add 0 0
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = -(δ (g + -g) - δ g - δ (-g)) := by rw [add_neg_cancel, h0]; ring
    rw [e, Valuation.map_neg]
    have := hδ.add g (-g)
    simpa only [Valuation.map_neg, max_self, Nat.cast_ofNat] using this
  have key : aux_sym_4775 D δ (-g) h = aux_sym_4775 D δ g h + (-(δ (-g) + δ g) / (2 * g)) * aux_sym_165 D h := by
    simp only [aux_sym_4775, symbol, aux_sym_165, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul, map_div₀, Valuation.map_neg, map_mul]
  apply mul_le_of_le_one_left'
  have aux_sym_8036 : w 2 * w g ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr hg)
  rw [div_le_one₀ (zero_lt_iff.mpr aux_sym_8036)]
  exact he

theorem aux_le_lem_3624 {a b c : Γ} (hc : c ≠ 0) (h : a ≤ b) : a / c ≤ b / c :=
  (div_le_div_iff₀ (zero_lt_iff.mpr hc) (zero_lt_iff.mpr hc)).mpr (by gcongr)

theorem aux_le_lem_7010 (P x t t' : Γ) (hx : x ≠ 0) (h : t ≤ t') :
    (P ^ 2 * t ^ 14 / x ^ 8) ^ 7 ≤ (P ^ 2 * t' ^ 14 / x ^ 8) ^ 7 :=
  pow_le_pow_left' (aux_le_lem_3624 (pow_ne_zero 8 hx) (by gcongr)) 7

theorem aux_le_lem_4465 (P a x N : Γ) (hx : x ≠ 0) (h_step_14239 : x ≤ N) :
    P ^ 2 * (a * x) ^ 14 / x ^ 8 ≤ (P * a ^ 7 * N ^ 3) ^ 2 := by
  have e : P ^ 2 * (a * x) ^ 14 / x ^ 8 = (P * a ^ 7 * x ^ 3) ^ 2 := by field_simp
  rw [e]; gcongr

theorem aux_le_lem_945 (x y s o N : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hsx : s ≤ x) (hsy : s ≤ y)
    (hN : (N = x ∧ y ≤ x) ∨ (N = y ∧ x ≤ y)) :
    (x * x * y * y) ^ 2 * (s / y * o) ^ 14 / x ^ 8 ≤
      (s / N) ^ 7 * (x * y * o ^ 7 / N ^ 2) ^ 2 / (min x y / N) ^ 5 := by
  rcases hN with ⟨rfl, hyx⟩ | ⟨rfl, hxy⟩
  · rw [min_eq_right hyx]
    have e : (N * N * y * y) ^ 2 * (s / y * o) ^ 14 / N ^ 8 =
        (s / N) ^ 7 * (N * y * o ^ 7 / N ^ 2) ^ 2 / (y / N) ^ 5 * (s / y) ^ 7 := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply pow_le_one'
    exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy
  · rw [min_eq_left hxy]
    have e : (x * x * N * N) ^ 2 * (s / N * o) ^ 14 / x ^ 8 =
        (s / N) ^ 7 * (x * N * o ^ 7 / N ^ 2) ^ 2 / (x / N) ^ 5 * ((s / x) * (s / N) ^ 6) := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply mul_le_one'
    · exact (div_le_one₀ (zero_lt_iff.mpr hx)).mpr hsx
    · apply pow_le_one'
      exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy

theorem aux_eq_lem_4407 (x y t : Γ) (hx : x ≠ 0) :
    (x * x * y * y) ^ 2 * t ^ 14 / x ^ 8 = (y * y * t ^ 7 / x ^ 2) ^ 2 := by
  field_simp

theorem aux_le_lem_10043 (x y t : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≤ y) :
    (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 ≤ (x * x * t ^ 7 / y ^ 2) ^ 2 := by
  have e : (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 =
      (x * x * t ^ 7 / y ^ 2) ^ 2 * (x / y) ^ 6 := by
    field_simp
  rw [e]
  apply mul_le_of_le_one_right'
  apply pow_le_one'
  exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hxy

theorem le_of_derivation_lem_3 (hA : aux_sym_9507) (hS : auxDef_180) (hN : auxDef_8159) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : aux_sym_7087 D (S.w d) (u ∘ σ)) (h_step_48525 : aux_sym_7087 D S.aux_sym_6643 (u ∘ σ)) :
    aux_sym_344 S.aux_sym_6643 u ((aux_sym_1012 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (aux_sym_1012 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_15702 : (2 : F) ≠ 0 := two_ne_zero
  have aux_sym_6589 : aux_sym_9970 D (u ∘ σ) := of_derivation_lem_150 D u σ hu
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_10213 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_5278 D S.aux_sym_6643 S.δ0 (u ∘ σ) := by
    rw [← (hS K F D u hu S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439).2.1 σ]
    exact (hS K F D (u ∘ σ) aux_sym_6589 S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439).2.2 h_step_48525.1
  have h_step_3475 := hA.2.2.2 K F D u hu S q0 q hB aux_sym_2439 hq d
  have aux_sym_8200 : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  have hap := S.aux_sym_1668
  rw [h_step_10213]
  unfold aux_sym_344
  rw [aux_sym_8200, hu0]
  clear aux_sym_8200 hu0 h_step_10213 h1
  generalize u ∘ σ = v at aux_sym_6589 h_step_48525 ⊢
  obtain ⟨hnn, hs1, h_step_49251⟩ := h_step_48525
  have aux_sym_8036 : ∀ i, v i ≠ 0 := aux_sym_6589.ne
  have aux_sym_10642 := aux_sym_8036 0
  have hv1 := aux_sym_8036 1
  have h_step_38136 := aux_sym_8036 3
  have hw : ∀ i, S.aux_sym_6643 (v i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (aux_sym_8036 i)
  have aux_sym_3145 : v 0 + v 1 ≠ 0 := aux_sym_6589.off 0 1 (by decide)
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := aux_sym_6589.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hx : S.aux_sym_6643 (v 1) = S.aux_sym_6643 (v 0) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have hy : S.aux_sym_6643 (v 3) = S.aux_sym_6643 (v 2) := by
    rw [hsum, sub_eq_add_neg,
      Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have aux_sym_989 : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero aux_sym_3145 (aux_sym_8036 3)
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (aux_sym_8036 1)) (aux_sym_8036 3)
  have hwb : S.aux_sym_6643 ((v 0 + v 1) / v 3) = S.aux_sym_6643 (v 0 + v 1) / S.aux_sym_6643 (v 2) := by rw [map_div₀, hy]
  have hb1 : S.aux_sym_6643 ((v 0 + v 1) / v 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (hw 3))]; exact h_step_49251
  have h1b : S.aux_sym_6643 (1 + (v 0 + v 1) / v 3) = 1 := Valuation.map_one_add_of_lt _ hb1
  have hX : aux_sym_1012 D S.δ0 q0 v / v 0 - aux_sym_1012 D (S.δ d) (q d) v / v 0 =
      ((v 0 + v 1) / v 3) ^ 2 * (aux_sym_198 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
        aux_sym_198 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) /
        ((1 + (v 0 + v 1) / v 3) ^ 2 * v 0) := by
    simp only [aux_sym_1012]
    rw [div_div, div_div, ← sub_div]
    congr 1
    ring
  have hΔ := h_step_3475 _ _ hU aux_sym_989
  rw [Valuation.map_sub_swap] at hΔ
  have h_step_53387 : S.aux_sym_6643 (aux_sym_1012 D S.δ0 q0 v / v 0 - aux_sym_1012 D (S.δ d) (q d) v / v 0) ≤
      S.aux_sym_6643 2 * (S.aux_sym_6643 ((v 0 + v 1) / v 3) *
        size D S.aux_sym_6643 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.aux_sym_6643 (v 0) := by
    rw [hX, map_div₀, map_mul, map_mul, map_pow, map_pow, h1b, one_pow, one_mul]
    apply aux_le_lem_3624 (hw 0)
    calc S.aux_sym_6643 ((v 0 + v 1) / v 3) ^ 2 * S.aux_sym_6643 (aux_sym_198 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          aux_sym_198 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3))
        ≤ S.aux_sym_6643 ((v 0 + v 1) / v 3) ^ 2 *
          (S.aux_sym_6643 2 * size D S.aux_sym_6643 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ^ 2) := by gcongr
      _ = _ := by rw [mul_pow]; exact mul_left_comm _ _ _
  have hom : aux_sym_165 D (-(v 1 / v 3)) = aux_sym_165 D (v 1 / v 3) := by
    simp only [aux_sym_165, map_neg, neg_div_neg_eq]
  have h_step_27228 : S.aux_sym_6643 ((v 0 + v 1) / v 3) * S.aux_sym_6643 (aux_sym_165 D ((v 0 + v 1) / v 3)) =
      S.aux_sym_6643 (D ((v 0 + v 1) / v 3)) := by
    rw [← map_mul]; congr 1; simp only [aux_sym_165]
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self aux_sym_989, mul_one]
  have hjn := le_of_valuation_derivation_lem_29 D S.aux_sym_6643 S.δ0 S.aux_sym_1668 (v 1 / v 3) ((v 0 + v 1) / v 3)
    (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)) aux_sym_989 h_step_15702
  have h_step_24761 : S.aux_sym_6643 ((v 0 + v 1) / v 3) * size D S.aux_sym_6643 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ≤
      max (S.aux_sym_6643 ((v 0 + v 1) / v 3 * aux_sym_4775 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.aux_sym_6643 ((v 0 + v 1) / v 3 * aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (D ((v 0 + v 1) / v 3)))) := by
    have hm : Monotone (fun t : Γ => S.aux_sym_6643 ((v 0 + v 1) / v 3) * t) := fun a b h => by
      dsimp only; gcongr
    rw [size, neg_div, hom, map_mul, map_mul, ← h_step_27228]
    refine (hm (max_le_max hjn le_rfl)).trans ?_
    dsimp only
    rw [hm.map_max, hm.map_max, hm.map_max]
    exact max_le (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))
      (le_max_of_le_right le_rfl)
  have h_step_41110 : ∀ i, S.aux_sym_6643 (v i) ≤ aux_sym_4 S.aux_sym_6643 v := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (v i)) (Finset.mem_univ i)
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (h_step_41110 0))
  have h_step_16341 : (aux_sym_4 S.aux_sym_6643 v = S.aux_sym_6643 (v 0) ∧ S.aux_sym_6643 (v 2) ≤ S.aux_sym_6643 (v 0)) ∨
      (aux_sym_4 S.aux_sym_6643 v = S.aux_sym_6643 (v 2) ∧ S.aux_sym_6643 (v 0) ≤ S.aux_sym_6643 (v 2)) := by
    have aux_sym_1561 : aux_sym_4 S.aux_sym_6643 v ≤ max (S.aux_sym_6643 (v 0)) (S.aux_sym_6643 (v 2)) := by
      unfold aux_sym_4; apply Finset.sup_le; intro i _; fin_cases i <;> simp [hx, hy]
    rcases le_total (S.aux_sym_6643 (v 0)) (S.aux_sym_6643 (v 2)) with h | h
    · exact Or.inr ⟨le_antisymm (aux_sym_1561.trans (max_eq_right h).le) (h_step_41110 2), h⟩
    · exact Or.inl ⟨le_antisymm (aux_sym_1561.trans (max_eq_left h).le) (h_step_41110 0), h⟩
  have aux_sym_9897 : aux_sym_43 S.aux_sym_6643 v = min (S.aux_sym_6643 (v 0)) (S.aux_sym_6643 (v 2)) / aux_sym_4 S.aux_sym_6643 v := by
    unfold aux_sym_43; rw [hx, hy, max_self, max_self]
  have h_step_48665 : aux_sym_43 S.aux_sym_6643 v ≠ 0 := by
    rw [aux_sym_9897]; refine div_ne_zero ?_ aux_sym_6804
    rcases min_choice (S.aux_sym_6643 (v 0)) (S.aux_sym_6643 (v 2)) with h | h <;> rw [h] <;> exact hw _
  have hjs : aux_sym_6248 D S.aux_sym_6643 S.δ0 v = S.aux_sym_6643 ((∏ i, v i) * aux_sym_8883 D S.δ0 v ^ 7) * aux_sym_4 S.aux_sym_6643 v ^ 3 := by
    unfold aux_sym_6248; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hnn, hs1, h_step_49251⟩ h)]
  have hpp : ∀ i j, pp D S.aux_sym_6643 v i j ≤ aux_sym_2 D S.aux_sym_6643 v := fun i j => by
    unfold aux_sym_2; exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 v c.1 c.2)
      (Finset.mem_univ (i, j))
  have aux_sym_1266 : (aux_sym_2 D S.aux_sym_6643 v * aux_sym_6 D S.aux_sym_6643 v) ^ 7 ≤ aux_sym_5278 D S.aux_sym_6643 S.δ0 v := by
    unfold aux_sym_5278; exact le_max_of_le_left (le_max_left _ _)
  have hZ2 : ((S.aux_sym_6643 (v 0 + v 1) / aux_sym_4 S.aux_sym_6643 v) ^ 7 * aux_sym_2 D S.aux_sym_6643 v ^ 2 / aux_sym_43 S.aux_sym_6643 v ^ 5) ^ 7 ≤
      aux_sym_5278 D S.aux_sym_6643 S.δ0 v := by
    unfold aux_sym_5278; exact le_max_of_le_left (le_max_right _ _)
  have h_step_1067 : aux_sym_6248 D S.aux_sym_6643 S.δ0 v ^ 14 ≤ aux_sym_5278 D S.aux_sym_6643 S.δ0 v := by
    unfold aux_sym_5278; exact le_max_of_le_right (le_max_right _ _)
  have hsq : ∀ a, a ≤ aux_sym_6 D S.aux_sym_6643 v → (a ^ 2) ^ 7 ≤ aux_sym_5278 D S.aux_sym_6643 S.δ0 v := fun a ha => by
    refine le_trans (pow_le_pow_left' ?_ 7) aux_sym_1266
    rw [sq]; exact mul_le_mul' (ha.trans hnn.le) ha
  have hP : S.aux_sym_6643 (∏ i, v i) = S.aux_sym_6643 (v 0) * S.aux_sym_6643 (v 0) * S.aux_sym_6643 (v 2) * S.aux_sym_6643 (v 2) := by
    rw [map_prod, Fin.prod_univ_four, hx, hy]
  have aux_sym_2568 : (S.aux_sym_6643 (∏ i, v i) ^ 2 * S.aux_sym_6643 ((v 0 + v 1) / v 3 *
      aux_sym_4775 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.aux_sym_6643 (v 0) ^ 8) ^ 7 ≤
      aux_sym_5278 D S.aux_sym_6643 S.δ0 v := by
    have e1 : (v 0 + v 1) / v 3 * aux_sym_4775 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3) =
        aux_sym_8883 D S.δ0 v * v 1 := by
      have h1 := aux_sym_8036 1
      have h3 := aux_sym_8036 3
      unfold aux_sym_8883; field_simp
    rw [e1, map_mul, hx]
    refine le_trans (pow_le_pow_left' (aux_le_lem_4465 _ _ _ _ (hw 0) (h_step_41110 0)) 7) (le_trans ?_ h_step_1067)
    rw [hjs, map_mul, map_pow, ← pow_mul]
  have aux_sym_4641 : (S.aux_sym_6643 (∏ i, v i) ^ 2 * S.aux_sym_6643 ((v 0 + v 1) / v 3 * aux_sym_165 D (v 1 / v 3)) ^ 14 /
      S.aux_sym_6643 (v 0) ^ 8) ^ 7 ≤ aux_sym_5278 D S.aux_sym_6643 S.δ0 v := by
    rw [map_mul, hwb, hP]
    refine le_trans (pow_le_pow_left' (aux_le_lem_945 _ _ _ _ _ (hw 0) (hw 2)
      (by rw [← hx]; exact hs1.le) (by rw [← hy]; exact h_step_49251.le) h_step_16341) 7) (le_trans ?_ hZ2)
    apply pow_le_pow_left'
    rw [aux_sym_9897]
    apply aux_le_lem_3624 (by rw [← aux_sym_9897]; exact pow_ne_zero 5 h_step_48665)
    have h13 := hpp 1 3
    unfold pp at h13
    rw [map_mul, map_mul, map_pow, hx, hy] at h13
    gcongr
  have aux_sym_9959 : (S.aux_sym_6643 (∏ i, v i) ^ 2 * S.aux_sym_6643 (D ((v 0 + v 1) / v 3)) ^ 14 /
      S.aux_sym_6643 (v 0) ^ 8) ^ 7 ≤ aux_sym_5278 D S.aux_sym_6643 S.δ0 v := by
    rcases h_step_16341 with ⟨h_step_21100, hyx⟩ | ⟨h_step_25476, hxy⟩
    · have e2 : v 2 / v 3 = -1 - (v 0 + v 1) / v 3 := by
        rw [hsum, sub_div, div_self h_step_38136]; ring
      have aux_sym_7858 : D (v 2 / v 3) = -D ((v 0 + v 1) / v 3) := by
        rw [e2, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
      have ho : S.aux_sym_6643 (aux_sym_165 D (v 2 / v 3)) = S.aux_sym_6643 (D ((v 0 + v 1) / v 3)) := by
        unfold aux_sym_165
        rw [map_div₀ S.aux_sym_6643, aux_sym_7858, Valuation.map_neg, map_div₀ S.aux_sym_6643 (v 2) (v 3), hy, div_self (hw 2),
          div_one]
      have h23 : pp D S.aux_sym_6643 v 2 3 ≤ aux_sym_6 D S.aux_sym_6643 v := le_max_right _ _
      unfold pp at h23
      rw [map_mul, map_mul, map_pow, hy, ho, h_step_21100] at h23
      rw [hP, aux_eq_lem_4407 _ _ _ (hw 0)]
      exact hsq _ h23
    · have aux_sym_755 : D ((v 0 + v 1) / v 3) =
          v 1 / v 3 * D (v 0 / v 1) + (v 0 + v 1) / v 3 * aux_sym_165 D (v 1 / v 3) := by
        have e : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
          field_simp; ring
        rw [e, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add,
          smul_eq_mul, smul_eq_mul]
        unfold aux_sym_165; field_simp
      have hle := Valuation.map_add S.aux_sym_6643 (v 1 / v 3 * D (v 0 / v 1))
        ((v 0 + v 1) / v 3 * aux_sym_165 D (v 1 / v 3))
      rw [← aux_sym_755] at hle
      refine le_trans (aux_le_lem_7010 _ _ _ _ (hw 0) hle) ?_
      rcases max_choice (S.aux_sym_6643 (v 1 / v 3 * D (v 0 / v 1)))
        (S.aux_sym_6643 ((v 0 + v 1) / v 3 * aux_sym_165 D (v 1 / v 3))) with hc | hc <;> rw [hc]
      · have ho : S.aux_sym_6643 (aux_sym_165 D (v 0 / v 1)) = S.aux_sym_6643 (D (v 0 / v 1)) := by
          unfold aux_sym_165
          rw [map_div₀ S.aux_sym_6643 (D (v 0 / v 1)) (v 0 / v 1), map_div₀ S.aux_sym_6643 (v 0) (v 1), hx,
            div_self (hw 0), div_one]
        have h_step_44633 : pp D S.aux_sym_6643 v 0 1 ≤ aux_sym_6 D S.aux_sym_6643 v := le_max_left _ _
        unfold pp at h_step_44633
        rw [map_mul, map_mul, map_pow, hx, ho, h_step_25476] at h_step_44633
        rw [map_mul, map_div₀ S.aux_sym_6643 (v 1) (v 3), hx, hy, hP]
        exact le_trans (pow_le_pow_left' (aux_le_lem_10043 _ _ _ (hw 0) (hw 2) hxy) 7) (hsq _ h_step_44633)
      · exact aux_sym_4641
  calc _ = (S.aux_sym_6643 (∏ i, v i) ^ 2 * S.aux_sym_6643 (aux_sym_1012 D S.δ0 q0 v / v 0 - aux_sym_1012 D (S.δ d) (q d) v / v 0) ^ 7 /
        S.aux_sym_6643 (v 0)) ^ 7 := by rw [map_div₀, map_mul, map_pow, map_pow]
    _ ≤ (S.aux_sym_6643 (∏ i, v i) ^ 2 * (S.aux_sym_6643 2 * (S.aux_sym_6643 ((v 0 + v 1) / v 3) *
        size D S.aux_sym_6643 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.aux_sym_6643 (v 0)) ^ 7 /
        S.aux_sym_6643 (v 0)) ^ 7 := by
      apply pow_le_pow_left'
      apply aux_le_lem_3624 (hw 0)
      gcongr
    _ = S.aux_sym_6643 2 ^ 49 * (S.aux_sym_6643 (∏ i, v i) ^ 2 * (S.aux_sym_6643 ((v 0 + v 1) / v 3) *
        size D S.aux_sym_6643 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.aux_sym_6643 (v 0) ^ 8) ^ 7 := by
      field_simp
    _ ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5278 D S.aux_sym_6643 S.δ0 v := by
      gcongr
      refine le_trans (aux_le_lem_7010 _ _ _ _ (hw 0) h_step_24761) ?_
      rcases max_choice (S.aux_sym_6643 ((v 0 + v 1) / v 3 * aux_sym_4775 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.aux_sym_6643 ((v 0 + v 1) / v 3 * aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (D ((v 0 + v 1) / v 3))))
        with hc | hc <;> rw [hc]
      · exact aux_sym_2568
      · rcases max_choice (S.aux_sym_6643 ((v 0 + v 1) / v 3 * aux_sym_165 D (v 1 / v 3)))
          (S.aux_sym_6643 (D ((v 0 + v 1) / v 3))) with hc' | hc' <;> rw [hc']
        · exact aux_sym_4641
        · exact aux_sym_9959

theorem aux_le_lem_8836 {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0)
    (h : aux_sym_6360 x ≤ aux_sym_6360 y) : x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [aux_sym_6360, aux_sym_9748, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe] at h hx hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem aux_le_lem_859 {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [aux_sym_6360, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem le_of_derivation_lem_125 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x < S.w d y) :
    S.aux_sym_6643 x ≤ S.aux_sym_6643 y := by
  apply aux_le_lem_8836 ((S.aux_sym_6643).ne_zero_iff.mpr hx) ((S.aux_sym_6643).ne_zero_iff.mpr hy) (S.aux_sym_4058 x)
      (S.aux_sym_4058 y)
  rw [← S.size d x, ← S.size d y]
  exact aux_le_lem_859 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h.le

theorem eq_of_derivation_lem_40 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x = S.w d y) :
    S.aux_sym_6643 x = S.aux_sym_6643 y := by
  have hx0 := (S.aux_sym_6643).ne_zero_iff.mpr hx
  have hy0 := (S.aux_sym_6643).ne_zero_iff.mpr hy
  have hl : aux_sym_6360 (S.aux_sym_6643 x) = aux_sym_6360 (S.aux_sym_6643 y) := by rw [← S.size d x, ← S.size d y, h]
  exact le_antisymm (aux_le_lem_8836 hx0 hy0 (S.aux_sym_4058 x) (S.aux_sym_4058 y) hl.le)
    (aux_le_lem_8836 hy0 hx0 (S.aux_sym_4058 y) (S.aux_sym_4058 x) hl.ge)

theorem of_derivation_lem_228 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_9970 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem le_of_derivation_lem_71 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {v : Fin 4 → F} (aux_sym_6589 : aux_sym_9970 D v) (h : aux_sym_7087 D (S.w d) v) :
    S.aux_sym_6643 (v 0 + v 1) ≤ S.aux_sym_6643 (v 3) ∧ S.aux_sym_6643 (v 2) = S.aux_sym_6643 (v 3) ∧ S.aux_sym_6643 (v 0) = S.aux_sym_6643 (v 1) := by
  obtain ⟨_, aux_sym_3145, h_step_12017⟩ := h
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using aux_sym_6589.eq
  have h_step_44633 : v 0 + v 1 ≠ 0 := aux_sym_6589.off 0 1 (by decide)
  refine ⟨le_of_derivation_lem_125 S d h_step_44633 (aux_sym_6589.ne 3) h_step_12017, ?_, ?_⟩
  · apply eq_of_derivation_lem_40 S d (aux_sym_6589.ne 2) (aux_sym_6589.ne 3)
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  · apply eq_of_derivation_lem_40 S d (aux_sym_6589.ne 0) (aux_sym_6589.ne 1)
    have e : v 0 = (v 0 + v 1) - v 1 := by ring
    rw [e, (S.w d).map_sub_eq_of_lt_right aux_sym_3145]

theorem le_of_derivation_lem_50 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {x y : F} (h : S.w d x ≤ S.w d y) : S.aux_sym_6643 x ≤ S.aux_sym_6643 y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · exfalso; rw [hy, Valuation.map_zero] at h
    exact hx ((S.w d).zero_iff.mp (le_antisymm h zero_le'))
  apply aux_le_lem_8836 ((S.aux_sym_6643).ne_zero_iff.mpr hx) ((S.aux_sym_6643).ne_zero_iff.mpr hy) (S.aux_sym_4058 x)
      (S.aux_sym_4058 y)
  rw [← S.size d x, ← S.size d y]
  exact aux_le_lem_859 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h

theorem le_of_valuation_lem_150 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ap : aux_sym_49 2
    w δ) :
    w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 := ap.mul 1 1
  have h0 := ap.add 0 0
  have hm := ap.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_one, one_mul, map_one, add_zero, map_zero, max_self, mul_zero]
      at h1 h0 hm
  have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rw [e1, Valuation.map_neg] at h1
  have e0 : δ 0 - δ 0 - δ 0 = -δ 0 := by ring
  rw [e0, Valuation.map_neg] at h0
  have aux_sym_6653 : δ 0 = 0 := (w.zero_iff).mp (le_antisymm h0 zero_le')
  refine ⟨h1, ?_⟩
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, aux_sym_6653]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  simpa [Valuation.map_neg] using hm

theorem eq_of_derivation_lem_320 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g := by
  unfold aux_sym_4775 symbol; ring

theorem le_of_valuation_derivation_lem_43 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) ≤ w (aux_sym_165 D h) := by
  have e : aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * aux_sym_165 D h / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hm := ap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have aux_sym_5848 : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  have h_step_17737 : (0 : Γ) < w (g * g') := zero_lt_iff.mpr ((w.ne_zero_iff).mpr (mul_ne_zero hg hg'))
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ aux_sym_5848,
    div_mul_eq_mul_div, div_le_iff₀ h_step_17737, Valuation.map_mul]
  calc w (δ (g * g') - g * δ g' - g' * δ g) * w (aux_sym_165 D h) ≤ w 2 * (w g * w g') * w (aux_sym_165 D h) := by
        gcongr
    _ = _ := by ac_rfl

theorem le_of_valuation_derivation_lem_340 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (h : F) :
    w (aux_sym_4775 D δ 1 h) ≤ w (aux_sym_165 D h) ∧ w (aux_sym_4775 D δ (-1) h) ≤ w (aux_sym_165 D h) := by
  have aux_sym_5848 : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  obtain ⟨h1, hm1⟩ := le_of_valuation_lem_150 ap
  have e1 : aux_sym_4775 D δ 1 h = δ 1 * aux_sym_165 D h / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165; rw [Derivation.map_one_eq_zero]; ring
  have em : aux_sym_4775 D δ (-1) h = -(δ (-1) * aux_sym_165 D h / 2) := by
    unfold aux_sym_4775 symbol aux_sym_165; rw [map_neg, Derivation.map_one_eq_zero]; ring
  rw [e1, em, Valuation.map_neg, Valuation.map_div, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  constructor
  · rw [div_le_iff₀ aux_sym_5848]
    calc w (δ 1) * w (aux_sym_165 D h) ≤ w 2 * w (aux_sym_165 D h) := by gcongr
      _ = _ := by ac_rfl
  · rw [div_le_iff₀ aux_sym_5848]
    calc w (δ (-1)) * w (aux_sym_165 D h) ≤ w 2 * w (aux_sym_165 D h) := by gcongr
      _ = _ := by ac_rfl

theorem eq_of_derivation_lem_130 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) :
    aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165; rw [map_neg, neg_div_neg_eq]

theorem le_of_valuation_derivation_lem_108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (aux_sym_4775 D δ (-x) (-y) - aux_sym_4775 D δ x y) ≤ max (w (aux_sym_165 D x)) (w (aux_sym_165 D y)) := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  have a1 := le_of_valuation_derivation_lem_43 D ap h2 (neg_ne_zero.mpr one_ne_zero) hx hny
  have a2 := (le_of_valuation_derivation_lem_340 D ap h2 (-y)).2
  have a3 := le_of_valuation_derivation_lem_43 D ap h2 (neg_ne_zero.mpr one_ne_zero) hy hx
  have aux_sym_6438 := (le_of_valuation_derivation_lem_340 D ap h2 x).2
  rw [eq_of_derivation_lem_130] at a1 a2
  have e : aux_sym_4775 D δ (-x) (-y) - aux_sym_4775 D δ x y = (aux_sym_4775 D δ (-1 * x) (-y) - aux_sym_4775 D δ (-1) (-y) - aux_sym_4775 D δ x
      (-y)) +
      aux_sym_4775 D δ (-1) (-y) - (aux_sym_4775 D δ (-1 * y) x - aux_sym_4775 D δ (-1) x - aux_sym_4775 D δ y x) - aux_sym_4775 D δ (-1) x := by
    rw [eq_of_derivation_lem_320 D δ x (-y), eq_of_derivation_lem_320 D δ x y]
    simp only [neg_one_mul]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (aux_sym_6438.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  exact a1.trans (le_max_right _ _)

theorem le_of_valuation_derivation_lem_192 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (aux_sym_4775 D δ x⁻¹ (y * x⁻¹) + aux_sym_4775 D δ x y) ≤ max (w (aux_sym_165 D x)) (w (aux_sym_165 D (y * x⁻¹)))
        := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hz : y * x⁻¹ ≠ 0 := mul_ne_zero hy hxi
  have a1 := le_of_valuation_derivation_lem_43 D ap h2 hx hxi hz
  have a2 := (le_of_valuation_derivation_lem_340 D ap h2 (y * x⁻¹)).1
  have a3 := le_of_valuation_derivation_lem_43 D ap h2 hy hxi hx
  have aux_sym_6438 := le_of_valuation_derivation_lem_43 D ap h2 hx hxi hx
  have aux_sym_6135 := (le_of_valuation_derivation_lem_340 D ap h2 x).1
  rw [mul_inv_cancel₀ hx] at a1 aux_sym_6438
  have hs : aux_sym_4775 D δ x x = 0 := by unfold aux_sym_4775 symbol; ring
  have e : aux_sym_4775 D δ x⁻¹ (y * x⁻¹) + aux_sym_4775 D δ x y = -(aux_sym_4775 D δ 1 (y * x⁻¹) - aux_sym_4775 D δ x (y * x⁻¹) - aux_sym_4775 D δ
      x⁻¹ (y * x⁻¹))
      + aux_sym_4775 D δ 1 (y * x⁻¹) + (aux_sym_4775 D δ (y * x⁻¹) x - aux_sym_4775 D δ y x - aux_sym_4775 D δ x⁻¹ x)
      - (aux_sym_4775 D δ 1 x - aux_sym_4775 D δ x x - aux_sym_4775 D δ x⁻¹ x) + aux_sym_4775 D δ 1 x := by
    rw [eq_of_derivation_lem_320 D δ x (y * x⁻¹), eq_of_derivation_lem_320 D δ x y, hs]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (aux_sym_6135.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (aux_sym_6438.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  rw [Valuation.map_neg]; exact a1.trans (le_max_right _ _)

theorem le_of_derivation_lem_99 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.aux_sym_6643 (aux_sym_4775 D (S.δ d) g h - aux_sym_4775 D S.δ0 g h) ≤ max (S.aux_sym_6643 (aux_sym_165 D g)) (S.aux_sym_6643 (aux_sym_165 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have eg := hφ g
  have aux_sym_8600 := hφ h
  simp only [Nat.cast_ofNat] at eg aux_sym_8600
  have e : aux_sym_4775 D (S.δ d) g h - aux_sym_4775 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * aux_sym_165 D h / 2 - (S.δ d h - S.δ0 h - φ * D h) / h * aux_sym_165 D g /
          2 := by
    unfold aux_sym_4775 symbol aux_sym_165; field_simp; ring
  have aux_sym_5848 : (0 : Γ) < S.aux_sym_6643 2 := zero_lt_iff.mpr ((S.aux_sym_6643.ne_zero_iff).mpr h2)
  have h_step_17737 : (0 : Γ) < S.aux_sym_6643 g := zero_lt_iff.mpr ((S.aux_sym_6643.ne_zero_iff).mpr hg)
  have h_step_16362 : (0 : Γ) < S.aux_sym_6643 h := zero_lt_iff.mpr ((S.aux_sym_6643.ne_zero_iff).mpr hh)
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (le_max_right _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ aux_sym_5848,
        div_mul_eq_mul_div,
      div_le_iff₀ h_step_17737]
    calc S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) * S.aux_sym_6643 (aux_sym_165 D h) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g * S.aux_sym_6643 (aux_sym_165 D h) :=
        by gcongr
      _ = _ := by ac_rfl
  · refine le_trans ?_ (le_max_left _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ aux_sym_5848,
        div_mul_eq_mul_div,
      div_le_iff₀ h_step_16362]
    calc S.aux_sym_6643 (S.δ d h - S.δ0 h - φ * D h) * S.aux_sym_6643 (aux_sym_165 D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 h * S.aux_sym_6643 (aux_sym_165 D g) :=
        by gcongr
      _ = _ := by ac_rfl

theorem le_of_derivation_lem_92 (hA : aux_sym_9507) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 :
        F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0)
    (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (d : S.Dir) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v)
    (hn : aux_sym_7087 D (S.w d) v) (h_step_15702 : (2 : F) ≠ 0) :
    S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 v - aux_sym_1012 D (S.δ d) (q d) v) ≤
      S.aux_sym_6643 2 * size D S.aux_sym_6643 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ^ 2 := by
  have h_step_42453 := le_of_derivation_lem_71 S d aux_sym_6589 hn
  set b := (v 0 + v 1) / v 3 with h_step_48490
  set U := -v 1 / v 3 with hU
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using aux_sym_6589.eq
  have h3 := aux_sym_6589.ne 3
  have e1 : -v 2 / v 3 = 1 + b := by
    rw [h_step_48490]; field_simp; linear_combination -hs
  have h_step_23455 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.mpr (aux_sym_6589.ne 1)) h3
  have aux_sym_989 : b ≠ 0 := div_ne_zero (aux_sym_6589.off 0 1 (by decide)) h3
  have h_step_35433 : (1 + b) ≠ 0 := by rw [← e1]; exact div_ne_zero (neg_ne_zero.mpr (aux_sym_6589.ne 2)) h3
  obtain ⟨_, aux_sym_3145, h_step_12017⟩ := hn
  have h_step_10890 : (0 : Γ) < S.w d (v 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr h3)
  have aux_sym_7917 : S.w d b ≤ 1 := by
    rw [h_step_48490, Valuation.map_div, div_le_iff₀ h_step_10890, one_mul]; exact h_step_12017.le
  have h_step_41653 : S.w d (v 2) = S.w d (v 3) := by
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  have h_step_29032 : S.w d (1 + b) = 1 := by
    rw [← e1, Valuation.map_div, Valuation.map_neg, h_step_41653, div_self h_step_10890.ne']
  have h1b : S.aux_sym_6643 (1 + b) = 1 := by
    have h_step_8080 : S.aux_sym_6643 (v 3) ≠ 0 := (S.aux_sym_6643.ne_zero_iff).mpr h3
    rw [← e1, Valuation.map_div, Valuation.map_neg, h_step_42453.2.1, div_self h_step_8080]
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_38452 : S.w d 2 < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := le_of_derivation_lem_50 S d (x := 1) (y := 2) (by rwa [Valuation.map_one])
    rw [Valuation.map_one] at this
    exact absurd h2 (not_lt.mpr this)
  have hL := (hA.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) (hq d) U b U h_step_23455 aux_sym_989
      h_step_23455).2.2.2 aux_sym_7917 h_step_29032
  have h_step_3475 := hA.2.2.2 K F D u hu S q0 q hB aux_sym_2439 hq d U (1 + b) h_step_23455 h_step_35433
  rw [e1]
  set s := size D S.aux_sym_6643 S.δ0 U (1 + b) with h_step_2211
  have h_step_54317 : S.aux_sym_6643 (aux_sym_165 D U) ≤ s := le_max_of_le_right (le_max_left _ _)
  set N := (1 + b) ^ 2 * aux_sym_198 D (S.δ d) (q d) U (1 + b) - b ^ 2 * aux_sym_198 D (S.δ d) (q d) U b -
    b * aux_sym_165 D U * (aux_sym_165 D b - aux_sym_165 D U) with h_step_50861
  have hN : S.aux_sym_6643 N ≤ S.aux_sym_6643 2 * s ^ 2 := by
    by_cases hM : S.w d (aux_sym_4775 D (S.δ d) U (1 + b)) ≤ S.w d (aux_sym_165 D U)
    · rw [max_eq_right hM] at hL
      have ht := le_of_derivation_lem_50 S d (x := N) (y := 2 * aux_sym_165 D U * aux_sym_165 D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      rw [sq]; gcongr
    · rw [max_eq_left (not_le.mp hM).le] at hL
      have ht := le_of_derivation_lem_50 S d (x := N) (y := 2 * aux_sym_4775 D (S.δ d) U (1 + b) * aux_sym_165 D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      have hj : S.aux_sym_6643 (aux_sym_4775 D (S.δ d) U (1 + b)) ≤ s := by
        have e : aux_sym_4775 D (S.δ d) U (1 + b) = (aux_sym_4775 D (S.δ d) U (1 + b) - aux_sym_4775 D S.δ0 U (1 + b)) + aux_sym_4775 D
            S.δ0 U (1 + b) := by
          ring
        rw [e]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ (le_max_left _ _))
        exact (le_of_derivation_lem_99 S d h_step_15702 h_step_23455 h_step_35433).trans (le_max_right _ _)
      rw [sq]; gcongr
  have key : aux_sym_260 D S.δ0 q0 v - aux_sym_1012 D (S.δ d) (q d) v =
      -(aux_sym_198 D (S.δ d) (q d) U (1 + b) - aux_sym_198 D S.δ0 q0 U (1 + b)) + N / (1 + b) ^ 2 := by
    have h_step_317 : aux_sym_260 D S.δ0 q0 v = aux_sym_198 D S.δ0 q0 U (1 + b) := by unfold aux_sym_260; rw [e1]
    have h_step_4071 : aux_sym_1012 D (S.δ d) (q d) v =
        (b ^ 2 * aux_sym_198 D (S.δ d) (q d) U b + b * aux_sym_165 D U * (aux_sym_165 D b - aux_sym_165 D U)) / (1 + b) ^ 2 := rfl
    rw [h_step_317, h_step_4071, h_step_50861]; field_simp; ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_neg]; exact h_step_3475
  · rw [Valuation.map_div, map_pow, h1b, one_pow, div_one]; exact hN

theorem eq_of_valuation_lem_45 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm
    (Fin 4)) :
    aux_sym_4 w (v ∘ τ) = aux_sym_4 w v := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem eq_of_valuation_derivation_lem_138 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm (Fin 4)) : aux_sym_2 D w (v ∘ τ) = aux_sym_2 D w v := by
  unfold aux_sym_2 pp
  rw [eq_of_valuation_lem_45]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (v c.1 * v c.2 * aux_sym_165 D (v c.1 / v c.2) ^ 7) / aux_sym_4 w v ^ 2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((v ∘ τ) c.1 * (v ∘ τ) c.2 * aux_sym_165 D ((v ∘ τ) c.1 / (v ∘ τ)
          c.2) ^ 7) /
        aux_sym_4 w v ^ 2) (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa using this

theorem prod_eq_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {v : Fin 4 → F} (aux_sym_6589 : ∀ i, v i ≠ 0) (h0 : w (v 0) = aux_sym_4 w v) (i j k : Fin 4)
    (hp : (∏ i, v i) = v 0 * v i * v j * v k) :
    w ((∏ i, v i) ^ 2 * aux_sym_165 D (v i / v j) ^ 14 / v 0 ^ 8) = pp D w v i j ^ 2 * w (v k / v 0) ^ 2
        := by
  unfold pp
  rw [← h0, hp]
  have h_step_44196 := aux_sym_6589 0
  have e : (v 0 * v i * v j * v k) ^ 2 * aux_sym_165 D (v i / v j) ^ 14 / v 0 ^ 8 =
      (v i * v j * aux_sym_165 D (v i / v j) ^ 7 / v 0 ^ 2) ^ 2 * (v k / v 0) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem prod_eq_of_valuation_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {v : Fin 4 → F} (aux_sym_6589 : ∀ i, v i ≠ 0) (h0 : w (v 0) = aux_sym_4 w v) :
    w ((∏ i, v i) ^ 2 * aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) = aux_sym_7353 D w δ v ^ 2 := by
  unfold aux_sym_7353
  rw [← h0]
  have h_step_44196 := aux_sym_6589 0
  have e : (∏ i, v i) ^ 2 * aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8 =
      ((∏ i, v i) * aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3) ^ 7 / v 0 ^ 4) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem eq_of_valuation_derivation_lem_285 (hS : auxDef_180) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : aux_sym_49 2 w δ) (fr : AuxStruct248 w δ q) {v : Fin 4 → F} (aux_sym_6589 : aux_sym_9970 D v) (τ : Perm (Fin 4))
    (hz : aux_sym_6 D w (v ∘ τ) < aux_sym_2 D w v) : aux_sym_5734 D w δ v = aux_sym_5278 D w δ (v ∘ τ) := by
  rw [← (hS K F D v aux_sym_6589 w δ q h2 ap fr).2.1 τ]
  exact (hS K F D (v ∘ τ) (of_derivation_lem_228 aux_sym_6589 τ) w δ q h2 ap fr).2.2 (by rwa [eq_of_valuation_derivation_lem_138])

theorem eq_of_valuation_derivation_lem_87 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (hn : ¬ aux_sym_7087 D w t) (h0 : w (t 0) = aux_sym_4 w t) :
    aux_sym_6248 D w δ t = aux_sym_7353 D w δ t := by
  unfold aux_sym_6248; rw [if_neg hn, if_pos h0]

theorem eq_of_valuation_lem_318 {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F) (e : Γ)
    (aux_sym_3145 : w (t 0 + t 1) = aux_sym_4 w t) (aux_sym_9897 : aux_sym_43 w t = 1) (hA : aux_sym_4 w t ≠ 0) :
    ((w (t 0 + t 1) / aux_sym_4 w t) ^ 7 * e ^ 2 / aux_sym_43 w t ^ 5) ^ 7 = e ^ 14 := by
  rw [aux_sym_3145, div_self hA, aux_sym_9897]; simp only [one_pow, one_mul, div_one]; rw [← pow_mul]

theorem ne_zero_of_valuation_derivation_lem_27 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) :
    aux_sym_6248 D w δ t ^ 14 ≤ aux_sym_5278 D w δ t ∧ (w (t 0 + t 1) = aux_sym_4 w t → aux_sym_43 w t = 1 → aux_sym_4 w t ≠ 0 →
      aux_sym_2 D w t ^ 14 ≤ aux_sym_5278 D w δ t) := by
  refine ⟨le_max_of_le_right (le_max_right _ _), fun aux_sym_3145 aux_sym_9897 hA => ?_⟩
  unfold aux_sym_5278
  rw [eq_of_valuation_lem_318 w t _ aux_sym_3145 aux_sym_9897 hA]
  exact le_max_of_le_left (le_max_right _ _)

theorem aux_le_lem_10134 {y e : Γ} (h : y ≤ e ^ 2) : y ^ 7 ≤ e ^ 14 :=
  (pow_le_pow_left' h 7).trans_eq (by rw [← pow_mul])

theorem le_of_valuation_lem_74 {F : Type} [Field F] (w : Valuation F Γ) (P a : F) {z z' : F}
    (h : w z ≤ w z') : w (P ^ 2 * z ^ 14 / a ^ 8) ≤ w (P ^ 2 * z' ^ 14 / a ^ 8) := by
  simp only [map_div₀, map_mul, map_pow]
  gcongr
  all_goals exact zero_le'

theorem prod_le_of_valuation_derivation_lem_2 (hS : auxDef_180) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : aux_sym_49 2 w δ) (fr : AuxStruct248 w δ q) {v : Fin 4 → F} (aux_sym_6589 : aux_sym_9970 D v) (h_step_15702 : (2 : F) ≠ 0)
    (h0 : w (v 0) = aux_sym_4 w v) (aux_sym_3145 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3))
    (hb : w (v 0 + v 1) ≤ w (v 3)) (aux_sym_3246 : ∀ i, ¬ aux_sym_7087 D w (aux_sym_7863 i v)) :
    w ((∏ i, v i) ^ 2 * aux_sym_165 D (v 1 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ aux_sym_5734 D w δ v ∧
    w ((∏ i, v i) ^ 2 * aux_sym_165 D (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ aux_sym_5734 D w δ v ∧
    w ((∏ i, v i) ^ 2 * aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ aux_sym_5734 D w δ v := by
  have aux_sym_8036 := aux_sym_6589.ne
  have h_step_24319 : (∏ i, v i) = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  have h_step_45095 := prod_eq_of_valuation_derivation_lem D w aux_sym_8036 h0 1 3 2 (by rw [h_step_24319]; ring)
  have h_step_30173 := prod_eq_of_valuation_derivation_lem D w aux_sym_8036 h0 2 3 1 (by rw [h_step_24319]; ring)
  have h_step_8429 := prod_eq_of_valuation_derivation_lem D w aux_sym_8036 h0 2 1 3 (by rw [h_step_24319]; ring)
  have h_step_26091 := prod_eq_of_valuation_derivation_lem_7 D w δ aux_sym_8036 h0
  have h_step_37854 : w (v 0) ≠ 0 := (w.ne_zero_iff).mpr (aux_sym_8036 0)
  have hle : ∀ i, w (v i) ≤ w (v 0) := fun i => h0 ▸ Finset.le_sup (f := fun i => w (v i))
      (Finset.mem_univ i)
  have hr : ∀ i, w (v i / v 0) ≤ 1 := fun i => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h_step_37854), one_mul]; exact hle i
  have hr1 : w (v 1 / v 0) = 1 := by rw [Valuation.map_div, ← aux_sym_3145, div_self h_step_37854]
  have hpp : ∀ i j, pp D w v i j ≤ aux_sym_2 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_step_670 : pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ aux_sym_2 D w v ^ 2 := by
    calc pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ aux_sym_2 D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 1 3
          · exact hr 2
      _ = _ := by rw [one_pow, mul_one]
  have h_step_21443 : pp D w v 2 3 ^ 2 * w (v 1 / v 0) ^ 2 ≤ aux_sym_2 D w v ^ 2 := by
    rw [hr1, one_pow, mul_one]; gcongr; exact hpp 2 3
  have h_step_45862 : pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ aux_sym_2 D w v ^ 2 := by
    calc pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ aux_sym_2 D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 2 1
          · exact hr 3
      _ = _ := by rw [one_pow, mul_one]

  have h_step_11671 : ∀ t : Fin 4 → F, (aux_sym_7353 D w δ t ^ 2) ^ 7 = aux_sym_7353 D w δ t ^ 14 := fun t => by rw [←
      pow_mul]
  have h_step_23470 : w (v 2 / v 0) = w (v 3 / v 0) := by rw [Valuation.map_div, Valuation.map_div, h23]
  have hρ : w (v 3 / v 0) ≠ 0 := (w.ne_zero_iff).mpr (div_ne_zero (aux_sym_8036 3) (aux_sym_8036 0))
  rw [h_step_45095, h_step_30173]
  by_cases hz : auxDef_5698 D w v
  swap
  · have hR : aux_sym_5734 D w δ v =
        max (aux_sym_2 D w v) (Finset.univ.sup fun k => aux_sym_7353 D w δ (v ∘ Equiv.swap 0 k)) ^ 14 := by
      unfold aux_sym_5734; rw [dif_neg hz]
    rw [hR, h_step_26091, h_step_11671]
    have hjk : aux_sym_7353 D w δ v ≤ Finset.univ.sup fun k => aux_sym_7353 D w δ (v ∘ Equiv.swap 0 k) := by
      have := Finset.le_sup (f := fun k => aux_sym_7353 D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
      simpa [Equiv.swap_self] using this
    refine ⟨aux_le_lem_10134 (h_step_670.trans ?_), aux_le_lem_10134 (h_step_21443.trans ?_), ?_⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_left _ _
    · gcongr; exact hjk.trans (le_max_right _ _)
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  ·
    have ht : aux_sym_7863 0 v = v := by funext j; simp [aux_sym_7863]
    change aux_sym_6 D w (aux_sym_7863 0 v) < aux_sym_2 D w v at hi
    rw [ht] at hi
    have aux_sym_1930 := aux_sym_3246 0
    rw [ht] at aux_sym_1930
    rw [(hS K F D v aux_sym_6589 w δ q h2 ap fr).2.2 hi, h_step_26091, h_step_11671]
    have he : w (v 0 + v 1) = w (v 3) :=
      le_antisymm hb (not_lt.mp fun hlt => aux_sym_1930 ⟨hi, lt_of_lt_of_le hlt ((hle 3).trans aux_sym_3145.le), hlt⟩)
    have aux_sym_9897 : aux_sym_43 w v = w (v 3 / v 0) := by
      unfold aux_sym_43
      rw [← aux_sym_3145, max_self, h23, max_self, min_eq_right (hle 3), ← h0, Valuation.map_div]
    have aux_sym_10464 : (w (v 3 / v 0) ^ 2 * aux_sym_2 D w v ^ 2) ^ 7 ≤ aux_sym_5278 D w δ v := by
      calc (w (v 3 / v 0) ^ 2 * aux_sym_2 D w v ^ 2) ^ 7 =
            ((w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5) ^ 7 := by
            rw [he, aux_sym_9897, ← h0, ← Valuation.map_div]
            congr 1
            symm
            rw [div_eq_iff (pow_ne_zero 5 hρ), mul_right_comm, ← pow_add]
        _ ≤ aux_sym_5278 D w δ v := by unfold aux_sym_5278; exact le_max_of_le_left (le_max_right _ _)
    refine ⟨(pow_le_pow_left' ?_ 7).trans aux_sym_10464, ?_, ?_⟩
    · rw [h_step_23470, mul_comm]; gcongr; exact hpp 1 3
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _ : _ ≤ aux_sym_5278 D w δ v))
      rw [hr1, one_pow, mul_one, sq]
      exact pow_le_pow_left' (mul_le_mul' (hpp 2 3) (le_max_right _ _)) 7
    · have h := (ne_zero_of_valuation_derivation_lem_27 D w δ v).1
      rwa [eq_of_valuation_derivation_lem_87 D w δ v aux_sym_1930 h0] at h
  ·
    change aux_sym_6 D w (aux_sym_7863 1 v) < aux_sym_2 D w v at hi
    have hR := eq_of_valuation_derivation_lem_285 hS D w δ q h2 ap fr aux_sym_6589 (Equiv.swap 1 (Fin.succ 1)) hi
    change aux_sym_5734 D w δ v = aux_sym_5278 D w δ (aux_sym_7863 1 v) at hR
    have hnt := aux_sym_3246 1
    set t := aux_sym_7863 1 v with h_step_40009
    have t0 : t 0 = v 0 := by simp [h_step_40009, aux_sym_7863, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 2 := by simp [h_step_40009, aux_sym_7863]
    have t2 : t 2 = v 1 := by simp [h_step_40009, aux_sym_7863]
    have aux_sym_9222 : t 3 = v 3 := by simp [h_step_40009, aux_sym_7863, Equiv.swap_apply_of_ne_of_ne]
    have hnA : aux_sym_4 w t = aux_sym_4 w v := eq_of_valuation_lem_45 w v _
    have h_step_41290 : aux_sym_2 D w t = aux_sym_2 D w v := eq_of_valuation_derivation_lem_138 D w v _
    have aux_sym_6565 : aux_sym_6 D w t < aux_sym_2 D w t := by rw [h_step_41290]; exact hi
    have he : w (t 0 + t 1) = aux_sym_4 w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 2).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 2))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨aux_sym_6565, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, aux_sym_9222, ← h23, heq]; exact hc
    have aux_sym_9897 : aux_sym_43 w t = 1 := by
      unfold aux_sym_43
      rw [t0, t1, t2, aux_sym_9222, hnA, ← h0, ← aux_sym_3145, max_eq_left (hle 2), max_eq_left (hle 3), min_self,
          div_self h_step_37854]
    have hT := (ne_zero_of_valuation_derivation_lem_27 D w δ t).2 he aux_sym_9897 (by rw [hnA, ← h0]; exact h_step_37854)
    rw [h_step_41290] at hT
    have aux_sym_2202 : (∏ i, t i) = ∏ i, v i := by
      simp only [h_step_40009, aux_sym_7863, Function.comp]; exact Equiv.prod_comp _ v
    have hjk : aux_sym_7353 D w δ t = aux_sym_7353 D w δ v := by
      unfold aux_sym_7353
      rw [hnA, aux_sym_2202, t1, t2, aux_sym_9222, eq_of_derivation_lem_320 D δ (v 2 / v 3), Odd.neg_pow (by decide),
          mul_neg,
        Valuation.map_neg]
    have hjs := (ne_zero_of_valuation_derivation_lem_27 D w δ t).1
    rw [eq_of_valuation_derivation_lem_87 D w δ t hnt (by rw [t0, hnA, h0]), hjk] at hjs
    rw [hR, h_step_26091, h_step_11671]
    exact ⟨(aux_le_lem_10134 h_step_670).trans hT, (aux_le_lem_10134 h_step_21443).trans hT, hjs⟩
  ·
    change aux_sym_6 D w (aux_sym_7863 2 v) < aux_sym_2 D w v at hi
    have hR := eq_of_valuation_derivation_lem_285 hS D w δ q h2 ap fr aux_sym_6589 (Equiv.swap 1 (Fin.succ 2)) hi
    change aux_sym_5734 D w δ v = aux_sym_5278 D w δ (aux_sym_7863 2 v) at hR
    have hnt := aux_sym_3246 2
    set t := aux_sym_7863 2 v with h_step_40009
    have t0 : t 0 = v 0 := by simp [h_step_40009, aux_sym_7863, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 3 := by simp [h_step_40009, aux_sym_7863]
    have t2 : t 2 = v 2 := by simp [h_step_40009, aux_sym_7863, Equiv.swap_apply_of_ne_of_ne]
    have aux_sym_9222 : t 3 = v 1 := by simp [h_step_40009, aux_sym_7863]
    have hnA : aux_sym_4 w t = aux_sym_4 w v := eq_of_valuation_lem_45 w v _
    have h_step_41290 : aux_sym_2 D w t = aux_sym_2 D w v := eq_of_valuation_derivation_lem_138 D w v _
    have aux_sym_6565 : aux_sym_6 D w t < aux_sym_2 D w t := by rw [h_step_41290]; exact hi
    have he : w (t 0 + t 1) = aux_sym_4 w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 3).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 3))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨aux_sym_6565, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, aux_sym_9222, ← aux_sym_3145]; exact hc
    have aux_sym_9897 : aux_sym_43 w t = 1 := by
      unfold aux_sym_43
      rw [t0, t1, t2, aux_sym_9222, hnA, ← h0, ← aux_sym_3145, max_eq_left (hle 3), max_eq_right (hle 2), min_self,
          div_self h_step_37854]
    have hT := (ne_zero_of_valuation_derivation_lem_27 D w δ t).2 he aux_sym_9897 (by rw [hnA, ← h0]; exact h_step_37854)
    rw [h_step_41290] at hT
    have aux_sym_2202 : (∏ i, t i) = ∏ i, v i := by
      simp only [h_step_40009, aux_sym_7863, Function.comp]; exact Equiv.prod_comp _ v
    have hjs := (ne_zero_of_valuation_derivation_lem_27 D w δ t).1
    rw [eq_of_valuation_derivation_lem_87 D w δ t hnt (by rw [t0, hnA, h0])] at hjs
    have h_step_6257 := prod_eq_of_valuation_derivation_lem_7 D w δ (v := t)
      (fun i => by simp only [h_step_40009, aux_sym_7863, Function.comp]; exact aux_sym_8036 _)
      (by rw [t0, hnA, h0])
    rw [aux_sym_2202, t0, t1, t2, aux_sym_9222] at h_step_6257
    have hx : v 1 / v 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
    have hy : v 2 / v 3 ≠ 0 := div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3)
    have hinv := le_of_valuation_derivation_lem_192 D ap h_step_15702 hx hy
    have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
    have e2 : v 2 / v 3 * (v 3 / v 1) = v 2 / v 1 := by
      have := aux_sym_8036 3; field_simp
    rw [e1, e2] at hinv
    have h_step_3397 : w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3)) ≤
        max (w (aux_sym_4775 D δ (v 3 / v 1) (v 2 / v 1))) (max (w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 2 / v
            1)))) := by
      have e : aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3) =
          (aux_sym_4775 D δ (v 3 / v 1) (v 2 / v 1) + aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3)) - aux_sym_4775 D δ (v 3 / v 1)
                   (v 2 / v 1) := by
        ring
      rw [e]
      exact (w.map_sub _ _).trans (max_le (hinv.trans (le_max_right _ _)) (le_max_left _ _))
    rw [hR]
    refine ⟨(aux_le_lem_10134 h_step_670).trans hT, (aux_le_lem_10134 h_step_21443).trans hT, ?_⟩
    rcases le_max_iff.mp h_step_3397 with h | h
    · refine (pow_le_pow_left' (le_of_valuation_lem_74 w _ _ h) 7).trans ?_
      rw [h_step_6257, h_step_11671]; exact hjs
    rcases le_max_iff.mp h with h | h
    · refine (pow_le_pow_left' (le_of_valuation_lem_74 w _ _ h) 7).trans ?_
      rw [h_step_45095]; exact (aux_le_lem_10134 h_step_670).trans hT
    · refine (pow_le_pow_left' (le_of_valuation_lem_74 w _ _ h) 7).trans ?_
      rw [h_step_8429]; exact (aux_le_lem_10134 h_step_45862).trans hT

theorem le_of_valuation_lem_383 {F : Type} [Field F] (w : Valuation F Γ) {X z P a : F} (ha : a ≠ 0)
    (h : w X ≤ w 2 * w z ^ 2) :
    w (P ^ 2 * (X / a) ^ 7 / a) ≤ w 2 ^ 7 * w (P ^ 2 * z ^ 14 / a ^ 8) := by
  have e : P ^ 2 * (X / a) ^ 7 / a = P ^ 2 * X ^ 7 / a ^ 8 := by field_simp
  rw [e]
  simp only [map_div₀, map_mul, map_pow]
  calc w P ^ 2 * w X ^ 7 / w a ^ 8 ≤ w P ^ 2 * (w 2 * w z ^ 2) ^ 7 / w a ^ 8 := by
        gcongr
        all_goals exact zero_le'
    _ = w 2 ^ 7 * (w P ^ 2 * w z ^ 14 / w a ^ 8) := by
        rw [mul_pow, ← pow_mul, show 2 * 7 = 14 from rfl, mul_div_assoc, mul_div_assoc,
            mul_div_assoc,
          mul_left_comm]

theorem le_of_derivation_lem_33 (hA : aux_sym_9507) (hS : auxDef_180) (hN : auxDef_8159) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : aux_sym_7087 D (S.w d) (u ∘ σ)) (h_step_48525 : ¬ aux_sym_7087 D S.aux_sym_6643 (u ∘ σ)) (aux_sym_3246 : (∀ i, ¬ aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i (u ∘ σ))))
    (h_step_51736 : S.aux_sym_6643 ((u ∘ σ) 0) = aux_sym_4 S.aux_sym_6643 (u ∘ σ)) :
    aux_sym_344 S.aux_sym_6643 u ((aux_sym_260 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (aux_sym_1012 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have aux_sym_6589 := of_derivation_lem_228 hu σ
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    intro h0; apply h; rw [map_ofNat, map_zero]; exact h0
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_42453 := le_of_derivation_lem_71 S d aux_sym_6589 h1
  have h_step_20283 := le_of_derivation_lem_92 hA D u hu S q0 q hB aux_sym_2439 hq d (u ∘ σ) aux_sym_6589 h1 h_step_15702
  have aux_sym_7917 := prod_le_of_valuation_derivation_lem_2 hS D S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439 aux_sym_6589 h_step_15702 h_step_51736 h_step_42453.2.2 h_step_42453.2.1
      h_step_42453.1 aux_sym_3246
  have h_step_10213 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_5734 D S.aux_sym_6643 S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439).2.1 σ).symm
  set v := u ∘ σ with h_step_46596
  have aux_sym_8036 := aux_sym_6589.ne
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have hy : v 2 / v 3 ≠ 0 := div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3)
  have aux_sym_2965 : size D S.aux_sym_6643 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤
      max (S.aux_sym_6643 (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 2 / v 3))) (max (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3))) (S.aux_sym_6643 (aux_sym_165 D
          (v 2 / v 3)))) := by
    unfold size
    rw [neg_div, neg_div, eq_of_derivation_lem_130, eq_of_derivation_lem_130]
    refine max_le ?_ (le_max_right _ _)
    have hj := le_of_valuation_derivation_lem_108 D S.aux_sym_1668 h_step_15702 hx hy
    have e : aux_sym_4775 D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) =
        (aux_sym_4775 D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) - aux_sym_4775 D S.δ0 (v 1 / v 3) (v 2 / v 3)) +
          aux_sym_4775 D S.δ0 (v 1 / v 3) (v 2 / v 3) := by ring
    rw [e]
    exact (S.aux_sym_6643.map_add _ _).trans (max_le (hj.trans (le_max_right _ _)) (le_max_left _ _))
  have hpu : (∏ i, u i) = ∏ i, v i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = v 0 := by rw [h_step_46596, Function.comp, hσ]
  have hfin : ∀ z : F, size D S.aux_sym_6643 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ S.aux_sym_6643 z →
      S.aux_sym_6643 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 v →
      aux_sym_344 S.aux_sym_6643 u ((aux_sym_260 D S.δ0 q0 v / v 0) - (aux_sym_1012 D (S.δ d) (q d) v / v 0)) ≤
        S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    intro z hz hG
    unfold aux_sym_344
    rw [hpu, hu0, ← sub_div, h_step_10213]
    have hX : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 v - aux_sym_1012 D (S.δ d) (q d) v) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 z ^ 2 :=
      h_step_20283.trans (by gcongr)
    calc S.aux_sym_6643 ((∏ i, v i) ^ 2 * ((aux_sym_260 D S.δ0 q0 v - aux_sym_1012 D (S.δ d) (q d) v) / v 0) ^ 7 / v 0) ^ 7
        ≤ (S.aux_sym_6643 2 ^ 7 * S.aux_sym_6643 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8)) ^ 7 :=
          pow_le_pow_left' (le_of_valuation_lem_383 S.aux_sym_6643 (aux_sym_8036 0) hX) 7
      _ = S.aux_sym_6643 2 ^ 49 * S.aux_sym_6643 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 := by rw [mul_pow, ← pow_mul]
      _ ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 v := by gcongr
  rcases le_max_iff.mp aux_sym_2965 with h | h
  · exact hfin _ h aux_sym_7917.2.2
  rcases le_max_iff.mp h with h | h
  · exact hfin _ h aux_sym_7917.1
  · exact hfin _ h aux_sym_7917.2.1

namespace AuxNs6521

def aux_sym_2639 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2

def P {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (v : Fin 4 → F) : Γ :=
  max (w (aux_sym_165 D (v 1 / v 3)) * max (w (v 0) / w (v 3) * w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 0 / v 1))))
    (w (v 0) / w (v 3) * max (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1))) (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)))) ^ 2)

def B {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (v : Fin 4 → F) : Γ :=
  max (max (w (aux_sym_165 D (v 1 / v 3)) * w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)) * w (aux_sym_165 D (v 2 / v 3))))
    (max (w (v 0) / w (v 3) * max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3))) ^ 2) (w (v 3 * aux_sym_2639 D δ q v)))

def aux_decl_150 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  aux_sym_198 D δ q (-v 1 / v 3) (-v 0 / v 3) - 2 * aux_sym_165 D (-v 1 / v 3) ^ 2 - aux_sym_198 D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)

def e2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  (1 + -(v 0 + v 1) / v 1) ^ 2 * aux_sym_198 D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) -
    (-(v 0 + v 1) / v 1) ^ 2 * aux_sym_198 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) -
    -(v 0 + v 1) / v 1 * aux_sym_165 D (-v 1 / v 3) * (aux_sym_165 D (-(v 0 + v 1) / v 1) - aux_sym_165 D (-v 1 / v 3))

def aux_sym_7858 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  aux_sym_198 D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) - aux_sym_198 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - aux_sym_165 D (-v 1 / v 3) ^ 2

def aux_decl_21 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) : F :=
  2 * aux_sym_165 D (v 1 / v 3) * (-v 1 / v 3 * aux_sym_165 D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * aux_sym_165 D (v 0 / v 1))

theorem of_derivation_lem_108 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
    (hu : aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_9970 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_valuation_lem_327 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) : aux_sym_344 w (u ∘ σ) E = aux_sym_344 w u E := by
  unfold aux_sym_344
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  simp [hσ]

theorem eq_of_valuation_sum_lem_4 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (hs : ∑ i, v i = 0)
    (h3 : v 3 ≠ 0) (h23 : w (v 2) = w (v 3)) : w (1 + (v 0 + v 1) / v 3) = 1 := by
  have hs' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hs
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs'
  rw [e, Valuation.map_neg, map_div₀, h23, div_self]
  exact (Valuation.ne_zero_iff w).2 h3

theorem le_of_valuation_lem_484 {F : Type} [Field F] (w : Valuation F Γ) (X Y c : F) (hc : c ≠ 0)
    (hX : w X ≤ w c) : w (X * Y / c) ≤ w Y := by
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)),
    mul_comm (w Y)]
  gcongr

theorem eq_zero_of_valuation_lem_4 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  have h0 : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]
    exact this
  refine ⟨h0, h1, ?_⟩
  have := ha 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact this

theorem ne_zero_of_valuation_derivation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) :
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (aux_sym_4775 D δ (-g) h - aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D h)) ∧
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 → w (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) ≤ w (aux_sym_165 D h)) ∧
    (∀ g h : F, g ≠ 0 → 1 + g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * aux_sym_4775 D δ (1 + g) h - g * aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D h)) ∧
    (∀ g h : F, aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g) := by
  obtain ⟨_, h1, hm1⟩ := eq_zero_of_valuation_lem_4 w δ hap
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    by_cases h_step_17944 : (2 : F) = 0
    · simp [aux_sym_4775, h_step_17944]
    have e : aux_sym_4775 D δ (-g) h - aux_sym_4775 D δ g h = -(δ (-g) + δ g) * aux_sym_165 D h / (2 * g) := by
      unfold aux_sym_4775 symbol aux_sym_165
      rw [map_neg]
      field_simp
      ring
    rw [e]
    refine le_of_valuation_lem_484 w _ _ _ (mul_ne_zero h_step_17944 hg) ?_
    have e2 : -(δ (-g) + δ g) = -((δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1)) := by
      rw [neg_one_mul]
      ring
    rw [e2, Valuation.map_neg, map_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · exact (hm (-1) g).trans_eq (by simp)
    · rw [map_mul, mul_comm]
      gcongr
  · intro g g' h hg hg' hh
    by_cases h_step_17944 : (2 : F) = 0
    · simp [aux_sym_4775, h_step_17944]
    have e : aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h =
        (δ (g * g') - g * δ g' - g' * δ g) * aux_sym_165 D h / (2 * g * g') := by
      unfold aux_sym_4775 symbol aux_sym_165
      simp only [Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    refine le_of_valuation_lem_484 w _ _ _ (mul_ne_zero (mul_ne_zero h_step_17944 hg) hg') ?_
    rw [map_mul, map_mul, mul_assoc]
    exact hm g g'
  · intro g h hg hg1 hh h_step_17737
    by_cases h_step_17944 : (2 : F) = 0
    · simp [aux_sym_4775, h_step_17944]
    have e : (1 + g) * aux_sym_4775 D δ (1 + g) h - g * aux_sym_4775 D δ g h = (δ (1 + g) - δ g) * aux_sym_165 D h / 2 := by
      unfold aux_sym_4775 symbol aux_sym_165
      simp only [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    refine le_of_valuation_lem_484 w _ _ _ h_step_17944 ?_
    have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
    rw [e2]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
    have := ha 1 g
    rw [map_one, max_eq_left h_step_17737, mul_one] at this
    exact this
  · intro g h
    unfold aux_sym_4775 symbol
    ring

theorem aux_eq_lem_1728 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : aux_sym_6360 a = aux_sym_6360 b) (h_step_25904 : aux_sym_9748 a = 0)
    (h_step_55938 : aux_sym_9748 b = 0) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl h_step_25904 h_step_55938
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem eq_of_derivation_lem_509 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0) (h1 : aux_sym_7087 D (S.w d) v) : S.aux_sym_6643 (v 0) = S.aux_sym_6643 (v 1) := by
  unfold aux_sym_7087 at h1
  have hd : S.w d (v 0) = S.w d (v 1) := by
    by_contra aux_sym_8036
    have h := h1.2.1
    rw [Valuation.map_add_of_distinct_val (S.w d) aux_sym_8036] at h
    exact absurd h (not_lt.2 (le_max_right _ _))
  apply aux_eq_lem_1728
  · exact (Valuation.ne_zero_iff _).2 (aux_sym_6589 0)
  · exact (Valuation.ne_zero_iff _).2 (aux_sym_6589 1)
  · rw [← S.size d, ← S.size d, hd]
  · exact S.aux_sym_4058 _
  · exact S.aux_sym_4058 _

theorem eq_of_derivation_lem_628 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = D x / x - D y / y := by
  unfold aux_sym_165
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem of_derivation_lem_258 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F)
    (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) :
    v 3 * (aux_sym_2639 D δ q v - aux_sym_1012 D δ q v / v 0) * (1 + (v 0 + v 1) / v 3) ^ 2 =
      aux_decl_21 D v + -v 0 / v 1 * (-v 1 / v 3) * aux_decl_150 D δ q v + -v 1 / v 3 * e2 D δ q v / (-v 0 / v 1) -
        (-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * aux_sym_7858 D δ q v / (-v 0 / v 1) := by
  obtain ⟨heq, aux_sym_8036, hoff, -⟩ := aux_sym_6589
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have aux_sym_3145 : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hs : v 2 = -(v 0 + v 1 + v 3) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  unfold aux_sym_2639 aux_sym_260 aux_sym_1012 aux_sym_9676 aux_decl_150 e2 aux_sym_7858 aux_decl_21
  simp only [Function.comp_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)]
  generalize aux_sym_198 D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize aux_sym_198 D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) = f2
  generalize aux_sym_198 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) = aux_sym_2616
  generalize aux_sym_198 D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) = aux_sym_9157
  rw [eq_of_derivation_lem_628 D h1 h3, eq_of_derivation_lem_628 D (neg_ne_zero.2 h1) h3,
    eq_of_derivation_lem_628 D h0 h1, eq_of_derivation_lem_628 D h2 h3, eq_of_derivation_lem_628 D aux_sym_3145 h3,
    eq_of_derivation_lem_628 D (neg_ne_zero.2 aux_sym_3145) h1]
  have h_step_22360 : v 0 + v 1 + v 3 ≠ 0 := by
    intro h
    exact h2 (by rw [hs, h, neg_zero])
  rw [hs]
  simp only [map_neg, map_add]
  generalize D (v 0) = d0
  generalize D (v 1) = d1
  generalize D (v 3) = d3
  generalize v 0 = a at *
  generalize v 1 = b at *
  generalize v 3 = c at *
  have hbc : c + (a + b) ≠ 0 := by rwa [add_comm]
  field_simp
  ring

theorem eq_of_derivation_lem_757 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  unfold aux_sym_198 aux_sym_4775 symbol
  ring

theorem eq_of_derivation_lem_601 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  simp [aux_sym_165, neg_div_neg_eq]

theorem eq_of_derivation_lem_77 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : aux_sym_165 D (g * g') = aux_sym_165 D g + aux_sym_165 D g' := by
  simp only [aux_sym_165, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem le_of_valuation_lem_73 {F : Type} [Field F] (w : Valuation F Γ) (a b c d : F) (m : Γ)
    (ha : w a ≤ m) (hb : w b ≤ m) (hc : w c ≤ m) (hd : w d ≤ m) : w (a + b + c + d) ≤ m :=
  (w.map_add _ _).trans (max_le ((w.map_add _ _).trans
    (max_le ((w.map_add _ _).trans (max_le ha hb)) hc)) hd)

theorem le_of_valuation_derivation_lem_169 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ)
    (U : F) (hU : U ≠ 0) : w (aux_sym_4775 D δ (-1) U) ≤ w (aux_sym_165 D U) := by
  have aux_sym_5952 := (ne_zero_of_valuation_derivation_lem_8 D w δ h2 hap).1 1 U one_ne_zero hU
  have e : aux_sym_4775 D δ 1 U = δ 1 / 2 * aux_sym_165 D U := by
    simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.map_one_eq_zero]
    ring
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have h3 : w (aux_sym_4775 D δ 1 U) ≤ w (aux_sym_165 D U) := by
    rw [e, map_mul, map_div₀]
    calc w (δ 1) / w 2 * w (aux_sym_165 D U) ≤ 1 * w (aux_sym_165 D U) := by
          gcongr
          exact div_le_one_of_le₀ h1 zero_le
      _ = w (aux_sym_165 D U) := one_mul _
  calc w (aux_sym_4775 D δ (-1) U) = w ((aux_sym_4775 D δ (-1) U - aux_sym_4775 D δ 1 U) + aux_sym_4775 D δ 1 U) := by ring_nf
    _ ≤ max _ _ := w.map_add _ _
    _ ≤ w (aux_sym_165 D U) := max_le aux_sym_5952 h3

theorem le_of_valuation_derivation_lem_302 (hL : AuxNs263) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (aux_sym_3145 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_step_12017 : w (v 0) < w (v 3)) :
    w (-v 0 / v 1 * (-v 1 / v 3) * aux_decl_150 D δ q v) ≤ w 2 * P D w δ v := by
  have hl := hL K F D v aux_sym_6589 w δ q h2 hap hq
  have aux_sym_5952 := ne_zero_of_valuation_derivation_lem_8 D w δ h2 hap
  have h0 := aux_sym_6589.ne 0
  have h1 := aux_sym_6589.ne 1
  have h3 := aux_sym_6589.ne 3
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hA : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h0) h1
  have hAU : -v 0 / v 1 * (-v 1 / v 3) ≠ 0 := mul_ne_zero hA hU
  have eA : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have eB : -v 0 / v 3 = -1 * (-v 0 / v 1 * (-v 1 / v 3)) := by
    field_simp
  have hcU : aux_sym_165 D (-v 1 / v 3) = aux_sym_165 D (v 1 / v 3) := by
    rw [neg_div, eq_of_derivation_lem_601]
  have h_step_54585 : aux_sym_165 D (-v 0 / v 1) = aux_sym_165 D (v 0 / v 1) := by
    rw [neg_div, eq_of_derivation_lem_601]
  obtain ⟨M, hM⟩ : ∃ M : Γ, M = max (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)))) := ⟨_, rfl⟩
  have aux_sym_8203 : w (aux_sym_165 D (-v 1 / v 3)) ≤ M := by
    rw [hcU, hM]
    exact le_max_of_le_right (le_max_right _ _)
  have h_step_32240 : w (aux_sym_165 D (-v 0 / v 1)) ≤ M := by
    rw [h_step_54585, hM]
    exact le_max_of_le_right (le_max_left _ _)
  have h_step_27819 : w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)) ≤ M := by
    rw [hM]
    exact le_max_left _ _
  have h_step_7791 : w (aux_sym_4775 D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ M := by
    have s1 := aux_sym_5952.1 (v 1 / v 3) (-v 0 / v 1) (div_ne_zero h1 h3) hA
    have s2 := aux_sym_5952.1 (v 0 / v 1) (v 1 / v 3) (div_ne_zero h0 h1) (div_ne_zero h1 h3)
    have s2' : w (aux_sym_4775 D δ (-v 0 / v 1) (v 1 / v 3) - aux_sym_4775 D δ (v 0 / v 1) (v 1 / v 3)) ≤ M := by
      rw [neg_div]
      refine s2.trans ?_
      rw [hM]
      exact le_max_of_le_right (le_max_right _ _)
    have s1' : w (aux_sym_4775 D δ (-v 1 / v 3) (-v 0 / v 1) - aux_sym_4775 D δ (v 1 / v 3) (-v 0 / v 1)) ≤ M := by
      rw [neg_div (v 3) (v 1)]
      exact s1.trans h_step_32240
    rw [aux_sym_5952.2.2.2, Valuation.map_neg]
    calc w (aux_sym_4775 D δ (-v 1 / v 3) (-v 0 / v 1))
        = w ((aux_sym_4775 D δ (-v 1 / v 3) (-v 0 / v 1) - aux_sym_4775 D δ (v 1 / v 3) (-v 0 / v 1)) +
            aux_sym_4775 D δ (v 1 / v 3) (-v 0 / v 1)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := w.map_add _ _
      _ ≤ M := by
        refine max_le s1' ?_
        rw [aux_sym_5952.2.2.2, Valuation.map_neg]
        calc w (aux_sym_4775 D δ (-v 0 / v 1) (v 1 / v 3))
            = w ((aux_sym_4775 D δ (-v 0 / v 1) (v 1 / v 3) - aux_sym_4775 D δ (v 0 / v 1) (v 1 / v 3)) +
                aux_sym_4775 D δ (v 0 / v 1) (v 1 / v 3)) := by rw [sub_add_cancel]
          _ ≤ max _ _ := w.map_add _ _
          _ ≤ M := by
            refine max_le s2' ?_
            rw [aux_sym_5952.2.2.2, Valuation.map_neg]
            exact h_step_27819
  have hom1 : aux_sym_165 D (-1 : F) = 0 := by simp [aux_sym_165]
  have h_step_27764 : aux_sym_4775 D δ (-v 1 / v 3) (-v 1 / v 3) = 0 := by simp [aux_sym_4775, symbol]
  have hs1 : size D w δ (-1) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [hom1, map_zero]
    exact max_le ((le_of_valuation_derivation_lem_169 D w δ h2 hap _ hU).trans aux_sym_8203) (max_le zero_le aux_sym_8203)
  have aux_sym_4074 : size D w δ (-v 0 / v 1) (-v 1 / v 3) ≤ M :=
    max_le h_step_7791 (max_le h_step_32240 aux_sym_8203)
  have h_step_49251 : size D w δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) ≤ M := by
    unfold size
    have t := aux_sym_5952.2.1 (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU
    rw [h_step_27764, sub_zero] at t
    refine max_le ?_ (max_le ?_ aux_sym_8203)
    · calc w (aux_sym_4775 D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3))
          = w ((aux_sym_4775 D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
                aux_sym_4775 D δ (-v 0 / v 1) (-v 1 / v 3)) +
              aux_sym_4775 D δ (-v 0 / v 1) (-v 1 / v 3)) := by rw [sub_add_cancel]
        _ ≤ max _ _ := w.map_add _ _
        _ ≤ M := max_le (t.trans aux_sym_8203) h_step_7791
    · rw [eq_of_derivation_lem_77 D _ _ hA hU]
      exact (w.map_add _ _).trans (max_le h_step_32240 aux_sym_8203)
  have h_step_6837 : size D w δ (-v 1 / v 3) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [h_step_27764, map_zero]
    exact max_le zero_le (max_le aux_sym_8203 aux_sym_8203)
  have T1 := (hl (-1) (-v 1 / v 3) (-v 0 / v 1 * (-v 1 / v 3)) (neg_ne_zero.2 one_ne_zero) hU hAU).1
  have aux_sym_1183 := (hl (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU).1
  have h_step_45201 := (hl 1 (-v 1 / v 3) 1 one_ne_zero hU one_ne_zero).2
  have mono : ∀ a : Γ, a ≤ M → w 2 * a ^ 2 ≤ w 2 * M ^ 2 :=
    fun a ha => mul_le_mul_right (pow_le_pow_left' ha 2) _
  have he1 : aux_decl_150 D δ q v =
      (aux_sym_198 D δ q (-1 * (-v 0 / v 1 * (-v 1 / v 3))) (-v 1 / v 3) - aux_sym_198 D δ q (-1) (-v 1 / v 3) -
          aux_sym_198 D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3)) +
        (aux_sym_198 D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
          aux_sym_198 D δ q (-v 0 / v 1) (-v 1 / v 3) -
          aux_sym_198 D δ q (-v 1 / v 3) (-v 1 / v 3)) +
        (aux_sym_198 D δ q (-1) (-v 1 / v 3) - aux_sym_165 D (-v 1 / v 3) ^ 2) +
        (aux_sym_198 D δ q (-v 1 / v 3) (-v 1 / v 3) - aux_sym_165 D (-v 1 / v 3) ^ 2) := by
    unfold aux_decl_150
    rw [eA, eB, eq_of_derivation_lem_757 D δ q (-v 1 / v 3) (-1 * (-v 0 / v 1 * (-v 1 / v 3))),
      eq_of_derivation_lem_757 D δ q (-v 1 / v 3) (-v 0 / v 1)]
    ring
  have he : w (aux_decl_150 D δ q v) ≤ w 2 * M ^ 2 := by
    rw [he1]
    exact le_of_valuation_lem_73 w _ _ _ _ _ (T1.trans (mono _ (max_le hs1 h_step_49251)))
      (aux_sym_1183.trans (mono _ (max_le aux_sym_4074 h_step_6837))) (h_step_45201.1.trans (mono _ aux_sym_8203)) (h_step_45201.2.1.trans (mono _ aux_sym_8203))
  have hρ : w (-v 0 / v 1 * (-v 1 / v 3)) = w (v 0) / w (v 3) := by
    rw [map_mul, map_div₀, map_div₀, Valuation.map_neg, Valuation.map_neg, aux_sym_3145,
      div_self ((Valuation.ne_zero_iff w).2 h1), one_mul]
  rw [Valuation.map_mul w (-v 0 / v 1 * (-v 1 / v 3)), hρ]
  unfold P
  rw [← hM]
  calc w (v 0) / w (v 3) * w (aux_decl_150 D δ q v) ≤ w (v 0) / w (v 3) * (w 2 * M ^ 2) :=
        mul_le_mul_right he _
    _ = w 2 * (w (v 0) / w (v 3) * M ^ 2) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_right (le_max_right _ _) _

theorem eq_of_derivation_lem_760 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  simp [aux_sym_165, neg_div_neg_eq]

theorem le_of_valuation_derivation_lem_219 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (g h : F) (hg : g ≠ 0)
    (hh : h ≠ 0) :
    w (aux_sym_4775 D δ (-g) (-h)) ≤ max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h))) := by
  obtain ⟨hJs, -, -, h_step_6214⟩ := ne_zero_of_valuation_derivation_lem_8 D w δ h2 hap
  have e1 := hJs g (-h) hg (neg_ne_zero.2 hh)
  have e2 := hJs h g hh hg
  rw [eq_of_derivation_lem_760] at e1
  have hsplit : aux_sym_4775 D δ (-g) (-h) = (aux_sym_4775 D δ (-g) (-h) - aux_sym_4775 D δ g (-h))
      + (-(aux_sym_4775 D δ (-h) g - aux_sym_4775 D δ h g)) + aux_sym_4775 D δ g h := by
    linear_combination h_step_6214 g (-h) - h_step_6214 g h
  rw [hsplit]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) (le_max_left _ _))
  · exact e1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [Valuation.map_neg]
    exact e2.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem le_of_valuation_derivation_lem_208 (hL : AuxNs263) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (aux_sym_3145 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_step_12017 : w (v 0) < w (v 3)) :
    w (aux_decl_21 D v) ≤ w 2 * P D w δ v ∧ w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have aux_sym_8036 := aux_sym_6589.ne
  have hv1 : v 1 ≠ 0 := aux_sym_8036 1
  have h_step_48525 : v 1 / v 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_51736 : v 0 / v 1 ≠ 0 := div_ne_zero (aux_sym_8036 0) (aux_sym_8036 1)
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_8036 1)
  have hU : w (-v 1 / v 3) = w (v 0) / w (v 3) := by rw [map_div₀, Valuation.map_neg, ← aux_sym_3145]
  have hA1 : w (v 0 / v 1) = 1 := by rw [map_div₀, aux_sym_3145, div_self hw1]
  have hA : w (-v 0 / v 1) = 1 := by rw [neg_div, Valuation.map_neg, hA1]
  have hunit := eq_of_valuation_sum_lem_4 w v aux_sym_6589.eq (aux_sym_8036 3) h23
  have h_step_45036 : P D w δ v = max (w (aux_sym_165 D (v 1 / v 3)) *
      max (w (v 0) / w (v 3) * w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 0 / v 1))))
      (w (v 0) / w (v 3) * max (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)))) ^ 2) := rfl
  constructor
  · unfold aux_decl_21
    rw [map_mul, map_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hx : w (-v 1 / v 3 * aux_sym_165 D (v 1 / v 3)) = w (v 0) / w (v 3) * w (aux_sym_165 D (v 1 / v 3)) := by
      rw [map_mul, hU]
    have hy : w ((1 + (v 0 + v 1) / v 3) * aux_sym_165 D (v 0 / v 1)) = w (aux_sym_165 D (v 0 / v 1)) := by
      rw [map_mul, hunit, one_mul]
    have hsub : w (-v 1 / v 3 * aux_sym_165 D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * aux_sym_165 D (v 0 / v 1)) ≤
        max (w (v 0) / w (v 3) * w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 0 / v 1))) :=
      (w.map_sub _ _).trans (le_of_eq (by rw [hx, hy]))
    refine (mul_le_mul_right hsub _).trans ?_
    rw [h_step_45036]
    exact le_max_left _ _
  · have hg : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (aux_sym_8036 1)) (aux_sym_8036 3)
    have hh : -(v 0 + v 1) / v 1 ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (aux_sym_6589.off 0 1 (by decide))) (aux_sym_8036 1)
    have aux_sym_3753 : 1 + -(v 0 + v 1) / v 1 = -(v 0 / v 1) := by
      field_simp
      ring
    have h_step_212 : w (-(v 0 + v 1) / v 1) ≤ 1 := by
      rw [show -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 by field_simp; ring]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_neg, hA1]
      · rw [map_one]
    have hS := (hL K F D v aux_sym_6589 w δ q h2 hap hq (-v 1 / v 3) (-(v 0 + v 1) / v 1) (-v 1 / v 3)
      hg hh hg).2.2.2 h_step_212 (by rw [aux_sym_3753, Valuation.map_neg, hA1])
    have hS' : w (e2 D δ q v) ≤ w 2 * max (w (aux_sym_4775 D δ (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)))
        (w (aux_sym_165 D (-v 1 / v 3))) * w (aux_sym_165 D (-v 1 / v 3)) := hS
    rw [aux_sym_3753, neg_div, eq_of_derivation_lem_760] at hS'
    have aux_sym_5952 := le_of_valuation_derivation_lem_219 D w δ h2 hap (v 1 / v 3) (v 0 / v 1) h_step_48525 h_step_51736
    have aux_sym_1515 : w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) =
        w (v 0) / w (v 3) * w (e2 D δ q v) := by
      rw [map_div₀, map_mul, hU, hA, div_one]
    have hM1 : max (w (aux_sym_4775 D δ (-(v 1 / v 3)) (-(v 0 / v 1)))) (w (aux_sym_165 D (v 1 / v 3))) ≤
        max (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)))) :=
      max_le (aux_sym_5952.trans (max_le (le_max_left _ _)
        (max_le ((le_max_right _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))))
        ((le_max_right _ _).trans (le_max_right _ _))
    have hM2 : w (aux_sym_165 D (v 1 / v 3)) ≤
        max (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [aux_sym_1515, h_step_45036]
    refine (mul_le_mul_right (hS'.trans (mul_le_mul' (mul_le_mul_right hM1 _) hM2)) _).trans ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [sq]
    ac_rfl

theorem eq_of_derivation_lem_199 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  unfold aux_sym_198 aux_sym_4775 symbol
  ring

theorem eq_of_derivation_lem_112 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem le_of_valuation_lem_475 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) :
    w a ≤ max (w (a - b)) (w b) := by
  simpa using w.map_add (a - b) b

theorem aux_le_lem_4041 (a b c X : Γ) (hb : a * b ≤ X) (hc : a * c ≤ X) :
    a * max b c ≤ X := by
  rcases max_choice b c with e | e <;> rw [e] <;> assumption

theorem le_of_valuation_derivation_lem_417 (hL : AuxNs263) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (g U : F) (hg : g ≠ 0) (hU : U ≠ 0) :
    w (aux_sym_198 D δ q U (g * U) - aux_sym_198 D δ q U g - aux_sym_165 D U ^ 2) ≤
      w 2 * max (size D w δ g U) (w (aux_sym_165 D U)) ^ 2 := by
  obtain ⟨c1, -, aux_sym_10146, -⟩ := hL K F D v aux_sym_6589 w δ q h2 hap hq g U U hg hU hU
  have h_step_27764 : size D w δ U U = w (aux_sym_165 D U) := by
    simp only [size, aux_sym_4775, symbol, sub_self, zero_div, map_zero, max_self]
    exact max_eq_right zero_le
  rw [h_step_27764] at c1
  have e : aux_sym_198 D δ q U (g * U) - aux_sym_198 D δ q U g - aux_sym_165 D U ^ 2 =
      (aux_sym_198 D δ q (g * U) U - aux_sym_198 D δ q g U - aux_sym_198 D δ q U U) +
        (aux_sym_198 D δ q U U - aux_sym_165 D U ^ 2) := by
    rw [eq_of_derivation_lem_199 D δ q U (g * U), eq_of_derivation_lem_199 D δ q U g]
    ring
  rw [e]
  refine (Valuation.map_add w _ _).trans (max_le c1 (aux_sym_10146.trans ?_))
  gcongr
  exact le_max_right _ _

theorem le_of_valuation_derivation_lem_150 (hL : AuxNs263) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (aux_sym_3145 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_step_12017 : w (v 0) < w (v 3)) :
    w ((-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * aux_sym_7858 D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have n0 := aux_sym_6589.ne 0
  have n1 := aux_sym_6589.ne 1
  have aux_sym_1186 := aux_sym_6589.ne 3
  have h_step_18781 : v 0 + v 1 ≠ 0 := aux_sym_6589.off 0 1 (by decide)
  obtain ⟨aux_sym_6704, -, aux_sym_8014, aux_sym_5891⟩ := ne_zero_of_valuation_derivation_lem_8 D w δ h2 hap
  have hb : (v 0 + v 1) / v 3 = (-(v 0 + v 1) / v 1) * (-v 1 / v 3) := by
    field_simp
  have hA1 : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have aux_sym_1977 : -(v 0 + v 1) / v 1 = -v 0 / v 1 - 1 := by
    field_simp
    ring
  have aux_sym_10014 : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h_step_18781) n1
  have aux_sym_4 : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) n1
  have aux_sym_6170 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) aux_sym_1186
  have h_step_132 : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have h_step_48573 : v 1 / v 3 ≠ 0 := div_ne_zero n1 aux_sym_1186
  have aux_sym_3055 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 n1
  have h_step_20475 : w (-v 0 / v 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, aux_sym_3145, div_self aux_sym_3055]
  have aux_sym_7998 : w (-v 1 / v 3) = w (v 0) / w (v 3) := by
    rw [map_div₀, Valuation.map_neg, aux_sym_3145]
  have aux_sym_1808 : w (-(v 0 + v 1) / v 1) ≤ 1 := by
    rw [aux_sym_1977]
    refine (Valuation.map_sub w _ _).trans ?_
    rw [h_step_20475, map_one, max_self]
  have h_step_49553 : aux_sym_165 D (-v 1 / v 3) = aux_sym_165 D (v 1 / v 3) := by
    rw [neg_div, eq_of_derivation_lem_112]
  have h_step_53380 : aux_sym_165 D (-v 0 / v 1) = aux_sym_165 D (v 0 / v 1) := by
    rw [neg_div, eq_of_derivation_lem_112]
  have h_step_54971 : w (aux_sym_4775 D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ max (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)))) := by
    rw [aux_sym_5891, Valuation.map_neg, neg_div, neg_div]
    have a1 := aux_sym_6704 (v 1 / v 3) (-(v 0 / v 1)) h_step_48573 (neg_ne_zero.2 h_step_132)
    have a2 := aux_sym_6704 (v 0 / v 1) (v 1 / v 3) h_step_132 h_step_48573
    rw [eq_of_derivation_lem_112] at a1
    have aux_sym_8407 : w (aux_sym_4775 D δ (v 1 / v 3) (-(v 0 / v 1))) = w (aux_sym_4775 D δ (-(v 0 / v 1)) (v 1 / v 3)) := by
      rw [aux_sym_5891, Valuation.map_neg]
    have aux_sym_6691 : w (aux_sym_4775 D δ (v 0 / v 1) (v 1 / v 3)) = w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)) := by
      rw [aux_sym_5891, Valuation.map_neg]
    refine (le_of_valuation_lem_475 w _ (aux_sym_4775 D δ (v 1 / v 3) (-(v 0 / v 1)))).trans (max_le ?_ ?_)
    · exact a1.trans (le_max_of_le_right (le_max_left _ _))
    · rw [aux_sym_8407]
      refine (le_of_valuation_lem_475 w _ (aux_sym_4775 D δ (v 0 / v 1) (v 1 / v 3))).trans (max_le ?_ ?_)
      · exact a2.trans (le_max_of_le_right (le_max_right _ _))
      · rw [aux_sym_6691]
        exact le_max_left _ _
  have h_step_24557 : w (-(v 0 + v 1) / v 1) * w (aux_sym_165 D (-v 1 / v 3)) ≤
      max (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)))) := by
    rw [h_step_49553]
    exact (mul_le_of_le_one_left' aux_sym_1808).trans (le_max_of_le_right (le_max_right _ _))
  have aux_sym_2565 : w (-(v 0 + v 1) / v 1) * w (aux_sym_165 D (-(v 0 + v 1) / v 1)) ≤
      max (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)))) := by
    have e : -(v 0 + v 1) / v 1 * aux_sym_165 D (-(v 0 + v 1) / v 1) = -v 0 / v 1 * aux_sym_165 D (-v 0 / v 1) := by
      unfold aux_sym_165
      rw [mul_div_cancel₀ _ aux_sym_10014, mul_div_cancel₀ _ aux_sym_4, aux_sym_1977, map_sub, Derivation.map_one_eq_zero,
        sub_zero]
    rw [← map_mul, e, map_mul, h_step_20475, one_mul, h_step_53380]
    exact le_max_of_le_right (le_max_left _ _)
  have aux_sym_8598 : w (-(v 0 + v 1) / v 1) * w (aux_sym_4775 D δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) ≤
      max (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)))) := by
    have t := aux_sym_8014 (-(v 0 + v 1) / v 1) (-v 1 / v 3) aux_sym_10014 (by rw [hA1]; exact aux_sym_4) aux_sym_6170 aux_sym_1808
    rw [hA1, h_step_49553] at t
    rw [← map_mul]
    refine (le_of_valuation_lem_475 w _ (-v 0 / v 1 * aux_sym_4775 D δ (-v 0 / v 1) (-v 1 / v 3))).trans
      (max_le ?_ ?_)
    · rw [← Valuation.map_neg, neg_sub]
      exact t.trans (le_max_of_le_right (le_max_right _ _))
    · rw [map_mul, h_step_20475, one_mul]
      exact h_step_54971
  have aux_sym_9174 : w (-(v 0 + v 1) / v 1) * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3))
      (w (aux_sym_165 D (-v 1 / v 3))) ≤
      max (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)))) := by
    refine aux_le_lem_4041 _ _ _ _ ?_ h_step_24557
    exact aux_le_lem_4041 _ _ _ _ aux_sym_8598 (aux_le_lem_4041 _ _ _ _ aux_sym_2565 h_step_24557)
  have E := le_of_valuation_derivation_lem_417 hL D v aux_sym_6589 w δ q h2 hap hq _ _ aux_sym_10014 aux_sym_6170
  unfold aux_sym_7858
  rw [hb, map_div₀, h_step_20475, div_one, map_mul, map_mul, map_pow, aux_sym_7998]
  calc w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        w (aux_sym_198 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1 * (-v 1 / v 3)) -
          aux_sym_198 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - aux_sym_165 D (-v 1 / v 3) ^ 2)
      ≤ w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        (w 2 * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (aux_sym_165 D (-v 1 / v 3))) ^ 2) := by
        gcongr
    _ = w 2 * (w (v 0) / w (v 3) * (w (-(v 0 + v 1) / v 1) *
        max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (aux_sym_165 D (-v 1 / v 3)))) ^ 2) := by
        rw [mul_pow]
        ac_rfl
    _ ≤ w 2 * (w (v 0) / w (v 3) * max (w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3)))) ^ 2) := by
        gcongr
    _ ≤ w 2 * P D w δ v := by
        gcongr
        exact le_max_right _ _

theorem le_of_valuation_lem_99 {F : Type} [Field F] (w : Valuation F Γ) (a c : F) :
    w a ≤ max (w c) (w (a - c)) := by
  have := w.map_add c (a - c)
  rwa [add_sub_cancel] at this

theorem eq_of_derivation_lem_614 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  simp only [aux_sym_165, map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_709 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : aux_sym_165 D (g * g') = aux_sym_165 D g + aux_sym_165 D g' := by
  simp only [aux_sym_165, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem eq_zero_of_derivation_lem_31 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) (h4 : ∀ g h : F, aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g) : aux_sym_4775 D δ g g = 0 := by
  by_cases h : (2 : F) = 0
  · simp [aux_sym_4775, h]
  · have e := h4 g g
    have : 2 * aux_sym_4775 D δ g g = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left h

theorem le_of_valuation_derivation_lem_334 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) (hy1 : -y - 1 ≠ 0) (hwy : w y = 1) :
    w (-y - 1) * size D w δ (-x) ((-y - 1) * -x) ≤
      max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D y)) (w (aux_sym_165 D x))) := by
  obtain ⟨aux_sym_6704, aux_sym_2033, aux_sym_8014, aux_sym_5891⟩ := ne_zero_of_valuation_derivation_lem_8 D w δ h2 hap
  have hU : -x ≠ 0 := neg_ne_zero.2 hx
  have hA : -y ≠ 0 := neg_ne_zero.2 hy
  have h_step_23650 : w (-y - 1) ≤ 1 := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_neg, hwy]
    · rw [w.map_one]
  set M := max (w (aux_sym_4775 D δ x y)) (max (w (aux_sym_165 D y)) (w (aux_sym_165 D x))) with hM
  have h_step_24890 : w (aux_sym_165 D (-x)) ≤ M := by
    rw [eq_of_derivation_lem_614]; exact le_max_of_le_right (le_max_right _ _)
  have aux_sym_10311 : w (aux_sym_165 D (-y)) ≤ M := by
    rw [eq_of_derivation_lem_614]; exact le_max_of_le_right (le_max_left _ _)
  have hcU : w (-y - 1) * w (aux_sym_165 D (-x)) ≤ M := (mul_le_of_le_one_left' h_step_23650).trans h_step_24890
  have aux_sym_8124 : w (aux_sym_4775 D δ (-y) (-x)) ≤ M := by
    have e1 : aux_sym_4775 D δ (-y) (-x) = -aux_sym_4775 D δ (-x) (-y) := aux_sym_5891 _ _
    have aux_sym_5336 := aux_sym_6704 x (-y) hx hA
    have aux_sym_5555 := aux_sym_6704 y x hy hx
    have e2 : aux_sym_4775 D δ x (-y) = -aux_sym_4775 D δ (-y) x := aux_sym_5891 _ _
    have aux_sym_7858 : aux_sym_4775 D δ y x = -aux_sym_4775 D δ x y := aux_sym_5891 _ _
    rw [e1, Valuation.map_neg]
    refine (le_of_valuation_lem_99 w _ (aux_sym_4775 D δ x (-y))).trans (max_le ?_ (aux_sym_5336.trans aux_sym_10311))
    rw [e2, Valuation.map_neg]
    refine (le_of_valuation_lem_99 w _ (aux_sym_4775 D δ y x)).trans (max_le ?_ (aux_sym_5555.trans ?_))
    · rw [aux_sym_7858, Valuation.map_neg]; exact le_max_left _ _
    · exact le_max_of_le_right (le_max_right _ _)
  have sh : w ((-y - 1) * aux_sym_4775 D δ (-y - 1) (-x)) ≤ M := by
    have k := aux_sym_8014 (-y - 1) (-x) hy1 (by rw [show 1 + (-y - 1) = -y by ring]; exact hA) hU h_step_23650
    rw [show 1 + (-y - 1) = -y by ring] at k
    refine (le_of_valuation_lem_99 w _ (-y * aux_sym_4775 D δ (-y) (-x))).trans (max_le ?_ ?_)
    · rw [w.map_mul, Valuation.map_neg, hwy, one_mul]; exact aux_sym_8124
    · rw [Valuation.map_sub_swap]; exact k.trans h_step_24890
  have hj : w (-y - 1) * w (aux_sym_4775 D δ (-x) ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, aux_sym_5891, mul_neg, Valuation.map_neg]
    have k := aux_sym_2033 (-y - 1) (-x) (-x) hy1 hU hU
    rw [eq_zero_of_derivation_lem_31 D δ (-x) aux_sym_5891, sub_zero] at k
    refine (le_of_valuation_lem_99 w _ ((-y - 1) * aux_sym_4775 D δ (-y - 1) (-x))).trans (max_le sh ?_)
    rw [← mul_sub, w.map_mul]
    exact (mul_le_mul' le_rfl k).trans hcU
  have hb : w (-y - 1) * w (aux_sym_165 D ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, eq_of_derivation_lem_709 D _ _ hy1 hU, mul_add]
    refine w.map_add_le ?_ (by rw [w.map_mul]; exact hcU)
    have e : (-y - 1) * aux_sym_165 D (-y - 1) = -y * aux_sym_165 D (-y) := by
      simp only [aux_sym_165, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [e, w.map_mul, Valuation.map_neg, hwy, one_mul]
    exact aux_sym_10311
  unfold size
  rw [mul_max, mul_max]
  exact max_le hj (max_le hcU hb)

theorem le_of_derivation_lem_17 (hA : aux_sym_9507) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (S : aux_sym_348 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
    (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (aux_sym_3145 : S.aux_sym_6643 (v 0) = S.aux_sym_6643 (v 1)) (h23 : S.aux_sym_6643 (v 2) = S.aux_sym_6643 (v 3)) (h_step_12017 : S.aux_sym_6643 (v 0) < S.aux_sym_6643 (v 3)) :
    S.aux_sym_6643 (v 3 * (aux_sym_1012 D S.δ0 q0 v / v 0 - aux_sym_1012 D (S.δ d) (q d) v / v 0)) ≤ S.aux_sym_6643 2 * P D S.aux_sym_6643 S.δ0 v := by
  have n0 := aux_sym_6589.ne 0
  have n1 := aux_sym_6589.ne 1
  have aux_sym_1186 := aux_sym_6589.ne 3
  have h_step_18781 : v 0 + v 1 ≠ 0 := aux_sym_6589.off 0 1 (by decide)
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have hap : aux_sym_49 2 S.aux_sym_6643 S.δ0 := S.aux_sym_1668
  have h_step_23455 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) aux_sym_1186
  have aux_sym_989 : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero h_step_18781 aux_sym_1186
  have huniq := hA.2.2.2 K F D v aux_sym_6589 S q0 q hB aux_sym_2439 hq d (-v 1 / v 3) ((v 0 + v 1) / v 3) h_step_23455 aux_sym_989
  have hunit : S.aux_sym_6643 (1 + (v 0 + v 1) / v 3) = 1 := eq_of_valuation_sum_lem_4 S.aux_sym_6643 v aux_sym_6589.eq aux_sym_1186 h23
  have e1 : v 3 * (aux_sym_1012 D S.δ0 q0 v / v 0 - aux_sym_1012 D (S.δ d) (q d) v / v 0) =
      v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 *
        (aux_sym_198 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          aux_sym_198 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) / (1 + (v 0 + v 1) / v 3) ^ 2 := by
    simp only [aux_sym_1012]
    ring
  have e2 : v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 =
      v 1 / v 0 * (v 1 / v 3) * (-(v 0 + v 1) / v 1) ^ 2 := by
    field_simp
  have hy : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero n1 aux_sym_1186
  have aux_sym_8600 : -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 := by field_simp; ring
  have aux_sym_1384 : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have aux_sym_8738 : (v 0 + v 1) / v 3 = (-(v 0 / v 1) - 1) * -(v 1 / v 3) := by field_simp; ring
  have hy1 : -(v 0 / v 1) - 1 ≠ 0 := by rw [← aux_sym_8600]; exact div_ne_zero (neg_ne_zero.2 h_step_18781) n1
  have hwy : S.aux_sym_6643 (v 0 / v 1) = 1 := by
    rw [map_div₀, aux_sym_3145, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have aux_sym_2965 := le_of_valuation_derivation_lem_334 D S.aux_sym_6643 S.δ0 h2 hap (v 1 / v 3) (v 0 / v 1) hx hy hy1 hwy
  rw [← aux_sym_8738, ← aux_sym_8600, ← aux_sym_1384] at aux_sym_2965
  rw [e1, e2, map_div₀, map_pow, hunit, one_pow, div_one, map_mul, map_mul, map_mul, map_pow]
  have r1 : S.aux_sym_6643 (v 1 / v 0) = 1 := by
    rw [map_div₀, aux_sym_3145, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have r2 : S.aux_sym_6643 (v 1 / v 3) = S.aux_sym_6643 (v 0) / S.aux_sym_6643 (v 3) := by rw [map_div₀, aux_sym_3145]
  rw [r1, r2, one_mul, Valuation.map_sub_swap]
  set M := max (S.aux_sym_6643 (aux_sym_4775 D S.δ0 (v 1 / v 3) (v 0 / v 1)))
    (max (S.aux_sym_6643 (aux_sym_165 D (v 0 / v 1))) (S.aux_sym_6643 (aux_sym_165 D (v 1 / v 3)))) with hM
  set ρ := S.aux_sym_6643 (v 0) / S.aux_sym_6643 (v 3)
  set hw := S.aux_sym_6643 (-(v 0 + v 1) / v 1)
  set sz := size D S.aux_sym_6643 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)
  calc ρ * hw ^ 2 * S.aux_sym_6643 (aux_sym_198 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          aux_sym_198 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3))
      ≤ ρ * hw ^ 2 * (S.aux_sym_6643 2 * sz ^ 2) := mul_le_mul' le_rfl huniq
    _ = S.aux_sym_6643 2 * (ρ * (hw * sz) * (hw * sz)) := by rw [sq, sq]; ac_rfl
    _ ≤ S.aux_sym_6643 2 * (ρ * M * M) := mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl aux_sym_2965) aux_sym_2965)
    _ = S.aux_sym_6643 2 * (ρ * M ^ 2) := by rw [sq, mul_assoc]
    _ ≤ S.aux_sym_6643 2 * P D S.aux_sym_6643 S.δ0 v := mul_le_mul' le_rfl (le_max_right _ _)

theorem eq_of_derivation_lem_168 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_773 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x * y) = aux_sym_165 D x + aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_zero_of_derivation_lem_120 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : aux_sym_4775 D δ g g = 0 := by
  simp [aux_sym_4775, symbol]

theorem aux_eq_lem_15530 (a b c : Γ) : a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_right h a)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_right h a)]

theorem aux_eq_lem_11520 (a b : Γ) : max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]

theorem le_of_valuation_derivation_lem_412 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (aux_sym_6713 g1 : F)
    (hg0 : aux_sym_6713 ≠ 0) (hg1 : g1 ≠ 0) :
    w (aux_sym_4775 D δ g1 aux_sym_6713) ≤
      max (w (aux_sym_4775 D δ (-g1) (-(aux_sym_6713 * g1)))) (max (w (aux_sym_165 D aux_sym_6713)) (w (aux_sym_165 D g1))) := by
  obtain ⟨hJ1, hJ2, -, aux_sym_10873⟩ := ne_zero_of_valuation_derivation_lem_8 D w δ h2 hap
  have hP : aux_sym_6713 * g1 ≠ 0 := mul_ne_zero hg0 hg1
  have h_step_2295 : -(aux_sym_6713 * g1) ≠ 0 := neg_ne_zero.2 hP
  have hW : w (aux_sym_165 D (-(aux_sym_6713 * g1))) ≤ max (w (aux_sym_165 D aux_sym_6713)) (w (aux_sym_165 D g1)) := by
    rw [eq_of_derivation_lem_168, eq_of_derivation_lem_773 D _ _ hg0 hg1]
    exact w.map_add _ _
  have e : aux_sym_4775 D δ g1 aux_sym_6713 = aux_sym_4775 D δ (-g1) (-(aux_sym_6713 * g1)) -
      (aux_sym_4775 D δ (-g1) (-(aux_sym_6713 * g1)) - aux_sym_4775 D δ g1 (-(aux_sym_6713 * g1))) +
      (aux_sym_4775 D δ (-(aux_sym_6713 * g1)) g1 - aux_sym_4775 D δ (aux_sym_6713 * g1) g1) +
      (aux_sym_4775 D δ (aux_sym_6713 * g1) g1 - aux_sym_4775 D δ aux_sym_6713 g1 - aux_sym_4775 D δ g1 g1) := by
    rw [aux_sym_10873 g1 aux_sym_6713, aux_sym_10873 (-(aux_sym_6713 * g1)) g1, eq_zero_of_derivation_lem_120]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (le_max_left _ _) ?_) ?_) ?_
  · exact le_max_of_le_right ((hJ1 g1 _ hg1 h_step_2295).trans hW)
  · exact le_max_of_le_right ((hJ1 _ g1 hP hg1).trans (le_max_right _ _))
  · exact le_max_of_le_right ((hJ2 aux_sym_6713 g1 g1 hg0 hg1 hg1).trans (le_max_right _ _))

theorem le_of_valuation_derivation_lem_242 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : AuxStruct248 w δ q) (U W : F) (M : Γ)
    (aux_sym_8203 : w (aux_sym_165 D U) ≤ M) (aux_sym_6324 : w (aux_sym_165 D W) ≤ M) :
    w (aux_sym_4775 D δ U W) ^ 2 ≤ max (w (aux_sym_198 D δ q U W)) (M ^ 2) := by
  have hb : ∀ g : F, w (q g / g ^ 2) ≤ 1 := by
    intro g
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hq.bound g) zero_le
  have e : aux_sym_4775 D δ U W ^ 2 = aux_sym_198 D δ q U W -
      (q U / U ^ 2 * aux_sym_165 D W ^ 2 + q W / W ^ 2 * aux_sym_165 D U ^ 2 + aux_sym_165 D U * aux_sym_165 D W) := by
    unfold aux_sym_198
    ring
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb U) (pow_le_pow_left' aux_sym_6324 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb W) (pow_le_pow_left' aux_sym_8203 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, pow_two]
    exact mul_le_mul' aux_sym_8203 aux_sym_6324

theorem aux_le_lem_7535 (h_step_24890 aux_sym_10311 aux_sym_3048 ρ aux_sym_8124 t f X : Γ) (h_step_14430 : aux_sym_8124 ≤ max t (max aux_sym_10311 h_step_24890))
    (hsq : t ^ 2 ≤ max f (max aux_sym_10311 h_step_24890 ^ 2)) (hf : ρ * f ≤ max X (h_step_24890 * max aux_sym_10311 aux_sym_3048)) :
    max (h_step_24890 * max (ρ * h_step_24890) aux_sym_10311) (ρ * max aux_sym_8124 (max aux_sym_10311 h_step_24890) ^ 2) ≤
      max (max (h_step_24890 * aux_sym_10311) (h_step_24890 * aux_sym_3048)) (max (ρ * max aux_sym_10311 h_step_24890 ^ 2) X) := by
  have hM : ρ * max aux_sym_10311 h_step_24890 ^ 2 ≤ max (max (h_step_24890 * aux_sym_10311) (h_step_24890 * aux_sym_3048)) (max (ρ * max aux_sym_10311 h_step_24890 ^ 2) X) :=
    le_max_of_le_right (le_max_left _ _)
  have hF : ρ * f ≤ max (max (h_step_24890 * aux_sym_10311) (h_step_24890 * aux_sym_3048)) (max (ρ * max aux_sym_10311 h_step_24890 ^ 2) X) := by
    refine hf.trans (max_le (le_max_of_le_right (le_max_right _ _)) ?_)
    rw [aux_eq_lem_15530]
    exact le_max_left _ _
  apply max_le
  · rw [aux_eq_lem_15530]
    apply max_le
    · rw [mul_left_comm, ← pow_two]
      exact (mul_le_mul_right (pow_le_pow_left' (le_max_right _ _) 2) ρ).trans hM
    · exact le_max_of_le_left (le_max_left _ _)
  · have h1 : max aux_sym_8124 (max aux_sym_10311 h_step_24890) ^ 2 ≤ max f (max aux_sym_10311 h_step_24890 ^ 2) := by
      refine (pow_le_pow_left' (max_le h_step_14430 (le_max_right _ _)) 2).trans ?_
      rw [aux_eq_lem_11520]
      exact max_le hsq (le_max_right _ _)
    refine (mul_le_mul_right h1 ρ).trans ?_
    rw [aux_eq_lem_15530]
    exact max_le hF hM

theorem le_of_valuation_derivation_lem_330 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (h23 : w (v 2) = w (v 3)) : P D w δ v ≤ B D w δ q v := by
  have aux_sym_8036 := aux_sym_6589.ne
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2n := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have hg0 : v 0 / v 1 ≠ 0 := div_ne_zero h0 h1
  have hg1 : v 1 / v 3 ≠ 0 := div_ne_zero h1 h3
  have h_step_10076 : -v 0 / v 3 = -(v 0 / v 1 * (v 1 / v 3)) := by field_simp
  have h_step_27866 : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have h_step_28323 : aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) =
      aux_sym_198 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) := by
    simp only [aux_sym_260, Function.comp, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 0 by decide)
        (show (1 : Fin 4) ≠ 2 by decide),
      Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
        (show (3 : Fin 4) ≠ 2 by decide)]
    rw [h_step_27866, h_step_10076]
  have hW : w (aux_sym_165 D (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3))) := by
    rw [eq_of_derivation_lem_168, eq_of_derivation_lem_773 D _ _ hg0 hg1]
    exact w.map_add _ _
  have aux_sym_8203 : w (aux_sym_165 D (-(v 1 / v 3))) ≤ max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3))) := by
    rw [eq_of_derivation_lem_168]
    exact le_max_right _ _
  have h_step_14430 := le_of_valuation_derivation_lem_412 D w δ h2 hap _ _ hg0 hg1
  have hsq := le_of_valuation_derivation_lem_242 D w δ q hq _ _ _ aux_sym_8203 hW
  have hE : v 3 * aux_sym_2639 D δ q v =
      v 0 / v 3 * aux_sym_198 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 +
        aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v * (v 3 / v 2) := by
    unfold aux_sym_2639
    rw [h_step_28323]
    field_simp
  have h32 : w (v 3 / v 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 h3)]
  have aux_sym_2022 : w (aux_sym_9676 D v) ≤ max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 2 / v 3))) := by
    unfold aux_sym_9676
    exact w.map_add _ _
  have hf : w (v 0) / w (v 3) * w (aux_sym_198 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (v 3 * aux_sym_2639 D δ q v))
        (w (aux_sym_165 D (v 1 / v 3)) * max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 2 / v 3)))) := by
    have e2 : v 0 / v 3 * aux_sym_198 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 =
        v 3 * aux_sym_2639 D δ q v - aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v * (v 3 / v 2) := by
      rw [hE]
      ring
    rw [← map_div₀]
    calc _ = w (v 0 / v 3 * aux_sym_198 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) *
          (v 3 / v 2) ^ 2) := by rw [map_mul, map_mul, map_pow, h32, one_pow, mul_one]
      _ ≤ _ := by
        rw [e2]
        refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
        rw [map_mul, map_mul, h32, mul_one]
        exact mul_le_mul_right aux_sym_2022 _
  unfold P B
  exact aux_le_lem_7535 _ _ _ _ _ _ _ _ h_step_14430 hsq hf

theorem le_of_valuation_lem_488 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0)
    (aux_sym_3145 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) (aux_sym_5701 : Γ) (hX : w (v 3 * X) ≤ w 2 * aux_sym_5701) :
    aux_sym_344 w v X ≤ w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * aux_sym_5701 ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_6589 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_6589 3)
  have key : w ((∏ i, v i) ^ 2 * X ^ 7 / v 0) = (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 := by
    simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← aux_sym_3145, h23]
    have e1 : (w (v 0) * w (v 0) * w (v 3) * w (v 3)) ^ 2 * w X ^ 7 / w (v 0) =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_eq_iff hx]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    have e2 : (w (v 0) / w (v 3)) ^ 3 * (w (v 3) * w X) ^ 7 =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hn)]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e1, e2]
  have step : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 ≤
      w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * aux_sym_5701 ^ 7) := by
    calc (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7
        ≤ (w (v 0) / w (v 3)) ^ 3 * (w 2 * aux_sym_5701) ^ 7 := by gcongr
      _ = w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * aux_sym_5701 ^ 7) := by
        rw [mul_pow]; exact mul_left_comm _ _ _
  unfold aux_sym_344
  rw [key]
  calc ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7
      ≤ (w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * aux_sym_5701 ^ 7)) ^ 7 := by gcongr
    _ = w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * aux_sym_5701 ^ 7) ^ 7 := by rw [mul_pow, ← pow_mul]

theorem eq_of_valuation_lem_358 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (aux_sym_3145 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_step_12017 : w (v 0) < w (v 3)) :
    aux_sym_4 w v = w (v 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [← aux_sym_3145, h23, h_step_12017.le]
  · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)

theorem aux_le_lem_9847 (r x y R : Γ) (hx : (r ^ 3 * x ^ 7) ^ 7 ≤ R)
    (hy : (r ^ 3 * y ^ 7) ^ 7 ≤ R) : (r ^ 3 * max x y ^ 7) ^ 7 ≤ R := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem le_of_valuation_derivation_lem_393 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (aux_sym_3145 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_step_12017 : w (v 0) < w (v 3)) (hz : ¬ auxDef_5698 D w v) (aux_sym_3652 : aux_sym_344 w v (aux_sym_2639 D δ q v) ≤ aux_sym_5734 D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ aux_sym_5734 D w δ v := by
  have hc := eq_of_valuation_lem_358 w v aux_sym_3145 h23 h_step_12017
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_6589.ne 0)
  have hc0 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_6589.ne 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := div_le_one_of_le₀ h_step_12017.le zero_le
  have h_step_54782 : ∀ n : ℕ, (w (v 0) / w (v 3)) ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  have hep : ∀ i j, pp D w v i j ≤ aux_sym_2 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_step_10213 : aux_sym_2 D w v ^ 14 ≤ aux_sym_5734 D w δ v := by
    unfold aux_sym_5734
    rw [dif_neg hz]
    exact pow_le_pow_left₀ zero_le (le_max_left _ _) 14
  have hsq : ∀ X : Γ, X ≤ aux_sym_2 D w v ^ 2 → X ^ 7 ≤ aux_sym_5734 D w δ v := fun X hX =>
    (pow_le_pow_left₀ zero_le hX 7).trans (by rw [← pow_mul]; exact h_step_10213)
  have aux_sym_3078 : pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (aux_sym_165 D (v 0 / v 1)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← aux_sym_3145]
    field_simp
  have h_step_11777 : pp D w v 1 3 = w (v 0) / w (v 3) * w (aux_sym_165 D (v 1 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← aux_sym_3145]
    field_simp
  have h_step_53994 : pp D w v 2 3 = w (aux_sym_165 D (v 2 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, h23]
    field_simp
  unfold B
  refine aux_le_lem_9847 _ _ _ _ (aux_le_lem_9847 _ _ _ _ ?_ ?_)
    (aux_le_lem_9847 _ _ _ _ ?_ ?_)
  · apply hsq
    calc _ = pp D w v 1 3 * pp D w v 0 1 := by rw [h_step_11777, aux_sym_3078]; field_simp
      _ ≤ aux_sym_2 D w v * aux_sym_2 D w v := mul_le_mul' (hep 1 3) (hep 0 1)
      _ = aux_sym_2 D w v ^ 2 := (sq _).symm
  · apply hsq
    calc _ = (w (v 0) / w (v 3)) ^ 2 * (pp D w v 1 3 * pp D w v 2 3) := by
          rw [h_step_11777, h_step_53994]; field_simp
      _ ≤ pp D w v 1 3 * pp D w v 2 3 := mul_le_of_le_one_left zero_le (h_step_54782 2)
      _ ≤ aux_sym_2 D w v * aux_sym_2 D w v := mul_le_mul' (hep 1 3) (hep 2 3)
      _ = aux_sym_2 D w v ^ 2 := (sq _).symm
  · rcases max_choice (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3))) with h | h <;> rw [h] <;>
      apply hsq
    · calc _ = (w (v 0) / w (v 3)) ^ 6 * (pp D w v 0 1 * pp D w v 0 1) := by
            rw [aux_sym_3078]; field_simp
        _ ≤ pp D w v 0 1 * pp D w v 0 1 := mul_le_of_le_one_left zero_le (h_step_54782 6)
        _ ≤ aux_sym_2 D w v * aux_sym_2 D w v := mul_le_mul' (hep 0 1) (hep 0 1)
        _ = aux_sym_2 D w v ^ 2 := (sq _).symm
    · calc _ = (w (v 0) / w (v 3)) ^ 8 * (pp D w v 1 3 * pp D w v 1 3) := by
            rw [h_step_11777]; field_simp
        _ ≤ pp D w v 1 3 * pp D w v 1 3 := mul_le_of_le_one_left zero_le (h_step_54782 8)
        _ ≤ aux_sym_2 D w v * aux_sym_2 D w v := mul_le_mul' (hep 1 3) (hep 1 3)
        _ = aux_sym_2 D w v ^ 2 := (sq _).symm
  · have e : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * aux_sym_2639 D δ q v) ^ 7 =
        w ((∏ i, v i) ^ 2 * aux_sym_2639 D δ q v ^ 7 / v 0) := by
      simp only [Fin.prod_univ_four, map_mul, map_pow, map_div₀, ← aux_sym_3145, h23]
      field_simp
    rw [e]
    exact aux_sym_3652

theorem aux_eq_lem_1316 {F : Type} (v : Fin 4 → F) : aux_sym_7863 0 v = v := by
  funext j
  simp [aux_sym_7863]

theorem eq_of_valuation_lem_262 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (v ∘ σ) = aux_sym_4 w v := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem eq_of_valuation_derivation_lem_173 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (v ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w v := by
  have hp : ∀ i j, aux_sym_5167.aux_sym_6426.pp D w (v ∘ σ) i j = aux_sym_5167.aux_sym_6426.pp D w v (σ i) (σ j) := by
    intro i j
    simp only [aux_sym_5167.aux_sym_6426.pp, eq_of_valuation_lem_262, Function.comp_apply]
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w v c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w (v ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa only [hp, Equiv.apply_symm_apply] using h

theorem eq_of_valuation_lem_140 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (aux_sym_6589 : ∀ i, v i ≠ 0) (aux_sym_3145 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) :
    aux_sym_5167.aux_sym_6426.aux_sym_344 w v X = ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_6589 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_6589 3)
  unfold aux_sym_5167.aux_sym_6426.aux_sym_344
  congr 1
  simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← aux_sym_3145, h23]
  field_simp

theorem aux_le_lem_3387 (r x1 aux_sym_9368 aux_sym_9616 aux_sym_647 R : Γ) (h1 : (r ^ 3 * x1 ^ 7) ^ 7 ≤ R)
    (h2 : (r ^ 3 * aux_sym_9368 ^ 7) ^ 7 ≤ R) (h3 : (r ^ 3 * aux_sym_9616 ^ 7) ^ 7 ≤ R)
    (h4 : (r ^ 3 * aux_sym_647 ^ 7) ^ 7 ≤ R) : (r ^ 3 * max (max x1 aux_sym_9368) (max aux_sym_9616 aux_sym_647) ^ 7) ^ 7 ≤ R := by
  have hf : Monotone fun x : Γ => (r ^ 3 * x ^ 7) ^ 7 := fun x y hxy => by
    simp only
    gcongr
  have e1 := hf.map_max (a := max x1 aux_sym_9368) (b := max aux_sym_9616 aux_sym_647)
  have e2 := hf.map_max (a := x1) (b := aux_sym_9368)
  have aux_sym_7858 := hf.map_max (a := aux_sym_9616) (b := aux_sym_647)
  rw [e1, e2, aux_sym_7858]
  exact max_le (max_le h1 h2) (max_le h3 h4)


theorem le_of_valuation_derivation_lem_307 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (aux_sym_3145 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_step_12017 : w (v 0) < w (v 3)) (hn : ¬ aux_sym_7087 D w v) (hz : auxDef_5698 D w v) (aux_sym_3652 : aux_sym_344 w v (aux_sym_2639 D δ q v) ≤ aux_sym_5734 D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ aux_sym_5734 D w δ v := by
  have hN : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_6589.ne 3)
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_6589.ne 0)
  have hnA : aux_sym_4 w v = w (v 3) := by
    apply le_antisymm
    · unfold aux_sym_4
      refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · simpa using h_step_12017.le
      · simpa [← aux_sym_3145] using h_step_12017.le
      · simpa using h23.le
      · simp
    · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := by
    calc w (v 0) / w (v 3) ≤ w (v 3) / w (v 3) := by gcongr; exact zero_le'
      _ = 1 := div_self hN
  have h_step_28315 : ∀ k : ℕ, (w (v 0) / w (v 3)) ^ k ≤ 1 := fun k => pow_le_one₀ zero_le' hρ
  have aux_sym_3078 : aux_sym_5167.aux_sym_6426.pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (aux_sym_165 D (v 0 / v 1)) ^ 7 := by
    simp only [aux_sym_5167.aux_sym_6426.pp, map_mul, map_pow, hnA, ← aux_sym_3145]
    field_simp
  have h_step_11777 : aux_sym_5167.aux_sym_6426.pp D w v 1 3 = w (v 0) / w (v 3) * w (aux_sym_165 D (v 1 / v 3)) ^ 7 := by
    simp only [aux_sym_5167.aux_sym_6426.pp, map_mul, map_pow, hnA, ← aux_sym_3145]
    field_simp
  have h_step_53994 : aux_sym_5167.aux_sym_6426.pp D w v 2 3 = w (aux_sym_165 D (v 2 / v 3)) ^ 7 := by
    simp only [aux_sym_5167.aux_sym_6426.pp, map_mul, map_pow, hnA, h23]
    field_simp
  have h_step_39727 : aux_sym_5167.aux_sym_6426.pp D w v 0 1 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w v c.1 c.2)
      (Finset.mem_univ (0, 1))
  have h_step_28134 : aux_sym_5167.aux_sym_6426.pp D w v 1 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w v c.1 c.2)
      (Finset.mem_univ (1, 3))
  have h_step_23490 : aux_sym_5167.aux_sym_6426.pp D w v 2 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w v c.1 c.2)
      (Finset.mem_univ (2, 3))
  have h_step_18781 : aux_sym_5167.aux_sym_6426.pp D w v 0 1 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w v := le_max_left _ _
  have h_step_51309 : aux_sym_5167.aux_sym_6426.pp D w v 2 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w v := le_max_right _ _
  have ne : aux_sym_5167.aux_sym_6426.aux_sym_6 D w v ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w v := max_le h_step_39727 h_step_23490
  have aux_sym_5944 : (aux_sym_5167.aux_sym_6426.aux_sym_2 D w v * aux_sym_5167.aux_sym_6426.aux_sym_6 D w v) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ v ∧
      ((w (v 0) / w (v 3)) ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w v ^ 2) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ v := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5734
    rw [dif_pos hz]
    have hs := hz.choose_spec
    generalize hz.choose = i at hs ⊢
    have h_step_14180 : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 i v) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w v := eq_of_valuation_derivation_lem_173 D w v _
    have h_step_20915 : aux_sym_4 w (aux_sym_7863 i v) = w (v 3) := (eq_of_valuation_lem_262 w v _).trans hnA
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have h_step_54295 : ((aux_sym_5167.aux_sym_6426.aux_sym_2 D w v) ^ 2) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ (aux_sym_7863 i v) →
        (aux_sym_5167.aux_sym_6426.aux_sym_2 D w v * aux_sym_5167.aux_sym_6426.aux_sym_6 D w v) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ (aux_sym_7863 i v) ∧
        ((w (v 0) / w (v 3)) ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w v ^ 2) ^ 7 ≤
          aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ (aux_sym_7863 i v) := by
      intro h
      refine ⟨le_trans ?_ h, le_trans ?_ h⟩
      · rw [sq]
        gcongr
      · gcongr
        exact mul_le_of_le_one_left' (h_step_28315 2)
    rcases hi with rfl | rfl | rfl
    · rw [aux_eq_lem_1316] at hs ⊢
      have h_step_35814 : w (v 0 + v 1) ≤ w (v 0) := (w.map_add _ _).trans (by rw [← aux_sym_3145, max_self])
      have h0 : w (v 0 + v 1) = w (v 0) := by
        refine le_antisymm h_step_35814 (not_lt.1 fun hlt => hn ⟨hs, ?_, lt_of_le_of_lt h_step_35814 h_step_12017⟩)
        rwa [← aux_sym_3145]
      have aux_sym_9897 : aux_sym_43 w v = w (v 0) / w (v 3) := by
        unfold aux_sym_43
        rw [hnA, ← aux_sym_3145, h23, max_self, max_self, min_eq_left h_step_12017.le]
      unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
      refine ⟨le_max_of_le_left (le_max_left _ _),
        le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))⟩
      rw [h0, hnA, aux_sym_9897]
      field_simp
    · apply h_step_54295
      have hs1 : w (aux_sym_7863 1 v 0 + aux_sym_7863 1 v 1) = w (v 3) := by
        simp only [aux_sym_7863, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          Valuation.map_add_eq_of_lt_right _ (h23 ▸ h_step_12017), h23]
      have aux_sym_9897 : aux_sym_43 w (aux_sym_7863 1 v) = 1 := by
        unfold aux_sym_43
        rw [h_step_20915]
        simp only [aux_sym_7863, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 2 = 1 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 3 = 3 by decide,
          ← aux_sym_3145, h23]
        simp only [max_eq_right h_step_12017.le, min_self, div_self hN]
      unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, h_step_20915, aux_sym_9897, h_step_14180, div_self hN]
      simp
    · apply h_step_54295
      have hs1 : w (aux_sym_7863 2 v 0 + aux_sym_7863 2 v 1) = w (v 3) := by
        simp only [aux_sym_7863, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          Valuation.map_add_eq_of_lt_right _ h_step_12017]
      have aux_sym_9897 : aux_sym_43 w (aux_sym_7863 2 v) = 1 := by
        unfold aux_sym_43
        rw [h_step_20915]
        simp only [aux_sym_7863, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 2 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 3 = 1 by decide,
          ← aux_sym_3145, h23]
        simp only [max_eq_right h_step_12017.le, max_eq_left h_step_12017.le, min_self, div_self hN]
      unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, h_step_20915, aux_sym_9897, h_step_14180, div_self hN]
      simp
  have aux_sym_5406 : ∀ x y : Γ, x ≤ y → y ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ v →
      x ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ v :=
    fun x y hxy hy => le_trans (by gcongr) hy
  unfold B
  apply aux_le_lem_3387
  ·
    refine aux_sym_5406 _ _ ?_ aux_sym_5944.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (aux_sym_165 D (v 1 / v 3)) * w (aux_sym_165 D (v 0 / v 1))) ^ 7 =
        aux_sym_5167.aux_sym_6426.pp D w v 1 3 * aux_sym_5167.aux_sym_6426.pp D w v 0 1 := by
      rw [h_step_11777, aux_sym_3078]
      field_simp
    rw [e]
    exact mul_le_mul' h_step_28134 h_step_18781
  ·
    refine aux_sym_5406 _ _ ?_ aux_sym_5944.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (aux_sym_165 D (v 1 / v 3)) * w (aux_sym_165 D (v 2 / v 3))) ^ 7 =
        (w (v 0) / w (v 3)) ^ 2 * (aux_sym_5167.aux_sym_6426.pp D w v 1 3 * aux_sym_5167.aux_sym_6426.pp D w v 2 3) := by
      rw [h_step_11777, h_step_53994]
      field_simp
    rw [e]
    exact (mul_le_of_le_one_left' (h_step_28315 2)).trans (mul_le_mul' h_step_28134 h_step_51309)
  ·
    rcases max_choice (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3))) with hm | hm <;> rw [hm]
    · refine aux_sym_5406 _ _ ?_ aux_sym_5944.1
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (aux_sym_165 D (v 0 / v 1)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 6 * (aux_sym_5167.aux_sym_6426.pp D w v 0 1 * aux_sym_5167.aux_sym_6426.pp D w v 0 1) := by
        rw [aux_sym_3078]
        field_simp
      rw [e]
      exact (mul_le_of_le_one_left' (h_step_28315 6)).trans (mul_le_mul' h_step_39727 h_step_18781)
    · refine aux_sym_5406 _ _ ?_ aux_sym_5944.2
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (aux_sym_165 D (v 1 / v 3)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 2 * ((w (v 0) / w (v 3)) ^ 6 *
            (aux_sym_5167.aux_sym_6426.pp D w v 1 3 * aux_sym_5167.aux_sym_6426.pp D w v 1 3)) := by
        rw [h_step_11777]
        field_simp
      rw [e]
      gcongr
      rw [← sq]
      exact (mul_le_of_le_one_left' (h_step_28315 6)).trans (by gcongr)
  ·
    rw [← eq_of_valuation_lem_140 w v aux_sym_6589.ne aux_sym_3145 h23]
    exact aux_sym_3652

end AuxNs6521


theorem AuxNs6521 (hA : aux_sym_9507) (hS : auxDef_180) (hN : auxDef_8159) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : aux_sym_7087 D (S.w d) (u ∘ σ)) (h_step_48525 : ¬ aux_sym_7087 D S.aux_sym_6643 (u ∘ σ)) (aux_sym_3246 : (∀ i, ¬ aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i (u ∘ σ))))
    (h_step_51736 : S.aux_sym_6643 ((u ∘ σ) 0) < aux_sym_4 S.aux_sym_6643 (u ∘ σ)) (h2' : S.aux_sym_6643 ((u ∘ σ) 2) = aux_sym_4 S.aux_sym_6643 (u ∘ σ)) (h_step_54981 : S.aux_sym_6643 ((u ∘ σ) 3) = aux_sym_4 S.aux_sym_6643 (u ∘ σ)) :
    aux_sym_344 S.aux_sym_6643 u (((u ∘ σ) 0 * aux_sym_260 D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3) * aux_sym_9676 D (u ∘ σ) / (u ∘ σ) 2) -
      (aux_sym_1012 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have aux_sym_4750 : aux_sym_9970 D (u ∘ σ) := AuxNs6521.of_derivation_lem_108 hu σ
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have aux_sym_3145 : S.aux_sym_6643 ((u ∘ σ) 0) = S.aux_sym_6643 ((u ∘ σ) 1) := AuxNs6521.eq_of_derivation_lem_509 S d _ aux_sym_4750.ne h1
  have h23 : S.aux_sym_6643 ((u ∘ σ) 2) = S.aux_sym_6643 ((u ∘ σ) 3) := h2'.trans h_step_54981.symm
  have h_step_12017 : S.aux_sym_6643 ((u ∘ σ) 0) < S.aux_sym_6643 ((u ∘ σ) 3) := by rw [h_step_54981]; exact h_step_51736
  have hb1 := AuxNs6521.eq_of_valuation_sum_lem_4 S.aux_sym_6643 (u ∘ σ) aux_sym_4750.eq (aux_sym_4750.ne 3) h23
  have aux_sym_9197 := AuxNs6521.of_derivation_lem_258 D S.δ0 q0 (u ∘ σ) aux_sym_4750
  have aux_sym_2752 := AuxNs6521.le_of_valuation_derivation_lem_302 hA.2.1 D (u ∘ σ) aux_sym_4750 S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439 aux_sym_3145 h23 h_step_12017
  have aux_sym_2909 := AuxNs6521.le_of_valuation_derivation_lem_208 hA.2.1 D (u ∘ σ) aux_sym_4750 S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439 aux_sym_3145 h23 h_step_12017
  have aux_sym_8179 := AuxNs6521.le_of_valuation_derivation_lem_150 hA.2.1 D (u ∘ σ) aux_sym_4750 S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439 aux_sym_3145 h23 h_step_12017
  have h_step_41356 := AuxNs6521.le_of_derivation_lem_17 hA D (u ∘ σ) aux_sym_4750 S q0 q hB aux_sym_2439 hq d aux_sym_3145 h23 h_step_12017
  have h_step_4225 := AuxNs6521.le_of_valuation_derivation_lem_330 D (u ∘ σ) aux_sym_4750 S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439 h23
  have hc0 : S.aux_sym_6643 ((u ∘ σ) 3 * (AuxNs6521.aux_sym_2639 D S.δ0 q0 (u ∘ σ) - aux_sym_1012 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.aux_sym_6643 2 * AuxNs6521.P D S.aux_sym_6643 S.δ0 (u ∘ σ) := by
    have e := congrArg S.aux_sym_6643 aux_sym_9197
    rw [map_mul, map_pow, hb1, one_pow, mul_one] at e
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ aux_sym_2909.1 aux_sym_2752) aux_sym_2909.2) aux_sym_8179
  have hdiff : S.aux_sym_6643 ((u ∘ σ) 3 * (AuxNs6521.aux_sym_2639 D S.δ0 q0 (u ∘ σ) - aux_sym_1012 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.aux_sym_6643 2 * AuxNs6521.B D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) := by
    have e : (u ∘ σ) 3 * (AuxNs6521.aux_sym_2639 D S.δ0 q0 (u ∘ σ) - aux_sym_1012 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) =
        (u ∘ σ) 3 * (AuxNs6521.aux_sym_2639 D S.δ0 q0 (u ∘ σ) - aux_sym_1012 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) +
        (u ∘ σ) 3 * (aux_sym_1012 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0 - aux_sym_1012 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) := by ring
    rw [e]
    exact (Valuation.map_add_le _ hc0 h_step_41356).trans (by gcongr)
  have h_step_13830 := AuxNs6521.le_of_valuation_lem_488 S.aux_sym_6643 (u ∘ σ) aux_sym_4750.ne aux_sym_3145 h23 _ _ hdiff
  have aux_sym_3652 : aux_sym_344 S.aux_sym_6643 (u ∘ σ) (AuxNs6521.aux_sym_2639 D S.δ0 q0 (u ∘ σ)) ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 (u ∘ σ) :=
    ((hN K F D (u ∘ σ) aux_sym_4750 S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439).2 _ (Or.inr ⟨aux_sym_3246, Or.inr ⟨h_step_51736, h2', h_step_54981, rfl⟩⟩)).1
  have h_step_10213 : ((S.aux_sym_6643 ((u ∘ σ) 0) / S.aux_sym_6643 ((u ∘ σ) 3)) ^ 3 * AuxNs6521.B D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) ^ 7) ^ 7 ≤
      aux_sym_5734 D S.aux_sym_6643 S.δ0 (u ∘ σ) := by
    by_cases hz : auxDef_5698 D S.aux_sym_6643 (u ∘ σ)
    · exact AuxNs6521.le_of_valuation_derivation_lem_307 D (u ∘ σ) aux_sym_4750 S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439 aux_sym_3145 h23 h_step_12017 h_step_48525 hz aux_sym_3652
    · exact AuxNs6521.le_of_valuation_derivation_lem_393 D (u ∘ σ) aux_sym_4750 S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439 aux_sym_3145 h23 h_step_12017 hz aux_sym_3652
  have hsym : aux_sym_5734 D S.aux_sym_6643 S.δ0 (u ∘ σ) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := (hS K F D u hu S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439).2.1 σ
  show aux_sym_344 S.aux_sym_6643 u (AuxNs6521.aux_sym_2639 D S.δ0 q0 (u ∘ σ) - aux_sym_1012 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) ≤ _
  rw [← AuxNs6521.eq_of_valuation_lem_327 S.aux_sym_6643 u σ hσ, ← hsym]
  exact h_step_13830.trans (by gcongr)

theorem eq_of_valuation_lem_235 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (h : w (x + y) < w y) :
    w x = w y := by
  by_contra aux_sym_8036
  rw [Valuation.map_add_of_distinct_val w aux_sym_8036] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem eq_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (a : Γ) (ha : a ≠ 0) (hx : ∀ k, w (x k) = a)
    (k l : Fin 4) :
    aux_sym_5167.aux_sym_6426.pp D w x k l = w (x l * D (x k) - x k * D (x l)) ^ 7 / (a * a) ^ 6 / a ^ 2 := by
  have hA : aux_sym_4 w x = a := by
    unfold aux_sym_4
    simp only [hx]
    exact Finset.sup_const Finset.univ_nonempty a
  have hk : x k ≠ 0 := fun h => ha (by rw [← hx k, h, map_zero])
  have hl : x l ≠ 0 := fun h => ha (by rw [← hx l, h, map_zero])
  have e : x k * x l * aux_sym_165 D (x k / x l) ^ 7 =
      (x l * D (x k) - x k * D (x l)) ^ 7 / (x k * x l) ^ 6 := by
    unfold aux_sym_165
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [hA, e, map_div₀, map_pow, map_pow, map_mul, hx k, hx l]

theorem of_valuation_derivation_lem_40 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_8036 : ∀ k, v k ≠ 0) (hsum : ∑ k, v k = 0) (i : Fin 3)
    (hi : i ≠ 0) (h : aux_sym_7087 D w v) (h' : aux_sym_7087 D w (aux_sym_7863 i v)) : False := by
  have h_step_6837 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have h_step_39727 : w (v 0) = w (v 1) := eq_of_valuation_lem_235 w h.2.1
  have h_step_23490 : w (v 2) = w (v 3) := by
    apply eq_of_valuation_lem_235 w
    have e : v 2 + v 3 = -(v 0 + v 1) := by linear_combination h_step_6837
    rw [e, Valuation.map_neg]
    exact h.2.2
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → Fin 4 → F, P = fun k l => v l * D (v k) - v k * D (v l) :=
    ⟨_, rfl⟩
  have hPz : ∀ k, P k k = 0 := fun k => by simp only [hP, sub_self]
  have hPs : ∀ k l, w (P l k) = w (P k l) := fun k l => by
    rw [show P l k = -P k l by simp only [hP]; ring, Valuation.map_neg]
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h_step_6837, map_zero]
  have hrel : ∀ l, P 0 l + P 1 l + P 2 l + P 3 l = 0 := fun l => by
    simp only [hP]
    linear_combination v l * hD - D (v l) * h_step_6837
  have aux_sym_9805 : ∀ k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) →
      w (P k₁ l) ≤ max (w (P k₂ l)) (w (P k₃ l)) := fun k₁ k₂ k₃ l e => by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add w _ _
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)
  obtain ⟨f, hf⟩ : ∃ f : Γ → Γ, f = fun t => t ^ 7 / (w (v 0) * w (v 0)) ^ 6 / w (v 0) ^ 2 :=
    ⟨_, rfl⟩
  have aux_sym_3982 : Monotone f := fun s t hst => by
    simp only [hf, div_eq_mul_inv]
    exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hst 7) _) _
  have aux_sym_1305 : f 0 = 0 := by simp [hf]
  have hpp : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ k l,
      aux_sym_5167.aux_sym_6426.pp D w x k l = f (w (x l * D (x k) - x k * D (x l))) :=
    fun x hx k l => by rw [hf]; exact eq_of_valuation_derivation_lem_3 D w x _ ha hx k l
  have hep : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ M,
      (∀ k l, f (w (x l * D (x k) - x k * D (x l))) ≤ M) → aux_sym_5167.aux_sym_6426.aux_sym_2 D w x ≤ M :=
    fun x hx M hb => by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_2
      refine Finset.sup_le fun c _ => ?_
      rw [hpp x hx]
      exact hb c.1 c.2
  have dg : ∀ M k, f (w (P k k)) ≤ M := fun M k => by rw [hPz, map_zero, aux_sym_1305]; exact zero_le
  have aux_sym_4960 : ∀ M k l, f (w (P k l)) ≤ M → f (w (P l k)) ≤ M := fun M k l hb => by
    rw [hPs]; exact hb
  have up : ∀ M k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) → f (w (P k₂ l)) ≤ M →
      f (w (P k₃ l)) ≤ M → f (w (P k₁ l)) ≤ M := fun M k₁ k₂ k₃ l e b₂ b₃ =>
    (aux_sym_3982 (aux_sym_9805 k₁ k₂ k₃ l e)).trans (by rw [aux_sym_3982.map_max]; exact max_le b₂ b₃)
  fin_cases i
  · exact absurd rfl hi
  · have t : w (v 0) = w (v 2) := eq_of_valuation_lem_235 w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact h_step_39727.symm
      · exact t.symm
      · exact h_step_23490.symm.trans t.symm
    have hx1 : ∀ k, w (aux_sym_7863 1 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 2))) (f (w (P 1 3)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 2)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 1 3)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have h_step_42786 : f (w (P 0 3)) ≤ M :=
      up M 0 1 2 3 (by linear_combination hrel 3 - hPz 3) b₄ b₂
    have b₆ : f (w (P 1 2)) ≤ M :=
      up M 1 0 3 2 (by linear_combination hrel 2 - hPz 2) b₃ (aux_sym_4960 M 2 3 b₂)
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact h_step_42786 | exact b₆
        | exact aux_sym_4960 M _ _ b₁ | exact aux_sym_4960 M _ _ b₂ | exact aux_sym_4960 M _ _ b₃ | exact aux_sym_4960 M _ _ b₄
        | exact aux_sym_4960 M _ _ h_step_42786 | exact aux_sym_4960 M _ _ b₆
    have hn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 1 v) = max (f (w (P 0 2))) (f (w (P 1 3))) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : aux_sym_5167.aux_sym_6426.aux_sym_2 D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have aux_sym_7719 : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 1 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 1) k) (Equiv.swap 1 (Fin.succ 1) l)
        rw [hP] at b
        exact b
    have c1 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w v < aux_sym_5167.aux_sym_6426.aux_sym_2 D w v := h.1
    have c2 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 1 v) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 1 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le aux_sym_7719))
  · have t : w (v 0) = w (v 3) := eq_of_valuation_lem_235 w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact h_step_39727.symm
      · exact h_step_23490.trans t.symm
      · exact t.symm
    have hx1 : ∀ k, w (aux_sym_7863 2 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 3))) (f (w (P 2 1)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 3)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 2 1)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have h_step_42786 : f (w (P 0 2)) ≤ M :=
      up M 0 1 3 2 (by linear_combination hrel 2 - hPz 2) (aux_sym_4960 M 2 1 b₄) (aux_sym_4960 M 2 3 b₂)
    have b₆ : f (w (P 1 3)) ≤ M :=
      up M 1 0 2 3 (by linear_combination hrel 3 - hPz 3) b₃ b₂
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact h_step_42786 | exact b₆
        | exact aux_sym_4960 M _ _ b₁ | exact aux_sym_4960 M _ _ b₂ | exact aux_sym_4960 M _ _ b₃ | exact aux_sym_4960 M _ _ b₄
        | exact aux_sym_4960 M _ _ h_step_42786 | exact aux_sym_4960 M _ _ b₆
    have hn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 2 v) = max (f (w (P 0 3))) (f (w (P 2 1))) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : aux_sym_5167.aux_sym_6426.aux_sym_2 D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have aux_sym_7719 : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 2 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 2) k) (Equiv.swap 1 (Fin.succ 2) l)
        rw [hP] at b
        exact b
    have c1 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w v < aux_sym_5167.aux_sym_6426.aux_sym_2 D w v := h.1
    have c2 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 2 v) < aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_7863 2 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le aux_sym_7719))

theorem eq_zero_of_derivation_lem_109 (hA : aux_sym_9507) (hS : auxDef_180) (hN : auxDef_8159) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, AuxNs1828 S t) (aux_sym_2439 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (hq : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : aux_sym_7087 D (S.w d) (u ∘ σ)) (hno : ¬ ∃ E'', auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) E'') :
    ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ ∃ E'', auxDef_4460 D S.aux_sym_6643 S.δ0 q0 ((u ∘ σ) ∘ τ) E'' ∧
      aux_sym_344 S.aux_sym_6643 u (E'' - (aux_sym_1012 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  exfalso
  have aux_sym_8036 : ∀ k, (u ∘ σ) k ≠ 0 := fun k => hu.ne _
  have hsum : ∑ k, (u ∘ σ) k = 0 := by
    rw [← hu.eq]
    exact Equiv.sum_comp σ u
  have h_step_28093 : ∃ i, aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i (u ∘ σ)) := by
    by_contra aux_sym_3246
    push_neg at aux_sym_3246
    apply hno
    have hle : S.aux_sym_6643 ((u ∘ σ) 0) ≤ aux_sym_4 S.aux_sym_6643 (u ∘ σ) :=
      Finset.le_sup (f := fun i => S.aux_sym_6643 ((u ∘ σ) i)) (Finset.mem_univ 0)
    rcases hle.eq_or_lt with heq | hlt
    · exact ⟨_, Or.inr ⟨aux_sym_3246, Or.inl ⟨heq, rfl⟩⟩⟩
    · have h_step_6837 : (u ∘ σ) 0 + (u ∘ σ) 1 + (u ∘ σ) 2 + (u ∘ σ) 3 = 0 := by
        simpa [Fin.sum_univ_four] using hsum
      have h_step_39727 : S.w d ((u ∘ σ) 0) = S.w d ((u ∘ σ) 1) := eq_of_valuation_lem_235 (S.w d) h1.2.1
      have h_step_23490 : S.w d ((u ∘ σ) 2) = S.w d ((u ∘ σ) 3) := by
        apply eq_of_valuation_lem_235 (S.w d)
        have e : (u ∘ σ) 2 + (u ∘ σ) 3 = -((u ∘ σ) 0 + (u ∘ σ) 1) := by
          linear_combination h_step_6837
        rw [e, Valuation.map_neg]
        exact h1.2.2
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d ((u ∘ σ) i))
      have hj' : aux_sym_4 (S.w d) (u ∘ σ) = S.w d ((u ∘ σ) j) := hj
      have top : S.w d ((u ∘ σ) 0) = aux_sym_4 (S.w d) (u ∘ σ) ∨
          (S.w d ((u ∘ σ) 2) = aux_sym_4 (S.w d) (u ∘ σ) ∧ S.w d ((u ∘ σ) 3) = aux_sym_4 (S.w d) (u ∘ σ)) := by
        fin_cases j
        · exact Or.inl hj'.symm
        · exact Or.inl (h_step_39727.trans hj'.symm)
        · exact Or.inr ⟨hj'.symm, h_step_23490.symm.trans hj'.symm⟩
        · exact Or.inr ⟨h_step_23490.trans hj'.symm, hj'.symm⟩
      rcases top with t | ⟨t2, aux_sym_9222⟩
      · exact absurd (eq_of_derivation_lem_333 S d _ 0 t) hlt.ne
      · exact ⟨_, Or.inr ⟨aux_sym_3246, Or.inr ⟨hlt, eq_of_derivation_lem_333 S d _ 2 t2,
          eq_of_derivation_lem_333 S d _ 3 aux_sym_9222, rfl⟩⟩⟩
  obtain ⟨i, hi⟩ := h_step_28093
  by_cases aux_sym_8999 : i = 0
  · subst aux_sym_8999
    apply hno
    have e : aux_sym_7863 0 (u ∘ σ) = u ∘ σ := by
      funext k
      simp [aux_sym_7863]
    rw [e] at hi
    exact ⟨_, Or.inl ⟨hi, rfl⟩⟩
  · exact of_valuation_derivation_lem_40 D (S.w d) (u ∘ σ) aux_sym_8036 hsum i aux_sym_8999 h1 (of_derivation_lem_269 S d _ hi)

end ValuationDerivationNs11

theorem aux_lem_21724 : auxDef_9035 := by
  intro hA hS hN K F _ _ _ _ _ D u hu S q0 q hB aux_sym_2439 hq d σ E E' hσ hE h_step_42058
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have aux_sym_6804 := hN K F D u hu S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_2439
  suffices key : ∃ σ' : Perm (Fin 4), σ' 0 = 0 ∧ ∃ E'', auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ') E'' ∧
      aux_sym_344 S.aux_sym_6643 u (E'' - E') ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u by
    obtain ⟨σ', hσ', E'', h_step_311, hc⟩ := key
    have h1 := (aux_sym_6804.2 E hE).2 σ' E'' hσ' h_step_311
    calc aux_sym_344 S.aux_sym_6643 u (E - E') = aux_sym_344 S.aux_sym_6643 u ((E - E'') + (E'' - E')) := by rw [sub_add_sub_cancel]
      _ ≤ max (aux_sym_344 S.aux_sym_6643 u (E - E'')) (aux_sym_344 S.aux_sym_6643 u (E'' - E')) := ValuationDerivationNs11.le_of_valuation_lem_394 _ _ _ _
      _ ≤ _ := max_le h1 hc
  have h_step_50504 : (∀ i, ¬ aux_sym_7087 D (S.w d) (aux_sym_7863 i (u ∘ σ))) → ∀ i, ¬ aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i (u ∘ σ)) :=
    fun h i hn => h i (ValuationDerivationNs11.of_derivation_lem_269 S d _ hn)
  have hle : S.aux_sym_6643 ((u ∘ σ) 0) ≤ aux_sym_4 S.aux_sym_6643 (u ∘ σ) :=
    Finset.le_sup (f := fun i => S.aux_sym_6643 ((u ∘ σ) i)) (Finset.mem_univ 0)
  rcases h_step_42058 with ⟨hn, rfl⟩ | ⟨aux_sym_3246, ⟨h0, rfl⟩ | ⟨hlt, h2t, h_step_27146, rfl⟩⟩
  ·
    by_cases aux_sym_1930 : aux_sym_7087 D S.aux_sym_6643 (u ∘ σ)
    · exact ⟨σ, hσ, _, Or.inl ⟨aux_sym_1930, rfl⟩,
        ValuationDerivationNs11.le_of_derivation_lem_3 hA hS hN D u hu S q0 q hB aux_sym_2439 hq d σ hσ hn aux_sym_1930⟩
    by_cases hc : ∃ E'', auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) E''
    · obtain ⟨E'', h_step_311⟩ := hc
      rcases h_step_311 with ⟨h, _⟩ | ⟨h_step_49509, ⟨h0, rfl⟩ | ⟨h_step_14694, h_step_41701, h_step_38790, rfl⟩⟩
      · exact absurd h aux_sym_1930
      · exact ⟨σ, hσ, _, Or.inr ⟨h_step_49509, Or.inl ⟨h0, rfl⟩⟩,
          ValuationDerivationNs11.le_of_derivation_lem_33 hA hS hN D u hu S q0 q hB aux_sym_2439 hq d σ hσ hn aux_sym_1930 h_step_49509 h0⟩
      · exact ⟨σ, hσ, _, Or.inr ⟨h_step_49509, Or.inr ⟨h_step_14694, h_step_41701, h_step_38790, rfl⟩⟩,
          ValuationDerivationNs11.AuxNs6521 hA hS hN D u hu S q0 q hB aux_sym_2439 hq d σ hσ hn aux_sym_1930 h_step_49509 h_step_14694 h_step_41701 h_step_38790⟩
    · obtain ⟨τ, hτ, E'', h_step_311, hc'⟩ := ValuationDerivationNs11.eq_zero_of_derivation_lem_109 hA hS hN D u hu S q0 q hB aux_sym_2439 hq d σ hσ hn hc
      refine ⟨τ.trans σ, by simp [hτ, hσ], E'', ?_, hc'⟩
      have e : u ∘ ⇑(τ.trans σ) = (u ∘ σ) ∘ τ := by ext; simp
      rw [e]; exact h_step_311
  ·
    have h_step_51736 := ValuationDerivationNs11.eq_of_derivation_lem_333 S d _ 0 h0
    refine ⟨σ, hσ, _, Or.inr ⟨h_step_50504 aux_sym_3246, Or.inl ⟨h_step_51736, rfl⟩⟩, ?_⟩
    by_cases hz : auxDef_5698 D S.aux_sym_6643 u
    · exact ValuationDerivationNs11.le_of_derivation_lem_44 hA hS hN D u hu S q0 q hB aux_sym_2439 hq d σ hσ aux_sym_3246 h0 (h_step_50504 aux_sym_3246) h_step_51736 hz
    · exact ValuationDerivationNs11.le_of_derivation_lem_142 hA hS hN D u hu S q0 q hB aux_sym_2439 hq d σ hσ aux_sym_3246 h0 (h_step_50504 aux_sym_3246) h_step_51736 hz
  ·
    have h2' := ValuationDerivationNs11.eq_of_derivation_lem_333 S d _ 2 h2t
    have h_step_54981 := ValuationDerivationNs11.eq_of_derivation_lem_333 S d _ 3 h_step_27146
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · refine ⟨σ, hσ, _, Or.inr ⟨h_step_50504 aux_sym_3246, Or.inr ⟨hlt', h2', h_step_54981, rfl⟩⟩, ?_⟩
      by_cases hz : auxDef_5698 D S.aux_sym_6643 u
      · exact ValuationDerivationNs11.le_of_derivation_lem_58 hA hS hN D u hu S q0 q hB aux_sym_2439 hq d σ hσ aux_sym_3246 hlt h2t h_step_27146 (h_step_50504 aux_sym_3246) hlt' h2' h_step_54981 hz
      · exact ValuationDerivationNs11.le_of_derivation_lem_14 hA hS hN D u hu S q0 q hB aux_sym_2439 hq d σ hσ aux_sym_3246 hlt h2t h_step_27146 (h_step_50504 aux_sym_3246) hlt' h2' h_step_54981 hz
    · refine ⟨σ, hσ, _, Or.inr ⟨h_step_50504 aux_sym_3246, Or.inl ⟨heq', rfl⟩⟩, ?_⟩
      by_cases hz : auxDef_5698 D S.aux_sym_6643 u
      · exact ValuationDerivationNs11.le_of_derivation_lem_120 hA hS hN D u hu S q0 q hB aux_sym_2439 hq d σ hσ aux_sym_3246 hlt h2t h_step_27146 (h_step_50504 aux_sym_3246) heq' h2' h_step_54981 hz
      · exact ValuationDerivationNs11.le_of_derivation_lem_5 hA hS hN D u hu S q0 q hB aux_sym_2439 hq d σ hσ aux_sym_3246 hlt h2t h_step_27146 (h_step_50504 aux_sym_3246) heq' h2' h_step_54981 hz

end aux_sym_5167.aux_sym_6426
