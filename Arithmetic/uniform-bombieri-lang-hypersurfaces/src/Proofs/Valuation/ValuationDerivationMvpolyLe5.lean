import Proofs.IntermediateField.IntermediateFieldValuationDerivation57
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace AuxNs2186.AuxNs490.P
open aux_sym_9017 aux_sym_10583 AuxNs5267.aux_sym_2504.J Set MvPolynomial AuxNs2186.aux_sym_3068.W
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K}

theorem prod_le_of_derivation_lem_5 (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_1508 : auxDef_13631) {z : σ → K} {D : σ → Derivation k K K} (f : AuxStruct153 z D) {v h : σ → K} {i : σ} {a : σ → ℕ}
    (d : aux_sym_2744 k O v i) (u : AuxNs2909 O (v i)) (hh : ∀ j, h j ∈ O) (aux_sym_8066 : ∀ j, O.valuation (h j) = O.valuation (v i) ^ a j) :
    O.valuation (aux_sym_7980 D h) ≤ O.valuation (aux_sym_7980 D v * ∏ j, h j) ∨
      ∃ (i₀ : σ) (y : σ → K), aux_sym_2744 k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, y j = h j ^ a i₀ / h i₀ ^ a j := by
  obtain ⟨-, E, aux_sym_9634, e, aux_sym_4428⟩ := AuxNs993.aux_sym_6199 aux_sym_7649 aux_sym_1508 f d u
  obtain ⟨⟨-, o⟩, -, -, -, aux_sym_6360, -⟩ := aux_sym_1466 k K f.fg σ O v i d
  have p0 : 0 < O.valuation (v i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 u.1)
  have h0 : ∀ j, h j ≠ 0 := fun j => (Valuation.ne_zero_iff O.valuation).1 ((aux_sym_8066 j).trans_ne (pow_pos p0 _).ne')
  rw [e h, map_mul, map_mul]
  refine or_iff_not_imp_left.2 fun n => ?_
  replace n : ¬ O.valuation (aux_sym_7980 E h) ≤ O.valuation (∏ j, h j) := fun q => n (mul_le_mul_right q _)
  obtain ⟨i₀, a0⟩ : ∃ j, a j ≠ 0 := by_contra fun q => n (by
    have := (O.valuation_le_one_iff _).2 (AuxNs993.aux_sym_139 (D := E) h 1 fun b c => by simpa using aux_sym_4428 b _ (hh c))
    rw [map_prod, Finset.prod_eq_one fun j _ => by rw [aux_sym_8066, not_not.1 fun t => q ⟨j, t⟩, pow_zero]]
    simpa using this)
  obtain ⟨y, aux_sym_3129, aux_sym_2778⟩ : ∃ y : σ → K, y i₀ = h i₀ ∧ ∀ j ≠ i₀, y j = h j ^ a i₀ / h i₀ ^ a j :=
    ⟨Function.update (fun j => h j ^ a i₀ / h i₀ ^ a j) i₀ (h i₀), by simp, fun j q => by simp [q]⟩
  have aux_sym_3417 : ∀ j ≠ i₀, O.valuation (y j) = 1 := fun j q => by
    rw [aux_sym_2778 j q, map_div₀, map_pow, map_pow, aux_sym_8066, aux_sym_8066, ← pow_mul, ← pow_mul, mul_comm, div_self (pow_pos p0 _).ne']
  have aux_sym_10865 : ∀ j, y j ∈ O := fun j => by
    by_cases q : j = i₀
    · rw [q, aux_sym_3129]
      exact hh _
    · exact (O.valuation_le_one_iff _).1 (aux_sym_3417 j q).le
  have aux_sym_7269 : ¬ O.valuation (aux_sym_7980 E y) ≤ O.valuation (h i₀) := fun q => n (by
    obtain ⟨s, s0, s1⟩ : ∃ s : σ → K, s i₀ = 1 ∧ ∀ j ≠ i₀, s j = y j * a i₀ / h j :=
      ⟨Function.update (fun j => y j * a i₀ / h j) i₀ 1, by simp, fun j q => by simp [q]⟩
    have t : aux_sym_7980 E y = (∏ j, s j) * aux_sym_7980 E h := by
      rw [aux_sym_7980, aux_sym_7980, ← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.of fun a b => E a (h b)), ← Matrix.det_mul_column]
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j => if j = i₀ then 0 else -(y j * a j / h i₀)) i₀ (ite_eq_left rfl) fun j b => ?_
      by_cases q : j = i₀
      · simp [q, aux_sym_3129, s0]
      · have l : ∀ (c : K) (m : ℕ), c ≠ 0 → E b (c ^ m) = c ^ m * (m * E b c / c) := fun c m c0 => by
          rcases m with _ | m
          · simp
          · rw [Derivation.leibniz_pow]
            simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
            field_simp
        have := h0 j
        have := h0 i₀
        simp only [Matrix.transpose_apply, Matrix.of_apply, ite_eq_right q, s0, s1 j q, aux_sym_2778 j q, Derivation.leibniz_div, l _ _ (h0 _), smul_eq_mul]
        field_simp
        ring
    have t' : O.valuation (∏ j, s j) * O.valuation (∏ j, h j) = O.valuation (h i₀) := by
      rw [← map_mul, ← Finset.prod_mul_distrib, map_prod, Finset.prod_eq_single i₀ (fun j _ q => by
        rw [s1 j q, div_mul_cancel₀ _ (h0 j), map_mul, aux_sym_3417 j q, aux_sym_9727 o a0, one_mul]) (by simp), s0, one_mul]
    rw [t, map_mul, ← t'] at q
    exact le_of_mul_le_mul_left q (zero_lt_iff.2 (left_ne_zero_of_mul (t'.trans_ne ((Valuation.ne_zero_iff _).2 (h0 i₀))))))
  refine ⟨i₀, y, ⟨AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite (algebraicIndependent_iff.2 fun P q => by_contra fun t => ?_)
    d.1.cardinalMk_eq_trdeg.ge, ?_, fun P t q => ?_⟩, aux_sym_3129, aux_sym_2778⟩
  · refine of_mvpoly_lem_192 (p := fun P => aeval y P ≠ 0) univ (fun c n => by simpa using n) (fun P j _ r t => aux_sym_7269 ?_) P t (fun _ _ => trivial) q
    have := mvpoly_aeval_eq_lem_41 E y j P
    rw [t, aux_sym_7980, Matrix.det_eq_zero_of_column_eq_zero j (by simp)] at this
    rw [(mul_eq_zero.1 this.symm).resolve_left r, map_zero]
    exact zero_le
  · rw [aux_sym_3129, aux_sym_8066]
    exact pow_lt_one₀ p0.le u.2.1 a0
  · refine of_mvpoly_lem_192 (p := fun P => O.valuation (aeval y P) = 1) {j | j ≠ i₀} (fun c n => by simpa using aux_sym_2745 o n)
      (fun P j m r => by_contra fun t => aux_sym_7269 ?_) P t fun j m e => q (e ▸ m)
    have l : O.valuation (aeval y P) ≤ O.valuation (v i) := u.2.2 _ (lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (eval₂_mem (fun _ _ => o _) aux_sym_10865)) t)
    have := (aux_sym_6360 E aux_sym_9634 (Function.update y j (aeval y P))).1
    rw [mvpoly_aeval_eq_lem_41, map_mul, map_mul, r, one_mul, Finset.prod_eq_mul i₀ j (Ne.symm m) (fun c _ q => by
      rw [Function.update_of_ne q.2, aux_sym_3417 c q.1]) (by simp) (by simp), Function.update_of_ne (Ne.symm m), Function.update_self, aux_sym_3129] at this
    exact le_of_mul_le_mul_right (this.trans (mul_le_mul_right l _)) p0

theorem aux_le_lem_220 {π a : K} (u : AuxNs2909 O π) {n : ℕ} (h : O.valuation a = O.valuation π ^ n) : sSup {e | ∀ π, AuxNs2909 O π → O.valuation a ≤ O.valuation π ^ e} = n :=
  IsGreatest.csSup_eq ⟨fun _ u' => h.trans_le (pow_le_pow_left' (u'.2.2 _ u.2.1) n),
    fun _ m => (pow_le_pow_iff_right_of_lt_one₀ (O.valuation.pos_iff.2 u.1) u.2.1).1 (h.ge.trans (m π u))⟩

theorem aux_sym_2675 (δ : Derivation k K K) {a b : K} (a0 : a ≠ 0) (aux_sym_3389 : b ≠ 0) (p q : ℕ) : δ (a ^ p / b ^ q) = a ^ p / b ^ q * (p * (δ a / a) - q * (δ b / b)) := by
  have l : ∀ (c : K) (m : ℕ), c ≠ 0 → δ (c ^ m) = c ^ m * (m * δ c / c) := fun c m c0 => by
    rcases m with _ | m
    · simp
    · rw [Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
      field_simp
  simp only [Derivation.leibniz_div, l _ _ a0, l _ _ aux_sym_3389, smul_eq_mul]
  field_simp

theorem aux_sym_527 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {g p e u H J : Γ} (p0 : 0 < p) (e0 : 0 < e) (H0 : 0 < H) (aux_sym_9461 : 0 < J) (h : u * H = J * p) (r t : ℕ) :
    g * p ^ t ≤ e * u ^ (r + t) ↔ g * (H / J) ^ (r + t) / e ≤ p ^ r := by
  have : u * (H / J) = p := by rw [← mul_div_assoc, h, mul_div_cancel_left₀ _ aux_sym_9461.ne']
  rw [div_le_iff₀ e0, ← mul_le_mul_iff_left₀ (pow_pos (div_pos H0 aux_sym_9461) (r + t)), ← mul_le_mul_iff_left₀ (b := g * _) (c := p ^ r * e) (pow_pos p0 t), mul_assoc e, ← mul_pow, this,
    mul_right_comm g, mul_right_comm (p ^ r), ← pow_add, mul_comm e]

theorem prod_iff_of_derivation_lem (aux_sym_7649 : auxDef_12162) (aux_sym_9242 : auxDef_14280) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_1508 : auxDef_13631) (aux_sym_9394 : cardDef_144) {z h : σ → K} {D D' : σ → Derivation k K K} (f : AuxStruct153 z D) (aux_sym_9748 : K → ℕ)
    (aux_sym_1338 : ∀ π a n, AuxNs2909 O π → O.valuation a = O.valuation π ^ n → aux_sym_9748 a = n) {m r : ℕ} (l : r ≤ m) (g : K) {e : K} (o : aux_sym_10287 k O) (f' : AuxStruct153 h D') (hh : ∀ i, h i ∈ O) (e0 : e ≠ 0) :
    ((¬ ∃ (i : σ) (y : σ → K), aux_sym_2744 k O y i ∧ y i = h i ∧ ∀ j ≠ i, y j = h j ^ aux_sym_9748 (h i) / h i ^ aux_sym_9748 (h j)) → g * ((∏ i, h i) / aux_sym_7980 D h) ^ m / e ∈ O →
      ∀ π, AuxNs2909 O π → aux_sym_6738 D O m (g * π ^ (m - r)) (O.valuation e)) ∧
    ((∃ (i : σ) (y : σ → K), aux_sym_2744 k O y i ∧ y i = h i ∧ ∀ j ≠ i, y j = h j ^ aux_sym_9748 (h i) / h i ^ aux_sym_9748 (h j)) → (∀ i c, O.valuation (h i * D' i c) ≤ O.valuation c) ∧
      ((∀ π, AuxNs2909 O π → aux_sym_6738 D O m (g * π ^ (m - r)) (O.valuation e)) ↔ g * ((∏ i, h i) / aux_sym_7980 D h) ^ m / e ∈ O ∧
        (g * ((∏ i, h i) / aux_sym_7980 D h) ^ m / e ≠ 0 → r ≤ aux_sym_9748 (g * ((∏ i, h i) / aux_sym_7980 D h) ^ m / e)))) := by
  have := o.1
  obtain ⟨ϖ, un, fac⟩ := AuxNs1420.aux_sym_3790 O
  have aux_sym_2231 : ∀ π, AuxNs2909 O π → ∀ a ∈ O, a ≠ 0 → O.valuation a = O.valuation π ^ aux_sym_9748 a := fun π u a m n => by
    obtain ⟨c, w, aux_sym_3055, e⟩ := fac a m n
    have : O.valuation a = O.valuation π ^ c := by rw [e, map_mul, aux_sym_3055, one_mul, map_pow, le_antisymm (u.2.2 _ un.2.1) (un.2.2 _ u.2.1)]
    rwa [aux_sym_1338 π a c u this]
  have h0 : ∀ i, h i ≠ 0 := f'.tb.1.ne_zero
  have H0 : ∏ i, h i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h0 i
  obtain ⟨aux_sym_9461, ch⟩ := (aux_sym_7649 k K f.fg σ h f'.tb).2 z D f
  refine ⟨fun n q π u => ?_, fun ⟨i₀, y, d, aux_sym_3129, aux_sym_2778⟩ => ?_⟩
  · have a : aux_sym_6738 D O 1 (aux_sym_7980 D h / ∏ i, h i) 1 := by
      obtain a | ⟨v, i, d, p⟩ := aux_sym_9242 k K f.fg σ z D f O o
      · exact a _
      refine ⟨v, (aux_sym_1466 k K f.fg σ O v i d).2.1, ?_⟩
      rw [one_mul, pow_one, map_div₀, div_le_iff₀ (O.valuation.pos_iff.2 H0), ← map_mul]
      exact (prod_le_of_derivation_lem_5 aux_sym_7649 aux_sym_1466 aux_sym_1508 f d p hh fun j => aux_sym_2231 _ p _ (hh j) (h0 j)).resolve_right n
    have b := (a.pow m).smul (g' := g * ((∏ i, h i) / aux_sym_7980 D h) ^ m / e * π ^ (m - r) * e) (γ' := O.valuation e) (by
      rw [one_pow, mul_one, map_mul, map_mul, map_pow]
      exact mul_le_of_le_one_left' (mul_le_one' ((O.valuation_le_one_iff _).2 q) (pow_le_one' u.2.1.le _)))
    rwa [mul_one, mul_right_comm _ _ e, div_mul_cancel₀ _ e0, mul_right_comm, mul_assoc g, ← mul_pow, div_mul_div_cancel₀ aux_sym_9461, div_self H0, one_pow, mul_one] at b
  obtain ⟨-, aux_sym_10865, -, aux_sym_2698, -⟩ := aux_sym_1466 k K f.fg σ O y i₀ d
  have c1 : ∀ i c, O.valuation (h i * D' i c) ≤ O.valuation c := fun i => by
    have t : ∀ j, (h i • D' i) (h j) / h j ∈ O := fun j => by
      rw [Derivation.smul_apply, f'.dual]
      split_ifs with q
      · rw [q, smul_eq_mul, mul_one, div_self (h0 j)]
        exact one_mem O
      · rw [smul_zero, zero_div]
        exact zero_mem O
    exact (aux_lem_29297 aux_sym_7649 aux_sym_1466 aux_sym_1508 f.fg d (h i • D' i) fun j n => by
      have := aux_sym_10865 j
      rw [aux_sym_2778 j n] at this ⊢
      rw [aux_sym_2675 _ (h0 _) (h0 _)]
      exact mul_mem this (sub_mem (mul_mem (natCast_mem O _) (t _)) (mul_mem (natCast_mem O _) (t _)))).2 _ (h0 i₀) (aux_sym_3129 ▸ d.2.1) (t i₀)
  have key : ∀ π, AuxNs2909 O π → (aux_sym_6738 D O m (g * π ^ (m - r)) (O.valuation e) ↔ O.valuation (g * ((∏ i, h i) / aux_sym_7980 D h) ^ m / e) ≤ O.valuation π ^ r) := fun π u => by
    obtain ⟨v, d', rfl⟩ : ∃ v : σ → K, aux_sym_2744 k O v i₀ ∧ v i₀ = π := ⟨_, aux_sym_2698 π u, Function.update_self ..⟩
    obtain ⟨-, E, aux_sym_9634, e', -⟩ := AuxNs993.aux_sym_6199 aux_sym_7649 aux_sym_1508 f d' u
    obtain ⟨-, aux_sym_4387, -, -, aux_sym_6360, -⟩ := aux_sym_1466 k K f.fg σ O v i₀ d'
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [(aux_sym_9394 k K f.fg σ z D f O o).2.1 v i₀ _ _ _ d' u, Nat.add_sub_cancel_left]
    simp only [map_mul, map_pow, map_div₀]
    refine aux_sym_527 (O.valuation.pos_iff.2 u.1) (O.valuation.pos_iff.2 e0) (O.valuation.pos_iff.2 H0) (O.valuation.pos_iff.2 aux_sym_9461) (le_antisymm ?_ ?_) r t
    · have v0 : ∀ j, 0 < O.valuation (v j) := fun j => O.valuation.pos_iff.2 (d'.1.1.ne_zero j)
      have a := (O.valuation_le_one_iff _).2 (AuxNs993.aux_sym_139 (D := fun a => h a • D' a) v (fun b => (v b)⁻¹) fun a b => (O.valuation_le_one_iff _).1 (by
        rw [map_mul, map_inv₀, inv_mul_le_iff₀ (v0 b), mul_one]
        exact c1 a _))
      rw [show aux_sym_7980 (fun a => h a • D' a) v = (∏ i, h i) * aux_sym_7980 D' v from Matrix.det_mul_column h (Matrix.of fun a b => D' a (v b)), Finset.prod_inv_distrib, map_mul, map_inv₀,
        map_prod _ v, inv_mul_le_iff₀ (Finset.prod_pos fun j _ => v0 j), mul_one, map_mul, ← Finset.mul_prod_erase _ (fun j => O.valuation (v j)) (Finset.mem_univ i₀)] at a
      rw [ch D' f' v, map_mul, mul_assoc, mul_comm (O.valuation (aux_sym_7980 D' v))]
      exact mul_le_mul' le_rfl (a.trans (mul_le_of_le_one_right' (Finset.prod_le_one' fun j _ => (O.valuation_le_one_iff _).2 (aux_sym_4387 j))))
    · rw [e' h, map_mul, mul_assoc, ← map_mul _ (aux_sym_7980 E h), map_prod]
      exact mul_le_mul' le_rfl (aux_sym_6360 E aux_sym_9634 h).1
  generalize g * ((∏ i, h i) / aux_sym_7980 D h) ^ m / e = G at key ⊢
  refine ⟨c1, fun a => ?_, fun ⟨a, b⟩ π u => (key π u).2 ?_⟩
  · have b := (key ϖ un).1 (a ϖ un)
    have c := (O.valuation_le_one_iff _).1 (b.trans (pow_le_one' un.2.1.le _))
    exact ⟨c, fun n => (pow_le_pow_iff_right_of_lt_one₀ (O.valuation.pos_iff.2 un.1) un.2.1).1 ((aux_sym_2231 ϖ un G c n).ge.trans b)⟩
  · by_cases n : G = 0
    · rw [n, map_zero]
      exact zero_le
    · exact (aux_sym_2231 π u G a n).trans_le (pow_le_pow_right_of_le_one' u.2.1.le (b n))

theorem aux_le_lem_2129 (m μ : ℕ) : m ⌈/⌉ μ ≤ m := by
  rcases μ.eq_zero_or_pos with rfl | h
  · simp
  · exact (ceilDiv_le_iff_le_smul h).2 (Nat.le_mul_of_pos_left m h)
end AuxNs2186.AuxNs490.P
