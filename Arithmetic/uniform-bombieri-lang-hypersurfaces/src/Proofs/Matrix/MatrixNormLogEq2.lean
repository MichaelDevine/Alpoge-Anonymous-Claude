module

public import Proofs.Matrix.MatrixDetLogEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs5324
open aux_sym_279 AuxStruct26.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem eq_of_matrix_lem_752 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) : matrixLogFinsetDef (fromRows g g') = matrixLogFinsetDef g + matrixLogFinsetDef g' :=
  Fintype.sum_sum_type _

theorem card_le_of_matrix_lem_2 {g : Matrix κ ι ℤ} {n : ℕ} (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    matrixLogFinsetDef g ≤ Fintype.card κ * Real.log (1 + n) := by
  rw [matrixLogFinsetDef, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  obtain ⟨s, hs, mem⟩ := h k
  have : (Finset.univ.filter fun i => g k i ≠ 0).card ≤ n :=
    (Finset.card_le_card fun i hi => mem i (Finset.mem_filter.1 hi).2).trans hs
  exact add_le_add_right (Nat.cast_le.2 this) 1

theorem log_le_lem_270 {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ aux_sym_9945 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [aux_sym_9945]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) (by positivity)

theorem log_le_lem_75 (m : ℕ) : m * Real.log 2 ≤ aux_sym_9945 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [aux_sym_9945]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact log_le_lem_270 two_pos     (by linarith)

theorem log_le_of_matrix_lem_7 {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (aux_sym_109 g) ≤ Real.log q := by
  rcases (aux_sym_109 g).eq_zero_or_pos with h₀ | h₀
  · rw [h₀, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h₀) (Nat.cast_le.2 (Finset.sup_le fun p _ => h p.1 p.2))

variable {A : aux_sym_279} (d : AuxNs273 A) {S S' : A.M.Sub ι}

theorem log_le_of_matrix_lem_4 [DecidableEq ι] (hS : A.AuxNs457 S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0)
    (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.aux_sym_10069 S g ≤ aux_sym_3844.aux_sym_6360 S * Real.log q + matrixLogFinsetDef g := by
  have inj : Function.Injective g.mulVec := fun x y h => by
    have := congrArg s.mulVec h
    simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ hc this
  have hs' : ((c : ℚ)⁻¹ • aux_sym_9362 ℚ s) * aux_sym_9362 ℚ g = 1 := by
    rw [Matrix.smul_mul, ← eq_of_matrix_lem_2, hs, eq_of_matrix_lem_299, matrix_eq_lem_6, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc),
      one_smul]
  have := d.aux_sym_4418 g S hS inj
  have := mul_le_mul_of_nonneg_left (log_le_of_matrix_lem_7 hq) (aux_sym_3844.aux_le_lem_9167 S)
  rw [AuxNs273.aux_sym_10069, aux_decl_255, eq_of_matrix_lem_11 hs', inf_bot_eq, aux_lem_32774]
  linarith

theorem log_card_le_lem_125 {X : A.M.Sub (ι ⊕ κ)} (hX : A.AuxNs457 X) :
    d.aux_sym_10069 X (aux_sym_2340 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  have := d.cut X hX
  rw [AuxNs273.aux_sym_10069, aux_eq_lem_6760, d.aux_sym_6126 _ _ aux_sym_9692 (of_matrix_lem_107 _ hX), aux_lem_32774]
  linarith

theorem log_eq_lem_90 (hS : A.AuxNs457 S) {q : ℤ} (hq : q ≠ 0) :
    d.aux_sym_10069 S (q • aux_sym_8832 κ ι) = aux_sym_3844.aux_sym_6360 S * Real.log |(q : ℝ)| := by
  classical
  have split : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * aux_sym_8832 κ ι = 1 := by
    ext i j
    simp [mul_apply, aux_sym_8832, one_apply]
  rw [aux_eq_lem_12039 d hS hq, eq_of_matrix_lem_818 d split, aux_eq_lem_961, d.aux_sym_6126 _ _ aux_sym_9692 hS, aux_lem_32774, aux_sym_3844.aux_eq_lem_431, aux_sym_3844.aux_eq_zero_lem_1398]
  ring

theorem aux_le_lem_2273 (hS : A.AuxNs457 S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0) (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.aux_sym_10069 S t ≤ aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * Real.log q + 2 * aux_sym_9945 (Fintype.card ι + Fintype.card κ) := by
  classical
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  let g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1)
  have proj : aux_sym_2340 κ ι * g = t := by
    ext k i
    simp [g, mul_apply, aux_sym_2340]
  have left : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have norm : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · exact ht k i
    · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
      rw [one_apply]
      split_ifs <;> simp
  have h_step_16067 : aux_decl_255 t S ≤ aux_sym_254 (aux_sym_9362 ℚ g - aux_sym_9362 ℚ ((q : ℤ) • aux_sym_8832 κ ι)) ⊥ := fun x hx => by
    rw [iff_of_matrix_lem, aux_sym_334, eq_of_matrix_lem_242, sub_eq_zero, eq_of_matrix_lem_553, aux_sym_7577, aux_sym_334.1 (iff_of_matrix_lem.1 hx.2),
      eq_of_matrix_lem_299, eq_of_matrix_lem_299, aux_eq_lem_12521, aux_eq_lem_12521, matrix_eq_lem_6, aux_sym_324, aux_eq_lem_13923]
    ext (k | i) <;> simp
  have hmul := eq_of_matrix_lem_767 d hS (aux_sym_2340 κ ι) g
  rw [proj, aux_eq_lem_13753 d h_step_16067, log_eq_lem_90 d (of_matrix_lem_368 t hS) hq', Int.cast_natCast, Nat.abs_cast] at hmul
  have h_step_5657 := log_le_of_matrix_lem_4 d hS hq' left norm
  have h_step_26491 := log_card_le_lem_125 d (of_matrix_lem_316 (aux_sym_9362 ℚ g) hS)
  have hrows := card_le_of_matrix_lem_2 (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := log_le_lem_270 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := log_le_lem_75 (Fintype.card (κ ⊕ ι))
  rw [aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S, add_mul] at h_step_5657
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

theorem aux_lem_171 [DecidableEq ι] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') :
    d.deg S + d.deg S' + A.aux_sym_358 (fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  have hX := aux_lem_33532 hS hS'
  let g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have split : fromBlocks 1 (-1) 0 1 * g = 1 := by simp [g, fromBlocks_multiply]
  have proj : aux_sym_2340 ι ι * g = fromCols 1 1 := by
    ext k (i | i) <;> simp [g, mul_apply, aux_sym_2340]
  have cast : aux_sym_9362 ℚ g = fromBlocks 1 1 0 1 := by
    ext (k | k) (i | i) <;> simp [g, one_apply]
  have h_step_43446 : aux_sym_8652 (aux_sym_4418 g (aux_decl_764 S S')) = S ⊔ S' := by
    rw [aux_sym_8652, ← aux_sym_4418, ← aux_eq_lem_5628, proj, aux_sym_4418, eq_of_matrix_lem_423, matrix_eq_lem_6, matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78]
  have aux_sym_10493 : flat (aux_sym_4418 g (aux_decl_764 S S')) = S ⊓ S' := aux_eq_lem_16641 fun y => by
    simp only [iff_of_matrix_lem, aux_sym_206, aux_iff_lem_49, aux_iff_lem_1132, aux_eq_lem_13923, cast, aux_sym_5362, aux_sym_324, aux_sym_2933, zero_add]
    constructor
    · rintro ⟨x, ⟨h, h'⟩, e⟩
      have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
      exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
      ext (i | i) <;> simp
  have norm : ∀ k i, (g k i).natAbs ≤ 1 := by
    rintro (k | k) (i | i) <;> by_cases h : k = i <;> simp [g, h]
  have hrows : matrixLogFinsetDef g ≤ Fintype.card ι * Real.log (1 + (2 : ℕ)) + Fintype.card ι * Real.log (1 + (1 : ℕ)) := by
    refine (eq_of_matrix_lem_752 (fromCols 1 1) (fromCols 0 1)).trans_le (add_le_add (card_le_of_matrix_lem_2 fun k => ?_)
      (card_le_of_matrix_lem_2 fun k => ?_))
    · refine ⟨{.inl k, .inr k}, Finset.card_le_two, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
    · refine ⟨{.inr k}, (Finset.card_singleton _).le, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
  have h_step_13495 := aux_lem_18931 d hX (aux_sym_2340 ι ι) g
  rw [proj, eq_zero_of_matrix_lem_31 split, eq_zero_of_matrix_lem_31 split] at h_step_13495
  have h_step_5657 := log_le_of_matrix_lem_4 d hX one_ne_zero (split.trans (one_smul _ _).symm) norm
  rw [eq_of_matrix_lem_818 d split, d.aux_sym_6126 _ _ hS hS', Nat.cast_one, Real.log_one] at h_step_5657
  have h_step_26491 := d.cut _ (of_matrix_lem_316 (aux_sym_9362 ℚ g) hX)
  rw [h_step_43446, aux_sym_10493, Fintype.card_sum] at h_step_26491
  have aux_sym_3425 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have aux_sym_5382 := Real.log_two_lt_d9
  have card : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [Nat.cast_one, one_add_one_eq_two] at hrows
  push_cast at h_step_26491
  nlinarith

end AuxNs5324
end aux_sym_4249
