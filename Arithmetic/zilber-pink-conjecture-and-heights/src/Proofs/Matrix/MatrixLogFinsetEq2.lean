module
public import Proofs.Matrix.MatrixDetLogEq5

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs5324
open aux_sym_279 AuxStruct26.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem eq_of_matrix_lem_752 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    matrixLogFinsetDef (fromRows g g') = matrixLogFinsetDef g + matrixLogFinsetDef g' := by
  rw [matrixLogFinsetDef, Fintype.sum_sum_type]
  rfl

theorem card_le_of_matrix_lem_2 {g : Matrix κ ι ℤ} {n : ℕ}
    (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    matrixLogFinsetDef g ≤ Fintype.card κ * Real.log (1 + n) := by
  unfold matrixLogFinsetDef
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (1 + n)) fun k _ => ?_).trans (by simp)
  obtain ⟨s, hs, hk⟩ := h k
  gcongr
  exact (Finset.card_le_card fun i hi => hk i (by simpa using hi)).trans hs

theorem log_le_lem_270 {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ aux_sym_9945 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [aux_sym_9945]
  · unfold aux_sym_9945
    gcongr
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]

theorem log_le_lem_75 (m : ℕ) : m * Real.log 2 ≤ aux_sym_9945 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [aux_sym_9945]
  · exact log_le_lem_270 two_pos (by norm_cast; omega)

theorem log_le_of_matrix_lem_7 {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (aux_sym_109 g) ≤ Real.log q := by
  rcases (aux_sym_109 g).eq_zero_or_pos with h0 | h0
  · simp [h0, Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast h0) (mod_cast Finset.sup_le fun p _ => h p.1 p.2)

variable {A : aux_sym_279} (d : AuxNs273 A) {S S' : A.M.Sub ι}

theorem log_le_of_matrix_lem_4 [DecidableEq ι] (hS : A.AuxNs457 S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ}
    (hc : c ≠ 0) (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.aux_sym_10069 S g ≤ aux_sym_3844.aux_sym_6360 S * Real.log q + matrixLogFinsetDef g := by
  have hinj : Function.Injective g.mulVec := fun v w hvw => by
    simpa [mulVec_mulVec, hs, hc, funext_iff] using congrArg (s *ᵥ ·) hvw
  have aux_sym_5181 : aux_decl_255 g S = ⊥ := by
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    rw [← of_matrix_lem_255 s g S, hs, aux_lem_578 hc' (t := 1) (by rw [AuxNs5324.eq_of_matrix_lem_299, AuxNs5324.matrix_eq_lem_6]) S,
      AuxStruct26.Sub.aux_lem_27450, inf_bot_eq]
    exact bot_inf_eq _
  unfold AuxNs273.aux_sym_10069
  rw [aux_sym_5181, aux_lem_32774]
  linarith [d.aux_sym_4418 g S hS hinj, mul_le_mul_of_nonneg_left (log_le_of_matrix_lem_7 hq) (aux_sym_3844.aux_le_lem_9167 S)]

theorem log_card_le_lem_125 {X : A.M.Sub (ι ⊕ κ)} (hX : A.AuxNs457 X) :
    d.aux_sym_10069 X (aux_sym_2340 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  unfold AuxNs273.aux_sym_10069
  rw [aux_eq_lem_6760, d.aux_sym_6126 _ _ (AuxStruct26.AuxNs457.bot ι) (of_matrix_lem_107 _ hX), aux_lem_32774, zero_add]
  linarith [d.cut X hX]

theorem log_eq_lem_90 (hS : A.AuxNs457 S) {q : ℤ} (hq : q ≠ 0) :
    d.aux_sym_10069 S (q • aux_sym_8832 κ ι) = aux_sym_3844.aux_sym_6360 S * Real.log |(q : ℝ)| := by
  classical
  have hsplit : (aux_sym_8832 κ ι)ᵀ * aux_sym_8832 κ ι = 1 := by
    ext i j
    simp [aux_sym_8832, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  rw [aux_eq_lem_12039 d hS hq, eq_of_matrix_lem_818 d hsplit, aux_eq_lem_961, d.aux_sym_6126 _ _ (AuxStruct26.AuxNs457.bot κ) hS, aux_lem_32774]
  simp [aux_decl_764, aux_sym_3844.aux_eq_lem_431, aux_sym_3844.aux_eq_zero_lem_1398]

theorem aux_le_lem_2273 (hS : A.AuxNs457 S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0)
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.aux_sym_10069 S t ≤ aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * Real.log q + 2 * aux_sym_9945 (Fintype.card ι + Fintype.card κ) := by
  classical
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t (diagonal fun _ => (q : ℤ))
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hs : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [g, fromCols_mul_fromRows, h]
  have hg : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · simpa [g] using ht k i
    · by_cases h : k = i <;> simp [g, h]
  have hmul := eq_of_matrix_lem_767 d hS (aux_sym_2340 κ ι) g
  rw [show aux_sym_2340 κ ι * g = t by ext k i; simp [g, aux_sym_2340, Matrix.mul_apply]] at hmul
  have aux_sym_5181 : d.aux_sym_10069 (aux_decl_255 t S) g = aux_sym_3844.aux_sym_6360 (aux_decl_255 t S) * Real.log q := by
    rw [aux_eq_lem_13753 d (t' := (q : ℤ) • aux_sym_8832 κ ι), log_eq_lem_90 d (of_matrix_lem_368 t hS) hq']
    · simp
    · intro x hx
      have h0 := congrFun (AuxStruct26.Sub.aux_sym_334.1 (AuxStruct26.Sub.aux_iff_lem_49.1 hx).2)
      refine AuxStruct26.Sub.iff_of_matrix_lem.2 (AuxStruct26.Sub.aux_sym_334.2 (funext ?_))
      rintro (k | i) <;> simp_all [g, aux_sym_9294, aux_sym_8832, Matrix.diagonal_apply]
  have hlg := congrArg (· * Real.log q) (aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S)
  have hrows := card_le_of_matrix_lem_2 (g := g) fun _ =>
    ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have aux_sym_3543 := log_card_le_lem_125 d (of_matrix_lem_316 (aux_sym_9362 ℚ g) hS)
  rw [Fintype.card_sum, Nat.add_comm (Fintype.card κ)] at hrows aux_sym_3543
  linarith [log_le_of_matrix_lem_4 d hS hq' hs hg, log_le_lem_75 (Fintype.card ι + Fintype.card κ),
    log_le_lem_270 (m := Fintype.card ι + Fintype.card κ) (x := 1 + Fintype.card ι)
      (by positivity) (by norm_cast; omega)]

theorem aux_lem_171 [DecidableEq ι] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') :
    d.deg S + d.deg S' + A.aux_sym_358 (fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  set u : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have hX : A.AuxNs457 (aux_decl_764 S S') := AuxStruct26.AuxNs457.aux_sym_6126 hS hS'
  set s : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 (-1) 0 1
  have aux_sym_10045 : s * u = 1 := by
    simp [s, u, fromBlocks_multiply, ← fromBlocks_one]
  have hinj : Function.Injective u.mulVec := fun v w h => by
    simpa [mulVec_mulVec, aux_sym_10045] using congrArg (s *ᵥ ·) h
  have hpu : aux_sym_2340 ι ι * u = fromCols 1 1 := by
    ext i (j | j) <;> simp [u, aux_sym_2340, Matrix.mul_apply]
  have h_step_5657 := d.aux_sym_4418 u _ hX hinj
  rw [eq_zero_of_matrix_lem_31 aux_sym_10045, d.aux_sym_6126 _ _ hS hS'] at h_step_5657
  have hsup := mul_le_mul_of_nonneg_left (log_le_of_matrix_lem_7 (g := u) (q := 1) fun k i => by
    rcases k with k | k <;> rcases i with i | i <;> by_cases h : k = i <;>
      simp [u, h]) (aux_sym_3844.aux_le_lem_9167 (aux_decl_764 S S'))
  have hrows := card_le_of_matrix_lem_2 (g := u) (n := 2) fun k =>
    ⟨{.inl (Sum.elim id id k), .inr (Sum.elim id id k)}, Finset.card_le_two, by
      rintro (i | i) h <;> rcases k with k | k <;> by_cases hki : k = i <;> simp_all [u]⟩
  have h_step_26491 := d.cut _ (of_matrix_lem_316 (aux_sym_9362 ℚ u) hX)
  have h_step_13495 := aux_lem_18931 d hX (aux_sym_2340 ι ι) u
  rw [hpu, eq_zero_of_matrix_lem_31 aux_sym_10045, eq_zero_of_matrix_lem_31 aux_sym_10045, add_zero, add_zero] at h_step_13495
  have h_step_43446 : aux_sym_8652 (aux_sym_4418 u (aux_decl_764 S S')) = S ⊔ S' := by
    unfold aux_sym_8652 aux_sym_4418 aux_decl_764
    rw [AuxStruct26.Sub.aux_eq_lem_195, ← AuxNs5324.eq_of_matrix_lem_2, hpu, AuxNs5324.eq_of_matrix_lem_423, AuxNs5324.matrix_eq_lem_6, AuxStruct26.Sub.matrix_eq_lem_72,
      AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78]
  have hact : ∀ x, aux_sym_47 A.M.W (aux_sym_9362 ℚ u) x = Sum.elim (fun i => x (.inl i) + x (.inr i))
      fun i => x (.inr i) := fun x => by
    funext j
    rcases j with i | i <;> simp [u, aux_sym_9294, Fintype.sum_sum_type, Matrix.one_apply]
  have aux_sym_10493 : flat (aux_sym_4418 u (aux_decl_764 S S')) = S ⊓ S' := by
    refine AuxStruct26.Sub.aux_eq_lem_16641 fun y => ?_
    simp only [flat, aux_sym_4418, aux_decl_764, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.aux_iff_lem_1132,
      aux_eq_lem_13923, hact]
    constructor
    · rintro ⟨x, ⟨ha, hb⟩, e⟩
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => by simpa using congrFun e (.inr i)
      have ha' : (fun i => x (.inl i)) = -fun i => x (.inr i) := funext fun i => by
        simpa [add_eq_zero_iff_eq_neg] using congrFun e (.inl i)
      rw [ha'] at ha
      exact ⟨by simpa using S.1.neg_mem ha, hb⟩
    · rintro ⟨ha, hb⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem ha, hb⟩, ?_⟩
      funext j
      rcases j with i | i <;> simp
  norm_num [Fintype.card_sum, h_step_43446, aux_sym_10493] at hrows h_step_26491 hsup
  have aux_sym_10106 : Real.log 2 + Real.log 3 ≤ 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num),
      ← one_add_one_eq_two, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  linarith [mul_le_mul_of_nonneg_left aux_sym_10106 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

end AuxNs5324
end aux_sym_4249
