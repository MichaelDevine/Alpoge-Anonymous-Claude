module

public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.General.AuxModule21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs3892
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

private theorem aux_eq_lem_9130 (e : ι ≃ κ) (y : ι → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_2775 ℚ e) y = fun k => y (e.symm k) := by
  funext k
  rw [aux_sym_9294, Finset.sum_eq_single (e.symm k)
    (fun i _ h => by simp [aux_sym_2775, Equiv.apply_eq_iff_eq_symm_apply, h]) (by simp)]
  simp [aux_sym_2775]

theorem aux_iff_lem_1709 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (aux_decl_290 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  refine AuxStruct26.Sub.aux_sym_206.trans ⟨?_, fun h => ⟨_, h, by rw [aux_eq_lem_9130]; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [aux_eq_lem_9130] using hy
theorem aux_iff_lem_857 {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (aux_sym_10033.aux_sym_3244 U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 :=
  aux_sym_10033.aux_iff_lem_857 U x
omit [Fintype ι] [Fintype ι'] in
theorem aux_eq_lem_9147 {W : Type} (x : ι ⊕ ι' → W) :
    Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | i) <;> rfl
abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := aux_decl_290 (Equiv.sumComm ι ι') X

theorem aux_eq_lem_4164 (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (aux_decl_764 S S') = aux_decl_764 S' S := by
  ext x
  simp only [swap, aux_iff_lem_1709, aux_iff_lem_1132]
  exact and_comm
theorem of_matrix_lem_177 (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t t') ⊥) =
      aux_decl_764 S' S ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t' t) ⊥ := by
  ext x
  simp only [swap, aux_iff_lem_1709, aux_eq_lem_33, Submodule.mem_inf, aux_iff_lem_1132, iff_of_matrix_lem, aux_eq_lem_65,
    Submodule.mem_bot, aux_sym_573]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃⟩ <;> exact ⟨⟨h₂, h₁⟩, by rwa [add_comm]⟩
theorem of_matrix_lem_83 {S : A.M.Sub ι} (hS : A.AuxNs457 S) (t : Matrix κ ι ℚ) :
    A.AuxNs457 (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) :=
  aux_lem_2807 hS (of_matrix_lem_107 t aux_sym_9692)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem of_matrix_lem_383 {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ}
    {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : matrixDef_16 a N) (hb : matrixDef_16 b N) (hc : matrixDef_16 c N) (he : matrixDef_16 e N) :
    matrixDef_16 (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]
omit [Fintype ι] [Fintype κ] in
theorem matrix_lem_92 : matrixDef_16 (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp
omit [Fintype ι] in
theorem aux_sym_11026 [DecidableEq ι] : matrixDef_16 (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [Matrix.one_apply]
  split_ifs <;> simp
omit [Fintype ι] [Fintype κ] in
theorem of_matrix_lem_210 {g : Matrix κ ι ℚ} {N : ℝ} (hg : matrixDef_16 g N) (x : ℚ) :
    matrixDef_16 (x • g) (|(x : ℝ)| * N) := fun k i => by
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)
omit [Fintype ι] [Fintype κ] in
theorem of_matrix_lem_367 {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : matrixDef_16 g N) (h : N ≤ N') : matrixDef_16 g N' :=
  fun k i => (hg k i).trans h
theorem le_of_matrix_lem_83 {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : matrixDef_16 g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ matrixDef_16 g x := by
  obtain ⟨q, hq, h_step_23624⟩ := exists_rat_btwn hN
  by_cases aux_sym_8036 : Nonempty (κ × ι)
  · obtain ⟨p, -, hp⟩ := Finset.univ.exists_max_image (fun p : κ × ι => |g p.1 p.2|)
      (Finset.univ_nonempty_iff.2 aux_sym_8036)
    refine ⟨max q |g p.1 p.2|, lt_max_of_lt_left (by exact_mod_cast hq), ?_, fun k i => ?_⟩
    · push_cast
      exact max_le h_step_23624.le (hg p.1 p.2)
    · push_cast
      exact le_max_of_le_right (by exact_mod_cast hp (k, i) (Finset.mem_univ _))
  · exact ⟨q, by exact_mod_cast hq, h_step_23624.le, fun k i => (aux_sym_8036 ⟨(k, i)⟩).elim⟩
theorem log_le_lem_525 (m : ℕ) : m * Real.log 2 ≤ aux_sym_9945 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [aux_sym_9945]
  unfold aux_sym_9945
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (by linarith)
theorem card_le_of_matrix_lem_2 (g : Matrix ι ι ℤ) : matrixLogFinsetDef g ≤ aux_sym_9945 (Fintype.card ι) := by
  unfold matrixLogFinsetDef aux_sym_9945
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (2 * Fintype.card ι)) fun k _ => ?_).trans
    (by rw [Finset.card_univ, nsmul_eq_mul])
  have h₁ : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  have h₂ : ∀ s : Finset ι, (1 + s.card : ℝ) ≤ 2 * Fintype.card ι := fun s => by
    have : (s.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast s.card_le_univ
    linarith
  exact Real.log_le_log (by positivity) (h₂ _)
theorem log_le_of_matrix_lem_8 {g : Matrix κ ι ℚ} (hg : matrixDef_16 g 1) :
    Real.log (aux_sym_109 (aux_sym_4669 g)) ≤ Real.log (matrixProdDef_7 g) := by
  have hle : aux_sym_109 (aux_sym_4669 g) ≤ matrixProdDef_7 g := Finset.sup_le fun p _ => by
    have e : ((aux_sym_4669 g p.1 p.2 : ℤ) : ℝ) = matrixProdDef_7 g * g p.1 p.2 := by
      exact_mod_cast congrFun (congrFun (eq_of_matrix_lem_804 g) p.1) p.2
    have : (((aux_sym_4669 g p.1 p.2).natAbs : ℕ) : ℝ) ≤ matrixProdDef_7 g := by
      rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hg _ _)
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (aux_sym_109 (aux_sym_4669 g)) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hle)
variable (d : AuxNs273 A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem card_le_of_matrix_lem_9 [DecidableEq ι] (hS : A.AuxNs457 S) {g s : Matrix ι ι ℚ} (hs : s * g = 1)
    (hg : matrixDef_16 g 1) :
    d.matrixLogDef_4 S g ≤ aux_sym_9945 (Fintype.card ι) := by
  have hc : (matrixProdDef_7 g : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (lt_of_matrix_lem_8 g).ne'
  have hu := eq_of_matrix_lem_804 g
  have hK : S ⊓ AuxStruct26.Sub.aux_sym_254 g ⊥ = ⊥ := eq_bot_iff.2 fun x hx => by
    have h := congrArg (aux_sym_47 A.M.W s) ((Submodule.mem_bot ℚ).1 (iff_of_matrix_lem.1 hx.2))
    rw [aux_sym_2966, hs, aux_sym_324, map_zero] at h
    exact (Submodule.mem_bot ℚ).2 h
  have hinj : Function.Injective (aux_sym_4669 g).mulVec := fun v w hvw => by
    have h₀ : (aux_sym_4669 g).mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have h₁ : aux_sym_9362 ℚ (aux_sym_4669 g) *ᵥ (Int.cast ∘ (v - w)) = 0 := funext fun k => by
      have := RingHom.map_mulVec (Int.castRingHom ℚ) (aux_sym_4669 g) (v - w) k
      rw [h₀, Pi.zero_apply, map_zero] at this
      exact this.symm
    rw [hu, Matrix.smul_mulVec, smul_eq_zero_iff_right hc] at h₁
    have h₂ := congrArg (s *ᵥ ·) h₁
    simp only [Matrix.mulVec_mulVec, hs, Matrix.one_mulVec, Matrix.mulVec_zero] at h₂
    funext i
    simpa [sub_eq_zero] using congrFun h₂ i
  have h_step_5657 := d.aux_sym_4418 (aux_sym_4669 g) S hS hinj
  have hlg := aux_sym_3844.eq_of_matrix_lem_354 g S
  rw [hK, aux_sym_3844.aux_eq_zero_lem_1398, add_zero] at hlg
  have aux_sym_5417 := mul_le_mul_of_nonneg_left (log_le_of_matrix_lem_8 hg) (aux_sym_3844.aux_le_lem_9167 S)
  have hrows := card_le_of_matrix_lem_2 (aux_sym_4669 g)
  rw [AuxNs273.matrixLogDef_4, AuxNs273.aux_sym_10069, aux_sym_279.aux_decl_255, aux_sym_279.aux_sym_4418, hu, eq_of_matrix_lem_911 hc.isUnit, hK,
    d.aux_lem_32774, eq_of_matrix_lem_555 hc.isUnit, ← hlg]
  rw [aux_sym_279.aux_sym_4418, hu, eq_of_matrix_lem_555 hc.isUnit] at h_step_5657
  linarith
private theorem aux_eq_lem_14374 [DecidableEq ι] :
    aux_sym_9362 ℚ (aux_sym_2340 ι ι') = fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ) := by
  ext i (j | j)
  · by_cases h : i = j
    · subst h
      simp [aux_sym_2340]
    · simp [aux_sym_2340, Matrix.one_apply, h, Ne.symm h]
  · simp [aux_sym_2340]
private theorem aux_eq_lem_13923 (y : ι' → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι ι')) y = Sum.elim (0 : ι → A.M.W) y := by
  funext j
  rcases j with i | k
  · simp [aux_sym_9294, aux_sym_8832]
  · rw [aux_sym_9294, Finset.sum_eq_single k (fun k' _ h => by simp [aux_sym_8832, Ne.symm h]) (by simp)]
    simp [aux_sym_8832]
theorem matrix_card_le_lem_11 [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.AuxNs457 X) :
    d.matrixLogDef_4 X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤
      aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  have hk : aux_sym_279.aux_decl_255 (aux_sym_2340 ι ι') X = aux_decl_764 ⊥ (aux_sym_279.flat X) := by
    ext x
    simp only [aux_sym_279.aux_decl_255, aux_sym_279.flat, aux_eq_lem_14374, aux_eq_lem_33, Submodule.mem_inf, iff_of_matrix_lem, aux_iff_lem_1132,
      aux_eq_lem_65, Submodule.mem_bot, aux_sym_573, aux_sym_324, aux_sym_2933, add_zero, aux_eq_lem_13923]
    constructor
    · rintro ⟨hx, h₀⟩
      exact ⟨h₀, by rwa [← h₀, aux_eq_lem_9147]⟩
    · rintro ⟨h₀, hx⟩
      rw [← h₀, aux_eq_lem_9147] at hx
      exact ⟨hx, h₀⟩
  have h_step_26491 := d.cut X hX
  have h₂ := log_le_lem_525 (Fintype.card (ι ⊕ ι'))
  rw [Fintype.card_sum] at h_step_26491 h₂
  rw [← aux_eq_lem_14374, d.eq_of_matrix_lem_790 hX, AuxNs273.aux_sym_10069, hk, d.aux_sym_6126 _ _ aux_sym_9692 (of_matrix_lem_107 _ hX),
    d.aux_lem_32774]
  have hs : aux_sym_279.aux_sym_4418 (aux_sym_2340 ι ι') X = aux_sym_279.aux_sym_8652 X := rfl
  rw [hs]
  push_cast at h_step_26491 h₂
  linarith
theorem eq_of_matrix_lem_596 {X : A.M.Sub (ι ⊕ ι')} (hX : A.AuxNs457 X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.matrixLogDef_4 (swap X) (fromCols t' t) = d.matrixLogDef_4 X (fromCols t t') := by
  have h : (fromCols t t').submatrix (Equiv.refl κ).symm (Equiv.sumComm ι ι').symm =
      fromCols t' t := by
    ext k (j | j) <;> rfl
  rw [← h]
  exact d.eq_of_matrix_lem_158 _ _ hX _
theorem matrix_card_le_lem_6 [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.AuxNs457 X) :
    d.matrixLogDef_4 X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤
      aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  rw [← eq_of_matrix_lem_596 d hX, Nat.add_comm]
  exact matrix_card_le_lem_11 d (of_matrix_lem_316 _ hX)

theorem matrix_eq_lem_217 [DecidableEq ι] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols t t') = d.matrixLogDef_4 S' t' -
      d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t t') ⊥)
        (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← eq_of_matrix_lem_596 d (aux_lem_33532 hS hS'), aux_eq_lem_4164, d.matrix_eq_lem_133 hS' hS t' t h, ← of_matrix_lem_177,
    eq_of_matrix_lem_596 d (of_matrix_lem_83 (aux_lem_33532 hS hS') _)]
private theorem matrix_eq_lem_145 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t' : Matrix κ ι' ℚ) :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.matrixLogDef_4 S' t' := by
  have h := d.matrix_eq_lem_246 hS hS' (0 : Matrix Empty ι ℚ) t'
  rw [d.eq_zero_of_matrix_lem_27 hS (matrix_eq_lem_244 S), zero_add] at h
  rw [← h]
  refine Eq.trans ?_ (d.eq_of_matrix_lem_158 (Equiv.refl _) (Equiv.emptySum Empty κ) (aux_lem_33532 hS hS') _)
  congr 1
  · ext x
    rw [aux_iff_lem_1709]
    rfl
theorem matrix_eq_zero_lem_3 [DecidableEq ι'] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  rw [matrix_eq_lem_145 d hS hS', d.matrix_eq_zero_lem_4 hS']
theorem matrix_eq_zero_lem_10 [DecidableEq ι] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← eq_of_matrix_lem_596 d (aux_lem_33532 hS hS'), aux_eq_lem_4164, matrix_eq_lem_145 d hS' hS, d.matrix_eq_zero_lem_4 hS]
theorem eq_of_matrix_lem_558 [DecidableEq ι] (hS : A.AuxNs457 S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ AuxStruct26.Sub.aux_sym_254 (p * g) ⊥ ≤ AuxStruct26.Sub.aux_sym_254 (g - 1) ⊥) :
    d.matrixLogDef_4 S (p * g) = d.matrixLogDef_4 S g + d.matrixLogDef_4 (S.map g : A.M.Sub ι) p := by
  have hK := of_matrix_lem_83 hS (p * g)
  have := d.eq_of_matrix_lem_872 hS p g
  rwa [d.eq_of_matrix_lem_690 hK h, d.matrix_eq_zero_lem_4 hK, add_zero] at this
theorem matrix_eq_lem_79 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t' : Matrix κ ι' ℚ) :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.matrixLogDef_4 S' t' :=
  matrix_eq_lem_145 d hS hS' t'
theorem matrix_eq_lem_301 (hS : A.AuxNs457 S) (t : Matrix κ ι ℚ) :
    d.matrixLogDef_4 S (fromRows t (0 : Matrix κ' ι ℚ)) = d.matrixLogDef_4 S t := by
  have h := d.matrix_eq_lem_246 hS (aux_sym_9692 (ι := Empty)) t (0 : Matrix κ' Empty ℚ)
  rw [d.eq_zero_of_matrix_lem_27 aux_sym_9692 (eq_of_matrix_lem_14 _), add_zero] at h
  rw [← h, ← d.eq_of_matrix_lem_158 (Equiv.sumEmpty ι Empty).symm (Equiv.refl _) hS]
  congr 1
  · ext x
    have h₀ : (fun k : Empty => x (.inr k)) ∈ (⊥ : A.M.Sub Empty).1 :=
      (Submodule.mem_bot ℚ).2 (funext fun k => k.elim)
    rw [aux_iff_lem_1709, aux_iff_lem_1132]
    exact (and_iff_left h₀).symm
  · ext (k | k) (j | j) <;> first | exact j.elim | simp
end AuxNs3892
end aux_sym_4249
