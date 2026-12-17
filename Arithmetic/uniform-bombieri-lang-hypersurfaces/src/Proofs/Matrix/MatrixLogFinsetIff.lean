module

public import Proofs.Measure.MeasureMatrixDetLe2
public import Proofs.General.AuxModule21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs3892
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem aux_iff_lem_1709 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (aux_decl_290 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have h_step_55152 : ∀ z : ι → A.M.W, aux_sym_47 A.M.W (aux_sym_2775 ℚ e) z = fun k => z (e.symm k) := fun z =>
    eq_of_matrix_lem_220 e.symm _ (fun k => by simp [aux_sym_2775]) (fun k i h => by simp [aux_sym_2775, ← Equiv.eq_symm_apply, h]) z
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [h_step_55152] using hz
  · exact fun h => ⟨_, h, by simp [h_step_55152]⟩

theorem aux_iff_lem_857 {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (aux_sym_10033.aux_sym_3244 U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [aux_sym_10033.aux_sym_3244, ← Finset.inf_univ_eq_iInf]
  refine iff_of_finset_lem_65.trans (forall_congr' fun j => ?_)
  refine (forall_prop_of_true (Finset.mem_univ j)).trans (iff_of_matrix_lem.trans (iff_of_eq ?_))
  exact congrArg (· ∈ (U j).1) (eq_of_matrix_lem_220 (fun _ => j) _ (by simp) (fun _ i h => by simp [h]) x)

omit [Fintype ι] [Fintype ι'] in
theorem aux_eq_lem_9147 {W : Type} (x : ι ⊕ ι' → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := aux_decl_290 (Equiv.sumComm ι ι') X

theorem aux_eq_lem_4164 (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (aux_decl_764 S S') = aux_decl_764 S' S :=
  aux_eq_lem_16641 fun _ => by rw [aux_iff_lem_1709]; exact and_comm

theorem of_matrix_lem_177 (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t t') ⊥) = aux_decl_764 S' S ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t' t) ⊥ :=
  aux_eq_lem_16641 fun _ => by
    simp only [aux_iff_lem_1709, aux_iff_lem_49, aux_iff_lem_1132, iff_of_matrix_lem, aux_sym_573, Equiv.sumComm_apply, Sum.swap_inl,
      Sum.swap_inr]
    rw [add_comm, and_comm (a := _ ∈ S.1)]

theorem of_matrix_lem_83 {S : A.M.Sub ι} (hS : A.AuxNs457 S) (t : Matrix κ ι ℚ) : A.AuxNs457 (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) :=
  aux_lem_2807 hS (of_matrix_lem_107 t aux_sym_9692)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem of_matrix_lem_383 {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ} {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : matrixDef_16 a N) (hb : matrixDef_16 b N) (hc : matrixDef_16 c N) (he : matrixDef_16 e N) : matrixDef_16 (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]

omit [Fintype ι] [Fintype κ] in
theorem matrix_lem_92 : matrixDef_16 (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp

omit [Fintype ι] in
theorem aux_sym_11026 [DecidableEq ι] : matrixDef_16 (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [one_apply]; split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem of_matrix_lem_210 {g : Matrix κ ι ℚ} {N : ℝ} (hg : matrixDef_16 g N) (x : ℚ) : matrixDef_16 (x • g) (|(x : ℝ)| * N) :=
  fun k i => by
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)

omit [Fintype ι] [Fintype κ] in
theorem of_matrix_lem_367 {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : matrixDef_16 g N) (h : N ≤ N') : matrixDef_16 g N' :=
  fun k i => (hg k i).trans h

theorem le_of_matrix_lem_83 {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : matrixDef_16 g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ matrixDef_16 g x := by
  obtain ⟨q, hq₀, h_step_23624⟩ := exists_rat_btwn hN
  let s : Finset ℚ := insert q (Finset.univ.image fun p : κ × ι => |g p.1 p.2|)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.max' hs, ?_, ?_, fun k i => ?_⟩
  · exact (Rat.cast_pos.1 hq₀).trans_le (s.le_max' q (Finset.mem_insert_self _ _))
  · rcases Finset.mem_insert.1 (s.max'_mem hs) with h | h
    · rw [h]; exact h_step_23624.le
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      rw [← h, Rat.cast_abs]
      exact hg _ _
  · rw [← Rat.cast_abs, Rat.cast_le]
    exact s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(k, i), Finset.mem_univ _, rfl⟩))

theorem log_le_lem_525 (m : ℕ) : m * Real.log 2 ≤ aux_sym_9945 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [aux_sym_9945]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) (by positivity)

theorem card_le_of_matrix_lem_2 (g : Matrix ι ι ℤ) : matrixLogFinsetDef g ≤ aux_sym_9945 (Fintype.card ι) := by
  classical
  rw [matrixLogFinsetDef, aux_sym_9945, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  have h₁ : (1 : ℝ) ≤ (Finset.univ : Finset ι).card := by exact_mod_cast Finset.card_pos.2 ⟨k, Finset.mem_univ k⟩
  have h₂ : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_filter_le _ _
  linarith

theorem log_le_of_matrix_lem_8 {g : Matrix κ ι ℚ} (hg : matrixDef_16 g 1) :
    Real.log (aux_sym_109 (aux_sym_4669 g)) ≤ Real.log (matrixProdDef_7 g) := by
  have hd := lt_of_matrix_lem_8 g
  have le : aux_sym_109 (aux_sym_4669 g) ≤ matrixProdDef_7 g := Finset.sup_le fun p _ => by
    have e : ((aux_sym_4669 g p.1 p.2 : ℤ) : ℚ) = matrixProdDef_7 g * g p.1 p.2 := congrFun (congrFun (eq_of_matrix_lem_804 g) p.1) p.2
    have h : |g p.1 p.2| ≤ 1 := by exact_mod_cast hg p.1 p.2
    have : |((aux_sym_4669 g p.1 p.2 : ℤ) : ℚ)| ≤ matrixProdDef_7 g := by
      rw [e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  rcases (aux_sym_109 (aux_sym_4669 g)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le)

variable (d : AuxNs273 A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem card_le_of_matrix_lem_9 [DecidableEq ι] (hS : A.AuxNs457 S) {g s : Matrix ι ι ℚ} (hs : s * g = 1) (hg : matrixDef_16 g 1) :
    d.matrixLogDef_4 S g ≤ aux_sym_9945 (Fintype.card ι) := by
  have hd : (matrixProdDef_7 g : ℚ) ≠ 0 := by exact_mod_cast (lt_of_matrix_lem_8 g).ne'
  have hs' : ((matrixProdDef_7 g : ℚ)⁻¹ • s) * aux_sym_9362 ℚ (aux_sym_4669 g) = 1 := by
    rw [eq_of_matrix_lem_804, smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul, hs]
  have inj : Function.Injective (aux_sym_4669 g).mulVec := by
    intro x y h
    have cast : ∀ z : ι → ℤ, (aux_sym_9362 ℚ (aux_sym_4669 g)).mulVec (fun i => (z i : ℚ)) = fun k => ((aux_sym_4669 g).mulVec z k : ℚ) :=
      fun z => by ext k; simp [mulVec, dotProduct]
    have := congrArg (((matrixProdDef_7 g : ℚ)⁻¹ • s).mulVec) ((cast x).trans (h ▸ (cast y).symm))
    simp only [mulVec_mulVec, hs', one_mulVec] at this
    exact funext fun i => by exact_mod_cast congrFun this i
  have aux_sym_5181 : aux_decl_255 (aux_sym_4669 g) S = ⊥ := by rw [aux_decl_255, eq_of_matrix_lem_11 hs', inf_bot_eq]
  have hlg : aux_sym_3844.aux_sym_6360 (M := A.M) (S.map g) = aux_sym_3844.aux_sym_6360 S := by
    rw [aux_sym_3844.eq_of_matrix_lem_354 g S, eq_of_matrix_lem_11 hs, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]
  have := d.aux_sym_4418 (aux_sym_4669 g) S hS inj
  have := card_le_of_matrix_lem_2 (aux_sym_4669 g)
  have := mul_le_mul_of_nonneg_left (log_le_of_matrix_lem_8 hg) (aux_sym_3844.aux_le_lem_9167 S)
  rw [AuxNs273.matrixLogDef_4, AuxNs273.aux_sym_10069, aux_sym_5181, d.aux_lem_32774, hlg]
  linarith

theorem matrix_card_le_lem_11 [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.AuxNs457 X) :
    d.matrixLogDef_4 X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  have cast : aux_sym_9362 ℚ (aux_sym_2340 ι ι') = fromCols 1 0 := by
    ext i (j | j) <;> simp [aux_sym_2340, one_apply, eq_comm]
  have aux_sym_10493 : ∀ x : ι' → A.M.W, aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι ι')) x = Sum.elim (0 : ι → A.M.W) x := fun x => by
    classical
    ext (i | k) <;> simp [aux_sym_9294, aux_sym_8832]
  have aux_sym_5181 : aux_decl_255 (aux_sym_2340 ι ι') X = aux_decl_764 ⊥ (flat X) := aux_eq_lem_16641 fun x => by
    simp only [aux_decl_255, cast, aux_iff_lem_49, iff_of_matrix_lem, aux_iff_lem_1132, aux_sym_334, aux_sym_573, aux_sym_324, aux_sym_2933, add_zero, aux_sym_10493]
    rw [and_comm]
    refine and_congr_right fun h => ?_
    rw [← h, aux_eq_lem_9147]
  have := d.cut X hX
  have := log_le_lem_525 (Fintype.card (ι ⊕ ι'))
  rw [← cast, d.eq_of_matrix_lem_790 hX, AuxNs273.aux_sym_10069, aux_sym_5181, d.aux_sym_6126 _ _ aux_sym_9692 (of_matrix_lem_107 _ hX), d.aux_lem_32774,
    ← Fintype.card_sum]
  linarith

theorem eq_of_matrix_lem_596 {X : A.M.Sub (ι ⊕ ι')} (hX : A.AuxNs457 X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.matrixLogDef_4 (swap X) (fromCols t' t) = d.matrixLogDef_4 X (fromCols t t') := by
  rw [← d.eq_of_matrix_lem_158 (Equiv.sumComm ι ι') (Equiv.refl κ) hX]
  congr 1
  ext k (i | i) <;> rfl

theorem matrix_card_le_lem_6 [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.AuxNs457 X) :
    d.matrixLogDef_4 X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  rw [← eq_of_matrix_lem_596 d hX, add_comm]
  exact matrix_card_le_lem_11 d (of_matrix_lem_316 _ hX)

theorem matrix_eq_lem_217 [DecidableEq ι] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols t t') = d.matrixLogDef_4 S' t' -
      d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← eq_of_matrix_lem_596 d (aux_lem_33532 hS hS'), aux_eq_lem_4164, d.matrix_eq_lem_133 hS' hS t' t h, ← of_matrix_lem_177,
    eq_of_matrix_lem_596 d (of_matrix_lem_83 (aux_lem_33532 hS hS') _)]

theorem matrix_eq_zero_lem_3 [DecidableEq ι'] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  have zero : ∀ {μ : Type} [Fintype μ] {X : A.M.Sub μ}, A.AuxNs457 X → d.matrixLogDef_4 X (0 : Matrix Unit μ ℚ) = 0 :=
    fun hX => d.eq_zero_of_matrix_lem_27 hX (le_bot_iff.1 (iff_of_matrix_lem_2.2 (by rw [matrix_eq_lem]; exact le_top)))
  have := d.matrix_eq_lem_133 hS hS' (0 : Matrix Unit ι ℚ) 0
    ((iff_of_matrix_lem_2.2 (by rw [matrix_eq_lem]; exact le_top) : _ ≤ ⊥).trans bot_le)
  rw [fromCols_zero, zero (aux_lem_33532 hS hS'), zero hS, matrix_eq_lem, inf_top_eq] at this
  linarith

theorem matrix_eq_zero_lem_10 [DecidableEq ι] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← eq_of_matrix_lem_596 d (aux_lem_33532 hS hS'), aux_eq_lem_4164, matrix_eq_zero_lem_3 d hS' hS]

theorem eq_of_matrix_lem_558 [DecidableEq ι] (hS : A.AuxNs457 S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ AuxStruct26.Sub.aux_sym_254 (p * g) ⊥ ≤ AuxStruct26.Sub.aux_sym_254 (g - 1) ⊥) :
    d.matrixLogDef_4 S (p * g) = d.matrixLogDef_4 S g + d.matrixLogDef_4 (S.map g : A.M.Sub ι) p := by
  have hK := of_matrix_lem_83 hS (p * g)
  rw [← d.eq_of_matrix_lem_872 hS p g, d.eq_of_matrix_lem_690 hK h, d.matrix_eq_zero_lem_4 hK, add_zero]

theorem matrix_eq_lem_79 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t' : Matrix κ ι' ℚ) :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.matrixLogDef_4 S' t' := by
  classical
  have := d.eq_of_matrix_lem_872 (aux_lem_33532 hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have aux_sym_5181 : aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = aux_decl_764 S (S' ⊓ AuxStruct26.Sub.aux_sym_254 t' ⊥) :=
    aux_eq_lem_16641 fun x => by
      simp only [aux_iff_lem_49, iff_of_matrix_lem, aux_iff_lem_1132, aux_sym_573, aux_sym_2933, zero_add, and_assoc]
  have aux_sym_5060 : (aux_decl_764 S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78, sup_eq_right]
    exact iff_of_matrix_lem_2.2 (by rw [matrix_eq_lem]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, aux_sym_5181, aux_sym_5060, matrix_eq_zero_lem_3 d hS hS',
    matrix_eq_zero_lem_3 d hS (of_matrix_lem_83 hS' _), add_zero, zero_add] at this

theorem matrix_eq_lem_301 (hS : A.AuxNs457 S) (t : Matrix κ ι ℚ) :
    d.matrixLogDef_4 S (fromRows t (0 : Matrix κ' ι ℚ)) = d.matrixLogDef_4 S t := by
  classical
  have := d.eq_of_matrix_lem_872 hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have aux_sym_5060 : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = aux_decl_764 (S.map t) ⊥ := aux_eq_lem_16641 fun y => by
    simp only [aux_sym_206, aux_iff_lem_1132, aux_sym_334, aux_sym_7577, aux_sym_2933]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', aux_eq_lem_9147]⟩
  have aux_sym_6647 : d.matrixLogDef_4 (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.eq_zero_of_matrix_lem_27 (of_matrix_lem_83 hS t) <| le_bot_iff.1 <| iff_of_matrix_lem_2.2 fun x hx => by
      rw [iff_of_matrix_lem, aux_sym_334, aux_sym_7577, aux_sym_2933, aux_sym_334.1 (iff_of_matrix_lem.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, aux_sym_6647, aux_sym_5060,
    matrix_eq_zero_lem_10 d (of_matrix_lem_316 t hS) aux_sym_9692] at this
  linarith

end AuxNs3892
end aux_sym_4249
