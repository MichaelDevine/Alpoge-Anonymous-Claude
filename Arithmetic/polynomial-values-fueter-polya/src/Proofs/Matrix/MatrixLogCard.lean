module

public import Proofs.Matrix.MatrixLogFinsetIff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs3892
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} (d : AuxNs273 A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev aux_sym_4519 {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev aux_decl_431 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

theorem of_matrix_lem_285 [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ AuxStruct26.Sub.aux_sym_254 (t' - t * g) ⊥) :
    (aux_decl_764 (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) S').map (aux_sym_4519 (-g)) = aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t t') ⊥ := by
  have e : ∀ b ∈ S'.1, aux_sym_47 A.M.W t' b = aux_sym_47 A.M.W t (aux_sym_47 A.M.W g b) := fun b hb => by
    have := aux_sym_334.1 (iff_of_matrix_lem.1 (h₂ hb))
    rwa [eq_of_matrix_lem_242, aux_sym_10662, sub_eq_zero] at this
  refine aux_eq_lem_16641 fun y => ?_
  simp only [aux_sym_206, aux_iff_lem_49, iff_of_matrix_lem, aux_iff_lem_1132, aux_sym_334, aux_sym_5362, aux_sym_573, aux_sym_324, aux_sym_2933,
    aux_sym_7709, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨ha, hK⟩, hb⟩, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨⟨S.1.add_mem ha (S.1.neg_mem (h₁ ⟨_, hb, rfl⟩)), hb⟩, ?_⟩
    change aux_sym_47 A.M.W t (_ + -_) + _ = 0
    rw [map_add, map_neg, hK, e _ hb, zero_add, neg_add_cancel]
  · rintro ⟨⟨ha, hb⟩, hK⟩
    refine ⟨Sum.elim ((fun i => y (.inl i)) + aux_sym_47 A.M.W g fun k => y (.inr k)) fun k => y (.inr k),
      ⟨⟨S.1.add_mem ha (h₁ ⟨_, hb, rfl⟩), ?_⟩, hb⟩, ?_⟩
    · change aux_sym_47 A.M.W t (_ + _) = 0
      rw [map_add, ← e _ hb, hK]
    · ext (i | k) <;> simp

theorem aux_lem_28698 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (hg : matrixDef_16 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ AuxStruct26.Sub.aux_sym_254 (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.matrixLogDef_4 S' t' ≤ d.matrixLogDef_4 S t + 2 * aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := aux_lem_33532 (of_matrix_lem_83 hS t) hS'
  have plus := d.matrix_eq_lem_133 hS hS' t t' h₃.le
  have h_step_12929 := matrix_eq_lem_217 d hS hS' t t' h₃.ge
  have cut := matrix_card_le_lem_11 d (of_matrix_lem_83 (aux_lem_33532 hS hS') (fromCols t t'))
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * aux_sym_4519 (-g) = fromCols 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have mul := eq_of_matrix_lem_558 d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := aux_sym_4519 (-g)) fun x hx => by
    have h₀ := aux_sym_334.1 (iff_of_matrix_lem.1 hx.2)
    rw [snd, aux_sym_573, aux_sym_2933, aux_sym_324, zero_add] at h₀
    rw [iff_of_matrix_lem, aux_sym_334, eq_of_matrix_lem_242, aux_sym_324, aux_sym_5362, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have aux_sym_4418 := card_le_of_matrix_lem_9 d hK (g := aux_sym_4519 (-g)) (s := aux_sym_4519 g)
    (by simp [fromBlocks_multiply])
    (of_matrix_lem_383 aux_sym_11026 (fun k i => by simpa using hg k i) matrix_lem_92 aux_sym_11026)
  rw [snd, matrix_eq_zero_lem_3 d (of_matrix_lem_83 hS t) hS', of_matrix_lem_285 h₁ h₂] at mul
  rw [Fintype.card_sum] at aux_sym_4418
  linarith

theorem aux_sym_176 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : matrixDef_16 g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ AuxStruct26.Sub.aux_sym_254 (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.matrixLogDef_4 S' t' ≤ d.matrixLogDef_4 S t + aux_sym_3844.aux_sym_6360 (M := A.M) (S.map t) * Real.log N +
      3 * aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx, h_step_14239, hgx⟩ := le_of_matrix_lem_83 hN hg
  have hx' : (0 : ℝ) < x := Rat.cast_pos.2 hx
  have := aux_lem_28698 d hS hS' (t := x • t) (t' := t') (g := x⁻¹ • g)
    (of_matrix_lem_367 (of_matrix_lem_210 hgx x⁻¹) (by rw [Rat.cast_inv, abs_inv, abs_of_pos hx', inv_mul_cancel₀ hx'.ne']))
    ((aux_le_lem_6595 _ _ _).trans h₁)
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul])
    (by rw [eq_of_matrix_lem_555 hx.ne'.isUnit, h₃])
  rw [d.log_eq_of_matrix_lem_2 hS t hx.ne', abs_of_pos hx'] at this
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hx' h_step_14239) (aux_sym_3844.aux_le_lem_9167 (M := A.M) (S.map t))
  have := aux_le_lem_949 (Fintype.card ι + Fintype.card ι')
  linarith

theorem aux_sym_9805 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.matrixLogDef_4 S t₁ + d.matrixLogDef_4 S' t₂ - aux_sym_9945 (Fintype.card ι + Fintype.card ι') ≤
      d.matrixLogDef_4 (aux_decl_764 S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := of_matrix_lem_83 hS' t₂
  have aux_sym_1139 : (aux_decl_764 S S').map (fromBlocks t₁ t₃ 0 t₂) = aux_decl_764 ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨aux_lem_554 _, aux_lem_554 _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ aux_lem_554 _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - aux_sym_47 A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ aux_lem_554 _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [aux_sym_5362, aux_sym_2933, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, aux_eq_lem_9147]
  have aux_sym_5181 : aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = aux_decl_764 S (S' ⊓ AuxStruct26.Sub.aux_sym_254 t₂ ⊥) :=
    aux_eq_lem_16641 fun x => by
      simp only [aux_iff_lem_49, iff_of_matrix_lem, aux_iff_lem_1132, aux_sym_573, aux_sym_2933, zero_add, and_assoc]
  have top : d.matrixLogDef_4 (aux_decl_764 S (S' ⊓ AuxStruct26.Sub.aux_sym_254 t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.matrixLogDef_4 (aux_decl_764 S (S' ⊓ AuxStruct26.Sub.aux_sym_254 t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← matrix_eq_lem_301 d (κ' := κ') (aux_lem_33532 hS hK) (fromCols t₁ t₃)]
    refine d.eq_of_matrix_lem_690 (aux_lem_33532 hS hK) fun x hx => ?_
    rw [iff_of_matrix_lem, aux_sym_334, eq_of_matrix_lem_242, aux_sym_5362, aux_sym_7577, aux_sym_573, aux_sym_2933, aux_sym_2933,
      aux_sym_334.1 (iff_of_matrix_lem.1 (aux_iff_lem_1132.1 hx).2.2), add_zero, sub_self]
  have mul := d.eq_of_matrix_lem_872 (aux_lem_33532 hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.matrix_eq_lem_133 hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := matrix_card_le_lem_6 d (of_matrix_lem_83 (aux_lem_33532 hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [aux_sym_5181, top, aux_sym_1139, matrix_eq_zero_lem_3 d aux_sym_5968 aux_sym_5968, matrix_eq_lem_79 d hS hS'] at mul
  linarith

theorem of_matrix_lem_302 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t (x • t')) ⊥).map (aux_decl_431 ι ι' x) =
      aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t t') ⊥ := by
  have : fromCols t (x • t') = fromCols t t' * aux_decl_431 ι ι' x := by simp [fromCols_mul_fromBlocks]
  rw [this, ← aux_eq_lem_255, eq_of_matrix_lem_378, matrix_eq_lem_95, eq_of_matrix_lem_555 hx.isUnit, AuxStruct26.Sub.aux_lem_78,
    AuxStruct26.Sub.aux_lem_78]

theorem aux_sym_43 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols t (x • t')) ≤ d.matrixLogDef_4 (aux_decl_764 S S') (fromCols t t') +
      aux_sym_3844.aux_sym_6360 S' * Real.log |(x : ℝ)| + aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have hx₁ : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hK := of_matrix_lem_83 (aux_lem_33532 hS hS') (fromCols t t')
  have plus := d.matrix_eq_lem_133 hS hS' t t' h
  have h_step_15299 := d.matrix_eq_lem_133 hS hS' t (x • t') ((aux_le_lem_6595 _ _ _).trans h)
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * aux_decl_431 ι ι' x⁻¹ =
      x⁻¹ • fromCols 0 1 := by
    ext k (i | i) <;> simp [fromCols_mul_fromBlocks]
  have mul := eq_of_matrix_lem_558 d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := aux_decl_431 ι ι' x⁻¹) fun y hy => by
    have h₀ := aux_sym_334.1 (iff_of_matrix_lem.1 hy.2)
    rw [snd, aux_eq_lem_12521, aux_sym_573, aux_sym_2933, aux_sym_324, zero_add, smul_eq_zero_iff_right (inv_ne_zero hx₀)] at h₀
    rw [iff_of_matrix_lem, aux_sym_334, eq_of_matrix_lem_242, aux_sym_324, aux_sym_5362, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have move := of_matrix_lem_302 (S := S) (S' := S') t (x • t') (inv_ne_zero hx₀)
  have aux_sym_4418 := card_le_of_matrix_lem_9 d hK (g := aux_decl_431 ι ι' x⁻¹) (s := aux_decl_431 ι ι' x)
    (by simp [fromBlocks_multiply, smul_smul, hx₀])
    (of_matrix_lem_383 aux_sym_11026 matrix_lem_92 matrix_lem_92 (of_matrix_lem_367 (of_matrix_lem_210 aux_sym_11026 _)
      (by rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ hx₁)))
  have aux_sym_5371 : aux_sym_3844.aux_sym_6360 (M := A.M) ((aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t t') ⊥).map
      (fromCols (0 : Matrix ι' ι ℚ) 1)) ≤ aux_sym_3844.aux_sym_6360 S' := aux_sym_3844.aux_le_lem_1915 <| by
    rintro _ ⟨y, hy, rfl⟩
    rw [aux_sym_573, aux_sym_2933, aux_sym_324, zero_add]
    exact hy.1.2
  have := mul_le_mul_of_nonneg_right aux_sym_5371 (Real.log_nonneg hx₁)
  rw [smul_smul, inv_mul_cancel₀ hx₀, one_smul] at move
  rw [snd, move, d.log_eq_of_matrix_lem_2 hK _ (inv_ne_zero hx₀), Rat.cast_inv, abs_inv, Real.log_inv] at mul
  rw [Fintype.card_sum] at aux_sym_4418
  linarith

theorem log_lem_17 [DecidableEq ι] [DecidableEq ι'] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {x : ℚ} (hx : x ≠ 0) :
    d.matrixLogDef_4 (aux_decl_764 S S') (aux_decl_431 ι ι' x) =
      aux_sym_3844.aux_sym_6360 S' * Real.log |(x : ℝ)| := by
  rw [d.matrix_eq_lem_246 hS hS', d.log_eq_of_matrix_lem_2 hS' _ hx, d.matrix_eq_zero_lem_4 hS, d.matrix_eq_zero_lem_4 hS', AuxStruct26.Sub.aux_lem_78, zero_add, zero_add]

theorem matrix_log_lem_2 [DecidableEq ι] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols t (x • t')) +
        d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.matrixLogDef_4 (aux_decl_764 S S') (fromCols t t') +
        d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        aux_sym_3844.aux_sym_6360 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have aux_sym_545 := d.eq_of_matrix_lem_872 (aux_lem_33532 hS hS') (fromCols t t') (aux_decl_431 ι ι' x)
  have aux_sym_9595 := d.eq_of_matrix_lem_872 (of_matrix_lem_83 (aux_lem_33532 hS hS') (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (aux_decl_431 ι ι' x)
  have aux_sym_5181 : (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t (x • t')) ⊥) ⊓
      AuxStruct26.Sub.aux_sym_254 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ = aux_decl_764 ⊥ (S' ⊓ AuxStruct26.Sub.aux_sym_254 t' ⊥) :=
    aux_eq_lem_16641 fun y => by
      simp only [aux_iff_lem_49, iff_of_matrix_lem, aux_iff_lem_1132, aux_sym_334, aux_sym_573, aux_sym_2933, aux_sym_324, add_zero, aux_eq_lem_12521]
      rw [and_comm]
      refine and_congr_right fun h => ?_
      rw [h, map_zero, zero_add, smul_eq_zero_iff_right hx, and_iff_right S.1.zero_mem]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_smul, add_zero, zero_add,
    smul_zero] at aux_sym_545 aux_sym_9595
  rw [matrix_eq_lem_95, eq_of_matrix_lem_555 hx.isUnit, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78, log_lem_17 d hS hS' hx] at aux_sym_545
  rw [aux_sym_5181, of_matrix_lem_302 t t' hx, log_lem_17 d aux_sym_9692 (of_matrix_lem_83 hS' t') hx] at aux_sym_9595
  rw [aux_sym_3844.eq_of_matrix_lem_354 t' S'] at aux_sym_545
  linarith

end AuxNs3892
end aux_sym_4249
