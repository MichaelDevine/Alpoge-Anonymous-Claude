module

public import Proofs.Matrix.MatrixSubmoduleRingHomEq9

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs3892
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} (d : AuxNs273 A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev aux_sym_4519 {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev aux_decl_431 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

private theorem eq_of_matrix_lem_716 [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    aux_sym_4519 g * aux_sym_4519 (-g) = 1 := by
  simp [aux_sym_4519, fromBlocks_multiply, ← fromBlocks_one]

private theorem aux_eq_lem_13912 [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    aux_decl_431 ι ι' x * aux_decl_431 ι ι' x⁻¹ = 1 := by
  simp [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hx, ← fromBlocks_one]

private theorem eq_of_matrix_lem_933 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (x : ℚ) : fromCols t t' * aux_decl_431 ι ι' x = fromCols t (x • t') := by
  simp [fromCols_mul_fromBlocks]

private theorem aux_eq_lem_15280 [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    (aux_decl_764 S S').map (aux_decl_431 ι ι' x) = aux_decl_764 S S' := by
  rw [AuxStruct26.Sub.matrix_eq_lem_95, eq_of_matrix_lem_555 hx.isUnit, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78]

theorem of_matrix_lem_285 [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ AuxStruct26.Sub.aux_sym_254 (t' - t * g) ⊥) :
    (aux_decl_764 (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) S').map (aux_sym_4519 (-g)) =
      aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t t') ⊥ := by
  have hg : ∀ v ∈ S'.1, aux_sym_47 A.M.W g v ∈ S.1 := fun v aux_sym_6589 => h₁ ⟨v, aux_sym_6589, rfl⟩
  have ht : ∀ v ∈ S'.1, aux_sym_47 A.M.W t' v = aux_sym_47 A.M.W t (aux_sym_47 A.M.W g v) := fun v aux_sym_6589 => by
    have := aux_sym_334.1 (iff_of_matrix_lem.1 (h₂ aux_sym_6589))
    rwa [eq_of_matrix_lem_242, aux_sym_10662, sub_eq_zero] at this
  rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (by simpa using eq_of_matrix_lem_716 (-g)) (eq_of_matrix_lem_716 g)]
  refine aux_eq_lem_16641 fun z => ?_
  simp only [iff_of_matrix_lem, aux_iff_lem_49, aux_iff_lem_1132, aux_sym_334, aux_sym_5362, aux_sym_573, aux_sym_324,
    aux_sym_2933, zero_add, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨hu, hu0⟩, aux_sym_6589⟩
    have h := S.1.sub_mem hu (hg _ aux_sym_6589)
    rw [add_sub_cancel_right] at h
    exact ⟨⟨h, aux_sym_6589⟩, by rwa [ht _ aux_sym_6589, ← map_add]⟩
  · rintro ⟨⟨hu, aux_sym_6589⟩, h0⟩
    exact ⟨⟨S.1.add_mem hu (hg _ aux_sym_6589), by rwa [map_add, ← ht _ aux_sym_6589]⟩, aux_sym_6589⟩

theorem aux_lem_28698 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (hg : matrixDef_16 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ AuxStruct26.Sub.aux_sym_254 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.matrixLogDef_4 S' t' ≤ d.matrixLogDef_4 S t + 2 * aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := of_matrix_lem_83 hS t
  have h_step_46499 := aux_lem_33532 hK hS'
  have hp : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * aux_sym_4519 (-g) = fromCols 0 1 := by
    simp [aux_sym_4519, fromCols_mul_fromBlocks]
  have hfix := eq_of_matrix_lem_558 d h_step_46499 (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ))
    (g := aux_sym_4519 (-g)) (by
      rw [hp]
      intro z hz
      rw [aux_iff_lem_49, iff_of_matrix_lem, aux_sym_334, aux_sym_573, aux_sym_2933, zero_add, aux_sym_324] at hz
      rw [iff_of_matrix_lem, aux_sym_334, eq_of_matrix_lem_242, aux_sym_324, aux_sym_5362, hz.2]
      have h0 : ∀ k, z (.inr k) = 0 := fun k => congrFun hz.2 k
      funext k
      cases k <;> simp [h0])
  rw [hp, of_matrix_lem_285 h₁ h₂, matrix_eq_zero_lem_3 d hK hS'] at hfix
  have h_step_5657 := card_le_of_matrix_lem_9 d h_step_46499 (eq_of_matrix_lem_716 g)
    (of_matrix_lem_383 aux_sym_11026 (fun k i => by simpa using hg k i) matrix_lem_92 aux_sym_11026)
  have h_step_13645 := d.matrix_eq_lem_133 hS hS' t t' h₃.le
  have h_step_5105 := matrix_eq_lem_217 d hS hS' t t' h₃.ge
  have hfst := matrix_card_le_lem_11 d (of_matrix_lem_83 (aux_lem_33532 hS hS') (fromCols t t'))
  rw [Fintype.card_sum] at h_step_5657
  linarith

theorem aux_sym_176 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} {N : ℝ} (hN : 0 < N) (hg : matrixDef_16 g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ AuxStruct26.Sub.aux_sym_254 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.matrixLogDef_4 S' t' ≤ d.matrixLogDef_4 S t + aux_sym_3844.aux_sym_6360 (M := A.M) (S.map t) * Real.log N +
      3 * aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx0, h_step_14239, hgx⟩ := le_of_matrix_lem_83 hN hg
  have hxR : (0 : ℝ) < x := Rat.cast_pos.2 hx0
  have hg₁ : matrixDef_16 (x⁻¹ • g) 1 := of_matrix_lem_367 (of_matrix_lem_210 hgx x⁻¹) (le_of_eq (by
    rw [Rat.cast_inv, abs_inv, abs_of_pos hxR, inv_mul_cancel₀ hxR.ne']))
  have key := aux_lem_28698 d hS hS' (t := x • t) hg₁
    (by rwa [eq_of_matrix_lem_555 (inv_ne_zero hx0.ne').isUnit])
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul])
    (by rwa [eq_of_matrix_lem_555 hx0.ne'.isUnit])
  rw [d.log_eq_of_matrix_lem_2 hS t hx0.ne', abs_of_pos hxR] at key
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hxR h_step_14239) (aux_sym_3844.aux_le_lem_9167 (M := A.M) (S.map t))
  linarith [aux_le_lem_949 (Fintype.card ι + Fintype.card ι')]

theorem aux_sym_9805 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ}
    (t₃ : Matrix κ ι' ℚ) (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.matrixLogDef_4 S t₁ + d.matrixLogDef_4 S' t₂ - aux_sym_9945 (Fintype.card ι + Fintype.card ι') ≤
      d.matrixLogDef_4 (aux_decl_764 S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK₂ := of_matrix_lem_83 hS' t₂
  have hSK := aux_lem_33532 hS hK₂
  have aux_sym_5181 : aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ =
      aux_decl_764 S (S' ⊓ AuxStruct26.Sub.aux_sym_254 t₂ ⊥) := aux_eq_lem_16641 fun x => by
    simp only [aux_iff_lem_49, iff_of_matrix_lem, aux_iff_lem_1132, aux_sym_573, aux_sym_2933, zero_add, and_assoc]
  have h_step_1003 : (aux_decl_764 S S').map (fromBlocks t₁ t₃ 0 t₂) = aux_decl_764 (⊤ : A.M.Sub κ) (⊤ : A.M.Sub κ') := by
    refine aux_eq_lem_16641 fun y => ⟨fun _ => ⟨aux_lem_554 _, aux_lem_554 _⟩, fun _ => ?_⟩
    obtain ⟨b, hb, aux_sym_8738⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := by rw [h₂]; exact aux_lem_554 _
    obtain ⟨a, ha, aux_sym_10896⟩ : (fun k => y (.inl k)) - aux_sym_47 A.M.W t₃ b ∈ (S.map t₁).1 := by
      rw [h₁]; exact aux_lem_554 _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    funext k
    cases k <;> simp [aux_sym_5362, aux_sym_2933, aux_sym_10896, aux_sym_8738]
  have hmul := d.eq_of_matrix_lem_872 (aux_lem_33532 hS hS') (fromCols (0 : Matrix κ' κ ℚ) (1 : Matrix κ' κ' ℚ))
    (fromBlocks t₁ t₃ 0 t₂)
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add] at hmul
  rw [matrix_eq_lem_79 d hS hS', aux_sym_5181, h_step_1003, matrix_eq_zero_lem_3 d aux_sym_5968 aux_sym_5968] at hmul
  have hcong : d.matrixLogDef_4 (aux_decl_764 S (S' ⊓ AuxStruct26.Sub.aux_sym_254 t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.matrixLogDef_4 (aux_decl_764 S (S' ⊓ AuxStruct26.Sub.aux_sym_254 t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [d.eq_of_matrix_lem_690 hSK (t' := fromRows (fromCols t₁ t₃) (0 : Matrix κ' (ι ⊕ ι') ℚ)),
      matrix_eq_lem_301 d hSK]
    intro z hz
    rw [aux_iff_lem_1132, aux_iff_lem_49, iff_of_matrix_lem, aux_sym_334] at hz
    rw [iff_of_matrix_lem, aux_sym_334, eq_of_matrix_lem_242, aux_sym_5362, aux_sym_7577, aux_sym_573]
    funext k
    cases k <;> simp [aux_sym_2933, hz.2.2]
  have h_step_13645 := d.matrix_eq_lem_133 hS hK₂ t₁ t₃ (by rw [h₁]; exact le_top)
  have hsnd := matrix_card_le_lem_6 d (of_matrix_lem_83 hSK (fromCols t₁ t₃))
  linarith

theorem of_matrix_lem_302 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t (x • t')) ⊥).map (aux_decl_431 ι ι' x) =
      aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t t') ⊥ := by
  rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (aux_eq_lem_13912 hx) (by simpa using aux_eq_lem_13912 (inv_ne_zero hx))]
  refine aux_eq_lem_16641 fun z => ?_
  simp only [iff_of_matrix_lem, aux_iff_lem_49, aux_iff_lem_1132, aux_sym_334, aux_sym_5362, aux_sym_573, aux_sym_324,
    aux_sym_2933, aux_eq_lem_12521, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr, map_smul, smul_smul,
    inv_mul_cancel₀ hx, one_smul, Submodule.smul_mem_iff _ (inv_ne_zero hx)]

theorem aux_sym_43 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols t (x • t')) ≤ d.matrixLogDef_4 (aux_decl_764 S S') (fromCols t t') +
      aux_sym_3844.aux_sym_6360 S' * Real.log |(x : ℝ)| + aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hX := aux_lem_33532 hS hS'
  have hinv : matrixDef_16 (aux_decl_431 ι ι' x⁻¹) 1 := of_matrix_lem_383 aux_sym_11026 matrix_lem_92 matrix_lem_92
    (of_matrix_lem_367 (of_matrix_lem_210 aux_sym_11026 x⁻¹) (by
      rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hx)))
  have hK := of_matrix_lem_83 hX (fromCols t (x • t'))
  have e := d.eq_of_matrix_lem_872 hK (aux_decl_431 ι ι' x⁻¹) (aux_decl_431 ι ι' x)
  rw [(by simpa using aux_eq_lem_13912 (inv_ne_zero hx0) : aux_decl_431 ι ι' x⁻¹ * aux_decl_431 ι ι' x = 1),
    d.matrix_eq_zero_lem_4 hK, AuxStruct26.Sub.aux_lem_27450, inf_bot_eq, d.eq_zero_of_matrix_lem_27 aux_sym_9692 (AuxStruct26.Sub.eq_of_matrix_lem_14 _)] at e
  have aux_sym_8976 := card_le_of_matrix_lem_9 d (of_matrix_lem_316 (aux_decl_431 ι ι' x) hK) (aux_eq_lem_13912 hx0) hinv
  have hmul := d.eq_of_matrix_lem_872 hX (fromCols t t') (aux_decl_431 ι ι' x)
  rw [eq_of_matrix_lem_933, aux_eq_lem_15280 hx0, aux_decl_431, d.matrix_eq_lem_246 hS hS', d.matrix_eq_zero_lem_4 hS,
    d.log_eq_of_matrix_lem_2 hS' _ hx0, d.matrix_eq_zero_lem_4 hS',
    AuxStruct26.Sub.aux_lem_78, zero_add, zero_add] at hmul
  rw [Fintype.card_sum] at aux_sym_8976
  linarith

theorem log_lem_17 [DecidableEq ι] [DecidableEq ι'] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {x : ℚ}
    (hx : x ≠ 0) :
    d.matrixLogDef_4 (aux_decl_764 S S') (aux_decl_431 ι ι' x) =
      aux_sym_3844.aux_sym_6360 S' * Real.log |(x : ℝ)| := by
  rw [aux_decl_431, d.matrix_eq_lem_246 hS hS', d.matrix_eq_zero_lem_4 hS, d.log_eq_of_matrix_lem_2 hS' _ hx, d.matrix_eq_zero_lem_4 hS', AuxStruct26.Sub.aux_lem_78,
    zero_add, zero_add]

theorem matrix_log_lem_2 [DecidableEq ι] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    d.matrixLogDef_4 (aux_decl_764 S S') (fromCols t (x • t')) +
        d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.matrixLogDef_4 (aux_decl_764 S S') (fromCols t t') +
        d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t t') ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        aux_sym_3844.aux_sym_6360 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have hX := aux_lem_33532 hS hS'
  have h1 := d.eq_of_matrix_lem_872 hX (fromCols t t') (aux_decl_431 ι ι' x)
  rw [eq_of_matrix_lem_933, aux_eq_lem_15280 hx, log_lem_17 d hS hS' hx] at h1
  have aux_sym_5181 : aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t (x • t')) ⊥ ⊓
      AuxStruct26.Sub.aux_sym_254 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ =
        aux_decl_764 (⊥ : A.M.Sub ι) (S' ⊓ AuxStruct26.Sub.aux_sym_254 t' ⊥) := by
    refine aux_eq_lem_16641 fun z => ?_
    simp only [aux_iff_lem_49, iff_of_matrix_lem, aux_iff_lem_1132, aux_sym_334, aux_sym_573, aux_sym_324, aux_sym_2933, aux_eq_lem_12521,
      add_zero]
    constructor
    · rintro ⟨⟨⟨-, aux_sym_6589⟩, h0⟩, hu⟩
      simp_all
    · rintro ⟨hu, aux_sym_6589, h0⟩
      simp_all
  have h2 := d.eq_of_matrix_lem_872 (of_matrix_lem_83 hX (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (aux_decl_431 ι ι' x)
  rw [eq_of_matrix_lem_933, smul_zero, aux_sym_5181, of_matrix_lem_302 t t' hx,
    log_lem_17 d aux_sym_9692 (of_matrix_lem_83 hS' t') hx] at h2
  linear_combination h1 + h2 + Real.log |(x : ℝ)| * aux_sym_3844.eq_of_matrix_lem_354 (M := A.M) t' S'
end AuxNs3892
end aux_sym_4249
