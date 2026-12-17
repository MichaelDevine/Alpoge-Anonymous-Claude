module
public import Proofs.General.AuxModule49
public import Proofs.Matrix.MatrixEnnrealCardLe2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs3247
open AuxStruct26 AuxStruct26.Sub aux_sym_223
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toAuxStruct26.Sub ι}
    {n : T.toAuxStruct26.Sub Unit}

theorem aux_eq_zero_lem_307 (X : T.toAuxStruct26.Sub ι) : T.aux_sym_204 X X = 0 := sub_self _

theorem aux_eq_lem_16171 (h : X ≤ Y) : T.aux_sym_204 X Y = -(T.rel Y X).toReal := by
  simp [aux_sym_223.aux_sym_204, T.aux_sym_7315 h]

theorem aux_eq_lem_499 (h : Y ≤ X) : T.aux_sym_204 X Y = (T.rel X Y).toReal := by
  simp [aux_sym_223.aux_sym_204, T.aux_sym_7315 h]

theorem aux_le_lem_8677 (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.aux_sym_204 X S ≤ T.aux_sym_204 Y S := by
  rw [aux_sym_223.aux_sym_204, aux_sym_223.aux_sym_204]
  linarith [ENNReal.toReal_mono hY (T.aux_le_lem_5168 h S),
    ENNReal.toReal_mono hX (T.aux_le_lem_9646 S h)]

theorem aux_ne_lem_8 {Z : T.toAuxStruct26.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠
    ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.aux_le_lem_7259 X Y Z)

theorem aux_ne_lem_71 (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
    aux_ne_lem_8 (aux_ne_lem_189 hX) (T.fin Y hY).2

theorem aux_mem_lem_1934 : T.o ∈ T.L Unit := by simpa only [aux_sym_223.aux_eq_lem_16223] using T.aux_sym_2712 Unit

theorem aux_le_lem_4858 (S : T.toAuxStruct26.Sub ι) : 0 ≤ T.aux_sym_332 S := ENNReal.toReal_nonneg

theorem aux_le_lem_3545 (hS' : T.AuxNs94 S') (h : S ≤ S') : T.aux_sym_332 S ≤ T.aux_sym_332 S' :=
    ENNReal.toReal_mono (aux_ne_lem_71 hS'.1 (aux_mem_lem_1060 1 (T.aux_sym_2712 ι))) (T.aux_le_lem_5168 h _)

theorem aux_lem_24490 (hS : T.AuxNs94 S) : T.aux_decl_279 S = S :=
    le_antisymm (aux_lem_10835 hS.1 hS le_rfl) (tendsto_nhds_le_lem_5 hS.1 hS.2.1).2.1

theorem aux_lem_4442 (hS : T.AuxNs94 S) {r s : ℝ} (h : r ≤ s) : T.aux_sym_9569 r S ⊓ T.aux_sym_9569 s (T.o.pow ι) =
    T.aux_sym_9569 s S := by
  rw [show s = r + (s - r) by ring, aux_lem_19528 _ _ aux_mem_lem_2553, aux_lem_19528 _ _ hS.1,
    ← hS.2.2 (s - r) (sub_nonneg.2 h), aux_eq_lem_5686 _ hS.1 (T.aux_sym_7336 _ _ aux_mem_lem_2553)]

theorem ennreal_eq_lem_17 (hS : T.AuxNs94 S) (r s : ℝ) :
    T.rel (T.aux_sym_9569 r S) (T.aux_sym_9569 s S) = ENNReal.ofReal ((s - r) * T.aux_sym_332 S) := by
  rcases le_total r s with h | h
  · have e := aux_sym_223.aux_eq_lem_9031 r hS.1 (T.aux_sym_7336 (s - r) S hS.1)
    rw [← aux_lem_19528 _ _ hS.1, show r + (s - r) = s by ring] at e
    rw [e, hS.aux_eq_lem_9031 (sub_nonneg.2 h)]
  · rw [T.aux_sym_7315 (aux_sym_9837 h hS.1), eq_comm, ENNReal.ofReal_eq_zero]
    nlinarith [aux_le_lem_4858 S]

theorem ennreal_eq_lem_13 (hS : T.AuxNs94 S) (r : ℝ) : T.rel (T.aux_sym_9569 r S) S = ENNReal.ofReal (-r * T.aux_sym_332 S) :=
    by
  simpa only [aux_eq_lem_845 hS.1, zero_sub] using ennreal_eq_lem_17 hS r 0

theorem ennreal_eq_lem_19 (hS : T.AuxNs94 S) (r : ℝ) : T.rel S (T.aux_sym_9569 r S) = ENNReal.ofReal (r * T.aux_sym_332 S) :=
    by
  simpa only [aux_eq_lem_845 hS.1, sub_zero] using ennreal_eq_lem_17 hS 0 r

theorem aux_eq_lem_15213 (hS : T.AuxNs94 S) (φ : ℝ) : T.aux_sym_204 (T.aux_sym_9569 (-φ) S) S = φ * T.aux_sym_332 S := by
  rw [aux_sym_223.aux_sym_204, ennreal_eq_lem_13 hS, ennreal_eq_lem_19 hS, neg_neg, neg_mul, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

theorem aux_le_lem_8422 {S'' : T.toAuxStruct26.Sub ι} (hS : T.AuxNs94 S) (hS' : T.AuxNs94 S') (hS'' : T.AuxNs94 S'')
    (h : S ⊔ S' ≤ S'') :
    T.aux_sym_332 S + T.aux_sym_332 S' ≤ T.aux_sym_332 S'' + T.aux_sym_332 (S ⊓ S') := by
  have e := aux_eq_lem_11492 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [aux_lem_24490 hS, aux_lem_24490 hS', aux_lem_24490 (hS.aux_decl_208 hS')] at e
  linarith [aux_le_lem_3545 hS'' (aux_lem_10835 ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem le_of_matrix_lem_33 (t : Matrix κ ι ℤ) {B : T.toAuxStruct26.Sub κ} (hS : T.AuxNs94 S)
    (hK : T.AuxNs94 (S ⊓ aux_sym_254 t ⊥))
    (hB : T.AuxNs94 B) (h : S.map t ≤ B) : T.aux_sym_332 S ≤ T.aux_sym_332 (S ⊓ aux_sym_254 t ⊥) + T.aux_sym_332 B := by
  have e := eq_of_matrix_lem_511 t hS.1 hS.2.1
  rw [aux_lem_24490 hS, aux_lem_24490 hK] at e
  linarith [aux_le_lem_3545 hB (aux_lem_10835 (T.matrix_fld_28 t S hS.1) hB h)]

theorem aux_ne_lem_242 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.aux_sym_9569 φ S) (n.pow ι) ≠
    ∞ := aux_ne_lem_71 (T.aux_sym_7336 φ S hS.1) (aux_sym_223.aux_mem_lem_358 hn)

theorem aux_ne_lem_56 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.aux_sym_9569 φ S) (n.pow ι ⊓ T.aux_sym_9569 φ S) ≠ ∞ := by
  rw [inf_comm, T.fld_2898]
  exact aux_ne_lem_242 hS hn φ

theorem aux_ne_lem_138 (hS : T.AuxNs94 S) {φ : ℝ} (h : X ≤ T.aux_sym_9569 φ S) : T.rel X S ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [ennreal_eq_lem_13 hS]) (T.aux_le_lem_5168 h S)

theorem aux_ne_lem_240 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel S (n.pow ι ⊓ T.aux_sym_9569 φ S) ≠ ∞ :=
    aux_ne_lem_8 (by simp [ennreal_eq_lem_19 hS]) (aux_ne_lem_56 hS hn φ)

theorem aux_lem_4022 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) S =
    φ * T.aux_sym_332 S - (T.rel (T.aux_sym_9569 (-φ) S) (n.pow ι)).toReal := by
  have hQP : n.pow ι ⊓ T.aux_sym_9569 (-φ) S ≤ T.aux_sym_9569 (-φ) S := inf_le_right
  rw [aux_eq_lem_15491 ((T.aux_sym_7315 hQP).trans_ne ENNReal.zero_ne_top) (aux_ne_lem_56 hS hn _)
      (aux_ne_lem_138 hS le_rfl) ((ennreal_eq_lem_19 hS _).trans_ne ENNReal.ofReal_ne_top),
    aux_eq_lem_16171 hQP, aux_eq_lem_15213 hS, inf_comm, T.fld_2898]
  ring

theorem aux_le_lem_982 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  have hP : T.aux_sym_9569 (-φ) S ⊓ T.o.pow ι = S := by
    simpa only [aux_eq_lem_845 aux_mem_lem_2553, aux_eq_lem_845 hS.1] using aux_lem_4442 hS (neg_nonpos.2 h)
  have e : T.rel (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) S = T.rel (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) (T.o.pow ι) :=
    T.aux_eq_lem_146 (by rw [inf_assoc, inf_assoc, hP, inf_eq_right.2 (hP.symm.le.trans inf_le_left)])
  rw [aux_sym_223.aux_sym_204, e]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono (T.fin _ (aux_sym_223.aux_mem_lem_358 hn)).1 (T.aux_le_lem_5168 inf_le_left _))

theorem aux_eq_lem_11924 (hS : T.AuxNs94 S) {φ ψ : ℝ} (h : n ≤ T.aux_sym_9569 (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.aux_sym_9569 (-ψ) S = n.pow ι ⊓ T.aux_sym_9569 (-φ) S := by
  have hn' : n.pow ι ≤ T.aux_sym_9569 (-φ) (T.o.pow ι) :=
    (AuxStruct26.Sub.aux_le_lem_42 h).trans_eq (aux_lem_31648 _ (T.fld_1412 Unit aux_mem_lem_1934)).symm
  rw [← aux_lem_4442 hS (neg_le_neg hψ), inf_comm (T.aux_sym_9569 (-ψ) S), ← inf_assoc, inf_eq_left.2 hn']

theorem aux_le_lem_5341 {φ : ℝ} (h : T.aux_sym_9569 φ T.o ≤ T.aux_sym_9569 (-φ) T.o) : 0 ≤ φ := by
  obtain ⟨ho, hr⟩ := aux_lem_29874 (T := T) (ι := Unit)
  rw [aux_sym_223.aux_eq_lem_16223] at ho hr
  have e := ennreal_eq_lem_17 ho φ (-φ)
  rw [T.aux_sym_7315 h, hr, Fintype.card_unit, Nat.cast_one, mul_one, eq_comm,
    ENNReal.ofReal_eq_zero] at e
  linarith

theorem ennreal_le_lem_28 (hS : T.AuxNs94 S) (hS' : T.AuxNs94 S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.aux_sym_9569 φ T.o ≤ n) : T.rel (T.aux_sym_9569 (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.aux_sym_332 S' - T.aux_sym_332 S)) + T.rel (T.aux_sym_9569 (-φ) S) (n.pow ι) := by
  have hn' : T.aux_sym_9569 φ (T.o.pow ι) ≤ n.pow ι :=
    (aux_lem_31648 _ (T.fld_1412 Unit aux_mem_lem_1934)).trans_le (AuxStruct26.Sub.aux_le_lem_42 hn)
  refine (T.aux_le_lem_7259 _ (T.aux_sym_9569 (-φ) S ⊔ n.pow ι) _).trans ?_
  rw [T.aux_eq_lem_15046]
  refine add_le_add_left ((T.aux_le_lem_9646 _ (sup_le_sup_left hn' _)).trans ?_) _
  rw [T.aux_sym_8679 (-φ) φ S hS.1, show φ - -φ = 2 * φ by ring,
    aux_sym_223.aux_eq_lem_9031 _ hS'.1 (T.fld_1412 ι (T.fld_2495 _ S hS.1))]
  simpa only [inf_eq_right.2 h, aux_sym_223.aux_sym_3054] using hS'.ennreal_le_lem_30 hS (mul_nonneg zero_le_two hφ)

end aux_sym_4249.AuxNs3247
