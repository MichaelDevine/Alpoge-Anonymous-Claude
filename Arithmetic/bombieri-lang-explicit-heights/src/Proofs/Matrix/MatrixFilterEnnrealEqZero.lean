module

public import Proofs.General.AuxModule49
public import Proofs.Matrix.MatrixEnnrealCardLe

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs3247
open AuxStruct26 AuxStruct26.Sub aux_sym_223
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toAuxStruct26.Sub ι} {n : T.toAuxStruct26.Sub Unit}

theorem aux_eq_zero_lem_307 (X : T.toAuxStruct26.Sub ι) : T.aux_sym_204 X X = 0 := sub_self _

theorem aux_eq_lem_16171 (h : X ≤ Y) : T.aux_sym_204 X Y = -(T.rel Y X).toReal := by
  rw [aux_sym_204, T.aux_sym_7315 h, ENNReal.toReal_zero, zero_sub]

theorem aux_eq_lem_499 (h : Y ≤ X) : T.aux_sym_204 X Y = (T.rel X Y).toReal := by
  rw [aux_sym_204, T.aux_sym_7315 h, ENNReal.toReal_zero, sub_zero]

theorem aux_le_lem_8677 (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.aux_sym_204 X S ≤ T.aux_sym_204 Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.aux_le_lem_5168 h S)) (ENNReal.toReal_mono hX (T.aux_le_lem_9646 S h))

theorem aux_ne_lem_8 {Z : T.toAuxStruct26.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.aux_le_lem_7259 X Y Z)

theorem aux_ne_lem_71 (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
  aux_ne_lem_8 (aux_ne_lem_189 hX) (T.fin Y hY).2

theorem aux_mem_lem_1934 : T.o ∈ T.L Unit := AuxStruct26.Sub.aux_eq_lem_16223 T.o ▸ T.aux_sym_2712 Unit

theorem aux_le_lem_4858 (S : T.toAuxStruct26.Sub ι) : 0 ≤ T.aux_sym_332 S := ENNReal.toReal_nonneg

theorem aux_le_lem_3545 (hS' : T.AuxNs94 S') (h : S ≤ S') : T.aux_sym_332 S ≤ T.aux_sym_332 S' :=
  ENNReal.toReal_mono (aux_ne_lem_71 hS'.1 (aux_mem_lem_1060 1 (T.aux_sym_2712 ι))) (T.aux_le_lem_5168 h _)

theorem aux_lem_24490 (hS : T.AuxNs94 S) : T.aux_decl_279 S = S :=
  le_antisymm (aux_lem_10835 hS.1 hS le_rfl) (tendsto_nhds_le_lem_5 hS.1 hS.2.1).2.1

theorem aux_lem_4442 (hS : T.AuxNs94 S) {r s : ℝ} (h : r ≤ s) : T.aux_sym_9569 r S ⊓ T.aux_sym_9569 s (T.o.pow ι) = T.aux_sym_9569 s S := by
  have e : s = r + (s - r) := by ring
  rw [e, aux_lem_19528 _ _ hS.1, aux_lem_19528 _ _ aux_mem_lem_2553, ← aux_eq_lem_5686 r hS.1 (T.aux_sym_7336 _ _ aux_mem_lem_2553), hS.2.2 _ (sub_nonneg.2 h)]

theorem ennreal_eq_lem_17 (hS : T.AuxNs94 S) (r s : ℝ) :
    T.rel (T.aux_sym_9569 r S) (T.aux_sym_9569 s S) = ENNReal.ofReal ((s - r) * T.aux_sym_332 S) := by
  rcases le_total r s with h | h
  · have e : s = r + (s - r) := by ring
    rw [← hS.aux_eq_lem_9031 (sub_nonneg.2 h), ← aux_eq_lem_9031 r hS.1 (T.aux_sym_7336 _ _ hS.1), ← aux_lem_19528 _ _ hS.1, ← e]
  · rw [T.aux_sym_7315 (aux_sym_9837 h hS.1), ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (aux_le_lem_4858 S))]

theorem ennreal_eq_lem_13 (hS : T.AuxNs94 S) (r : ℝ) : T.rel (T.aux_sym_9569 r S) S = ENNReal.ofReal (-r * T.aux_sym_332 S) := by
  simpa only [aux_eq_lem_845 hS.1, zero_sub] using ennreal_eq_lem_17 hS r 0

theorem ennreal_eq_lem_19 (hS : T.AuxNs94 S) (r : ℝ) : T.rel S (T.aux_sym_9569 r S) = ENNReal.ofReal (r * T.aux_sym_332 S) := by
  simpa only [aux_eq_lem_845 hS.1, sub_zero] using ennreal_eq_lem_17 hS 0 r

theorem aux_eq_lem_15213 (hS : T.AuxNs94 S) (φ : ℝ) : T.aux_sym_204 (T.aux_sym_9569 (-φ) S) S = φ * T.aux_sym_332 S := by
  rw [aux_sym_204, ennreal_eq_lem_13, ennreal_eq_lem_19, neg_neg, neg_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  · exact max_zero_sub_max_neg_zero_eq_self _
  all_goals exact hS

theorem aux_le_lem_8422 {S'' : T.toAuxStruct26.Sub ι} (hS : T.AuxNs94 S) (hS' : T.AuxNs94 S') (hS'' : T.AuxNs94 S'') (h : S ⊔ S' ≤ S'') :
    T.aux_sym_332 S + T.aux_sym_332 S' ≤ T.aux_sym_332 S'' + T.aux_sym_332 (S ⊓ S') := by
  have e := aux_eq_lem_11492 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [aux_lem_24490 hS, aux_lem_24490 hS', aux_lem_24490 (hS.aux_decl_208 hS')] at e
  linarith [aux_le_lem_3545 hS'' (aux_lem_10835 ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem le_of_matrix_lem_33 (t : Matrix κ ι ℤ) {B : T.toAuxStruct26.Sub κ} (hS : T.AuxNs94 S) (hK : T.AuxNs94 (S ⊓ aux_sym_254 t ⊥))
    (hB : T.AuxNs94 B) (h : S.map t ≤ B) : T.aux_sym_332 S ≤ T.aux_sym_332 (S ⊓ aux_sym_254 t ⊥) + T.aux_sym_332 B := by
  have e := eq_of_matrix_lem_511 t hS.1 hS.2.1
  rw [aux_lem_24490 hS, aux_lem_24490 hK] at e
  linarith [aux_le_lem_3545 hB (aux_lem_10835 (T.matrix_fld_28 t S hS.1) hB h)]

theorem aux_ne_lem_242 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.aux_sym_9569 φ S) (n.pow ι) ≠ ∞ :=
  aux_ne_lem_71 (T.aux_sym_7336 φ S hS.1) (aux_mem_lem_358 hn)

theorem aux_ne_lem_56 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.aux_sym_9569 φ S) (n.pow ι ⊓ T.aux_sym_9569 φ S) ≠ ∞ := by
  rw [inf_comm, T.fld_2898]
  exact aux_ne_lem_242 hS hn φ

theorem aux_ne_lem_138 (hS : T.AuxNs94 S) {φ : ℝ} (h : X ≤ T.aux_sym_9569 φ S) : T.rel X S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.aux_le_lem_5168 h S).trans (ennreal_eq_lem_13 hS φ).le)

theorem aux_ne_lem_240 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel S (n.pow ι ⊓ T.aux_sym_9569 φ S) ≠ ∞ :=
  aux_ne_lem_8 ((ennreal_eq_lem_19 hS φ).trans_ne ENNReal.ofReal_ne_top) (aux_ne_lem_56 hS hn φ)

theorem aux_lem_4022 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) S =
    φ * T.aux_sym_332 S - (T.rel (T.aux_sym_9569 (-φ) S) (n.pow ι)).toReal := by
  rw [aux_eq_lem_15491 (S' := T.aux_sym_9569 (-φ) S) ((T.aux_sym_7315 inf_le_right).trans_ne ENNReal.zero_ne_top)
    (aux_ne_lem_56 hS hn _) (aux_ne_lem_138 hS le_rfl)
    ((ennreal_eq_lem_19 hS _).trans_ne ENNReal.ofReal_ne_top), aux_eq_lem_15213 hS, aux_eq_lem_16171 inf_le_right, inf_comm, T.fld_2898]
  ring

theorem aux_le_lem_982 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (aux_mem_lem_358 hn)).1 ?_)
  have e := aux_lem_4442 hS (neg_nonpos.2 h)
  rw [aux_eq_lem_845 aux_mem_lem_2553, aux_eq_lem_845 hS.1] at e
  calc T.rel (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) S ≤ T.rel (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) (n.pow ι ⊓ T.aux_sym_9569 (-φ) S ⊓ T.o.pow ι) :=
        T.aux_le_lem_9646 _ ((inf_le_inf_right _ inf_le_right).trans e.le)
    _ ≤ T.rel (n.pow ι) (T.o.pow ι) := (T.fld_2898 _ _).trans_le (T.aux_le_lem_5168 inf_le_left _)

theorem aux_eq_lem_11924 (hS : T.AuxNs94 S) {φ ψ : ℝ} (h : n ≤ T.aux_sym_9569 (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.aux_sym_9569 (-ψ) S = n.pow ι ⊓ T.aux_sym_9569 (-φ) S := by
  have hn : n.pow ι ≤ T.aux_sym_9569 (-φ) (T.o.pow ι) := by
    rw [aux_lem_31648 _ (T.fld_1412 _ aux_mem_lem_1934)]
    exact aux_le_lem_42 h
  rw [← aux_lem_4442 hS (neg_le_neg hψ), ← inf_assoc, inf_right_comm, inf_eq_left.2 hn]

theorem aux_le_lem_5341 {φ : ℝ} (h : T.aux_sym_9569 φ T.o ≤ T.aux_sym_9569 (-φ) T.o) : 0 ≤ φ := by
  have := (T.toAuxStruct262.aux_lem_13520 Unit).monotone
    (show (⟨_, aux_mem_lem_1060 φ aux_mem_lem_1934⟩ : T.L Unit) ≤ ⟨_, aux_mem_lem_1060 (-φ) aux_mem_lem_1934⟩ from h)
  simp only [card_eq_lem_172 _ aux_mem_lem_1934, Fintype.card_unit, Nat.cast_one] at this
  linarith

theorem ennreal_le_lem_28 (hS : T.AuxNs94 S) (hS' : T.AuxNs94 S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.aux_sym_9569 φ T.o ≤ n) : T.rel (T.aux_sym_9569 (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.aux_sym_332 S' - T.aux_sym_332 S)) + T.rel (T.aux_sym_9569 (-φ) S) (n.pow ι) := by
  have ho : T.aux_sym_9569 φ (T.o.pow ι) ≤ n.pow ι := by
    rw [aux_lem_31648 _ (T.fld_1412 _ aux_mem_lem_1934)]
    exact aux_le_lem_42 hn
  refine (T.aux_le_lem_7259 _ (T.aux_sym_9569 (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.aux_eq_lem_15046 _ _).le)
  have hw := hS'.ennreal_le_lem_30 hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, aux_sym_3054, ← aux_eq_lem_9031 (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.aux_sym_7336 _ _ aux_mem_lem_2553)),
    aux_eq_lem_4766 _ hS.1 (T.aux_sym_7336 _ _ aux_mem_lem_2553), ← aux_lem_19528 _ _ aux_mem_lem_2553, show -φ + 2 * φ = φ by ring] at hw
  exact (T.aux_le_lem_9646 _ (sup_le_sup_left ho _)).trans hw

end aux_sym_4249.AuxNs3247
