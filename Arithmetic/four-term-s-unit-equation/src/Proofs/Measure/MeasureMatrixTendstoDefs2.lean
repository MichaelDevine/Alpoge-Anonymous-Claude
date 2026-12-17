module

public import Proofs.Measure.MeasureMatrixTendstoLe4
public import Proofs.Measure.MeasureFilterDist12
import Proofs.Matrix.MatrixEnnrealCardLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

structure AuxStruct262 (R : Type) [CommRing R] extends AuxStruct328.{u} R where
  o : toAuxStruct26.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toAuxStruct26.Sub ι)
  aux_sym_2712 : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  aux_sym_10104 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.aux_sym_254 t ∈ L ι
  matrix_fld_12 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R), t * s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.aux_sym_254 s ∈ L κ
  fld_1620 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.aux_sym_6126 B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toAuxStruct26.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  fld_217 : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  fld_1308 : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, aux_sym_2712 ι⟩).1 ∧
    rel (shift s ι ⟨_, aux_sym_2712 ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  aux_sym_10422 : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, matrix_fld_12 t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  matrix_fld_4 : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, aux_sym_10104 t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.aux_sym_254 t
  matrix_fld : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R)
    (h : t * s = 1) (A : L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.aux_sym_254 s
  fld_413 : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, fld_1620 A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.aux_sym_6126 (shift r κ B).1

namespace AuxStruct262
variable {R : Type} [CommRing R] (N : AuxStruct262.{u} R) (ι : Type) [Fintype ι]
def aux_sym_10069 {ι : Type} [Fintype ι] (A : N.toAuxStruct26.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal
section Basic
variable {N ι} {A B : N.toAuxStruct26.Sub ι}
private theorem aux_ne_lem_217 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩) (N.aux_le_lem_7259 A _ B)
private theorem aux_eq_lem_13268 {D : N.toAuxStruct26.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (hD : D ∈ N.L ι) (h : D ≤ A)
    (h' : D ≤ B) : (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hAB := (N.L ι).inf_mem hA hB
  have e := N.rel_add (le_inf h h') inf_le_left
  have e' := N.rel_add (le_inf h h') inf_le_right
  rw [N.fld_2898] at e
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm, N.fld_2898]] at e'
  rw [e, e', ENNReal.toReal_add (aux_ne_lem_217 hA hB) (aux_ne_lem_217 hAB hD), ENNReal.toReal_add (aux_ne_lem_217 hB hA) (aux_ne_lem_217 hAB hD)]
  ring
private theorem aux_eq_lem_10295 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.aux_sym_10069 A - N.aux_sym_10069 B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have ho := N.aux_sym_2712 ι
  have hD := (N.L ι).inf_mem ((N.L ι).inf_mem hA hB) ho
  have aux_sym_966 : A ⊓ B ⊓ N.o.pow ι ≤ A := inf_le_left.trans inf_le_left
  have h_step_35810 : A ⊓ B ⊓ N.o.pow ι ≤ B := inf_le_left.trans inf_le_right
  rw [aux_sym_10069, aux_sym_10069, aux_eq_lem_13268 hA ho hD aux_sym_966 inf_le_right, aux_eq_lem_13268 hB ho hD h_step_35810 inf_le_right, aux_eq_lem_13268 hA hB hD aux_sym_966 h_step_35810]
  ring
private theorem aux_eq_lem_6202 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.aux_sym_10069 A - N.aux_sym_10069 B = (N.rel A B).toReal := by
  rw [aux_eq_lem_10295 hA hB, N.aux_sym_7315 h, ENNReal.toReal_zero, sub_zero]
private theorem ennreal_eq_lem_15 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.aux_sym_10069 A - N.aux_sym_10069 B) := by
  rw [aux_eq_lem_6202 hA hB h, ENNReal.ofReal_toReal (aux_ne_lem_217 hA hB)]
private theorem aux_lem_18303 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])
private theorem aux_eq_lem_2651 (s : ℝ) (A : N.L ι) :
    N.aux_sym_10069 (N.shift s ι A).1 = N.aux_sym_10069 A.1 + N.aux_sym_10069 (N.shift s ι ⟨_, N.aux_sym_2712 ι⟩).1 := by
  have h := aux_eq_lem_10295 (N.shift s ι A).2 (N.shift s ι ⟨_, N.aux_sym_2712 ι⟩).2
  rw [N.fld_217, N.fld_217] at h
  rw [aux_sym_10069.eq_1 N A.1, ← h, sub_add_cancel]
private theorem card_eq_lem_137 {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.aux_sym_10069 (N.shift s ι A).1 = N.aux_sym_10069 A.1 + s * Fintype.card ι := by
  obtain ⟨h, h'⟩ := N.fld_1308 s ι hs
  rw [aux_eq_lem_2651, aux_sym_10069.eq_1 N (N.shift s ι _).1, h', N.aux_sym_7315 h, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_zero, sub_zero]
end Basic
variable {N ι} in
theorem aux_eq_lem_6610 (A B : N.L ι) : N.aux_sym_10069 (A ⊔ B).1 + N.aux_sym_10069 (A ⊓ B).1 = N.aux_sym_10069 A.1 + N.aux_sym_10069 B.1 := by
  have h := aux_eq_lem_6202 (A ⊔ B).2 B.2 le_sup_right
  have h' := aux_eq_lem_6202 A.2 (A ⊓ B).2 inf_le_left
  rw [Sublattice.coe_sup, N.toAuxStruct318.aux_eq_lem_15046] at h
  rw [Sublattice.coe_inf, N.fld_2898] at h'
  rw [Sublattice.coe_sup, Sublattice.coe_inf]
  linarith
theorem aux_lem_13520 : StrictMono fun A : N.L ι => N.aux_sym_10069 A.1 := fun A B h => by
  have := ENNReal.toReal_pos (fun e => h.not_ge (N.strict e)) (aux_ne_lem_217 B.2 A.2)
  rwa [← aux_eq_lem_6202 B.2 A.2 h.le, sub_pos] at this
theorem tendsto_nhds_le_lem_12 (a : ℕ → N.L ι) (h : Monotone a) (hb : BddAbove (Set.range fun n => N.aux_sym_10069 (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.aux_sym_10069 (a n).1) atTop (𝓝 (N.aux_sym_10069 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.up (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.aux_sym_10069 (a 0).1)) <| iSup_le fun n => by
      rw [ennreal_eq_lem_15 (a n).2 (a 0).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, zero_add] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_sub (N.aux_sym_10069 B)
  rw [ENNReal.toReal_zero, sub_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← aux_eq_lem_6202 mem (a n).2 (N.strict (h₀ n)), sub_sub_cancel]
theorem tendsto_nhds_le_lem (a : ℕ → N.L ι) (h : Antitone a) (hb : BddBelow (Set.range fun n => N.aux_sym_10069 (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.aux_sym_10069 (a n).1) atTop (𝓝 (N.aux_sym_10069 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.down (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.aux_sym_10069 (a 0).1 - C)) <| iSup_le fun n => by
      rw [ennreal_eq_lem_15 (a 0).2 (a n).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, add_zero] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_add (N.aux_sym_10069 B)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← aux_eq_lem_6202 (a n).2 mem (N.strict (h₀ n)), add_sub_cancel]
theorem aux_eq_lem_10937 (s : ℝ) (A : N.L ι) : N.aux_sym_10069 (N.shift s ι A).1 = N.aux_sym_10069 A.1 + s * Fintype.card ι := by
  rcases le_total 0 s with hs | hs
  · exact card_eq_lem_137 hs A
  · have h := card_eq_lem_137 (neg_nonneg.2 hs) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, aux_lem_18303] at h
    linarith
theorem aux_eq_zero_lem_1065 : N.aux_sym_10069 (N.o.pow ι) = 0 := sub_self _
instance : AuxNs3889 (N.L ι) where
  val A := N.aux_sym_10069 A.1
  aux_sym_4634 := aux_eq_lem_6610
  strict := N.aux_lem_13520 ι
  up := N.tendsto_nhds_le_lem_12 ι
  down := N.tendsto_nhds_le_lem ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  aux_sym_5165 := N.aux_eq_lem_10937 ι
  base := ⟨_, N.aux_sym_2712 ι⟩
  aux_sym_9225 := N.aux_eq_zero_lem_1065 ι
  fld_2838 s hs := (N.fld_1308 s ι hs).1
abbrev X := AuxNs423 (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]
theorem aux_ne_lem_71 (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := aux_ne_lem_217 A.2 B.2
theorem ennreal_eq_lem_27 (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (AuxStruct315.rel A B) := by
  rw [← N.fld_2898]
  exact ennreal_eq_lem_15 A.2 (A ⊓ B).2 inf_le_left
theorem aux_eq_lem_9990 (A B : N.L ι) : N.aux_sym_10069 A.1 - N.aux_sym_10069 B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal :=
  aux_eq_lem_10295 A.2 B.2
private theorem eq_of_matrix_lem_428 {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R} {p : Matrix κ ι R}
    {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) (X : N.toAuxStruct26.Sub ι) :
    (X.aux_sym_254 j).map j = X ⊓ AuxStruct26.Sub.aux_sym_254 p ⊥ := by
  refine AuxStruct26.Sub.ext fun x => ⟨?_, fun ⟨hx, hp⟩ => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, AuxStruct26.Sub.iff_of_matrix_lem.2 (AuxStruct26.Sub.aux_sym_334.2 (by rw [aux_sym_2966, h₄, aux_sym_2933]))⟩
  · have e : aux_sym_47 N.W j (aux_sym_47 N.W r x) = x := by
      have := aux_sym_324 (R := R) x
      rwa [← h₃, aux_eq_lem_4112, aux_sym_10662, aux_sym_10662, AuxStruct26.Sub.aux_sym_334.1 (AuxStruct26.Sub.iff_of_matrix_lem.1 hp), map_zero, add_zero] at this
    exact ⟨aux_sym_47 N.W r x, AuxStruct26.Sub.iff_of_matrix_lem.2 (e.symm ▸ hx), e⟩
theorem eq_of_matrix_lem_818 {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (j : Matrix ι μ R)
    (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1) (h₂ : p * s = 1)
    (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toAuxStruct26.Sub ι} (hA : A ∈ N.L ι) :
    N.aux_sym_10069 A = N.aux_sym_10069 (A.aux_sym_254 j) + N.aux_sym_10069 (A.map p) := by
  have hj := (N.map_mem' r j h₁).2
  have hp := (N.map_mem' p s h₂).1
  have h_step_21748 : ∀ X ∈ N.L ι, ∀ D ∈ N.L ι, D ≤ X → N.aux_sym_10069 X - N.aux_sym_10069 D =
      N.aux_sym_10069 (X.map p) - N.aux_sym_10069 (D.map p) + (N.aux_sym_10069 (X.aux_sym_254 j) - N.aux_sym_10069 (D.aux_sym_254 j)) := fun X hX D hD h => by
    rw [aux_eq_lem_6202 hX hD h, aux_eq_lem_6202 (hp X hX) (hp D hD) (AuxStruct26.Sub.aux_lem_91 p h),
      aux_eq_lem_6202 (hj X hX) (hj D hD) (AuxStruct26.Sub.aux_lem_427 j h),
      ← ENNReal.toReal_add (aux_ne_lem_217 (hp X hX) (hp D hD)) (aux_ne_lem_217 (hj X hX) (hj D hD)),
      ← N.toAuxStruct318.eq_of_matrix_lem_12 j, eq_of_matrix_lem_428 h₃ h₄, ← N.toAuxStruct318.eq_of_matrix_lem_835 p h]
  have hD := (N.L ι).inf_mem hA (N.aux_sym_2712 ι)
  have e := h_step_21748 A hA _ hD inf_le_left
  have e' := h_step_21748 _ (N.aux_sym_2712 ι) _ hD inf_le_right
  rw [AuxStruct26.Sub.aux_eq_lem_240 h₂, AuxStruct26.Sub.eq_of_matrix_lem_463 h₁, aux_eq_zero_lem_1065, aux_eq_zero_lem_1065, aux_eq_zero_lem_1065] at e'
  linarith
omit [Fintype ι] in
private theorem aux_eq_lem_1272 [DecidableEq ι] (e : κ ≃ ι) : aux_sym_10991 R e.symm * aux_sym_10991 R e = 1 := by
  rw [aux_eq_lem_16193, e.self_comp_symm, aux_eq_lem_6557]
private theorem aux_mem_lem_2710 (e : κ ≃ ι) {X : N.toAuxStruct26.Sub κ} (hX : X ∈ N.L κ) : X.aux_sym_254 (aux_sym_10991 R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (aux_eq_lem_1272 e)).2 X hX
private theorem aux_eq_lem_15637 (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, aux_mem_lem_2710 e X.2⟩).1 = (N.shift s κ X).1.aux_sym_254 (aux_sym_10991 R e) := by
  classical
  exact (N.matrix_fld s _ _ (aux_eq_lem_1272 e) X).2
private def optionDef_137 (ι J : Type) : (ι × J) ⊕ ι ≃ ι × Option J where
  toFun := Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none)
  invFun p := p.2.elim (.inr p.1) fun j => .inl (p.1, j)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_, _ | _⟩ <;> rfl
theorem aux_mem_lem_2124 {J : Type} [Fintype J] {A : J → N.toAuxStruct26.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    AuxStruct26.Sub.aux_decl_151 A ∈ N.L (ι × J) := by
  revert A
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ {A : J → N.toAuxStruct26.Sub ι}, (∀ j, A j ∈ N.L ι) → AuxStruct26.Sub.aux_decl_151 A ∈ N.L (ι × J)) ?_ ?_ ?_ J
  · intro α β _ e ih A h
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    convert aux_mem_lem_2710 ((Equiv.refl ι).prodCongr e) (ih fun a => h (e a)) using 1
    refine AuxStruct26.Sub.ext fun x => ?_
    rw [AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_sym_46, AuxStruct26.Sub.aux_sym_46]
    exact e.surjective.forall
  · intro A _
    rw [AuxStruct26.Sub.aux_eq_lem_13290 (AuxStruct26.Sub.aux_decl_151 A) (N.o.pow _)]
    exact N.aux_sym_2712 _
  · intro α _ ih A h
    convert aux_mem_lem_2710 (optionDef_137 ι α) (N.fld_1620 _ (ih fun a => h (some a)) _ (h none)) using 1
    refine AuxStruct26.Sub.ext fun x => ?_
    rw [AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_sym_46, AuxStruct26.Sub.aux_sym_46, Option.forall, and_comm]
    rfl
private theorem aux_eq_lem_6679 (e : κ ≃ ι) (U : N.toAuxStruct26.Sub Unit) : (U.pow κ).aux_sym_254 (aux_sym_10991 R e) = U.pow ι := by
  classical
  exact AuxStruct26.Sub.eq_of_matrix_lem_463 (aux_eq_lem_1272 e) U
private theorem aux_eq_lem_9232 (A : N.L Unit) : ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι := by
  have equiv : ∀ {α β : Type} [Fintype α] [Fintype β] (_ : α ≃ β),
      (∃ h : A.1.pow α ∈ N.L α, ∀ s, (N.shift s α ⟨A.1.pow α, h⟩).1 = (N.shift s Unit A).1.pow α) →
      ∃ h : A.1.pow β ∈ N.L β, ∀ s, (N.shift s β ⟨A.1.pow β, h⟩).1 = (N.shift s Unit A).1.pow β := by
    rintro α β _ _ e ⟨h, hs⟩
    refine ⟨aux_eq_lem_6679 e A.1 ▸ aux_mem_lem_2710 e h, fun s => ?_⟩
    have := aux_eq_lem_15637 s e ⟨_, h⟩
    simpa only [hs, aux_eq_lem_6679] using this
  refine Fintype.induction_empty_option (P := fun ι _ => ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact equiv e ih
  · refine ⟨?_, fun s => AuxStruct26.Sub.aux_eq_lem_13290 _ _⟩
    rw [AuxStruct26.Sub.aux_eq_lem_13290 (A.1.pow _) (N.o.pow _)]
    exact N.aux_sym_2712 _
  · rintro α _ ⟨h, hs⟩
    refine equiv (Equiv.optionEquivSumPUnit.{0} α).symm ?_
    have e : ∀ U : N.toAuxStruct26.Sub Unit, U.pow (α ⊕ Unit) = (U.pow α).aux_sym_6126 U := fun U => by
      rw [AuxStruct26.Sub.aux_eq_lem_568, AuxStruct26.Sub.aux_eq_lem_16223]
    refine ⟨e A.1 ▸ N.fld_1620 _ h _ A.2, fun s => ?_⟩
    have := N.fld_413 s ⟨_, h⟩ A
    simpa only [hs, e] using this
theorem aux_lem_26 {A : N.toAuxStruct26.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := (aux_eq_lem_9232 ⟨A, h⟩).1
end Laws
end AuxStruct262

end aux_sym_4249
