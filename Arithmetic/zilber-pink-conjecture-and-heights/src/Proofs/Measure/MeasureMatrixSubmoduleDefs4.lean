module

public import Proofs.Measure.MeasureMatrixTendstoLe8
public import Proofs.Measure.MeasureFilterDist31
import Proofs.Matrix.MatrixEnnrealCardLe2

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
  aux_sym_10104 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A ⊓ B.aux_sym_254 t ∈ L ι
  matrix_fld_12 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R),
    t * s = 1 → (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.aux_sym_254 s ∈ L κ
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
  matrix_fld : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R)
    (s : Matrix ι κ R) (h : t * s = 1) (A : L ι),
    (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.aux_sym_254 s
  fld_413 : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, fld_1620 A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.aux_sym_6126 (shift r κ B).1

namespace AuxStruct262
variable {R : Type} [CommRing R] (N : AuxStruct262.{u} R) (ι : Type) [Fintype ι]
def aux_sym_10069 {ι : Type} [Fintype ι] (A : N.toAuxStruct26.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal

theorem aux_eq_zero_lem_1065 : N.aux_sym_10069 (N.o.pow ι) = 0 := sub_self _
section Basic
variable {N ι} {A B : N.toAuxStruct26.Sub ι}

private theorem aux_ne_lem_217 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩)
    (N.aux_le_lem_7259 A (N.o.pow ι) B)

private theorem aux_eq_lem_13268 {D : N.toAuxStruct26.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι)
    (hD : D ∈ N.L ι) (h : D ≤ A) (h' : D ≤ B) :
    (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hI : A ⊓ B ∈ N.L ι := (N.L ι).infClosed hA hB
  have e1 := N.rel_add (le_inf h h') (inf_le_left : A ⊓ B ≤ A)
  have e2 := N.rel_add (le_inf h h') (inf_le_right : A ⊓ B ≤ B)
  rw [N.fld_2898] at e1
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm]; exact N.fld_2898 B A] at e2
  rw [e1, e2, ENNReal.toReal_add (aux_ne_lem_217 hA hB) (aux_ne_lem_217 hI hD),
    ENNReal.toReal_add (aux_ne_lem_217 hB hA) (aux_ne_lem_217 hI hD)]
  ring

private theorem aux_eq_lem_10295 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.aux_sym_10069 A - N.aux_sym_10069 B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have hO := N.aux_sym_2712 ι
  have hD : A ⊓ B ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed ((N.L ι).infClosed hA hB) hO
  unfold aux_sym_10069
  linarith [aux_eq_lem_13268 hA hO hD (inf_le_left.trans inf_le_left) inf_le_right,
    aux_eq_lem_13268 hB hO hD (inf_le_left.trans inf_le_right) inf_le_right,
    aux_eq_lem_13268 hA hB hD (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]

private theorem aux_eq_lem_6202 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.aux_sym_10069 A - N.aux_sym_10069 B = (N.rel A B).toReal := by
  rw [aux_eq_lem_10295 hA hB, N.aux_sym_7315 h, ENNReal.toReal_zero, sub_zero]

private theorem ennreal_eq_lem_15 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.aux_sym_10069 A - N.aux_sym_10069 B) := by
  rw [aux_eq_lem_6202 hA hB h, ENNReal.ofReal_toReal (aux_ne_lem_217 hA hB)]

private theorem aux_lem_18303 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])

private theorem card_eq_lem_137 {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.aux_sym_10069 (N.shift s ι A).1 = N.aux_sym_10069 A.1 + s * Fintype.card ι := by
  obtain ⟨hle, hrel⟩ := N.fld_1308 s ι hs
  have h := aux_eq_lem_6202 (N.shift s ι ⟨_, N.aux_sym_2712 ι⟩).2 (N.aux_sym_2712 ι) hle
  rw [hrel, ENNReal.toReal_ofReal (by positivity)] at h
  have h1 := aux_eq_lem_10295 (N.shift s ι A).2 (N.shift s ι ⟨_, N.aux_sym_2712 ι⟩).2
  rw [N.fld_217, N.fld_217, ← aux_eq_lem_10295 A.2 (N.aux_sym_2712 ι)] at h1
  linarith [aux_eq_zero_lem_1065 N ι]
end Basic

variable {N ι} in
theorem aux_eq_lem_6610 (A B : N.L ι) :
    N.aux_sym_10069 (A ⊔ B).1 + N.aux_sym_10069 (A ⊓ B).1 = N.aux_sym_10069 A.1 + N.aux_sym_10069 B.1 := by
  have h1 := aux_eq_lem_6202 (A ⊔ B).2 A.2 (le_sup_left : A ≤ A ⊔ B)
  have h2 := aux_eq_lem_6202 B.2 (A ⊓ B).2 (inf_le_right : A ⊓ B ≤ B)
  erw [N.aux_eq_lem_3497, ← N.fld_2898 B.1, inf_comm] at h1
  linarith [h1.trans h2.symm]

theorem aux_lem_13520 : StrictMono fun A : N.L ι => N.aux_sym_10069 A.1 := by
  intro A B hAB
  have := ENNReal.toReal_pos (fun h0 => hAB.not_ge (N.strict h0)) (aux_ne_lem_217 B.2 A.2)
  dsimp only
  linarith [aux_eq_lem_6202 B.2 A.2 hAB.le]

theorem tendsto_nhds_le_lem_12 (a : ℕ → N.L ι) (h : Monotone a)
    (hb : BddAbove (Set.range fun n => N.aux_sym_10069 (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.aux_sym_10069 (a n).1) atTop (𝓝 (N.aux_sym_10069 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a n).1 (a 0).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.aux_sym_10069 (a 0).1)) (iSup_le fun n =>
      (ennreal_eq_lem_15 (a n).2 (a 0).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, aux_sym_4104⟩ := N.complete.up (fun n => (a n).1) h hsup
  have h_step_27164 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using aux_sym_4104)
  refine ⟨⟨B, h_step_27164⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.aux_sym_10069 B)).sub
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp aux_sym_4104) using 2
  · simp [← aux_eq_lem_6202 h_step_27164 (a _).2 (N.strict (hB1 _))]
  · simp

theorem tendsto_nhds_le_lem (a : ℕ → N.L ι) (h : Antitone a)
    (hb : BddBelow (Set.range fun n => N.aux_sym_10069 (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.aux_sym_10069 (a n).1) atTop (𝓝 (N.aux_sym_10069 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a 0).1 (a n).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.aux_sym_10069 (a 0).1 - C)) (iSup_le fun n =>
      (ennreal_eq_lem_15 (a 0).2 (a n).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, aux_sym_4104⟩ := N.complete.down (fun n => (a n).1) h hsup
  have h_step_27164 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using aux_sym_4104)
  refine ⟨⟨B, h_step_27164⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.aux_sym_10069 B)).add
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp aux_sym_4104) using 2
  · simp [← aux_eq_lem_6202 (a _).2 h_step_27164 (N.strict (hB1 _))]
  · simp

theorem aux_eq_lem_10937 (s : ℝ) (A : N.L ι) :
    N.aux_sym_10069 (N.shift s ι A).1 = N.aux_sym_10069 A.1 + s * Fintype.card ι := by
  rcases le_or_gt 0 s with hs | hs
  · exact card_eq_lem_137 hs A
  · have h := card_eq_lem_137 (neg_nonneg.2 hs.le) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, aux_lem_18303] at h
    linarith

instance : AuxNs3889 (N.L ι) where
  val A := N.aux_sym_10069 A.1
  aux_sym_4634 := aux_eq_lem_6610
  strict := aux_lem_13520 N ι
  up := tendsto_nhds_le_lem_12 N ι
  down := tendsto_nhds_le_lem N ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  aux_sym_5165 := aux_eq_lem_10937 N ι
  base := ⟨_, N.aux_sym_2712 ι⟩
  aux_sym_9225 := aux_eq_zero_lem_1065 N ι
  fld_2838 s hs := (N.fld_1308 s ι hs).1

abbrev X := AuxNs423 (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]

theorem aux_ne_lem_71 (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := aux_ne_lem_217 A.2 B.2

theorem ennreal_eq_lem_27 (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (AuxStruct315.rel A B) :=
  (N.fld_2898 A.1 B.1).symm.trans (ennreal_eq_lem_15 A.2 (A ⊓ B).2 inf_le_left)

theorem aux_eq_lem_9990 (A B : N.L ι) :
    N.aux_sym_10069 A.1 - N.aux_sym_10069 B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal := aux_eq_lem_10295 A.2 B.2

private theorem eq_of_matrix_lem_428 {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R}
    {p : Matrix κ ι R} {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1)
    (h₄ : p * j = 0) (X : N.toAuxStruct26.Sub ι) : (X.aux_sym_254 j).map j = X ⊓ AuxStruct26.Sub.aux_sym_254 p ⊥ := by
  rw [AuxStruct26.Sub.aux_eq_lem_36, inf_comm]
  congr 1
  refine le_antisymm ?_ (AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => ?_)
  · rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_eq_lem_255, h₄, AuxStruct26.Sub.matrix_eq_lem]
  · have hp : aux_sym_47 N.W p x = 0 := by simpa using AuxStruct26.Sub.iff_of_matrix_lem.1 hx
    refine AuxStruct26.Sub.aux_sym_206.2 ⟨aux_sym_47 N.W r x, by simp, ?_⟩
    simpa [aux_eq_lem_4112, aux_sym_10662, hp] using   congrArg (fun t => aux_sym_47 N.W t x) h₃

private theorem eq_of_matrix_lem_356 [DecidableEq κ] {p : Matrix κ ι R} {s : Matrix ι κ R}
    (h : p * s = 1) (U : N.toAuxStruct26.Sub Unit) : (U.pow ι).map p = U.pow κ := by
  refine le_antisymm (AuxStruct26.Sub.aux_iff_lem_16.2 fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
    rw [AuxStruct26.Sub.aux_lem_614] at hx ⊢
    refine fun k => ?_
    convert Submodule.sum_mem (t := Finset.univ) _ fun i _ => Submodule.smul_mem _ (p k i) (hx i)
      using 1
    funext u
    simp [aux_sym_9294, Finset.sum_apply]
  · calc U.pow κ = ((U.pow κ).map s).map p := by rw [AuxStruct26.Sub.aux_eq_lem_195, h, AuxStruct26.Sub.aux_lem_78]
      _ ≤ (U.pow ι).map p :=
        AuxStruct26.Sub.aux_lem_91 p (AuxStruct26.Sub.iff_of_matrix_lem_7.2 (AuxStruct26.Sub.eq_of_matrix_lem_463 h U).ge)

theorem eq_of_matrix_lem_818 {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (j : Matrix ι μ R) (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1)
    (h₂ : p * s = 1) (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toAuxStruct26.Sub ι}
    (hA : A ∈ N.L ι) : N.aux_sym_10069 A = N.aux_sym_10069 (A.aux_sym_254 j) + N.aux_sym_10069 (A.map p) := by
  have hO := N.aux_sym_2712 ι
  have hD : A ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed hA hO
  have hj : ∀ {X}, X ∈ N.L ι → X.aux_sym_254 j ∈ N.L μ := fun hX => (N.map_mem' r j h₁).2 _ hX
  have hp : ∀ {X}, X ∈ N.L ι → X.map p ∈ N.L κ := fun hX => (N.map_mem' p s h₂).1 _ hX
  have key : ∀ {X}, X ∈ N.L ι → A ⊓ N.o.pow ι ≤ X → (N.rel X (A ⊓ N.o.pow ι)).toReal =
      (N.aux_sym_10069 (X.map p) - N.aux_sym_10069 ((A ⊓ N.o.pow ι).map p)) +
        (N.aux_sym_10069 (X.aux_sym_254 j) - N.aux_sym_10069 ((A ⊓ N.o.pow ι).aux_sym_254 j)) := by
    intro X hX hle
    rw [aux_eq_lem_6202 (hp hX) (hp hD) (AuxStruct26.Sub.aux_lem_91 p hle),
      aux_eq_lem_6202 (hj hX) (hj hD) (AuxStruct26.Sub.aux_lem_427 j hle),
      ← ENNReal.toReal_add (aux_ne_lem_217 (hp hX) (hp hD)) (aux_ne_lem_217 (hj hX) (hj hD)),
      N.eq_of_matrix_lem_835 p hle, ← eq_of_matrix_lem_428 h₃ h₄, N.eq_of_matrix_lem_12 j]
  have h_step_25412 := key hO inf_le_right
  rw [eq_of_matrix_lem_356 h₂, AuxStruct26.Sub.eq_of_matrix_lem_463 h₁, aux_eq_zero_lem_1065, aux_eq_zero_lem_1065] at h_step_25412
  linarith [aux_eq_zero_lem_1065 N ι, key hA inf_le_left,
    (aux_eq_lem_10295 hA hO).trans (aux_eq_lem_13268 hA hO hD inf_le_left inf_le_right)]

private theorem aux_mem_lem_2710 (e : κ ≃ ι) {X : N.toAuxStruct26.Sub κ} (hX : X ∈ N.L κ) :
    X.aux_sym_254 (aux_sym_10991 R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' (aux_sym_10991 R e.symm) (aux_sym_10991 R e)
    (by rw [aux_eq_lem_16193, Equiv.self_comp_symm, aux_eq_lem_6557])).2 X hX

private theorem aux_mem_lem_450 {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J')
    (h : ∀ A : J → N.toAuxStruct26.Sub ι, (∀ j, A j ∈ N.L ι) → AuxStruct26.Sub.aux_decl_151 A ∈ N.L (ι × J))
    (A : J' → N.toAuxStruct26.Sub ι) (hA : ∀ j, A j ∈ N.L ι) : AuxStruct26.Sub.aux_decl_151 A ∈ N.L (ι × J') := by
  convert aux_mem_lem_2710 ((Equiv.refl ι).prodCongr e) (h (A ∘ e) fun j => hA (e j)) using 1
  ext x
  simp [AuxStruct26.Sub.aux_sym_46, Function.comp_def, e.forall_congr_left]

private theorem option_mem_lem {J : Type} [Fintype J]
    (h : ∀ A : J → N.toAuxStruct26.Sub ι, (∀ j, A j ∈ N.L ι) → AuxStruct26.Sub.aux_decl_151 A ∈ N.L (ι × J))
    (A : Option J → N.toAuxStruct26.Sub ι) (hA : ∀ j, A j ∈ N.L ι) :
    AuxStruct26.Sub.aux_decl_151 A ∈ N.L (ι × Option J) := by
  convert aux_mem_lem_2710 (((Equiv.refl ι).prodCongr (Equiv.optionEquivSumPUnit.{0} J)).trans
    ((Equiv.prodSumDistrib ι J PUnit).trans ((Equiv.refl _).sumCongr (Equiv.prodPUnit ι)))).symm
    (N.fld_1620 _ (h (A ∘ some) fun j => hA _) _ (hA none)) using 1
  ext x
  rw [AuxStruct26.Sub.aux_sym_46, AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_sym_46]
  simp [Option.forall, and_comm]

theorem aux_mem_lem_2124 {J : Type} [Fintype J] {A : J → N.toAuxStruct26.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    AuxStruct26.Sub.aux_decl_151 A ∈ N.L (ι × J) := by
  refine Fintype.induction_empty_option (P := fun J [Fintype J] => ∀ A : J → N.toAuxStruct26.Sub ι,
    (∀ j, A j ∈ N.L ι) → AuxStruct26.Sub.aux_decl_151 A ∈ N.L (ι × J)) ?_ ?_ (fun _ => option_mem_lem) J A h
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    exact aux_mem_lem_450 e h
  · intro A _
    convert N.aux_sym_2712 (ι × PEmpty) using 1
    ext x
    simp [Subsingleton.elim x 0, zero_mem]

theorem aux_lem_26 {A : N.toAuxStruct26.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := by
  convert aux_mem_lem_2710 (Equiv.punitProd ι) (aux_mem_lem_2124 (J := ι) fun _ => h) using 1
  ext x
  rw [AuxStruct26.Sub.aux_lem_614, AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_sym_46]
  rfl
end Laws
end AuxStruct262

end aux_sym_4249
