module
public import Proofs.Polynomial.PolyMatrixEnnrealDefs
import Proofs.Matrix.MatrixFilterEnnrealEqZero2
import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249 aux_sym_4249.aux_sym_10033

variable {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_mem_lem_2250 (hn : n ∈ T.L Unit) (S : M.Sub ι) : aux_sym_23 b n E S ∈ T.C ι :=
  (T.C ι).inf_mem (aux_sym_223.aux_lem_26 (T.fld_1412 Unit hn)) (T.aux_sym_7336 _ _ (b.pure S).1.1)

theorem aux_eq_lem_9087 {T : aux_sym_223} {ι : Type} [Fintype ι] {X : T.Sub ι} (hX : X ∈ T.C ι) (s t : ℝ) :
    T.aux_sym_9569 t (T.aux_sym_9569 s X) = T.aux_sym_9569 s (T.aux_sym_9569 t X) := by
  rw [← aux_sym_223.aux_lem_19528 _ _ hX, ← aux_sym_223.aux_lem_19528 _ _ hX, add_comm]

theorem aux_le_lem_7333 {T : aux_sym_223} {ι : Type} [Fintype ι] {n : T.Sub Unit} {E : ℝ}
    (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) : n.pow ι ≤ T.aux_sym_9569 (-E) (T.o.pow ι) := by
  have h_step_10594 : T.o ∈ T.C Unit := T.fld_1412 Unit aux_sym_4249.AuxNs3247.aux_mem_lem_1934
  rw [aux_sym_223.aux_lem_31648 _ h_step_10594]
  exact AuxStruct26.Sub.aux_lem_22845 h_step_23960

theorem aux_le_lem_1593 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.aux_sym_2528 S ≤ aux_sym_23 b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (AuxStruct26.Sub.aux_lem_22845 hon)) ?_
  have h := aux_sym_223.aux_sym_9837 (show -E ≤ 0 by linarith) hB.1
  rwa [aux_sym_223.aux_eq_lem_845 hB.1] at h

theorem aux_ne_lem_210 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (S : M.Sub ι) : T.rel (aux_sym_23 b n E S) (b.aux_sym_2528 S) ≠ ⊤ := by
  have h := AuxStruct318.aux_le_lem_5168 _ (inf_le_right : aux_sym_23 b n E S ≤ T.aux_sym_9569 (-E) (b.aux_sym_2528 S)) (b.aux_sym_2528 S)
  rw [aux_sym_4249.AuxNs3247.ennreal_eq_lem_13 (b.pure S).1] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem aux_eq_lem_2491 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    aux_sym_23 b n E S ⊓ T.aux_sym_9569 t (n.pow ι) = T.aux_sym_9569 t (aux_sym_23 b n E S) := by
  clear hE hon
  have hB := (b.pure S).1
  have hBC : b.aux_sym_2528 S ∈ T.C ι := hB.1
  have h_step_41472 : n.pow ι ∈ T.C ι := aux_sym_223.aux_lem_26 (T.fld_1412 Unit hn)
  have h_step_10594 : T.o.pow ι ∈ T.C ι := aux_sym_223.aux_mem_lem_2553
  have h_step_31046 : T.aux_sym_9569 (-E) (b.aux_sym_2528 S) ∈ T.C ι := T.aux_sym_7336 _ _ hBC
  have hnt : T.aux_sym_9569 t (n.pow ι) ≤ T.aux_sym_9569 (-E) (T.aux_sym_9569 t (T.o.pow ι)) := by
    rw [← aux_eq_lem_9087 h_step_10594]
    exact (aux_sym_223.aux_sym_4375 t h_step_41472 (T.aux_sym_7336 _ _ h_step_10594)).2 (aux_le_lem_7333 h_step_23960)
  have aux_sym_2202 : T.aux_sym_9569 (-E) (T.aux_sym_9569 t (b.aux_sym_2528 S)) = T.aux_sym_9569 (-E) (b.aux_sym_2528 S) ⊓ T.aux_sym_9569 (-E) (T.aux_sym_9569 t (T.o.pow ι)) := by
    rw [← hB.2.2 t ht, aux_sym_223.aux_eq_lem_5686 _ hBC (T.aux_sym_7336 _ _ h_step_10594)]
  have hmono : T.aux_sym_9569 (-E) (T.aux_sym_9569 t (b.aux_sym_2528 S)) ≤ T.aux_sym_9569 (-E) (b.aux_sym_2528 S) :=
    (aux_sym_223.aux_sym_4375 (-E) (T.aux_sym_7336 _ _ hBC) hBC).2 (T.aux_sym_2354 t ht _ hBC)
  rw [aux_sym_23, aux_sym_223.aux_eq_lem_5686 t h_step_41472 h_step_31046, aux_eq_lem_9087 hBC]
  apply le_antisymm
  · refine le_inf inf_le_right ?_
    rw [aux_sym_2202]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hnt)
  · exact le_inf (le_inf (inf_le_left.trans (T.aux_sym_2354 t ht _ h_step_41472)) (inf_le_right.trans hmono)) inf_le_left

theorem ennreal_eq_lem_29 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (aux_sym_23 b n E S) (T.aux_sym_9569 t (n.pow ι)) = ENNReal.ofReal (t * aux_sym_3844.aux_sym_6360 S) := by
  have hB := (b.pure S).1
  have hBC : b.aux_sym_2528 S ∈ T.C ι := hB.1
  have hX : aux_sym_23 b n E S ∈ T.C ι := aux_mem_lem_2250 b hn S
  have hBX : b.aux_sym_2528 S ≤ aux_sym_23 b n E S := aux_le_lem_1593 b hE hon S
  have hfin := aux_ne_lem_210 b (n := n) (E := E) S
  have h_step_10031 : T.aux_sym_9569 t (aux_sym_23 b n E S) ≤ aux_sym_23 b n E S := T.aux_sym_2354 t ht _ hX
  have hBt : T.aux_sym_9569 t (b.aux_sym_2528 S) ≤ b.aux_sym_2528 S := T.aux_sym_2354 t ht _ hBC
  have h_step_18316 : T.aux_sym_9569 t (b.aux_sym_2528 S) ≤ T.aux_sym_9569 t (aux_sym_23 b n E S) := (aux_sym_223.aux_sym_4375 t hBC hX).2 hBX
  have e1 := T.rel_add hBt hBX
  have e2 := T.rel_add h_step_18316 h_step_10031
  rw [aux_sym_223.aux_eq_lem_9031 t hX hBC, e1] at e2
  have aux_sym_7858 : T.rel (aux_sym_23 b n E S) (T.aux_sym_9569 t (n.pow ι)) = T.rel (aux_sym_23 b n E S) (T.aux_sym_9569 t (aux_sym_23 b n E S)) := by
    apply AuxStruct318.aux_eq_lem_146
    rw [aux_eq_lem_2491 b hE hn hon h_step_23960 S ht, inf_eq_right.2 h_step_10031]
  rw [aux_sym_7858, ← (b.pure S).2, ← aux_sym_4249.AuxNs3247.ennreal_eq_lem_19 hB t]
  rw [add_comm (T.rel (aux_sym_23 b n E S) (T.aux_sym_9569 t (aux_sym_23 b n E S)))] at e2
  exact ((ENNReal.add_right_inj hfin).1 e2).symm

theorem aux_lem_12850 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o)
    (S : M.Sub ι) :
    T.rel (aux_sym_23 b n E S) (b.aux_sym_2528 S) ≠ ⊤ ∧ T.aux_sym_6907 (b.aux_sym_2528 S) n = (T.rel (aux_sym_23 b n E S) (b.aux_sym_2528 S)).toReal := by
  refine ⟨aux_ne_lem_210 b S, ?_⟩
  rw [aux_sym_223.aux_eq_lem_8850 (b.pure S).1 hn h_step_23960]
  exact aux_sym_4249.AuxNs3247.aux_eq_lem_499 (aux_le_lem_1593 b hE hon S)

end aux_sym_9833.Field.AuxNs4887
