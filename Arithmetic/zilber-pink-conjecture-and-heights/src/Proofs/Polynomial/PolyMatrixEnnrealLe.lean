module
public import Proofs.General.EnnrealMem
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq12
public import Proofs.Matrix.MatrixEnnrealEq3
public import Proofs.Polynomial.PolyMatrixFinsetEq2
import Proofs.Matrix.MatrixFilterEnnrealEqZero2
import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249 aux_sym_4249.aux_sym_10033

variable {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

namespace AuxNs5809

theorem aux_le_lem_1593 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.aux_sym_2528 S ≤ aux_sym_23 b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (AuxStruct26.Sub.aux_lem_22845 hon)) ?_
  have h := aux_sym_223.aux_sym_9837 (show -E ≤ 0 by linarith) hB.1
  rwa [aux_sym_223.aux_eq_lem_845 hB.1] at h

theorem aux_le_lem_6796 {T : aux_sym_223} {E : ℝ} (hE : 0 ≤ E) : T.o ≤ T.aux_sym_9569 (-E) T.o := by
  have h_step_10594 : T.o ∈ T.C Unit := T.fld_1412 Unit aux_sym_4249.AuxNs3247.aux_mem_lem_1934
  have h := aux_sym_223.aux_sym_9837 (show -E ≤ 0 by linarith) h_step_10594
  rwa [aux_sym_223.aux_eq_lem_845 h_step_10594] at h

theorem aux_le_lem_6735 {T : aux_sym_223} {n : T.Sub Unit} {E : ℝ} (aux_sym_10309 : n ∈ T.C Unit) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) :
    T.aux_sym_9569 E n ≤ T.o := by
  have h_step_10594 : T.o ∈ T.C Unit := T.fld_1412 Unit aux_sym_4249.AuxNs3247.aux_mem_lem_1934
  have h := (aux_sym_223.aux_sym_4375 E aux_sym_10309 (T.aux_sym_7336 _ _ h_step_10594)).2 h_step_23960
  rwa [← aux_sym_223.aux_lem_19528 _ _ h_step_10594, add_neg_cancel, aux_sym_223.aux_eq_lem_845 h_step_10594] at h

theorem aux_sym_3433 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T) (n : T.Sub Unit)
    (E : ℝ) {ι : Type} [Fintype ι] {S S' : M.Sub ι} (h : S ≤ S') : aux_sym_23 b n E S ≤ aux_sym_23 b n E S' :=
  inf_le_inf_left _ ((aux_sym_223.aux_sym_4375 (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.aux_sym_2528.monotone h))

theorem aux_le_lem_3494 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T)
    {n : T.Sub Unit} (E : ℝ) {ι : Type} [Fintype ι] (hon : T.o ≤ n) (S : M.Sub ι) :
    aux_sym_23 b T.o E S ≤ aux_sym_23 b n E S :=
  inf_le_inf_right _ (AuxStruct26.Sub.aux_lem_22845 hon)

theorem aux_le_lem_5826 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) (S : M.Sub ι) : T.aux_sym_9569 E (aux_sym_23 b n E S) ≤ aux_sym_23 b T.o E S := by
  have aux_sym_10309 : n ∈ T.C Unit := T.fld_1412 Unit hn
  rw [← aux_eq_lem_2491 b hE hn hon h_step_23960 S hE]
  refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans inf_le_right)
  rw [aux_sym_223.aux_lem_31648 _ aux_sym_10309]
  exact AuxStruct26.Sub.aux_lem_22845 (aux_le_lem_6735 aux_sym_10309 h_step_23960)

theorem ennreal_eq_lem_10 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (aux_sym_23 b n E S) (T.aux_sym_9569 t (aux_sym_23 b n E S)) = ENNReal.ofReal (t * aux_sym_3844.aux_sym_6360 S) := by
  rw [← ennreal_eq_lem_29 b hE hn hon h_step_23960 S ht]
  apply AuxStruct318.aux_eq_lem_146
  rw [aux_eq_lem_2491 b hE hn hon h_step_23960 S ht, inf_eq_right.2 (T.aux_sym_2354 t ht _ (aux_mem_lem_2250 b hn S))]

theorem aux_ne_lem_51 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) (S : M.Sub ι) : T.rel (aux_sym_23 b n E S) (aux_sym_23 b T.o E S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [ennreal_eq_lem_10 b hE hn hon h_step_23960 S hE]; exact ENNReal.ofReal_ne_top)
    (AuxStruct318.aux_le_lem_9646 _ _ (aux_le_lem_5826 b hE hn hon h_step_23960 S))

theorem matrix_eq_lem_166 (u : ℤ) (N : ℕ) : ∃ s : Matrix (Fin N) (Fin (N + 1)) ℤ, s * auxDef_4167 (1 : ℤ) (-u) N = 1 := by
  refine ⟨polyMatrixCoeffDef_13 (polyProdDef_10 u 1 1) N (N + 1), ?_⟩
  have h := (aux_eq_zero_lem_1537 u 1 1 N).2.2.1
  have hq : polyMatrixCoeffDef_3 (polyProdDef_10 u 1 1) N (N + 1) = auxDef_4167 (1 : ℤ) (-u) N := by
    have hp : polyProdDef_10 u 1 1 = Polynomial.X - Polynomial.C u := by simp [polyProdDef_10]
    ext r i
    rw [hp]
    simp only [polyMatrixCoeffDef_3, auxDef_4167, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← pow_succ',
      Polynomial.coeff_X_pow]
    split_ifs <;> simp_all
  rw [hq] at h
  exact h

theorem aux_lem_25745 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o)
    (G : AuxNs427 M) (N : ℕ) (u : ℤ) :
    aux_sym_23 b n E (G.S (N + 1)) ⊓ (⊥ : T.Sub Unit).aux_sym_254 (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) =
      (aux_sym_23 b n E (G.S N)).map (auxDef_4167 (1 : ℤ) (-u) N) := by
  obtain ⟨s, hs⟩ := matrix_eq_lem_166 u N
  rw [eq_of_matrix_lem_508 b hE hn, G.aux_sym_9817 N u, eq_of_matrix_lem_154 b hE hn hon h_step_23960 _ s hs]

theorem aux_lem_32665 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o)
    (G : AuxNs427 M) (N : ℕ) (u : ℤ) :
    T.rel (aux_sym_23 b n E (G.S (N + 1))) (aux_sym_23 b T.o E (G.S (N + 1))) =
      T.rel ((aux_sym_23 b n E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)))
          ((aux_sym_23 b T.o E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1))) +
        T.rel (aux_sym_23 b n E (G.S N)) (aux_sym_23 b T.o E (G.S N)) := by
  obtain ⟨s, hs⟩ := matrix_eq_lem_166 u N
  rw [eq_of_matrix_lem_835 (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) (aux_le_lem_3494 b E hon _),
    aux_lem_25745 b hE hn hon h_step_23960 G N u,
    aux_lem_25745 b hE aux_sym_4249.AuxNs3247.aux_mem_lem_1934 le_rfl (aux_le_lem_6796 hE) G N u, of_matrix_lem_44 _ s hs]

theorem ennreal_eq_lem_24 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o)
    (G : AuxNs427 M) (N : ℕ) (u : ℤ) :
    T.rel ((aux_sym_23 b n E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)))
        ((T.aux_sym_9569 E (aux_sym_23 b n E (G.S (N + 1)))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1))) +
      ENNReal.ofReal (E * aux_sym_3844.aux_sym_6360 (G.S N)) = ENNReal.ofReal (E * aux_sym_3844.aux_sym_6360 (G.S (N + 1))) := by
  obtain ⟨s, hs⟩ := matrix_eq_lem_166 u N
  have hXC : aux_sym_23 b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := aux_mem_lem_2250 b hn _
  have h_step_26734 : aux_sym_23 b n E (G.S N) ∈ T.C (Fin N) := aux_mem_lem_2250 b hn _
  have h1 := eq_of_matrix_lem_835 (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) (T.aux_sym_2354 E hE _ hXC)
  have hk : T.aux_sym_9569 E (aux_sym_23 b n E (G.S (N + 1))) ⊓ (⊥ : T.Sub Unit).aux_sym_254 (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) =
      (T.aux_sym_9569 E (aux_sym_23 b n E (G.S N))).map (auxDef_4167 (1 : ℤ) (-u) N) := by
    rw [← aux_sym_223.aux_sym_10593 E _ h_step_26734, ← aux_lem_25745 b hE hn hon h_step_23960 G N u]
    have e := aux_sym_223.eq_of_matrix_lem_327 E (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) hXC (T.bot_mem' Unit)
    rw [aux_sym_223.aux_eq_lem_13946] at e
    exact e.symm
  rw [hk, aux_lem_25745 b hE hn hon h_step_23960 G N u, of_matrix_lem_44 _ s hs, ennreal_eq_lem_10 b hE hn hon h_step_23960 _ hE,
    ennreal_eq_lem_10 b hE hn hon h_step_23960 _ hE] at h1
  exact h1.symm

theorem ennreal_eq_lem_16 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o)
    (G : AuxNs427 M) (N : ℕ) (u : ℤ) :
    T.rel (aux_sym_23 b n E (G.fib u))
        ((aux_sym_23 b n E (G.S N)).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) N) ⊔ T.aux_sym_9569 E (aux_sym_23 b n E (G.fib u))) +
      T.rel ((aux_sym_23 b n E (G.S N)).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) N)) (T.aux_sym_9569 E n) = ENNReal.ofReal (E * G.rk) := by
  have h_step_42742 : (aux_sym_23 b n E (G.S N)).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) N) ≤ aux_sym_23 b n E (G.fib u) :=
    (le_of_matrix_lem_148 b hE hn _ _).trans (aux_sym_3433 b n E (G.aux_sym_8785 N u))
  have hXC : aux_sym_23 b n E (G.fib u) ∈ T.C Unit := aux_mem_lem_2250 b hn _
  have hpX := T.aux_sym_2354 E hE _ hXC
  have e := T.rel_add (le_sup_right : T.aux_sym_9569 E (aux_sym_23 b n E (G.fib u)) ≤
    (aux_sym_23 b n E (G.S N)).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) N) ⊔ T.aux_sym_9569 E (aux_sym_23 b n E (G.fib u))) (sup_le h_step_42742 hpX)
  rw [ennreal_eq_lem_10 b hE hn hon h_step_23960 _ hE, G.aux_sym_5305, AuxStruct318.aux_eq_lem_15046] at e
  rw [e]
  congr 1
  apply AuxStruct318.aux_eq_lem_146
  rw [← aux_eq_lem_2491 b hE hn hon h_step_23960 _ hE, aux_sym_223.aux_eq_lem_16223, ← inf_assoc, inf_eq_left.2 h_step_42742]

end AuxNs5809

open AuxNs5809 in
theorem aux_lem_20450 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) (G : AuxNs427 M) (N : ℕ) (u : ℤ) :
    auxDef_14014 b n E (G.S (N + 1)) - auxDef_14014 b n E (G.S N) - aux_sym_358 b T.o E G (N + 1) u E ≤
        T.aux_sym_6907 (b.aux_sym_2528 (G.fib u)) n ∧
      T.aux_sym_6907 (b.aux_sym_2528 (G.fib u)) n ≤
        auxDef_14014 b n E (G.S (N + 1)) - auxDef_14014 b n E (G.S N) + aux_sym_358 b n E G (N + 1) u E := by
  classical
  have h_step_31796 : T.o ∈ T.L Unit := aux_sym_4249.AuxNs3247.aux_mem_lem_1934
  have h_step_29386 : T.o ≤ T.aux_sym_9569 (-E) T.o := aux_le_lem_6796 hE
  have hrk : 0 ≤ G.rk := by rw [← G.aux_sym_5305 u]; unfold aux_sym_3844.aux_sym_6360; exact ENNReal.toReal_nonneg
  have h_step_52888 : 0 ≤ E * G.rk := mul_nonneg hE hrk
  have h_step_36098 : T.aux_sym_6907 (b.aux_sym_2528 (G.fib u)) n =
      (T.rel (aux_sym_23 b n E (G.fib u)) (aux_sym_23 b T.o E (G.fib u))).toReal := by
    have h0 := aux_lem_12850 b hE h_step_31796 le_rfl h_step_29386 (G.fib u)
    rw [aux_sym_223.aux_eq_zero_lem_824 (b.pure _).1] at h0
    have hz : T.rel (aux_sym_23 b T.o E (G.fib u)) (b.aux_sym_2528 (G.fib u)) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0.2.symm with h | h
      · exact h
      · exact absurd h h0.1
    have hY : aux_sym_23 b T.o E (G.fib u) = b.aux_sym_2528 (G.fib u) := le_antisymm (T.strict hz) (aux_le_lem_1593 b hE le_rfl _)
    rw [(aux_lem_12850 b hE hn hon h_step_23960 (G.fib u)).2, hY]
  have hXC : aux_sym_23 b n E (G.fib u) ∈ T.C Unit := aux_mem_lem_2250 b hn _
  have h_step_16762 : aux_sym_23 b T.o E (G.fib u) ∈ T.C Unit := aux_mem_lem_2250 b h_step_31796 _
  have h_step_5366 : aux_sym_23 b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := aux_mem_lem_2250 b hn _
  have h_step_55480 : (aux_sym_23 b n E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) ∈ T.C Unit :=
    T.matrix_fld_28 _ _ h_step_5366
  have h_step_46292 : T.aux_sym_9569 E (aux_sym_23 b n E (G.fib u)) ≤ aux_sym_23 b T.o E (G.fib u) := aux_le_lem_5826 b hE hn hon h_step_23960 _
  have hYX : aux_sym_23 b T.o E (G.fib u) ≤ aux_sym_23 b n E (G.fib u) := aux_le_lem_3494 b E hon _
  have h_step_23735 : (aux_sym_23 b n E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) ≤ aux_sym_23 b n E (G.fib u) :=
    (le_of_matrix_lem_148 b hE hn _ _).trans (aux_sym_3433 b n E (G.aux_sym_8785 (N + 1) u))
  have h_step_11136 : (aux_sym_23 b T.o E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) ≤ aux_sym_23 b T.o E (G.fib u) :=
    (le_of_matrix_lem_148 b hE h_step_31796 _ _).trans (aux_sym_3433 b T.o E (G.aux_sym_8785 (N + 1) u))
  have h_step_45191 : (aux_sym_23 b T.o E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (aux_sym_23 b n E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) :=
    AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_3494 b E hon _)
  have h_step_35561 : (T.aux_sym_9569 E (aux_sym_23 b n E (G.S (N + 1)))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (aux_sym_23 b T.o E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) :=
    AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_5826 b hE hn hon h_step_23960 _)
  have h_step_6523 : (T.aux_sym_9569 E (aux_sym_23 b n E (G.S (N + 1)))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      T.aux_sym_9569 E (aux_sym_23 b n E (G.fib u)) := by
    rw [← aux_sym_223.aux_sym_10593 E _ h_step_5366]
    exact (aux_sym_223.aux_sym_4375 E h_step_55480 hXC).2 h_step_23735
  have h_step_41786 : T.aux_sym_9569 E (aux_sym_23 b T.o E (G.fib u)) ≤ T.aux_sym_9569 E (aux_sym_23 b n E (G.fib u)) :=
    (aux_sym_223.aux_sym_4375 E h_step_16762 hXC).2 hYX
  have aux_sym_4354 := aux_lem_32665 b hE hn hon h_step_23960 G N u
  have aux_sym_4641 := aux_ne_lem_51 b hE hn hon h_step_23960 (G.S (N + 1))
  have h_step_48382 := aux_ne_lem_51 b hE hn hon h_step_23960 (G.S N)
  rw [aux_sym_4354] at aux_sym_4641
  have hg := (ENNReal.add_ne_top.1 aux_sym_4641).1
  have h_step_37178 : auxDef_14014 b n E (G.S (N + 1)) - auxDef_14014 b n E (G.S N) =
      (T.rel ((aux_sym_23 b n E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)))
        ((aux_sym_23 b T.o E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)))).toReal := by
    unfold auxDef_14014
    rw [aux_sym_4354, ENNReal.toReal_add hg h_step_48382]
    ring
  have aux_sym_10335 := ennreal_eq_lem_16 b hE hn hon h_step_23960 G (N + 1) u
  have aux_sym_4995 := ennreal_eq_lem_16 b hE h_step_31796 le_rfl h_step_29386 G (N + 1) u
  have h3 := ENNReal.add_ne_top.1 (aux_sym_10335 ▸ ENNReal.ofReal_ne_top)
  have h4 := ENNReal.add_ne_top.1 (aux_sym_4995 ▸ ENNReal.ofReal_ne_top)
  have aux_sym_1252 := congrArg ENNReal.toReal aux_sym_10335
  rw [ENNReal.toReal_add h3.1 h3.2, ENNReal.toReal_ofReal h_step_52888] at aux_sym_1252
  have aux_sym_8663 := congrArg ENNReal.toReal aux_sym_4995
  rw [ENNReal.toReal_add h4.1 h4.2, ENNReal.toReal_ofReal h_step_52888] at aux_sym_8663
  have h_step_27676 : aux_sym_358 b n E G (N + 1) u E = E * G.rk -
      (T.rel ((aux_sym_23 b n E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1))) (T.aux_sym_9569 E n)).toReal := rfl
  have h_step_5211 : aux_sym_358 b T.o E G (N + 1) u E = E * G.rk -
      (T.rel ((aux_sym_23 b T.o E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1))) (T.aux_sym_9569 E T.o)).toReal := rfl
  have aux_sym_3149 : T.rel (aux_sym_23 b n E (G.fib u)) (aux_sym_23 b T.o E (G.fib u)) ≤
      T.rel (aux_sym_23 b n E (G.fib u))
          ((aux_sym_23 b n E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.aux_sym_9569 E (aux_sym_23 b n E (G.fib u))) +
        T.rel ((aux_sym_23 b n E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)))
          ((aux_sym_23 b T.o E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (AuxStruct318.aux_le_lem_7259 _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((aux_sym_23 b n E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            aux_sym_23 b T.o E (G.fib u)) (aux_sym_23 b T.o E (G.fib u)) :=
          AuxStruct318.aux_le_lem_5168 _ (sup_le_sup_left h_step_46292 _) _
      _ = _ := AuxStruct318.aux_eq_lem_15046 _ _ _
      _ ≤ _ := AuxStruct318.aux_le_lem_9646 _ _ h_step_11136
  have aux_sym_1726 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3.1, hg⟩) aux_sym_3149
  rw [ENNReal.toReal_add h3.1 hg] at aux_sym_1726
  have aux_sym_6763 := T.rel_add h_step_46292 hYX
  rw [ennreal_eq_lem_10 b hE hn hon h_step_23960 _ hE, G.aux_sym_5305] at aux_sym_6763
  have aux_sym_10106 := ENNReal.add_ne_top.1 (aux_sym_6763 ▸ ENNReal.ofReal_ne_top)
  have aux_sym_9842 := congrArg ENNReal.toReal aux_sym_6763
  rw [ENNReal.toReal_add aux_sym_10106.1 aux_sym_10106.2, ENNReal.toReal_ofReal h_step_52888] at aux_sym_9842
  have aux_sym_10504 := ennreal_eq_lem_24 b hE hn hon h_step_23960 G N u
  have h_step_42554 := ENNReal.add_ne_top.1 (aux_sym_10504 ▸ ENNReal.ofReal_ne_top)
  have h_step_25970 := congrArg ENNReal.toReal aux_sym_10504
  rw [ENNReal.toReal_add h_step_42554.1 h_step_42554.2, ENNReal.toReal_ofReal (mul_nonneg hE (by unfold aux_sym_3844.aux_sym_6360; exact ENNReal.toReal_nonneg)),
    ENNReal.toReal_ofReal (mul_nonneg hE (by unfold aux_sym_3844.aux_sym_6360; exact ENNReal.toReal_nonneg))] at h_step_25970
  have aux_sym_5753 := T.rel_add h_step_35561 h_step_45191
  have h_step_256 := ENNReal.add_ne_top.1 (aux_sym_5753 ▸ h_step_42554.1)
  have h_step_47472 := congrArg ENNReal.toReal aux_sym_5753
  rw [ENNReal.toReal_add h_step_256.1 h_step_256.2] at h_step_47472
  have aux_sym_8298 : T.rel (aux_sym_23 b T.o E (G.fib u)) (T.aux_sym_9569 E (aux_sym_23 b n E (G.fib u))) ≤
      T.rel (aux_sym_23 b T.o E (G.fib u))
          ((aux_sym_23 b T.o E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.aux_sym_9569 E (aux_sym_23 b T.o E (G.fib u))) +
        T.rel ((aux_sym_23 b T.o E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)))
          ((T.aux_sym_9569 E (aux_sym_23 b n E (G.S (N + 1)))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (AuxStruct318.aux_le_lem_7259 _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((aux_sym_23 b T.o E (G.S (N + 1))).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            T.aux_sym_9569 E (aux_sym_23 b n E (G.fib u))) (T.aux_sym_9569 E (aux_sym_23 b n E (G.fib u))) :=
          AuxStruct318.aux_le_lem_5168 _ (sup_le_sup_left h_step_41786 _) _
      _ = _ := AuxStruct318.aux_eq_lem_15046 _ _ _
      _ ≤ _ := AuxStruct318.aux_le_lem_9646 _ _ h_step_6523
  have aux_sym_6830 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h4.1, h_step_256.2⟩) aux_sym_8298
  rw [ENNReal.toReal_add h4.1 h_step_256.2] at aux_sym_6830
  have hsucc := mul_le_mul_of_nonneg_left (G.fld_2098 N) hE
  rw [h_step_36098, h_step_37178, h_step_27676, h_step_5211]
  constructor <;> linarith [hsucc, aux_sym_1252, aux_sym_8663, aux_sym_1726, aux_sym_9842, aux_sym_6830, h_step_47472, h_step_25970]

end aux_sym_9833.Field.AuxNs4887
